# PowerShell 7+. No network is needed after the pinned mathlib cache is present.
[CmdletBinding()]
param([string]$MathlibRoot, [string]$LeanBin, [switch]$InsideLake)
$ErrorActionPreference = 'Stop'
$pin = 'fabf563a7c95a166b8d7b6efca11c8b4dc9d911f'
if (-not $InsideLake) {
    if ($LeanBin) {
        $b = (Resolve-Path -LiteralPath $LeanBin).Path
        $env:PATH = $b + [IO.Path]::PathSeparator + $env:PATH
        $env:LEAN_SYSROOT = Split-Path $b
    }
    $context = if ($MathlibRoot) { (Resolve-Path -LiteralPath $MathlibRoot).Path } else { $PSScriptRoot }
    $mathlib = if ($MathlibRoot) { $context } else { Join-Path $context '.lake/packages/mathlib' }
    $commit = & git -C $mathlib rev-parse HEAD
    if ($LASTEXITCODE -ne 0 -or "$commit".Trim() -ne $pin) { throw "Wrong/unavailable mathlib checkout; expected $pin." }
    $shell = (Get-Process -Id $PID).Path
    Push-Location -LiteralPath $context
    try { & lake env $shell -NoProfile -File $PSCommandPath -InsideLake; $code = $LASTEXITCODE } finally { Pop-Location }
    exit $code
}
$build = Join-Path $PSScriptRoot 'checked'
[IO.Directory]::CreateDirectory($build) | Out-Null
$env:LEAN_PATH = $build + [IO.Path]::PathSeparator + $env:LEAN_PATH
$modules = @('Refutation','FullStatement','Audit','Structural')
function VertexNumber([string]$s) {
    if ($s -cmatch '^c([0-6])$') { return [int]$Matches[1] }
    if ($s -cmatch '^v([1-8])$') { return (6 + [int]$Matches[1]) }
    throw "Unrecognized archived label: $s"
}
Push-Location -LiteralPath $PSScriptRoot
try {
    "Started: $([DateTimeOffset]::Now.ToString('o'))"
    "Project: $PSScriptRoot"
    "mathlib: $pin"
    $version = & lean --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.31\.0[,)]' -or $version -notmatch '68218e876d2a38b1985b8590fff244a83c321783') { throw "Wrong Lean: $version" }; $version
    $rows = @(Import-Csv -Delimiter "`t" -LiteralPath (Join-Path $PSScriptRoot 'witness_edges.tsv'))
    $pairs = @($rows | ForEach-Object { '{0},{1}' -f (VertexNumber $_.u),(VertexNumber $_.v) })
    $text = [IO.File]::ReadAllText((Join-Path $PSScriptRoot 'Audit.lean'))
    $block = [regex]::Match($text,'(?s)def archiveEdges\s*:[^=]+:=\s*\[(.*?)\]')
    $fromLean = @([regex]::Matches($block.Groups[1].Value,'\((\d+),(\d+)\)') | ForEach-Object { '{0},{1}' -f $_.Groups[1].Value,$_.Groups[2].Value })
    if ($pairs.Count -ne 29 -or ($pairs -join ';') -cne ($fromLean -join ';')) { throw 'Archived TSV and Lean edge constants disagree.' }
    'Archive-to-Lean cross-check: all 29 rows match in order.'
    foreach ($m in $modules) {
        $src = Join-Path $PSScriptRoot "$m.lean"
        "Source SHA256: $m.lean $((Get-FileHash -LiteralPath $src -Algorithm SHA256).Hash.ToLowerInvariant())"
        "Compiling $m (-DwarningAsError=true)"
        & lean -R $PSScriptRoot -DwarningAsError=true -o (Join-Path $build "$m.olean") $src
        if ($LASTEXITCODE -ne 0) { throw "Lean failed: $m, exit $LASTEXITCODE" }
        "lean $m exit 0"
    }
    foreach ($m in $modules) {
        & leanchecker -v $m
        if ($LASTEXITCODE -ne 0) { throw "Kernel replay failed: $m, exit $LASTEXITCODE" }
        "leanchecker $m exit 0"
    }
    "Completed: $([DateTimeOffset]::Now.ToString('o'))"
    'PASS: all four source files compiled and each resulting module was replayed.'
} finally { Pop-Location }
