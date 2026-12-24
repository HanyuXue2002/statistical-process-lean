# Build both libraries and verify the public audit in Braiding.lean.
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
try {
    & lake build
    if ($LASTEXITCODE -ne 0) { throw 'Lake build failed.' }

    $output = @(& lake env lean Braiding.lean)
    if ($LASTEXITCODE -ne 0) {
        $output | Write-Output
        throw 'Failed to check Braiding.lean.'
    }

    $expected = @(Select-String -LiteralPath 'Braiding.lean' -Pattern '^#print axioms (\S+)' |
        ForEach-Object { $_.Matches[0].Groups[1].Value })
    $reports = [regex]::Matches(($output -join [Environment]::NewLine),
        "'([^']+)' depends on axioms:\s*\[([^\]]+)\]")
    if ($expected.Count -eq 0 -or $reports.Count -ne $expected.Count) {
        throw "Expected $($expected.Count) axiom reports and received $($reports.Count)."
    }
    $allowed = @('propext', 'Classical.choice', 'Quot.sound')
    for ($i = 0; $i -lt $reports.Count; $i++) {
        $name = $reports[$i].Groups[1].Value
        if ($name -cne $expected[$i]) { throw "Unexpected declaration $name." }
        foreach ($axiom in ($reports[$i].Groups[2].Value -split ',')) {
            if ($axiom.Trim() -cnotin $allowed) { throw "Unexpected axiom $axiom in $name." }
        }
    }
    Write-Output "Checked $($reports.Count) declarations in Braiding.lean."
} finally {
    Pop-Location
}
