param(
    [string]$Path = ".",
    [string]$Filter = "*.*",
    [scriptblock]$Command = { Write-Host "Running command..." },
    [switch]$Recurse
)

$watcher = [System.IO.FileSystemWatcher]::new((Resolve-Path $Path).Path, $Filter)
$watcher.IncludeSubdirectories = $Recurse
$watcher.NotifyFilter = [System.IO.NotifyFilters]'FileName, LastWrite, Size'

Write-Host "Watching '$($watcher.Path)' for '$Filter'. Ctrl+C to stop."

try {
    while ($true) {
        # Wait up to 1s so Ctrl+C stays responsive
        $result = $watcher.WaitForChanged([System.IO.WatcherChangeTypes]::All, 1000)
        if ($result.TimedOut) { continue }

        Write-Host "[$(Get-Date -Format T)] $($result.ChangeType): $($result.Name)"
        & $Command

        Start-Sleep -Milliseconds 300   # debounce duplicate events from editors
    }
}
finally {
    $watcher.Dispose()
}