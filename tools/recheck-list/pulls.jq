# The pull requests of canonical-files-recheck's matrix (bats-lang/repository-prototype#853), from every page
# of the search that `gh api --paginate --slurp` reads: an array with one search result for each page.
# A matrix has at most 256 entries, so more than that is an error that says so, never a silent cut.
[.[].items[] | (.repository_url | sub("^.*/repos/"; "")) as $repository
  | {repository: $repository, name: ($repository | sub("^.*/"; "")), number: .number}] as $pulls
| if ($pulls | length) > 256
  then error("\($pulls | length) open pull requests, and a matrix has at most 256 entries")
  else "pulls=" + ($pulls | tojson)
  end
