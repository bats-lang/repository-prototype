# The pull requests of canonical-files-recheck's matrix (bats-lang/repository-prototype#853), from every page
# of the search that `gh api --paginate --slurp` reads: an array with one search result for each page.
# The list is complete or the step fails and says to run it again: a page that is incomplete_results, pages that
# disagree on total_count (a pull request opened or closed while they were read) and a count listed that is not
# total_count are each refused, never a silent cut. A matrix has at most 256 entries, so more is refused too.
[.[].items[] | (.repository_url | sub("^.*/repos/"; "")) as $repository
  | {repository: $repository, name: ($repository | sub("^.*/"; "")), number: .number}] as $pulls
| ([.[].total_count] | unique) as $counts
| if any(.[]; .incomplete_results == true)
  then error("the search answered incomplete_results true: run again")
  elif ($counts | length) != 1
  then error("the pages of the search disagree on total_count (\($counts | map(tostring) | join(", "))): run again")
  elif ($pulls | length) != $counts[0]
  then error("the pages list \($pulls | length) pull requests and the search counts \($counts[0]): run again")
  elif ($pulls | length) > 256
  then error("\($pulls | length) open pull requests, and a matrix has at most 256 entries")
  else "pulls=" + ($pulls | tojson)
  end
