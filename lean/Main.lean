import Table8
/-- `trial` checks the table; `trial damaged` changes one listed winner first and should print `false`. -/
def main (args : List String) : IO Unit := do
  let even := if args.isEmpty then NoShow.dataEven else
    let c := NoShow.dataEven.toList
    String.ofList (c.take 700000 ++ [if c.getD 700000 '0' == '0' then '1' else '0'] ++ c.drop 700001)
  IO.println s!"check {NoShow.check (NoShow.build even NoShow.dataOdd)}"
