import Table8
open NoShow

/-- Two targeted mutations of the unanimous 0>1>2>3>4 ballot.
    Check that the selected state really was valid before each test. -/
def main : IO Unit := do
  let t := build dataEven dataOdd
  let i := delta [0,1,2,3,4] + 3 * H
  let z := t.2.get! i
  unless z == 1 && startOK t && stateOK t 1 i do
    throw <| IO.userError "unexpected one-ballot state"
  let absent := (t.1, t.2.set! i 0xff)
  if startOK absent then throw <| IO.userError "missing seed accepted"
  IO.println "PASS: missing one-ballot state rejected by startOK"
  let wrong := (t.1, t.2.set! i 0x11)
  if stateOK wrong 1 i then throw <| IO.userError "incorrect winner accepted"
  IO.println "PASS: false unanimous winner rejected by stateOK"
