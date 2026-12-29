import NoShow8

namespace NoShow

theorem table_ok : check (build dataEven dataOdd) = true := by native_decide

/-- With five alternatives and a pool of eight named voters, some Condorcet extension satisfies participation,
and it depends only on the majority margins. -/
theorem no_paradox_eight_voters : ∃ f : Profile → Alt, CondorcetConsistent f ∧ Participation f ∧ MarginBased f :=
  exists_rule_of_check table_ok

end NoShow

#print axioms NoShow.exists_rule_of_check
#print axioms NoShow.no_paradox_eight_voters
