import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116260
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_116260

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_116260 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17278247 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_116260.witness, PEqualNP.Outside.L_meta_116260.fit, by decide +kernel, by decide, by decide +kernel⟩
