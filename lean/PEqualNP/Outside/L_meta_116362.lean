import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116362
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.not, [9]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [14, 17]⟩], 18⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_116362

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_116362 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17318371 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_116362.witness, PEqualNP.Outside.L_meta_116362.fit, by decide +kernel, by decide, by decide +kernel⟩
