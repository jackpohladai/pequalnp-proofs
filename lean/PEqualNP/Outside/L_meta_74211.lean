import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74211
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [7, 18]⟩, ⟨GateOp.or, [11, 19]⟩, ⟨GateOp.or, [10, 19]⟩, ⟨GateOp.or, [0, 21]⟩, ⟨GateOp.and, [15, 20]⟩, ⟨GateOp.and, [23, 17]⟩, ⟨GateOp.and, [24, 22]⟩], 25⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_74211

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_74211 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106217 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_74211.witness, PEqualNP.Outside.L_meta_74211.fit, by decide +kernel, by decide, by decide +kernel⟩
