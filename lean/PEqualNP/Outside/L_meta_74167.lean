import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74167
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.or, [7, 16]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [2, 18]⟩, ⟨GateOp.and, [12, 19]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_74167

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_74167 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26985963 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_74167.witness, PEqualNP.Outside.L_meta_74167.fit, by decide +kernel, by decide, by decide +kernel⟩
