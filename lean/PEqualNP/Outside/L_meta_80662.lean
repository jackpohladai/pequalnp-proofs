import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80662
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [9, 15]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [1, 16]⟩, ⟨GateOp.or, [3, 18]⟩, ⟨GateOp.or, [8, 19]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [10, 21]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.and, [20, 13]⟩, ⟨GateOp.and, [17, 22]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [26, 25]⟩], 27⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_80662

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_80662 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15737490517 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_80662.witness, PEqualNP.Outside.L_meta_80662.fit, by decide +kernel, by decide, by decide +kernel⟩
