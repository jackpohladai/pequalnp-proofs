import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76447
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [0, 17]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [10, 21]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.and, [20, 18]⟩, ⟨GateOp.and, [3, 22]⟩, ⟨GateOp.and, [13, 19]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [27, 25]⟩, ⟨GateOp.or, [28, 26]⟩], 29⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_76447

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_76447 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6885395734 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_76447.witness, PEqualNP.Outside.L_meta_76447.fit, by decide +kernel, by decide, by decide +kernel⟩
