import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80174
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [3, 16]⟩, ⟨GateOp.or, [9, 17]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.or, [12, 19]⟩, ⟨GateOp.or, [13, 19]⟩, ⟨GateOp.or, [10, 21]⟩, ⟨GateOp.and, [20, 18]⟩, ⟨GateOp.and, [14, 22]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.and, [13, 6]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [27, 25]⟩, ⟨GateOp.or, [28, 26]⟩], 29⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_80174

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_80174 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41969071740 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_80174.witness, PEqualNP.Outside.L_meta_80174.fit, by decide +kernel, by decide, by decide +kernel⟩
