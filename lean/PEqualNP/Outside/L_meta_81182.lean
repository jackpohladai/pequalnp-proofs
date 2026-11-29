import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81182
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [2, 17]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [10, 19]⟩, ⟨GateOp.and, [13, 20]⟩, ⟨GateOp.and, [18, 12]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.or, [26, 23]⟩, ⟨GateOp.or, [27, 24]⟩, ⟨GateOp.or, [28, 25]⟩], 29⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_81182

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_81182 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32419429059 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_81182.witness, PEqualNP.Outside.L_meta_81182.fit, by decide +kernel, by decide, by decide +kernel⟩
