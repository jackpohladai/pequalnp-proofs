import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76550
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [1, 17]⟩, ⟨GateOp.or, [2, 17]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [10, 20]⟩, ⟨GateOp.or, [11, 21]⟩, ⟨GateOp.and, [19, 22]⟩, ⟨GateOp.and, [16, 13]⟩, ⟨GateOp.and, [3, 14]⟩, ⟨GateOp.and, [18, 15]⟩, ⟨GateOp.or, [25, 26]⟩, ⟨GateOp.or, [24, 27]⟩, ⟨GateOp.or, [23, 28]⟩], 29⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_76550

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_76550 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66659015358 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_76550.witness, PEqualNP.Outside.L_meta_76550.fit, by decide +kernel, by decide, by decide +kernel⟩
