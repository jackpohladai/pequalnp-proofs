import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80462
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [3, 16]⟩, ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.or, [9, 18]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.and, [17, 20]⟩, ⟨GateOp.and, [14, 7]⟩, ⟨GateOp.and, [12, 19]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.or, [25, 23]⟩, ⟨GateOp.or, [26, 24]⟩], 27⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_80462

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_80462 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17884801880 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_80462.witness, PEqualNP.Outside.L_meta_80462.fit, by decide +kernel, by decide, by decide +kernel⟩
