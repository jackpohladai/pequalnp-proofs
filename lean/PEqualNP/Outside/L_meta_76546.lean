import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76546
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [0, 17]⟩, ⟨GateOp.or, [1, 17]⟩, ⟨GateOp.or, [3, 19]⟩, ⟨GateOp.and, [20, 15]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [18, 11]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.or, [25, 23]⟩, ⟨GateOp.or, [26, 24]⟩], 27⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_76546

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_76546 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41961547704 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_76546.witness, PEqualNP.Outside.L_meta_76546.fit, by decide +kernel, by decide, by decide +kernel⟩
