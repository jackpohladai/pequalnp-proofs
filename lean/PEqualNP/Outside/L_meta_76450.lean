import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76450
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [9, 15]⟩, ⟨GateOp.and, [0, 16]⟩, ⟨GateOp.and, [1, 17]⟩, ⟨GateOp.and, [4, 14]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.or, [20, 23]⟩, ⟨GateOp.or, [19, 24]⟩, ⟨GateOp.or, [18, 25]⟩, ⟨GateOp.or, [5, 26]⟩], 27⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_76450

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_76450 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67965692725 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_76450.witness, PEqualNP.Outside.L_meta_76450.fit, by decide +kernel, by decide, by decide +kernel⟩
