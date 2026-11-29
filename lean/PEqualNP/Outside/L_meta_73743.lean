import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73743
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.and, [14, 10]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.or, [19, 17]⟩], 20⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_73743

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_73743 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624481 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_73743.witness, PEqualNP.Outside.L_meta_73743.fit, by decide +kernel, by decide, by decide +kernel⟩
