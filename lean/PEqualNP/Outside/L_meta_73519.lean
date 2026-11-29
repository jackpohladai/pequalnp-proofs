import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73519
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.and, [13, 7]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [5, 20]⟩], 21⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_73519

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_73519 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620197 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_73519.witness, PEqualNP.Outside.L_meta_73519.fit, by decide +kernel, by decide, by decide +kernel⟩
