import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74171
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.and, [10, 7]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.or, [16, 21]⟩, ⟨GateOp.or, [5, 22]⟩], 23⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_74171

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_74171 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26988011 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_74171.witness, PEqualNP.Outside.L_meta_74171.fit, by decide +kernel, by decide, by decide +kernel⟩
