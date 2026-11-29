import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81090
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [9, 17]⟩, ⟨GateOp.or, [10, 18]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [9, 20]⟩, ⟨GateOp.or, [11, 21]⟩, ⟨GateOp.and, [22, 16]⟩, ⟨GateOp.and, [19, 13]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [26, 25]⟩], 27⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_81090

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_81090 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30662627653 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_81090.witness, PEqualNP.Outside.L_meta_81090.fit, by decide +kernel, by decide, by decide +kernel⟩
