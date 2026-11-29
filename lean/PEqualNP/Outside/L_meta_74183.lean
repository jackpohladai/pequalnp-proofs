import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74183
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 16]⟩, ⟨GateOp.and, [14, 8]⟩, ⟨GateOp.and, [10, 17]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.and, [15, 9]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [22, 20]⟩, ⟨GateOp.or, [23, 21]⟩], 24⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_74183

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_74183 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27026159 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_74183.witness, PEqualNP.Outside.L_meta_74183.fit, by decide +kernel, by decide, by decide +kernel⟩
