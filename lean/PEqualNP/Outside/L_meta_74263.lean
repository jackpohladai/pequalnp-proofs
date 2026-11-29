import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74263
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.and, [16, 11]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [18, 21]⟩, ⟨GateOp.or, [17, 22]⟩, ⟨GateOp.or, [5, 23]⟩], 24⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_74263

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_74263 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081005 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_74263.witness, PEqualNP.Outside.L_meta_74263.fit, by decide +kernel, by decide, by decide +kernel⟩
