import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74135
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [9, 15]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.and, [4, 14]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [18, 21]⟩, ⟨GateOp.or, [17, 22]⟩, ⟨GateOp.or, [5, 23]⟩], 24⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_74135

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_74135 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983851 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_74135.witness, PEqualNP.Outside.L_meta_74135.fit, by decide +kernel, by decide, by decide +kernel⟩
