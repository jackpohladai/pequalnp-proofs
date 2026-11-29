import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76240
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.or, [8, 16]⟩, ⟨GateOp.or, [9, 15]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [7, 19]⟩, ⟨GateOp.or, [9, 19]⟩, ⟨GateOp.and, [14, 20]⟩, ⟨GateOp.and, [0, 16]⟩, ⟨GateOp.and, [13, 18]⟩, ⟨GateOp.and, [2, 21]⟩, ⟨GateOp.and, [1, 17]⟩, ⟨GateOp.or, [22, 23]⟩, ⟨GateOp.or, [27, 24]⟩, ⟨GateOp.or, [28, 25]⟩, ⟨GateOp.or, [29, 26]⟩], 30⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_76240

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_76240 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33411620282 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_76240.witness, PEqualNP.Outside.L_meta_76240.fit, by decide +kernel, by decide, by decide +kernel⟩
