import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76552
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [2, 18]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [3, 20]⟩, ⟨GateOp.or, [0, 18]⟩, ⟨GateOp.or, [4, 22]⟩, ⟨GateOp.and, [23, 13]⟩, ⟨GateOp.and, [21, 12]⟩, ⟨GateOp.and, [19, 8]⟩, ⟨GateOp.and, [17, 11]⟩, ⟨GateOp.and, [16, 7]⟩, ⟨GateOp.or, [24, 25]⟩, ⟨GateOp.or, [29, 26]⟩, ⟨GateOp.or, [30, 27]⟩, ⟨GateOp.or, [31, 28]⟩], 32⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_76552

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_76552 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65931208634 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_76552.witness, PEqualNP.Outside.L_meta_76552.fit, by decide +kernel, by decide, by decide +kernel⟩
