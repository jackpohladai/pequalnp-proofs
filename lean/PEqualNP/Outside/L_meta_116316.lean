import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116316
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.and, [11, 9]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [18, 17]⟩], 19⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_116316

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_116316 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17312999 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_116316.witness, PEqualNP.Outside.L_meta_116316.fit, by decide +kernel, by decide, by decide +kernel⟩
