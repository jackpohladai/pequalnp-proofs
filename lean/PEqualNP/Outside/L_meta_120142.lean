import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120142
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.and, [12, 16]⟩], 17⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_120142

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_120142 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400815 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_120142.witness, PEqualNP.Outside.L_meta_120142.fit, by decide +kernel, by decide, by decide +kernel⟩
