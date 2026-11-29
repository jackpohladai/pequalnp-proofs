import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74413
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.or, [16, 14]⟩], 17⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_74413

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_74413 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33000545 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_74413.witness, PEqualNP.Outside.L_meta_74413.fit, by decide +kernel, by decide, by decide +kernel⟩
