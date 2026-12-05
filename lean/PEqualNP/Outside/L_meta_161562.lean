import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161562 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073441148928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 5]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
