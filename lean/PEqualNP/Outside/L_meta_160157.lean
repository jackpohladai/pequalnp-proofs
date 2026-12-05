import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160157 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297847043378555562 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.or, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 0]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
