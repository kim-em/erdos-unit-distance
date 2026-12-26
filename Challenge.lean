import Mathlib

/-!
# The statement, for Comparator

The main theorem of `ErdosUnitDistance.Main` with `sorry` in place of its proof. This file
imports only Mathlib, and repeats the one definition the statement uses, `unitDist`, exactly as
`ErdosUnitDistance.Counting` has it. Nothing imports this file.
-/

open scoped Classical

namespace Erdos

/-- For a finite planar set `P ⊆ ℝ²`, `unitDist P` is the number of
unordered pairs `{x, y} ⊆ P` at Euclidean distance exactly `1`. -/
noncomputable def unitDist (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (P.offDiag.filter (fun pq => dist pq.1 pq.2 = 1)).card / 2

/-- The uniform-constant form of Erdős's unit-distance conjecture is false. -/
theorem erdos_unit_distance_uniform_constant_false :
    ∀ C : ℝ, 0 < C → ∀ N : ℕ,
      ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
        (n : ℝ) ^ (1 + C / Real.log (Real.log n)) < (unitDist P : ℝ) := by
  sorry

end Erdos
