module

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-!
# An elementary parity obstruction for bounded divisor weights

The appendix of *Exceptional sets for rough composite shifts* motivates this result.
The argument here uses truncated divisor sums and the square indicator. It gives a
finite bound and an explicit necessary level for a positive logarithmic main term.

Ranbaixin maintains the project. OpenAI Codex developed and formalized the proof.

This module provides independent statements for the five comparison targets.
-/

@[expose] public section
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
namespace RoughParity

/-- The finite divisor weight. The coefficient at zero is unused. -/
def weight (D : ℕ) (c : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 D, if d ∣ m then c d else 0

/-- The signed mean of the divisor weight over a common period. -/
def mainTerm (D : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Ioc 0 D, c d / d

/-- The sign test can start arbitrarily late, separately for each weight. -/
def Admissible (z : ℝ) (D : ℕ) (c : ℕ → ℝ) : Prop :=
  (∀ d ∈ Ioc 0 D, |c d| ≤ 1) ∧
  ∃ M : ℕ, ∀ m ≥ M, m.Prime ∨ (∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ z ∧ p ∣ m) →
    weight D c m ≤ 0

/-- Harmonic numbers as finite real sums. -/
def H (L : ℕ) : ℝ := ∑ k ∈ Ioc 0 L, (k : ℝ)⁻¹

/-- Apply the truncated divisor sum operator `r` times to a summatory function. -/
def smooth (L : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, x => f x
  | r + 1, x => ∑ k ∈ Ioc 0 L, smooth L f r (x / k)

/-- Partial sums of Mathlib’s Liouville function, including the endpoint. -/
def liouvilleSum (x : ℕ) : ℝ :=
  ∑ m ∈ Ioc 0 x, (liouville m : ℝ)

theorem smoothed_liouville {L T r x : ℕ}
    (hT : 1 ≤ T) (hTL : T ≤ L) (hH : H L ^ r ≤ T) (hx : L ^ (2 * r) ≤ x) :
    |smooth L liouvilleSum r x| ≤ (10 * H T) ^ r * x := by
  sorry

theorem finite_obstruction {z : ℝ} {D L T r : ℕ} {c : ℕ → ℝ}
    (hz : 2 ≤ z) (hD : 1 ≤ D) (hc : Admissible z D c)
    (hT : 1 ≤ T) (hTL : T ≤ L) (hH : H L ^ r ≤ T)
    (hcut : (D : ℝ) * (L : ℝ) ^ (2 * r) ≤ z ^ 3) :
    H L ^ r * mainTerm D c ≤ 3 + H D * (10 * H T) ^ r := by
  sorry

theorem explicit_obstruction {z κ : ℝ} {D r : ℕ} {c : ℕ → ℝ}
    (hκ : 0 < κ) (hk : κ ≤ 3) (hz : 2 ≤ z) (hD : 1 ≤ D)
    (hd : (D : ℝ) ≤ z ^ (3 - κ)) (hc : Admissible z D c)
    (hr : 80 * (r : ℝ) ^ 2 * (1 + Real.log (1 + 3 * Real.log z)) ≤ κ * Real.log z) :
    mainTerm D c * 2 ^ r ≤ 4 + 3 * Real.log z := by
  sorry

theorem necessary_level {z A : ℝ} {D : ℕ} {c : ℕ → ℝ} (hz : 2 ≤ z) (hA : 0 < A)
    (hD : 1 ≤ D) (hc : Admissible z D c) (hlow : (Real.log z) ^ (-A) ≤ mainTerm D c) :
    z ^ 3 < D * Real.exp (80 * (3 + (A + 1) / Real.log 2) ^ 2 *
      (1 + Real.log (1 + 3 * Real.log z)) ^ 3) := by
  sorry

theorem parity_obstruction (κ A : ℝ) (hκ : 0 < κ) (hk : κ < 3) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ), 2 ≤ z → ∀ (D' : ℝ), 1 ≤ D' →
    D' ≤ z ^ (3 - κ) → ∀ c : ℕ → ℝ, Admissible z ⌊D'⌋₊ c →
    mainTerm ⌊D'⌋₊ c ≤ C * (Real.log z) ^ (-A) := by
  sorry

end RoughParity
