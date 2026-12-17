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

This module includes every proof. It is independent of the comparison statements.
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

section Smoothing

private lemma H_nonneg (L : ℕ) : 0 ≤ H L :=
  sum_nonneg fun _ _ => by positivity

private lemma H_one {L : ℕ} (h : 1 ≤ L) : 1 ≤ H L := by
  simpa [H] using (single_le_sum (f := fun k : ℕ => (k : ℝ)⁻¹)
    (s := Ioc 0 L) (fun _ _ => by positivity) (mem_Ioc.mpr ⟨Nat.zero_lt_one, h⟩))

private lemma liouville_unit {m : ℕ} (hm : 0 < m) : |(liouville m : ℝ)| = 1 := by
  simp [liouville_apply hm.ne', abs_pow]

private lemma basic {x : ℕ} : |liouvilleSum x| ≤ x :=
  (abs_sum_le_sum_abs ..).trans <|
    (sum_le_sum fun _ h => (liouville_unit (mem_Ioc.mp h).1).le).trans (by simp)

private lemma div_le (x : ℕ) {d : ℕ} (_hd : 0 < d) : ((x / d : ℕ) : ℝ) ≤ x * (d : ℝ)⁻¹ := by
  simpa [div_eq_mul_inv] using (Nat.cast_div_le (α := ℝ) (m := x) (n := d))

private lemma floor_product (x : ℕ) {d : ℕ} (_hd : 0 < d) : ((x / d : ℕ) : ℝ) * d ≤ x :=
  by exact_mod_cast Nat.div_mul_le_self x d

private def P (K : ℕ) (f : ℕ → ℝ) (x : ℕ) := ∑ d ∈ Ioc 0 K, f (x / d)

private lemma P_comm (K L : ℕ) (f : ℕ → ℝ) (x : ℕ) : P K (P L f) x = P L (P K f) x := by
  simp only [P, Nat.div_div_eq_div_mul]
  exact (sum_comm.trans (sum_congr rfl fun d _ => sum_congr rfl fun e _ => by rw [mul_comm d e]))

private lemma H_harmonic (L : ℕ) : H L = (harmonic L : ℝ) := by
  simp [H, harmonic_eq_sum_Icc, show Ioc 0 L = Icc 1 L by ext; simp; omega]

private lemma H_bound {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) :
    H (L * T) - H L ≤ 1 + H T := by
  simp only [H_harmonic]
  have aux (k : ℕ) (hk : 1 ≤ k) : Real.log k ≤ harmonic k :=
    (Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ↑(k + 1))).trans (log_add_one_le_harmonic k)
  have hm := harmonic_le_one_add_log (L * T)
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at hm
  linarith [aux L hL, aux T hT]

/-- The full divisor convolution counts squares. First evaluate it at a prime power. -/
private lemma lambda_pp {p j : ℕ} (hp : p.Prime) :
    (liouville * (ζ : ArithmeticFunction ℤ)) (p ^ j) =
    if Even j then (1 : ℤ) else 0 := by
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp only [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
  have h := geom_sum_mul (-1 : ℤ) (j + 1)
  rw [pow_succ] at h
  split
  · rw [(‹Even j›).neg_one_pow] at h
    omega
  · rw [(Nat.not_even_iff_odd.mp ‹_›).neg_one_pow] at h
    omega

private lemma square_indicator {m : ℕ} (hm : 0 < m) :
    (liouville * (ζ : ArithmeticFunction ℤ)) m =
    if IsSquare m then (1 : ℤ) else 0 := by
  rw [(isMultiplicative_liouville.mul isMultiplicative_zeta.natCast).multiplicative_factorization _ hm.ne']
  simp only [Finsupp.prod, Nat.support_factorization]
  split
  · exact prod_eq_one fun p hp => (lambda_pp (Nat.prime_of_mem_primeFactors hp)).trans
      (ite_eq_left (Nat.isSquare_iff_even_factorization.mp ‹IsSquare m› p
        (Nat.prime_of_mem_primeFactors hp)))
  · have h : ¬ ∀ p : ℕ, p.Prime → Even (m.factorization p) :=
      mt Nat.isSquare_iff_even_factorization.mpr ‹¬IsSquare m›
    obtain ⟨p, hp⟩ := not_forall.mp h
    obtain ⟨hprime, hodd⟩ := not_imp.mp hp
    have hd : p ∣ m := by
      by_contra hn
      exact hodd (by rw [Nat.factorization_eq_zero_of_not_dvd hn]; exact ⟨0, rfl⟩)
    exact prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hprime, hd, hm.ne'⟩)
      ((lambda_pp hprime).trans (ite_eq_right hodd))

private lemma sq_inj {x : ℕ} :
    #{m ∈ Ioc 0 x | IsSquare m} ≤ #(Ioc 0 (Nat.sqrt x)) := by
  refine card_le_card_of_injOn Nat.sqrt ?_ ?_
  · exact fun a ha => mem_Ioc.mpr ⟨Nat.le_sqrt.mpr (by simpa [Nat.succ_le_iff] using (mem_Ioc.mp
        (mem_filter.mp ha).1).1), Nat.sqrt_le_sqrt (mem_Ioc.mp (mem_filter.mp ha).1).2⟩
  · have aux (m : ℕ) (h : IsSquare m) : m.sqrt * m.sqrt=m :=
      h.elim fun k hk => by rw [hk, Nat.sqrt_eq]
    exact fun a ha b hb h => (aux a (mem_filter.mp ha).2).symm.trans <|
      (congrArg (fun t => t * t) h).trans (aux b (mem_filter.mp hb).2)

private lemma P_filter (x K : ℕ) {d : ℕ} (hd : 0 < d) :
    {m ∈ Ioc 0 K | m * d ≤ x} = Ioc 0 (min K (x / d)) := by
  ext m
  simp [Nat.le_div_iff_mul_le hd, and_assoc]

private lemma sq_count (x : ℕ) :
    (((∑ m ∈ Ioc 0 x, if IsSquare m then (1 : ℤ) else 0) : ℤ) : ℝ) ≤ Real.sqrt x := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Int.cast_natCast]
  have hs : #{m ∈ Ioc 0 x | IsSquare m} ≤ x.sqrt := by simpa using sq_inj (x := x)
  exact (Nat.cast_le.mpr hs).trans (Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact_mod_cast Nat.sqrt_le x))

private lemma P_expansion (K x : ℕ) :
    P K liouvilleSum x = ∑ m ∈ Ioc 0 x, (liouville m : ℝ) * min K (x / m) := by
  unfold P liouvilleSum
  trans ∑ d ∈ Ioc 0 K, ∑ m ∈ Ioc 0 x, if m * d ≤ x then (liouville m : ℝ) else 0
  · refine sum_congr rfl fun d hd => ?_
    rw [← sum_filter, P_filter _ _ (mem_Ioc.mp hd).1, min_eq_right (Nat.div_le_self ..)]
  · rw [sum_comm]
    refine sum_congr rfl fun m hm => ?_
    simp_rw [mul_comm m]
    rw [← sum_filter, P_filter _ _ (mem_Ioc.mp hm).1, sum_const, nsmul_eq_mul,
      Nat.card_Ioc, Nat.sub_zero, mul_comm]

/-- Past the common cutoff the two truncations differ from the full counts by at most L. -/
private lemma floor_remainder (y L T : ℕ) (hL : 0 < L) :
    |((min (L * T) y : ℕ) : ℝ) - L * ((min T (y / L) : ℕ) : ℝ)
        - ((y : ℝ) - L * ((y / L : ℕ) : ℝ))| ≤
    if T * L ≤ y then (L : ℝ) else 0 := by
  split
  · rw [min_eq_left (by rwa [mul_comm]), min_eq_left ((Nat.le_div_iff_mul_le hL).mpr ‹_›),
      Nat.cast_mul, sub_self, zero_sub, abs_neg]
    have hi : (y : ℝ) < (L : ℝ) * ((y / L : ℕ) : ℝ) + L := by
      exact_mod_cast (by nlinarith [Nat.mod_add_div y L, Nat.mod_lt y hL] :
        y < L * (y / L) + L)
    rw [abs_of_nonneg (sub_nonneg.mpr (by rw [mul_comm]; exact floor_product y hL))]
    linarith
  · rw [min_eq_right (by rw [mul_comm]; omega),
      min_eq_right (le_of_not_ge (mt (Nat.le_div_iff_mul_le hL).mp ‹_›)), sub_self, abs_zero]

private def fullSum (x : ℕ) : ℝ := ∑ m ∈ Ioc 0 x, (liouville m : ℝ) * ((x / m : ℕ) : ℝ)

private lemma full_eq (x : ℕ) :
    fullSum x = (((∑ m ∈ Ioc 0 x, if IsSquare m then (1 : ℤ) else 0) : ℤ) : ℝ) := by
  have h : (∑ m ∈ Ioc 0 x, (liouville * (ζ : ArithmeticFunction ℤ)) m) =
      ∑ m ∈ Ioc 0 x, if IsSquare m then (1 : ℤ) else 0 :=
    sum_congr rfl fun _ hm => square_indicator (mem_Ioc.mp hm).1
  rw [← h, sum_Ioc_mul_zeta_eq_sum]
  simp only [fullSum, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

private lemma full_le (x : ℕ) : |fullSum x| ≤ Real.sqrt x := by
  rw [full_eq, abs_of_nonneg (by positivity)]
  exact sq_count x

private lemma extend {K x : ℕ} (h : K ≤ x) (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑ m ∈ Ioc 0 K, (liouville m : ℝ) * f (K / m)) =
      ∑ m ∈ Ioc 0 x, (liouville m : ℝ) * f (K / m) := by
  refine sum_subset (Ioc_subset_Ioc le_rfl h) fun m hm h' => ?_
  rw [Nat.div_eq_of_lt (by have := mem_Ioc.mp hm; simp at h'; omega), hf, mul_zero]

/-- Compare the long sum at x with L copies of the short sum at the quotient x / L. -/
private def diff (L T : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  P (L * T) f x - L * P T f (x / L)

/-- Only the terms m ≤ x / (LT) can contribute to the truncation error. -/
private lemma kernel {L T : ℕ} (hL : 0 < L) (hT : 0 < T) (x : ℕ) :
    |diff L T liouvilleSum x - (fullSum x - L * fullSum (x / L))| ≤ (x : ℝ) / T := by
  have e₁ := extend (Nat.div_le_self x L) (fun k => ((min T k : ℕ) : ℝ)) (by simp)
  have e₂ := extend (Nat.div_le_self x L) Nat.cast (by simp)
  rw [diff, P_expansion, P_expansion, e₁, fullSum, fullSum, e₂, mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans (b := ∑ m ∈ Ioc 0 x,
    if m * (T * L) ≤ x then (L : ℝ) else 0) (sum_le_sum ?_) ?_)
  · intro m hm
    rw [show x / L / m = x / m / L by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
        mul_comm L m], mul_left_comm (L : ℝ), mul_left_comm (L : ℝ) (liouville m : ℝ),
        ← mul_sub, ← mul_sub, ← mul_sub, abs_mul, liouville_unit (mem_Ioc.mp hm).1,
        one_mul, mul_comm m]
    simpa only [Nat.le_div_iff_mul_le (mem_Ioc.mp hm).1] using floor_remainder (x / m) L T hL
  · rw [← sum_filter, P_filter _ _ (Nat.mul_pos hT hL),
        min_eq_right (Nat.div_le_self ..), sum_const, nsmul_eq_mul, Nat.card_Ioc,
        Nat.sub_zero, le_div_iff₀ (by positivity), mul_assoc, mul_comm (L : ℝ),
        ← Nat.cast_mul]
    exact floor_product x (Nat.mul_pos hT hL)

private lemma kernel_le {L T : ℕ} (hL : 0 < L) (hT : 0 < T) (x : ℕ) :
    |diff L T liouvilleSum x| ≤ 2 * L * Real.sqrt x + (x : ℝ) / T := by
  have h := abs_sub_le (fullSum x) 0 (L * fullSum (x / L))
  have hk := kernel hL hT x
  have hs : Real.sqrt ↑(x / L) ≤ Real.sqrt x :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self x L)
  have hj := abs_sub_le (diff L T liouvilleSum x) (fullSum x - L * fullSum (x / L)) 0
  simp only [sub_zero, zero_sub, abs_neg, abs_mul, Nat.abs_cast] at h hj
  linarith only [h, hj, hk, full_le x,
    mul_le_mul_of_nonneg_left ((full_le _).trans hs) (Nat.cast_nonneg (α := ℝ) L),
    mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L by exact_mod_cast hL) (Real.sqrt_nonneg (x : ℝ))]

private lemma div_flip (x d k : ℕ) : x / d / k = x / k / d := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d k]

private lemma step_comm (L T : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    diff L T (P L f) x = P L (diff L T f) x := by
  rw [diff, P_comm (L * T), P_comm T]
  simp only [P, diff, mul_sum, sum_sub_distrib]
  simp_rw [div_flip x L]

/-- The comparison commutes with each application of the truncated divisor sum. -/
private lemma kernel_iter {L T : ℕ} (hL : 0 < L) (hT : 0 < T) (r x : ℕ) :
    |diff L T (smooth L liouvilleSum r) x| ≤
      2 * (L : ℝ) ^ (r + 1) * Real.sqrt x + H L ^ r * x / T := by
  induction r generalizing x with
  | zero => simpa [smooth] using kernel_le hL hT x
  | succ r ih =>
    change |diff L T (P L (smooth L liouvilleSum r)) x| ≤ _
    rw [step_comm, P]
    refine (abs_sum_le_sum_abs ..).trans (le_trans (b := ∑ d ∈ Ioc 0 L,
      (2 * (L : ℝ) ^ (r + 1) * Real.sqrt x + H L ^ r * (x * (d : ℝ)⁻¹) / T)) (sum_le_sum ?_) ?_)
    · intro d hd
      have hp := H_nonneg L
      exact (ih _).trans <| add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (Nat.cast_le.mpr (Nat.div_le_self x d))) (by positivity))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le _ (mem_Ioc.mp hd).1) (by positivity)) (by positivity))
    · rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero,
        ← sum_div, ← mul_sum, ← mul_sum, ← H, pow_succ (H L), pow_succ (L : ℝ) (r + 1)]
      exact le_of_eq (by ring)

private lemma segment_le {f : ℕ → ℝ} {x u v : ℕ} {C : ℝ} (hc : 0 ≤ C) (h : u ≤ v)
    (hf : ∀ d ∈ Ioc u v, |f (x / d)| ≤ C * ((x / d : ℕ) : ℝ)) :
    |P v f x - P u f x| ≤ C * x * (H v - H u) := by
  have aux (g : ℕ → ℝ) : (∑ d ∈ Ioc 0 v, g d) - (∑ d ∈ Ioc 0 u, g d) =
      ∑ d ∈ Ioc u v, g d := by
    rw [← sum_Ioc_consecutive g (Nat.zero_le u) h, add_sub_cancel_left]
  rw [P, P, H, H, aux, aux, mul_sum]
  exact (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun d hd =>
    (hf d hd).trans <| (mul_le_mul_of_nonneg_left
      (div_le x (lt_of_le_of_lt (Nat.zero_le u) (mem_Ioc.mp hd).1)) hc).trans
        (mul_assoc C (x : ℝ) (d : ℝ)⁻¹).symm.le

private lemma kernel_budget {L T r x : ℕ} (hT : 1 ≤ T) (hTL : T ≤ L)
    (hH : H L ^ r ≤ T) (hx : L ^ (2 * (r + 1)) ≤ x) :
    |diff L T (smooth L liouvilleSum r) x| ≤ 3 * x := by
  have hsq : (L : ℝ) ^ (r + 1) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by
    rw [← pow_mul, mul_comm (r + 1)]
    exact_mod_cast hx)
  have e : H L ^ r * x / T ≤ x :=
    (div_le_iff₀ (by positivity : 0 < (T : ℝ))).mpr
      ((mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg x)).trans (mul_comm ..).le)
  refine (kernel_iter (hT.trans hTL) hT r x).trans ?_
  linarith [mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (x : ℝ)), Real.mul_self_sqrt (Nat.cast_nonneg x)]

private lemma next_scale {L r x d : ℕ} (hx : L ^ (2 * (r + 1)) ≤ x) (hd : 0 < d) (h : d ≤ L * L) :
    L ^ (2 * r) ≤ x / d :=
  (Nat.le_div_iff_mul_le hd).mpr <| (Nat.mul_le_mul_left _ h).trans
    (by simpa [mul_add, pow_add, sq] using hx)

/-- Recover the sum through L. The induction hypothesis applies to both remaining ranges
because all their divisors are at most L². -/
private lemma step_bound {L T r x : ℕ} {C : ℝ} {f : ℕ → ℝ}
    (hT : 1 ≤ T) (hTL : T ≤ L) (hx : L ^ (2 * (r + 1)) ≤ x)
    (hc : 1 ≤ C) (hf : ∀ y, L ^ (2 * r) ≤ y → |f y| ≤ C * y)
    (he : |diff L T f x| ≤ 3 * x) :
    |P L f x| ≤ 10 * H T * C * x := by
  have hL := hT.trans hTL
  have ht := H_one hT
  have h₁ := segment_le (zero_le_one.trans hc) (Nat.le_mul_of_pos_right L hT)
    (x := x) (f := f) fun d hd => hf _
      (next_scale hx (lt_of_le_of_lt (Nat.zero_le L) (mem_Ioc.mp hd).1)
        ((mem_Ioc.mp hd).2.trans (Nat.mul_le_mul_left _ hTL)))
  have h₂ := segment_le (zero_le_one.trans hc) (Nat.zero_le T)
    (x := x / L) (f := f) fun d hd => hf _ (by
      rw [Nat.div_div_eq_div_mul]
      exact next_scale hx (Nat.mul_pos hL (mem_Ioc.mp hd).1)
        (Nat.mul_le_mul_left _ ((mem_Ioc.mp hd).2.trans hTL)))
  have h₃ := mul_le_mul_of_nonneg_left (H_bound hL hT)
    (by positivity : 0 ≤ C * (x : ℝ))
  have hp : P 0 f (x / L) = 0 := by simp [P]
  have hh : H 0 = 0 := by simp [H]
  rw [hp, hh, sub_zero, sub_zero] at h₂
  have h₄ : |(L : ℝ) * P T f (x / L)| ≤ C * x * H T := by
    rw [abs_mul, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg L)).trans ?_
    rw [show (L : ℝ) * (C * ↑(x / L) * H T) = C * (↑(x / L) * L) * H T by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (floor_product x hL) (by positivity)) (by positivity)
  have h₅ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) x)
  have h₆ := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C * (x : ℝ))
  have h₇ := mul_nonneg (by positivity : 0 ≤ C * (x : ℝ)) (H_nonneg T)
  rw [diff, abs_le] at he
  rw [abs_le] at h₁ h₄ ⊢
  constructor <;> linarith only [h₁, he, h₄, h₃, h₅, h₆, h₇]

/-- A uniform cancellation bound for the iterated divisor sums of the Liouville partial sums. -/
theorem smoothed_liouville {L T r x : ℕ}
    (hT : 1 ≤ T) (hTL : T ≤ L) (hH : H L ^ r ≤ T) (hx : L ^ (2 * r) ≤ x) :
    |smooth L liouvilleSum r x| ≤ (10 * H T) ^ r * x := by
  have hL := hT.trans hTL
  have ht := H_one hT
  induction r generalizing x with
  | zero => simpa [smooth] using (basic (x := x))
  | succ r ih =>
    have he := (pow_le_pow_right₀ (H_one hL) (Nat.le_succ r)).trans hH
    rw [pow_succ' (10 * H T)]
    exact step_bound hT hTL hx
      (one_le_pow₀ (by linarith : 1 ≤ 10 * H T)) (fun _ => ih he)
      (kernel_budget hT hTL he hx)

end Smoothing

section DivisorWeights

variable {z : ℝ} {D : ℕ} {c : ℕ → ℝ}

private lemma weight_prime (hD : 1 ≤ D) {p : ℕ} (hp : p.Prime) :
    weight D c p = c 1 + if p ≤ D then c p else 0 := by
  have h1 : 1 ∈ Ioc 0 D := mem_Ioc.mpr ⟨zero_lt_one, hD⟩
  have aux (d : ℕ) : (if d ∣ p then c d else 0) =
      (if d = 1 then c d else 0) + (if d = p then c d else 0) := by
    simp only [Nat.dvd_prime hp]
    have := hp.ne_one
    split_ifs <;> grind
  simp only [weight, aux, sum_add_distrib, sum_ite_eq', h1, ↓reduceIte]
  simp [mem_Ioc, hp.pos]

private lemma first_nonpos (hD : 1 ≤ D) (hc : Admissible z D c) : c 1 ≤ 0 := by
  obtain ⟨M, hM⟩ := hc.2
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (M + D + 1)
  simpa [weight_prime hD hpr, show ¬ p ≤ D by omega] using hM p (by omega) (.inl hpr)

/-- Multiply by a large prime to pass the sign threshold without changing divisibility. -/
private lemma small_nonpos (hc : Admissible z D c) {m : ℕ} (hm : 0 < m)
    (h : ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ z ∧ p ∣ m) : weight D c m ≤ 0 := by
  obtain ⟨M, hM⟩ := hc.2
  obtain ⟨q, hq, hqr⟩ := Nat.exists_infinite_primes (M + D + 1)
  obtain ⟨p, hp, hz, hd⟩ := h
  have e : weight D c m = weight D c (m * q) := by
    refine sum_congr rfl fun d hmem => ?_
    have ha : ¬ q ∣ d := fun h' => by
      have := Nat.le_of_dvd (mem_Ioc.mp hmem).1 h'
      have := (mem_Ioc.mp hmem).2
      omega
    simp only [(hqr.coprime_iff_not_dvd.mpr ha).symm.dvd_mul_right]
  exact e.le.trans (hM _ (le_trans (by omega : M ≤ q) (Nat.le_mul_of_pos_left q hm))
    (.inr ⟨p, hp, hz, dvd_mul_of_dvd_left hd q⟩))

private lemma large_product (hz : 2 ≤ z) {l : List ℕ} (h : ∀ p ∈ l, z < (p : ℝ))
    (hl : l ≠ []) : z ^ l.length < (l.prod : ℝ) := by
  have hz' : 0 < z := by linarith
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have ha := h a (List.mem_cons_self)
    have ht : z ^ l.length ≤ (l.prod : ℝ) := by
      by_cases e : l = []
      · simp [e]
      · exact (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) e).le
    rw [List.length_cons, pow_succ', List.prod_cons, Nat.cast_mul]
    exact (mul_lt_mul_of_pos_right ha (pow_pos hz' _)).trans_le
      (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg a))

private lemma rough_prime (hz : 2 ≤ z) {m : ℕ} (hm : 0 < m) (hcut : (m : ℝ) ≤ z ^ 3)
    (h : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ z ∧ p ∣ m) (hsign : liouville m ≠ 1) :
    m.Prime := by
  have hcard : cardFactors m < 3 := by
    by_contra! he
    have he' : 3 ≤ m.primeFactorsList.length := he
    have hne : m.primeFactorsList ≠ [] := fun e => by simp [e] at he'
    have hl := large_product hz (l := m.primeFactorsList) (fun p hp =>
      lt_of_not_ge fun h' => h ⟨p, Nat.prime_of_mem_primeFactorsList hp, h',
        Nat.dvd_of_mem_primeFactorsList hp⟩) hne
    rw [Nat.prod_primeFactorsList hm.ne'] at hl
    exact (not_lt_of_ge (hcut.trans (pow_le_pow_right₀ (by linarith : 1 ≤ z) he'))) hl
  rw [liouville_apply hm.ne'] at hsign
  apply cardFactors_eq_one_iff_prime.mp
  rcases show cardFactors m = 0 ∨ cardFactors m = 1 ∨ cardFactors m = 2 by omega with h0|h1|h2
  · simp [h0] at hsign
  · exact h1
  · norm_num [h2] at hsign

/-- Up to the cubic threshold the only possible positive terms are at primes ≤ D. -/
private lemma pointwise (hz : 2 ≤ z) (hD : 1 ≤ D) (hc : Admissible z D c)
    {m : ℕ} (hm : 0 < m) (hcut : (m : ℝ) ≤ z ^ 3) :
    (1 - (liouville m : ℝ)) * weight D c m ≤ if m ≤ D then 2 else 0 := by
  have hn := abs_le.mp (liouville_unit hm).le
  by_cases hs : ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ z ∧ p ∣ m
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn.2)
      (small_nonpos hc hm hs)).trans (by split <;> norm_num)
  by_cases he : liouville m = 1
  · simp [he]
    split <;> norm_num
  rw [weight_prime hD (rough_prime hz hm hcut hs he)]
  have hu := first_nonpos hD hc
  split
  · have hv := (abs_le.mp (hc.1 m (mem_Ioc.mpr ⟨hm,‹m ≤ D›⟩))).2
    exact (mul_le_mul_of_nonneg_left (by linarith : c 1 + c m ≤ 1)
      (sub_nonneg.mpr hn.2)).trans (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn.2) (by simpa)

private lemma multiples (x : ℕ) {d : ℕ} (hd : 0 < d) (g : ℕ → ℝ) :
    (∑ m ∈ Ioc 0 x with d ∣ m, g m) = ∑ a ∈ Ioc 0 (x / d), g (d * a) := by
  refine sum_nbij' (fun m => m / d) (fun a => d * a) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm, h⟩ := mem_filter.mp hm
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp hm).1 h) hd,
      Nat.div_le_div_right (mem_Ioc.mp hm).2⟩
  · intro a ha
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd (mem_Ioc.mp ha).1,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp (mem_Ioc.mp ha).2⟩,
      dvd_mul_right _ _⟩
  · exact fun _ hm => Nat.mul_div_cancel' (mem_filter.mp hm).2
  · exact fun _ _ => Nat.mul_div_cancel_left _ hd
  · exact fun _ hm => congrArg g (Nat.mul_div_cancel' (mem_filter.mp hm).2).symm

private lemma weighted_identity (D x : ℕ) (c : ℕ → ℝ) :
    (∑ m ∈ Ioc 0 x, (1 - (liouville m : ℝ)) * weight D c m) =
      (∑ d ∈ Ioc 0 D, c d * ((x / d : ℕ) : ℝ)) -
      ∑ d ∈ Ioc 0 D, c d * (liouville d : ℝ) * liouvilleSum (x / d) := by
  simp only [weight, mul_sum, mul_ite, mul_zero]
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter, multiples _ (mem_Ioc.mp hd).1]
  simp only [liouville_apply_mul, Int.cast_mul, sub_mul, one_mul, sum_sub_distrib,
    sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, liouvilleSum, mul_sum]
  exact congrArg₂ (· - ·) (mul_comm ..) (sum_congr rfl fun _ _ => by ring)

private lemma floor_one (x : ℕ) {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : |a| ≤ 1) :
    ((x : ℝ) + 1) * (a / d) ≤ a * ((x / d : ℕ) : ℝ) + 1 := by
  have h₀ : (x : ℝ) + 1 ≤ (d : ℝ) * (((x / d : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ x hd
  have h₁ := floor_product x hd
  have h₂ : 0 ≤ ((x : ℝ) + 1) / d - ((x / d : ℕ) : ℝ) :=
    sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have h₃ : ((x : ℝ) + 1) / d - ((x / d : ℕ) : ℝ) ≤ 1 :=
    sub_le_iff_le_add.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have h₄ := (mul_le_mul_of_nonneg_right (abs_le.mp ha).2 h₂).trans ((one_mul _).le.trans h₃)
  rw [← mul_div_assoc, mul_comm _ a, mul_div_assoc]
  linarith

/-- Using x + 1 permits one-sided rounding at every subsequent summation step. -/
private lemma parity_sum (hz : 2 ≤ z) (hD : 1 ≤ D) (hc : Admissible z D c)
    {x : ℕ} (hcut : (x : ℝ) ≤ z ^ 3) :
    ((x : ℝ) + 1) * mainTerm D c ≤ 3 * D +
      ∑ d ∈ Ioc 0 D, c d * (liouville d : ℝ) * liouvilleSum (x / d) := by
  have h := sum_le_sum (s := Ioc 0 x) fun m hm =>
    pointwise hz hD hc (mem_Ioc.mp hm).1 ((Nat.cast_le.mpr (mem_Ioc.mp hm).2).trans hcut)
  have hh : {m ∈ Ioc 0 x | m ≤ D} = Ioc 0 (min x D) := by
    ext m
    simp [and_assoc]
  rw [weighted_identity, ← sum_filter, hh, sum_const, nsmul_eq_mul,
    Nat.card_Ioc, Nat.sub_zero] at h
  have h' := sum_le_sum (s := Ioc 0 D) fun d hd =>
    floor_one x (mem_Ioc.mp hd).1 (hc.1 d hd)
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero] at h'
  unfold mainTerm
  linarith only [h, h', Nat.cast_le (α := ℝ) |>.mpr (min_le_right x D)]

private lemma up_round (x : ℕ) {d : ℕ} (hd : 0 < d) :
    ((x : ℝ) + 1) * (d : ℝ)⁻¹ ≤ ((x / d : ℕ) : ℝ) + 1 := by
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast Nat.lt_mul_div_succ x hd

private lemma parity_iter (hz : 2 ≤ z) (hD : 1 ≤ D) (hc : Admissible z D c)
    (hn : 0 ≤ mainTerm D c) (L r x : ℕ) (hcut : (x : ℝ) ≤ z ^ 3) :
    ((x : ℝ) + 1) * H L ^ r * mainTerm D c ≤ 3 * D * (L : ℝ) ^ r +
      ∑ d ∈ Ioc 0 D, c d * (liouville d : ℝ) * smooth L liouvilleSum r (x / d) := by
  induction r generalizing x with
  | zero => simpa [smooth] using parity_sum hz hD hc hcut
  | succ r ih =>
    have hp := H_nonneg L
    have hu := sum_le_sum (s := Ioc 0 L) fun k hk =>
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (up_round x (mem_Ioc.mp hk).1) (pow_nonneg hp r)) hn).trans
        (ih (x / k) ((Nat.cast_le.mpr (Nat.div_le_self ..)).trans hcut))
    rw [← sum_mul, ← sum_mul, ← mul_sum, ← H, sum_add_distrib, sum_const,
      nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, sum_comm] at hu
    simp only [smooth, mul_sum]
    rw [pow_succ' (H L), ← mul_assoc, pow_succ' (L : ℝ), mul_left_comm (3 * (D : ℝ))]
    refine hu.trans (le_of_eq (congrArg₂ (· + ·) rfl ?_))
    exact sum_congr rfl fun d _ => sum_congr rfl fun k _ => by rw [div_flip x k d]

private lemma error_sum {L T r x : ℕ} (hc : Admissible z D c)
    (hT : 1 ≤ T) (hTL : T ≤ L) (hH : H L ^ r ≤ T)
    (hx : D * L ^ (2 * r) ≤ x) :
    (∑ d ∈ Ioc 0 D, c d * (liouville d : ℝ) * smooth L liouvilleSum r (x / d)) ≤
    H D * (10 * H T) ^ r * x := by
  have hp := H_nonneg T
  rw [H, sum_mul, sum_mul]
  refine sum_le_sum fun d hd => ?_
  have h₀ := (mem_Ioc.mp hd).1
  have h₁ : L ^ (2 * r) ≤ x / d := (Nat.le_div_iff_mul_le h₀).mpr <|
    (by rw [mul_comm]; exact (Nat.mul_le_mul_right _ (mem_Ioc.mp hd).2).trans hx)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, liouville_unit h₀, mul_one]
  have h₂ := mul_le_mul (hc.1 d hd) (smoothed_liouville hT hTL hH h₁)
    (abs_nonneg _) zero_le_one
  rw [one_mul] at h₂
  exact h₂.trans <| (mul_le_mul_of_nonneg_left (div_le x h₀)
    (by positivity : 0 ≤ (10 * H T) ^ r)).trans (le_of_eq (by ring))

/-- A finite upper bound with two freely chosen lengths and an arbitrary iteration count. -/
theorem finite_obstruction {z : ℝ} {D L T r : ℕ} {c : ℕ → ℝ}
    (hz : 2 ≤ z) (hD : 1 ≤ D) (hc : Admissible z D c)
    (hT : 1 ≤ T) (hTL : T ≤ L) (hH : H L ^ r ≤ T)
    (hcut : (D : ℝ) * (L : ℝ) ^ (2 * r) ≤ z ^ 3) :
    H L ^ r * mainTerm D c ≤ 3 + H D * (10 * H T) ^ r := by
  have hL := hT.trans hTL
  have hℓ := H_nonneg L
  have hδ := H_nonneg D
  have ht := H_nonneg T
  rcases le_total (mainTerm D c) 0 with hn | hn
  · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hℓ _) hn).trans (by positivity)
  let x := D * L ^ (2 * r)
  have hx : (x : ℝ) ≤ z ^ 3 := by simpa [x] using hcut
  have hx' : 0 < (x : ℝ) := by unfold x; positivity
  have h₁ := parity_iter hz hD hc hn L r x hx
  have h₂ := error_sum hc hT hTL hH (le_rfl : D * L ^ (2 * r) ≤ x)
  have h₃ : (D : ℝ) * (L : ℝ) ^ r ≤ x := by
    exact_mod_cast Nat.mul_le_mul_left D (Nat.pow_le_pow_right hL (by omega : r ≤ 2 * r))
  apply le_of_mul_le_mul_right _ hx'
  linarith only [h₁, h₂, h₃, mul_nonneg (pow_nonneg hℓ r) hn]

end DivisorWeights

section Bounds

open Real
variable {z κ A : ℝ} {D : ℕ} {c : ℕ → ℝ}

private lemma harmonic_cap (hz : 2 ≤ z)
    (hD : 1 ≤ D) (hd : (D : ℝ) ≤ z ^ (3 - κ)) (hκ : 0 < κ) :
    H D ≤ 1 + 3 * log z := by
  have hlog : 0 < log z := log_pos (by linarith)
  have h := log_le_log (by positivity : 0 < (D : ℝ)) hd
  rw [log_rpow (by linarith : 0 < z)] at h
  rw [H_harmonic]
  exact (harmonic_le_one_add_log _).trans (by nlinarith)

private lemma basic_upper (hc : Admissible z D c) : mainTerm D c ≤ H D := by
  refine sum_le_sum fun d hd => ?_
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right (abs_le.mp (hc.1 d hd)).2
    (by positivity : 0 ≤ (d : ℝ)⁻¹)).trans (one_mul _).le

private lemma floor_exp (a : ℝ) (ha : 0 ≤ a) :
    a ≤ H ⌊exp a⌋₊ ∧ H ⌊exp a⌋₊ ≤ 1 + a := by
  rw [H_harmonic]
  exact ⟨by simpa using log_le_harmonic_floor (exp a) (exp_pos a).le,
    by simpa using harmonic_floor_le_one_add_log (exp a) (one_le_exp_iff.mpr ha)⟩

private lemma cutoff (hz : 2 ≤ z) {r : ℕ} {b : ℝ}
    (hd : (D : ℝ) ≤ z ^ (3 - κ)) (hb : (2 : ℝ) * r * b ≤ κ * log z) :
    (D : ℝ) * (⌊exp b⌋₊ : ℝ) ^ (2 * r) ≤ z ^ 3 := by
  have hz' : 0 < z := by linarith
  have hu := mul_le_mul hd (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.floor_le (exp_pos b).le) (2 * r)) (by positivity) (by positivity)
  refine hu.trans ?_
  rw [rpow_def_of_pos hz', ← exp_nat_mul, ← exp_add,
    ← exp_log (pow_pos hz' 3), log_pow, exp_le_exp]
  push_cast
  linarith

private lemma enough_terms {s : ℝ} (hs : 1 ≤ s) {r : ℕ} (hr : 1 ≤ r) :
    s ^ r ≤ (⌊exp (r * (1 + log s))⌋₊ : ℝ) := by
  have h₀ : 1 ≤ s ^ r := one_le_pow₀ hs
  have h₁ : (2 : ℝ) ≤ exp r := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith [add_one_le_exp r]
  have h₂ := Nat.lt_floor_add_one (exp ((r : ℝ) * (1 + log s)))
  have h₃ : exp ((r : ℝ) * (1 + log s)) = exp r * s ^ r := by
    rw [mul_add, mul_one, exp_add, exp_nat_mul, exp_log (by linarith)]
  linarith only [h₀, h₂, h₃, mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ s ^ r)]

private lemma rescale {u w v M : ℝ} {r : ℕ} (hv : 1 ≤ v) (hw : 0 ≤ w)
    (h : 20 * v ≤ u) (hm : u ^ r * M ≤ 3 + w * (10 * v) ^ r) :
    M * 2 ^ r ≤ 3 + w := by
  have hu : 0 < u := by linarith
  have ht : (2 : ℝ) ≤ u := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos hu r)
  calc
    _ = (u ^ r * M) * 2 ^ r := by ring
    _ ≤ (3 + w * (10 * v) ^ r) * 2 ^ r :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = 3 * 2 ^ r + w * (20 * v) ^ r := by
      rw [show 20 * v=10 * v * 2 by ring, mul_pow (10 * v) 2]
      ring
    _ ≤ 3 * u ^ r + w * u ^ r := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) hw)
    _ = _ := by ring

/-- Allow a variable number of iterations. The estimate is uniform as κ decreases. -/
theorem explicit_obstruction {z κ : ℝ} {D r : ℕ} {c : ℕ → ℝ}
    (hκ : 0 < κ) (hk : κ ≤ 3) (hz : 2 ≤ z) (hD : 1 ≤ D)
    (hd : (D : ℝ) ≤ z ^ (3 - κ)) (hc : Admissible z D c)
    (hr : 80 * (r : ℝ) ^ 2 * (1 + Real.log (1 + 3 * Real.log z)) ≤ κ * Real.log z) :
    mainTerm D c * 2 ^ r ≤ 4 + 3 * Real.log z := by
  have hlog : 0 < log z := log_pos (by linarith)
  have hcap := harmonic_cap hz hD hd hκ
  rcases Nat.eq_zero_or_pos r with h | h
  · rw [h, pow_zero, mul_one]
    linarith [basic_upper hc]
  let s := 1 + 3 * log z
  let a := (r : ℝ) * (1 + log s)
  let b := 40 * a
  have hs : 1 ≤ s := by unfold s; linarith
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast h
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le hr' (le_add_of_nonneg_right (log_nonneg hs))
  have hab : a ≤ b := by unfold b; linarith
  have hcut : (2 : ℝ) * r * b ≤ κ*log z := by
    unfold b a s
    linarith
  have hbs : 1 + b ≤ s := by
    have he : b ≤ (2 : ℝ) * r * b := le_mul_of_one_le_left (by linarith) (by linarith)
    unfold s
    nlinarith
  let T := ⌊exp a⌋₊
  let L := ⌊exp b⌋₊
  have hT : 1 ≤ T := Nat.floor_pos.mpr (one_le_exp_iff.mpr (by linarith))
  have hTL : T ≤ L := Nat.floor_mono (exp_le_exp.mpr hab)
  have h₁ := floor_exp a (by linarith)
  have h₂ := floor_exp b (by linarith)
  have hH : H L ^ r ≤ T :=
    (pow_le_pow_left₀ (H_nonneg L) (h₂.2.trans hbs) _).trans (enough_terms hs h)
  have h₃ : 20 * H T ≤ H L := by
    unfold T L
    linarith [show b = 40 * a from rfl]
  exact (rescale (H_one hT) (H_nonneg D) h₃
    (finite_obstruction hz hD hc hT hTL hH (cutoff hz hd hcut))).trans (by linarith)

private lemma log_two : 0 < log 2 := log_pos (by norm_num)

private lemma choose_exponent {s : ℝ} (hs : 1 ≤ s) (hA : 0 < A) :
    ∃ r : ℕ, s ^ (A + 1) ≤ 2 ^ r ∧
      (r : ℝ) ≤ (1 + (A + 1) / log 2) * (1 + log s) := by
  let t := log s * ((A + 1) / log 2)
  have hp := log_two
  have hl := log_nonneg hs
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨⌈t⌉₊, ?_, ?_⟩
  · have h := (div_le_iff₀ hp).mp (by
      rw [mul_div_assoc]
      exact Nat.le_ceil t : log s * (A + 1) / log 2 ≤ (⌈t⌉₊ : ℝ))
    rw [rpow_def_of_pos (by linarith : 0 < s), ← exp_log (by positivity : 0 < (2 : ℝ) ^ ⌈t⌉₊),
      log_pow, exp_le_exp]
    exact h
  · have hu := Nat.ceil_lt_add_one ht
    unfold t at hu
    linarith [show 0 ≤ (A + 1) / log 2 by positivity]

/-- The fourth Taylor term of the exponential gives a fully effective cutoff. -/
private lemma parameter_room {u C : ℝ} {r : ℕ} (hκ : 0 < κ) (hlog : 0 < log z)
    (hu : u = log (1 + 3 * log z))
    (hB : 1 + 100000 * C ^ 2 / κ ≤ u)
    (hr : (r : ℝ) ≤ C * (1 + u)) :
    80 * (r : ℝ) ^ 2 * (1 + u) ≤ κ * log z := by
  have hu' : 1 ≤ u := (le_add_of_nonneg_right (by positivity : 0 ≤ 100000 * C ^ 2 / κ)).trans hB
  have hs : exp u = 1 + 3 * log z := by rw [hu, exp_log (by positivity)]
  have h₀ : 2 ≤ exp u := by linarith [add_one_le_exp u]
  have hp := pow_div_factorial_le_exp u (by linarith) 4
  norm_num [Nat.factorial] at hp
  have h₁ : u ^ 4 ≤ 144 * log z := by linarith
  have h₂ : 100000 * C ^ 2 ≤ κ * u := by
    rw [mul_comm κ u]
    exact (div_le_iff₀ hκ).mp (by linarith : 100000 * C ^ 2/κ ≤ u)
  have h₃ : 640 * C ^ 2 * u ^ 3 ≤ κ * log z := by
    have hp' : 0 ≤ u ^ 3 := by positivity
    linarith only [mul_le_mul_of_nonneg_right h₂ hp',
      mul_le_mul_of_nonneg_left h₁ hκ.le, mul_nonneg (sq_nonneg C) hp']
  calc
    _ ≤ 80 * (C * (1 + u)) ^ 2 * (1 + u) := by gcongr
    _ = 80 * C ^ 2 * (1 + u) ^ 3 := by ring
    _ ≤ 80 * C ^ 2 * (2 * u) ^ 3 := by gcongr; linarith
    _ = 640 * C ^ 2 * u ^ 3 := by ring
    _ ≤ _ := h₃

private lemma effective {z κ A : ℝ} {D : ℕ} {c : ℕ → ℝ}
    (hκ : 0 < κ) (hk : κ < 3) (hA : 0 < A) (hz : 2 ≤ z)
    (hD : 1 ≤ D) (hd : (D : ℝ) ≤ z ^ (3 - κ)) (hc : Admissible z D c) :
    mainTerm D c ≤ 4 * exp ((1 + 100000 * (1 + (A + 1) / log 2) ^ 2 / κ) * (A + 1)) *
      (log z) ^ (-A) := by
  let s := 1 + 3 * log z
  let C := 1 + (A + 1) / log 2
  let B := 1 + 100000 * C ^ 2 / κ
  have hlog : 0 < log z := log_pos (by linarith)
  have hs : 1 ≤ s := by unfold s; linarith
  have hs' : 0 < s := by linarith
  have hB : 0 ≤ B := by unfold B; positivity
  have hE : 1 ≤ exp (B * (A + 1)) := one_le_exp_iff.mpr (by positivity)
  have hcap : mainTerm D c ≤ s := (basic_upper hc).trans (harmonic_cap hz hD hd hκ)
  rw [rpow_neg hlog.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  change mainTerm D c * log z ^ A ≤ 4 * exp (B * (A + 1))
  have hl : log z ^ A ≤ s ^ A :=
    rpow_le_rpow hlog.le (by unfold s; linarith) hA.le
  rcases le_total (log s) B with hsmall | hlarge
  · calc
      _ ≤ s * s ^ A := mul_le_mul hcap hl (by positivity) hs'.le
      _ = s ^ (A + 1) := by rw [rpow_add hs', rpow_one, mul_comm]
      _ ≤ exp (B * (A + 1)) := by
        rw [rpow_def_of_pos hs', exp_le_exp]
        exact mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ ≤ _ := by linarith
  · obtain ⟨r, hr, hr'⟩ := choose_exponent hs hA
    have hx := parameter_room hκ hlog rfl hlarge hr'
    have h := explicit_obstruction hκ hk.le hz hD hd hc hx
    rcases le_total (mainTerm D c) 0 with hn | hn
    · exact (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)).trans (by positivity)
    have hu : mainTerm D c * s ^ A ≤ 4 := by
      apply le_of_mul_le_mul_right _ hs'
      rw [mul_assoc, show s ^ A * s = s ^ (A + 1) by rw [rpow_add hs', rpow_one]]
      refine ((mul_le_mul_of_nonneg_left hr hn).trans h).trans ?_
      unfold s
      linarith
    exact (mul_le_mul_of_nonneg_left hl hn).trans (hu.trans (by linarith))

private lemma log_gap (hz : 2 ≤ z) (hD : 1 ≤ D)
    {B : ℝ} (hB : 0 < B) (h : (D : ℝ) * exp B ≤ z ^ 3) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 3 ∧ (D : ℝ) ≤ z ^ (3-κ) ∧ B = κ * log z := by
  have hlog : 0 < log z := log_pos (by linarith)
  have hpos : 0 < z := by linarith
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hp := log_le_log (by positivity : (0 : ℝ) < D * exp B) h
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow, Nat.cast_ofNat] at hp
  refine ⟨B / log z, by positivity, (div_le_iff₀ hlog).mpr ?_, ?_,
    (div_mul_cancel₀ B hlog.ne').symm⟩
  · linarith [log_nonneg hd']
  · rw [rpow_def_of_pos hpos, ← log_le_iff_le_exp (by positivity : (0 : ℝ) < D),
      mul_sub, mul_div_cancel₀ _ hlog.ne']
    linarith

/-- A main term as large as a fixed reciprocal power of log z forces the level
to be within an explicit factor of the cubic threshold. -/
theorem necessary_level {z A : ℝ} {D : ℕ} {c : ℕ → ℝ} (hz : 2 ≤ z) (hA : 0 < A)
    (hD : 1 ≤ D) (hc : Admissible z D c) (hlow : (Real.log z) ^ (-A) ≤ mainTerm D c) :
    z ^ 3 < D * Real.exp (80 * (3 + (A + 1) / Real.log 2) ^ 2 *
      (1 + Real.log (1 + 3 * Real.log z)) ^ 3) := by
  let s := 1 + 3 * log z
  let C := 3 + (A + 1) / log 2
  have hlog : 0 < log z := log_pos (by linarith)
  have hs : 1 < s := by unfold s; linarith
  have hs' : 0 < s := by linarith
  have hu := log_pos hs
  have hp := log_two
  have hC : 0 < C := by unfold C; positivity
  by_contra! hd
  obtain ⟨κ, hκ, hk, hle, hgap⟩ := log_gap hz hD
    (by positivity : 0 < 80 * C ^ 2 * (1 + log s) ^ 3) hd
  obtain ⟨r, hr, hr'⟩ := choose_exponent hs.le hA
  have hh : ((r + 2 : ℕ) : ℝ) ≤ C * (1 + log s) := by
    unfold C
    push_cast
    linarith
  have hlim : 80 * ((r + 2 : ℕ) : ℝ) ^ 2 * (1 + log s) ≤ κ * log z := by
    rw [← hgap, show 80 * C ^ 2 * (1 + log s) ^ 3 =
      80 * (C * (1 + log s)) ^ 2 * (1 + log s) by ring]
    gcongr
  have h := explicit_obstruction hκ hk hz hD hle hc hlim
  have hn := (show 0 < (log z) ^ (-A) by positivity).trans_le hlow
  rw [rpow_neg hlog.le, inv_eq_one_div, div_le_iff₀ (by positivity)] at hlow
  have hl : 1 ≤ mainTerm D c * s ^ A := hlow.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hlog.le (by unfold s; linarith) hA.le) hn.le)
  have he : 4 * s ≤ mainTerm D c * 2 ^ (r + 2) := by
    calc
      _ ≤ 4 * s * (mainTerm D c * s ^ A) := le_mul_of_one_le_right (by positivity) hl
      _ = mainTerm D c * (s ^ (A + 1) * 4) := by rw [rpow_add hs', rpow_one]; ring
      _ ≤ mainTerm D c * (2 ^ r * 4) := by gcongr
      _ = _ := by rw [pow_add]; ring
  unfold s at he
  linarith

/-- The one-sided obstruction in the preprint appendix, with a real cutoff D′. -/
theorem parity_obstruction (κ A : ℝ) (hκ : 0 < κ) (hk : κ < 3) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ), 2 ≤ z → ∀ (D' : ℝ), 1 ≤ D' →
    D' ≤ z ^ (3 - κ) → ∀ c : ℕ → ℝ, Admissible z ⌊D'⌋₊ c →
    mainTerm ⌊D'⌋₊ c ≤ C * (Real.log z) ^ (-A) := by
  exact ⟨4 * exp ((1 + 100000 * (1 + (A + 1) / log 2) ^ 2 / κ) * (A + 1)),
    by positivity, fun _ hz _ hD hd _ hc => effective hκ hk hA hz (Nat.floor_pos.mpr hD)
      ((Nat.floor_le (zero_le_one.trans hD)).trans hd) hc⟩

end Bounds

end RoughParity
