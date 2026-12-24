import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R1_H3_R31_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R1.H1.R1.H3.R31.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R1.H1.R1.H3.R31.H2.R2
-- Credit: @zepedroc
-- H1 := ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p → ZMod p)     (τ : ℝ), (∀ x, |f x| ≤ 1) → 0 < τ →     let weight (h k z : ZMod p) : ℝ :=       ‖∑ x : ZMod p, ((f x * f (x + h) * f (x + k) * f (x + h + k) : ℝ) : ℂ) *         Complex.exp (2 * π * Complex.I * (((x * z).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2     (p : ℝ) ^ 4 * (4 * τ) ≤ ∑ h : ZMod p, ∑ k : ZMod p, weight h k (ξ h k) →     ∃ S : Finset (ZMod p), τ * (p : ℝ) ≤ (S.card : ℝ) ∧       ∀ h ∈ S, ∃ Γ : Finset (ZMod p × ZMod p),         τ * (p : ℝ) ≤ (Γ.card : ℝ) ∧ (Γ.card : ℝ) ≤ (p : ℝ) ∧         (∀ r ∈ Γ, r.2 = ξ h r.1 ∧ τ * (p : ℝ) ^ 2 ≤ weight h r.1 r.2) ∧         τ ^ 4 * (p : ℝ) ^ 3 ≤           ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter             (fun r => r.1.1 + r.1.2 = r.2.1 + r.2.2)).card : ℝ)

/-
Masked derivative graph energy, after W. T. Gowers, A new proof of the theorem of Szemeredi for
arithmetic progressions of length four (1998).

Fix h and put g(x) = f(x) f(x+h), so that weight h k z = |A g k z|^2 with
A g k t = sum_x g(x) g(x+k) e(x t) and e(t) = exp(2 pi i t.val / p).
1. Every weight is at most p^2. With a_h = sum_k weight h k (xi h k) <= p^3 and
   S = {h : 2 tau p^3 <= a_h}, the mass bound 4 tau p^4 <= sum_h a_h gives |S| >= 2 tau p.
2. For h in S let K = {k : tau p^2 <= weight h k (xi h k)} and let Gamma be the image of K under
   k -> (k, xi h k). Then sum_{k in K} weight >= tau p^3, hence tau p <= |K| = |Gamma| <= p.
3. Masked Gowers lemma (partB below): (sum_{k in K} |A g k (phi k)|^2)^4 <= p^9 * Q, where Q is
   the number of additive quadruples of Gamma. Hence Q >= tau^4 p^12 / p^9 = tau^4 p^3.

Credit. The lemmas e, e_add, e_conj, e_norm, e_sum, e_exp, normsq_cast, norm_sq_expand,
sum_norm_sq_char, sum_shift, sum_one_le, A, B2, B3, D_shift are copied, and mB1, mB4, mB5, mB7,
final_alg, partB are adapted to a mask K, from the proof of the unmasked estimate (namespace
U3SpectralStep, lemma partB) in
proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R2.H1.R3.H3.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R2.H1.R3.H3.lean
That file carries no Credit line. Its git history on main names three commit authors: Alden
Markowski (9 Dec 2026, the 468 line version adapted here), oneski (7 Dec 2026, a longer version)
and Jacob Gadikian (1 Dec 2026, the first proof).
The changes for the mask: coefficients c_k = 1_K(k) conj(A g k (phi k)) in the first
Cauchy-Schwarz step, the factor 1_K(k) 1_K(l) kept on the cross terms, real weights
w_i = 1_K(i) 1_K(i+m) in the orthogonality step, and a count of the surviving quadruples by an
injection into Gamma^4.
-/

open Complex Finset
open scoped ComplexConjugate

namespace GowersMask

variable {p : ℕ} [NeZero p]

noncomputable def e (t : ZMod p) : ℂ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ) t

lemma e_add (a b : ZMod p) : e (a + b) = e a * e b := AddChar.map_add_eq_mul _ a b

lemma e_conj (a : ZMod p) : conj (e a) = e (-a) := (AddChar.map_neg_eq_conj _ a).symm

lemma e_norm (a : ZMod p) : ‖e a‖ = 1 := AddChar.norm_apply _ a

lemma e_sum (b : ZMod p) : ∑ x : ZMod p, e (b * x) = if b = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) b
    (ZMod.isPrimitive_stdAddChar p)
  simp only [ZMod.card] at h
  unfold e
  simp_rw [mul_comm b]
  rw [h]
  split_ifs <;> simp

lemma e_exp (t : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) = e t := by
  unfold e; rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma normsq_cast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [mul_conj, normSq_eq_norm_sq]

/-- Expansion of a squared exponential sum with real weights. -/
lemma norm_sq_expand {ι : Type*} [Fintype ι] (w : ι → ℝ) (u : ι → ZMod p) (d : ZMod p) :
    ((‖∑ i, (w i : ℂ) * e (u i * d)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, ((w i * w j : ℝ) : ℂ) * e ((u i - u j) * d) := by
  rw [normsq_cast, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [map_mul, Complex.conj_ofReal, e_conj, sub_mul, sub_eq_add_neg, ← neg_mul, e_add]
  push_cast; ring

lemma sum_norm_sq_char {ι : Type*} [Fintype ι] (w : ι → ℝ) (u : ι → ZMod p) :
    ∑ d : ZMod p, ‖∑ i, (w i : ℂ) * e (u i * d)‖ ^ 2 =
      (p : ℝ) * ∑ i, ∑ j, (if u i = u j then w i * w j else 0) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [norm_sq_expand]
  calc ∑ d : ZMod p, ∑ i, ∑ j, ((w i * w j : ℝ) : ℂ) * e ((u i - u j) * d)
      = ∑ i, ∑ j, ∑ d : ZMod p, ((w i * w j : ℝ) : ℂ) * e ((u i - u j) * d) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i, ∑ j, ((w i * w j : ℝ) : ℂ) * (if u i - u j = 0 then (p : ℂ) else 0) := by
        simp_rw [← Finset.mul_sum, e_sum]
    _ = (((p : ℝ) * ∑ i, ∑ j, (if u i = u j then w i * w j else 0) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h : u i = u j
        · simp [h]; ring
        · have hne : u i - u j ≠ 0 := sub_ne_zero.mpr h
          simp [h, hne]

lemma sum_shift {M : Type*} [AddCommMonoid M] (c : ZMod p) (f : ZMod p → M) :
    ∑ x, f x = ∑ x, f (c + x) := (Equiv.sum_comp (Equiv.addLeft c) f).symm

lemma sum_one_le (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) : ∑ x, g x ^ 2 ≤ (p : ℝ) := by
  calc ∑ x, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => (sq_le_one_iff_abs_le_one _).mpr (hg x)
    _ = (p : ℝ) := by simp [Finset.card_univ, ZMod.card]

/-- The twisted autocorrelation sums. -/
noncomputable def A (f : ZMod p → ℝ) (h θ : ZMod p) : ℂ :=
  ∑ x, ((f x * f (x + h) : ℝ) : ℂ) * e (x * θ)

lemma B2 (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (c : ZMod p → ℂ) :
    ∑ x, ‖∑ h, (f (x + h) : ℂ) * c h * e (x * ξ h)‖ ^ 2 ≤
      ∑ h, ∑ l, ‖c h‖ * ‖c l‖ *
        ‖∑ x, ((f (x + h) * f (x + l) : ℝ) : ℂ) * e (x * (ξ h - ξ l))‖ := by
  set X := ∑ x, ‖∑ h, (f (x + h) : ℂ) * c h * e (x * ξ h)‖ ^ 2 with hXdef
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun h _ => by positivity
  have hX : (X : ℂ) = ∑ h, ∑ l, (c h * conj (c l)) *
      ∑ x, ((f (x + h) * f (x + l) : ℝ) : ℂ) * e (x * (ξ h - ξ l)) := by
    rw [hXdef, Complex.ofReal_sum]
    simp_rw [normsq_cast, map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, e_conj, mul_sub, sub_eq_add_neg, e_add]
    push_cast; ring
  have : X = ‖(X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hX0]
  rw [this, hX]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj]

lemma B3 (M : ZMod p → ℝ) (d : ZMod p → ZMod p → ℝ) :
    (∑ h, ∑ l, M h * M l * d h l) ^ 2 ≤ (∑ h, M h ^ 2) ^ 2 * ∑ h, ∑ l, d h l ^ 2 := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p × ZMod p))
    (fun r => M r.1 * M r.2) (fun r => d r.1 r.2)
  simp only [Finset.univ_product_univ.symm, Finset.sum_product] at h1
  have h2 : ∑ h, ∑ l, (M h * M l) ^ 2 = (∑ h, M h ^ 2) ^ 2 := by
    rw [sq (∑ h, M h ^ 2), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [← h2]; exact h1

lemma D_shift (f : ZMod p → ℝ) (h m θ : ZMod p) :
    ‖∑ x, ((f (x + h) * f (x + (h + m)) : ℝ) : ℂ) * e (x * θ)‖ = ‖A f m θ‖ := by
  have : ∑ x, ((f (x + h) * f (x + (h + m)) : ℝ) : ℂ) * e (x * θ) = e (-h * θ) * A f m θ := by
    unfold A
    rw [sum_shift (-h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e1 : -h + y + h = y := by ring
    have e2 : -h + y + (h + m) = y + m := by ring
    rw [e1, e2, add_mul, e_add]; ring
  rw [this, norm_mul, e_norm, one_mul]

/-- Real indicator of the mask. -/
noncomputable def ind (K : Finset (ZMod p)) (k : ZMod p) : ℝ := if k ∈ K then 1 else 0

lemma ind_nonneg (K : Finset (ZMod p)) (k : ZMod p) : 0 ≤ ind K k := by
  unfold ind; split_ifs <;> norm_num

lemma ind_mul_self (K : Finset (ZMod p)) (k : ZMod p) : ind K k * ind K k = ind K k := by
  unfold ind; split_ifs <;> norm_num

lemma sum_ind (K : Finset (ZMod p)) (F : ZMod p → ℝ) :
    ∑ k, ind K k * F k = ∑ k ∈ K, F k := by
  unfold ind
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Masked coefficients. -/
noncomputable def cK (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (K : Finset (ZMod p))
    (h : ZMod p) : ℂ := (ind K h : ℂ) * conj (A f h (ξ h))

noncomputable def SS (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (K : Finset (ZMod p)) : ℝ :=
  ∑ h, ind K h * ‖A f h (ξ h)‖ ^ 2

noncomputable def XX (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (K : Finset (ZMod p)) : ℝ :=
  ∑ x, ‖∑ h, (f (x + h) : ℂ) * cK f ξ K h * e (x * ξ h)‖ ^ 2

noncomputable def DD (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (h l : ZMod p) : ℝ :=
  ‖∑ x, ((f (x + h) * f (x + l) : ℝ) : ℂ) * e (x * (ξ h - ξ l))‖

noncomputable def YY (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (K : Finset (ZMod p)) : ℝ :=
  ∑ h, ∑ l, (ind K h * ‖A f h (ξ h)‖) * (ind K l * ‖A f l (ξ l)‖) *
    (ind K h * ind K l * DD f ξ h l)

noncomputable def TT (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (K : Finset (ZMod p)) : ℝ :=
  ∑ h, ∑ l, (ind K h * ind K l * DD f ξ h l) ^ 2

lemma SS_nonneg (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (K : Finset (ZMod p)) :
    0 ≤ SS f ξ K :=
  Finset.sum_nonneg fun h _ => mul_nonneg (ind_nonneg K h) (by positivity)

lemma XX_nonneg (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (K : Finset (ZMod p)) :
    0 ≤ XX f ξ K :=
  Finset.sum_nonneg fun h _ => by positivity

lemma TT_nonneg (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (K : Finset (ZMod p)) :
    0 ≤ TT f ξ K :=
  Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun l _ => by positivity

lemma mB1 (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p)
    (K : Finset (ZMod p)) :
    SS f ξ K ^ 2 ≤ (p : ℝ) * XX f ξ K := by
  have hS0 : 0 ≤ SS f ξ K := SS_nonneg f ξ K
  have hS : (SS f ξ K : ℂ) =
      ∑ x, (f x : ℂ) * ∑ h, (f (x + h) : ℂ) * cK f ξ K h * e (x * ξ h) := by
    calc (SS f ξ K : ℂ) = ∑ h, A f h (ξ h) * cK f ξ K h := by
          unfold SS cK
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Complex.ofReal_mul, normsq_cast]; ring
      _ = ∑ h, ∑ x, (f x : ℂ) * ((f (x + h) : ℂ) * cK f ξ K h * e (x * ξ h)) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          generalize cK f ξ K h = c
          unfold A
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          push_cast; ring
      _ = ∑ x, (f x : ℂ) * ∑ h, (f (x + h) : ℂ) * cK f ξ K h * e (x * ξ h) := by
          rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  have h1 : SS f ξ K ≤
      ∑ x, |f x| * ‖∑ h, (f (x + h) : ℂ) * cK f ξ K h * e (x * ξ h)‖ := by
    have : SS f ξ K = ‖(SS f ξ K : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS0]
    rw [this, hS]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : (∑ x, |f x| * ‖∑ h, (f (x + h) : ℂ) * cK f ξ K h * e (x * ξ h)‖) ^ 2 ≤
      (∑ x, |f x| ^ 2) * ∑ x, ‖∑ h, (f (x + h) : ℂ) * cK f ξ K h * e (x * ξ h)‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ x, |f x| ^ 2 ≤ (p : ℝ) := by
    simp_rw [sq_abs]; exact sum_one_le f hf
  calc SS f ξ K ^ 2
      ≤ (∑ x, |f x| * ‖∑ h, (f (x + h) : ℂ) * cK f ξ K h * e (x * ξ h)‖) ^ 2 :=
        pow_le_pow_left₀ hS0 h1 2
    _ ≤ (∑ x, |f x| ^ 2) * ∑ x, ‖∑ h, (f (x + h) : ℂ) * cK f ξ K h * e (x * ξ h)‖ ^ 2 := h2
    _ ≤ (p : ℝ) * XX f ξ K := by
        unfold XX
        exact mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun x _ => by positivity)

lemma mB2 (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (K : Finset (ZMod p)) :
    XX f ξ K ≤ YY f ξ K := by
  unfold XX YY
  refine (B2 f ξ (cK f ξ K)).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun l _ => ?_
  have hn : ∀ k, ‖cK f ξ K k‖ = ind K k * ‖A f k (ξ k)‖ := fun k => by
    unfold cK
    rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (ind_nonneg K k)]
  rw [hn h, hn l]
  unfold DD
  generalize ‖∑ x, ((f (x + h) * f (x + l) : ℝ) : ℂ) * e (x * (ξ h - ξ l))‖ = d
  generalize ‖A f h (ξ h)‖ = a
  generalize ‖A f l (ξ l)‖ = b
  calc ind K h * a * (ind K l * b) * d
      = (ind K h * ind K h) * a * ((ind K l * ind K l) * b) * d := by
        rw [ind_mul_self, ind_mul_self]
    _ = ind K h * a * (ind K l * b) * (ind K h * ind K l * d) := by ring

lemma mB3 (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (K : Finset (ZMod p)) :
    YY f ξ K ^ 2 ≤ SS f ξ K ^ 2 * TT f ξ K := by
  have h := B3 (fun h => ind K h * ‖A f h (ξ h)‖)
    (fun h l => ind K h * ind K l * DD f ξ h l)
  have hS : ∑ h, (ind K h * ‖A f h (ξ h)‖) ^ 2 = SS f ξ K := by
    unfold SS
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_pow, sq (ind K h), ind_mul_self]
  rw [hS] at h
  exact h

lemma mB4 (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (K : Finset (ZMod p)) :
    TT f ξ K =
      ∑ m, ∑ h, (ind K h * ind K (h + m)) * ‖A f m (ξ h - ξ (h + m))‖ ^ 2 := by
  unfold TT DD
  rw [Finset.sum_comm (f := fun m h => (ind K h * ind K (h + m)) *
    ‖A f m (ξ h - ξ (h + m))‖ ^ 2)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [sum_shift h (fun l => (ind K h * ind K l *
    ‖∑ x, ((f (x + h) * f (x + l) : ℝ) : ℂ) * e (x * (ξ h - ξ l))‖) ^ 2)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [D_shift, mul_pow, mul_pow, sq (ind K h), sq (ind K (h + m)), ind_mul_self, ind_mul_self]

lemma mB5 (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (φ : ZMod p → ZMod p) (m : ZMod p)
    (w : ZMod p → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ h, w h * ‖A f m (φ h)‖ ^ 2) ^ 2 ≤
      (p : ℝ) ^ 4 * ∑ i, ∑ j, (if φ i = φ j then w i * w j else 0) := by
  set a : ZMod p → ℝ := fun y => f y * f (y + m) with ha
  set W : ZMod p → ℂ := fun d => ∑ i, (w i : ℂ) * e (φ i * d) with hW
  set T := ∑ h, w h * ‖A f m (φ h)‖ ^ 2 with hTdef
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun h _ => mul_nonneg (hw h) (by positivity)
  have ha1 : ∀ y, |a y| ≤ 1 := fun y => by
    simp only [ha]; rw [abs_mul]; exact mul_le_one₀ (hf y) (abs_nonneg _) (hf (y + m))
  have hx : ∀ h, ((‖A f m (φ h)‖ ^ 2 : ℝ) : ℂ) =
      ∑ y, ∑ v, ((a y * a v : ℝ) : ℂ) * e ((y - v) * φ h) :=
    fun h => norm_sq_expand a (fun x => x) (φ h)
  have hTc : (T : ℂ) = ∑ y, ∑ v, ((a y * a v : ℝ) : ℂ) * W (y - v) := by
    calc (T : ℂ)
        = ∑ h, ∑ y, ∑ v, (w h : ℂ) * (((a y * a v : ℝ) : ℂ) * e ((y - v) * φ h)) := by
          rw [hTdef, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Complex.ofReal_mul, hx h, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ y, ∑ v, ∑ h, (w h : ℂ) * (((a y * a v : ℝ) : ℂ) * e ((y - v) * φ h)) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ y, ∑ v, ((a y * a v : ℝ) : ℂ) * W (y - v) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => ?_
          rw [hW, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm (y - v)]; ring
  set Sg := ∑ d, ‖W d‖ with hSg
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun d _ => norm_nonneg _
  have hT1 : T ≤ (p : ℝ) * Sg := by
    have : T = ‖(T : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hT0]
    rw [this, hTc]
    calc ‖∑ y, ∑ v, ((a y * a v : ℝ) : ℂ) * W (y - v)‖
        ≤ ∑ y, ∑ v, ‖W (y - v)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have h1 : |a y| * |a v| ≤ 1 := mul_le_one₀ (ha1 y) (abs_nonneg _) (ha1 v)
          calc |a y| * |a v| * ‖W (y - v)‖ ≤ 1 * ‖W (y - v)‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ = ‖W (y - v)‖ := one_mul _
      _ = ∑ _y : ZMod p, Sg := by
          refine Finset.sum_congr rfl fun y _ => ?_
          exact Equiv.sum_comp (Equiv.subLeft y) (fun d => ‖W d‖)
      _ = (p : ℝ) * Sg := by simp [Finset.card_univ, ZMod.card]
  have hSg2 : Sg ^ 2 ≤ (p : ℝ) * ∑ d, ‖W d‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p))) (f := fun d => ‖W d‖)
    simpa [Finset.card_univ, ZMod.card] using this
  have hpar : ∑ d, ‖W d‖ ^ 2 = (p : ℝ) * ∑ i, ∑ j, (if φ i = φ j then w i * w j else 0) :=
    sum_norm_sq_char w φ
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  calc T ^ 2 ≤ ((p : ℝ) * Sg) ^ 2 := pow_le_pow_left₀ hT0 hT1 2
    _ = (p : ℝ) ^ 2 * Sg ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) * ∑ d, ‖W d‖ ^ 2) := by gcongr
    _ = (p : ℝ) ^ 4 * ∑ i, ∑ j, (if φ i = φ j then w i * w j else 0) := by rw [hpar]; ring

lemma mB7 (ξ : ZMod p → ZMod p) (K : Finset (ZMod p)) (Γ : Finset (ZMod p × ZMod p))
    (hΓ : ∀ k ∈ K, (k, ξ k) ∈ Γ) :
    ∑ m, ∑ i, ∑ j, (if ξ i - ξ (i + m) = ξ j - ξ (j + m)
        then (ind K i * ind K (i + m)) * (ind K j * ind K (j + m)) else 0) ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
        (fun r => r.1.1 + r.1.2 = r.2.1 + r.2.2)).card : ℝ) := by
  have h1 : ∑ m, ∑ i, ∑ j, (if ξ i - ξ (i + m) = ξ j - ξ (j + m)
        then (ind K i * ind K (i + m)) * (ind K j * ind K (j + m)) else 0) =
      (((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter (fun t =>
        (t.2.1 ∈ K ∧ t.2.1 + t.1 ∈ K) ∧ (t.2.2 ∈ K ∧ t.2.2 + t.1 ∈ K) ∧
          ξ t.2.1 - ξ (t.2.1 + t.1) = ξ t.2.2 - ξ (t.2.2 + t.1))).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold ind
    by_cases c : ξ i - ξ (i + m) = ξ j - ξ (j + m) <;> by_cases a1 : i ∈ K <;>
      by_cases a2 : i + m ∈ K <;> by_cases a3 : j ∈ K <;> by_cases a4 : j + m ∈ K <;>
      simp [c, a1, a2, a3, a4]
  rw [h1]
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn
    (fun t : ZMod p × ZMod p × ZMod p =>
      (((t.2.1, ξ t.2.1), (t.2.2 + t.1, ξ (t.2.2 + t.1))),
        ((t.2.2, ξ t.2.2), (t.2.1 + t.1, ξ (t.2.1 + t.1))))) ?_ ?_)
  · intro t ht
    obtain ⟨⟨hi, him⟩, ⟨hj, hjm⟩, hc⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ?_⟩)
    · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hΓ _ hi, hΓ _ hjm⟩,
        Finset.mem_product.mpr ⟨hΓ _ hj, hΓ _ him⟩⟩
    · refine Prod.ext ?_ ?_
      · show t.2.1 + (t.2.2 + t.1) = t.2.2 + (t.2.1 + t.1)
        ring
      · show ξ t.2.1 + ξ (t.2.2 + t.1) = ξ t.2.2 + ξ (t.2.1 + t.1)
        linear_combination hc
  · rintro ⟨m, i, j⟩ _ ⟨m2, i2, j2⟩ _ hEq
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨⟨⟨hi, _⟩, ⟨hjm, _⟩⟩, ⟨hj, _⟩, _⟩ := hEq
    subst hi; subst hj
    have hm : m = m2 := add_left_cancel hjm
    subst hm
    rfl

/-- Elementary final step of the chain of inequalities. -/
lemma final_alg (P S X Y T Q : ℝ) (hP : 0 ≤ P) (hS0 : 0 ≤ S) (hX0 : 0 ≤ X) (hT0 : 0 ≤ T)
    (k1 : S ^ 2 ≤ P * X) (k2 : X ≤ Y) (k3 : Y ^ 2 ≤ S ^ 2 * T) (k4 : T ^ 2 ≤ P ^ 5 * Q) :
    S ^ 4 ≤ P ^ 9 * Q := by
  have hQ0 : 0 ≤ P ^ 5 * Q := (sq_nonneg T).trans k4
  have k5 : S ^ 4 ≤ P ^ 2 * S ^ 2 * T := by
    have hXY : X ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hX0 k2 2
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ (P * X) ^ 2 := pow_le_pow_left₀ (by positivity) k1 2
      _ = P ^ 2 * X ^ 2 := by ring
      _ ≤ P ^ 2 * Y ^ 2 := by gcongr
      _ ≤ P ^ 2 * (S ^ 2 * T) := by gcongr
      _ = P ^ 2 * S ^ 2 * T := by ring
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · rw [← h0]
    have : P ^ 9 * Q = P ^ 4 * (P ^ 5 * Q) := by ring
    rw [this]
    have h4 : (0 : ℝ) ^ 4 = 0 := by norm_num
    rw [h4]
    positivity
  · have k6 : S ^ 2 ≤ P ^ 2 * T := by
      have hS2 : 0 < S ^ 2 := by positivity
      have : S ^ 2 * S ^ 2 ≤ (P ^ 2 * T) * S ^ 2 := by
        calc S ^ 2 * S ^ 2 = S ^ 4 := by ring
          _ ≤ P ^ 2 * S ^ 2 * T := k5
          _ = (P ^ 2 * T) * S ^ 2 := by ring
      exact le_of_mul_le_mul_right this hS2
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ (P ^ 2 * T) ^ 2 := pow_le_pow_left₀ (by positivity) k6 2
      _ = P ^ 4 * T ^ 2 := by ring
      _ ≤ P ^ 4 * (P ^ 5 * Q) := by gcongr
      _ = P ^ 9 * Q := by ring

lemma partB (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p)
    (K : Finset (ZMod p)) (Γ : Finset (ZMod p × ZMod p)) (hΓ : ∀ k ∈ K, (k, ξ k) ∈ Γ) :
    (∑ h ∈ K, ‖A f h (ξ h)‖ ^ 2) ^ 4 ≤
      (p : ℝ) ^ 9 * ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
        (fun r => r.1.1 + r.1.2 = r.2.1 + r.2.2)).card : ℝ) := by
  have hSS : ∑ h ∈ K, ‖A f h (ξ h)‖ ^ 2 = SS f ξ K :=
    (sum_ind K (fun h => ‖A f h (ξ h)‖ ^ 2)).symm
  rw [hSS]
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have k4 : TT f ξ K ^ 2 ≤ (p : ℝ) ^ 5 * ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
        (fun r => r.1.1 + r.1.2 = r.2.1 + r.2.2)).card : ℝ) := by
    rw [mB4]
    have h5 : ∀ m, (∑ h, (ind K h * ind K (h + m)) * ‖A f m (ξ h - ξ (h + m))‖ ^ 2) ^ 2 ≤
        (p : ℝ) ^ 4 * ∑ i, ∑ j, (if ξ i - ξ (i + m) = ξ j - ξ (j + m)
          then (ind K i * ind K (i + m)) * (ind K j * ind K (j + m)) else 0) :=
      fun m => mB5 f hf (fun h => ξ h - ξ (h + m)) m (fun h => ind K h * ind K (h + m))
        (fun i => mul_nonneg (ind_nonneg K i) (ind_nonneg K (i + m)))
    have h6 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p)))
      (f := fun m => ∑ h, (ind K h * ind K (h + m)) * ‖A f m (ξ h - ξ (h + m))‖ ^ 2)
    simp only [Finset.card_univ, ZMod.card] at h6
    calc (∑ m, ∑ h, (ind K h * ind K (h + m)) * ‖A f m (ξ h - ξ (h + m))‖ ^ 2) ^ 2
        ≤ (p : ℝ) * ∑ m, (∑ h, (ind K h * ind K (h + m)) *
            ‖A f m (ξ h - ξ (h + m))‖ ^ 2) ^ 2 := h6
      _ ≤ (p : ℝ) * ∑ m, (p : ℝ) ^ 4 * ∑ i, ∑ j, (if ξ i - ξ (i + m) = ξ j - ξ (j + m)
          then (ind K i * ind K (i + m)) * (ind K j * ind K (j + m)) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => h5 m) hp0
      _ = (p : ℝ) ^ 5 * ∑ m, ∑ i, ∑ j, (if ξ i - ξ (i + m) = ξ j - ξ (j + m)
          then (ind K i * ind K (i + m)) * (ind K j * ind K (j + m)) else 0) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mB7 ξ K Γ hΓ) (by positivity)
  exact final_alg (p : ℝ) _ _ _ _ _ hp0 (SS_nonneg f ξ K) (XX_nonneg f ξ K) (TT_nonneg f ξ K)
    (mB1 f hf ξ K) (mB2 f ξ K) (mB3 f ξ K) k4

lemma A_norm_le (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) (k θ : ZMod p) :
    ‖A g k θ‖ ≤ (p : ℝ) := by
  unfold A
  calc ‖∑ x, ((g x * g (x + k) : ℝ) : ℂ) * e (x * θ)‖
      ≤ ∑ x : ZMod p, ‖((g x * g (x + k) : ℝ) : ℂ) * e (x * θ)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_one₀ (hg x) (abs_nonneg _) (hg (x + k))
    _ = (p : ℝ) := by simp [Finset.card_univ, ZMod.card]

lemma split_sum {ι : Type*} [Fintype ι] (a : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    ∑ i, a i ≤ ∑ i ∈ Finset.univ.filter (fun i => c ≤ a i), a i +
      (Fintype.card ι : ℝ) * c := by
  calc ∑ i, a i ≤ ∑ i, ((if c ≤ a i then a i else 0) + c) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with h
        · linarith
        · linarith [not_le.mp h]
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]

lemma weight_eq (f : ZMod p → ℝ) (h k z : ZMod p) :
    ‖∑ x : ZMod p, ((f x * f (x + h) * f (x + k) * f (x + h + k) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * z).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 =
      ‖A (fun x => f x * f (x + h)) k z‖ ^ 2 := by
  unfold A
  simp only [e_exp]
  refine congrArg (fun t : ℂ => ‖t‖ ^ 2) (Finset.sum_congr rfl fun x _ => ?_)
  have e1 : x + k + h = x + h + k := by ring
  rw [e1]
  push_cast; ring

lemma core (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p → ZMod p)
    (τ : ℝ) (hτ : 0 < τ)
    (hmass : (p : ℝ) ^ 4 * (4 * τ) ≤
      ∑ h : ZMod p, ∑ k : ZMod p, ‖A (fun x => f x * f (x + h)) k (ξ h k)‖ ^ 2) :
    ∃ S : Finset (ZMod p), τ * (p : ℝ) ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∃ Γ : Finset (ZMod p × ZMod p),
        τ * (p : ℝ) ≤ (Γ.card : ℝ) ∧ (Γ.card : ℝ) ≤ (p : ℝ) ∧
        (∀ r ∈ Γ, r.2 = ξ h r.1 ∧
          τ * (p : ℝ) ^ 2 ≤ ‖A (fun x => f x * f (x + h)) r.1 r.2‖ ^ 2) ∧
        τ ^ 4 * (p : ℝ) ^ 3 ≤
          ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
            (fun r => r.1.1 + r.1.2 = r.2.1 + r.2.2)).card : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hcard : (Fintype.card (ZMod p) : ℝ) = p := by rw [ZMod.card]
  have hg : ∀ h x, |f x * f (x + h)| ≤ 1 := fun h x => by
    rw [abs_mul]; exact mul_le_one₀ (hf x) (abs_nonneg _) (hf (x + h))
  have hwle : ∀ h k θ, ‖A (fun x => f x * f (x + h)) k θ‖ ^ 2 ≤ (p : ℝ) ^ 2 := fun h k θ =>
    pow_le_pow_left₀ (norm_nonneg _) (A_norm_le _ (hg h) k θ) 2
  obtain ⟨wt, hwt⟩ : ∃ wt : ZMod p → ZMod p → ℝ,
      ∀ h k, wt h k = ‖A (fun x => f x * f (x + h)) k (ξ h k)‖ ^ 2 := ⟨_, fun _ _ => rfl⟩
  have hwtle : ∀ h k, wt h k ≤ (p : ℝ) ^ 2 := fun h k => by rw [hwt]; exact hwle h k _
  simp only [← hwt] at hmass
  obtain ⟨a, ha⟩ : ∃ a : ZMod p → ℝ, ∀ h, a h = ∑ k : ZMod p, wt h k := ⟨_, fun _ => rfl⟩
  simp only [← ha] at hmass
  have hale : ∀ h, a h ≤ (p : ℝ) ^ 3 := fun h => by
    rw [ha]
    calc ∑ k : ZMod p, wt h k ≤ ∑ _k : ZMod p, (p : ℝ) ^ 2 :=
          Finset.sum_le_sum fun k _ => hwtle h k
      _ = (p : ℝ) ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  refine ⟨Finset.univ.filter (fun h => 2 * τ * (p : ℝ) ^ 3 ≤ a h), ?_, ?_⟩
  · have h1 := split_sum a (2 * τ * (p : ℝ) ^ 3) (by positivity)
    have h2 := Finset.sum_le_card_nsmul
      (Finset.univ.filter (fun h => 2 * τ * (p : ℝ) ^ 3 ≤ a h)) a ((p : ℝ) ^ 3)
      (fun h _ => hale h)
    rw [nsmul_eq_mul] at h2
    rw [hcard] at h1
    have h3 : (2 * τ * (p : ℝ)) * (p : ℝ) ^ 3 ≤
        ((Finset.univ.filter (fun h => 2 * τ * (p : ℝ) ^ 3 ≤ a h)).card : ℝ) * (p : ℝ) ^ 3 := by
      have e1 : (p : ℝ) ^ 4 * (4 * τ) = (2 * τ * (p : ℝ)) * (p : ℝ) ^ 3 +
          (p : ℝ) * (2 * τ * (p : ℝ) ^ 3) := by ring
      linarith
    have h4 := le_of_mul_le_mul_right h3 (by positivity : (0 : ℝ) < (p : ℝ) ^ 3)
    linarith [mul_pos hτ hp]
  · intro h hh
    have hhne : 2 * τ * (p : ℝ) ^ 3 ≤ a h := (Finset.mem_filter.mp hh).2
    obtain ⟨K, hK⟩ : ∃ K : Finset (ZMod p),
        K = Finset.univ.filter (fun k => τ * (p : ℝ) ^ 2 ≤ wt h k) := ⟨_, rfl⟩
    have hKmem : ∀ k ∈ K, τ * (p : ℝ) ^ 2 ≤ wt h k := fun k hk => by
      rw [hK] at hk; exact (Finset.mem_filter.mp hk).2
    have h1 := split_sum (fun k => wt h k) (τ * (p : ℝ) ^ 2) (by positivity)
    rw [← hK, ← ha, hcard] at h1
    have hSK : τ * (p : ℝ) ^ 3 ≤ ∑ k ∈ K, wt h k := by
      have e1 : (p : ℝ) * (τ * (p : ℝ) ^ 2) = τ * (p : ℝ) ^ 3 := by ring
      linarith
    have hKcard : τ * (p : ℝ) ≤ (K.card : ℝ) := by
      have h2 := Finset.sum_le_card_nsmul K (fun k => wt h k) ((p : ℝ) ^ 2)
        (fun k _ => hwtle h k)
      rw [nsmul_eq_mul] at h2
      have h3 : (τ * (p : ℝ)) * (p : ℝ) ^ 2 ≤ (K.card : ℝ) * (p : ℝ) ^ 2 := by
        have e1 : (τ * (p : ℝ)) * (p : ℝ) ^ 2 = τ * (p : ℝ) ^ 3 := by ring
        linarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    have hinj : Function.Injective (fun k : ZMod p => (k, ξ h k)) :=
      fun a b hab => congrArg Prod.fst hab
    refine ⟨K.image (fun k => (k, ξ h k)), ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj]
      exact hKcard
    · rw [Finset.card_image_of_injective _ hinj]
      calc (K.card : ℝ) ≤ (Fintype.card (ZMod p) : ℝ) := by
            exact_mod_cast Finset.card_le_univ K
        _ = p := hcard
    · intro r hr
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
      refine ⟨rfl, ?_⟩
      have := hKmem k hk
      rwa [hwt] at this
    · have hB := partB (fun x => f x * f (x + h)) (hg h) (ξ h) K
        (K.image (fun k => (k, ξ h k))) (fun k hk => Finset.mem_image_of_mem _ hk)
      simp only [← hwt] at hB
      have h5 : (τ * (p : ℝ) ^ 3) ^ 4 ≤ (∑ k ∈ K, wt h k) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hSK 4
      have h6 : (τ ^ 4 * (p : ℝ) ^ 3) * (p : ℝ) ^ 9 ≤
          ((((K.image (fun k => (k, ξ h k)) ×ˢ K.image (fun k => (k, ξ h k))) ×ˢ
            (K.image (fun k => (k, ξ h k)) ×ˢ K.image (fun k => (k, ξ h k)))).filter
            (fun r => r.1.1 + r.1.2 = r.2.1 + r.2.2)).card : ℝ) * (p : ℝ) ^ 9 := by
        have e1 : (τ ^ 4 * (p : ℝ) ^ 3) * (p : ℝ) ^ 9 = (τ * (p : ℝ) ^ 3) ^ 4 := by ring
        rw [e1]
        exact (h5.trans hB).trans (le_of_eq (mul_comm _ _))
      exact le_of_mul_le_mul_right h6 (by positivity)

end GowersMask

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R1_H3_R31_H2_R2.H1 := by
  intro p _ f ξ τ hf hτ weight hmass
  have hw : ∀ h k z, weight h k z = ‖GowersMask.A (fun x => f x * f (x + h)) k z‖ ^ 2 :=
    fun h k z => GowersMask.weight_eq f h k z
  simp only [hw] at hmass ⊢
  exact GowersMask.core f hf ξ τ hτ hmass
