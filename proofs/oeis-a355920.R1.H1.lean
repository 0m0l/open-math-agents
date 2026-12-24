import OMAReductions.R_oeis_a355920_R1
import Mathlib

namespace OMA.S_oeis_a355920_H1

open scoped BigOperators

private noncomputable def e (p : ℕ) (t : ZMod p) : ℂ :=
  Complex.exp (((2 * Real.pi * (t.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma e_zero (p : ℕ) [NeZero p] : e p 0 = 1 := by
  simp [e]

private lemma norm_e (p : ℕ) (t : ZMod p) : ‖e p t‖ = 1 := by
  simpa [e] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (t.val : ℝ) / (p : ℝ))

private lemma e_add (p : ℕ) [NeZero p] (t₁ t₂ : ZMod p) :
    e p (t₁ + t₂) = e p t₁ * e p t₂ := by
  unfold e
  rw [← Complex.exp_add]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hdiv : (t₁ + t₂).val + p * ((t₁.val + t₂.val) / p) = t₁.val + t₂.val := by
    rw [ZMod.val_add, add_comm, Nat.div_add_mod]
  have hcast : ((t₁.val : ℂ) + (t₂.val : ℂ)) =
      (((t₁ + t₂).val : ℂ) + (p : ℂ) * (((t₁.val + t₂.val) / p : ℕ) : ℂ)) := by
    exact_mod_cast hdiv.symm
  have hexp :
      (((2 * Real.pi * (t₁.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) +
      (((2 * Real.pi * (t₂.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * ((t₁ + t₂).val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) +
      (((t₁.val + t₂.val) / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    have h1 :
        2 * (Real.pi : ℂ) * (t₁.val : ℂ) / (p : ℂ) * Complex.I +
        2 * (Real.pi : ℂ) * (t₂.val : ℂ) / (p : ℂ) * Complex.I =
        2 * (Real.pi : ℂ) * ((t₁.val : ℂ) + (t₂.val : ℂ)) / (p : ℂ) * Complex.I := by
      ring
    rw [h1, hcast]
    field_simp [hpC]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma e_neg (p : ℕ) [NeZero p] (t : ZMod p) :
    e p (-t) = star (e p t) := by
  have h1 : e p t * e p (-t) = 1 := by
    rw [← e_add, add_neg_cancel, e_zero]
  have h2 : e p t * star (e p t) = 1 := by
    rw [Complex.star_def, RCLike.mul_conj, norm_e]
    norm_num
  have hne : e p t ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma e_ne_one (p : ℕ) [NeZero p] {u : ZMod p} (hu : u ≠ 0) :
    e p u ≠ 1 := by
  unfold e
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hval_pos : (0 : ℝ) < (u.val : ℝ) := by
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h0 => hu ((ZMod.val_eq_zero u).mp h0)))
  have hval_lt : (u.val : ℝ) < (p : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt u)
  have him : 2 * Real.pi * (u.val : ℝ) / (p : ℝ) = (k : ℝ) * (2 * Real.pi) := by
    have hI := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using hI
  have hdiv : (u.val : ℝ) / (p : ℝ) = (k : ℝ) := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi
    rw [mul_div_assoc] at him
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    rw [← hdiv]
    exact div_pos hval_pos hp_pos
  have hk_lt : (k : ℝ) < 1 := by
    rw [← hdiv]
    exact (div_lt_one hp_pos).mpr hval_lt
  have hk1 : (0 : ℤ) < k := by exact_mod_cast hk_pos
  have hk2 : k < 1 := by exact_mod_cast hk_lt
  omega

private lemma sum_e_mul (p : ℕ) [NeZero p] (u : ZMod p) :
    ∑ a : ZMod p, e p (a * u) = if u = 0 then (p : ℂ) else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [e_zero, ZMod.card]
  · rw [if_neg hu]
    set T : ℂ := ∑ a : ZMod p, e p (a * u)
    have hshift : e p u * T = T := by
      dsimp [T]
      rw [Finset.mul_sum]
      calc
        ∑ a : ZMod p, e p u * e p (a * u)
            = ∑ a : ZMod p, e p ((a + 1) * u) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← e_add]
              congr 1
              ring
        _ = ∑ a : ZMod p, e p (a * u) := by
              exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ => rfl)
    have hzero : (e p u - 1) * T = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    have hne : e p u - 1 ≠ 0 := sub_ne_zero.mpr (e_ne_one p hu)
    exact (mul_eq_zero.mp hzero).resolve_left hne

private noncomputable def S (p d : ℕ) [NeZero p] (a : ZMod p) : ℂ :=
  ∑ x : ZMod p, e p (a * x ^ d)

private lemma S_zero (p d : ℕ) [NeZero p] : S p d 0 = (p : ℂ) := by
  simp [S, e_zero, ZMod.card]

private lemma S_mul_pow (p d : ℕ) [Fact p.Prime] (a : ZMod p) {y : ZMod p} (hy : y ≠ 0) :
    S p d (a * y ^ d) = S p d a := by
  unfold S
  calc
    ∑ x : ZMod p, e p (a * y ^ d * x ^ d)
        = ∑ x : ZMod p, e p (a * (y * x) ^ d) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [mul_pow, mul_assoc]
    _ = ∑ x : ZMod p, e p (a * x ^ d) := by
          exact Fintype.sum_equiv (Equiv.mulLeft₀ y hy) _ _ (fun _ => rfl)

private lemma card_pow_eq_le (p d : ℕ) [Fact p.Prime] (hd : 0 < d) (h : ZMod p) :
    (Finset.univ.filter (fun x : ZMod p => x ^ d = h)).card ≤ d := by
  let P : Polynomial (ZMod p) := Polynomial.X ^ d - Polynomial.C h
  have hcoeff : P.coeff d = 1 := by
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C, hd.ne']
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  have hdeg : P.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact Polynomial.natDegree_X_pow_le d
    · simp
  have hsub : Finset.univ.filter (fun x : ZMod p => x ^ d = h) ⊆ P.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp [P, hx]
  calc
    (Finset.univ.filter (fun x : ZMod p => x ^ d = h)).card
        ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ d := hdeg

private lemma card_pow_eq_zero (p d : ℕ) [Fact p.Prime] (hd : 0 < d) :
    (Finset.univ.filter (fun x : ZMod p => x ^ d = 0)).card = 1 := by
  have hfilt : Finset.univ.filter (fun x : ZMod p => x ^ d = 0) = {0} := by
    ext x
    simp [pow_eq_zero_iff hd.ne']
  rw [hfilt, Finset.card_singleton]

private lemma sum_norm_S_sq_le (p d : ℕ) [Fact p.Prime] (hd : 0 < d) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖S p d a‖ ^ 2 ≤
      (p : ℝ) * ((p : ℝ) - 1) * ((d : ℝ) - 1) := by
  have hparsevalC :
      ∑ a : ZMod p, ((‖S p d a‖ ^ 2 : ℝ) : ℂ) =
        (p : ℂ) * ∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ d = x ^ d)).card : ℂ) := by
    calc
      ∑ a : ZMod p, ((‖S p d a‖ ^ 2 : ℝ) : ℂ)
          = ∑ a : ZMod p, S p d a * star (S p d a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Complex.star_def, RCLike.mul_conj]
            push_cast
            rfl
      _ = ∑ a : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p, e p (a * (x ^ d - y ^ d)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [S, star_sum]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← e_neg, ← e_add]
            congr 1
            ring
      _ = ∑ x : ZMod p, ∑ y : ZMod p, ∑ a : ZMod p, e p (a * (x ^ d - y ^ d)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ y : ZMod p, (if y ^ d = x ^ d then (p : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [sum_e_mul]
            by_cases hxy : y ^ d = x ^ d
            · simp [hxy, sub_self]
            · have hsub : x ^ d - y ^ d ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
              simp [hxy, hsub]
      _ = (p : ℂ) * ∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ d = x ^ d)).card : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [Finset.sum_ite, mul_comm]
  have hparseval :
      ∑ a : ZMod p, ‖S p d a‖ ^ 2 =
        (p : ℝ) * ∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ d = x ^ d)).card : ℝ) := by
    apply Complex.ofReal_inj.mp
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] using hparsevalC
  have hcount :
      ∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ d = x ^ d)).card : ℝ) ≤
        1 + ((p : ℝ) - 1) * (d : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have h0 : ((Finset.univ.filter (fun y : ZMod p => y ^ d = (0 : ZMod p) ^ d)).card : ℝ) = 1 := by
      rw [zero_pow hd.ne', card_pow_eq_zero p d hd]
      norm_num
    rw [h0]
    have hsum :
        ∑ x ∈ Finset.univ.erase (0 : ZMod p),
          ((Finset.univ.filter (fun y : ZMod p => y ^ d = x ^ d)).card : ℝ) ≤
        ∑ _x ∈ Finset.univ.erase (0 : ZMod p), (d : ℝ) := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact_mod_cast card_pow_eq_le p d hd (x ^ d)
    have hcard : ((Finset.univ.erase (0 : ZMod p)).card : ℝ) = (p : ℝ) - 1 := by
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, Nat.cast_sub hp1]
      norm_num
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
    linarith
  have hsplit :
      ∑ a : ZMod p, ‖S p d a‖ ^ 2 =
        (p : ℝ) ^ 2 + ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖S p d a‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), S_zero]
    simp
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hmul :
      (p : ℝ) ^ 2 + ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖S p d a‖ ^ 2 ≤
        (p : ℝ) * (1 + ((p : ℝ) - 1) * (d : ℝ)) := by
    rw [← hsplit, hparseval]
    exact mul_le_mul_of_nonneg_left hcount hp_nonneg
  linarith

private lemma norm_S_le (p d : ℕ) [Fact p.Prime] (hd : 0 < d) {a : ZMod p} (ha : a ≠ 0) :
    ‖S p d a‖ ≤ (d : ℝ) * Real.sqrt (p : ℝ) := by
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let H : Finset (ZMod p) := U.image (fun y => a * y ^ d)
  have hH_sub : H ⊆ U := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    exact Finset.mem_erase.mpr ⟨mul_ne_zero ha (pow_ne_zero d hy0), Finset.mem_univ _⟩
  have hcard_U : U.card ≤ H.card * d := by
    have hfib : U.card = ∑ b ∈ H, (U.filter (fun y => a * y ^ d = b)).card :=
      Finset.card_eq_sum_card_fiberwise (fun y hy => Finset.mem_image_of_mem _ hy)
    rw [hfib]
    calc
      ∑ b ∈ H, (U.filter (fun y => a * y ^ d = b)).card
          ≤ ∑ _b ∈ H, d := by
            refine Finset.sum_le_sum fun b _ => ?_
            have hsub : U.filter (fun y => a * y ^ d = b) ⊆
                Finset.univ.filter (fun y : ZMod p => y ^ d = a⁻¹ * b) := by
              intro y hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              rw [← hy.2, inv_mul_cancel_left₀ ha]
            exact le_trans (Finset.card_le_card hsub) (card_pow_eq_le p d hd (a⁻¹ * b))
      _ = H.card * d := by simp
  have hH_sum : (H.card : ℝ) * ‖S p d a‖ ^ 2 ≤
      ∑ b ∈ U, ‖S p d b‖ ^ 2 := by
    calc
      (H.card : ℝ) * ‖S p d a‖ ^ 2
          = ∑ b ∈ H, ‖S p d b‖ ^ 2 := by
            have hconst : ∀ b ∈ H, ‖S p d b‖ ^ 2 = ‖S p d a‖ ^ 2 := by
              intro b hb
              rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
              have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
              rw [S_mul_pow p d a hy0]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ U, ‖S p d b‖ ^ 2 := by
            exact Finset.sum_le_sum_of_subset_of_nonneg hH_sub (fun _ _ _ => sq_nonneg _)
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hU_card : (U.card : ℝ) = (p : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, Nat.cast_sub hp1]
    norm_num
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    linarith
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hU_le : (p : ℝ) - 1 ≤ (H.card : ℝ) * (d : ℝ) := by
    rw [← hU_card]
    exact_mod_cast hcard_U
  have hsq_mul : ((p : ℝ) - 1) * ‖S p d a‖ ^ 2 ≤
      ((p : ℝ) - 1) * ((d : ℝ) * ((d : ℝ) - 1) * (p : ℝ)) := by
    calc
      ((p : ℝ) - 1) * ‖S p d a‖ ^ 2
          ≤ ((H.card : ℝ) * (d : ℝ)) * ‖S p d a‖ ^ 2 := by
            exact mul_le_mul_of_nonneg_right hU_le (sq_nonneg _)
      _ = (d : ℝ) * ((H.card : ℝ) * ‖S p d a‖ ^ 2) := by ring
      _ ≤ (d : ℝ) * ∑ b ∈ U, ‖S p d b‖ ^ 2 := by
            exact mul_le_mul_of_nonneg_left hH_sum hd_nonneg
      _ ≤ (d : ℝ) * ((p : ℝ) * ((p : ℝ) - 1) * ((d : ℝ) - 1)) := by
            exact mul_le_mul_of_nonneg_left (sum_norm_S_sq_le p d hd) hd_nonneg
      _ = ((p : ℝ) - 1) * ((d : ℝ) * ((d : ℝ) - 1) * (p : ℝ)) := by ring
  have hsq : ‖S p d a‖ ^ 2 ≤ ((d : ℝ) * Real.sqrt (p : ℝ)) ^ 2 := by
    have h1 : ‖S p d a‖ ^ 2 ≤ (d : ℝ) * ((d : ℝ) - 1) * (p : ℝ) :=
      le_of_mul_le_mul_left hsq_mul hp_sub_pos
    have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have h2 : ((d : ℝ) * Real.sqrt (p : ℝ)) ^ 2 = (d : ℝ) ^ 2 * (p : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hp_nonneg]
    rw [h2]
    nlinarith
  have hrhs_nonneg : (0 : ℝ) ≤ (d : ℝ) * Real.sqrt (p : ℝ) := by positivity
  nlinarith [norm_nonneg (S p d a)]

private lemma prime_le_pow_four {d p : ℕ} (hd : 3 ≤ d) (hp : p.Prime)
    (r : ZMod p) (hr : ∀ x y : ZMod p, x ^ d + y ^ d ≠ r) :
    p ≤ d ^ 4 := by
  let : Fact p.Prime := ⟨hp⟩
  have hd_pos : 0 < d := by omega
  have hr0 : r ≠ 0 := by
    intro h0
    apply hr 0 0
    simp [h0, zero_pow hd_pos.ne']
  by_contra hlt
  have hlt : d ^ 4 < p := Nat.lt_of_not_ge hlt
  let U : Finset (ZMod p) := Finset.univ.erase 0
  have horth : ∑ a : ZMod p, (S p d a) ^ 2 * e p (-(a * r)) = 0 := by
    calc
      ∑ a : ZMod p, (S p d a) ^ 2 * e p (-(a * r))
          = ∑ a : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
              e p (a * (x ^ d + y ^ d - r)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [← e_add, ← e_add]
            congr 1
            ring
      _ = ∑ x : ZMod p, ∑ y : ZMod p, ∑ a : ZMod p,
            e p (a * (x ^ d + y ^ d - r)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ y : ZMod p, (0 : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [sum_e_mul, if_neg (sub_ne_zero.mpr (hr x y))]
      _ = 0 := by simp
  have hsum_U : ∑ a ∈ U, (S p d a) ^ 2 * e p (-(a * r)) = -((p : ℂ) ^ 2) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun a : ZMod p => (S p d a) ^ 2 * e p (-(a * r))) (Finset.mem_univ (0 : ZMod p))
    rw [horth, S_zero, zero_mul, neg_zero, e_zero, mul_one] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  have hshift : ∀ y ∈ U,
      ∑ a ∈ U, (S p d a) ^ 2 * e p (-(a * r)) =
      ∑ a ∈ U, (S p d a) ^ 2 * e p (-(a * r) * y ^ d) := by
    intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    have hyd : y ^ d ≠ 0 := pow_ne_zero d hy0
    symm
    refine Finset.sum_bij (fun a _ => a * y ^ d) ?_ ?_ ?_ ?_
    · intro a ha
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      exact Finset.mem_erase.mpr ⟨mul_ne_zero ha0 hyd, Finset.mem_univ _⟩
    · intro a₁ _ a₂ _ h
      exact mul_right_cancel₀ hyd h
    · intro b hb
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      refine ⟨b * (y ^ d)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hb0 (inv_ne_zero hyd), Finset.mem_univ _⟩, ?_⟩
      rw [mul_assoc, inv_mul_cancel₀ hyd, mul_one]
    · intro a _
      rw [S_mul_pow p d a hy0]
      congr 2
      ring
  have havg :
      (U.card : ℂ) * (-(p : ℂ) ^ 2) =
        ∑ a ∈ U, (S p d a) ^ 2 * (S p d (-(a * r)) - 1) := by
    calc
      (U.card : ℂ) * (-(p : ℂ) ^ 2)
          = ∑ _y ∈ U, ∑ a ∈ U, (S p d a) ^ 2 * e p (-(a * r)) := by
            rw [hsum_U, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ y ∈ U, ∑ a ∈ U, (S p d a) ^ 2 * e p (-(a * r) * y ^ d) := by
            exact Finset.sum_congr rfl fun y hy => hshift y hy
      _ = ∑ a ∈ U, (S p d a) ^ 2 * ∑ y ∈ U, e p (-(a * r) * y ^ d) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ a ∈ U, (S p d a) ^ 2 * (S p d (-(a * r)) - 1) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1
            have hS := Finset.add_sum_erase Finset.univ
              (fun y : ZMod p => e p (-(a * r) * y ^ d)) (Finset.mem_univ (0 : ZMod p))
            rw [zero_pow hd_pos.ne', mul_zero, e_zero] at hS
            exact eq_sub_of_add_eq' (by simpa [S, U] using hS)
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hU_card : (U.card : ℝ) = (p : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, Nat.cast_sub hp1]
    norm_num
  have hnorm_lhs : ‖(U.card : ℂ) * (-(p : ℂ) ^ 2)‖ = ((p : ℝ) - 1) * (p : ℝ) ^ 2 := by
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_natCast, Complex.norm_natCast, hU_card]
  have hbound : ((p : ℝ) - 1) * (p : ℝ) ^ 2 ≤
      ((p : ℝ) * ((p : ℝ) - 1) * ((d : ℝ) - 1)) * ((d : ℝ) * Real.sqrt (p : ℝ) + 1) := by
    calc
      ((p : ℝ) - 1) * (p : ℝ) ^ 2
          = ‖∑ a ∈ U, (S p d a) ^ 2 * (S p d (-(a * r)) - 1)‖ := by
            rw [← havg, hnorm_lhs]
      _ ≤ ∑ a ∈ U, ‖(S p d a) ^ 2 * (S p d (-(a * r)) - 1)‖ := norm_sum_le _ _
      _ = ∑ a ∈ U, ‖S p d a‖ ^ 2 * ‖S p d (-(a * r)) - 1‖ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [norm_mul, norm_pow]
      _ ≤ ∑ a ∈ U, ‖S p d a‖ ^ 2 * ((d : ℝ) * Real.sqrt (p : ℝ) + 1) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
            have har0 : -(a * r) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ha0 hr0)
            have h1 : ‖S p d (-(a * r)) - 1‖ ≤ (d : ℝ) * Real.sqrt (p : ℝ) + 1 := by
              calc
                ‖S p d (-(a * r)) - 1‖
                    ≤ ‖S p d (-(a * r))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                _ ≤ (d : ℝ) * Real.sqrt (p : ℝ) + 1 := by
                    rw [norm_one]
                    linarith [norm_S_le p d hd_pos har0]
            exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (∑ a ∈ U, ‖S p d a‖ ^ 2) * ((d : ℝ) * Real.sqrt (p : ℝ) + 1) := by
            rw [Finset.sum_mul]
      _ ≤ ((p : ℝ) * ((p : ℝ) - 1) * ((d : ℝ) - 1)) * ((d : ℝ) * Real.sqrt (p : ℝ) + 1) := by
            have hpos : (0 : ℝ) ≤ (d : ℝ) * Real.sqrt (p : ℝ) + 1 := by positivity
            exact mul_le_mul_of_nonneg_right (sum_norm_S_sq_le p d hd_pos) hpos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hcancel : (p : ℝ) ≤ ((d : ℝ) - 1) * ((d : ℝ) * Real.sqrt (p : ℝ) + 1) := by
    have hmul : ((p : ℝ) * ((p : ℝ) - 1)) * (p : ℝ) ≤
        ((p : ℝ) * ((p : ℝ) - 1)) * (((d : ℝ) - 1) * ((d : ℝ) * Real.sqrt (p : ℝ) + 1)) := by
      linarith
    exact le_of_mul_le_mul_left hmul (mul_pos hp_pos hp_sub_pos)
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hltR : (d : ℝ) ^ 4 < (p : ℝ) := by exact_mod_cast hlt
  set s : ℝ := Real.sqrt (p : ℝ)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  have hd2_lt_s : (d : ℝ) ^ 2 < s := by
    nlinarith [sq_nonneg (s - (d : ℝ) ^ 2)]
  nlinarith

end OMA.S_oeis_a355920_H1

theorem OMA.solution : OMA.R_oeis_a355920_R1.H1 := by
  intro d hd
  refine ⟨d ^ 4, ?_⟩
  rintro p ⟨⟨hp, r, hr⟩, _⟩
  exact OMA.S_oeis_a355920_H1.prime_le_pow_four hd hp r hr
