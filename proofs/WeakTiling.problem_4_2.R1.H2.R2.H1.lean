import OMAReductions.R_WeakTiling_problem_4_2_R1_H2_R2
import Mathlib

/-!
Periodicity of weak tilings of integers (`WeakTiling.problem_4_2.R1.H2.R2.H1`), following
J. Li and R. Shi (arXiv:2611.35390) via finite unimodular spectral expansion, compact dual
orbit density, Bohr-mean Galois filtering, a perturbed harmonic minimum principle, and
Kronecker's theorem.
-/

open Finset Polynomial Filter Topology MeasureTheory
open scoped ENNReal BigOperators

namespace WeakTilingPeriodicity

/- Section 1: Bounded shift recurrence and finite unimodular expansion -/

private def BoundedZ (f : ℤ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ n : ℤ, ‖f n‖ ≤ C

private def shiftOp : Module.End ℂ (ℤ → ℂ) where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def evalShift (p : ℂ[X]) : Module.End ℂ (ℤ → ℂ) :=
  Polynomial.aeval shiftOp p

private lemma evalShift_mul (p q : ℂ[X]) (f : ℤ → ℂ) :
    evalShift (p * q) f = evalShift p (evalShift q f) := by
  simp [evalShift, map_mul, Module.End.mul_apply]

private lemma evalShift_add (p q : ℂ[X]) (f : ℤ → ℂ) :
    evalShift (p + q) f = evalShift p f + evalShift q f := by
  simp [evalShift, map_add]

private lemma shiftOp_pow_apply (k : ℕ) (f : ℤ → ℂ) (n : ℤ) :
    ((shiftOp ^ k) f) n = f (n + k) := by
  induction k generalizing f n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    change f (n + k + 1) = f (n + (k + 1 : ℕ))
    congr 1
    push_cast
    ring

private lemma evalShift_X_sub_C_apply (μ : ℂ) (f : ℤ → ℂ) (n : ℤ) :
    evalShift (X - C μ) f n = f (n + 1) - μ * f n := by
  simp [evalShift, shiftOp, map_sub, LinearMap.sub_apply]

private lemma evalShift_monomial_apply (k : ℕ) (a : ℂ) (f : ℤ → ℂ) (n : ℤ) :
    evalShift (monomial k a) f n = a * f (n + k) := by
  rw [← C_mul_X_pow_eq_monomial, evalShift_mul]
  simp [evalShift, shiftOp_pow_apply]

private lemma evalShift_bounded (p : ℂ[X]) {f : ℤ → ℂ} (hf : BoundedZ f) :
    BoundedZ (evalShift p f) := by
  obtain ⟨C, hC⟩ := hf
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨Cp, hCp⟩ := ihp
    obtain ⟨Cq, hCq⟩ := ihq
    refine ⟨Cp + Cq, fun n => ?_⟩
    rw [evalShift_add, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hCp n) (hCq n))
  | monomial k a =>
    refine ⟨‖a‖ * C, fun n => ?_⟩
    rw [evalShift_monomial_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (n + k)) (norm_nonneg a)

private lemma evalShift_coprime_split {p q : ℂ[X]} (hcop : IsCoprime p q)
    {f : ℤ → ℂ} (hf : BoundedZ f) (h0 : evalShift (p * q) f = 0) :
    ∃ f₁ f₂ : ℤ → ℂ, BoundedZ f₁ ∧ BoundedZ f₂ ∧
      evalShift p f₁ = 0 ∧ evalShift q f₂ = 0 ∧ f = f₁ + f₂ := by
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨evalShift (v * q) f, evalShift (u * p) f,
    evalShift_bounded _ hf, evalShift_bounded _ hf, ?_, ?_, ?_⟩
  · rw [← evalShift_mul, show p * (v * q) = v * (p * q) by ring, evalShift_mul, h0, map_zero]
  · rw [← evalShift_mul, show q * (u * p) = u * (p * q) by ring, evalShift_mul, h0, map_zero]
  · calc f = evalShift 1 f := by simp [evalShift]
      _ = evalShift (u * p + v * q) f := by rw [huv]
      _ = evalShift (u * p) f + evalShift (v * q) f := evalShift_add _ _ _
      _ = evalShift (v * q) f + evalShift (u * p) f := add_comm _ _

private lemma evalShift_prod_split (S : Finset ℂ) (m : ℂ → ℕ)
    {f : ℤ → ℂ} (hf : BoundedZ f)
    (h0 : evalShift (∏ μ ∈ S, (X - C μ) ^ m μ) f = 0) :
    ∃ g : ℂ → ℤ → ℂ,
      (∀ μ ∈ S, BoundedZ (g μ) ∧ evalShift ((X - C μ) ^ m μ) (g μ) = 0) ∧
      ∀ n : ℤ, f n = ∑ μ ∈ S, g μ n := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    simp only [Finset.prod_empty, evalShift, map_one, Module.End.one_apply] at h0
    exact ⟨fun _ _ => 0, by simp, fun n => by simp [h0]⟩
  | @insert μ₀ S' hμ₀ ih =>
    rw [Finset.prod_insert hμ₀] at h0
    have hcop : IsCoprime ((X - C μ₀) ^ m μ₀) (∏ μ ∈ S', (X - C μ) ^ m μ) := by
      refine IsCoprime.prod_right fun μ hμ => ?_
      have hne : μ₀ ≠ μ := fun he => hμ₀ (he ▸ hμ)
      have h1 : IsCoprime (X - C μ₀) (X - C μ) := by
        refine ⟨C ((μ - μ₀)⁻¹), -C ((μ - μ₀)⁻¹), ?_⟩
        have hsub : μ - μ₀ ≠ 0 := sub_ne_zero.mpr hne.symm
        calc C (μ - μ₀)⁻¹ * (X - C μ₀) + -C (μ - μ₀)⁻¹ * (X - C μ)
            = C (μ - μ₀)⁻¹ * C (μ - μ₀) := by rw [map_sub]; ring
          _ = C ((μ - μ₀)⁻¹ * (μ - μ₀)) := by rw [← map_mul]
          _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]
      exact (h1.pow_left).pow_right
    obtain ⟨f₁, f₂, hf₁, hf₂, h0₁, h0₂, hsum⟩ := evalShift_coprime_split hcop hf h0
    obtain ⟨g', hg', hsum'⟩ := ih hf₂ h0₂
    refine ⟨fun μ => if μ = μ₀ then f₁ else g' μ, ?_, ?_⟩
    · intro μ hμ
      rcases Finset.mem_insert.mp hμ with rfl | hμ'
      · simpa using ⟨hf₁, h0₁⟩
      · have hne : μ ≠ μ₀ := fun he => hμ₀ (he ▸ hμ')
        simpa [hne] using hg' μ hμ'
    · intro n
      rw [hsum, Pi.add_apply, Finset.sum_insert hμ₀, hsum']
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun μ hμ => ?_
      have hne : μ ≠ μ₀ := fun he => hμ₀ (he ▸ hμ)
      simp [hne]

private lemma evalShift_X_sub_C_eq_zero {μ : ℂ} (hμ : μ ≠ 0) {f : ℤ → ℂ}
    (h0 : evalShift (X - C μ) f = 0) (n : ℤ) :
    f n = f 0 * μ ^ n := by
  have hstep : ∀ k : ℤ, f (k + 1) = μ * f k := fun k => by
    have hk := congrFun h0 k
    rw [evalShift_X_sub_C_apply, Pi.zero_apply, sub_eq_zero] at hk
    exact hk
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [hstep, ih, zpow_add_one₀ hμ]
    ring
  | pred k ih =>
    have h1 := hstep (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, ih] at h1
    have h2 : μ * f (-(k : ℤ) - 1) = μ * (f 0 * μ ^ (-(k : ℤ) - 1)) := by
      rw [← h1, show -(k : ℤ) = (-(k : ℤ) - 1) + 1 by ring, zpow_add_one₀ hμ]
      ring
    exact mul_left_cancel₀ hμ h2

private lemma evalShift_X_sub_C_pow_bounded {μ : ℂ} (hμ : μ ≠ 0) (m : ℕ) :
    ∀ {f : ℤ → ℂ}, BoundedZ f → evalShift ((X - C μ) ^ m) f = 0 →
      (‖μ‖ ≠ 1 → f = 0) ∧ (‖μ‖ = 1 → ∀ n : ℤ, f n = f 0 * μ ^ n) := by
  induction m with
  | zero =>
    intro f _ h0
    simp only [pow_zero, evalShift, map_one, Module.End.one_apply] at h0
    exact ⟨fun _ => h0, fun _ n => by simp [h0]⟩
  | succ m ih =>
    intro f hf h0
    let h := evalShift (X - C μ) f
    have hh_bdd : BoundedZ h := evalShift_bounded _ hf
    have hh0 : evalShift ((X - C μ) ^ m) h = 0 := by
      dsimp [h]
      rw [← evalShift_mul, ← pow_succ, h0]
    obtain ⟨ih_ne, ih_eq⟩ := ih hh_bdd hh0
    have hlin : ∀ {g : ℤ → ℂ}, BoundedZ g → evalShift (X - C μ) g = 0 → ‖μ‖ ≠ 1 → g = 0 := by
      intro g ⟨C, hC⟩ hg0 hnorm
      have hg : ∀ n : ℤ, g n = g 0 * μ ^ n := evalShift_X_sub_C_eq_zero hμ hg0
      by_contra hne
      have hg0_ne : g 0 ≠ 0 := by
        intro hz
        apply hne
        ext n
        simp [hg n, hz]
      have hpos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0_ne
      rcases lt_or_gt_of_ne hnorm with hlt | hgt
      · have hinv : 1 < ‖μ‖⁻¹ := one_lt_inv₀ (norm_pos_iff.mpr hμ) |>.mpr hlt
        have htend : Tendsto (fun n : ℕ => (‖μ‖⁻¹) ^ n) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt hinv
        obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend (C / ‖g 0‖ + 1)).exists
        have hbn := hC (-(n : ℤ))
        rw [hg, norm_mul, norm_zpow, zpow_neg, zpow_natCast, ← inv_pow] at hbn
        have : C < ‖g 0‖ * (‖μ‖⁻¹) ^ n := by
          calc C < ‖g 0‖ * (C / ‖g 0‖ + 1) := by
                rw [mul_add, mul_div_cancel₀ _ hpos.ne', mul_one]; linarith
            _ ≤ ‖g 0‖ * (‖μ‖⁻¹) ^ n := mul_le_mul_of_nonneg_left hn hpos.le
        linarith
      · have htend : Tendsto (fun n : ℕ => ‖μ‖ ^ n) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt hgt
        obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend (C / ‖g 0‖ + 1)).exists
        have hbn := hC (n : ℤ)
        rw [hg, norm_mul, norm_zpow, zpow_natCast] at hbn
        have : C < ‖g 0‖ * ‖μ‖ ^ n := by
          calc C < ‖g 0‖ * (C / ‖g 0‖ + 1) := by
                rw [mul_add, mul_div_cancel₀ _ hpos.ne', mul_one]; linarith
            _ ≤ ‖g 0‖ * ‖μ‖ ^ n := mul_le_mul_of_nonneg_left hn hpos.le
        linarith
    constructor
    · intro hnorm
      have hhzero : evalShift (X - C μ) f = 0 := ih_ne hnorm
      exact hlin hf hhzero hnorm
    · intro hnorm
      have hh_form : ∀ n : ℤ, h n = h 0 * μ ^ n := ih_eq hnorm
      have hh0_zero : h 0 = 0 := by
        obtain ⟨C, hC⟩ := hf
        have htelesc : ∀ k : ℕ, μ ^ (-(k : ℤ)) * f k = f 0 + (k : ℂ) * (h 0 * μ⁻¹) := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            have hk : f ((k : ℤ) + 1) - μ * f k = h 0 * μ ^ (k : ℤ) := by
              have := hh_form k
              rwa [show h k = f ((k : ℤ) + 1) - μ * f k from evalShift_X_sub_C_apply μ f k] at this
            have hstep : μ ^ (-((k + 1 : ℕ) : ℤ)) * f (k + 1 : ℕ) - μ ^ (-(k : ℤ)) * f k = h 0 * μ⁻¹ := by
              have hexp : μ ^ (-((k + 1 : ℕ) : ℤ)) = μ ^ (-(k : ℤ)) * μ⁻¹ := by
                rw [show (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) + (-1 : ℤ) by push_cast; ring,
                  zpow_add₀ hμ, zpow_neg_one]
              rw [hexp]
              push_cast
              calc μ ^ (-(k : ℤ)) * μ⁻¹ * f ((k : ℤ) + 1) - μ ^ (-(k : ℤ)) * f k
                  = μ ^ (-(k : ℤ)) * μ⁻¹ * (f ((k : ℤ) + 1) - μ * f k) := by
                      rw [mul_sub]; congr 1
                      rw [mul_assoc, ← mul_assoc μ⁻¹, inv_mul_cancel₀ hμ, one_mul]
                _ = μ ^ (-(k : ℤ)) * μ⁻¹ * (h 0 * μ ^ (k : ℤ)) := by rw [hk]
                _ = h 0 * μ⁻¹ * (μ ^ (-(k : ℤ)) * μ ^ (k : ℤ)) := by ring
                _ = h 0 * μ⁻¹ := by rw [← zpow_add₀ hμ, neg_add_cancel, zpow_zero, mul_one]
            calc μ ^ (-((k + 1 : ℕ) : ℤ)) * f (k + 1 : ℕ)
                = μ ^ (-(k : ℤ)) * f k + h 0 * μ⁻¹ := eq_add_of_sub_eq' hstep
              _ = f 0 + (k : ℂ) * (h 0 * μ⁻¹) + h 0 * μ⁻¹ := by rw [ihk]
              _ = f 0 + ((k + 1 : ℕ) : ℂ) * (h 0 * μ⁻¹) := by push_cast; ring
        by_contra hne
        have hpos : 0 < ‖h 0‖ := norm_pos_iff.mpr hne
        obtain ⟨k, hk⟩ := exists_nat_gt ((C + ‖f 0‖) / ‖h 0‖)
        have htk := htelesc k
        have hnorm1 : ‖μ ^ (-(k : ℤ)) * f k‖ ≤ C := by
          rw [norm_mul, norm_zpow, hnorm, one_zpow, one_mul]
          exact hC k
        have hnorm2 : (k : ℝ) * ‖h 0‖ - ‖f 0‖ ≤ ‖f 0 + (k : ℂ) * (h 0 * μ⁻¹)‖ := by
          have htri := norm_sub_norm_le ((k : ℂ) * (h 0 * μ⁻¹)) (-f 0)
          simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_natCast, norm_inv, hnorm,
            inv_one, mul_one] at htri
          rw [add_comm] at htri
          exact htri
        rw [htk] at hnorm1
        have hlt : C + ‖f 0‖ < (k : ℝ) * ‖h 0‖ := by
          calc C + ‖f 0‖ = (C + ‖f 0‖) / ‖h 0‖ * ‖h 0‖ := (div_mul_cancel₀ _ hpos.ne').symm
            _ < (k : ℝ) * ‖h 0‖ := mul_lt_mul_of_pos_right hk hpos
        linarith
      have hhzero : evalShift (X - C μ) f = 0 := by
        ext n
        change h n = 0
        rw [hh_form n, hh0_zero, zero_mul]
      exact evalShift_X_sub_C_eq_zero hμ hhzero

private lemma multiset_map_prod_eq_finset_prod {α β : Type*} [DecidableEq α] [CommMonoid β]
    (s : Multiset α) (f : α → β) :
    (s.map f).prod = ∏ x ∈ s.toFinset, f x ^ s.count x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have h1 : f a ^ s.count a * ∏ x ∈ s.toFinset.erase a, f x ^ s.count x =
          ∏ x ∈ s.toFinset, f x ^ s.count x :=
        Finset.mul_prod_erase s.toFinset (fun x => f x ^ s.count x) ha
      have h2 : f a ^ (a ::ₘ s).count a * ∏ x ∈ s.toFinset.erase a, f x ^ (a ::ₘ s).count x =
          ∏ x ∈ s.toFinset, f x ^ (a ::ₘ s).count x :=
        Finset.mul_prod_erase s.toFinset (fun x => f x ^ (a ::ₘ s).count x) ha
      rw [← h1, ← h2, Multiset.count_cons_self, pow_succ', mul_assoc]
      congr 1
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne : x ≠ a := (Finset.mem_erase.mp hx).1
      rw [Multiset.count_cons_of_ne hne]
    · rw [Finset.prod_insert ha, Multiset.count_cons_self]
      have h0 : s.count a = 0 := Multiset.count_eq_zero.mpr (by simpa using ha)
      rw [h0, zero_add, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      rw [Multiset.count_cons_of_ne hne]

private lemma weak_tiling_expansion (A₀ : Finset ℕ) (h0 : 0 ∈ A₀) (M : ℕ)
    (hM_mem : M ∈ A₀) (hM_le : ∀ a ∈ A₀, a ≤ M)
    (x : ℤ → ℝ) (hx0 : ∀ n, 0 ≤ x n) (hx1 : ∀ n, x n ≤ 1)
    (hconv : ∀ j : ℤ, ∑ a ∈ A₀, x (j - (a : ℤ)) = 1) :
    let P_A : ℤ[X] := ∑ a ∈ A₀, X ^ a
    ∃ (Λ : Finset ℂ) (c : ℂ → ℂ),
      (∀ μ ∈ Λ, ‖μ‖ = 1 ∧ μ ≠ 1 ∧ aeval μ P_A = 0 ∧ aeval μ⁻¹ P_A = 0) ∧
      (∀ n : ℤ, (x n : ℂ) = (1 / (A₀.card : ℂ)) + ∑ μ ∈ Λ, c μ * μ ^ n) := by
  classical
  intro P_A
  let Q_A : ℤ[X] := ∑ a ∈ A₀, X ^ (M - a)
  let Q_C : ℂ[X] := Q_A.map (Int.castRingHom ℂ)
  have hQ_monic : Q_C.Monic := by
    have hQA_monic : Q_A.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff]
      have hdeg : Q_A.natDegree = M := by
        apply le_antisymm
        · refine (Polynomial.natDegree_sum_le A₀ (fun a => (X : ℤ[X]) ^ (M - a))).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le M, fun a _ => ?_⟩
          dsimp only [Function.comp_apply]
          rw [Polynomial.natDegree_X_pow]
          omega
        · refine Polynomial.le_natDegree_of_ne_zero ?_
          rw [Polynomial.finsetSum_coeff]
          have hterm : ∑ a ∈ A₀, ((X : ℤ[X]) ^ (M - a)).coeff M = 1 := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro a ha ha0
              rw [Polynomial.coeff_X_pow, if_neg]
              have := hM_le a ha
              omega
            · intro h; exact absurd h0 h
          rw [hterm]
          exact one_ne_zero
      rw [hdeg, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro a ha ha0
        rw [Polynomial.coeff_X_pow, if_neg]
        have := hM_le a ha
        omega
      · intro h; exact absurd h0 h
    exact hQA_monic.map (Int.castRingHom ℂ)
  have hQ_eval0 : Q_C.eval 0 = 1 := by
    simp only [Q_C, Q_A, Polynomial.eval_map, Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow]
    rw [Finset.sum_eq_single M]
    · simp
    · intro a ha haM
      have := hM_le a ha
      rw [zero_pow (by omega)]
    · intro h; exact absurd hM_mem h
  have hQ_eval1 : Q_C.eval 1 = (A₀.card : ℂ) := by
    simp [Q_C, Q_A, Polynomial.eval_map, Polynomial.eval₂_finsetSum]
  let v : ℤ → ℂ := fun n => (x n : ℂ) - 1 / (A₀.card : ℂ)
  have hAcard : (A₀.card : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨0, h0⟩).ne'
  have hv_bdd : BoundedZ v := by
    refine ⟨2, fun n => ?_⟩
    dsimp [v]
    calc ‖(x n : ℂ) - 1 / (A₀.card : ℂ)‖
        ≤ ‖(x n : ℂ)‖ + ‖1 / (A₀.card : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          gcongr
          · rw [Complex.norm_real, Real.norm_of_nonneg (hx0 n)]; exact hx1 n
          · rw [one_div, norm_inv, Complex.norm_natCast]
            have h1 : (1 : ℝ) ≤ A₀.card := Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
            exact inv_le_one_of_one_le₀ h1
      _ = 2 := by norm_num
  have hv_rec : evalShift Q_C v = 0 := by
    ext n
    simp only [Q_C, Q_A, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X,
      evalShift, map_sum, LinearMap.sum_apply, Finset.sum_apply, Pi.zero_apply]
    have hpow : ∀ a : ℕ, ((aeval shiftOp) ((X : ℂ[X]) ^ (M - a))) v n = v (n + (M - a : ℕ)) := fun a => by
      rw [map_pow, aeval_X, shiftOp_pow_apply]
    simp_rw [hpow]
    have hsub : ∀ a ∈ A₀, n + ((M - a : ℕ) : ℤ) = (n + M) - (a : ℤ) := fun a ha => by
      have := hM_le a ha
      omega
    calc ∑ a ∈ A₀, v (n + ((M - a : ℕ) : ℤ))
        = ∑ a ∈ A₀, ((x ((n + M) - (a : ℤ)) : ℂ) - 1 / (A₀.card : ℂ)) := by
          refine Finset.sum_congr rfl fun a ha => by rw [hsub a ha]
      _ = (∑ a ∈ A₀, (x ((n + M) - (a : ℤ)) : ℂ)) - ∑ _a ∈ A₀, (1 / (A₀.card : ℂ)) :=
          Finset.sum_sub_distrib _ _
      _ = 1 - 1 := by
          congr 1
          · exact_mod_cast hconv (n + M)
          · simp [hAcard]
      _ = 0 := sub_self 1
  have hsplits : Q_C.Splits := IsAlgClosed.splits Q_C
  have hcard_roots : Q_C.roots.card = Q_C.natDegree := Polynomial.Splits.natDegree_eq_card_roots hsplits |>.symm
  have hfact : Q_C = ∏ μ ∈ Q_C.roots.toFinset, (X - C μ) ^ Q_C.roots.count μ := by
    have hp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQ_monic hcard_roots
    calc Q_C = (Multiset.map (fun a => X - C a) Q_C.roots).prod := hp.symm
      _ = ∏ μ ∈ Q_C.roots.toFinset, (X - C μ) ^ Q_C.roots.count μ :=
          multiset_map_prod_eq_finset_prod Q_C.roots (fun a => X - C a)
  rw [hfact] at hv_rec
  obtain ⟨g, hg_prop, hg_sum⟩ := evalShift_prod_split Q_C.roots.toFinset (fun μ => Q_C.roots.count μ) hv_bdd hv_rec
  let R_unit : Finset ℂ := Q_C.roots.toFinset.filter (fun μ => ‖μ‖ = 1)
  have hR_prop : ∀ μ ∈ R_unit, ‖μ‖ = 1 ∧ μ ≠ 1 ∧ aeval μ P_A = 0 ∧ aeval μ⁻¹ P_A = 0 := by
    intro μ hμ
    simp only [R_unit, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hQ_monic.ne_zero] at hμ
    obtain ⟨hroot, hnorm⟩ := hμ
    have hμ0 : μ ≠ 0 := by intro hz; simp [hz] at hnorm
    have hμ_ne1 : μ ≠ 1 := by
      intro h1
      rw [h1, Polynomial.IsRoot.def, hQ_eval1] at hroot
      exact hAcard hroot
    have hPA_inv : aeval μ⁻¹ P_A = 0 := by
      have hQ0 : Q_C.eval μ = 0 := hroot
      have hrel : Q_C.eval μ = μ ^ M * aeval μ⁻¹ P_A := by
        simp only [Q_C, Q_A, P_A, Polynomial.eval_map, Polynomial.eval₂_finsetSum,
          Polynomial.eval₂_X_pow, map_sum, map_pow, aeval_X, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hle := hM_le a ha
        have h1 : μ ^ (M - a) * μ ^ a = μ ^ M := by rw [← pow_add, Nat.sub_add_cancel hle]
        calc μ ^ (M - a) = μ ^ M * (μ ^ a)⁻¹ := by
              rw [← h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero a hμ0), mul_one]
          _ = μ ^ M * (μ⁻¹) ^ a := by rw [inv_pow]
      rw [hrel] at hQ0
      exact (mul_eq_zero.mp hQ0).resolve_left (pow_ne_zero M hμ0)
    have hPA_self : aeval μ P_A = 0 := by
      have hconj : starRingEnd ℂ μ⁻¹ = μ := by
        have h1 : μ * starRingEnd ℂ μ = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
        have h2 : μ⁻¹ = starRingEnd ℂ μ := by
          calc μ⁻¹ = μ⁻¹ * (μ * starRingEnd ℂ μ) := by rw [h1, mul_one]
            _ = (μ⁻¹ * μ) * starRingEnd ℂ μ := by ring
            _ = starRingEnd ℂ μ := by rw [inv_mul_cancel₀ hμ0, one_mul]
        rw [h2, starRingEnd_self_apply]
      have hmap : starRingEnd ℂ (aeval μ⁻¹ P_A) = aeval (starRingEnd ℂ μ⁻¹) P_A := by
        simp [P_A, map_sum, map_pow]
      rw [← hconj, ← hmap, hPA_inv, map_zero]
    exact ⟨hnorm, hμ_ne1, hPA_self, hPA_inv⟩
  let c : ℂ → ℂ := fun μ => if μ ∈ R_unit then g μ 0 else 0
  have hx_eq : ∀ n : ℤ, (x n : ℂ) = (1 / (A₀.card : ℂ)) + ∑ μ ∈ R_unit, c μ * μ ^ n := by
    intro n
    have hv_eq : v n = ∑ μ ∈ R_unit, c μ * μ ^ n := by
      rw [hg_sum n]
      have hsplit : ∑ μ ∈ Q_C.roots.toFinset, g μ n =
          ∑ μ ∈ R_unit, g μ n + ∑ μ ∈ Q_C.roots.toFinset.filter (fun μ => ‖μ‖ ≠ 1), g μ n := by
        simpa [R_unit] using (Finset.sum_filter_add_sum_filter_not Q_C.roots.toFinset (fun μ => ‖μ‖ = 1) (fun μ => g μ n)).symm
      rw [hsplit]
      have hzero : ∑ μ ∈ Q_C.roots.toFinset.filter (fun μ => ‖μ‖ ≠ 1), g μ n = 0 := by
        refine Finset.sum_eq_zero fun μ hμ => ?_
        simp only [Finset.mem_filter] at hμ
        have hμ0 : μ ≠ 0 := by
          intro hz
          have hmem : μ ∈ Q_C.roots := Multiset.mem_toFinset.mp hμ.1
          rw [Polynomial.mem_roots hQ_monic.ne_zero, Polynomial.IsRoot.def, hz, hQ_eval0] at hmem
          exact one_ne_zero hmem
        obtain ⟨hb, h0_⟩ := hg_prop μ hμ.1
        have hgf := (evalShift_X_sub_C_pow_bounded hμ0 _ hb h0_).1 hμ.2
        rw [hgf]; rfl
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      have hμ_in : μ ∈ Q_C.roots.toFinset := (Finset.mem_filter.mp hμ).1
      have hnorm : ‖μ‖ = 1 := (Finset.mem_filter.mp hμ).2
      have hμ0 : μ ≠ 0 := by intro hz; simp [hz] at hnorm
      obtain ⟨hb, h0_⟩ := hg_prop μ hμ_in
      dsimp only [c]
      rw [if_pos hμ]
      exact (evalShift_X_sub_C_pow_bounded hμ0 _ hb h0_).2 hnorm n
    dsimp [v] at hv_eq
    linear_combination hv_eq
  exact ⟨R_unit, c, hR_prop, hx_eq⟩

/- Section 2: Compact dual group and orbit density -/

private lemma t2Space_quotient_of_isClosed {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] (K : Subgroup H) (hK : IsClosed (K : Set H)) :
    T2Space (H ⧸ K) := by
  have : K.Normal := Subgroup.normal_of_isMulCommutative K
  have : T1Space (H ⧸ K) := ⟨fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← (isQuotientMap_quotient_mk').isClosed_preimage]
    have hpre : QuotientGroup.mk ⁻¹' ({QuotientGroup.mk x} : Set (H ⧸ K)) =
        (fun y : H => x⁻¹ * y) ⁻¹' (K : Set H) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.eq, SetLike.mem_coe]
      constructor
      · intro h; simpa using K.inv_mem h
      · intro h; simpa using K.inv_mem h
    change IsClosed (QuotientGroup.mk ⁻¹' ({QuotientGroup.mk x} : Set (H ⧸ K)))
    rw [hpre]
    exact hK.preimage (continuous_const.mul continuous_id)⟩
  exact inferInstance

private def DualGroup (Γ : Subgroup Circle) : Subgroup (Γ → Circle) where
  carrier := {z : Γ → Circle | z 1 = 1 ∧ ∀ a b : Γ, z (a * b) = z a * z b}
  mul_mem' := fun {z₁ z₂} hz₁ hz₂ =>
    ⟨by simp [hz₁.1, hz₂.1], fun a b => by
      simp only [Pi.mul_apply, hz₁.2 a b, hz₂.2 a b]
      rw [mul_assoc, mul_left_comm (z₁ b), ← mul_assoc]⟩
  one_mem' := ⟨rfl, fun _ _ => (mul_one 1).symm⟩
  inv_mem' := fun {z} hz =>
    ⟨by simp [hz.1], fun a b => by
      simp only [Pi.inv_apply, hz.2 a b, mul_inv_rev, mul_comm]⟩

private lemma dualGroup_isClosed (Γ : Subgroup Circle) :
    IsClosed (DualGroup Γ : Set (Γ → Circle)) := by
  have heq : (DualGroup Γ : Set (Γ → Circle)) =
      {z : Γ → Circle | z 1 = 1} ∩ ⋂ (a : Γ) (b : Γ), {z : Γ → Circle | z (a * b) = z a * z b} := by
    ext z; simp [DualGroup]
  rw [heq]
  refine IsClosed.inter ?_ (isClosed_iInter fun a => isClosed_iInter fun b => ?_)
  · exact isClosed_eq (continuous_apply 1) continuous_const
  · exact isClosed_eq (continuous_apply (a * b)) ((continuous_apply a).mul (continuous_apply b))

private lemma dualGroup_compactSpace (Γ : Subgroup Circle) :
    CompactSpace (DualGroup Γ) :=
  isCompact_iff_compactSpace.mp (dualGroup_isClosed Γ).isCompact

private def dualInclude (Γ : Subgroup Circle) : DualGroup Γ :=
  ⟨fun γ => (γ : Circle), rfl, fun _ _ => rfl⟩

private def evalChar {Γ : Subgroup Circle} (z : DualGroup Γ) (γ : Γ) : ℂ :=
  ((z.1 γ : Circle) : ℂ)

private lemma evalChar_one {Γ : Subgroup Circle} (γ : Γ) :
    evalChar (1 : DualGroup Γ) γ = 1 := rfl

private lemma evalChar_mul {Γ : Subgroup Circle} (z₁ z₂ : DualGroup Γ) (γ : Γ) :
    evalChar (z₁ * z₂) γ = evalChar z₁ γ * evalChar z₂ γ := by
  change (((z₁.1 γ * z₂.1 γ : Circle) : ℂ)) = _
  exact Circle.coe_mul (z₁.1 γ) (z₂.1 γ)

private lemma evalChar_inv {Γ : Subgroup Circle} (z : DualGroup Γ) (γ : Γ) :
    evalChar z⁻¹ γ = (evalChar z γ)⁻¹ := by
  have h : evalChar z γ * evalChar z⁻¹ γ = 1 := by
    rw [← evalChar_mul, mul_inv_cancel, evalChar_one]
  exact eq_inv_of_mul_eq_one_right h

private lemma evalChar_pow {Γ : Subgroup Circle} (z : DualGroup Γ) (a : ℕ) (γ : Γ) :
    evalChar (z ^ a) γ = (evalChar z γ) ^ a := by
  induction a with
  | zero => rw [pow_zero, pow_zero, evalChar_one]
  | succ k ih => rw [pow_succ, pow_succ, evalChar_mul, ih]

private lemma evalChar_zpow {Γ : Subgroup Circle} (z : DualGroup Γ) (n : ℤ) (γ : Γ) :
    evalChar (z ^ n) γ = (evalChar z γ) ^ n := by
  have hne : evalChar z γ ≠ 0 := Circle.coe_ne_zero (z.1 γ)
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, zpow_zero, evalChar_one]
  | succ k ih => rw [zpow_add_one₀ hne, zpow_add_one, evalChar_mul, ih]
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = -(k : ℤ) + (-1 : ℤ) by ring, zpow_add, zpow_add₀ hne,
      zpow_neg_one, zpow_neg_one, evalChar_mul, evalChar_inv, ih]

private lemma evalChar_dualInclude {Γ : Subgroup Circle} (γ : Γ) :
    evalChar (dualInclude Γ) γ = ((γ : Circle) : ℂ) := rfl

private lemma continuous_evalChar {Γ : Subgroup Circle} (γ : Γ) :
    Continuous (fun z : DualGroup Γ => evalChar z γ) :=
  continuous_subtype_val.comp ((continuous_apply γ).comp continuous_subtype_val)

private lemma circle_coe_inv (u : Circle) : ((u⁻¹ : Circle) : ℂ) = starRingEnd ℂ (u : ℂ) := by
  have hnorm : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  have hu0 : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  have h1 : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have h2 : (u : ℂ) * ((u⁻¹ : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  exact mul_left_cancel₀ hu0 (h2.trans h1.symm)

private lemma dense_zpowers_dualInclude (Γ : Subgroup Circle) :
    Dense (Set.range (fun n : ℤ => (dualInclude Γ) ^ n)) := by
  classical
  let G := DualGroup Γ
  have : CompactSpace G := dualGroup_compactSpace Γ
  let g : G := dualInclude Γ
  let K₀ : Subgroup G := (Subgroup.zpowers g).topologicalClosure
  have hK₀_closed : IsClosed (K₀ : Set G) := Subgroup.isClosed_topologicalClosure _
  have hrange_eq : closure (Set.range (fun n : ℤ => g ^ n)) = (K₀ : Set G) := rfl
  rw [dense_iff_closure_eq, hrange_eq]
  ext z₀
  simp only [Set.mem_univ, iff_true]
  by_contra hz₀
  have : K₀.Normal := Subgroup.normal_of_isMulCommutative K₀
  have : T2Space (G ⧸ K₀) := t2Space_quotient_of_isClosed K₀ hK₀_closed
  have hne : (QuotientGroup.mk z₀ : G ⧸ K₀) ≠ (1 : G ⧸ K₀) := by
    intro h
    have hmem : z₀ ∈ K₀ := by
      have hq := QuotientGroup.eq.mp (h.trans (QuotientGroup.mk_one (N := K₀)).symm)
      simpa using K₀.inv_mem hq
    exact hz₀ hmem
  obtain ⟨φ, hφ0, hφ1, hφIcc⟩ := exists_continuous_zero_one_of_isClosed
    (s := {(1 : G ⧸ K₀)}) (t := {QuotientGroup.mk z₀})
    isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr hne.symm)
  let Ψ : C(G, ℝ) := φ.comp ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩
  have hΨ1 : Ψ 1 = 0 := by simpa [Ψ] using hφ0 (Set.mem_singleton 1)
  have hΨz0 : Ψ z₀ = 1 := by simpa [Ψ] using hφ1 (Set.mem_singleton _)
  have hΨIcc : ∀ z : G, 0 ≤ Ψ z ∧ Ψ z ≤ 1 := fun z => hφIcc (QuotientGroup.mk z)
  have hΨg : ∀ z : G, Ψ (g * z) = Ψ z := by
    intro z
    have hgK : g ∈ K₀ := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers g)
    have hq : (QuotientGroup.mk (g * z) : G ⧸ K₀) = QuotientGroup.mk z := by
      rw [QuotientGroup.eq]
      have : (g * z)⁻¹ * z = g⁻¹ := by
        rw [mul_inv_rev, mul_comm z⁻¹ g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      rw [this]
      exact K₀.inv_mem hgK
    exact congrArg φ hq
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let univPC : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : Measure G := Measure.haarMeasure univPC
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure univPC
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let χ : Γ → C(G, ℂ) := fun γ =>
    ⟨fun z => ((z.1 γ : Circle) : ℂ),
      continuous_subtype_val.comp ((continuous_apply γ).comp continuous_subtype_val)⟩
  have hχ_mul : ∀ (γ₁ γ₂ : Γ), χ (γ₁ * γ₂) = χ γ₁ * χ γ₂ := fun γ₁ γ₂ => by
    ext z; simp [χ, z.2.2 γ₁ γ₂]
  have hχ_inv : ∀ (γ : Γ), χ γ⁻¹ = star (χ γ) := fun γ => by
    ext z
    have h1 : z.1 γ⁻¹ = (z.1 γ)⁻¹ := by
      have := z.2.2 γ γ⁻¹
      rw [mul_inv_cancel, z.2.1] at this
      exact eq_inv_of_mul_eq_one_right this.symm
    change ((z.1 γ⁻¹ : Circle) : ℂ) = starRingEnd ℂ ((z.1 γ : Circle) : ℂ)
    rw [h1, circle_coe_inv]
  have hχ_one : χ 1 = 1 := by ext z; simp [χ, z.2.1]
  have hχ_shift : ∀ (γ : Γ) (z : G), χ γ (g * z) = ((γ : Circle) : ℂ) * χ γ z := fun γ z => by
    simp [χ, g, dualInclude]
  have hint_χ : ∀ γ : Γ, γ ≠ 1 → ∫ z : G, χ γ z ∂μ = 0 := by
    intro γ hγ
    have h1 : ∫ z : G, χ γ (g * z) ∂μ = ∫ z : G, χ γ z ∂μ :=
      integral_mul_left_eq_self (fun z => χ γ z) g
    have h2 : ∫ z : G, χ γ (g * z) ∂μ = ((γ : Circle) : ℂ) * ∫ z : G, χ γ z ∂μ := by
      simp_rw [hχ_shift, integral_const_mul]
    have h3 : (((γ : Circle) : ℂ) - 1) * ∫ z : G, χ γ z ∂μ = 0 := by
      rw [sub_mul, one_mul, ← h2, h1, sub_self]
    have hγne : ((γ : Circle) : ℂ) - 1 ≠ 0 := by
      intro h
      apply hγ
      apply Subtype.ext
      apply Subtype.ext
      exact sub_eq_zero.mp h
    exact (mul_eq_zero.mp h3).resolve_left hγne
  have hint_Ψχ : ∀ γ : Γ, γ ≠ 1 → ∫ z : G, (Ψ z : ℂ) * starRingEnd ℂ (χ γ z) ∂μ = 0 := by
    intro γ hγ
    have h1 : ∫ z : G, (Ψ (g * z) : ℂ) * starRingEnd ℂ (χ γ (g * z)) ∂μ =
        ∫ z : G, (Ψ z : ℂ) * starRingEnd ℂ (χ γ z) ∂μ :=
      integral_mul_left_eq_self (fun z => (Ψ z : ℂ) * starRingEnd ℂ (χ γ z)) g
    have h2 : ∫ z : G, (Ψ (g * z) : ℂ) * starRingEnd ℂ (χ γ (g * z)) ∂μ =
        starRingEnd ℂ ((γ : Circle) : ℂ) * ∫ z : G, (Ψ z : ℂ) * starRingEnd ℂ (χ γ z) ∂μ := by
      have hrew : ∀ z : G, (Ψ (g * z) : ℂ) * starRingEnd ℂ (χ γ (g * z)) =
          starRingEnd ℂ ((γ : Circle) : ℂ) * ((Ψ z : ℂ) * starRingEnd ℂ (χ γ z)) := fun z => by
        rw [hΨg z, hχ_shift, map_mul]; ring
      simp_rw [hrew, integral_const_mul]
    have h3 : (starRingEnd ℂ ((γ : Circle) : ℂ) - 1) *
        ∫ z : G, (Ψ z : ℂ) * starRingEnd ℂ (χ γ z) ∂μ = 0 := by
      rw [sub_mul, one_mul, ← h2, h1, sub_self]
    have hγne : starRingEnd ℂ ((γ : Circle) : ℂ) - 1 ≠ 0 := by
      intro h
      have h' : starRingEnd ℂ ((γ : Circle) : ℂ) = starRingEnd ℂ (1 : ℂ) := by
        simpa using sub_eq_zero.mp h
      apply hγ
      apply Subtype.ext
      apply Subtype.ext
      exact (starRingEnd ℂ).injective h'
    exact (mul_eq_zero.mp h3).resolve_left hγne
  let trigAlg : StarSubalgebra ℂ C(G, ℂ) :=
    { carrier := {f : C(G, ℂ) | ∃ (S : Finset Γ) (a : Γ → ℂ), f = ∑ γ ∈ S, a γ • χ γ}
      mul_mem' := by
        rintro _ _ ⟨S₁, a₁, rfl⟩ ⟨S₂, a₂, rfl⟩
        refine ⟨S₁.biUnion (fun γ₁ => S₂.image (fun γ₂ => γ₁ * γ₂)),
          fun γ => ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = γ), a₁ p.1 * a₂ p.2, ?_⟩
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← hχ_mul]
        rw [← Finset.sum_product']
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Γ × Γ => p.1 * p.2)
          (t := S₁.biUnion (fun γ₁ => S₂.image (fun γ₂ => γ₁ * γ₂)))
          (fun p hp => by
            rw [Finset.mem_biUnion]
            exact ⟨p.1, (Finset.mem_product.mp hp).1,
              Finset.mem_image.mpr ⟨p.2, (Finset.mem_product.mp hp).2, rfl⟩⟩)]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2]
      add_mem' := by
        rintro _ _ ⟨S₁, a₁, rfl⟩ ⟨S₂, a₂, rfl⟩
        refine ⟨S₁ ∪ S₂, fun γ => (if γ ∈ S₁ then a₁ γ else 0) + (if γ ∈ S₂ then a₂ γ else 0), ?_⟩
        simp_rw [add_smul, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun γ hγ => by simp [hγ]
          · intro γ _ hγ; simp [hγ]
        · rw [← Finset.sum_subset Finset.subset_union_right]
          · refine Finset.sum_congr rfl fun γ hγ => by simp [hγ]
          · intro γ _ hγ; simp [hγ]
      algebraMap_mem' := fun c => ⟨{1}, fun _ => c, by simp [hχ_one, Algebra.algebraMap_eq_smul_one]⟩
      star_mem' := by
        rintro _ ⟨S, a, rfl⟩
        refine ⟨S.image Inv.inv, fun γ => starRingEnd ℂ (a γ⁻¹), ?_⟩
        rw [star_sum, Finset.sum_image (fun x _ y _ h => inv_injective h)]
        refine Finset.sum_congr rfl fun γ _ => ?_
        dsimp only
        rw [star_smul, ← hχ_inv, inv_inv]
        rfl }
  have hsep : trigAlg.SeparatesPoints := by
    intro z₁ z₂ hne_z
    have hex : ∃ γ : Γ, z₁.1 γ ≠ z₂.1 γ := by
      by_contra hall
      push Not at hall
      apply hne_z
      exact Subtype.ext (funext hall)
    obtain ⟨γ, hγ⟩ := hex
    have hmem_χ : χ γ ∈ trigAlg := ⟨({γ} : Finset Γ), fun _ => 1, by simp⟩
    refine ⟨χ γ, Set.mem_image_of_mem _ hmem_χ, ?_⟩
    intro heq
    apply hγ
    exact Subtype.ext heq
  have hdense : trigAlg.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints trigAlg hsep
  let ΨC : C(G, ℂ) := ⟨fun z => (Ψ z : ℂ), Complex.continuous_ofReal.comp Ψ.continuous⟩
  let c_avg : ℝ := ∫ z : G, Ψ z ∂μ
  have hΨ_int : Integrable Ψ μ := Ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have horth : ∀ f ∈ trigAlg, ∫ z : G, ((Ψ z : ℂ) - (c_avg : ℂ)) * starRingEnd ℂ (f z) ∂μ = 0 := by
    rintro _ ⟨S, a, rfl⟩
    have hsum_eq : ∀ z : G, ((Ψ z : ℂ) - (c_avg : ℂ)) * starRingEnd ℂ ((∑ γ ∈ S, a γ • χ γ) z) =
        ∑ γ ∈ S, starRingEnd ℂ (a γ) * (((Ψ z : ℂ) - (c_avg : ℂ)) * starRingEnd ℂ (χ γ z)) := fun z => by
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => by ring
    simp_rw [hsum_eq]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun γ _ => ?_
      rw [integral_const_mul]
      suffices h0 : ∫ z : G, ((Ψ z : ℂ) - (c_avg : ℂ)) * starRingEnd ℂ (χ γ z) ∂μ = 0 by
        rw [h0, mul_zero]
      have hsub : ∀ z : G, ((Ψ z : ℂ) - (c_avg : ℂ)) * starRingEnd ℂ (χ γ z) =
          (Ψ z : ℂ) * starRingEnd ℂ (χ γ z) - (c_avg : ℂ) * starRingEnd ℂ (χ γ z) := fun z => sub_mul _ _ _
      simp_rw [hsub]
      rw [integral_sub]
      · by_cases hγ1 : γ = 1
        · subst hγ1
          simp only [hχ_one, ContinuousMap.one_apply, map_one, mul_one, integral_const,
            Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
          have hcast : ∫ z : G, (Ψ z : ℂ) ∂μ = (c_avg : ℂ) := integral_ofReal
          rw [hcast, sub_self]
        · rw [hint_Ψχ γ hγ1, integral_const_mul]
          have hconj_int : ∫ z : G, starRingEnd ℂ (χ γ z) ∂μ = 0 := by
            have : ∀ z : G, starRingEnd ℂ (χ γ z) = χ γ⁻¹ z := fun z => by rw [hχ_inv]; rfl
            simp_rw [this]
            exact hint_χ γ⁻¹ (inv_ne_one.mpr hγ1)
          rw [hconj_int, mul_zero, sub_self]
      · exact (ΨC.continuous.mul (Complex.continuous_conj.comp (χ γ).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (continuous_const.mul (Complex.continuous_conj.comp (χ γ).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    · intro γ _
      exact (continuous_const.mul ((ΨC.continuous.sub continuous_const).mul
        (Complex.continuous_conj.comp (χ γ).continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_sq_zero : ∫ z : G, (Ψ z - c_avg) ^ 2 ∂μ = 0 := by
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      rw [zero_add]
      have hmem : ΨC ∈ closure (trigAlg : Set C(G, ℂ)) := by
        change ΨC ∈ trigAlg.topologicalClosure
        rw [hdense]; trivial
      rw [Metric.mem_closure_iff] at hmem
      obtain ⟨T, hT_mem, hT_dist⟩ := hmem (ε / 2) (half_pos hε)
      have hT_bound : ∀ z : G, ‖(Ψ z : ℂ) - T z‖ ≤ ε / 2 := fun z =>
        (ContinuousMap.norm_coe_le_norm (ΨC - T) z).trans (by
          rw [← dist_eq_norm]; exact hT_dist.le)
      have hsub_eq : ∫ z : G, ((Ψ z : ℂ) - (c_avg : ℂ)) * starRingEnd ℂ ((Ψ z : ℂ) - T z) ∂μ =
          ((∫ z : G, (Ψ z - c_avg) ^ 2 ∂μ : ℝ) : ℂ) := by
        have h2 : ∀ z : G, ((Ψ z : ℂ) - (c_avg : ℂ)) * starRingEnd ℂ ((Ψ z : ℂ) - T z) =
            ((Ψ z : ℂ) - (c_avg : ℂ)) * (Ψ z : ℂ) - ((Ψ z : ℂ) - (c_avg : ℂ)) * starRingEnd ℂ (T z) := fun z => by
          simp only [map_sub, Complex.conj_ofReal]; ring
        simp_rw [h2]
        rw [integral_sub, horth T hT_mem, sub_zero]
        · have h3 : ∀ z : G, ((Ψ z : ℂ) - (c_avg : ℂ)) * (Ψ z : ℂ) =
              (((Ψ z - c_avg) ^ 2 : ℝ) : ℂ) + (c_avg : ℂ) * ((Ψ z : ℂ) - (c_avg : ℂ)) := fun z => by
            push_cast; ring
          simp_rw [h3]
          rw [integral_add, integral_const_mul, integral_sub]
          · have hcast1 : ∫ z : G, (((Ψ z - c_avg) ^ 2 : ℝ) : ℂ) ∂μ =
                ((∫ z : G, (Ψ z - c_avg) ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal
            have hcast2 : ∫ z : G, (Ψ z : ℂ) ∂μ = (c_avg : ℂ) := integral_ofReal
            rw [hcast1, hcast2, integral_const, Measure.real_def, measure_univ,
              ENNReal.toReal_one, one_smul, sub_self, mul_zero, add_zero]
          · exact ΨC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          · exact integrable_const _
          · exact (Complex.continuous_ofReal.comp ((Ψ.continuous.sub continuous_const).pow 2)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          · exact (continuous_const.mul (ΨC.continuous.sub continuous_const)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        · exact ((ΨC.continuous.sub continuous_const).mul ΨC.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · exact ((ΨC.continuous.sub continuous_const).mul
            (Complex.continuous_conj.comp T.continuous)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hc_bound : 0 ≤ c_avg ∧ c_avg ≤ 1 := by
        constructor
        · exact integral_nonneg fun z => (hΨIcc z).1
        · calc c_avg = ∫ z : G, Ψ z ∂μ := rfl
            _ ≤ ∫ _z : G, (1 : ℝ) ∂μ := integral_mono hΨ_int (integrable_const 1) (fun z => (hΨIcc z).2)
            _ = 1 := by simp [Measure.real_def]
      have hnorm_le : ‖((∫ z : G, (Ψ z - c_avg) ^ 2 ∂μ : ℝ) : ℂ)‖ ≤ ε / 2 := by
        rw [← hsub_eq]
        calc ‖∫ z : G, ((Ψ z : ℂ) - (c_avg : ℂ)) * starRingEnd ℂ ((Ψ z : ℂ) - T z) ∂μ‖
            ≤ ∫ z : G, ‖((Ψ z : ℂ) - (c_avg : ℂ)) * starRingEnd ℂ ((Ψ z : ℂ) - T z)‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _z : G, (ε / 2 : ℝ) ∂μ := by
              refine integral_mono ?_ (integrable_const _) fun z => ?_
              · exact (((ΨC.continuous.sub continuous_const).mul
                  (Complex.continuous_conj.comp (ΨC.continuous.sub T.continuous))).norm).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)
              · rw [norm_mul, RCLike.norm_conj]
                have hdiff : ‖(Ψ z : ℂ) - (c_avg : ℂ)‖ ≤ 1 := by
                  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
                  have := hΨIcc z
                  constructor <;> linarith
                calc ‖(Ψ z : ℂ) - (c_avg : ℂ)‖ * ‖(Ψ z : ℂ) - T z‖
                    ≤ 1 * (ε / 2) := mul_le_mul hdiff (hT_bound z) (norm_nonneg _) zero_le_one
                  _ = ε / 2 := one_mul _
          _ = ε / 2 := by simp [Measure.real_def]
      have hnonneg : 0 ≤ ∫ z : G, (Ψ z - c_avg) ^ 2 ∂μ := integral_nonneg fun z => sq_nonneg _
      rw [Complex.norm_real, Real.norm_of_nonneg hnonneg] at hnorm_le
      linarith
    · exact integral_nonneg fun z => sq_nonneg _
  have hae : (fun z : G => (Ψ z - c_avg) ^ 2) =ᵐ[μ] (fun _ : G => (0 : ℝ)) :=
    (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _)
      (((Ψ.continuous.sub continuous_const).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).mp hint_sq_zero
  have hconst : ∀ z : G, (Ψ z - c_avg) ^ 2 = 0 := fun z =>
    MeasureTheory.Measure.eqOn_open_of_ae_eq
      (f := fun w : G => (Ψ w - c_avg) ^ 2) (g := fun _ : G => (0 : ℝ))
      (by simpa [Measure.restrict_univ] using hae)
      isOpen_univ ((Ψ.continuous.sub continuous_const).pow 2).continuousOn continuousOn_const
      (Set.mem_univ z)
  have h1 : Ψ 1 = c_avg := sub_eq_zero.mp (sq_eq_zero_iff.mp (hconst 1))
  have h2 : Ψ z₀ = c_avg := sub_eq_zero.mp (sq_eq_zero_iff.mp (hconst z₀))
  linarith

/- Section 3: Hyperbolic kernel, 1D second derivative test, and perturbed minimum principle -/

private lemma localMin_second_deriv_nonneg {f f' : ℝ → ℝ} {x₀ d₂ : ℝ}
    (hmin : IsLocalMin f x₀)
    (hf : ∀ᶠ x in nhds x₀, HasDerivAt f (f' x) x)
    (hf' : HasDerivAt f' d₂ x₀) :
    0 ≤ d₂ := by
  have hf0 : HasDerivAt f (f' x₀) x₀ := hf.self_of_nhds
  have hf'0 : f' x₀ = 0 := hmin.hasDerivAt_eq_zero hf0
  by_contra hlt
  push Not at hlt
  have hslope : Tendsto (fun x : ℝ => (f' x - f' x₀) / (x - x₀)) (nhdsWithin x₀ {x₀}ᶜ) (nhds d₂) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hf'
    refine h.congr fun x => ?_
    simp [slope_def_field]
  have hev_neg : ∀ᶠ x in nhdsWithin x₀ {x₀}ᶜ, (f' x - f' x₀) / (x - x₀) < 0 :=
    hslope.eventually (gt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev_neg
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hf
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.eventually_nhds_iff.mp hmin
  let δ := min (min δ₁ δ₂) δ₃ / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt₁ : δ < δ₁ := by dsimp [δ]; linarith [min_le_left (min δ₁ δ₂) δ₃, min_le_left δ₁ δ₂]
  have hδ_lt₂ : δ < δ₂ := by dsimp [δ]; linarith [min_le_left (min δ₁ δ₂) δ₃, min_le_right δ₁ δ₂]
  have hδ_lt₃ : δ < δ₃ := by dsimp [δ]; linarith [min_le_right (min δ₁ δ₂) δ₃]
  have hcont : ContinuousOn f (Set.Icc x₀ (x₀ + δ)) := fun x hx =>
    (hδ₂ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo x₀ (x₀ + δ), HasDerivAt f (f' x) x := fun x hx =>
    hδ₂ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x₀ < x₀ + δ) hcont hderiv
  have hfc_neg : f' c < 0 := by
    have hdist : dist c x₀ < δ₁ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hc_mem.1, hc_mem.2]
    have hne : c ≠ x₀ := ne_of_gt hc_mem.1
    have hq := hδ₁ hdist hne
    rw [hf'0, sub_zero, div_lt_iff₀ (sub_pos.mpr hc_mem.1), zero_mul] at hq
    exact hq
  have hf_ge : f x₀ ≤ f (x₀ + δ) :=
    hδ₃ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hslope_nonneg : 0 ≤ (f (x₀ + δ) - f x₀) / (x₀ + δ - x₀) :=
    div_nonneg (by linarith) (by linarith)
  linarith

private noncomputable def kHyp (M : ℕ) (s t : ℝ) : ℝ :=
  if t = 0 then s / (M : ℝ) else Real.sinh (s * t) / Real.sinh ((M : ℝ) * t)

private lemma kHyp_zero (M : ℕ) (t : ℝ) : kHyp M 0 t = 0 := by
  unfold kHyp; split_ifs <;> simp

private lemma kHyp_self {M : ℕ} (hM : 0 < M) (t : ℝ) : kHyp M (M : ℝ) t = 1 := by
  unfold kHyp
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  split_ifs with ht
  · exact div_self hM0
  · have hsh : Real.sinh ((M : ℝ) * t) ≠ 0 := by
      intro h
      exact mul_ne_zero hM0 ht (Real.sinh_strictMono.injective (h.trans Real.sinh_zero.symm))
    exact div_self hsh

private lemma kHyp_hasDerivAt_s (M : ℕ) (s t : ℝ) :
    HasDerivAt (fun u => kHyp M u t)
      (if t = 0 then (M : ℝ)⁻¹ else t * Real.cosh (s * t) / Real.sinh ((M : ℝ) * t)) s := by
  unfold kHyp
  split_ifs with ht
  · simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const ((M : ℝ)⁻¹)
  · have h1 : HasDerivAt (fun u : ℝ => u * t) t s := by
      simpa using (hasDerivAt_id s).mul_const t
    have h2 : HasDerivAt (fun u : ℝ => Real.sinh (u * t)) (Real.cosh (s * t) * t) s := by
      exact (Real.hasDerivAt_sinh (s * t)).comp s h1
    simpa [mul_comm] using h2.div_const (Real.sinh ((M : ℝ) * t))

private lemma kHyp_hasDerivAt2_s (M : ℕ) (s t : ℝ) :
    HasDerivAt (fun u => if t = 0 then (M : ℝ)⁻¹ else t * Real.cosh (u * t) / Real.sinh ((M : ℝ) * t))
      (t ^ 2 * kHyp M s t) s := by
  unfold kHyp
  split_ifs with ht
  · subst ht; simpa using hasDerivAt_const s ((M : ℝ)⁻¹)
  · have h1 : HasDerivAt (fun u : ℝ => u * t) t s := by
      simpa using (hasDerivAt_id s).mul_const t
    have h2 : HasDerivAt (fun u : ℝ => Real.cosh (u * t)) (Real.sinh (s * t) * t) s := by
      exact (Real.hasDerivAt_cosh (s * t)).comp s h1
    have h3 : HasDerivAt (fun u : ℝ => t * Real.cosh (u * t) / Real.sinh ((M : ℝ) * t))
        (t * (Real.sinh (s * t) * t) / Real.sinh ((M : ℝ) * t)) s :=
      (h2.const_mul t).div_const (Real.sinh ((M : ℝ) * t))
    rw [show t ^ 2 * (Real.sinh (s * t) / Real.sinh ((M : ℝ) * t)) =
        t * (Real.sinh (s * t) * t) / Real.sinh ((M : ℝ) * t) by ring]
    exact h3

private lemma kHyp_continuous_s (M : ℕ) (t : ℝ) : Continuous (fun s => kHyp M s t) :=
  continuous_iff_continuousAt.mpr fun s => (kHyp_hasDerivAt_s M s t).continuousAt

private lemma exp_re_eq (a : ℂ) (θ : ℝ) :
    (a * Complex.exp ((θ : ℂ) * Complex.I)).re = a.re * Real.cos θ - a.im * Real.sin θ := by
  rw [Complex.exp_mul_I]
  simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im]

private lemma exp_re_hasDerivAt (a : ℂ) (t τ : ℝ) :
    HasDerivAt (fun u : ℝ => (a * Complex.exp (((u * t : ℝ) : ℂ) * Complex.I)).re)
      (-(a.re * t * Real.sin (τ * t)) - a.im * t * Real.cos (τ * t)) τ := by
  simp_rw [exp_re_eq]
  have h1 : HasDerivAt (fun u : ℝ => u * t) t τ := by simpa using (hasDerivAt_id τ).mul_const t
  have hcos : HasDerivAt (fun u : ℝ => a.re * Real.cos (u * t)) (a.re * (-Real.sin (τ * t) * t)) τ := by
    simpa [Function.comp] using ((Real.hasDerivAt_cos (τ * t)).comp τ h1).const_mul a.re
  have hsin : HasDerivAt (fun u : ℝ => a.im * Real.sin (u * t)) (a.im * (Real.cos (τ * t) * t)) τ := by
    simpa [Function.comp] using ((Real.hasDerivAt_sin (τ * t)).comp τ h1).const_mul a.im
  rw [show -(a.re * t * Real.sin (τ * t)) - a.im * t * Real.cos (τ * t) =
      a.re * (-Real.sin (τ * t) * t) - a.im * (Real.cos (τ * t) * t) by ring]
  exact hcos.sub hsin

private lemma exp_re_hasDerivAt2 (a : ℂ) (t τ : ℝ) :
    HasDerivAt (fun u : ℝ => -(a.re * t * Real.sin (u * t)) - a.im * t * Real.cos (u * t))
      (-(t ^ 2) * (a * Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I)).re) τ := by
  rw [exp_re_eq]
  have h1 : HasDerivAt (fun u : ℝ => u * t) t τ := by simpa using (hasDerivAt_id τ).mul_const t
  have hsin : HasDerivAt (fun u : ℝ => -(a.re * t) * Real.sin (u * t))
      (-(a.re * t) * (Real.cos (τ * t) * t)) τ := by
    simpa [Function.comp] using ((Real.hasDerivAt_sin (τ * t)).comp τ h1).const_mul (-(a.re * t))
  have hcos : HasDerivAt (fun u : ℝ => a.im * t * Real.cos (u * t))
      (a.im * t * (-Real.sin (τ * t) * t)) τ := by
    simpa [Function.comp] using ((Real.hasDerivAt_cos (τ * t)).comp τ h1).const_mul (a.im * t)
  have hsub := hsin.sub hcos
  have hfun : ((fun u : ℝ => -(a.re * t) * Real.sin (u * t)) -
      (fun u : ℝ => a.im * t * Real.cos (u * t))) =
      (fun u : ℝ => -(a.re * t * Real.sin (u * t)) - a.im * t * Real.cos (u * t)) := by
    ext u
    change -(a.re * t) * Real.sin (u * t) - a.im * t * Real.cos (u * t) = _
    ring
  rw [hfun] at hsub
  rw [show -(t ^ 2) * (a.re * Real.cos (τ * t) - a.im * Real.sin (τ * t)) =
      -(a.re * t) * (Real.cos (τ * t) * t) - a.im * t * (-Real.sin (τ * t) * t) by ring]
  exact hsub

private lemma harmonic_minimum_principle {Γ : Subgroup Circle} {M : ℕ} (hM : 0 < M)
    (S : Finset Γ) (r : Γ → ℂ) (ℓ : Γ → ℝ) (hℓ1 : ℓ 1 = 0)
    (hℓ_mul : ∀ a b : Γ, ℓ (a * b) = ℓ a + ℓ b)
    (hf_nonneg : ∀ w : DualGroup Γ, 0 ≤ (∑ γ ∈ S, r γ * evalChar w γ).re) :
    ∀ (w : DualGroup Γ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) (M : ℝ) →
      0 ≤ ∑ γ ∈ S, (r γ * evalChar w γ).re * kHyp M s (ℓ γ) := by
  classical
  let G := DualGroup Γ
  have : CompactSpace G := dualGroup_compactSpace Γ
  let V : G → ℝ → ℝ := fun w s => ∑ γ ∈ S, (r γ * evalChar w γ).re * kHyp M s (ℓ γ)
  have hV_cont : Continuous (fun p : G × ℝ => V p.1 p.2) := by
    dsimp [V]
    refine continuous_finsetSum S fun γ _ => ?_
    refine Continuous.mul ?_ ((kHyp_continuous_s M (ℓ γ)).comp continuous_snd)
    exact Complex.continuous_re.comp (continuous_const.mul ((continuous_evalChar γ).comp continuous_fst))
  have hV0 : ∀ w : G, V w 0 = 0 := fun w => by simp [V, kHyp_zero]
  have hVM : ∀ w : G, 0 ≤ V w (M : ℝ) := fun w => by
    have heq : V w (M : ℝ) = (∑ γ ∈ S, r γ * evalChar w γ).re := by
      simp [V, kHyp_self hM, Complex.re_sum]
    rw [heq]
    exact hf_nonneg w
  let hFlow : ℝ → G := fun τ =>
    ⟨fun γ => Circle.exp (τ * ℓ γ),
     by simp [hℓ1],
     fun a b => by simp [hℓ_mul a b, mul_add, Circle.exp_add]⟩
  have hFlow_apply : ∀ (w : G) (τ : ℝ) (γ : Γ),
      evalChar (w * hFlow τ) γ =
        evalChar w γ * Complex.exp (((τ * ℓ γ : ℝ) : ℂ) * Complex.I) := fun w τ γ => by
    rw [evalChar_mul]
    change evalChar w γ * ((Circle.exp (τ * ℓ γ) : Circle) : ℂ) = _
    rw [Circle.coe_exp]
  intro w s hs
  suffices hε_all : ∀ ε : ℝ, 0 < ε → -ε * (M : ℝ) ^ 2 ≤ V w s by
    by_contra hneg
    push Not at hneg
    have hMpos : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hM)
    have h := hε_all ((-V w s) / (2 * (M : ℝ) ^ 2)) (div_pos (neg_pos.mpr hneg) (by positivity))
    have hcalc : -((-V w s) / (2 * (M : ℝ) ^ 2)) * (M : ℝ) ^ 2 = V w s / 2 := by
      field_simp [hMpos.ne']
    linarith
  intro ε hε
  let W : G × ℝ → ℝ := fun p => V p.1 p.2 - ε * p.2 ^ 2
  have hW_cont : Continuous W := hV_cont.sub (continuous_const.mul (continuous_snd.pow 2))
  have hK_comp : IsCompact ((Set.univ : Set G) ×ˢ Set.Icc (0 : ℝ) (M : ℝ)) :=
    isCompact_univ.prod isCompact_Icc
  have hK_ne : ((Set.univ : Set G) ×ˢ Set.Icc (0 : ℝ) (M : ℝ)).Nonempty :=
    ⟨(w, s), Set.mem_univ w, hs⟩
  obtain ⟨⟨w₀, s₀⟩, ⟨_, hs₀_mem⟩, hmin⟩ := hK_comp.exists_isMinOn hK_ne hW_cont.continuousOn
  have hW_le : W (w₀, s₀) ≤ W (w, s) := hmin ⟨Set.mem_univ w, hs⟩
  have hbdry : s₀ = 0 ∨ s₀ = (M : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 (Ne.symm hnot.1)
    have hs₀_lt : s₀ < (M : ℝ) := lt_of_le_of_ne hs₀_mem.2 hnot.2
    have hmin_τ : IsLocalMin (fun τ : ℝ => W (w₀ * hFlow τ, s₀)) 0 := by
      refine Filter.Eventually.of_forall fun τ => ?_
      dsimp only
      have h0 : hFlow 0 = 1 := by ext γ; simp [hFlow]
      rw [h0, mul_one]
      exact hmin ⟨Set.mem_univ _, hs₀_mem⟩
    let d1τ : ℝ → ℝ := fun τ =>
      ∑ γ ∈ S, (-((r γ * evalChar w₀ γ).re * ℓ γ * Real.sin (τ * ℓ γ)) -
        (r γ * evalChar w₀ γ).im * ℓ γ * Real.cos (τ * ℓ γ)) * kHyp M s₀ (ℓ γ)
    have hd1τ : ∀ τ : ℝ, HasDerivAt (fun u : ℝ => W (w₀ * hFlow u, s₀)) (d1τ τ) τ := fun τ => by
      have hrew : (fun u : ℝ => W (w₀ * hFlow u, s₀)) =
          fun u : ℝ => (∑ γ ∈ S, (r γ * evalChar w₀ γ *
            Complex.exp (((u * ℓ γ : ℝ) : ℂ) * Complex.I)).re * kHyp M s₀ (ℓ γ)) - ε * s₀ ^ 2 := by
        ext u; simp only [W, V, hFlow_apply, mul_assoc]
      rw [hrew]
      refine (HasDerivAt.fun_sum fun γ _ => ?_).sub_const _
      exact (exp_re_hasDerivAt (r γ * evalChar w₀ γ) (ℓ γ) τ).mul_const _
    have hd2τ : HasDerivAt d1τ
        (∑ γ ∈ S, (-(ℓ γ) ^ 2 * (r γ * evalChar w₀ γ).re) * kHyp M s₀ (ℓ γ)) 0 := by
      have h := HasDerivAt.fun_sum (u := S) fun γ _ =>
        (exp_re_hasDerivAt2 (r γ * evalChar w₀ γ) (ℓ γ) 0).mul_const (kHyp M s₀ (ℓ γ))
      simpa [d1τ] using h
    have hτ_nn : 0 ≤ ∑ γ ∈ S, (-(ℓ γ) ^ 2 * (r γ * evalChar w₀ γ).re) * kHyp M s₀ (ℓ γ) :=
      localMin_second_deriv_nonneg hmin_τ (Filter.Eventually.of_forall hd1τ) hd2τ
    have hmin_s : IsLocalMin (fun u : ℝ => W (w₀, u)) s₀ := by
      have hIoo : Set.Ioo (0 : ℝ) (M : ℝ) ∈ nhds s₀ := Ioo_mem_nhds hs₀_pos hs₀_lt
      filter_upwards [hIoo] with u hu
      exact hmin ⟨Set.mem_univ w₀, hu.1.le, hu.2.le⟩
    let d1s : ℝ → ℝ := fun u =>
      (∑ γ ∈ S, (r γ * evalChar w₀ γ).re *
        (if ℓ γ = 0 then (M : ℝ)⁻¹ else ℓ γ * Real.cosh (u * ℓ γ) / Real.sinh ((M : ℝ) * ℓ γ))) -
      2 * ε * u
    have hd1s : ∀ u : ℝ, HasDerivAt (fun t : ℝ => W (w₀, t)) (d1s u) u := fun u => by
      have h1 : HasDerivAt (fun t : ℝ => V w₀ t)
          (∑ γ ∈ S, (r γ * evalChar w₀ γ).re *
            (if ℓ γ = 0 then (M : ℝ)⁻¹ else ℓ γ * Real.cosh (u * ℓ γ) / Real.sinh ((M : ℝ) * ℓ γ))) u :=
        HasDerivAt.fun_sum fun γ _ => (kHyp_hasDerivAt_s M u (ℓ γ)).const_mul _
      have h2 : HasDerivAt (fun t : ℝ => ε * t ^ 2) (2 * ε * u) u := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_pow 2 u).const_mul ε)
      exact h1.sub h2
    have hd2s : HasDerivAt d1s
        ((∑ γ ∈ S, (r γ * evalChar w₀ γ).re * ((ℓ γ) ^ 2 * kHyp M s₀ (ℓ γ))) - 2 * ε) s₀ := by
      have h1 : HasDerivAt (fun u : ℝ => ∑ γ ∈ S, (r γ * evalChar w₀ γ).re *
          (if ℓ γ = 0 then (M : ℝ)⁻¹ else ℓ γ * Real.cosh (u * ℓ γ) / Real.sinh ((M : ℝ) * ℓ γ)))
          (∑ γ ∈ S, (r γ * evalChar w₀ γ).re * ((ℓ γ) ^ 2 * kHyp M s₀ (ℓ γ))) s₀ :=
        HasDerivAt.fun_sum fun γ _ => (kHyp_hasDerivAt2_s M s₀ (ℓ γ)).const_mul _
      have h2 : HasDerivAt (fun u : ℝ => 2 * ε * u) (2 * ε) s₀ := by
        simpa using (hasDerivAt_id s₀).const_mul (2 * ε)
      exact h1.sub h2
    have hs_nn : 0 ≤ (∑ γ ∈ S, (r γ * evalChar w₀ γ).re * ((ℓ γ) ^ 2 * kHyp M s₀ (ℓ γ))) - 2 * ε :=
      localMin_second_deriv_nonneg hmin_s (Filter.Eventually.of_forall hd1s) hd2s
    have hcancel : (∑ γ ∈ S, (-(ℓ γ) ^ 2 * (r γ * evalChar w₀ γ).re) * kHyp M s₀ (ℓ γ)) +
        (∑ γ ∈ S, (r γ * evalChar w₀ γ).re * ((ℓ γ) ^ 2 * kHyp M s₀ (ℓ γ))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun γ _ => by ring
    linarith
  have hbdry_ge : -ε * (M : ℝ) ^ 2 ≤ W (w₀, s₀) := by
    rcases hbdry with rfl | rfl
    · simp only [W, hV0, sq, mul_zero, sub_zero]
      nlinarith
    · dsimp [W]
      linarith [hVM w₀]
  have hs_sq_nonneg : 0 ≤ ε * s ^ 2 := by positivity
  dsimp [W] at hW_le
  linarith

/- Section 4: Bohr mean and one-step Galois filter -/

private lemma bohr_mean_exp (t : ℝ) :
    Tendsto (fun T : ℝ => ((2 * T : ℝ)⁻¹ : ℂ) * ∫ τ in (-T)..T, Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I))
      atTop (nhds (if t = 0 then (1 : ℂ) else 0)) := by
  by_cases ht : t = 0
  · subst ht
    simp only [↓reduceIte, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hT0 : (2 * T : ℂ) ≠ 0 := by
      exact_mod_cast (show (2 * T : ℝ) ≠ 0 by linarith)
    rw [Complex.real_smul, show T - -T = 2 * T by ring, mul_one]
    push_cast
    exact (inv_mul_cancel₀ hT0).symm
  · simp only [ht, ↓reduceIte]
    have hti : ((t : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
    have hint : ∀ T : ℝ, ∫ τ in (-T)..T, Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I) =
        ((t : ℂ) * Complex.I)⁻¹ * (Complex.exp (((T * t : ℝ) : ℂ) * Complex.I) -
          Complex.exp ((((-T) * t : ℝ) : ℂ) * Complex.I)) := fun T => by
      let F : ℝ → ℂ := fun τ => ((t : ℂ) * Complex.I)⁻¹ * Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I)
      have hderiv : ∀ τ ∈ Set.uIcc (-T) T,
          HasDerivAt F (Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I)) τ := fun τ _ => by
        have h1 : HasDerivAt (fun u : ℝ => ((u * t : ℝ) : ℂ) * Complex.I) ((t : ℂ) * Complex.I) τ := by
          have hu : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
          simpa [Complex.ofReal_mul] using (hu.mul_const (t : ℂ)).mul_const Complex.I
        have h2 : HasDerivAt (fun u : ℝ => Complex.exp (((u * t : ℝ) : ℂ) * Complex.I))
            (Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I) * ((t : ℂ) * Complex.I)) τ :=
          (Complex.hasDerivAt_exp (((τ * t : ℝ) : ℂ) * Complex.I)).comp τ h1
        have h3 := h2.const_mul ((t : ℂ) * Complex.I)⁻¹
        have h3' : ((t : ℂ) * Complex.I)⁻¹ *
            (Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I) * ((t : ℂ) * Complex.I)) =
            Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I) := by
          rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hti, one_mul]
        rw [h3'] at h3
        exact h3
      have hcont : Continuous (fun τ : ℝ => Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I)) := by
        continuity
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      dsimp [F]
      ring
    simp_rw [hint]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htpos : 0 < |t| := abs_pos.mpr ht
    refine ⟨1 / (ε * |t|) + 1, fun T hT => ?_⟩
    have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
    rw [dist_zero_right, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ 2 * T), norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs]
    have hdiff : ‖Complex.exp (((T * t : ℝ) : ℂ) * Complex.I) -
        Complex.exp ((((-T) * t : ℝ) : ℂ) * Complex.I)‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp (((T * t : ℝ) : ℂ) * Complex.I)‖ +
              ‖Complex.exp ((((-T) * t : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
        _ = 2 := by norm_num
    calc (2 * T)⁻¹ * (|t|⁻¹ * ‖Complex.exp (((T * t : ℝ) : ℂ) * Complex.I) -
            Complex.exp ((((-T) * t : ℝ) : ℂ) * Complex.I)‖)
        ≤ (2 * T)⁻¹ * (|t|⁻¹ * 2) := by gcongr
      _ = 1 / (T * |t|) := by field_simp [hTpos.ne', htpos.ne']
      _ < ε := by
          rw [div_lt_iff₀ (mul_pos hTpos htpos)]
          have h1 : 1 / (ε * |t|) < T := by linarith
          have h2 : 1 < T * (ε * |t|) := (div_lt_iff₀ (mul_pos hε htpos)).mp h1
          linarith

private lemma bohr_mean_filter {Γ : Subgroup Circle} (S : Finset Γ) (r : Γ → ℂ)
    (ℓ : Γ → ℝ) (hℓ1 : ℓ 1 = 0) (hℓ_mul : ∀ a b : Γ, ℓ (a * b) = ℓ a + ℓ b)
    (hbounds : ∀ z : DualGroup Γ,
      (∑ γ ∈ S, r γ * evalChar z γ).im = 0 ∧
      0 ≤ (∑ γ ∈ S, r γ * evalChar z γ).re ∧
      (∑ γ ∈ S, r γ * evalChar z γ).re ≤ 1) :
    ∀ z : DualGroup Γ,
      (∑ γ ∈ S, (if ℓ γ = 0 then r γ else 0) * evalChar z γ).im = 0 ∧
      0 ≤ (∑ γ ∈ S, (if ℓ γ = 0 then r γ else 0) * evalChar z γ).re ∧
      (∑ γ ∈ S, (if ℓ γ = 0 then r γ else 0) * evalChar z γ).re ≤ 1 := by
  intro z
  let hFlow : ℝ → DualGroup Γ := fun τ =>
    ⟨fun γ => Circle.exp (τ * ℓ γ),
     by simp [hℓ1],
     fun a b => by simp [hℓ_mul a b, mul_add, Circle.exp_add]⟩
  let f : DualGroup Γ → ℂ := fun w => ∑ γ ∈ S, r γ * evalChar w γ
  have hf_flow : ∀ τ : ℝ, f (z * hFlow τ) =
      ∑ γ ∈ S, (r γ * evalChar z γ) * Complex.exp (((τ * ℓ γ : ℝ) : ℂ) * Complex.I) := fun τ => by
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [evalChar_mul]
    change r γ * (evalChar z γ * ((Circle.exp (τ * ℓ γ) : Circle) : ℂ)) = _
    rw [Circle.coe_exp, mul_assoc]
  let avg : ℝ → ℂ := fun T => ((2 * T : ℝ)⁻¹ : ℂ) * ∫ τ in (-T)..T, f (z * hFlow τ)
  have hlim : Tendsto avg atTop (nhds (∑ γ ∈ S, (if ℓ γ = 0 then r γ else 0) * evalChar z γ)) := by
    have hrew : ∀ T : ℝ, avg T = ∑ γ ∈ S, (r γ * evalChar z γ) *
        (((2 * T : ℝ)⁻¹ : ℂ) * ∫ τ in (-T)..T, Complex.exp (((τ * ℓ γ : ℝ) : ℂ) * Complex.I)) := fun T => by
      dsimp [avg]
      simp_rw [hf_flow]
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [intervalIntegral.integral_const_mul]
        ring
      · intro γ _
        exact (continuous_const.mul (by continuity)).intervalIntegrable _ _
    have havg_eq : avg = fun T => ∑ γ ∈ S, (r γ * evalChar z γ) *
        (((2 * T : ℝ)⁻¹ : ℂ) * ∫ τ in (-T)..T, Complex.exp (((τ * ℓ γ : ℝ) : ℂ) * Complex.I)) :=
      funext hrew
    rw [havg_eq]
    have hsum := tendsto_finsetSum S fun γ _ =>
      (bohr_mean_exp (ℓ γ)).const_mul (r γ * evalChar z γ)
    convert hsum using 2
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs <;> ring
  have havg_prop : ∀ T : ℝ, 0 < T →
      (avg T).im = 0 ∧ 0 ≤ (avg T).re ∧ (avg T).re ≤ 1 := fun T hT => by
    have hreal : ∀ τ : ℝ, f (z * hFlow τ) = ((f (z * hFlow τ)).re : ℂ) := fun τ => by
      apply Complex.ext
      · simp
      · simp only [Complex.ofReal_im]
        exact (hbounds (z * hFlow τ)).1
    have hcont_re : Continuous (fun τ : ℝ => (f (z * hFlow τ)).re) := by
      have hcont_f : Continuous (fun τ : ℝ => f (z * hFlow τ)) := by
        simp_rw [hf_flow]
        refine continuous_finsetSum S fun γ _ => continuous_const.mul (by continuity)
      exact Complex.continuous_re.comp hcont_f
    have hcast : avg T = (((2 * T)⁻¹ * ∫ τ in (-T)..T, (f (z * hFlow τ)).re : ℝ) : ℂ) := by
      dsimp [avg]
      have hint_eq : (∫ τ in (-T)..T, f (z * hFlow τ)) =
          ∫ τ in (-T)..T, ((f (z * hFlow τ)).re : ℂ) :=
        intervalIntegral.integral_congr fun τ _ => hreal τ
      rw [hint_eq, intervalIntegral.integral_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    rw [hcast]
    refine ⟨Complex.ofReal_im _, ?_, ?_⟩
    · rw [Complex.ofReal_re]
      refine mul_nonneg (inv_nonneg.mpr (by linarith)) ?_
      exact intervalIntegral.integral_nonneg (by linarith) fun τ _ => (hbounds (z * hFlow τ)).2.1
    · rw [Complex.ofReal_re]
      have hle : ∫ τ in (-T)..T, (f (z * hFlow τ)).re ≤ ∫ _τ in (-T)..T, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith)
          (hcont_re.intervalIntegrable _ _) intervalIntegrable_const
          fun τ _ => (hbounds (z * hFlow τ)).2.2
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one,
        show T - -T = 2 * T by ring] at hle
      have h2T : 0 < 2 * T := by linarith
      calc (2 * T)⁻¹ * ∫ τ in (-T)..T, (f (z * hFlow τ)).re
          ≤ (2 * T)⁻¹ * (2 * T) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h2T.le)
        _ = 1 := inv_mul_cancel₀ h2T.ne'
  have hlim_im : Tendsto (fun T => (avg T).im) atTop
      (nhds (∑ γ ∈ S, (if ℓ γ = 0 then r γ else 0) * evalChar z γ).im) :=
    (Complex.continuous_im.tendsto _).comp hlim
  have hlim_re : Tendsto (fun T => (avg T).re) atTop
      (nhds (∑ γ ∈ S, (if ℓ γ = 0 then r γ else 0) * evalChar z γ).re) :=
    (Complex.continuous_re.tendsto _).comp hlim
  refine ⟨?_, ?_, ?_⟩
  · have h0 : Tendsto (fun T => (avg T).im) atTop (nhds 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        exact (havg_prop T hT).1.symm)
    exact tendsto_nhds_unique hlim_im h0
  · exact ge_of_tendsto hlim_re (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact (havg_prop T hT).2.1)
  · exact le_of_tendsto hlim_re (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact (havg_prop T hT).2.2)

private lemma aeval_coe_K {K : IntermediateField ℚ ℂ} (P : ℤ[X]) (x : K) :
    ((aeval x (P.map (algebraMap ℤ ℚ)) : K) : ℂ) = aeval ((x : K) : ℂ) P := by
  rw [← Polynomial.aeval_map_algebraMap ℚ ((x : K) : ℂ) P]
  exact (Polynomial.aeval_algHom_apply K.val x (P.map (algebraMap ℤ ℚ))).symm

private lemma aeval_coe_K_int {K : IntermediateField ℚ ℂ} (P : ℤ[X]) (x : K) :
    ((aeval x P : K) : ℂ) = aeval ((x : K) : ℂ) P := by
  exact (Polynomial.aeval_algHom_apply (K.val.restrictScalars ℤ) x P).symm

private lemma aeval_intPoly_map_algEquiv {K : IntermediateField ℚ ℂ} (σ : K ≃ₐ[ℚ] K)
    (P : ℤ[X]) (x : K) :
    aeval ((σ x : K) : ℂ) P = ((σ (aeval x (P.map (algebraMap ℤ ℚ))) : K) : ℂ) := by
  rw [← aeval_coe_K P (σ x)]
  congr 1
  exact Polynomial.aeval_algHom_apply σ.toAlgHom x (P.map (algebraMap ℤ ℚ))

private lemma galois_filter_step {A₀ : Finset ℕ} (h0 : 0 ∈ A₀) {M : ℕ} (hM : 0 < M)
    (hM_mem : M ∈ A₀) (hM_le : ∀ a ∈ A₀, a ≤ M)
    {K : IntermediateField ℚ ℂ}
    {Γ : Subgroup Circle}
    (hΓK : ∀ γ : Γ, ((γ : Circle) : ℂ) ∈ K)
    (S : Finset Γ) (h1S : (1 : Γ) ∈ S)
    (r : Γ → ℂ) (hr1 : r 1 = 1 / (A₀.card : ℂ))
    (hroot : ∀ γ ∈ S, γ ≠ 1 → r γ ≠ 0 →
      aeval ((γ : Circle) : ℂ) (∑ a ∈ A₀, (X : ℤ[X]) ^ a) = 0 ∧
      aeval (((γ⁻¹ : Γ) : Circle) : ℂ) (∑ a ∈ A₀, (X : ℤ[X]) ^ a) = 0)
    (hbounds : ∀ z : DualGroup Γ,
      (∑ γ ∈ S, r γ * evalChar z γ).im = 0 ∧
      0 ≤ (∑ γ ∈ S, r γ * evalChar z γ).re ∧
      (∑ γ ∈ S, r γ * evalChar z γ).re ≤ 1)
    (hanchor : (∑ γ ∈ S, r γ).re = 1)
    (σ : K ≃ₐ[ℚ] K) :
    let P_A : ℤ[X] := ∑ a ∈ A₀, X ^ a
    let r' : Γ → ℂ := fun γ => if ‖((σ ⟨((γ : Circle) : ℂ), hΓK γ⟩ : K) : ℂ)‖ = 1 then r γ else 0
    r' 1 = 1 / (A₀.card : ℂ) ∧
    (∀ γ ∈ S, γ ≠ 1 → r' γ ≠ 0 →
      aeval ((γ : Circle) : ℂ) P_A = 0 ∧
      aeval (((γ⁻¹ : Γ) : Circle) : ℂ) P_A = 0 ∧
      ‖((σ ⟨((γ : Circle) : ℂ), hΓK γ⟩ : K) : ℂ)‖ = 1) ∧
    (∀ z : DualGroup Γ,
      (∑ γ ∈ S, r' γ * evalChar z γ).im = 0 ∧
      0 ≤ (∑ γ ∈ S, r' γ * evalChar z γ).re ∧
      (∑ γ ∈ S, r' γ * evalChar z γ).re ≤ 1) ∧
    (∑ γ ∈ S, r' γ).re = 1 := by
  classical
  let P_A : ℤ[X] := ∑ a ∈ A₀, X ^ a
  let P_Q : ℚ[X] := P_A.map (algebraMap ℤ ℚ)
  let emb : Γ → K := fun γ => ⟨((γ : Circle) : ℂ), hΓK γ⟩
  have hemb_one : emb 1 = 1 := Subtype.ext rfl
  have hemb_mul : ∀ a b : Γ, emb (a * b) = emb a * emb b := fun a b => Subtype.ext rfl
  have hemb_inv : ∀ a : Γ, emb a⁻¹ = (emb a)⁻¹ := fun a => by
    apply Subtype.ext
    change (((a⁻¹ : Γ) : Circle) : ℂ) = (((a : Circle) : ℂ))⁻¹
    have hmul : (((a : Circle) : ℂ)) * (((a⁻¹ : Γ) : Circle) : ℂ) = 1 := by
      rw [← Circle.coe_mul]
      change ((a * a⁻¹ : Γ) : Circle).val = 1
      simp
    exact eq_inv_of_mul_eq_one_right hmul
  have hσ_ne : ∀ γ : Γ, ((σ (emb γ) : K) : ℂ) ≠ 0 := fun γ => by
    have hne : emb γ ≠ 0 := by
      intro h
      exact Circle.coe_ne_zero (γ : Circle) (congrArg Subtype.val h)
    intro h
    exact hne (σ.injective (Subtype.ext (by simpa using h)))
  have hσ_norm_pos : ∀ γ : Γ, 0 < ‖((σ (emb γ) : K) : ℂ)‖ := fun γ => norm_pos_iff.mpr (hσ_ne γ)
  let ℓ : Γ → ℝ := fun γ => Real.log ‖((σ (emb γ) : K) : ℂ)‖
  have hℓ1 : ℓ 1 = 0 := by
    simp [ℓ, hemb_one]
  have hℓ_mul : ∀ a b : Γ, ℓ (a * b) = ℓ a + ℓ b := fun a b => by
    dsimp [ℓ]
    rw [hemb_mul, map_mul, IntermediateField.coe_mul, norm_mul,
      Real.log_mul (hσ_norm_pos a).ne' (hσ_norm_pos b).ne']
  have hℓ_zero_iff : ∀ γ : Γ, ℓ γ = 0 ↔ ‖((σ (emb γ) : K) : ℂ)‖ = 1 := fun γ => by
    dsimp [ℓ]
    rw [Real.log_eq_zero]
    have hp := hσ_norm_pos γ
    constructor
    · rintro (h | h | h) <;> linarith
    · intro h; exact Or.inr (Or.inl h)
  let r' : Γ → ℂ := fun γ => if ‖((σ (emb γ) : K) : ℂ)‖ = 1 then r γ else 0
  have hr'_eq : ∀ γ : Γ, r' γ = if ℓ γ = 0 then r γ else 0 := fun γ => by
    simp [r', hℓ_zero_iff]
  have hr'1 : r' 1 = 1 / (A₀.card : ℂ) := by
    simp [r', hemb_one, hr1]
  have hbounds' : ∀ z : DualGroup Γ,
      (∑ γ ∈ S, r' γ * evalChar z γ).im = 0 ∧
      0 ≤ (∑ γ ∈ S, r' γ * evalChar z γ).re ∧
      (∑ γ ∈ S, r' γ * evalChar z γ).re ≤ 1 := by
    simp_rw [hr'_eq]
    exact bohr_mean_filter S r ℓ hℓ1 hℓ_mul hbounds
  let ω : DualGroup Γ :=
    ⟨fun γ => ⟨((σ (emb γ) : K) : ℂ) / (‖((σ (emb γ) : K) : ℂ)‖ : ℂ), by
        change ((σ (emb γ) : K) : ℂ) / (‖((σ (emb γ) : K) : ℂ)‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (hσ_norm_pos γ).ne']⟩,
     by
       apply Subtype.ext
       simp [hemb_one],
     fun a b => by
       apply Subtype.ext
       change ((σ (emb (a * b)) : K) : ℂ) / (‖((σ (emb (a * b)) : K) : ℂ)‖ : ℂ) =
         (((σ (emb a) : K) : ℂ) / (‖((σ (emb a) : K) : ℂ)‖ : ℂ)) *
         (((σ (emb b) : K) : ℂ) / (‖((σ (emb b) : K) : ℂ)‖ : ℂ))
       simp only [hemb_mul, map_mul, IntermediateField.coe_mul, norm_mul, Complex.ofReal_mul]
       ring⟩
  have hσ_polar : ∀ γ : Γ, ((σ (emb γ) : K) : ℂ) =
      ((Real.exp (ℓ γ) : ℝ) : ℂ) * evalChar ω γ := fun γ => by
    dsimp [ℓ, evalChar, ω]
    rw [Real.exp_log (hσ_norm_pos γ)]
    have hne : (‖((σ (emb γ) : K) : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ_norm_pos γ).ne'
    exact (mul_div_cancel₀ _ hne).symm
  have hσ_inv_polar : ∀ γ : Γ, ((σ (emb γ⁻¹) : K) : ℂ) =
      ((Real.exp (-(ℓ γ)) : ℝ) : ℂ) * starRingEnd ℂ (evalChar ω γ) := fun γ => by
    rw [hemb_inv, map_inv₀, IntermediateField.coe_inv, hσ_polar γ, mul_inv,
      ← Complex.ofReal_inv, ← Real.exp_neg]
    congr 1
    have h1 : (evalChar ω γ)⁻¹ = (((ω.1 γ)⁻¹ : Circle) : ℂ) := by
      have hm : evalChar ω γ * (((ω.1 γ)⁻¹ : Circle) : ℂ) = 1 := by
        change ((ω.1 γ : Circle) : ℂ) * (((ω.1 γ)⁻¹ : Circle) : ℂ) = 1
        rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
      exact (eq_inv_of_mul_eq_one_right hm).symm
    rw [h1, circle_coe_inv]
    rfl
  have hω_pow : ∀ (z : DualGroup Γ) (a : ℕ) (γ : Γ),
      evalChar (z * ω ^ a) γ = evalChar z γ * (evalChar ω γ) ^ a := fun z a γ => by
    rw [evalChar_mul, evalChar_pow]
  have hσ_root : ∀ γ ∈ S, γ ≠ 1 → r γ ≠ 0 →
      aeval ((σ (emb γ) : K) : ℂ) P_A = 0 ∧ aeval ((σ (emb γ⁻¹) : K) : ℂ) P_A = 0 := by
    intro γ hγ hne hrne
    obtain ⟨h1, h2⟩ := hroot γ hγ hne hrne
    have hzero : ∀ u : K, aeval (u : ℂ) P_A = 0 → aeval ((σ u : K) : ℂ) P_A = 0 := fun u hu => by
      rw [aeval_intPoly_map_algEquiv σ P_A u]
      have huK : aeval u P_Q = 0 := by
        apply Subtype.ext
        rw [aeval_coe_K P_A u, hu]
        rfl
      rw [huK, map_zero, ZeroMemClass.coe_zero]
    exact ⟨hzero (emb γ) h1, hzero (emb γ⁻¹) h2⟩
  have hpart' : ∀ z : DualGroup Γ,
      ∑ a ∈ A₀, (∑ γ ∈ S, r' γ * evalChar (z * ω ^ a) γ) = 1 := fun z => by
    simp_rw [hω_pow]
    rw [Finset.sum_comm]
    have hinner : ∀ γ ∈ S, ∑ a ∈ A₀, r' γ * (evalChar z γ * (evalChar ω γ) ^ a) =
        r' γ * evalChar z γ * aeval (evalChar ω γ) P_A := fun γ _ => by
      simp only [P_A, map_sum, map_pow, aeval_X, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single 1]
    · have hz1 : evalChar z 1 = 1 := by change ((z.1 1 : Circle) : ℂ) = 1; rw [z.2.1]; rfl
      have hω1 : evalChar ω 1 = 1 := by change ((ω.1 1 : Circle) : ℂ) = 1; rw [ω.2.1]; rfl
      have hAcard : (A₀.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨0, h0⟩).ne'
      simp [hr'1, hz1, hω1, P_A, hAcard]
    · intro γ hγ hne
      by_cases h1norm : ‖((σ (emb γ) : K) : ℂ)‖ = 1
      · by_cases hr0 : r γ = 0
        · simp [r', hr0]
        · have hωeq : evalChar ω γ = ((σ (emb γ) : K) : ℂ) := by
            dsimp [evalChar, ω]; rw [h1norm]; simp
          rw [hωeq, (hσ_root γ hγ hne hr0).1, mul_zero]
      · simp [r', h1norm]
    · intro h; exact absurd h1S h
  let V : DualGroup Γ → ℝ → ℝ := fun w s => ∑ γ ∈ S, (r γ * evalChar w γ).re * kHyp M s (ℓ γ)
  have hbal : ∀ z : DualGroup Γ,
      ∑ a ∈ A₀, V (z * ω ^ a) (a : ℝ) =
      ∑ a ∈ A₀, ((a : ℝ) / (M : ℝ)) * (∑ γ ∈ S, r' γ * evalChar (z * ω ^ a) γ).re := fun z => by
    have hV_re : ∀ a : ℕ, V (z * ω ^ a) (a : ℝ) =
        (∑ γ ∈ S, r γ * evalChar z γ * (evalChar ω γ) ^ a * (kHyp M (a : ℝ) (ℓ γ) : ℂ)).re := fun a => by
      dsimp [V]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [hω_pow, ← mul_assoc, Complex.mul_re]
      simp
    have hR_re : ∀ a : ℕ, ((a : ℝ) / (M : ℝ)) * (∑ γ ∈ S, r' γ * evalChar (z * ω ^ a) γ).re =
        (∑ γ ∈ S, r' γ * evalChar z γ * (evalChar ω γ) ^ a * (((a : ℝ) / (M : ℝ) : ℝ) : ℂ)).re := fun a => by
      rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [hω_pow, ← mul_assoc, Complex.mul_re]
      simp [mul_comm]
    simp_rw [hV_re, hR_re, ← Complex.re_sum]
    congr 1
    rw [Finset.sum_comm, Finset.sum_comm (s := A₀)]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    by_cases hℓ0 : ℓ γ = 0
    · have hnorm1 : ‖((σ (emb γ) : K) : ℂ)‖ = 1 := (hℓ_zero_iff γ).mp hℓ0
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [r', hnorm1, kHyp, hℓ0]
    · have hr'0 : r' γ = 0 := by rw [hr'_eq, if_neg hℓ0]
      simp only [hr'0, zero_mul, Finset.sum_const_zero]
      by_cases hr0 : r γ = 0
      · simp [hr0]
      · have hne1 : γ ≠ 1 := fun h => hℓ0 (h ▸ hℓ1)
        obtain ⟨hroot1, hroot2⟩ := hσ_root γ hγ hne1 hr0
        have hsum1 : ∑ a ∈ A₀, ((Real.exp (ℓ γ) : ℝ) : ℂ) ^ a * (evalChar ω γ) ^ a = 0 := by
          have := hroot1
          rw [hσ_polar γ] at this
          simpa [P_A, mul_pow] using this
        have hsum2 : ∑ a ∈ A₀, ((Real.exp (-(ℓ γ)) : ℝ) : ℂ) ^ a * (evalChar ω γ) ^ a = 0 := by
          have hconj := congrArg (starRingEnd ℂ) hroot2
          rw [hσ_inv_polar γ] at hconj
          simp only [P_A, map_sum, map_pow, aeval_X, map_zero, mul_pow, map_mul,
            Complex.conj_ofReal, starRingEnd_self_apply] at hconj
          exact hconj
        have hsh_ne : (Real.sinh ((M : ℝ) * ℓ γ) : ℂ) ≠ 0 := by
          apply Complex.ofReal_ne_zero.mpr
          intro h
          have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
          exact mul_ne_zero hM0 hℓ0 (Real.sinh_strictMono.injective (h.trans Real.sinh_zero.symm))
        have hcancel_inner : ∑ a ∈ A₀, (evalChar ω γ) ^ a * (kHyp M (a : ℝ) (ℓ γ) : ℂ) = 0 := by
          have hsub : ∑ a ∈ A₀, (((Real.exp (ℓ γ) : ℝ) : ℂ) ^ a - ((Real.exp (-(ℓ γ)) : ℝ) : ℂ) ^ a) *
              (evalChar ω γ) ^ a = 0 := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, hsum1, hsum2, sub_self]
          have hterm : ∀ a : ℕ, (evalChar ω γ) ^ a * (kHyp M (a : ℝ) (ℓ γ) : ℂ) =
              (2 * (Real.sinh ((M : ℝ) * ℓ γ) : ℂ))⁻¹ *
                ((((Real.exp (ℓ γ) : ℝ) : ℂ) ^ a - ((Real.exp (-(ℓ γ)) : ℝ) : ℂ) ^ a) *
                  (evalChar ω γ) ^ a) := fun a => by
            simp only [kHyp, hℓ0, ↓reduceIte, Complex.ofReal_div]
            have hexp_sinh : ((Real.exp (ℓ γ) : ℝ) : ℂ) ^ a - ((Real.exp (-(ℓ γ)) : ℝ) : ℂ) ^ a =
                2 * (Real.sinh ((a : ℝ) * ℓ γ) : ℂ) := by
              rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
                ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.sinh_eq]
              push_cast
              ring_nf
            rw [hexp_sinh]
            field_simp [hsh_ne]
          simp_rw [hterm, ← Finset.mul_sum, hsub, mul_zero]
        calc ∑ a ∈ A₀, r γ * evalChar z γ * (evalChar ω γ) ^ a * (kHyp M (a : ℝ) (ℓ γ) : ℂ)
            = r γ * evalChar z γ * ∑ a ∈ A₀, (evalChar ω γ) ^ a * (kHyp M (a : ℝ) (ℓ γ) : ℂ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring
          _ = 0 := by rw [hcancel_inner, mul_zero]
  have hanchor' : (∑ γ ∈ S, r' γ).re = 1 := by
    let z := (ω ^ M)⁻¹
    have hzM : z * ω ^ M = 1 := inv_mul_cancel (ω ^ M)
    have hV_nonneg : ∀ a ∈ A₀, 0 ≤ V (z * ω ^ a) (a : ℝ) := fun a ha =>
      harmonic_minimum_principle hM S r ℓ hℓ1 hℓ_mul (fun w => (hbounds w).2.1)
        (z * ω ^ a) (a : ℝ) ⟨Nat.cast_nonneg a, Nat.cast_le.mpr (hM_le a ha)⟩
    have hVM_eq : V (z * ω ^ M) (M : ℝ) = (∑ γ ∈ S, r γ).re := by
      rw [hzM]
      dsimp [V]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [evalChar_one, mul_one, kHyp_self hM, mul_one]
    have hpart_re : ∑ a ∈ A₀, (∑ γ ∈ S, r' γ * evalChar (z * ω ^ a) γ).re = 1 := by
      have := congrArg Complex.re (hpart' z)
      simpa [Complex.re_sum] using this
    have hbal_z := hbal z
    have hdiff_id : 1 - (∑ γ ∈ S, r γ).re =
        (∑ a ∈ A₀.erase M, V (z * ω ^ a) (a : ℝ)) +
        ∑ a ∈ A₀.erase M, (1 - (a : ℝ) / (M : ℝ)) *
          (∑ γ ∈ S, r' γ * evalChar (z * ω ^ a) γ).re := by
      have hsplit_V : ∑ a ∈ A₀, V (z * ω ^ a) (a : ℝ) =
          V (z * ω ^ M) (M : ℝ) + ∑ a ∈ A₀.erase M, V (z * ω ^ a) (a : ℝ) :=
        (Finset.add_sum_erase _ _ hM_mem).symm
      have hsplit_f : ∑ a ∈ A₀, (1 - (a : ℝ) / (M : ℝ)) *
            (∑ γ ∈ S, r' γ * evalChar (z * ω ^ a) γ).re =
          ∑ a ∈ A₀.erase M, (1 - (a : ℝ) / (M : ℝ)) *
            (∑ γ ∈ S, r' γ * evalChar (z * ω ^ a) γ).re := by
        rw [← Finset.add_sum_erase _ _ hM_mem]
        have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        rw [div_self hM0, sub_self, zero_mul, zero_add]
      have hsub_sum : ∑ a ∈ A₀, (1 - (a : ℝ) / (M : ℝ)) *
            (∑ γ ∈ S, r' γ * evalChar (z * ω ^ a) γ).re =
          1 - ∑ a ∈ A₀, V (z * ω ^ a) (a : ℝ) := by
        simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hpart_re, hbal_z]
      rw [← hsplit_f, hsub_sum, hsplit_V, hVM_eq]
      ring
    have hsumV_nn : 0 ≤ ∑ a ∈ A₀.erase M, V (z * ω ^ a) (a : ℝ) :=
      Finset.sum_nonneg fun a ha => hV_nonneg a (Finset.mem_of_mem_erase ha)
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsumf_ge : (1 / (M : ℝ)) * (1 - (∑ γ ∈ S, r' γ).re) ≤
        ∑ a ∈ A₀.erase M, (1 - (a : ℝ) / (M : ℝ)) *
          (∑ γ ∈ S, r' γ * evalChar (z * ω ^ a) γ).re := by
      have herase_eq : ∑ a ∈ A₀.erase M, (∑ γ ∈ S, r' γ * evalChar (z * ω ^ a) γ).re =
          1 - (∑ γ ∈ S, r' γ).re := by
        have hsp := (Finset.add_sum_erase A₀
          (fun a => (∑ γ ∈ S, r' γ * evalChar (z * ω ^ a) γ).re) hM_mem).symm
        rw [hpart_re, hzM] at hsp
        have h1eq : (∑ γ ∈ S, r' γ * evalChar 1 γ).re = (∑ γ ∈ S, r' γ).re := by
          congr 1; refine Finset.sum_congr rfl fun γ _ => by rw [evalChar_one, mul_one]
        rw [h1eq] at hsp
        linarith
      rw [← herase_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have hneM : a ≠ M := (Finset.mem_erase.mp ha).1
      have hleM : a ≤ M := hM_le a (Finset.mem_of_mem_erase ha)
      have ha_le : (a : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (show a + 1 ≤ M by omega)
      have hcoeff : 1 / (M : ℝ) ≤ 1 - (a : ℝ) / (M : ℝ) := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hMpos]
        linarith
      exact mul_le_mul_of_nonneg_right hcoeff (hbounds' (z * ω ^ a)).2.1
    have hle1 : (∑ γ ∈ S, r' γ).re ≤ 1 := by
      have h := (hbounds' 1).2.2
      have h1eq : (∑ γ ∈ S, r' γ * evalChar 1 γ).re = (∑ γ ∈ S, r' γ).re := by
        congr 1; refine Finset.sum_congr rfl fun γ _ => by rw [evalChar_one, mul_one]
      rwa [h1eq] at h
    have hnonpos : (1 / (M : ℝ)) * (1 - (∑ γ ∈ S, r' γ).re) ≤ 0 := by linarith
    have hge1 : 1 - (∑ γ ∈ S, r' γ).re ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hnonpos hMpos.le
      rw [← mul_assoc, mul_one_div_cancel hMpos.ne', one_mul, mul_zero] at this
      exact this
    linarith
  refine ⟨hr'1, fun γ hγ hne hr'ne => ?_, hbounds', hanchor'⟩
  have hnorm1 : ‖((σ (emb γ) : K) : ℂ)‖ = 1 := by
    by_contra h
    exact hr'ne (by dsimp only; exact if_neg h)
  have hrne : r γ ≠ 0 := by
    intro h
    exact hr'ne (by dsimp only; simp [h])
  obtain ⟨h1, h2⟩ := hroot γ hγ hne hrne
  exact ⟨h1, h2, hnorm1⟩

/- Section 5: Kronecker's theorem and Galois iteration -/

private lemma prod_linear_coeff_norm_le {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (hα : ∀ i ∈ s, ‖α i‖ = 1) :
    ∀ j : ℕ, ‖(∏ i ∈ s, (X - C (α i))).coeff j‖ ≤ (2 : ℝ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | @insert i₀ s' hi₀ ih =>
    intro j
    rw [Finset.prod_insert hi₀, Finset.card_insert_of_notMem hi₀, pow_succ]
    let p : ℂ[X] := ∏ i ∈ s', (X - C (α i))
    change ‖((X - C (α i₀)) * p).coeff j‖ ≤ (2 : ℝ) ^ s'.card * 2
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hp : ∀ k : ℕ, ‖p.coeff k‖ ≤ (2 : ℝ) ^ s'.card :=
      ih (fun i hi => hα i (Finset.mem_insert_of_mem hi))
    have h1 : ‖(X * p).coeff j‖ ≤ (2 : ℝ) ^ s'.card := by
      cases j with
      | zero => simp
      | succ k => rw [Polynomial.coeff_X_mul]; exact hp k
    have h2 : ‖α i₀ * p.coeff j‖ ≤ (2 : ℝ) ^ s'.card := by
      rw [norm_mul, hα i₀ (Finset.mem_insert_self i₀ s'), one_mul]
      exact hp j
    have htri := norm_sub_le ((X * p).coeff j) (α i₀ * p.coeff j)
    linarith

private lemma prod_linear_coeff_isIntegral {ι R : Type*} [CommRing R]
    (s : Finset ι) (α : ι → R) (hα : ∀ i ∈ s, IsIntegral ℤ (α i)) :
    ∀ j : ℕ, IsIntegral ℤ ((∏ i ∈ s, (X - C (α i))).coeff j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | @insert i₀ s' hi₀ ih =>
    intro j
    rw [Finset.prod_insert hi₀]
    let p : R[X] := ∏ i ∈ s', (X - C (α i))
    change IsIntegral ℤ (((X - C (α i₀)) * p).coeff j)
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hp : ∀ k : ℕ, IsIntegral ℤ (p.coeff k) :=
      ih (fun i hi => hα i (Finset.mem_insert_of_mem hi))
    refine IsIntegral.sub ?_ (IsIntegral.mul (hα i₀ (Finset.mem_insert_self i₀ s')) (hp j))
    cases j with
    | zero => simpa using isIntegral_zero
    | succ k => rw [Polynomial.coeff_X_mul]; exact hp k

private lemma kronecker_root_of_unity {K : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] [hGal : IsGalois ℚ K] [Fintype (K ≃ₐ[ℚ] K)]
    (P : ℤ[X]) (hP_monic : P.Monic) (γ : K)
    (hγ_root : aeval (γ : ℂ) P = 0)
    (hγ_unit : ∀ σ : K ≃ₐ[ℚ] K, ‖((σ γ : K) : ℂ)‖ = 1) :
    ∃ d : ℕ, 0 < d ∧ ((γ : ℂ)) ^ d = 1 := by
  classical
  let D : ℕ := Fintype.card (K ≃ₐ[ℚ] K)
  have hγ_int : ∀ σ : K ≃ₐ[ℚ] K, IsIntegral ℤ (σ γ) := fun σ => by
    refine ⟨P, hP_monic, ?_⟩
    have h1 : aeval ((σ γ : K) : ℂ) P = 0 := by
      rw [aeval_intPoly_map_algEquiv σ P γ]
      have hK0 : aeval γ (P.map (algebraMap ℤ ℚ)) = 0 := by
        apply Subtype.ext
        rw [aeval_coe_K P γ, hγ_root]
        rfl
      rw [hK0, map_zero, ZeroMemClass.coe_zero]
    apply Subtype.ext
    change ((aeval (σ γ) P : K) : ℂ) = 0
    rw [aeval_coe_K_int P (σ γ), h1]
  let q : ℕ → K[X] := fun k => ∏ σ : K ≃ₐ[ℚ] K, (X - C ((σ γ) ^ k))
  have hq_monic : ∀ k : ℕ, (q k).Monic := fun k =>
    Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have hq_deg : ∀ k : ℕ, (q k).natDegree = D := fun k => by
    dsimp [q, D]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun σ _ => Polynomial.monic_X_sub_C _)]
    have h1 : ∀ σ : K ≃ₐ[ℚ] K, (X - C ((σ γ) ^ k)).natDegree = 1 := fun σ => Polynomial.natDegree_X_sub_C _
    simp_rw [h1]
    simp
  have hq_fixed : ∀ (k j : ℕ) (τ : K ≃ₐ[ℚ] K), τ ((q k).coeff j) = (q k).coeff j := by
    intro k j τ
    have hmap : (q k).map τ.toRingHom = q k := by
      dsimp [q]
      rw [Polynomial.map_prod]
      refine (Finset.prod_congr rfl fun σ _ => ?_).trans
        (Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl)
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      change X - C (τ ((σ γ) ^ k)) = X - C ((τ (σ γ)) ^ k)
      rw [map_pow]
    have hc := congrArg (fun p : K[X] => p.coeff j) hmap
    simpa [Polynomial.coeff_map] using hc
  have hfixed_bot : IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[ℚ] K)) = ⊥ :=
    ((IsGalois.tfae (F := ℚ) (E := K)).out 0 1).mp hGal
  have hq_int_coeff : ∀ k j : ℕ, ∃ z : ℤ, (z : K) = (q k).coeff j ∧ |z| ≤ (2 : ℤ) ^ D := by
    intro k j
    have hmem_bot : (q k).coeff j ∈ (⊥ : IntermediateField ℚ K) := by
      rw [← hfixed_bot]
      intro ⟨τ, _⟩
      exact hq_fixed k j τ
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem_bot
    have hint_K : IsIntegral ℤ ((q k).coeff j) :=
      prod_linear_coeff_isIntegral (R := K) (Finset.univ : Finset (K ≃ₐ[ℚ] K))
        (fun σ : K ≃ₐ[ℚ] K => (σ γ) ^ k) (fun σ _ => (hγ_int σ).pow k) j
    rw [← hc] at hint_K
    have hint_Q : IsIntegral ℤ c :=
      (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hint_K
    obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hint_Q
    refine ⟨z, ?_, ?_⟩
    · calc (z : K) = algebraMap ℚ K (algebraMap ℤ ℚ z) := by simp
        _ = algebraMap ℚ K c := by rw [hz]
        _ = (q k).coeff j := hc
    · have hnorm_le : ‖(((q k).coeff j : K) : ℂ)‖ ≤ (2 : ℝ) ^ D := by
        have hmapC : (q k).map K.val.toRingHom =
            ∏ σ : K ≃ₐ[ℚ] K, (X - C ((((σ γ) ^ k : K) : ℂ))) := by
          dsimp [q]
          rw [Polynomial.map_prod]
          refine Finset.prod_congr rfl fun σ _ => by
            simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        have hcC : (((q k).coeff j : K) : ℂ) = ((q k).map K.val.toRingHom).coeff j := by
          rw [Polynomial.coeff_map]; rfl
        rw [hcC, hmapC]
        have hbd := prod_linear_coeff_norm_le (Finset.univ : Finset (K ≃ₐ[ℚ] K))
          (fun σ => (((σ γ) ^ k : K) : ℂ))
          (fun σ _ => by
            change ‖(((σ γ : K) : ℂ)) ^ k‖ = 1
            rw [norm_pow, hγ_unit σ, one_pow]) j
        simpa [D, Finset.card_univ] using hbd
      have hcastz : (((q k).coeff j : K) : ℂ) = (z : ℂ) := by
        have h1 : (z : K) = (q k).coeff j := by
          calc (z : K) = algebraMap ℚ K (algebraMap ℤ ℚ z) := by simp
            _ = algebraMap ℚ K c := by rw [hz]
            _ = (q k).coeff j := hc
        rw [← h1]
        simp
      rw [hcastz, Complex.norm_intCast] at hnorm_le
      exact_mod_cast hnorm_le
  let B : Set ℤ := Set.Icc (-(2 : ℤ) ^ D) ((2 : ℤ) ^ D)
  have hB_fin : B.Finite := Set.finite_Icc _ _
  have : Finite B := hB_fin.to_subtype
  let encode : ℕ → (Fin (D + 1) → B) := fun k j =>
    ⟨(hq_int_coeff k j.val).choose, by
      have habs := (hq_int_coeff k j.val).choose_spec.2
      exact abs_le.mp habs⟩
  have hrange_q_fin : (Set.range q).Finite := by
    have hsub : Set.range q ⊆ Set.range (fun v : Fin (D + 1) → B =>
        ∑ j : Fin (D + 1), Polynomial.monomial j.val ((v j : ℤ) : K)) := by
      rintro _ ⟨k, rfl⟩
      refine ⟨encode k, ?_⟩
      ext j
      rw [Polynomial.finsetSum_coeff]
      by_cases hj : j ≤ D
      · have hjlt : j < D + 1 := Nat.lt_succ_of_le hj
        rw [Finset.sum_eq_single ⟨j, hjlt⟩]
        · simp [encode, (hq_int_coeff k j).choose_spec.1]
        · intro i _ hne
          rw [Polynomial.coeff_monomial, if_neg]
          intro h; exact hne (Fin.ext h)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hq_deg k]; omega)]
        congr 1
        exact Finset.sum_eq_zero fun i _ => by rw [Polynomial.coeff_monomial, if_neg (by omega)]
    exact (Set.finite_range _).subset hsub
  have hrange_pow_fin : (Set.range (fun k : ℕ => γ ^ k)).Finite := by
    have hsub : Set.range (fun k : ℕ => γ ^ k) ⊆ ⋃ p ∈ Set.range q, (p.roots.toFinset : Set K) := by
      rintro _ ⟨k, rfl⟩
      rw [Set.mem_iUnion]
      refine ⟨q k, ?_⟩
      rw [Set.mem_iUnion]
      refine ⟨⟨k, rfl⟩, ?_⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hq_monic k).ne_zero,
        Polynomial.IsRoot.def]
      dsimp [q]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (1 : K ≃ₐ[ℚ] K)) ?_
      simp
    exact (hrange_q_fin.biUnion fun p _ => p.roots.toFinset.finite_toSet).subset hsub
  have : Finite (Set.range (fun k : ℕ => γ ^ k)) := hrange_pow_fin.to_subtype
  obtain ⟨k₁, k₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨γ ^ k, ⟨k, rfl⟩⟩ : Set.range (fun k : ℕ => γ ^ k)))
  have hpow_eq : ((γ : ℂ)) ^ k₁ = ((γ : ℂ)) ^ k₂ := by
    have h := congrArg (fun x : Set.range (fun k : ℕ => γ ^ k) => ((x.1 : K) : ℂ)) heq
    simpa using h
  have hγ_ne0 : (γ : ℂ) ≠ 0 := by
    intro h
    have h1 := hγ_unit 1
    simp [h] at h1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨k₂ - k₁, Nat.sub_pos_of_lt hlt, ?_⟩
    have hmul : (γ : ℂ) ^ k₁ * (γ : ℂ) ^ (k₂ - k₁) = (γ : ℂ) ^ k₁ * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hpow_eq]
    exact mul_left_cancel₀ (pow_ne_zero k₁ hγ_ne0) hmul
  · refine ⟨k₁ - k₂, Nat.sub_pos_of_lt hgt, ?_⟩
    have hmul : (γ : ℂ) ^ k₂ * (γ : ℂ) ^ (k₁ - k₂) = (γ : ℂ) ^ k₂ * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, hpow_eq]
    exact mul_left_cancel₀ (pow_ne_zero k₂ hγ_ne0) hmul

/- Section 6: Assembly of the main theorem -/

private theorem periodic_weak_tiling (A : Finset ℤ) (w : ℤ → ℝ≥0∞)
    (hA : A.Nonempty) (hw0 : w 0 = 1) (hrows : ∀ j : ℤ, ∑ a ∈ A, w (j - a) = 1) :
    ∃ m : ℕ, 0 < m ∧ ∃ u : ℤ → ℝ≥0∞,
      u 0 = 1 ∧ Function.Periodic u (m : ℤ) ∧ ∀ j : ℤ, ∑ a ∈ A, u (j - a) = 1 := by
  classical
  have hw_le1 : ∀ k : ℤ, w k ≤ 1 := by
    intro k
    obtain ⟨a₀, ha₀⟩ := hA
    calc w k = w ((k + a₀) - a₀) := by ring_nf
      _ ≤ ∑ a ∈ A, w ((k + a₀) - a) := Finset.single_le_sum (f := fun a => w ((k + a₀) - a)) (fun _ _ => zero_le) ha₀
      _ = 1 := hrows (k + a₀)
  have hw_ne_top : ∀ k : ℤ, w k ≠ ⊤ := fun k => ne_top_of_le_ne_top ENNReal.one_ne_top (hw_le1 k)
  let x : ℤ → ℝ := fun k => (w k).toReal
  have hx0 : ∀ k : ℤ, 0 ≤ x k := fun k => ENNReal.toReal_nonneg
  have hx1 : ∀ k : ℤ, x k ≤ 1 := fun k => by
    simpa [x] using ENNReal.toReal_mono ENNReal.one_ne_top (hw_le1 k)
  have hx_zero : x 0 = 1 := by simp [x, hw0]
  have hx_rows : ∀ j : ℤ, ∑ a ∈ A, x (j - a) = 1 := fun j => by
    have h := congrArg ENNReal.toReal (hrows j)
    rw [ENNReal.toReal_sum (fun a _ => hw_ne_top (j - a)), ENNReal.toReal_one] at h
    exact h
  let a_min : ℤ := A.min' hA
  let A₀ : Finset ℕ := A.image (fun a => (a - a_min).toNat)
  have hA₀_mem_iff : ∀ a ∈ A, ((a - a_min).toNat : ℤ) = a - a_min := fun a ha =>
    Int.toNat_of_nonneg (sub_nonneg.mpr (A.min'_le a ha))
  have h0_mem : 0 ∈ A₀ := by
    refine Finset.mem_image.mpr ⟨a_min, A.min'_mem hA, ?_⟩
    simp
  have hA₀_ne : A₀.Nonempty := ⟨0, h0_mem⟩
  have hconv₀ : ∀ j : ℤ, ∑ a ∈ A₀, x (j - (a : ℤ)) = 1 := fun j => by
    dsimp [A₀]
    rw [Finset.sum_image]
    · calc ∑ a ∈ A, x (j - ((a - a_min).toNat : ℤ))
          = ∑ a ∈ A, x ((j + a_min) - a) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [hA₀_mem_iff a ha]; ring_nf
        _ = 1 := hx_rows (j + a_min)
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := hA₀_mem_iff a₁ ha₁
      have h2 := hA₀_mem_iff a₂ ha₂
      have hcast : ((a₁ - a_min).toNat : ℤ) = ((a₂ - a_min).toNat : ℤ) := congrArg Nat.cast heq
      linarith
  let M : ℕ := A₀.max' hA₀_ne
  have hM_mem : M ∈ A₀ := A₀.max'_mem hA₀_ne
  have hM_le : ∀ a ∈ A₀, a ≤ M := fun a ha => A₀.le_max' a ha
  by_cases hM0 : M = 0
  · refine ⟨1, Nat.one_pos, fun _ => 1, rfl, fun _ => rfl, fun j => ?_⟩
    have hA_sub : A = {a_min} := by
      ext a
      simp only [Finset.mem_singleton]
      constructor
      · intro ha
        have hle : (a - a_min).toNat ≤ 0 := hM0 ▸ hM_le _ (Finset.mem_image_of_mem _ ha)
        have hge := A.min'_le a ha
        omega
      · rintro rfl; exact A.min'_mem hA
    rw [hA_sub, Finset.sum_singleton]
  have hM : 0 < M := Nat.pos_of_ne_zero hM0
  let P_A : ℤ[X] := ∑ a ∈ A₀, X ^ a
  let P_Q : ℚ[X] := P_A.map (algebraMap ℤ ℚ)
  have hPA_monic : P_A.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg : P_A.natDegree = M := by
      apply le_antisymm
      · refine (Polynomial.natDegree_sum_le A₀ (fun a => (X : ℤ[X]) ^ a)).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le M, fun a ha => ?_⟩
        dsimp only [Function.comp_apply]
        rw [Polynomial.natDegree_X_pow]
        exact hM_le a ha
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single M]
        · simp
        · intro a _ haM; rw [Polynomial.coeff_X_pow, if_neg haM.symm]
        · intro h; exact absurd hM_mem h
    rw [hdeg, Polynomial.finsetSum_coeff, Finset.sum_eq_single M]
    · simp
    · intro a _ haM; rw [Polynomial.coeff_X_pow, if_neg haM.symm]
    · intro h; exact absurd hM_mem h
  obtain ⟨Λ, c, hΛ_prop, hx_exp⟩ := weak_tiling_expansion A₀ h0_mem M hM_mem hM_le x hx0 hx1 hconv₀
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P_Q.rootSet ℂ)
  have hsplits_Q : (P_Q.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hSplit : Polynomial.IsSplittingField ℚ K P_Q :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplits_Q
  have : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K P_Q
  have : Normal ℚ K := Normal.of_isSplittingField P_Q
  have : IsGalois ℚ K := {}
  have : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite (K ≃ₐ[ℚ] K)
  let Λ_circ : Finset Circle := Λ.attach.image fun μ => ⟨μ.1, mem_sphere_zero_iff_norm.mpr (hΛ_prop μ.1 μ.2).1⟩
  let Γ : Subgroup Circle := Subgroup.closure (Λ_circ : Set Circle)
  have hΓK : ∀ γ : Γ, ((γ : Circle) : ℂ) ∈ K := by
    intro ⟨γ, hγ⟩
    refine Subgroup.closure_induction (p := fun (u : Circle) _ => (u : ℂ) ∈ K)
      (fun u hu => ?_) (K.one_mem) (fun u v _ _ hu hv => K.mul_mem hu hv)
      (fun u _ hu => ?_) hγ
    · obtain ⟨⟨μ, hμ⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      refine IntermediateField.subset_adjoin ℚ (P_Q.rootSet ℂ) ?_
      have hPQ_ne : P_Q ≠ 0 := (hPA_monic.map (algebraMap ℤ ℚ)).ne_zero
      rw [Polynomial.mem_rootSet_of_ne hPQ_ne]
      have h1 : aeval μ P_Q = aeval μ P_A := Polynomial.aeval_map_algebraMap ℚ μ P_A
      rw [h1]
      exact (hΛ_prop μ hμ).2.2.1
    · have hinv : ((u⁻¹ : Circle) : ℂ) = ((u : ℂ))⁻¹ := by
        have hm : (u : ℂ) * ((u⁻¹ : Circle) : ℂ) = 1 := by
          rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
        exact eq_inv_of_mul_eq_one_right hm
      rw [hinv]
      exact K.inv_mem hu
  let S : Finset Γ := insert 1 (Λ.attach.image fun μ =>
    ⟨⟨μ.1, mem_sphere_zero_iff_norm.mpr (hΛ_prop μ.1 μ.2).1⟩,
      Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨μ, Finset.mem_attach _ _, rfl⟩))⟩)
  have h1S : (1 : Γ) ∈ S := Finset.mem_insert_self 1 _
  let r₀ : Γ → ℂ := fun γ => if γ = 1 then 1 / (A₀.card : ℂ) else c ((γ : Circle) : ℂ)
  have hr₀_1 : r₀ 1 = 1 / (A₀.card : ℂ) := by simp [r₀]
  have hS_root : ∀ γ ∈ S, γ ≠ 1 → r₀ γ ≠ 0 →
      aeval ((γ : Circle) : ℂ) P_A = 0 ∧ aeval (((γ⁻¹ : Γ) : Circle) : ℂ) P_A = 0 := by
    intro γ hγ hne _
    rcases Finset.mem_insert.mp hγ with rfl | hmem
    · exact absurd rfl hne
    · obtain ⟨⟨μ, hμ⟩, _, hγ_eq⟩ := Finset.mem_image.mp hmem
      have hγ_coe : ((γ : Circle) : ℂ) = μ :=
        congrArg (fun u : Γ => ((u : Circle) : ℂ)) hγ_eq.symm
      have hinv_coe : (((γ⁻¹ : Γ) : Circle) : ℂ) = μ⁻¹ := by
        have hm : μ * (((γ⁻¹ : Γ) : Circle) : ℂ) = 1 := by
          rw [← hγ_coe, ← Circle.coe_mul]
          change ((γ * γ⁻¹ : Γ) : Circle).val = 1
          simp
        exact eq_inv_of_mul_eq_one_right hm
      rw [hγ_coe, hinv_coe]
      exact ⟨(hΛ_prop μ hμ).2.2.1, (hΛ_prop μ hμ).2.2.2⟩
  let g : DualGroup Γ := dualInclude Γ
  have hf₀_orbit : ∀ n : ℤ, ∑ γ ∈ S, r₀ γ * evalChar (g ^ n) γ = (x n : ℂ) := by
    intro n
    have hg_pow : ∀ γ : Γ, evalChar (g ^ n) γ = (((γ : Circle) : ℂ)) ^ n := fun γ => by
      rw [evalChar_zpow, evalChar_dualInclude]
    simp_rw [hg_pow]
    have h1_not_in : (1 : Γ) ∉ Λ.attach.image (fun μ =>
        (⟨⟨μ.1, mem_sphere_zero_iff_norm.mpr (hΛ_prop μ.1 μ.2).1⟩,
          Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨μ, Finset.mem_attach _ _, rfl⟩))⟩ : Γ)) := by
      intro h
      obtain ⟨⟨μ, hμ⟩, _, heq⟩ := Finset.mem_image.mp h
      have hμ1 : μ = 1 := congrArg (fun u : Γ => ((u : Circle) : ℂ)) heq
      exact (hΛ_prop μ hμ).2.1 hμ1
    rw [Finset.sum_insert h1_not_in, hr₀_1, hx_exp n]
    have h1coe : (((1 : Γ) : Circle) : ℂ) = 1 := rfl
    rw [h1coe, one_zpow, mul_one]
    congr 1
    rw [Finset.sum_image]
    · calc ∑ μ ∈ Λ.attach, r₀ _ * μ.1 ^ n
          = ∑ μ ∈ Λ.attach, c μ.1 * μ.1 ^ n := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            have hne1 : (⟨⟨μ.1, mem_sphere_zero_iff_norm.mpr (hΛ_prop μ.1 μ.2).1⟩,
                Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨μ, Finset.mem_attach _ _, rfl⟩))⟩ : Γ) ≠ 1 := fun h =>
              (hΛ_prop μ.1 μ.2).2.1 (congrArg (fun u : Γ => ((u : Circle) : ℂ)) h)
            dsimp only [r₀]
            rw [if_neg hne1]
        _ = ∑ μ ∈ Λ, c μ * μ ^ n := Finset.sum_attach Λ (fun μ => c μ * μ ^ n)
    · intro a _ b _ heq
      apply Subtype.ext
      exact congrArg (fun u : Γ => ((u : Circle) : ℂ)) heq
  have hf₀_bounds : ∀ z : DualGroup Γ,
      (∑ γ ∈ S, r₀ γ * evalChar z γ).im = 0 ∧
      0 ≤ (∑ γ ∈ S, r₀ γ * evalChar z γ).re ∧
      (∑ γ ∈ S, r₀ γ * evalChar z γ).re ≤ 1 := by
    let F : DualGroup Γ → ℂ := fun z => ∑ γ ∈ S, r₀ γ * evalChar z γ
    have hF_cont : Continuous F :=
      continuous_finsetSum S fun γ _ => continuous_const.mul (continuous_evalChar γ)
    let Cset : Set ℂ := {w : ℂ | w.im = 0 ∧ 0 ≤ w.re ∧ w.re ≤ 1}
    have hC_closed : IsClosed Cset := by
      have : Cset = (Complex.im ⁻¹' {0}) ∩ (Complex.re ⁻¹' Set.Icc 0 1) := by
        ext w; simp [Cset]
      rw [this]
      exact (isClosed_singleton.preimage Complex.continuous_im).inter
        (isClosed_Icc.preimage Complex.continuous_re)
    have hpre_closed : IsClosed (F ⁻¹' Cset) := hC_closed.preimage hF_cont
    have hrange_sub : Set.range (fun n : ℤ => g ^ n) ⊆ F ⁻¹' Cset := by
      rintro _ ⟨n, rfl⟩
      change (F (g ^ n)).im = 0 ∧ 0 ≤ (F (g ^ n)).re ∧ (F (g ^ n)).re ≤ 1
      dsimp only [F]
      rw [hf₀_orbit n]
      exact ⟨Complex.ofReal_im _, by simpa using hx0 n, by simpa using hx1 n⟩
    have huniv : F ⁻¹' Cset = Set.univ := by
      rw [← Set.univ_subset_iff, ← (dense_zpowers_dualInclude Γ).closure_eq]
      exact closure_minimal hrange_sub hpre_closed
    intro z
    have hz : z ∈ F ⁻¹' Cset := huniv.symm ▸ Set.mem_univ z
    exact hz
  have hf₀_anchor : (∑ γ ∈ S, r₀ γ).re = 1 := by
    have h := hf₀_orbit 0
    have h0' : ∑ γ ∈ S, r₀ γ = (x 0 : ℂ) := by
      simpa [zpow_zero, evalChar_one] using h
    rw [h0', hx_zero]
    simp
  have hiter : ∀ T : Finset (K ≃ₐ[ℚ] K), ∃ r : Γ → ℂ,
      r 1 = 1 / (A₀.card : ℂ) ∧
      (∀ γ ∈ S, γ ≠ 1 → r γ ≠ 0 →
        aeval ((γ : Circle) : ℂ) P_A = 0 ∧
        aeval (((γ⁻¹ : Γ) : Circle) : ℂ) P_A = 0 ∧
        ∀ σ ∈ T, ‖((σ ⟨((γ : Circle) : ℂ), hΓK γ⟩ : K) : ℂ)‖ = 1) ∧
      (∀ z : DualGroup Γ,
        (∑ γ ∈ S, r γ * evalChar z γ).im = 0 ∧
        0 ≤ (∑ γ ∈ S, r γ * evalChar z γ).re ∧
        (∑ γ ∈ S, r γ * evalChar z γ).re ≤ 1) ∧
      (∑ γ ∈ S, r γ).re = 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨r₀, hr₀_1, fun γ hγ hne hrne =>
        ⟨(hS_root γ hγ hne hrne).1, (hS_root γ hγ hne hrne).2, fun _ h => absurd h (Finset.notMem_empty _)⟩,
        hf₀_bounds, hf₀_anchor⟩
    | @insert σ₀ T' hσ₀ ih =>
      obtain ⟨r, hr1, hr_root, hr_bounds, hr_anchor⟩ := ih
      have hstep := galois_filter_step h0_mem hM hM_mem hM_le hΓK S h1S r hr1
        (fun γ hγ hne hrne => ⟨(hr_root γ hγ hne hrne).1, (hr_root γ hγ hne hrne).2.1⟩)
        hr_bounds hr_anchor σ₀
      obtain ⟨hr'1, hr'_root, hr'_bounds, hr'_anchor⟩ := hstep
      refine ⟨fun γ => if ‖((σ₀ ⟨((γ : Circle) : ℂ), hΓK γ⟩ : K) : ℂ)‖ = 1 then r γ else 0,
        hr'1, fun γ hγ hne hr'ne => ?_, hr'_bounds, hr'_anchor⟩
      have hrne : r γ ≠ 0 := by intro h; exact hr'ne (by simp [h])
      obtain ⟨h1, h2, hσ₀_norm⟩ := hr'_root γ hγ hne hr'ne
      refine ⟨h1, h2, fun σ hσ => ?_⟩
      rcases Finset.mem_insert.mp hσ with rfl | hσ'
      · exact hσ₀_norm
      · exact (hr_root γ hγ hne hrne).2.2 σ hσ'
  obtain ⟨r_fin, hr_fin1, hr_fin_root, hr_fin_bounds, hr_fin_anchor⟩ := hiter Finset.univ
  have hord : ∀ γ ∈ S, r_fin γ ≠ 0 → ∃ d : ℕ, 0 < d ∧ (((γ : Circle) : ℂ)) ^ d = 1 := by
    intro γ hγ hrne
    by_cases h1 : γ = 1
    · subst h1; exact ⟨1, Nat.one_pos, by simp⟩
    · obtain ⟨hroot_γ, _, hall_unit⟩ := hr_fin_root γ hγ h1 hrne
      exact kronecker_root_of_unity P_A hPA_monic ⟨((γ : Circle) : ℂ), hΓK γ⟩ hroot_γ
        (fun σ => hall_unit σ (Finset.mem_univ σ))
  let S_supp : Finset Γ := S.filter (fun γ => r_fin γ ≠ 0)
  let degOf : Γ → ℕ := fun γ =>
    if h : γ ∈ S_supp then (hord γ (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2).choose else 1
  let m : ℕ := ∏ γ ∈ S_supp, degOf γ
  have hm_pos : 0 < m := Finset.prod_pos fun γ hγ => by
    dsimp [degOf]; rw [dif_pos hγ]
    exact (hord γ (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hγ).2).choose_spec.1
  have hpow_m : ∀ γ ∈ S_supp, (((γ : Circle) : ℂ)) ^ m = 1 := by
    intro γ hγ
    have hdvd : degOf γ ∣ m := Finset.dvd_prod_of_mem degOf hγ
    obtain ⟨k, hk⟩ := hdvd
    have hpow_d : (((γ : Circle) : ℂ)) ^ (degOf γ) = 1 := by
      dsimp [degOf]; rw [dif_pos hγ]
      exact (hord γ (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hγ).2).choose_spec.2
    rw [hk, pow_mul, hpow_d, one_pow]
  let y : ℤ → ℝ := fun n => (∑ γ ∈ S, r_fin γ * evalChar (g ^ n) γ).re
  have hy_nonneg : ∀ n : ℤ, 0 ≤ y n := fun n => (hr_fin_bounds (g ^ n)).2.1
  have hy_zero : y 0 = 1 := by
    dsimp [y]
    have hsum : ∑ γ ∈ S, r_fin γ * evalChar (g ^ (0 : ℤ)) γ = ∑ γ ∈ S, r_fin γ :=
      Finset.sum_congr rfl fun γ _ => by rw [zpow_zero, evalChar_one, mul_one]
    rw [hsum, hr_fin_anchor]
  have hy_per : Function.Periodic y (m : ℤ) := by
    intro n
    dsimp [y]
    congr 1
    refine Finset.sum_congr rfl fun γ hγ => ?_
    by_cases hr0 : r_fin γ = 0
    · simp [hr0]
    · have hmem : γ ∈ S_supp := Finset.mem_filter.mpr ⟨hγ, hr0⟩
      rw [evalChar_zpow, evalChar_zpow, evalChar_dualInclude,
        zpow_add₀ (Circle.coe_ne_zero (γ : Circle)), zpow_natCast, hpow_m γ hmem, mul_one]
  have hy_conv₀ : ∀ j : ℤ, ∑ a ∈ A₀, y (j - (a : ℤ)) = 1 := by
    intro j
    dsimp [y]
    rw [← Complex.re_sum]
    have hsumC : ∑ a ∈ A₀, ∑ γ ∈ S, r_fin γ * evalChar (g ^ (j - (a : ℤ))) γ = 1 := by
      dsimp only [g]
      simp_rw [evalChar_zpow, evalChar_dualInclude]
      rw [Finset.sum_comm]
      have hinner : ∀ γ ∈ S, ∑ a ∈ A₀, r_fin γ * (((γ : Circle) : ℂ)) ^ (j - (a : ℤ)) =
          r_fin γ * (((γ : Circle) : ℂ)) ^ j * aeval (((γ⁻¹ : Γ) : Circle) : ℂ) P_A := fun γ _ => by
        have hinv_coe : (((γ⁻¹ : Γ) : Circle) : ℂ) = (((γ : Circle) : ℂ))⁻¹ := by
          have hm : (((γ : Circle) : ℂ)) * (((γ⁻¹ : Γ) : Circle) : ℂ) = 1 := by
            rw [← Circle.coe_mul]
            change ((γ * γ⁻¹ : Γ) : Circle).val = 1
            simp
          exact eq_inv_of_mul_eq_one_right hm
        simp only [P_A, map_sum, map_pow, aeval_X, Finset.mul_sum, hinv_coe]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [zpow_sub₀ (Circle.coe_ne_zero (γ : Circle)), zpow_natCast, div_eq_mul_inv, inv_pow, mul_assoc]
      rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single 1]
      · have hAcard : (A₀.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨0, h0_mem⟩).ne'
        simp [hr_fin1, P_A, hAcard]
      · intro γ hγ hne
        by_cases hr0 : r_fin γ = 0
        · simp [hr0]
        · rw [(hr_fin_root γ hγ hne hr0).2.1, mul_zero]
      · intro h; exact absurd h1S h
    rw [hsumC]
    simp
  have hy_conv : ∀ j : ℤ, ∑ a ∈ A, y (j - a) = 1 := fun j => by
    have h := hy_conv₀ (j - a_min)
    dsimp [A₀] at h
    rw [Finset.sum_image] at h
    · convert h using 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hA₀_mem_iff a ha]
      ring_nf
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := hA₀_mem_iff a₁ ha₁
      have h2 := hA₀_mem_iff a₂ ha₂
      have hcast : ((a₁ - a_min).toNat : ℤ) = ((a₂ - a_min).toNat : ℤ) := congrArg Nat.cast heq
      linarith
  let u : ℤ → ℝ≥0∞ := fun n => ENNReal.ofReal (y n)
  refine ⟨m, hm_pos, u, ?_, fun n => congrArg ENNReal.ofReal (hy_per n), fun j => ?_⟩
  · simp [u, hy_zero]
  · dsimp [u]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hy_nonneg (j - a)), hy_conv j, ENNReal.ofReal_one]

end WeakTilingPeriodicity

theorem OMA.solution : OMA.R_WeakTiling_problem_4_2_R1_H2_R2.H1 := by
  intro A w hA hw0 hrows _
  exact WeakTilingPeriodicity.periodic_weak_tiling A w hA hw0 hrows
