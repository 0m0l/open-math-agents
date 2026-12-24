import OMAStatements.S_mo_458322
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped BigOperators Classical

namespace OMA.X_mo_458322

open SimpleGraph

/-! ## Section 1: Geometric representation and separating symmetric cuts for Coxeter Cayley graphs -/

section CoxeterGeometric

/-- Chebyshev polynomials of the second kind evaluated at `c`, indexed so `cheb c 0 = 0`, `cheb c 1 = 1`. -/
def cheb (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * c * cheb c (n + 1) - cheb c n

lemma cheb_one (n : ℕ) : cheb 1 n = (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [cheb]
    | 1 => simp [cheb]
    | n + 2 =>
      rw [cheb, ih (n + 1) (by omega), ih n (by omega)]
      push_cast
      ring

lemma cheb_cos (θ : ℝ) (hsin : Real.sin θ ≠ 0) (n : ℕ) :
    cheb (Real.cos θ) n = Real.sin (n * θ) / Real.sin θ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [cheb]
    | 1 => simp [cheb, div_self hsin]
    | n + 2 =>
      rw [cheb, ih (n + 1) (by omega), ih n (by omega)]
      have h1 : Real.sin (((n + 2 : ℕ) : ℝ) * θ) =
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
          Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
        have : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
        rw [this, Real.sin_add]
      have h2 : Real.sin ((n : ℝ) * θ) =
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
          Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
        have : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
        rw [this, Real.sin_sub]
      have h3 : Real.sin (θ * ((n + 2 : ℕ) : ℝ)) + Real.sin (θ * (n : ℝ)) =
          2 * Real.cos θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
        rw [mul_comm θ ((n + 2 : ℕ) : ℝ), mul_comm θ (n : ℝ)]
        linarith
      field_simp [hsin]
      linarith

lemma sin_pi_div_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.sin (Real.pi / (m : ℝ)) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hm' : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    exact div_lt_self Real.pi_pos hm'

lemma cos_pi_div_nonneg {m : ℕ} (hm : 2 ≤ m) : 0 ≤ Real.cos (Real.pi / (m : ℝ)) := by
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · linarith [div_pos Real.pi_pos (show (0 : ℝ) < m by positivity), Real.pi_pos]
  · have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hm'

lemma cheb_cos_pi_div_pos {m n : ℕ} (hm : 2 ≤ m) (hn0 : 0 < n) (hnm : n < m) :
    0 < cheb (Real.cos (Real.pi / (m : ℝ))) n := by
  have hsin := sin_pi_div_pos hm
  rw [cheb_cos _ hsin.ne']
  apply div_pos _ hsin
  apply Real.sin_pos_of_pos_of_lt_pi
  · have : (0 : ℝ) < n := by exact_mod_cast hn0
    positivity
  · have hn' : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
    have hm0 : (0 : ℝ) < m := by positivity
    calc (n : ℝ) * (Real.pi / m) = ((n : ℝ) / m) * Real.pi := by ring
      _ < 1 * Real.pi := by
        apply mul_lt_mul_of_pos_right _ Real.pi_pos
        exact (div_lt_one hm0).mpr hn'
      _ = Real.pi := one_mul _

lemma cheb_cos_pi_div_nonneg {m n : ℕ} (hm : 2 ≤ m) (hnm : n ≤ m) :
    0 ≤ cheb (Real.cos (Real.pi / (m : ℝ))) n := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn0
  · simp [cheb]
  · rcases eq_or_lt_of_le hnm with rfl | hlt
    · have hsin := sin_pi_div_pos hm
      rw [cheb_cos _ hsin.ne']
      have hn0' : (n : ℝ) ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ hn0', Real.sin_pi, zero_div]
    · exact (cheb_cos_pi_div_pos hm hn0 hlt).le

/-- Entry `B(e_i, e_j)` of the Tits bilinear form for a Coxeter matrix `M`. -/
noncomputable def Bentry {k : ℕ} (M : CoxeterMatrix (Fin k)) (i j : Fin k) : ℝ :=
  if M i j = 0 then -1 else -Real.cos (Real.pi / (M i j : ℝ))

lemma Bentry_self {k : ℕ} (M : CoxeterMatrix (Fin k)) (i : Fin k) : Bentry M i i = 1 := by
  simp [Bentry]

lemma Bentry_symm {k : ℕ} (M : CoxeterMatrix (Fin k)) (i j : Fin k) :
    Bentry M i j = Bentry M j i := by
  simp [Bentry, M.symmetric i j]

lemma Bentry_nonpos_of_ne {k : ℕ} (M : CoxeterMatrix (Fin k)) {i j : Fin k} (hij : i ≠ j) :
    Bentry M i j ≤ 0 := by
  unfold Bentry
  split_ifs with h0
  · linarith
  · have hne1 : M i j ≠ 1 := M.off_diagonal i j hij
    have hm : 2 ≤ M i j := by omega
    linarith [cos_pi_div_nonneg hm]

/-- The symmetric Tits bilinear form on `Fin k → ℝ`. -/
noncomputable def Bform {k : ℕ} (M : CoxeterMatrix (Fin k)) (u v : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, Bentry M i j * u i * v j

lemma Bform_basis_left {k : ℕ} (M : CoxeterMatrix (Fin k)) (i : Fin k) (v : Fin k → ℝ) :
    Bform M (Pi.single i 1) v = ∑ j : Fin k, Bentry M i j * v j := by
  unfold Bform
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ hai
    simp [Pi.single_eq_of_ne hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma Bform_basis {k : ℕ} (M : CoxeterMatrix (Fin k)) (i j : Fin k) :
    Bform M (Pi.single i 1) (Pi.single j 1) = Bentry M i j := by
  rw [Bform_basis_left, Finset.sum_eq_single j]
  · simp
  · intro a _ haj; simp [Pi.single_eq_of_ne haj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma Bform_symm {k : ℕ} (M : CoxeterMatrix (Fin k)) (u v : Fin k → ℝ) :
    Bform M u v = Bform M v u := by
  unfold Bform
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Bentry_symm]
  ring

lemma Bform_add_right {k : ℕ} (M : CoxeterMatrix (Fin k)) (u v₁ v₂ : Fin k → ℝ) :
    Bform M u (v₁ + v₂) = Bform M u v₁ + Bform M u v₂ := by
  unfold Bform
  simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma Bform_smul_right {k : ℕ} (M : CoxeterMatrix (Fin k)) (u : Fin k → ℝ) (a : ℝ) (v : Fin k → ℝ) :
    Bform M u (a • v) = a * Bform M u v := by
  unfold Bform
  simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Bform_sub_right {k : ℕ} (M : CoxeterMatrix (Fin k)) (u v₁ v₂ : Fin k → ℝ) :
    Bform M u (v₁ - v₂) = Bform M u v₁ - Bform M u v₂ := by
  rw [sub_eq_add_neg, Bform_add_right, ← neg_one_smul ℝ v₂, Bform_smul_right]
  ring

/-- The simple reflection linear map `σ_i(v) = v - 2 B(e_i, v) e_i`. -/
noncomputable def reflLin {k : ℕ} (M : CoxeterMatrix (Fin k)) (i : Fin k) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun v := v - (2 * Bform M (Pi.single i 1) v) • Pi.single i 1
  map_add' u v := by
    rw [Bform_add_right, mul_add, add_smul]
    abel
  map_smul' a v := by
    simp only [RingHom.id_apply, Bform_smul_right]
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma reflLin_apply {k : ℕ} (M : CoxeterMatrix (Fin k)) (i : Fin k) (v : Fin k → ℝ) :
    reflLin M i v = v - (2 * Bform M (Pi.single i 1) v) • Pi.single i 1 := rfl

lemma reflLin_self {k : ℕ} (M : CoxeterMatrix (Fin k)) (i : Fin k) :
    reflLin M i (Pi.single i 1) = -Pi.single i 1 := by
  rw [reflLin_apply, Bform_basis, Bentry_self]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

lemma reflLin_basis {k : ℕ} (M : CoxeterMatrix (Fin k)) (i j : Fin k) :
    reflLin M i (Pi.single j 1) =
      Pi.single j 1 - (2 * Bentry M i j) • Pi.single i 1 := by
  rw [reflLin_apply, Bform_basis]

lemma reflLin_invol {k : ℕ} (M : CoxeterMatrix (Fin k)) (i : Fin k) (v : Fin k → ℝ) :
    reflLin M i (reflLin M i v) = v := by
  rw [reflLin_apply, reflLin_apply, Bform_sub_right, Bform_smul_right, Bform_basis, Bentry_self]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma reflLin_preserves_B {k : ℕ} (M : CoxeterMatrix (Fin k)) (i : Fin k) (u v : Fin k → ℝ) :
    Bform M (reflLin M i u) (reflLin M i v) = Bform M u v := by
  rw [reflLin_apply, reflLin_apply]
  rw [Bform_sub_right, Bform_smul_right, Bform_symm M (u - _) v, Bform_sub_right, Bform_smul_right,
    Bform_symm M (u - _) (Pi.single i 1), Bform_sub_right, Bform_smul_right,
    Bform_basis, Bentry_self, Bform_symm M v u, Bform_symm M v (Pi.single i 1)]
  ring

/-- The simple reflection as a linear automorphism. -/
noncomputable def reflAut {k : ℕ} (M : CoxeterMatrix (Fin k)) (i : Fin k) :
    (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
  LinearEquiv.ofLinearMap (reflLin M i) (reflLin M i)
    (LinearMap.ext (reflLin_invol M i))
    (LinearMap.ext (reflLin_invol M i))

lemma reflAut_apply {k : ℕ} (M : CoxeterMatrix (Fin k)) (i : Fin k) (v : Fin k → ℝ) :
    reflAut M i v = reflLin M i v := rfl

lemma reflAut_mul_self {k : ℕ} (M : CoxeterMatrix (Fin k)) (i : Fin k) :
    reflAut M i * reflAut M i = 1 := by
  ext v j
  exact congrFun (reflLin_invol M i v) j

/-- Product of reflections along a word in `Fin k`. -/
noncomputable def wordProdRefl {k : ℕ} (M : CoxeterMatrix (Fin k)) (ω : List (Fin k)) :
    (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
  (ω.map (reflAut M)).prod

lemma wordProdRefl_nil {k : ℕ} (M : CoxeterMatrix (Fin k)) :
    wordProdRefl M [] = 1 := rfl

lemma wordProdRefl_cons {k : ℕ} (M : CoxeterMatrix (Fin k)) (i : Fin k) (ω : List (Fin k)) :
    wordProdRefl M (i :: ω) = reflAut M i * wordProdRefl M ω := rfl

lemma wordProdRefl_alternating_basis {k : ℕ} (M : CoxeterMatrix (Fin k))
    {i j : Fin k} (hij : i ≠ j) (r : ℕ) :
    wordProdRefl M (CoxeterSystem.alternatingWord i j r) (Pi.single i 1) =
      (if Even r then cheb (-Bentry M i j) (r + 1) else cheb (-Bentry M i j) r) • Pi.single i 1 +
      (if Even r then cheb (-Bentry M i j) r else cheb (-Bentry M i j) (r + 1)) • Pi.single j 1 := by
  set c := -Bentry M i j
  have hji : Bentry M j i = -c := by rw [Bentry_symm]; simp [c]
  have hij' : Bentry M i j = -c := by simp [c]
  induction r with
  | zero =>
    simp [CoxeterSystem.alternatingWord, wordProdRefl, cheb]
  | succ r ih =>
    rw [CoxeterSystem.alternatingWord_succ', wordProdRefl_cons]
    change reflAut M (if Even r then j else i)
      (wordProdRefl M (CoxeterSystem.alternatingWord i j r) (Pi.single i 1)) = _
    rw [ih]
    by_cases hr : Even r
    · have hr1 : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using hr
      simp only [hr, hr1, ↓reduceIte, map_add, map_smul, reflAut_apply, reflLin_basis,
        hji, Bentry_self]
      have hcheb : cheb c (r + 2) = 2 * c * cheb c (r + 1) - cheb c r := rfl
      ext a
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hcheb]
      ring
    · have hr1 : Even (r + 1) := by simpa [Nat.even_add_one] using hr
      simp only [hr, hr1, ↓reduceIte, map_add, map_smul, reflAut_apply, reflLin_basis,
        hij', Bentry_self]
      have hcheb : cheb c (r + 2) = 2 * c * cheb c (r + 1) - cheb c r := rfl
      ext a
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hcheb]
      ring

lemma reflAut_mul_pow_eq_one {k : ℕ} (M : CoxeterMatrix (Fin k)) (i j : Fin k) :
    (reflAut M i * reflAut M j) ^ M i j = 1 := by
  by_cases h0 : M i j = 0
  · simp [h0]
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one, reflAut_mul_self]
  have hm : 2 ≤ M i j := by
    have := M.off_diagonal i j hij
    omega
  set m := M i j
  have hpow_alt : ∀ a b : Fin k, a ≠ b →
      (reflAut M a * reflAut M b) ^ m =
        wordProdRefl M (CoxeterSystem.alternatingWord a b (2 * m)) := by
    intro a b _
    have hstep : ∀ t : ℕ, (reflAut M a * reflAut M b) ^ t =
        wordProdRefl M (CoxeterSystem.alternatingWord a b (2 * t)) := by
      intro t
      induction t with
      | zero => simp [CoxeterSystem.alternatingWord, wordProdRefl]
      | succ t ih =>
        have h2 : 2 * (t + 1) = (2 * t + 1) + 1 := by ring
        rw [h2, CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ']
        have hev : Even (2 * t) := even_two_mul t
        have hodd : ¬ Even (2 * t + 1) := by simpa [Nat.even_add_one] using hev
        simp only [hev, hodd, ↓reduceIte, wordProdRefl_cons, ← ih, pow_succ', mul_assoc]
    exact hstep m
  have hfix_pair : ∀ a b : Fin k, a ≠ b → M a b = m →
      ((reflAut M a * reflAut M b) ^ m) (Pi.single a 1) = Pi.single a 1 := by
    intro a b hab hmab
    rw [hpow_alt a b hab, wordProdRefl_alternating_basis M hab (2 * m)]
    have hev : Even (2 * m) := even_two_mul m
    simp only [hev, ↓reduceIte]
    have hc : -Bentry M a b = Real.cos (Real.pi / (m : ℝ)) := by
      simp [Bentry, hmab, show m ≠ 0 by omega]
    have hsin := sin_pi_div_pos hm
    rw [hc, cheb_cos _ hsin.ne', cheb_cos _ hsin.ne']
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have h2m : ((2 * m : ℕ) : ℝ) * (Real.pi / (m : ℝ)) = 2 * Real.pi := by
      push_cast; field_simp [hm0]
    have h2m1 : ((2 * m + 1 : ℕ) : ℝ) * (Real.pi / (m : ℝ)) = Real.pi / (m : ℝ) + 2 * Real.pi := by
      push_cast; field_simp [hm0]; ring
    rw [h2m, h2m1, Real.sin_two_pi, Real.sin_add_two_pi, zero_div, div_self hsin.ne']
    simp
  have hfix_i : ((reflAut M i * reflAut M j) ^ m) (Pi.single i 1) = Pi.single i 1 :=
    hfix_pair i j hij rfl
  have hfix_j : ((reflAut M i * reflAut M j) ^ m) (Pi.single j 1) = Pi.single j 1 := by
    have hji := hfix_pair j i (Ne.symm hij) (M.symmetric j i)
    have hinv : (reflAut M i * reflAut M j) ^ m * (reflAut M j * reflAut M i) ^ m = 1 := by
      have h1 : (reflAut M i * reflAut M j) * (reflAut M j * reflAut M i) = 1 := by
        calc (reflAut M i * reflAut M j) * (reflAut M j * reflAut M i)
            = reflAut M i * (reflAut M j * reflAut M j) * reflAut M i := by group
          _ = reflAut M i * reflAut M i := by rw [reflAut_mul_self, mul_one]
          _ = 1 := reflAut_mul_self M i
      have hpow : ∀ t : ℕ, (reflAut M i * reflAut M j) ^ t * (reflAut M j * reflAut M i) ^ t = 1 := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc _ (reflAut M j * reflAut M i), h1,
            one_mul, iht]
      exact hpow m
    calc ((reflAut M i * reflAut M j) ^ m) (Pi.single j 1)
        = ((reflAut M i * reflAut M j) ^ m) (((reflAut M j * reflAut M i) ^ m) (Pi.single j 1)) := by
          rw [hji]
      _ = ((reflAut M i * reflAut M j) ^ m * (reflAut M j * reflAut M i) ^ m) (Pi.single j 1) := rfl
      _ = Pi.single j 1 := by rw [hinv]; rfl
  -- Decompose any vector v as α e_i + β e_j + w with w orthogonal to e_i and e_j
  ext v
  set c := Real.cos (Real.pi / (m : ℝ))
  have hc_eq : Bentry M i j = -c := by simp [Bentry, m, h0, c]
  have hji_eq : Bentry M j i = -c := by rw [Bentry_symm, hc_eq]
  have hdenom : 1 - c ^ 2 ≠ 0 := by
    have h1 : 1 - c ^ 2 = Real.sin (Real.pi / (m : ℝ)) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (Real.pi / (m : ℝ))
      linarith
    rw [h1]
    exact pow_ne_zero 2 (sin_pi_div_pos hm).ne'
  set bi := Bform M (Pi.single i 1) v
  set bj := Bform M (Pi.single j 1) v
  set α := (bi + c * bj) / (1 - c ^ 2)
  set β := (c * bi + bj) / (1 - c ^ 2)
  set w := v - α • Pi.single i 1 - β • Pi.single j 1
  have hwi : Bform M (Pi.single i 1) w = 0 := by
    simp only [w, Bform_sub_right, Bform_smul_right, Bform_basis, Bentry_self, hc_eq]
    simp only [α, β, bi, bj]
    field_simp [hdenom]
    ring
  have hwj : Bform M (Pi.single j 1) w = 0 := by
    simp only [w, Bform_sub_right, Bform_smul_right, Bform_basis, Bentry_self, hji_eq]
    simp only [α, β, bi, bj]
    field_simp [hdenom]
    ring
  have hfix_w1 : (reflAut M i * reflAut M j) w = w := by
    change reflLin M i (reflLin M j w) = w
    rw [reflLin_apply M j w, hwj, mul_zero, zero_smul, sub_zero, reflLin_apply M i w, hwi,
      mul_zero, zero_smul, sub_zero]
  have hfix_w : ((reflAut M i * reflAut M j) ^ m) w = w := by
    have : ∀ t : ℕ, ((reflAut M i * reflAut M j) ^ t) w = w := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [pow_succ']
        change (reflAut M i * reflAut M j) (((reflAut M i * reflAut M j) ^ t) w) = w
        rw [ih, hfix_w1]
    exact this m
  have hv_decomp : v = α • Pi.single i 1 + β • Pi.single j 1 + w := by
    simp only [w]; abel
  have hfix_v : ((reflAut M i * reflAut M j) ^ m) v = v := by
    conv_lhs => rw [hv_decomp]
    rw [map_add, map_add, map_smul, map_smul, hfix_i, hfix_j, hfix_w, ← hv_decomp]
  exact congrFun hfix_v _

/-- The geometric representation `ρ : M.Group →* GL(Fin k → ℝ)`. -/
noncomputable def geomRep {k : ℕ} (M : CoxeterMatrix (Fin k)) :
    M.Group →* ((Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)) :=
  M.toCoxeterSystem.lift ⟨reflAut M, fun i j => reflAut_mul_pow_eq_one M i j⟩

lemma geomRep_simple {k : ℕ} (M : CoxeterMatrix (Fin k)) (i : Fin k) :
    geomRep M (M.toCoxeterSystem.simple i) = reflAut M i :=
  M.toCoxeterSystem.lift_apply_simple _ i

lemma geomRep_wordProd {k : ℕ} (M : CoxeterMatrix (Fin k)) (ω : List (Fin k)) :
    geomRep M (M.toCoxeterSystem.wordProd ω) = wordProdRefl M ω := by
  induction ω with
  | nil => simp [wordProdRefl]
  | cons i ω ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, geomRep_simple, ih, wordProdRefl_cons]

lemma geomRep_preserves_B {k : ℕ} (M : CoxeterMatrix (Fin k)) (w : M.Group) (u v : Fin k → ℝ) :
    Bform M (geomRep M w u) (geomRep M w v) = Bform M u v := by
  refine M.toCoxeterSystem.simple_induction_left
    (p := fun w => Bform M (geomRep M w u) (geomRep M w v) = Bform M u v) w ?_ ?_
  · simp
  · intro w' i ih
    rw [map_mul, geomRep_simple]
    change Bform M (reflLin M i (geomRep M w' u)) (reflLin M i (geomRep M w' v)) = _
    rw [reflLin_preserves_B, ih]

/-- Positive vectors in `Fin k → ℝ`: nonnegative coordinates, not identically zero. -/
def IsPos {k : ℕ} (v : Fin k → ℝ) : Prop := (∀ i, 0 ≤ v i) ∧ v ≠ 0

lemma isPos_basis {k : ℕ} (i : Fin k) : IsPos (Pi.single i (1 : ℝ)) := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · intro h
    have := congrFun h i
    simp at this

lemma isPos_linear_comb {k : ℕ} {u v : Fin k → ℝ} (hu : IsPos u) (hv : IsPos v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b) :
    IsPos (a • u + b • v) := by
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hu.1 j)) (mul_nonneg hb (hv.1 j)), ?_⟩
  intro h0
  rcases hab with ha' | hb'
  · apply hu.2
    ext j
    have hj := congrFun h0 j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj
    have h1 : 0 ≤ a * u j := mul_nonneg ha (hu.1 j)
    have h2 : 0 ≤ b * v j := mul_nonneg hb (hv.1 j)
    have hau : a * u j = 0 := by linarith
    exact (mul_eq_zero.mp hau).resolve_left ha'.ne'
  · apply hv.2
    ext j
    have hj := congrFun h0 j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj
    have h1 : 0 ≤ a * u j := mul_nonneg ha (hu.1 j)
    have h2 : 0 ≤ b * v j := mul_nonneg hb (hv.1 j)
    have hbv : b * v j = 0 := by linarith
    exact (mul_eq_zero.mp hbv).resolve_left hb'.ne'

/-- Positivity lemma (Humphreys 5.4): if `i` is not a right descent of `w`, then `ρ(w)(e_i)` is positive. -/
lemma geomRep_pos_of_not_rightDescent {k : ℕ} (M : CoxeterMatrix (Fin k)) :
    ∀ n : ℕ, ∀ w : M.Group, M.toCoxeterSystem.length w = n →
      ∀ i : Fin k, ¬ M.toCoxeterSystem.IsRightDescent w i →
        IsPos (geomRep M w (Pi.single i 1)) := by
  set cs := M.toCoxeterSystem
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen i hi
    by_cases hw1 : w = 1
    · subst hw1
      simpa using isPos_basis i
    · obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hij : i ≠ j := by
        rintro rfl
        exact hi hj
      -- Build maximal decreasing alternating chain starting from w with j, i, j, ...
      have hchain : ∀ t : ℕ, ∃ (r : ℕ) (u : M.Group),
          r ≤ t ∧ cs.length u + r = n ∧
          w = u * cs.wordProd (CoxeterSystem.alternatingWord i j r) ∧
          (r < t → ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j) := by
        intro t
        induction t with
        | zero =>
          exact ⟨0, w, le_rfl, by omega, by simp [CoxeterSystem.alternatingWord], fun h => by omega⟩
        | succ t iht =>
          obtain ⟨r, u, hrt, hulen, hwu, hstop⟩ := iht
          by_cases hrlt : r < t
          · exact ⟨r, u, by omega, hulen, hwu, fun _ => hstop hrlt⟩
          · have hreq : r = t := by omega
            subst hreq
            let next : Fin k := if Even r then j else i
            by_cases hdesc : cs.IsRightDescent u next
            · refine ⟨r + 1, u * cs.simple next, le_rfl, ?_, ?_, fun h => by omega⟩
              · have h1 := (cs.isRightDescent_iff).mp hdesc
                omega
              · rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons]
                change w = (u * cs.simple next) * (cs.simple next * cs.wordProd (CoxeterSystem.alternatingWord i j r))
                rw [mul_assoc, ← mul_assoc (cs.simple next), cs.simple_mul_simple_self, one_mul]
                exact hwu
            · refine ⟨r, u, by omega, hulen, hwu, fun _ => ?_⟩
              -- We know ¬ IsRightDescent u next; what about the OTHER generator?
              by_cases hr0 : r = 0
              · subst hr0
                have huw : u = w := by simpa [CoxeterSystem.alternatingWord] using hwu.symm
                subst huw
                -- next = j, contradicts hj!
                exfalso
                exact hdesc (by simpa [next] using hj)
              · -- r ≥ 1: the previous step was multiplying by the OTHER generator, which increased length!
                have hprev : cs.length (u * cs.simple (if Even r then i else j)) = cs.length u + 1 := by
                  have hsub : w = (u * cs.simple (if Even r then i else j)) *
                      cs.wordProd (CoxeterSystem.alternatingWord i j (r - 1)) := by
                    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
                    rw [Nat.succ_sub_one, hwu, CoxeterSystem.alternatingWord_succ',
                      CoxeterSystem.wordProd_cons]
                    have hev : Even (r' + 1) ↔ ¬ Even r' := by simp [Nat.even_add_one]
                    have hswap : (if Even (r' + 1) then i else j) = (if Even r' then j else i) := by
                      by_cases hr' : Even r' <;> simp [hr', hev]
                    rw [hswap, mul_assoc]
                  have hle : n ≤ cs.length (u * cs.simple (if Even r then i else j)) + (r - 1) := by
                    calc n = cs.length w := hlen.symm
                      _ = cs.length ((u * cs.simple (if Even r then i else j)) *
                            cs.wordProd (CoxeterSystem.alternatingWord i j (r - 1))) := by rw [hsub]
                      _ ≤ cs.length (u * cs.simple (if Even r then i else j)) +
                            cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j (r - 1))) :=
                          cs.length_mul_le _ _
                      _ ≤ cs.length (u * cs.simple (if Even r then i else j)) + (r - 1) := by
                          gcongr
                          calc cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j (r - 1)))
                              ≤ (CoxeterSystem.alternatingWord i j (r - 1)).length :=
                                cs.length_wordProd_le _
                            _ = r - 1 := CoxeterSystem.length_alternatingWord _ _ _
                  have hge := cs.length_mul_simple u (if Even r then i else j)
                  omega
                have hnotother : ¬ cs.IsRightDescent u (if Even r then i else j) := by
                  rw [cs.not_isRightDescent_iff]; exact hprev
                by_cases hrev : Even r
                · simp only [next, hrev, ↓reduceIte] at hdesc hnotother
                  exact ⟨hnotother, hdesc⟩
                · simp only [next, hrev, ↓reduceIte] at hdesc hnotother
                  exact ⟨hdesc, hnotother⟩
      obtain ⟨r, u, hrle, hulen, hwu, hstop⟩ := hchain (n + 1)
      have hrlt : r < n + 1 := by omega
      obtain ⟨hui, huj⟩ := hstop hrlt
      have hrpos : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        subst hr0
        have huw : u = w := by simpa [CoxeterSystem.alternatingWord] using hwu.symm
        subst huw
        exact huj hj
      have hult : cs.length u < n := by omega
      have hpos_i : IsPos (geomRep M u (Pi.single i 1)) := ih (cs.length u) hult u rfl i hui
      have hpos_j : IsPos (geomRep M u (Pi.single j 1)) := ih (cs.length u) hult u rfl j huj
      rw [hwu, map_mul, geomRep_wordProd]
      change IsPos (geomRep M u (wordProdRefl M (CoxeterSystem.alternatingWord i j r) (Pi.single i 1)))
      rw [wordProdRefl_alternating_basis M hij r, map_add, map_smul, map_smul]
      set c := -Bentry M i j
      by_cases hm0 : M i j = 0
      · have hc1 : c = 1 := by simp [c, Bentry, hm0]
        rw [hc1, cheb_one, cheb_one]
        apply isPos_linear_comb hpos_i hpos_j
        · split_ifs <;> positivity
        · split_ifs <;> positivity
        · by_cases hev : Even r <;> simp [hev] <;> left <;> positivity
      · have hm2 : 2 ≤ M i j := by
          have := M.off_diagonal i j hij
          omega
        -- Show r < M i j!
        have hr_lt_m : r < M i j := by
          by_contra hge
          push_neg at hge
          -- Write w = u * alt(i,j,r) = u * (prefix of length r - m) * alt(..., M i j)
          -- Actually, alternatingWord i j r ends with alternatingWord i j (M i j) or (j i)
          -- Simpler: use not_isReduced_alternatingWord or braid relation directly!
          have hred_alt : cs.IsReduced (CoxeterSystem.alternatingWord i j r) := by
            unfold CoxeterSystem.IsReduced
            rw [CoxeterSystem.length_alternatingWord]
            have hle1 := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j r)
            rw [CoxeterSystem.length_alternatingWord] at hle1
            have hle2 : n ≤ cs.length u + cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j r)) := by
              rw [← hlen, hwu]; exact cs.length_mul_le _ _
            omega
          -- If r > M i j, not_isReduced_alternatingWord contradicts hred_alt!
          -- If r = M i j, then alt(i, j, M i j) = alt(j, i, M j i) ends with i, contradicting ¬ IsRightDescent w i!
          rcases eq_or_lt_of_le hge with rfl | hgt
          · have hbraid : cs.wordProd (CoxeterSystem.alternatingWord i j (M i j)) =
                cs.wordProd (CoxeterSystem.alternatingWord j i (M j i)) :=
              cs.wordProd_braidWord_eq i j
            have hm_sym : M j i = M i j := M.symmetric j i
            have hm_pos : 0 < M i j := by omega
            have hlen_wi : cs.length (w * cs.simple i) < n := by
              rw [hwu, hbraid, hm_sym, ← Nat.succ_pred_eq_of_pos hm_pos,
                CoxeterSystem.alternatingWord_succ, CoxeterSystem.wordProd_concat, mul_assoc,
                mul_assoc, cs.simple_mul_simple_self, mul_one]
              calc cs.length (u * cs.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1)))
                  ≤ cs.length u + cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1))) :=
                    cs.length_mul_le _ _
                _ ≤ cs.length u + (M i j - 1) := by
                    gcongr
                    calc cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1)))
                        ≤ (CoxeterSystem.alternatingWord i j (M i j - 1)).length :=
                          cs.length_wordProd_le _
                      _ = M i j - 1 := CoxeterSystem.length_alternatingWord _ _ _
                _ < n := by omega
            exact hi (by rw [CoxeterSystem.IsRightDescent, hlen]; exact hlen_wi)
          · exact cs.not_isReduced_alternatingWord i j hm0 hgt hred_alt
        have hc_cos : c = Real.cos (Real.pi / (M i j : ℝ)) := by simp [c, Bentry, hm0]
        rw [hc_cos]
        have hpos_r : 0 < cheb (Real.cos (Real.pi / (M i j : ℝ))) r :=
          cheb_cos_pi_div_pos hm2 (by omega) hr_lt_m
        have hnn_r1 : 0 ≤ cheb (Real.cos (Real.pi / (M i j : ℝ))) (r + 1) :=
          cheb_cos_pi_div_nonneg hm2 (by omega)
        apply isPos_linear_comb hpos_i hpos_j
        · split_ifs <;> linarith
        · split_ifs <;> linarith
        · by_cases hev : Even r
          · right; simp [hev, hpos_r]
          · left; simp [hev, hpos_r]

lemma geomRep_injective {k : ℕ} (M : CoxeterMatrix (Fin k)) :
    Function.Injective (geomRep M) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hw1
  obtain ⟨i, hi⟩ := M.toCoxeterSystem.exists_rightDescent_of_ne_one hw1
  have hnot : ¬ M.toCoxeterSystem.IsRightDescent (w * M.toCoxeterSystem.simple i) i :=
    (M.toCoxeterSystem.isRightDescent_iff_not_isRightDescent_mul).mp hi
  have hpos := geomRep_pos_of_not_rightDescent M _ (w * M.toCoxeterSystem.simple i) rfl i hnot
  rw [map_mul, hw, one_mul, geomRep_simple, reflAut_apply, reflLin_self] at hpos
  have h0 := hpos.1 i
  simp at h0
  linarith

/-- Crossing-edge identity in a Coxeter group: if `s_i` is not a left descent of `z`
but is a left descent of `z s_j`, then `s_i z = z s_j`. -/
lemma coxeter_crossing_eq {k : ℕ} (M : CoxeterMatrix (Fin k)) (z : M.Group) (i j : Fin k)
    (h1 : ¬ M.toCoxeterSystem.IsLeftDescent z i)
    (h2 : M.toCoxeterSystem.IsLeftDescent (z * M.toCoxeterSystem.simple j) i) :
    M.toCoxeterSystem.simple i * z = z * M.toCoxeterSystem.simple j := by
  set cs := M.toCoxeterSystem
  have h1' : ¬ cs.IsRightDescent z⁻¹ i := by rwa [cs.isRightDescent_inv_iff]
  have hv_pos : IsPos (geomRep M z⁻¹ (Pi.single i 1)) :=
    geomRep_pos_of_not_rightDescent M _ z⁻¹ rfl i h1'
  have h2' : cs.IsRightDescent (cs.simple j * z⁻¹) i := by
    rw [← cs.isLeftDescent_inv_iff, mul_inv_rev, inv_inv, cs.inv_simple]
    exact h2
  have h2'' : ¬ cs.IsRightDescent (cs.simple j * z⁻¹ * cs.simple i) i :=
    (cs.isRightDescent_iff_not_isRightDescent_mul).mp h2'
  have hneg_pos : IsPos (geomRep M (cs.simple j * z⁻¹ * cs.simple i) (Pi.single i 1)) :=
    geomRep_pos_of_not_rightDescent M _ _ rfl i h2''
  set v := geomRep M z⁻¹ (Pi.single i 1)
  have hneg_eq : geomRep M (cs.simple j * z⁻¹ * cs.simple i) (Pi.single i 1) = -reflLin M j v := by
    rw [map_mul, map_mul, geomRep_simple, geomRep_simple]
    change reflLin M j (geomRep M z⁻¹ (reflLin M i (Pi.single i 1))) = -reflLin M j v
    rw [reflLin_self, map_neg, map_neg]
  rw [hneg_eq] at hneg_pos
  -- Every coordinate l ≠ j of v is 0
  have hv_zero : ∀ l : Fin k, l ≠ j → v l = 0 := by
    intro l hlj
    have hge : 0 ≤ v l := hv_pos.1 l
    have hle : 0 ≤ (-reflLin M j v) l := hneg_pos.1 l
    simp only [Pi.neg_apply, reflLin_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.single_eq_of_ne hlj, smul_eq_mul, mul_zero, sub_zero] at hle
    linarith
  have hv_eq_smul : v = v j • Pi.single j 1 := by
    ext l
    by_cases hlj : l = j
    · subst hlj; simp
    · simp [hv_zero l hlj, Pi.single_eq_of_ne hlj]
  have hvj_pos : 0 < v j := by
    rcases eq_or_lt_of_le (hv_pos.1 j) with h0 | hpos
    · exfalso
      apply hv_pos.2
      rw [hv_eq_smul, ← h0, zero_smul]
    · exact hpos
  have hB : Bform M v v = 1 := by
    calc Bform M v v = Bform M (geomRep M z⁻¹ (Pi.single i 1)) (geomRep M z⁻¹ (Pi.single i 1)) := rfl
      _ = Bform M (Pi.single i 1) (Pi.single i 1) := geomRep_preserves_B M z⁻¹ _ _
      _ = 1 := by rw [Bform_basis, Bentry_self]
  have hvj_sq : (v j) ^ 2 = 1 := by
    have h1 : Bform M v v = (v j) ^ 2 := by
      conv_lhs => rw [hv_eq_smul]
      rw [Bform_smul_right, Bform_symm, Bform_smul_right, Bform_basis, Bentry_self]
      ring
    linarith
  have hvj_one : v j = 1 := by nlinarith
  have hv_basis : geomRep M z⁻¹ (Pi.single i 1) = Pi.single j 1 := by
    change v = Pi.single j 1
    rw [hv_eq_smul, hvj_one, one_smul]
  -- Deduce geomRep M (z⁻¹ * s_i * z) = geomRep M (s_j)
  have hconj : geomRep M (z⁻¹ * cs.simple i * z) = geomRep M (cs.simple j) := by
    ext x
    rw [map_mul, map_mul, geomRep_simple, geomRep_simple]
    change (geomRep M z⁻¹ (reflLin M i (geomRep M z x))) _ = (reflLin M j x) _
    congr 1
    rw [reflLin_apply, map_sub, map_smul, hv_basis]
    have hinv_x : geomRep M z⁻¹ (geomRep M z x) = x := by
      change (geomRep M z⁻¹ * geomRep M z) x = x
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    have hB_eq : Bform M (Pi.single i 1) (geomRep M z x) = Bform M (Pi.single j 1) x := by
      rw [← geomRep_preserves_B M z⁻¹ (Pi.single i 1) (geomRep M z x), hv_basis, hinv_x]
    rw [hinv_x, hB_eq, reflLin_apply]
  have hgrp := geomRep_injective M hconj
  calc cs.simple i * z = z * (z⁻¹ * cs.simple i * z) := by group
    _ = z * cs.simple j := by rw [hgrp]

/-- Every Coxeter Cayley graph has separating symmetric cuts between any two distinct vertices. -/
lemma coxeter_hasSeparatingSymmetricCut {V : Type*} (G : SimpleGraph V)
    (hcox : OMA.S_mo_458322.IsCoxeterCayleyGraph G) :
    ∀ u v : V, u ≠ v → OMA.S_mo_458322.HasSeparatingSymmetricCut G u v := by
  obtain ⟨k, M, e, hadj⟩ := hcox
  set cs := M.toCoxeterSystem
  intro u v huv
  have hne : (e u)⁻¹ * e v ≠ 1 := by
    intro h
    apply huv
    apply e.injective
    calc e u = e u * ((e u)⁻¹ * e v) := by rw [h, mul_one]
      _ = e v := by group
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne
  let t : M.Group := e u * cs.simple i * (e u)⁻¹
  have ht2 : t * t = 1 := by
    dsimp only [t]
    calc e u * cs.simple i * (e u)⁻¹ * (e u * cs.simple i * (e u)⁻¹)
        = e u * (cs.simple i * cs.simple i) * (e u)⁻¹ := by group
      _ = 1 := by rw [cs.simple_mul_simple_self]; group
  let fEquiv : V ≃ V :=
    { toFun := fun x => e.symm (t * e x)
      invFun := fun x => e.symm (t * e x)
      left_inv := fun x => by simp [← mul_assoc, ht2]
      right_inv := fun x => by simp [← mul_assoc, ht2] }
  let f : G ≃g G :=
    { toEquiv := fEquiv
      map_rel_iff' := by
        intro x y
        change G.Adj (e.symm (t * e x)) (e.symm (t * e y)) ↔ G.Adj x y
        rw [hadj, hadj]
        simp only [Equiv.apply_symm_apply, mul_assoc, mul_right_inj] }
  let S : Set V := {x : V | ¬ cs.IsLeftDescent ((e u)⁻¹ * e x) i}
  refine ⟨S, f, ?_, ?_, ?_, ?_, ?_⟩
  · simp [S, cs.not_isLeftDescent_one]
  · simp [S, hi]
  · intro x; exact fEquiv.left_inv x
  · intro x
    have hmul : (e u)⁻¹ * e (f x) = cs.simple i * ((e u)⁻¹ * e x) := by
      change (e u)⁻¹ * e (e.symm (t * e x)) = _
      rw [Equiv.apply_symm_apply]
      dsimp only [t]; group
    dsimp only [S]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmul, not_not]
    exact cs.isLeftDescent_iff_not_isLeftDescent_mul.symm
  · intro x hx y hy hxy
    rw [hadj] at hxy
    obtain ⟨j, hj⟩ := hxy
    have h1 : ¬ cs.IsLeftDescent ((e u)⁻¹ * e x) i := hx
    have h2 : cs.IsLeftDescent ((e u)⁻¹ * e x * cs.simple j) i := by
      have : (e u)⁻¹ * e y = (e u)⁻¹ * e x * cs.simple j := by rw [hj]; group
      rw [← this]
      simpa [S] using hy
    have hcr := coxeter_crossing_eq M ((e u)⁻¹ * e x) i j h1 h2
    apply e.injective
    change e (e.symm (t * e x)) = e y
    rw [Equiv.apply_symm_apply, hj]
    calc t * e x = e u * (cs.simple i * ((e u)⁻¹ * e x)) := by dsimp only [t]; group
      _ = e u * ((e u)⁻¹ * e x * cs.simple j) := by rw [hcr]
      _ = e x * cs.simple j := by group

end CoxeterGeometric

/-! ## Section 2: Symmetric cuts, geodesics, antipodes, and uniqueness of reflections -/

section MirrorGraphCuts

/-- A symmetric cut `(S, f)` of a graph `G`. -/
def IsCut {V : Type*} (G : SimpleGraph V) (S : Set V) (f : G ≃g G) : Prop :=
  Function.Involutive f ∧
  (∀ x : V, f x ∈ S ↔ x ∉ S) ∧
  (∀ x ∈ S, ∀ y ∉ S, G.Adj x y → f x = y)

lemma IsCut.compl {V : Type*} {G : SimpleGraph V} {S : Set V} {f : G ≃g G}
    (h : IsCut G S f) : IsCut G Sᶜ f := by
  refine ⟨h.1, fun x => ?_, fun x hx y hy hxy => ?_⟩
  · simp [h.2.1]
  · have hy' : y ∈ S := not_not.mp hy
    have hfx : f y = x := h.2.2 y hy' x hx hxy.symm
    calc f x = f (f y) := by rw [hfx]
      _ = y := h.1 y

lemma IsCut.adj_cross {V : Type*} {G : SimpleGraph V} {S : Set V} {f : G ≃g G}
    (h : IsCut G S f) {x y : V} (hxy : G.Adj x y) (hcross : (x ∈ S ↔ y ∉ S)) : f x = y := by
  by_cases hx : x ∈ S
  · exact h.2.2 x hx y (hcross.mp hx) hxy
  · have hy : y ∈ S := by
      by_contra hny
      exact hx (hcross.mpr hny)
    have hfy := h.2.2 y hy x hx hxy.symm
    calc f x = f (f y) := by rw [hfy]
      _ = y := h.1 y

lemma IsCut.conj {V : Type*} {G : SimpleGraph V} {S : Set V} {f : G ≃g G}
    (h : IsCut G S f) (g : G ≃g G) :
    IsCut G (g '' S) ((g.symm.trans f).trans g) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x hx y hy hxy => ?_⟩
  · change g (f (g.symm (g (f (g.symm x))))) = x
    rw [g.symm_apply_apply, h.1, g.apply_symm_apply]
  · simp only [RelIso.trans_apply, Set.mem_image]
    constructor
    · rintro ⟨a, ha, hfa⟩ ⟨b, hb, hgb⟩
      have h1 : f (g.symm x) = a := g.injective hfa.symm
      have h2 : g.symm x = b := by rw [← hgb]; exact g.symm_apply_apply b
      rw [h2] at h1
      have : f b ∈ S := h1.symm ▸ ha
      exact (h.2.1 b).mp this hb
    · intro hnot
      have hgx : g.symm x ∉ S := fun hm => hnot ⟨g.symm x, hm, g.apply_symm_apply x⟩
      exact ⟨f (g.symm x), (h.2.1 (g.symm x)).mpr hgx, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := hx
    have hgy : g.symm y ∉ S := fun hm => hy ⟨g.symm y, hm, g.apply_symm_apply y⟩
    have hadj : G.Adj a (g.symm y) := by
      have := g.symm.map_rel_iff.mpr hxy
      simpa using this
    have hfa := h.2.2 a ha (g.symm y) hgy hadj
    change g (f (g.symm (g a))) = y
    rw [g.symm_apply_apply, hfa, g.apply_symm_apply]

/-- Number of times a walk crosses the cut `S`. -/
noncomputable def crossCount {V : Type*} {G : SimpleGraph V} (S : Set V) :
    ∀ {u v : V}, G.Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => (if (u ∈ S ↔ w ∉ S) then 1 else 0) + crossCount S p

lemma crossCount_append {V : Type*} {G : SimpleGraph V} (S : Set V)
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    crossCount S (p.append q) = crossCount S p + crossCount S q := by
  induction p with
  | nil => simp [crossCount]
  | cons h p ih =>
    simp only [Walk.cons_append, crossCount, ih, add_assoc]

lemma crossCount_mod_two {V : Type*} {G : SimpleGraph V} (S : Set V)
    {u v : V} (p : G.Walk u v) :
    crossCount S p % 2 = if (u ∈ S ↔ v ∈ S) then 0 else 1 := by
  induction p with
  | nil => simp [crossCount]
  | @cons u w v _ p ih =>
    simp only [crossCount]
    by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;> by_cases hv : v ∈ S <;>
      simp [hu, hw, hv] at ih ⊢ <;> omega

lemma crossCount_eq_zero_mem {V : Type*} {G : SimpleGraph V} (S : Set V)
    {u v : V} (p : G.Walk u v) (h0 : crossCount S p = 0) (hu : u ∈ S) :
    ∀ x ∈ p.support, x ∈ S := by
  induction p with
  | nil =>
    intro x hx; simp only [Walk.support_nil, List.mem_singleton] at hx; subst hx; exact hu
  | @cons u w v _ p ih =>
    simp only [crossCount, Nat.add_eq_zero_iff] at h0
    have hw : w ∈ S := by
      by_contra hnw
      have : (if (u ∈ S ↔ w ∉ S) then 1 else 0) = 1 := if_pos (by simp [hu, hnw])
      omega
    intro x hx
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxp
    · exact hu
    · exact ih h0.2 hw x hxp

lemma walk_length_cast_left {V : Type*} {G : SimpleGraph V} {u₁ u₂ v : V}
    (h : u₁ = u₂) (p : G.Walk u₁ v) : (h ▸ p : G.Walk u₂ v).length = p.length := by
  subst h; rfl

lemma walk_length_cast_right {V : Type*} {G : SimpleGraph V} {u v₁ v₂ : V}
    (h : v₁ = v₂) (p : G.Walk u v₁) : (h ▸ p : G.Walk u v₂).length = p.length := by
  subst h; rfl

/-- Split a walk with `crossCount ≥ 1` at a crossing edge. -/
lemma walk_split_crossing {V : Type*} {G : SimpleGraph V} {S : Set V} {f : G ≃g G}
    (hcut : IsCut G S f) {u v : V} (p : G.Walk u v) (hc : 1 ≤ crossCount S p) :
    ∃ (a : V) (p₁ : G.Walk u a) (p₂ : G.Walk (f a) v),
      p₁.length + 1 + p₂.length = p.length ∧
      crossCount S p₁ + 1 + crossCount S p₂ = crossCount S p := by
  induction p with
  | nil => simp [crossCount] at hc
  | @cons u w v h p ih =>
    by_cases hcr : (u ∈ S ↔ w ∉ S)
    · have hfu : f u = w := hcut.adj_cross h hcr
      refine ⟨u, .nil, hfu.symm ▸ p, ?_, ?_⟩
      · cases hfu; simp; omega
      · cases hfu; simp [crossCount, hcr]
    · simp only [crossCount, hcr, ↓reduceIte, zero_add] at hc ⊢
      obtain ⟨a, p₁, p₂, hlen, hcc⟩ := ih hc
      refine ⟨a, .cons h p₁, p₂, ?_, ?_⟩
      · simp [Walk.length_cons]; omega
      · simp [crossCount, hcr]; omega

/-- Folding lemma: a walk crossing a symmetric cut at least twice can be shortened by 2. -/
lemma walk_shorten_two_crossings {V : Type*} {G : SimpleGraph V} {S : Set V} {f : G ≃g G}
    (hcut : IsCut G S f) {u v : V} (p : G.Walk u v) (hc : 2 ≤ crossCount S p) :
    ∃ q : G.Walk u v, q.length + 2 = p.length := by
  obtain ⟨a, p₁, p₂, hlen1, hcc1⟩ := walk_split_crossing hcut p (by omega)
  by_cases h1 : 1 ≤ crossCount S p₂
  · obtain ⟨b, p₂₁, p₂₂, hlen2, _⟩ := walk_split_crossing hcut p₂ h1
    let p₂₁' : G.Walk (f (f a)) (f b) := p₂₁.map f.toHom
    have hfa : f (f a) = a := hcut.1 a
    let q : G.Walk u v := p₁.append ((hfa ▸ p₂₁').append p₂₂)
    refine ⟨q, ?_⟩
    have hlen_map : (hfa ▸ p₂₁' : G.Walk a (f b)).length = p₂₁.length := by
      rw [walk_length_cast_left hfa p₂₁', Walk.length_map]
    simp only [q, Walk.length_append, hlen_map]
    omega
  · have hc1 : 1 ≤ crossCount S p₁ := by omega
    obtain ⟨b, p₁₁, p₁₂, hlen2, _⟩ := walk_split_crossing hcut p₁ hc1
    let p₁₂' : G.Walk (f (f b)) (f a) := p₁₂.map f.toHom
    have hfb : f (f b) = b := hcut.1 b
    let q : G.Walk u v := p₁₁.append ((hfb ▸ p₁₂').append p₂)
    refine ⟨q, ?_⟩
    have hlen_map : (hfb ▸ p₁₂' : G.Walk b (f a)).length = p₁₂.length := by
      rw [walk_length_cast_left hfb p₁₂', Walk.length_map]
    simp only [q, Walk.length_append, hlen_map]
    omega

lemma IsCut.geodesic_crossCount {V : Type*} {G : SimpleGraph V} {S : Set V} {f : G ≃g G}
    (hcut : IsCut G S f) {u v : V} (p : G.Walk u v) (hgeo : p.length = G.dist u v) :
    crossCount S p = if (u ∈ S ↔ v ∈ S) then 0 else 1 := by
  have hlt : crossCount S p < 2 := by
    by_contra hge
    push_neg at hge
    obtain ⟨q, hq⟩ := walk_shorten_two_crossings hcut p hge
    have hd := G.dist_le q
    omega
  have hmod := crossCount_mod_two S p
  split_ifs at hmod ⊢ <;> omega

lemma IsCut.convex {V : Type*} {G : SimpleGraph V} {S : Set V} {f : G ≃g G}
    (hcut : IsCut G S f) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (p : G.Walk u v) (hgeo : p.length = G.dist u v) :
    ∀ x ∈ p.support, x ∈ S := by
  have hc0 : crossCount S p = 0 := by
    rw [hcut.geodesic_crossCount p hgeo]
    simp [hu, hv]
  exact crossCount_eq_zero_mem S p hc0 hu

lemma IsCut.mem_iff_dist_lt {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Set V} {f : G ≃g G} (hcut : IsCut G S f)
    {a b : V} (ha : a ∈ S) (hb : b ∉ S) (hab : G.Adj a b) (x : V) :
    x ∈ S ↔ G.dist x a < G.dist x b := by
  have hfa : f a = b := hcut.2.2 a ha b hb hab
  have hfb : f b = a := by rw [← hfa, hcut.1]
  have hlt_of_mem : ∀ {S' : Set V} {a' b' : V}, IsCut G S' f →
      a' ∈ S' → b' ∉ S' → G.Adj a' b' → f b' = a' → x ∈ S' → G.dist x a' < G.dist x b' := by
    intro S' a' b' hcut' ha' hb' _ hfb' hx'
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x b'
    have hc1 : crossCount S' p = 1 := by
      rw [hcut'.geodesic_crossCount p hp]
      simp [hx', hb']
    obtain ⟨c, p₁, p₂, hlen, _⟩ := walk_split_crossing hcut' p (by omega)
    let p₂' : G.Walk (f (f c)) (f b') := p₂.map f.toHom
    have hfc : f (f c) = c := hcut'.1 c
    let q : G.Walk x a' := p₁.append (hfb' ▸ (hfc ▸ p₂'))
    have hq_len : q.length = p₁.length + p₂.length := by
      simp only [q, Walk.length_append]
      congr 1
      rw [walk_length_cast_right hfb', walk_length_cast_left hfc, Walk.length_map]
    have hd := G.dist_le q
    omega
  constructor
  · intro hx
    exact hlt_of_mem hcut ha hb hab hfb hx
  · intro hlt
    by_contra hnx
    have hgt := hlt_of_mem hcut.compl hb (not_not.mpr ha) hab.symm hfa hnx
    omega

lemma IsCut.dist_ne_of_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Set V} {f : G ≃g G} (hcut : IsCut G S f)
    {a b : V} (ha : a ∈ S) (hb : b ∉ S) (hab : G.Adj a b) (x : V) :
    G.dist x a ≠ G.dist x b := by
  by_cases hx : x ∈ S
  · exact ((hcut.mem_iff_dist_lt hconn ha hb hab x).mp hx).ne
  · have hlt : G.dist x b < G.dist x a :=
      (hcut.compl.mem_iff_dist_lt hconn hb (not_not.mpr ha) hab.symm x).mp hx
    exact hlt.ne'

lemma IsCut.eq_halfSpace_of_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S₁ S₂ : Set V} {f₁ f₂ : G ≃g G} (h₁ : IsCut G S₁ f₁) (h₂ : IsCut G S₂ f₂)
    {a b : V} (ha₁ : a ∈ S₁) (hb₁ : b ∉ S₁) (ha₂ : a ∈ S₂) (hb₂ : b ∉ S₂) (hab : G.Adj a b) :
    S₁ = S₂ := by
  ext x
  rw [h₁.mem_iff_dist_lt hconn ha₁ hb₁ hab x, h₂.mem_iff_dist_lt hconn ha₂ hb₂ hab x]

/-- Antipode lemma: in a finite connected graph, any vertex `u` maximizing `dist v u`
is separated from `v` by every symmetric cut. -/
lemma exists_antipode {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    ∃ u : V, ∀ (S : Set V) (f : G ≃g G), IsCut G S f → (u ∈ S ↔ v ∉ S) := by
  haveI : Fintype V := Fintype.ofFinite V
  have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ (fun x => G.dist v x) hne
  refine ⟨u, fun S f hcut => ?_⟩
  have hnot_same : ∀ (S' : Set V), IsCut G S' f → v ∈ S' → u ∈ S' → False := by
    intro S' hcut' hvS huS
    have hfu : f u ∉ S' := (hcut'.2.1 u).not.mpr (not_not.mpr huS)
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v (f u)
    have hc1 : crossCount S' p = 1 := by
      rw [hcut'.geodesic_crossCount p hp]
      simp [hvS, hfu]
    obtain ⟨a, p₁, p₂, hlen, _⟩ := walk_split_crossing hcut' p (by omega)
    let p₂' : G.Walk (f (f a)) (f (f u)) := p₂.map f.toHom
    have hfa : f (f a) = a := hcut'.1 a
    have hfu2 : f (f u) = u := hcut'.1 u
    let q : G.Walk v u := p₁.append (hfu2 ▸ (hfa ▸ p₂'))
    have hq_len : q.length = p₁.length + p₂.length := by
      simp only [q, Walk.length_append]
      congr 1
      rw [walk_length_cast_right hfu2, walk_length_cast_left hfa, Walk.length_map]
    have hd1 : G.dist v u ≤ q.length := G.dist_le q
    have hd2 : G.dist v (f u) ≤ G.dist v u := hu_max (f u) (Finset.mem_univ _)
    omega
  constructor
  · intro huS hvS; exact hnot_same S hcut hvS huS
  · intro hnvS
    by_contra hnuS
    exact hnot_same Sᶜ hcut.compl hnvS hnuS

/-- Uniqueness of reflection: a half-space `S` in a finite connected mirror graph has a unique reflection `f`. -/
lemma IsCut.eq_refl {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hsep : ∀ u v : V, u ≠ v → OMA.S_mo_458322.HasSeparatingSymmetricCut G u v)
    {S : Set V} {f₁ f₂ : G ≃g G} (h₁ : IsCut G S f₁) (h₂ : IsCut G S f₂) :
    f₁ = f₂ := by
  let h : G ≃g G := f₂.trans f₁
  suffices hid : ∀ v : V, h v = v by
    ext v
    have hv := hid (f₂ v)
    simp only [h, RelIso.trans_apply, h₂.1 v] at hv
    exact hv
  have hS : ∀ v : V, h v ∈ S ↔ v ∈ S := fun v => by
    simp only [h, RelIso.trans_apply, h₁.2.1, h₂.2.1, not_not]
  have hcross_fix : ∀ a b : V, a ∈ S → b ∉ S → G.Adj a b → h a = a ∧ h b = b := by
    intro a b ha hb hab
    have h1a : f₁ a = b := h₁.2.2 a ha b hb hab
    have h2a : f₂ a = b := h₂.2.2 a ha b hb hab
    constructor
    · change f₁ (f₂ a) = a
      rw [h2a, ← h1a, h₁.1]
    · change f₁ (f₂ b) = b
      conv_lhs => rw [← h2a]
      rw [h₂.1, h1a]
  let F : Set V := {v : V | h v = v}
  by_contra hnot
  push_neg at hnot
  obtain ⟨v₀, hv₀⟩ := hnot
  -- First show F is nonempty (from any edge crossing S)
  have hF_ne : F.Nonempty := by
    obtain ⟨p, _⟩ := hconn.exists_walk_length_eq_dist v₀ (f₁ v₀)
    have hc1 : crossCount S p = 1 := by
      have := h₁.geodesic_crossCount p ‹_›
      have hne : (v₀ ∈ S ↔ f₁ v₀ ∈ S) ↔ False := by simp [h₁.2.1]
      simpa [hne] using this
    obtain ⟨a, _, _, _, _⟩ := walk_split_crossing h₁ p (by omega)
    -- Actually easier: walk from v₀ to f₁ v₀ has an adjacent crossing pair
    have hex_edge : ∃ a b : V, a ∈ S ∧ b ∉ S ∧ G.Adj a b := by
      have : ∀ {x y : V} (q : G.Walk x y), (x ∈ S ↔ y ∉ S) →
          ∃ a b : V, a ∈ S ∧ b ∉ S ∧ G.Adj a b := by
        intro x y q hxy
        induction q with
        | nil => exfalso; simp at hxy
        | @cons x w y hadj q ih =>
          by_cases hxw : (x ∈ S ↔ w ∉ S)
          · by_cases hx : x ∈ S
            · exact ⟨x, w, hx, hxw.mp hx, hadj⟩
            · exact ⟨w, x, not_not.mp (fun hnw => hx (hxw.mpr hnw)), hx, hadj.symm⟩
          · exact ih (by tauto)
      exact this p (by simp [h₁.2.1])
    obtain ⟨a, b, ha, hb, hab⟩ := hex_edge
    exact ⟨a, (hcross_fix a b ha hb hab).1⟩
  -- Since G is connected, F is nonempty, and v₀ ∉ F, there is an edge (u, x) with u ∈ F and x ∉ F
  obtain ⟨u₀, hu₀⟩ := hF_ne
  have hex_ux : ∃ u x : V, u ∈ F ∧ x ∉ F ∧ G.Adj u x := by
    obtain ⟨p⟩ := hconn u₀ v₀
    have : ∀ {a b : V} (q : G.Walk a b), a ∈ F → b ∉ F →
        ∃ u x : V, u ∈ F ∧ x ∉ F ∧ G.Adj u x := by
      intro a b q ha hb
      induction q with
      | nil => exact absurd ha hb
      | @cons a w b hadj q ih =>
        by_cases hw : w ∈ F
        · exact ih hw hb
        · exact ⟨a, w, ha, hw, hadj⟩
    exact this p hu₀ hv₀
  obtain ⟨u, x, huF, hxF, hux⟩ := hex_ux
  have hu_fix : h u = u := huF
  have hx_ne : h x ≠ x := hxF
  have hux_ne : u ≠ x := fun heq => hxF (heq ▸ huF)
  -- Take a cut (T, g) separating u and x
  obtain ⟨T, g, huT, hxT, hg_inv, hg_S, hg_cross⟩ := hsep u x hux_ne
  have hT : IsCut G T g := ⟨hg_inv, hg_S, hg_cross⟩
  let T' : Set V := h '' T
  let g' : G ≃g G := (h.symm.trans g).trans h
  have hT' : IsCut G T' g' := hT.conj h
  have huT' : u ∈ T' := ⟨u, huT, hu_fix⟩
  have hhxT' : h x ∉ T' := fun ⟨a, haT, hax⟩ => hxT (h.injective hax ▸ haT)
  have huhx : G.Adj u (h x) := by
    have := h.map_rel_iff.mpr hux
    simpa [hu_fix] using this
  -- Show h x ∈ T and x ∈ T'
  have hhxT : h x ∈ T := by
    by_contra hnhx
    have hgx : g u = x := hT.2.2 u huT x hxT hux
    have hghx : g u = h x := hT.2.2 u huT (h x) hnhx huhx
    exact hx_ne (hghx.symm.trans hgx)
  have hxT' : x ∈ T' := by
    by_contra hnx
    have hg'hx : g' u = h x := hT'.2.2 u huT' (h x) hhxT' huhx
    have hg'x : g' u = x := hT'.2.2 u huT' x hnx hux
    exact hx_ne (hg'hx.symm.trans hg'x)
  -- Take the antipode w of h x
  obtain ⟨w, hw⟩ := exists_antipode hconn (h x)
  have hwT : w ∉ T := (hw T g hT).not.mpr (not_not.mpr hhxT)
  have hwT' : w ∈ T' := (hw T' g' hT').mpr hhxT'
  have hwS : w ∈ S ↔ x ∉ S := by
    rw [hw S f₁ h₁, hS x]
  -- Take a geodesic from x to w; it stays in Tᶜ ∩ T'
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x w
  have hp_nT : ∀ z ∈ p.support, z ∉ T := hT.compl.convex hxT hwT p hp
  have hp_T' : ∀ z ∈ p.support, z ∈ T' := hT'.convex hxT' hwT' p hp
  -- Since x ∈ S ↔ w ∉ S, p has an edge crossing S, whose endpoint a is in F!
  have hex_cross : ∃ a ∈ p.support, h a = a := by
    have : ∀ {p₁ p₂ : V} (q : G.Walk p₁ p₂), (p₁ ∈ S ↔ p₂ ∉ S) →
        ∃ a ∈ q.support, h a = a := by
      intro p₁ p₂ q h12
      induction q with
      | nil => exfalso; simp at h12
      | @cons p₁ q₁ p₂ hadj q ih =>
        by_cases hcr : (p₁ ∈ S ↔ q₁ ∉ S)
        · by_cases hp₁ : p₁ ∈ S
          · exact ⟨p₁, by simp, (hcross_fix p₁ q₁ hp₁ (hcr.mp hp₁) hadj).1⟩
          · exact ⟨p₁, by simp, (hcross_fix q₁ p₁ (not_not.mp fun h => hp₁ (hcr.mpr h)) hp₁ hadj.symm).2⟩
        · obtain ⟨a, haq, hfix⟩ := ih (by tauto)
          exact ⟨a, List.mem_cons_of_mem p₁ haq, hfix⟩
    exact this p (by rw [hwS, not_not])
  obtain ⟨a, hap, hafix⟩ := hex_cross
  have ha_nT : a ∉ T := hp_nT a hap
  have ha_T' : a ∈ T' := hp_T' a hap
  obtain ⟨b, hbT, hba⟩ := ha_T'
  have hab : b = a := h.injective (hba.trans hafix.symm)
  exact ha_nT (hab ▸ hbT)

end MirrorGraphCuts

/-! ## Section 3: Connected finite mirror graphs are Coxeter Cayley graphs -/

section MirrorToCoxeter

/-- Group structure on graph automorphisms `G ≃g G` (composition `(f * g) x = f (g x)`). -/
def autToPerm {V : Type*} {G : SimpleGraph V} (f : G ≃g G) : Equiv.Perm V := f.toEquiv

lemma autToPerm_injective {V : Type*} {G : SimpleGraph V} :
    Function.Injective (@autToPerm V G) := by
  intro f₁ f₂ h
  ext x
  exact congrFun (congrArg DFunLike.coe h) x

/-- Subgroup of graph automorphisms inside `Equiv.Perm V`. -/
def graphAutSubgroup {V : Type*} (G : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ : Equiv.Perm V | ∀ x y : V, G.Adj (σ x) (σ y) ↔ G.Adj x y}
  mul_mem' := fun h₁ h₂ x y => (h₁ _ _).trans (h₂ _ _)
  one_mem' := fun _ _ => Iff.rfl
  inv_mem' := fun {σ} h x y => by
    have := h (σ⁻¹ x) (σ⁻¹ y)
    simpa using this.symm

/-- Convert an element of `graphAutSubgroup G` back to `G ≃g G`. -/
def toGraphIso {V : Type*} {G : SimpleGraph V} (σ : graphAutSubgroup G) : G ≃g G where
  toEquiv := σ.1
  map_rel_iff' := σ.2 _ _

/-- Convert `f : G ≃g G` to an element of `graphAutSubgroup G`. -/
def ofGraphIso {V : Type*} {G : SimpleGraph V} (f : G ≃g G) : graphAutSubgroup G :=
  ⟨f.toEquiv, fun _ _ => f.map_rel_iff⟩

/-- Dihedral word-length facts in a group generated by two involutions `a, b` with `orderOf (a * b) = m ≥ 2`. -/
lemma dihedral_alt_prod {G : Type*} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (m : ℕ) (hm : orderOf (a * b) = m) (hm2 : 2 ≤ m) :
    ∀ {α : Type*} (f : α → G) (i j : α), f i = a → f j = b →
      let wp : List α → G := fun l => (l.map f).prod
      (wp (CoxeterSystem.alternatingWord i j m) = wp (CoxeterSystem.alternatingWord j i m)) ∧
      (∀ t : ℕ, t < m → wp (CoxeterSystem.alternatingWord i j t) ≠
        wp (CoxeterSystem.alternatingWord j i t) ∨ t = 0) := by
  intro α f i j hfi hfj wp
  have hwp_mul : ∀ (x y : α) (hx : f x * f x = 1) (hy : f y * f y = 1) (t : ℕ),
      wp (CoxeterSystem.alternatingWord x y t) =
        (if Even t then 1 else f y) * (f x * f y) ^ (t / 2) := by
    intro x y hx hy t
    induction t with
    | zero => simp [wp, CoxeterSystem.alternatingWord]
    | succ t ih =>
      rw [CoxeterSystem.alternatingWord_succ']
      change f (if Even t then y else x) * wp (CoxeterSystem.alternatingWord x y t) = _
      rw [ih]
      by_cases ht : Even t
      · have ht1 : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using ht
        have hdiv : (t + 1) / 2 = t / 2 := Nat.succ_div_of_not_dvd (by rwa [← even_iff_two_dvd])
        simp [ht, ht1, hdiv]
      · have ht1 : Even (t + 1) := by simpa [Nat.even_add_one] using ht
        have hdiv : (t + 1) / 2 = t / 2 + 1 := Nat.succ_div_of_dvd ht1.two_dvd
        simp only [ht, ht1, ↓reduceIte, hdiv, one_mul, pow_succ', mul_assoc]
  have hba_inv : (b * a) = (a * b)⁻¹ := by
    rw [mul_inv_rev]
    have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
    have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
    rw [ha', hb']
  have hab_m : (a * b) ^ m = 1 := by rw [← hm]; exact pow_orderOf_eq_one (a * b)
  have hba_pow : ∀ k : ℕ, (b * a) ^ k = ((a * b) ^ k)⁻¹ := fun k => by
    rw [hba_inv, inv_pow]
  have hconj_b : ∀ k : ℕ, b * (a * b) ^ k * b = ((a * b) ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => simp [hb]
    | succ k ih =>
      calc b * (a * b) ^ (k + 1) * b
          = b * ((a * b) * (a * b) ^ k) * b := by rw [pow_succ']
        _ = (b * a) * (b * (a * b) ^ k * b) := by simp only [mul_assoc]
        _ = (a * b)⁻¹ * ((a * b) ^ k)⁻¹ := by rw [hba_inv, ih]
        _ = ((a * b) ^ (k + 1))⁻¹ := by rw [pow_succ, mul_inv_rev ((a * b) ^ k)]
  constructor
  · rw [hwp_mul i j (hfi ▸ ha) (hfj ▸ hb) m, hwp_mul j i (hfj ▸ hb) (hfi ▸ ha) m, hfi, hfj]
    by_cases hme : Even m
    · have hme' := hme
      obtain ⟨q, hq⟩ := hme'
      have hm2q : m = 2 * q := by omega
      have hdiv : m / 2 = q := by omega
      simp only [hme, ↓reduceIte, one_mul, hdiv, hba_pow]
      have hq2 : (a * b) ^ q * (a * b) ^ q = 1 := by
        rw [← pow_add, ← two_mul, ← hm2q, hab_m]
      exact (inv_eq_of_mul_eq_one_left hq2).symm
    · have hodd : Odd m := Nat.not_even_iff_odd.mp hme
      obtain ⟨q, hq⟩ := hodd
      have hdiv : m / 2 = q := by omega
      simp only [hme, ↓reduceIte, hdiv, hba_pow]
      have hmul1 : b * (a * b) ^ q * (a * ((a * b) ^ q)⁻¹)⁻¹ = 1 := by
        have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
        calc b * (a * b) ^ q * (a * ((a * b) ^ q)⁻¹)⁻¹
            = b * ((a * b) ^ q * (a * b) ^ q) * a := by
              rw [mul_inv_rev, inv_inv, ha_inv]; simp only [mul_assoc]
          _ = b * (a * b) ^ (2 * q) * a := by rw [← pow_add, ← two_mul]
          _ = (b * (a * b) ^ (2 * q) * b) * (b * a) := by
              calc b * (a * b) ^ (2 * q) * a
                  = b * (a * b) ^ (2 * q) * (b * b) * a := by rw [hb, mul_one]
                _ = (b * (a * b) ^ (2 * q) * b) * (b * a) := by simp only [mul_assoc]
          _ = ((a * b) ^ (2 * q))⁻¹ * (a * b)⁻¹ := by rw [hconj_b, hba_inv]
          _ = ((a * b) ^ (2 * q + 1))⁻¹ := by conv_rhs => rw [pow_succ', mul_inv_rev]
          _ = ((a * b) ^ m)⁻¹ := by rw [← hq]
          _ = 1 := by rw [hab_m, inv_one]
      exact eq_of_mul_inv_eq_one hmul1
  · intro t htm
    by_cases ht0 : t = 0
    · exact Or.inr ht0
    · left
      intro heq
      rw [hwp_mul i j (hfi ▸ ha) (hfj ▸ hb) t, hwp_mul j i (hfj ▸ hb) (hfi ▸ ha) t, hfi, hfj] at heq
      have hpow_t : (a * b) ^ t = 1 := by
        by_cases hte : Even t
        · have hte' := hte
          obtain ⟨q, hq⟩ := hte'
          have ht2q : t = 2 * q := by omega
          have hdiv : t / 2 = q := by omega
          simp only [hte, ↓reduceIte, one_mul, hdiv, hba_pow] at heq
          calc (a * b) ^ t
              = (a * b) ^ q * (a * b) ^ q := by rw [ht2q, two_mul, pow_add]
            _ = (a * b) ^ q * ((a * b) ^ q)⁻¹ := by nth_rw 2 [heq]
            _ = 1 := mul_inv_cancel _
        · have hodd : Odd t := Nat.not_even_iff_odd.mp hte
          obtain ⟨q, hq⟩ := hodd
          have hdiv : t / 2 = q := by omega
          simp only [hte, ↓reduceIte, hdiv, hba_pow] at heq
          have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
          have h1 : (a * b) ^ (2 * q + 1) = 1 := by
            have h2 : (b * (a * b) ^ q) * (a * ((a * b) ^ q)⁻¹)⁻¹ = 1 := by
              rw [heq, mul_inv_cancel]
            have h3 : (b * (a * b) ^ q) * (a * ((a * b) ^ q)⁻¹)⁻¹ = ((a * b) ^ (2 * q + 1))⁻¹ := by
              calc b * (a * b) ^ q * (a * ((a * b) ^ q)⁻¹)⁻¹
                  = b * ((a * b) ^ q * (a * b) ^ q) * a := by
                    rw [mul_inv_rev, inv_inv, ha_inv]; simp only [mul_assoc]
                _ = b * (a * b) ^ (2 * q) * a := by rw [← pow_add, ← two_mul]
                _ = (b * (a * b) ^ (2 * q) * b) * (b * a) := by
                    calc b * (a * b) ^ (2 * q) * a
                        = b * (a * b) ^ (2 * q) * (b * b) * a := by rw [hb, mul_one]
                      _ = (b * (a * b) ^ (2 * q) * b) * (b * a) := by simp only [mul_assoc]
                _ = ((a * b) ^ (2 * q))⁻¹ * (a * b)⁻¹ := by rw [hconj_b, hba_inv]
                _ = ((a * b) ^ (2 * q + 1))⁻¹ := by conv_rhs => rw [pow_succ', mul_inv_rev]
            rw [h3] at h2
            exact inv_eq_one.mp h2
          rwa [← hq] at h1
      have hdvd : m ∣ t := hm ▸ orderOf_dvd_of_pow_eq_one hpow_t
      have hle : m ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hdvd
      omega

/-- Bourbaki's theorem: a finite group generated by involutions with a length function
satisfying the right Exchange Condition is injective under the canonical Coxeter map. -/
lemma exchange_group_coxeter_inj {W : Type*} [Group W] [Finite W] {k : ℕ}
    (rW : Fin k → W) (hrW_sq : ∀ i, rW i * rW i = 1)
    (M : CoxeterMatrix (Fin k))
    (hM_eq : ∀ i j, M i j = orderOf (rW i * rW j))
    (lenW : W → ℕ)
    (hlenW_one : lenW 1 = 0)
    (hlenW_le : ∀ ω : List (Fin k), lenW (ω.map rW).prod ≤ ω.length)
    (hlenW_mul_rW : ∀ (w : W) (i : Fin k), lenW (w * rW i) = lenW w + 1 ∨ lenW (w * rW i) + 1 = lenW w)
    (hexists_optW : ∀ w : W, ∃ ω : List (Fin k), (ω.map rW).prod = w ∧ ω.length = lenW w)
    (hexchange : ∀ (ω : List (Fin k)) (s : Fin k),
      lenW (ω.map rW).prod = ω.length →
      lenW ((ω ++ [s]).map rW).prod < ω.length + 1 →
      ∃ j < ω.length, ((ω ++ [s]).map rW).prod = ((ω.eraseIdx j).map rW).prod) :
    Function.Injective (M.toCoxeterSystem.lift ⟨rW, fun i j => by rw [hM_eq]; exact pow_orderOf_eq_one _⟩) := by
  let wp (ω : List (Fin k)) : W := (ω.map rW).prod
  change ∀ ω, lenW (wp ω) ≤ ω.length at hlenW_le
  change ∀ w, ∃ ω, wp ω = w ∧ ω.length = lenW w at hexists_optW
  change ∀ ω s, lenW (wp ω) = ω.length → lenW (wp (ω ++ [s])) < ω.length + 1 →
    ∃ j < ω.length, wp (ω ++ [s]) = wp (ω.eraseIdx j) at hexchange
  have hwp_nil : wp [] = 1 := rfl
  have hwp_cons : ∀ i ω, wp (i :: ω) = rW i * wp ω := fun _ _ => rfl
  have hwp_append : ∀ ω₁ ω₂, wp (ω₁ ++ ω₂) = wp ω₁ * wp ω₂ := fun _ _ => by simp [wp]
  set cs := M.toCoxeterSystem
  let π : M.Group →* W := cs.lift ⟨rW, fun i j => by rw [hM_eq]; exact pow_orderOf_eq_one _⟩
  have hπ_simple : ∀ i : Fin k, π (cs.simple i) = rW i := fun i => cs.lift_apply_simple _ i
  have hπ_wordProd : ∀ ω : List (Fin k), π (cs.wordProd ω) = wp ω := by
    intro ω
    induction ω with
    | nil => simp [wp]
    | cons i ω ih => rw [CoxeterSystem.wordProd_cons, map_mul, hπ_simple, ih, hwp_cons]
  have hlenW_parity : ∀ (ω : List (Fin k)), lenW (wp ω) % 2 = ω.length % 2 := by
    intro ω
    induction ω using List.reverseRecOn with
    | nil => simp [wp, hlenW_one]
    | append_singleton ω s ih =>
      have h1 : wp (ω ++ [s]) = wp ω * rW s := by rw [hwp_append]; simp [wp]
      have h2 := hlenW_mul_rW (wp ω) s
      rw [h1, List.length_append, List.length_singleton]
      omega
  -- Helper: any word in {a, b} reduces to an alternating word of length ≤ l.length
  have hexists_alt_of_pair : ∀ (a b : Fin k) (l : List (Fin k)),
      (∀ x ∈ l, x = a ∨ x = b) →
      ∃ q : ℕ, q ≤ l.length ∧
        (wp l = wp (CoxeterSystem.alternatingWord a b q) ∨
         wp l = wp (CoxeterSystem.alternatingWord b a q)) := by
    intro a b l hl
    induction l with
    | nil => exact ⟨0, le_rfl, Or.inl rfl⟩
    | cons x l ih =>
      have hx : x = a ∨ x = b := hl x (List.mem_cons_self ..)
      obtain ⟨q, hqle, hqeq⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
      -- Helper: prepending c ∈ {a, b} to alt c₁ c₂ q either increases q by 1 or decreases q by 1
      have hprepend : ∀ (c c₁ c₂ : Fin k) (q : ℕ), (c = c₁ ∨ c = c₂) →
          ∃ q' : ℕ, q' ≤ q + 1 ∧
            (rW c * wp (CoxeterSystem.alternatingWord c₁ c₂ q) =
              wp (CoxeterSystem.alternatingWord c₁ c₂ q') ∨
             rW c * wp (CoxeterSystem.alternatingWord c₁ c₂ q) =
              wp (CoxeterSystem.alternatingWord c₂ c₁ q')) := by
        intro c c₁ c₂ q hc
        rcases q with _ | q
        · rcases hc with rfl | rfl
          · exact ⟨1, le_rfl, Or.inr (by simp [CoxeterSystem.alternatingWord, wp])⟩
          · exact ⟨1, le_rfl, Or.inl (by simp [CoxeterSystem.alternatingWord, wp])⟩
        · by_cases hev : Even q
          · rcases hc with h1 | h2
            · refine ⟨q + 2, le_rfl, Or.inl ?_⟩
              have hodd : ¬ Even (q + 1) := by simpa [Nat.even_add_one] using hev
              rw [h1, CoxeterSystem.alternatingWord_succ' c₁ c₂ (q + 1), if_neg hodd, hwp_cons]
            · refine ⟨q, by omega, Or.inl ?_⟩
              rw [h2, CoxeterSystem.alternatingWord_succ' c₁ c₂ q, if_pos hev, hwp_cons,
                ← mul_assoc, hrW_sq c₂, one_mul]
          · rcases hc with h1 | h2
            · refine ⟨q, by omega, Or.inl ?_⟩
              rw [h1, CoxeterSystem.alternatingWord_succ' c₁ c₂ q, if_neg hev, hwp_cons,
                ← mul_assoc, hrW_sq c₁, one_mul]
            · refine ⟨q + 2, le_rfl, Or.inl ?_⟩
              have hev1 : Even (q + 1) := by simpa [Nat.even_add_one] using hev
              rw [h2, CoxeterSystem.alternatingWord_succ' c₁ c₂ (q + 1), if_pos hev1, hwp_cons]
      rw [hwp_cons]
      rcases hqeq with hq1 | hq2
      · rw [hq1]
        obtain ⟨q', hq'le, hq'eq⟩ := hprepend x a b q hx
        exact ⟨q', by simp; omega, hq'eq⟩
      · rw [hq2]
        obtain ⟨q', hq'le, hq'eq⟩ := hprepend x b a q hx.symm
        exact ⟨q', by simp; omega, hq'eq.symm⟩
  -- Helper: two alternating words in {a, b} of lengths q < p ≤ orderOf (rW a * rW b) cannot be equal!
  have halt_ne_of_lt : ∀ (a b : Fin k), a ≠ b →
      ∀ p q : ℕ, q < p → p ≤ M a b →
        wp (CoxeterSystem.alternatingWord a b p) ≠ wp (CoxeterSystem.alternatingWord a b q) ∧
        wp (CoxeterSystem.alternatingWord a b p) ≠ wp (CoxeterSystem.alternatingWord b a q) := by
    intro a b hab p q hqp hpm
    have hm : orderOf (rW a * rW b) = M a b := (hM_eq a b).symm
    have hwp_mul : ∀ (x y : Fin k) (t : ℕ),
        wp (CoxeterSystem.alternatingWord x y t) =
          (if Even t then 1 else rW y) * (rW x * rW y) ^ (t / 2) := by
      intro x y t
      induction t with
      | zero => simp [wp, CoxeterSystem.alternatingWord]
      | succ t iht =>
        rw [CoxeterSystem.alternatingWord_succ', hwp_cons, iht]
        by_cases ht : Even t
        · have ht1 : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using ht
          have hdiv : (t + 1) / 2 = t / 2 := Nat.succ_div_of_not_dvd (by rwa [← even_iff_two_dvd])
          simp [ht, ht1, hdiv]
        · have ht1 : Even (t + 1) := by simpa [Nat.even_add_one] using ht
          have hdiv : (t + 1) / 2 = t / 2 + 1 := Nat.succ_div_of_dvd ht1.two_dvd
          simp only [ht, ht1, ↓reduceIte, hdiv, one_mul, pow_succ', mul_assoc]
    have hba_inv : rW b * rW a = (rW a * rW b)⁻¹ := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (hrW_sq a), inv_eq_of_mul_eq_one_right (hrW_sq b)]
    have hconj_b : ∀ t : ℕ, rW b * (rW a * rW b) ^ t * rW b = ((rW a * rW b) ^ t)⁻¹ := by
      intro t
      induction t with
      | zero => simp [hrW_sq b]
      | succ t iht =>
        calc rW b * (rW a * rW b) ^ (t + 1) * rW b
            = rW b * ((rW a * rW b) * (rW a * rW b) ^ t) * rW b := by rw [pow_succ']
          _ = (rW b * rW a) * (rW b * (rW a * rW b) ^ t * rW b) := by simp only [mul_assoc]
          _ = (rW a * rW b)⁻¹ * ((rW a * rW b) ^ t)⁻¹ := by rw [hba_inv, iht]
          _ = ((rW a * rW b) ^ (t + 1))⁻¹ := by rw [pow_succ, mul_inv_rev ((rW a * rW b) ^ t)]
    have hpar_eq : ∀ {l₁ l₂ : List (Fin k)}, wp l₁ = wp l₂ → l₁.length % 2 = l₂.length % 2 := by
      intro l₁ l₂ heq
      rw [← hlenW_parity l₁, ← hlenW_parity l₂, heq]
    constructor
    · intro heq
      have hpar := hpar_eq heq
      simp only [CoxeterSystem.length_alternatingWord] at hpar
      rw [hwp_mul a b p, hwp_mul a b q] at heq
      have hdiv_lt : q / 2 < p / 2 := by omega
      have hdiv_bound : p / 2 - q / 2 < M a b := by omega
      have hpow_eq : (rW a * rW b) ^ (p / 2) = (rW a * rW b) ^ (q / 2) := by
        by_cases hp : Even p
        · have hq : Even q := by rw [Nat.even_iff] at hp ⊢; omega
          simpa [hp, hq] using heq
        · have hq : ¬ Even q := by rw [Nat.even_iff] at hp ⊢; omega
          simp only [hp, hq, ↓reduceIte] at heq
          exact mul_left_cancel heq
      have hpow1 : (rW a * rW b) ^ (p / 2 - q / 2) = 1 := by
        have h1 : (rW a * rW b) ^ (p / 2 - q / 2) * (rW a * rW b) ^ (q / 2) =
            1 * (rW a * rW b) ^ (q / 2) := by
          rw [← pow_add, Nat.sub_add_cancel hdiv_lt.le, hpow_eq, one_mul]
        exact mul_right_cancel h1
      have hdvd : M a b ∣ (p / 2 - q / 2) := hm ▸ orderOf_dvd_of_pow_eq_one hpow1
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · intro heq
      have hpar := hpar_eq heq
      simp only [CoxeterSystem.length_alternatingWord] at hpar
      rw [hwp_mul a b p, hwp_mul b a q, hba_inv, inv_pow] at heq
      by_cases hp : Even p
      · have hq : Even q := by rw [Nat.even_iff] at hp ⊢; omega
        simp only [hp, hq, ↓reduceIte, one_mul] at heq
        have hpow1 : (rW a * rW b) ^ (p / 2 + q / 2) = 1 := by
          rw [pow_add, heq, inv_mul_cancel]
        have hdvd : M a b ∣ (p / 2 + q / 2) := hm ▸ orderOf_dvd_of_pow_eq_one hpow1
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · have hq : ¬ Even q := by rw [Nat.even_iff] at hp ⊢; omega
        simp only [hp, hq, ↓reduceIte] at heq
        have ha_inv : (rW a)⁻¹ = rW a := inv_eq_of_mul_eq_one_right (hrW_sq a)
        have hpow1 : (rW a * rW b) ^ (p / 2 + q / 2 + 1) = 1 := by
          have h1 : (rW b * (rW a * rW b) ^ (p / 2)) * (rW a * ((rW a * rW b) ^ (q / 2))⁻¹)⁻¹ = 1 := by
            rw [heq, mul_inv_cancel]
          have h2 : (rW b * (rW a * rW b) ^ (p / 2)) * (rW a * ((rW a * rW b) ^ (q / 2))⁻¹)⁻¹ =
              ((rW a * rW b) ^ (p / 2 + q / 2 + 1))⁻¹ := by
            calc rW b * (rW a * rW b) ^ (p / 2) * (rW a * ((rW a * rW b) ^ (q / 2))⁻¹)⁻¹
                = rW b * ((rW a * rW b) ^ (p / 2) * (rW a * rW b) ^ (q / 2)) * rW a := by
                  rw [mul_inv_rev, inv_inv, ha_inv]; simp only [mul_assoc]
              _ = rW b * (rW a * rW b) ^ (p / 2 + q / 2) * rW a := by rw [← pow_add]
              _ = (rW b * (rW a * rW b) ^ (p / 2 + q / 2) * rW b) * (rW b * rW a) := by
                  calc rW b * (rW a * rW b) ^ (p / 2 + q / 2) * rW a
                      = rW b * (rW a * rW b) ^ (p / 2 + q / 2) * (rW b * rW b) * rW a := by
                        rw [hrW_sq b, mul_one]
                    _ = (rW b * (rW a * rW b) ^ (p / 2 + q / 2) * rW b) * (rW b * rW a) := by
                        simp only [mul_assoc]
              _ = ((rW a * rW b) ^ (p / 2 + q / 2))⁻¹ * (rW a * rW b)⁻¹ := by rw [hconj_b, hba_inv]
              _ = ((rW a * rW b) ^ (p / 2 + q / 2 + 1))⁻¹ := by
                  conv_rhs => rw [pow_succ', mul_inv_rev]
          rw [h2] at h1
          exact inv_eq_one.mp h1
        have hdvd : M a b ∣ (p / 2 + q / 2 + 1) := hm ▸ orderOf_dvd_of_pow_eq_one hpow1
        have hle := Nat.le_of_dvd (by omega) hdvd
        rw [Nat.even_iff] at hp hq
        omega
  -- Bourbaki IH: any two reduced words in W of length n with the same product in W have equal cs.wordProd!
  have hbraid_lift : ∀ n : ℕ, ∀ (ω₁ ω₂ : List (Fin k)),
      ω₁.length = n → ω₂.length = n →
      lenW (wp ω₁) = n → wp ω₁ = wp ω₂ →
      cs.wordProd ω₁ = cs.wordProd ω₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ω₁ ω₂ hlen₁ hlen₂ hred heq
      rcases n with _ | n
      · rw [List.eq_nil_of_length_eq_zero hlen₁, List.eq_nil_of_length_eq_zero hlen₂]
      · rcases List.eq_nil_or_concat ω₁ with rfl | ⟨α₁, s, rfl⟩
        · simp at hlen₁
        rcases List.eq_nil_or_concat ω₂ with rfl | ⟨α₂, t, rfl⟩
        · simp at hlen₂
        simp only [List.concat_eq_append, List.length_append, List.length_singleton,
          Nat.add_right_cancel_iff] at hlen₁ hlen₂
        rw [List.concat_eq_append] at hred heq
        rw [List.concat_eq_append] at heq
        have hα₁_red : lenW (wp α₁) = n := by
          have h1 := hlenW_le α₁
          have h2 := hlenW_mul_rW (wp α₁) s
          have h3 : wp (α₁ ++ [s]) = wp α₁ * rW s := by rw [hwp_append]; simp [wp]
          rw [h3] at hred
          omega
        by_cases hst : s = t
        · subst hst
          have hα_eq : wp α₁ = wp α₂ := by
            have h1 : wp α₁ * rW s = wp α₂ * rW s := by
              simpa [hwp_append, wp] using heq
            exact mul_right_cancel h1
          have hih := ih n (Nat.lt_succ_self n) α₁ α₂ hlen₁ hlen₂ hα₁_red hα_eq
          simp only [List.concat_eq_append, CoxeterSystem.wordProd_append, hih]
        · let w := wp (α₁ ++ [s])
          have hlen_w_eq : lenW w = n + 1 := hred
          have hws : lenW (w * rW s) = n := by
            have : w * rW s = wp α₁ := by
              dsimp only [w]; rw [hwp_append]; simp [wp, mul_assoc, hrW_sq s]
            rw [this]; exact hα₁_red
          have hα₂_red : lenW (wp α₂) = n := by
            have h1 := hlenW_le α₂
            have h2 := hlenW_mul_rW (wp α₂) t
            have h3 : wp (α₂ ++ [t]) = wp α₂ * rW t := by rw [hwp_append]; simp [wp]
            rw [← heq] at h3
            change w = wp α₂ * rW t at h3
            have hred' := hlen_w_eq
            rw [h3] at hred'
            omega
          have hwt : lenW (w * rW t) = n := by
            have : w * rW t = wp α₂ := by
              dsimp only [w]; rw [heq, hwp_append]; simp [wp, mul_assoc, hrW_sq t]
            rw [this]; exact hα₂_red
          set m := M s t
          have hm_pos : 0 < m := by rw [show m = M s t from rfl, hM_eq]; exact orderOf_pos (rW s * rW t)
          have hm2 : 2 ≤ m := by
            have := M.off_diagonal s t hst
            omega
          let D : Subgroup W := Subgroup.closure ({rW s, rW t} : Set W)
          have hsD : rW s ∈ D := Subgroup.subset_closure (by simp)
          have htD : rW t ∈ D := Subgroup.subset_closure (by simp)
          haveI : Fintype D := Fintype.ofFinite D
          have hDne : (Finset.univ : Finset D).Nonempty := ⟨1, Finset.mem_univ 1⟩
          obtain ⟨d₀, _, hd₀_min⟩ := Finset.exists_min_image Finset.univ (fun d : D => lenW (w * d.1)) hDne
          let u : W := w * d₀.1
          have hu_min : ∀ d : D, lenW u ≤ lenW (u * d.1) := fun d => by
            have h1 := hd₀_min (d₀ * d) (Finset.mem_univ _)
            simpa [u, mul_assoc] using h1
          have halt_mem_D : ∀ (a b : Fin k), rW a ∈ D → rW b ∈ D →
              ∀ r : ℕ, wp (CoxeterSystem.alternatingWord a b r) ∈ D := by
            intro a b haD hbD r
            induction r with
            | zero => exact D.one_mem
            | succ r ih =>
              rw [CoxeterSystem.alternatingWord_succ', hwp_cons]
              apply D.mul_mem _ ih
              split_ifs <;> assumption
          have halt_mem_pair : ∀ (a b : Fin k) (r : ℕ) (x : Fin k),
              x ∈ CoxeterSystem.alternatingWord a b r → x = a ∨ x = b := by
            intro a b r
            induction r with
            | zero => simp [CoxeterSystem.alternatingWord]
            | succ r ih =>
              intro x hx
              rw [CoxeterSystem.alternatingWord_succ', List.mem_cons] at hx
              rcases hx with rfl | hxr
              · split_ifs <;> simp
              · exact ih x hxr
          -- Key coset length identity: for all r ≤ m, lenW (u * wp (alt a b r)) = lenW u + r
          have halt_len : ∀ r : ℕ, r ≤ m →
              ∀ (a b : Fin k), a ≠ b → M a b = m → rW a ∈ D → rW b ∈ D →
                lenW (u * wp (CoxeterSystem.alternatingWord a b r)) = lenW u + r := by
            intro r
            induction r with
            | zero => intros; simp [CoxeterSystem.alternatingWord, wp]
            | succ r ihr =>
              intro hr a b hab hmab haD hbD
              have hprev := ihr (by omega) b a (Ne.symm hab) ((M.symmetric b a).trans hmab) hbD haD
              have hstep_eq : u * wp (CoxeterSystem.alternatingWord a b (r + 1)) =
                  (u * wp (CoxeterSystem.alternatingWord b a r)) * rW b := by
                rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, hwp_append]
                simp [wp, mul_assoc]
              rcases hlenW_mul_rW (u * wp (CoxeterSystem.alternatingWord b a r)) b with hinc | hdec
              · rw [hstep_eq, hinc, hprev]; omega
              · exfalso
                obtain ⟨γ, hγu, hγlen⟩ := hexists_optW u
                let ω' := γ ++ CoxeterSystem.alternatingWord b a r
                have hω'_wp : wp ω' = u * wp (CoxeterSystem.alternatingWord b a r) := by
                  rw [hwp_append, hγu]
                have hω'_len : ω'.length = lenW u + r := by
                  simp [ω', hγlen, CoxeterSystem.length_alternatingWord]
                have hω'_red : lenW (wp ω') = ω'.length := by
                  rw [hω'_wp, hprev, hω'_len]
                have hω'_short : lenW (wp (ω' ++ [b])) < ω'.length + 1 := by
                  have h1 : wp (ω' ++ [b]) = wp ω' * rW b := by rw [hwp_append]; simp [wp]
                  rw [h1, hω'_wp, hω'_len]
                  omega
                obtain ⟨j, hjlt, hj_eq⟩ := hexchange ω' b hω'_red hω'_short
                by_cases hjγ : j < γ.length
                · have herase : ω'.eraseIdx j = γ.eraseIdx j ++ CoxeterSystem.alternatingWord b a r :=
                    List.eraseIdx_append_of_lt_length hjγ _
                  rw [hwp_append, hω'_wp, herase, hwp_append] at hj_eq
                  have hj_eq' : u * wp (CoxeterSystem.alternatingWord b a r) * rW b =
                      wp (γ.eraseIdx j) * wp (CoxeterSystem.alternatingWord b a r) := by
                    simpa [wp, mul_assoc] using hj_eq
                  let d' : W := wp (CoxeterSystem.alternatingWord b a r) * rW b *
                    (wp (CoxeterSystem.alternatingWord b a r))⁻¹
                  have hd'D : d' ∈ D :=
                    D.mul_mem (D.mul_mem (halt_mem_D b a hbD haD r) hbD)
                      (D.inv_mem (halt_mem_D b a hbD haD r))
                  have hγ'_eq : wp (γ.eraseIdx j) = u * d' := by
                    calc wp (γ.eraseIdx j)
                        = (wp (γ.eraseIdx j) * wp (CoxeterSystem.alternatingWord b a r)) *
                            (wp (CoxeterSystem.alternatingWord b a r))⁻¹ := by group
                      _ = (u * wp (CoxeterSystem.alternatingWord b a r) * rW b) *
                            (wp (CoxeterSystem.alternatingWord b a r))⁻¹ := by rw [← hj_eq']
                      _ = u * d' := by dsimp only [d']; group
                  have hmin := hu_min ⟨d', hd'D⟩
                  dsimp only at hmin
                  have hle : lenW (wp (γ.eraseIdx j)) ≤ (γ.eraseIdx j).length := hlenW_le _
                  rw [List.length_eraseIdx_of_lt hjγ, hγlen] at hle
                  rw [hγ'_eq] at hle
                  omega
                · push_neg at hjγ
                  have herase : ω'.eraseIdx j = γ ++ (CoxeterSystem.alternatingWord b a r).eraseIdx (j - γ.length) :=
                    List.eraseIdx_append_of_length_le hjγ _
                  rw [hwp_append, hω'_wp, herase, hwp_append, hγu] at hj_eq
                  have hcancel : wp (CoxeterSystem.alternatingWord a b (r + 1)) =
                      wp ((CoxeterSystem.alternatingWord b a r).eraseIdx (j - γ.length)) := by
                    apply mul_left_cancel (a := u)
                    rw [hstep_eq]
                    simpa [wp, mul_assoc] using hj_eq
                  have hsub_pair : ∀ x ∈ (CoxeterSystem.alternatingWord b a r).eraseIdx (j - γ.length),
                      x = a ∨ x = b := fun x hx =>
                    (halt_mem_pair b a r x (List.mem_of_mem_eraseIdx hx)).symm
                  obtain ⟨q, hqle, hqeq⟩ := hexists_alt_of_pair a b _ hsub_pair
                  have hj_sub : j - γ.length < (CoxeterSystem.alternatingWord b a r).length := by
                    rw [List.length_append] at hjlt; omega
                  have hqlt : q < r + 1 := by
                    rw [List.length_eraseIdx_of_lt hj_sub, CoxeterSystem.length_alternatingWord] at hqle
                    omega
                  have hne := halt_ne_of_lt a b hab (r + 1) q hqlt (hmab.symm ▸ hr)
                  rw [hcancel] at hne
                  rcases hqeq with hq1 | hq2
                  · exact hne.1 hq1
                  · exact hne.2 hq2
          -- Every element of D equals wp (alt s t r) or wp (alt t s r) for some r ≤ m
          have hD_alt : ∀ d ∈ D, ∃ r : ℕ, r ≤ m ∧
              (d = wp (CoxeterSystem.alternatingWord s t r) ∨
               d = wp (CoxeterSystem.alternatingWord t s r)) := by
            intro d hd
            have hex_pair_word : ∃ l : List (Fin k), (∀ x ∈ l, x = s ∨ x = t) ∧ wp l = d := by
              refine Subgroup.closure_induction (p := fun x _ =>
                ∃ l : List (Fin k), (∀ y ∈ l, y = s ∨ y = t) ∧ wp l = x) ?_ ?_ ?_ ?_ hd
              · rintro x (rfl | rfl)
                · exact ⟨[s], by simp, by simp [wp]⟩
                · exact ⟨[t], by simp, by simp [wp]⟩
              · exact ⟨[], by simp, rfl⟩
              · rintro x y _ _ ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩
                refine ⟨l₁ ++ l₂, fun z hz => ?_, hwp_append _ _⟩
                rcases List.mem_append.mp hz with h1 | h2
                · exact hl₁ z h1
                · exact hl₂ z h2
              · rintro x hx ⟨l, hl, rfl⟩
                refine ⟨l.reverse, fun z hz => hl z (List.mem_reverse.mp hz), ?_⟩
                clear hl hd d hx
                induction l with
                | nil => simp [wp]
                | cons a l ihl =>
                  rw [List.reverse_cons, hwp_append, ihl]
                  conv_rhs => rw [hwp_cons, mul_inv_rev]
                  have ha : (rW a)⁻¹ = rW a := inv_eq_of_mul_eq_one_right (hrW_sq a)
                  simp only [wp, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ha]
            obtain ⟨l, hl, rfl⟩ := hex_pair_word
            obtain ⟨q, _, hqeq⟩ := hexists_alt_of_pair s t l hl
            -- Fold q down to ≤ m using (rW s * rW t)^m = 1
            have hfold : ∀ (a b : Fin k), M a b = m →
                ∀ q : ℕ, ∃ r : ℕ, r ≤ m ∧
                  (wp (CoxeterSystem.alternatingWord a b q) = wp (CoxeterSystem.alternatingWord a b r) ∨
                   wp (CoxeterSystem.alternatingWord a b q) = wp (CoxeterSystem.alternatingWord b a r)) := by
              intro a b hmab q
              induction q using Nat.strong_induction_on with
              | h q ihq =>
                by_cases hqm : q ≤ m
                · exact ⟨q, hqm, Or.inl rfl⟩
                · -- Write alt a b q = alt a b (q - m) ++ ... or use (rW a * rW b)^m = 1 directly!
                  have hab_m : (rW a * rW b) ^ m = 1 := by
                    rw [← hmab, hM_eq]; exact pow_orderOf_eq_one (rW a * rW b)
                  have hwp_alt_m : ∀ (x y : Fin k) (r : ℕ),
                      wp (CoxeterSystem.alternatingWord x y r) =
                        (if Even r then 1 else rW y) * (rW x * rW y) ^ (r / 2) := by
                    intro x y r
                    induction r with
                    | zero => simp [wp, CoxeterSystem.alternatingWord]
                    | succ r ihr =>
                      rw [CoxeterSystem.alternatingWord_succ', hwp_cons, ihr]
                      by_cases hr : Even r
                      · have hr1 : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using hr
                        have hdiv : (r + 1) / 2 = r / 2 := Nat.succ_div_of_not_dvd (by rwa [← even_iff_two_dvd])
                        simp [hr, hr1, hdiv]
                      · have hr1 : Even (r + 1) := by simpa [Nat.even_add_one] using hr
                        have hdiv : (r + 1) / 2 = r / 2 + 1 := Nat.succ_div_of_dvd hr1.two_dvd
                        simp only [hr, hr1, ↓reduceIte, hdiv, one_mul, pow_succ', mul_assoc]
                  have hsub2m : ∀ r : ℕ, r ≤ 2 * m →
                      wp (CoxeterSystem.alternatingWord a b r) =
                        wp (CoxeterSystem.alternatingWord b a (2 * m - r)) := by
                    intro r hr2m
                    have hba_inv : rW b * rW a = (rW a * rW b)⁻¹ := by
                      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (hrW_sq a),
                        inv_eq_of_mul_eq_one_right (hrW_sq b)]
                    have hconj_b : ∀ k' : ℕ, rW b * (rW a * rW b) ^ k' * rW b = ((rW a * rW b) ^ k')⁻¹ := by
                      intro k'
                      induction k' with
                      | zero => simp [hrW_sq b]
                      | succ k' ihk =>
                        calc rW b * (rW a * rW b) ^ (k' + 1) * rW b
                            = (rW b * rW a) * (rW b * (rW a * rW b) ^ k' * rW b) := by
                              rw [pow_succ']; simp only [mul_assoc]
                          _ = (rW a * rW b)⁻¹ * ((rW a * rW b) ^ k')⁻¹ := by rw [hba_inv, ihk]
                          _ = ((rW a * rW b) ^ (k' + 1))⁻¹ := by conv_rhs => rw [pow_succ, mul_inv_rev]
                    rw [hwp_alt_m a b r, hwp_alt_m b a (2 * m - r), hba_inv, inv_pow]
                    by_cases hr : Even r
                    · have hr' : Even (2 * m - r) := by
                        obtain ⟨c, hc⟩ := hr
                        exact ⟨m - c, by omega⟩
                      have hdiv : r / 2 + (2 * m - r) / 2 = m := by
                        obtain ⟨c, hc⟩ := hr; omega
                      simp only [hr, hr', ↓reduceIte, one_mul]
                      have h1 : (rW a * rW b) ^ (r / 2) * (rW a * rW b) ^ ((2 * m - r) / 2) = 1 := by
                        rw [← pow_add, hdiv, hab_m]
                      exact (inv_eq_of_mul_eq_one_left h1).symm
                    · have hr' : ¬ Even (2 * m - r) := by
                        rw [Nat.even_iff] at hr ⊢; omega
                      have hdiv : r / 2 + (2 * m - r) / 2 + 1 = m := by
                        rw [Nat.even_iff] at hr; omega
                      simp only [hr, hr', ↓reduceIte]
                      have ha_inv : (rW a)⁻¹ = rW a := inv_eq_of_mul_eq_one_right (hrW_sq a)
                      have h1 : rW b * (rW a * rW b) ^ (r / 2) * (rW a * ((rW a * rW b) ^ ((2 * m - r) / 2))⁻¹)⁻¹ = 1 := by
                        calc rW b * (rW a * rW b) ^ (r / 2) * (rW a * ((rW a * rW b) ^ ((2 * m - r) / 2))⁻¹)⁻¹
                            = rW b * ((rW a * rW b) ^ (r / 2) * (rW a * rW b) ^ ((2 * m - r) / 2)) * rW a := by
                              rw [mul_inv_rev, inv_inv, ha_inv]; simp only [mul_assoc]
                          _ = rW b * (rW a * rW b) ^ (r / 2 + (2 * m - r) / 2) * rW a := by
                              rw [← pow_add]
                          _ = (rW b * (rW a * rW b) ^ (r / 2 + (2 * m - r) / 2) * rW b) * (rW b * rW a) := by
                              calc rW b * (rW a * rW b) ^ (r / 2 + (2 * m - r) / 2) * rW a
                                  = rW b * (rW a * rW b) ^ (r / 2 + (2 * m - r) / 2) * (rW b * rW b) * rW a := by
                                    rw [hrW_sq b, mul_one]
                                _ = (rW b * (rW a * rW b) ^ (r / 2 + (2 * m - r) / 2) * rW b) * (rW b * rW a) := by
                                    simp only [mul_assoc]
                          _ = ((rW a * rW b) ^ (r / 2 + (2 * m - r) / 2))⁻¹ * (rW a * rW b)⁻¹ := by
                              rw [hconj_b, hba_inv]
                          _ = ((rW a * rW b) ^ (r / 2 + (2 * m - r) / 2 + 1))⁻¹ := by
                              conv_rhs => rw [pow_succ', mul_inv_rev]
                          _ = ((rW a * rW b) ^ m)⁻¹ := by rw [hdiv]
                          _ = 1 := by rw [hab_m, inv_one]
                      exact eq_of_mul_inv_eq_one h1
                  by_cases hq2m : q ≤ 2 * m
                  · exact ⟨2 * m - q, by omega, Or.inr (hsub2m q hq2m)⟩
                  · have hper : wp (CoxeterSystem.alternatingWord a b q) =
                        wp (CoxeterSystem.alternatingWord a b (q - 2 * m)) := by
                      rw [hwp_alt_m a b q, hwp_alt_m a b (q - 2 * m)]
                      have hev : Even q ↔ Even (q - 2 * m) := by
                        rw [Nat.even_iff, Nat.even_iff]; omega
                      have hdiv : q / 2 = (q - 2 * m) / 2 + m := by omega
                      simp only [hev, hdiv, pow_add, hab_m, mul_one]
                    obtain ⟨r, hrm, hreq⟩ := ihq (q - 2 * m) (by omega)
                    rw [hper]
                    exact ⟨r, hrm, hreq⟩
            rcases hqeq with hq1 | hq2
            · rw [hq1]; exact hfold s t rfl q
            · rw [hq2]
              obtain ⟨r, hrm, hreq⟩ := hfold t s (M.symmetric t s) q
              exact ⟨r, hrm, hreq.symm⟩
          -- Apply hD_alt to d₀⁻¹ ∈ D (so w = u * d₀⁻¹)!
          obtain ⟨r, hrm, hreq⟩ := hD_alt d₀.1⁻¹ (D.inv_mem d₀.2)
          have hw_eq : w = u * d₀.1⁻¹ := by dsimp only [u]; group
          -- Show r = m!
          have hreq_m : r = m := by
            by_contra hne_m
            have hrlt : r < m := by omega
            rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
            · have hwu : w = u := by
                rcases hreq with h1 | h1 <;> simpa [CoxeterSystem.alternatingWord, wp] using hw_eq.trans (congrArg (u * ·) h1)
              have hmin := hu_min ⟨rW s, hsD⟩
              rw [← hwu, hws] at hmin
              omega
            · rcases hreq with h1 | h1
              · -- w = u * alt(s, t, r), so w * rW s = u * alt(t, s, r + 1)
                have hlen_w : lenW w = lenW u + r := by
                  rw [hw_eq, h1]; exact halt_len r hrm s t hst rfl hsD htD
                have hlen_ws : lenW (w * rW s) = lenW u + (r + 1) := by
                  have h2 : w * rW s = u * wp (CoxeterSystem.alternatingWord t s (r + 1)) := by
                    rw [hw_eq, h1, CoxeterSystem.alternatingWord_succ, List.concat_eq_append, hwp_append]
                    simp [wp, mul_assoc]
                  rw [h2]
                  exact halt_len (r + 1) (by omega) t s (Ne.symm hst) (M.symmetric t s) htD hsD
                omega
              · -- w = u * alt(t, s, r), so w * rW t = u * alt(s, t, r + 1)
                have hlen_w : lenW w = lenW u + r := by
                  rw [hw_eq, h1]; exact halt_len r hrm t s (Ne.symm hst) (M.symmetric t s) htD hsD
                have hlen_wt : lenW (w * rW t) = lenW u + (r + 1) := by
                  have h2 : w * rW t = u * wp (CoxeterSystem.alternatingWord s t (r + 1)) := by
                    rw [hw_eq, h1, CoxeterSystem.alternatingWord_succ, List.concat_eq_append, hwp_append]
                    simp [wp, mul_assoc]
                  rw [h2]
                  exact halt_len (r + 1) (by omega) s t hst rfl hsD htD
                omega
          subst hreq_m
          have halt_st_ts : wp (CoxeterSystem.alternatingWord s t m) =
              wp (CoxeterSystem.alternatingWord t s m) :=
            (dihedral_alt_prod (hrW_sq s) (hrW_sq t) m (hM_eq s t).symm hm2 rW s t rfl rfl).1
          have hw_st : w = u * wp (CoxeterSystem.alternatingWord s t m) := by
            rw [hw_eq]
            rcases hreq with h1 | h1
            · rw [h1]
            · rw [h1, ← halt_st_ts]
          have hw_ts : w = u * wp (CoxeterSystem.alternatingWord t s m) := by
            rw [hw_st, halt_st_ts]
          have hlen_u : lenW u + m = n + 1 := by
            have h1 := halt_len m le_rfl s t hst rfl hsD htD
            rw [← hw_st] at h1
            omega
          obtain ⟨γ, hγu, hγlen⟩ := hexists_optW u
          let β₁ := γ ++ CoxeterSystem.alternatingWord s t (m - 1)
          let β₂ := γ ++ CoxeterSystem.alternatingWord t s (m - 1)
          have hβ₁_len : β₁.length = n := by
            simp only [β₁, List.length_append, hγlen, CoxeterSystem.length_alternatingWord]
            omega
          have hβ₂_len : β₂.length = n := by
            simp only [β₂, List.length_append, hγlen, CoxeterSystem.length_alternatingWord]
            omega
          have hβ₁_eq : wp α₁ = wp β₁ := by
            apply mul_right_cancel (b := rW s)
            have hL : wp α₁ * rW s = w := by dsimp only [w]; rw [hwp_append]; simp [wp]
            have hR : wp β₁ * rW s = w := by
              dsimp only [β₁]
              rw [hwp_append, hγu, mul_assoc, hw_ts]
              congr 1
              conv_rhs => rw [← Nat.succ_pred_eq_of_pos hm_pos]
              rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, hwp_append]
              simp [wp]
            rw [hL, hR]
          have hβ₂_eq : wp α₂ = wp β₂ := by
            apply mul_right_cancel (b := rW t)
            have hL : wp α₂ * rW t = w := by dsimp only [w]; rw [heq, hwp_append]; simp [wp]
            have hR : wp β₂ * rW t = w := by
              dsimp only [β₂]
              rw [hwp_append, hγu, mul_assoc, hw_st]
              congr 1
              conv_rhs => rw [← Nat.succ_pred_eq_of_pos hm_pos]
              rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, hwp_append]
              simp [wp]
            rw [hL, hR]
          have hih₁ := ih n (Nat.lt_succ_self n) α₁ β₁ hlen₁ hβ₁_len hα₁_red hβ₁_eq
          have hih₂ := ih n (Nat.lt_succ_self n) α₂ β₂ hlen₂ hβ₂_len hα₂_red hβ₂_eq
          have hbraid : cs.wordProd (CoxeterSystem.alternatingWord t s m) =
              cs.wordProd (CoxeterSystem.alternatingWord s t m) := by
            have := cs.wordProd_braidWord_eq t s
            simpa [CoxeterSystem.braidWord, M.symmetric t s, m] using this
          calc cs.wordProd (α₁.concat s)
              = cs.wordProd α₁ * cs.simple s := CoxeterSystem.wordProd_concat cs s α₁
            _ = cs.wordProd β₁ * cs.simple s := by rw [hih₁]
            _ = cs.wordProd γ * cs.wordProd (CoxeterSystem.alternatingWord t s m) := by
                dsimp only [β₁]
                rw [CoxeterSystem.wordProd_append, mul_assoc]
                congr 1
                conv_rhs => rw [← Nat.succ_pred_eq_of_pos hm_pos]
                rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.wordProd_concat, Nat.pred_eq_sub_one]
            _ = cs.wordProd γ * cs.wordProd (CoxeterSystem.alternatingWord s t m) := by rw [hbraid]
            _ = cs.wordProd β₂ * cs.simple t := by
                dsimp only [β₂]
                rw [CoxeterSystem.wordProd_append, mul_assoc]
                congr 1
                conv_lhs => rw [← Nat.succ_pred_eq_of_pos hm_pos]
                rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.wordProd_concat, Nat.pred_eq_sub_one]
            _ = cs.wordProd α₂ * cs.simple t := by rw [hih₂]
            _ = cs.wordProd (α₂.concat t) := (CoxeterSystem.wordProd_concat cs t α₂).symm
  -- Deduce π : M.Group →* W is injective!
  have hπ_inj : Function.Injective π := by
    rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨ω, hω_red, rfl⟩ := cs.exists_isReduced g
    by_contra hne
    have hω_pos : 0 < ω.length := by
      rcases ω with _ | ⟨a, l⟩
      · exact absurd rfl hne
      · simp
    -- Since π (cs.wordProd ω) = wp ω = 1, dist v₀ (act (wp ω) v₀) = 0 < ω.length
    -- Find shortest prefix ω.take (j + 1) that is NOT reduced in W!
    have hnot_red : lenW (wp ω) < ω.length := by
      rw [← hπ_wordProd ω, hg, hlenW_one]; exact hω_pos
    have hex_fail : ∃ j : ℕ, j < ω.length ∧
        lenW (wp (ω.take j)) = j ∧ lenW (wp (ω.take (j + 1))) < j + 1 := by
      have hfind : ∀ t : ℕ, t ≤ ω.length → lenW (wp (ω.take t)) < t →
          ∃ j : ℕ, j < t ∧ lenW (wp (ω.take j)) = j ∧ lenW (wp (ω.take (j + 1))) < j + 1 := by
        intro t
        induction t with
        | zero => intro _ h; omega
        | succ t iht =>
          intro ht hlt
          by_cases hprev : lenW (wp (ω.take t)) < t
          · obtain ⟨j, hj, h1, h2⟩ := iht (by omega) hprev
            exact ⟨j, by omega, h1, h2⟩
          · have heq : lenW (wp (ω.take t)) = t := by
              have hle := hlenW_le (ω.take t)
              rw [List.length_take_of_le (by omega)] at hle
              omega
            exact ⟨t, Nat.lt_succ_self t, heq, hlt⟩
      exact hfind ω.length le_rfl (by simpa using hnot_red)
    obtain ⟨j, hj_lt, hj_red, hj_short⟩ := hex_fail
    let s : Fin k := ω[j]
    have htake_succ : ω.take (j + 1) = ω.take j ++ [s] := List.take_succ_eq_append_getElem hj_lt
    have htake_len : (ω.take j).length = j := List.length_take_of_le hj_lt.le
    rw [htake_succ] at hj_short
    obtain ⟨i, hi_lt, hi_eq⟩ := hexchange (ω.take j) s (by rw [htake_len]; exact hj_red)
      (by rw [htake_len]; exact hj_short)
    -- wp (ω.take j) = wp (((ω.take j).eraseIdx i) ++ [s])!
    have hwp_eq : wp (ω.take j) = wp ((ω.take j).eraseIdx i ++ [s]) := by
      rw [hwp_append, ← hi_eq, hwp_append]
      simp [wp, mul_assoc, hrW_sq s]
    have herase_len : ((ω.take j).eraseIdx i ++ [s]).length = j := by
      rw [List.length_append, List.length_eraseIdx_of_lt hi_lt, htake_len, List.length_singleton]
      have : 0 < j := by omega
      omega
    have hcs_eq : cs.wordProd (ω.take j) = cs.wordProd ((ω.take j).eraseIdx i ++ [s]) :=
      hbraid_lift j (ω.take j) ((ω.take j).eraseIdx i ++ [s]) htake_len herase_len hj_red hwp_eq
    have hcs_short : cs.wordProd (ω.take (j + 1)) = cs.wordProd ((ω.take j).eraseIdx i) := by
      rw [htake_succ, CoxeterSystem.wordProd_append, hcs_eq, CoxeterSystem.wordProd_append,
        CoxeterSystem.wordProd_singleton, mul_assoc, cs.simple_mul_simple_self, mul_one]
    have hlen_lt : cs.length (cs.wordProd ω) < ω.length := by
      have hsplit : ω = ω.take (j + 1) ++ ω.drop (j + 1) := (List.take_append_drop (j + 1) ω).symm
      calc cs.length (cs.wordProd ω)
          = cs.length (cs.wordProd (ω.take (j + 1) ++ ω.drop (j + 1))) := by rw [← hsplit]
        _ = cs.length (cs.wordProd ((ω.take j).eraseIdx i ++ ω.drop (j + 1))) := by
            rw [CoxeterSystem.wordProd_append, hcs_short, ← CoxeterSystem.wordProd_append]
        _ ≤ ((ω.take j).eraseIdx i ++ ω.drop (j + 1)).length := cs.length_wordProd_le _
        _ < ω.length := by
            rw [List.length_append, List.length_eraseIdx_of_lt hi_lt, List.length_drop, htake_len]
            omega
    have hred_eq : cs.length (cs.wordProd ω) = ω.length := hω_red
    omega
  exact hπ_inj

/-- Every finite connected graph with separating symmetric cuts is a Coxeter Cayley graph. -/
lemma connected_mirror_isCoxeter {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (hconn : G.Connected)
    (hsep : ∀ u v : V, u ≠ v → OMA.S_mo_458322.HasSeparatingSymmetricCut G u v) :
    OMA.S_mo_458322.IsCoxeterCayleyGraph G := by
  haveI : Fintype V := Fintype.ofFinite V
  let v₀ : V := Classical.arbitrary V
  let N := {s : V // G.Adj v₀ s}
  let k : ℕ := Fintype.card N
  let eN : Fin k ≃ N := (Fintype.equivFin N).symm
  -- For each neighbor i : Fin k of v₀, choose its separating cut (H i, rIso i)
  have hcut_ex : ∀ i : Fin k, ∃ (H : Set V) (f : G ≃g G),
      IsCut G H f ∧ v₀ ∈ H ∧ (eN i).1 ∉ H := fun i => by
    obtain ⟨H, f, hv₀, hni, hinv, hS, hcr⟩ := hsep v₀ (eN i).1 (eN i).2.ne
    exact ⟨H, f, ⟨hinv, hS, hcr⟩, hv₀, hni⟩
  choose H rIso hrCut hv₀H hniH using hcut_ex
  have hr_v₀ : ∀ i : Fin k, rIso i v₀ = (eN i).1 := fun i =>
    (hrCut i).2.2 v₀ (hv₀H i) (eN i).1 (hniH i) (eN i).2
  -- Ambient group W ≤ graphAutSubgroup G generated by {ofGraphIso (rIso i)}
  let rAut : Fin k → graphAutSubgroup G := fun i => ofGraphIso (rIso i)
  let W := Subgroup.closure (Set.range rAut)
  let rW : Fin k → W := fun i => ⟨rAut i, Subgroup.subset_closure ⟨i, rfl⟩⟩
  have hrW_sq : ∀ i : Fin k, rW i * rW i = 1 := fun i => by
    apply Subtype.ext; apply Subtype.ext; ext x
    exact (hrCut i).1 x
  -- Action of W on V
  let act (w : W) (x : V) : V := w.1.1 x
  have hact_one : ∀ x : V, act 1 x = x := fun _ => rfl
  have hact_mul : ∀ w₁ w₂ : W, ∀ x : V, act (w₁ * w₂) x = act w₁ (act w₂ x) := fun _ _ _ => rfl
  have hact_adj : ∀ w : W, ∀ x y : V, G.Adj (act w x) (act w y) ↔ G.Adj x y :=
    fun w x y => w.1.2 x y
  have hact_dist : ∀ w : W, ∀ x y : V, G.dist (act w x) (act w y) = G.dist x y := fun w x y => by
    let φ : G ≃g G := toGraphIso w.1
    apply le_antisymm
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
      have hq := G.dist_le (p.map φ.toHom)
      rw [Walk.length_map, hp] at hq
      exact hq
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (φ x) (φ y)
      have hq := G.dist_le (p.map φ.symm.toHom)
      rw [Walk.length_map, hp] at hq
      have hq' : G.dist x y ≤ G.dist (φ x) (φ y) := by simpa [φ] using hq
      exact hq'
  have hact_rW : ∀ i : Fin k, act (rW i) v₀ = (eN i).1 := hr_v₀
  -- Word product in W
  let wp : List (Fin k) → W := fun ω => (ω.map rW).prod
  have hwp_nil : wp [] = 1 := rfl
  have hwp_cons : ∀ i ω, wp (i :: ω) = rW i * wp ω := fun _ _ => rfl
  have hwp_append : ∀ ω₁ ω₂, wp (ω₁ ++ ω₂) = wp ω₁ * wp ω₂ := fun ω₁ ω₂ => by
    simp [wp]
  -- Distance from v₀ to (wp ω) v₀ is at most ω.length
  have hdist_le_len : ∀ ω : List (Fin k), G.dist v₀ (act (wp ω) v₀) ≤ ω.length := by
    intro ω
    induction ω with
    | nil => simp [wp, hact_one]
    | cons i ω ih =>
      rw [hwp_cons, hact_mul]
      calc G.dist v₀ (act (rW i) (act (wp ω) v₀))
          ≤ G.dist v₀ (act (rW i) v₀) + G.dist (act (rW i) v₀) (act (rW i) (act (wp ω) v₀)) :=
            hconn.dist_triangle
        _ = 1 + G.dist v₀ (act (wp ω) v₀) := by
            rw [hact_dist, hact_rW, G.dist_eq_one_iff_adj.mpr (eN i).2]
        _ ≤ (i :: ω).length := by simp; omega
  -- Transitivity with optimal length
  have hexists_opt : ∀ x : V, ∃ ω : List (Fin k), act (wp ω) v₀ = x ∧ ω.length = G.dist v₀ x := by
    intro x
    generalize hd : G.dist v₀ x = d
    induction d using Nat.strong_induction_on generalizing x with
    | h d ih =>
      rcases d with _ | d
      · have hx : v₀ = x := (hconn.dist_eq_zero_iff).mp hd
        subst hx
        exact ⟨[], rfl, rfl⟩
      · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ x
        rw [hd] at hp
        cases p with
        | nil => simp at hp
        | @cons _ s _ hadj q =>
          simp only [Walk.length_cons, Nat.succ.injEq] at hp
          let i : Fin k := eN.symm ⟨s, hadj⟩
          have hi : (eN i).1 = s := by simp [i]
          have hds : G.dist s x ≤ d := hp ▸ G.dist_le q
          have hds_ge : d ≤ G.dist s x := by
            have htri := hconn.dist_triangle (u := v₀) (v := s) (w := x)
            have h1 : G.dist v₀ s = 1 := G.dist_eq_one_iff_adj.mpr hadj
            omega
          have hds_eq : G.dist s x = d := by omega
          have hrx_dist : G.dist v₀ (act (rW i) x) = d := by
            have hinv : act (rW i) s = v₀ := by
              rw [← hi, ← hact_rW i, ← hact_mul, hrW_sq i, hact_one]
            calc G.dist v₀ (act (rW i) x)
                = G.dist (act (rW i) s) (act (rW i) x) := by rw [hinv]
              _ = G.dist s x := hact_dist (rW i) s x
              _ = d := hds_eq
          obtain ⟨ω, hωx, hωlen⟩ := ih d (Nat.lt_succ_self d) (act (rW i) x) hrx_dist
          refine ⟨i :: ω, ?_, by simp [hωlen]⟩
          rw [hwp_cons, hact_mul, hωx, ← hact_mul, hrW_sq i, hact_one]
  -- Exchange condition for (W, rW) with respect to dist v₀ (act w v₀)!
  have hexchange : ∀ (ω : List (Fin k)) (s : Fin k),
      G.dist v₀ (act (wp ω) v₀) = ω.length →
      G.dist v₀ (act (wp (ω ++ [s])) v₀) < ω.length + 1 →
      ∃ j : ℕ, j < ω.length ∧ wp (ω ++ [s]) = wp (ω.eraseIdx j) := by
    intro ω s hω_red hshort
    let w := wp ω
    let wIso : G ≃g G := toGraphIso w.1
    let T : Set V := wIso '' (H s)
    let gIso : G ≃g G := (wIso.symm.trans (rIso s)).trans wIso
    have hT : IsCut G T gIso := (hrCut s).conj wIso
    have hwv₀T : act w v₀ ∈ T := ⟨v₀, hv₀H s, rfl⟩
    have hwsT : act (w * rW s) v₀ ∉ T := by
      rintro ⟨a, haH, haeq⟩
      have ha_eq : a = (eN s).1 := wIso.injective (haeq.trans (by rw [hact_mul, hact_rW s]; rfl))
      exact hniH s (ha_eq ▸ haH)
    have hadj_ws : G.Adj (act w v₀) (act (w * rW s) v₀) := by
      rw [hact_mul, hact_rW s, hact_adj]
      exact (eN s).2
    have hdist_ne : G.dist v₀ (act w v₀) ≠ G.dist v₀ (act (w * rW s) v₀) :=
      hT.dist_ne_of_adj hconn hwv₀T hwsT hadj_ws v₀
    have hdist_lt : G.dist v₀ (act (w * rW s) v₀) < G.dist v₀ (act w v₀) := by
      have hws_eq : act (wp (ω ++ [s])) v₀ = act (w * rW s) v₀ := by
        simp [wp, w]
      rw [hws_eq] at hshort
      change G.dist v₀ (act w v₀) = ω.length at hω_red
      omega
    have hv₀_nT : v₀ ∉ T := by
      rw [hT.mem_iff_dist_lt hconn hwv₀T hwsT hadj_ws v₀]
      omega
    -- Find index j < ω.length where (wp (ω.take j)) v₀ ∉ T and (wp (ω.take (j+1))) v₀ ∈ T
    have hex_j : ∃ j : ℕ, j < ω.length ∧
        act (wp (ω.take j)) v₀ ∉ T ∧ act (wp (ω.take (j + 1))) v₀ ∈ T := by
      have hfind : ∀ n : ℕ, n ≤ ω.length → act (wp (ω.take n)) v₀ ∈ T →
          ∃ j : ℕ, j < n ∧ act (wp (ω.take j)) v₀ ∉ T ∧ act (wp (ω.take (j + 1))) v₀ ∈ T := by
        intro n
        induction n with
        | zero =>
          intro _ h0
          simp only [List.take_zero, hwp_nil, hact_one] at h0
          exact absurd h0 hv₀_nT
        | succ n ih =>
          intro hn hmem
          by_cases hprev : act (wp (ω.take n)) v₀ ∈ T
          · obtain ⟨j, hj, h1, h2⟩ := ih (by omega) hprev
            exact ⟨j, by omega, h1, h2⟩
          · exact ⟨n, Nat.lt_succ_self n, hprev, hmem⟩
      exact hfind ω.length le_rfl (by simpa [w] using hwv₀T)
    obtain ⟨j, hj_lt, hj_nT, hj1_T⟩ := hex_j
    let u := wp (ω.take j)
    let t : Fin k := ω[j]
    have htake_succ : ω.take (j + 1) = ω.take j ++ [t] := List.take_succ_eq_append_getElem hj_lt
    have hu_succ : wp (ω.take (j + 1)) = u * rW t := by
      rw [htake_succ, hwp_append]
      simp [u, wp]
    let uIso : G ≃g G := toGraphIso u.1
    let T' : Set V := (uIso '' (H t))ᶜ
    let gIso' : G ≃g G := (uIso.symm.trans (rIso t)).trans uIso
    have hT' : IsCut G T' gIso' := ((hrCut t).conj uIso).compl
    have huv₀_nT' : act u v₀ ∉ T' := by
      simp only [T', Set.mem_compl_iff, not_not]
      exact ⟨v₀, hv₀H t, rfl⟩
    have hut_T' : act (u * rW t) v₀ ∈ T' := by
      simp only [T', Set.mem_compl_iff]
      rintro ⟨a, haH, haeq⟩
      have ha_eq : a = (eN t).1 := uIso.injective (haeq.trans (by rw [hact_mul, hact_rW t]; rfl))
      exact hniH t (ha_eq ▸ haH)
    have hadj_ut : G.Adj (act (u * rW t) v₀) (act u v₀) := by
      rw [hact_mul, hact_rW t, hact_adj]
      exact (eN t).2.symm
    have hTeq : T = T' :=
      IsCut.eq_halfSpace_of_adj hconn hT hT' (hu_succ ▸ hj1_T) hj_nT hut_T' huv₀_nT' hadj_ut
    have hgeq : gIso = gIso' := IsCut.eq_refl hconn hsep hT (hTeq ▸ hT')
    have hconj_eq : w * rW s * w⁻¹ = u * rW t * u⁻¹ := by
      apply Subtype.ext; apply Subtype.ext; ext x
      exact congrFun (congrArg DFunLike.coe hgeq) x
    have hw_split : w = u * rW t * wp (ω.drop (j + 1)) := by
      have h1 : ω = ω.take (j + 1) ++ ω.drop (j + 1) := (List.take_append_drop (j + 1) ω).symm
      calc w = wp (ω.take (j + 1) ++ ω.drop (j + 1)) := by rw [← h1]
        _ = wp (ω.take (j + 1)) * wp (ω.drop (j + 1)) := hwp_append _ _
        _ = u * rW t * wp (ω.drop (j + 1)) := by rw [hu_succ]
    refine ⟨j, hj_lt, ?_⟩
    rw [hwp_append, List.eraseIdx_eq_take_drop_succ, hwp_append]
    change w * (rW s * 1) = u * wp (ω.drop (j + 1))
    rw [mul_one]
    calc w * rW s = (w * rW s * w⁻¹) * w := by group
      _ = (u * rW t * u⁻¹) * (u * rW t * wp (ω.drop (j + 1))) := by rw [hconj_eq, hw_split]
      _ = u * (rW t * rW t) * wp (ω.drop (j + 1)) := by group
      _ = u * wp (ω.drop (j + 1)) := by rw [hrW_sq t, mul_one]
  -- Shortening lemma: if dist v₀ (act (wp ω) v₀) < ω.length, then ω shortens by 2!
  have hshorten : ∀ ω : List (Fin k), G.dist v₀ (act (wp ω) v₀) < ω.length →
      ∃ ω' : List (Fin k), ω'.length + 2 ≤ ω.length ∧ wp ω' = wp ω := by
    intro ω
    induction ω using List.reverseRecOn with
    | nil => simp
    | append_singleton ω s ih =>
      intro hlt
      by_cases hred : G.dist v₀ (act (wp ω) v₀) = ω.length
      · obtain ⟨j, hj, heq⟩ := hexchange ω s hred (by simpa using hlt)
        refine ⟨ω.eraseIdx j, ?_, heq.symm⟩
        rw [List.length_eraseIdx_of_lt hj, List.length_append]
        simp; omega
      · have hle := hdist_le_len ω
        obtain ⟨ω', hlen', heq'⟩ := ih (by omega)
        refine ⟨ω' ++ [s], ?_, by rw [hwp_append, hwp_append, heq']⟩
        simp; omega
  -- Action of W on V is free!
  have hfree : ∀ w : W, act w v₀ = v₀ → w = 1 := by
    intro w hw
    have hex_w : ∃ n : ℕ, ∃ ω : List (Fin k), ω.length = n ∧ wp ω = w := by
      have hw_mem : w.1 ∈ Subgroup.closure (Set.range rAut) := w.2
      refine Subgroup.closure_induction (p := fun x hx =>
        ∃ n : ℕ, ∃ ω : List (Fin k), ω.length = n ∧ wp ω = ⟨x, hx⟩) ?_ ?_ ?_ ?_ hw_mem
      · rintro _ ⟨i, rfl⟩
        exact ⟨1, [i], rfl, by simp [wp, rW]⟩
      · exact ⟨0, [], rfl, rfl⟩
      · rintro x y hx hy ⟨n₁, ω₁, rfl, h1⟩ ⟨n₂, ω₂, rfl, h2⟩
        refine ⟨(ω₁ ++ ω₂).length, ω₁ ++ ω₂, rfl, ?_⟩
        rw [hwp_append, h1, h2]; rfl
      · rintro x hx ⟨n, ω, rfl, h1⟩
        refine ⟨ω.reverse.length, ω.reverse, rfl, ?_⟩
        have hrev : ∀ l : List (Fin k), wp l.reverse = (wp l)⁻¹ := by
          intro l
          induction l with
          | nil => simp [wp]
          | cons i l ihl =>
            rw [List.reverse_cons, hwp_append, ihl]
            conv_rhs => rw [hwp_cons, mul_inv_rev]
            have hri : (rW i)⁻¹ = rW i := inv_eq_of_mul_eq_one_right (hrW_sq i)
            simp only [wp, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hri]
        rw [hrev, h1]; rfl
    let n := Nat.find hex_w
    obtain ⟨ω, hωlen, hωeq⟩ := Nat.find_spec hex_w
    by_cases hn0 : n = 0
    · have hnil : ω = [] := List.eq_nil_of_length_eq_zero (hωlen.trans hn0)
      rw [← hωeq, hnil]; rfl
    · exfalso
      have hdist0 : G.dist v₀ (act (wp ω) v₀) = 0 := by rw [hωeq, hw, G.dist_self]
      obtain ⟨ω', hlen', heq'⟩ := hshorten ω (by omega)
      have hmin := Nat.find_min hex_w (m := ω'.length) (by omega)
      exact hmin ⟨ω', rfl, heq'.trans hωeq⟩
  -- Define Coxeter matrix M(i, j) = orderOf (rW i * rW j)
  have : Finite W := Subtype.finite
  have hrW_ne : ∀ {i j : Fin k}, i ≠ j → rW i ≠ rW j := by
    intro i j hij h
    apply hij
    apply eN.injective
    apply Subtype.ext
    rw [← hact_rW i, ← hact_rW j, h]
  let M : CoxeterMatrix (Fin k) :=
    { M := Matrix.of fun i j => orderOf (rW i * rW j)
      isSymm := by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        have hinv : (rW j * rW i)⁻¹ = rW i * rW j := by
          rw [mul_inv_rev]
          have hi : (rW i)⁻¹ = rW i := inv_eq_of_mul_eq_one_right (hrW_sq i)
          have hj : (rW j)⁻¹ = rW j := inv_eq_of_mul_eq_one_right (hrW_sq j)
          rw [hi, hj]
        rw [← hinv, orderOf_inv]
      diagonal := fun i => by simp [hrW_sq i]
      off_diagonal := fun i j hij => by
        simp only [Matrix.of_apply]
        intro h1
        have hmul1 : rW i * rW j = 1 := orderOf_eq_one_iff.mp h1
        apply hrW_ne hij
        calc rW i = rW i * (rW j * rW j) := by rw [hrW_sq j, mul_one]
          _ = (rW i * rW j) * rW j := by group
          _ = rW j := by rw [hmul1, one_mul] }
  -- Canonical surjective homomorphism π : M.Group →* W
  set cs := M.toCoxeterSystem
  let π : M.Group →* W := cs.lift ⟨rW, fun i j => pow_orderOf_eq_one (rW i * rW j)⟩
  have hπ_simple : ∀ i : Fin k, π (cs.simple i) = rW i := fun i => cs.lift_apply_simple _ i
  have hπ_wordProd : ∀ ω : List (Fin k), π (cs.wordProd ω) = wp ω := by
    intro ω
    induction ω with
    | nil => simp [wp]
    | cons i ω ih => rw [CoxeterSystem.wordProd_cons, map_mul, hπ_simple, ih, hwp_cons]
  -- Define length in W via distance: lenW w := G.dist v₀ (act w v₀)
  let lenW (w : W) : ℕ := G.dist v₀ (act w v₀)
  have hlenW_eq_zero : ∀ w : W, lenW w = 0 ↔ w = 1 := fun w => by
    constructor
    · intro h0
      have hv : v₀ = act w v₀ := (hconn.dist_eq_zero_iff).mp h0
      exact hfree w hv.symm
    · rintro rfl; exact G.dist_self
  have hlenW_mul_rW : ∀ w : W, ∀ i : Fin k,
      lenW (w * rW i) = lenW w + 1 ∨ lenW (w * rW i) + 1 = lenW w := by
    intro w i
    have hadj : G.Adj (act w v₀) (act (w * rW i) v₀) := by
      rw [hact_mul, hact_rW i, hact_adj]; exact (eN i).2
    have htri1 : G.dist v₀ (act (w * rW i) v₀) ≤ G.dist v₀ (act w v₀) + 1 := by
      have := hconn.dist_triangle (u := v₀) (v := act w v₀) (w := act (w * rW i) v₀)
      rw [G.dist_eq_one_iff_adj.mpr hadj] at this; exact this
    have htri2 : G.dist v₀ (act w v₀) ≤ G.dist v₀ (act (w * rW i) v₀) + 1 := by
      have := hconn.dist_triangle (u := v₀) (v := act (w * rW i) v₀) (w := act w v₀)
      rw [G.dist_eq_one_iff_adj.mpr hadj.symm] at this; exact this
    let wIso : G ≃g G := toGraphIso w.1
    have hT : IsCut G (wIso '' (H i)) ((wIso.symm.trans (rIso i)).trans wIso) :=
      (hrCut i).conj wIso
    have hwv₀T : act w v₀ ∈ wIso '' (H i) := ⟨v₀, hv₀H i, rfl⟩
    have hwsT : act (w * rW i) v₀ ∉ wIso '' (H i) := by
      rintro ⟨a, haH, haeq⟩
      have ha_eq : a = (eN i).1 := wIso.injective (haeq.trans (by rw [hact_mul, hact_rW i]; rfl))
      exact hniH i (ha_eq ▸ haH)
    have hne := hT.dist_ne_of_adj hconn hwv₀T hwsT hadj v₀
    dsimp only [lenW]
    omega
  have hexists_optW : ∀ w : W, ∃ ω : List (Fin k), wp ω = w ∧ ω.length = lenW w := fun w => by
    obtain ⟨ω, hωx, hωlen⟩ := hexists_opt (act w v₀)
    have hweq : wp ω = w := by
      have h1 : act (w⁻¹ * wp ω) v₀ = v₀ := by
        rw [hact_mul, hωx, ← hact_mul, inv_mul_cancel, hact_one]
      have h2 := hfree (w⁻¹ * wp ω) h1
      calc wp ω = w * (w⁻¹ * wp ω) := by group
        _ = w := by rw [h2, mul_one]
    exact ⟨ω, hweq, hωlen⟩
  have hπ_inj : Function.Injective π :=
    exchange_group_coxeter_inj rW hrW_sq M (fun _ _ => rfl) lenW G.dist_self
      hdist_le_len hlenW_mul_rW hexists_optW hexchange
  -- π is surjective since W is generated by range rW
  have hπ_surj : Function.Surjective π := by
    intro w
    obtain ⟨ω, hω, _⟩ := hexists_optW w
    exact ⟨cs.wordProd ω, by rw [hπ_wordProd, hω]⟩
  -- Build equivalence e : V ≃ M.Group
  let eWM : M.Group ≃* W := MulEquiv.ofBijective π ⟨hπ_inj, hπ_surj⟩
  have hact_bij : Function.Bijective (fun w : W => act w v₀) := by
    constructor
    · intro w₁ w₂ heq
      dsimp only at heq
      have h1 : act (w₁⁻¹ * w₂) v₀ = v₀ := by
        rw [hact_mul, ← heq, ← hact_mul, inv_mul_cancel, hact_one]
      have h2 := hfree (w₁⁻¹ * w₂) h1
      calc w₁ = w₁ * (w₁⁻¹ * w₂) := by rw [h2, mul_one]
        _ = w₂ := by group
    · intro x
      obtain ⟨ω, hω, _⟩ := hexists_opt x
      exact ⟨wp ω, hω⟩
  let eWV : W ≃ V := Equiv.ofBijective (fun w : W => act w v₀) hact_bij
  let e : V ≃ M.Group := eWV.symm.trans eWM.symm.toEquiv
  refine ⟨k, M, e, fun x y => ?_⟩
  obtain ⟨g₁, rfl⟩ := e.symm.surjective x
  obtain ⟨g₂, rfl⟩ := e.symm.surjective y
  simp only [Equiv.apply_symm_apply]
  have he_symm_apply : ∀ g : M.Group, e.symm g = act (π g) v₀ := fun _ => rfl
  rw [he_symm_apply g₁, he_symm_apply g₂]
  constructor
  · intro hadj
    have hadj0 : G.Adj v₀ (act ((π g₁)⁻¹ * π g₂) v₀) := by
      have h1 := (hact_adj (π g₁) v₀ (act ((π g₁)⁻¹ * π g₂) v₀)).mp
      rw [← hact_mul, mul_inv_cancel_left] at h1
      exact h1 hadj
    let i : Fin k := eN.symm ⟨act ((π g₁)⁻¹ * π g₂) v₀, hadj0⟩
    have hi : act (rW i) v₀ = act ((π g₁)⁻¹ * π g₂) v₀ := by
      rw [hact_rW i]; simp [i]
    have hweq : (π g₁)⁻¹ * π g₂ = rW i := (hact_bij.1 hi).symm
    have hgeq : g₂ = g₁ * cs.simple i := by
      apply hπ_inj
      rw [map_mul, hπ_simple]
      calc π g₂ = π g₁ * ((π g₁)⁻¹ * π g₂) := by group
        _ = π g₁ * rW i := by rw [hweq]
    exact ⟨i, hgeq⟩
  · rintro ⟨i, rfl⟩
    rw [map_mul, hπ_simple, hact_mul, hact_rW i, hact_adj]
    exact (eN i).2

end MirrorToCoxeter

/-! ## Section 4: Isolated vertex parity and component assembly -/

section ComponentAssembly

/-- A finite type with a fixed-point-free involution has even cardinality. -/
lemma even_card_of_fpf_invol {α : Type*} [Finite α]
    (S : Set α) (f : α ≃ α) (hinv : Function.Involutive f)
    (hswap : ∀ x : α, f x ∈ S ↔ x ∉ S) :
    Even (Nat.card α) := by
  haveI : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  let A : Finset α := Finset.univ.filter (fun x => x ∈ S)
  let B : Finset α := Finset.univ.filter (fun x => x ∉ S)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    exact hxB hxA
  have hunion : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, em]
  have hcard_eq : A.card = B.card := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (hswap x).not.mpr (not_not.mpr hx)
    · intro x₁ _ x₂ _ h; exact f.injective h
    · intro y hy
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨f y, ?_, hinv y⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hswap y).mpr hy
  refine ⟨A.card, ?_⟩
  have htot : Fintype.card α = A.card + B.card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  omega

/-- Any finite type of even cardinality admits a fixed-point-free involution splitting it into
two halves, optionally placing two prescribed distinct elements on opposite sides. -/
lemma exists_fpf_invol_of_even_card {α : Type*} [Finite α] (heven : Even (Nat.card α)) :
    ∃ (S : Set α) (f : α ≃ α), Function.Involutive f ∧ (∀ x : α, f x ∈ S ↔ x ∉ S) := by
  haveI : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at heven
  obtain ⟨m, hm⟩ := heven
  have hcard : Fintype.card α = 2 * m := by omega
  let e : α ≃ Fin (2 * m) := (Fintype.equivFin α).trans (finCongr hcard)
  let swapFin : Fin (2 * m) ≃ Fin (2 * m) :=
    { toFun := fun i => ⟨if i.1 < m then i.1 + m else i.1 - m, by split_ifs <;> omega⟩
      invFun := fun i => ⟨if i.1 < m then i.1 + m else i.1 - m, by split_ifs <;> omega⟩
      left_inv := fun i => by ext; dsimp only; split_ifs <;> omega
      right_inv := fun i => by ext; dsimp only; split_ifs <;> omega }
  let f : α ≃ α := (e.trans swapFin).trans e.symm
  let S : Set α := {x : α | (e x).1 < m}
  refine ⟨S, f, fun x => ?_, fun x => ?_⟩
  · have hsw : ∀ i, swapFin (swapFin i) = i := swapFin.left_inv
    change e.symm (swapFin (e (e.symm (swapFin (e x))))) = x
    rw [e.apply_symm_apply, hsw, e.symm_apply_apply]
  · simp only [S, Set.mem_ofPred_eq, f, Equiv.trans_apply, Equiv.apply_symm_apply]
    change (if (e x).1 < m then (e x).1 + m else (e x).1 - m) < m ↔ ¬ (e x).1 < m
    split_ifs <;> omega

lemma exists_fpf_invol_sep {α : Type*} [Finite α] (heven : Even (Nat.card α))
    (u v : α) (huv : u ≠ v) :
    ∃ (S : Set α) (f : α ≃ α),
      u ∈ S ∧ v ∉ S ∧ Function.Involutive f ∧ (∀ x : α, f x ∈ S ↔ x ∉ S) := by
  haveI : Fintype α := Fintype.ofFinite α
  let β := {x : α // x ≠ u ∧ x ≠ v}
  have hcard_eq : Nat.card α = Nat.card β + 2 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have h1 : Fintype.card β = (Finset.univ.filter (fun x : α => x ≠ u ∧ x ≠ v)).card := by
      rw [Fintype.card_subtype]
    rw [h1]
    have h2 : (Finset.univ.filter (fun x : α => x ≠ u ∧ x ≠ v)) = (Finset.univ.erase u).erase v := by
      ext x; simp [and_comm]
    rw [h2, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    have hge2 : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
    omega
  have hevenβ : Even (Nat.card β) := by
    obtain ⟨m, hm⟩ := heven
    exact ⟨m - 1, by omega⟩
  obtain ⟨Sβ, fβ, hinvβ, hswapβ⟩ := exists_fpf_invol_of_even_card hevenβ
  let fFun : α → α := fun x =>
    if hx : x = u then v
    else if hx' : x = v then u
    else (fβ ⟨x, hx, hx'⟩).1
  have hf_inv : Function.Involutive fFun := by
    intro x
    dsimp only [fFun]
    by_cases hxu : x = u
    · subst hxu; simp [huv.symm]
    · by_cases hxv : x = v
      · subst hxv; simp [huv]
      · simp only [hxu, hxv, ↓reduceDIte]
        have hne_u : (fβ ⟨x, hxu, hxv⟩).1 ≠ u := (fβ ⟨x, hxu, hxv⟩).2.1
        have hne_v : (fβ ⟨x, hxu, hxv⟩).1 ≠ v := (fβ ⟨x, hxu, hxv⟩).2.2
        simp only [hne_u, hne_v, ↓reduceDIte]
        exact congrArg Subtype.val (hinvβ ⟨x, hxu, hxv⟩)
  let f : α ≃ α := hf_inv.toPerm
  let S : Set α := {x : α | x = u ∨ ∃ h : x ≠ u ∧ x ≠ v, (⟨x, h⟩ : β) ∈ Sβ}
  refine ⟨S, f, Or.inl rfl, ?_, hf_inv, fun x => ?_⟩
  · rintro (rfl | ⟨h, _⟩)
    · exact huv rfl
    · exact h.2 rfl
  · change fFun x ∈ S ↔ x ∉ S
    dsimp only [fFun, S]
    simp only [Set.mem_ofPred_eq]
    by_cases hxu : x = u
    · subst hxu
      simp only [↓reduceDIte, huv.symm, false_or, true_or, not_true_eq_false, iff_false]
      rintro ⟨h, _⟩; exact h.2 rfl
    · by_cases hxv : x = v
      · subst hxv
        simp only [huv.symm, ↓reduceDIte, true_or, true_iff, not_or]
        exact ⟨not_false, fun ⟨h, _⟩ => h.2 rfl⟩
      · simp only [hxu, hxv, ↓reduceDIte]
        have hne_u : (fβ ⟨x, hxu, hxv⟩).1 ≠ u := (fβ ⟨x, hxu, hxv⟩).2.1
        have hne_v : (fβ ⟨x, hxu, hxv⟩).1 ≠ v := (fβ ⟨x, hxu, hxv⟩).2.2
        simp only [hne_u, hxu, false_or]
        constructor
        · rintro ⟨_, hmem⟩ ⟨_, hmem'⟩
          exact (hswapβ ⟨x, hxu, hxv⟩).mp hmem hmem'
        · intro hnot
          refine ⟨⟨hne_u, hne_v⟩, (hswapβ ⟨x, hxu, hxv⟩).mpr ?_⟩
          intro hmem; exact hnot ⟨⟨hxu, hxv⟩, hmem⟩

/-- The trivial 1-vertex graph is a Coxeter Cayley graph (rank 0). -/
lemma subsingleton_isCoxeter {V : Type*} [Subsingleton V] [Nonempty V] (G : SimpleGraph V) :
    OMA.S_mo_458322.IsCoxeterCayleyGraph G := by
  let M : CoxeterMatrix (Fin 0) :=
    { M := Matrix.of fun i => i.elim0
      isSymm := by ext i; exact i.elim0
      diagonal := fun i => i.elim0
      off_diagonal := fun i => i.elim0 }
  have : Unique M.Group := by
    refine ⟨⟨1⟩, fun g => ?_⟩
    obtain ⟨ω, rfl⟩ := M.toCoxeterSystem.wordProd_surjective g
    rcases ω with _ | ⟨i, _⟩
    · simp
    · exact i.elim0
  let e : V ≃ M.Group :=
    { toFun := fun _ => 1
      invFun := fun _ => Classical.arbitrary V
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  refine ⟨0, M, e, fun x y => ?_⟩
  constructor
  · intro h; exact absurd (Subsingleton.elim x y) h.ne
  · rintro ⟨i, _⟩; exact i.elim0

/-- Forward direction: separating symmetric cuts imply each component is a Coxeter Cayley graph
and isolated vertices have even count when `|V| > 1`. -/
lemma forward_dir {V : Type*} [Finite V] (G : SimpleGraph V)
    (hsep : ∀ u v : V, u ≠ v → OMA.S_mo_458322.HasSeparatingSymmetricCut G u v) :
    (∀ r : V, OMA.S_mo_458322.IsCoxeterCayleyGraph (G.induce {v | G.Reachable r v})) ∧
    (Nat.card V ≤ 1 ∨ Even (Nat.card {x : V // OMA.S_mo_458322.Isolated G x})) := by
  constructor
  · intro r
    let C := {v : V | G.Reachable r v}
    let GC := G.induce C
    have : Nonempty C := ⟨⟨r, Reachable.refl r⟩⟩
    have hconn : GC.Connected := by
      refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
      obtain ⟨p⟩ := hu.symm.trans hv
      have hmem : ∀ x ∈ p.support, x ∈ C := fun x hx =>
        hu.trans ⟨p.takeUntil x hx⟩
      exact ⟨p.induce C hmem⟩
    have hsepC : ∀ u v : C, u ≠ v → OMA.S_mo_458322.HasSeparatingSymmetricCut GC u v := by
      intro u v huv
      obtain ⟨S, f, huS, hvS, hinv, hswap, hcross⟩ := hsep u.1 v.1 (fun h => huv (Subtype.ext h))
      -- Show f preserves the connected component C!
      have hfC : ∀ x : V, x ∈ C → f x ∈ C := by
        obtain ⟨p⟩ := u.2.symm.trans v.2
        have hex : ∃ a b : V, a ∈ C ∧ a ∈ S ∧ b ∉ S ∧ G.Adj a b := by
          have hwalk : ∀ {p₁ p₂ : V} (q : G.Walk p₁ p₂), p₁ ∈ C → p₁ ∈ S → p₂ ∉ S →
              ∃ a b : V, a ∈ C ∧ a ∈ S ∧ b ∉ S ∧ G.Adj a b := by
            intro p₁ p₂ q hp₁C hp₁S hp₂S
            induction q with
            | nil => exact absurd hp₁S hp₂S
            | @cons p₁ w p₂ hadj q ih =>
              by_cases hwS : w ∈ S
              · exact ih (hp₁C.trans hadj.reachable) hwS hp₂S
              · exact ⟨p₁, w, hp₁C, hp₁S, hwS, hadj⟩
          exact hwalk p u.2 huS hvS
        obtain ⟨a, b, haC, haS, hbS, hab⟩ := hex
        have hfa : f a = b := hcross a haS b hbS hab
        have hfaC : f a ∈ C := hfa ▸ haC.trans hab.reachable
        intro x hxC
        obtain ⟨q⟩ := haC.symm.trans hxC
        exact hfaC.trans ⟨q.map f.toHom⟩
      let fCEquiv : C ≃ C :=
        { toFun := fun x => ⟨f x.1, hfC x.1 x.2⟩
          invFun := fun x => ⟨f x.1, hfC x.1 x.2⟩
          left_inv := fun x => Subtype.ext (hinv x.1)
          right_inv := fun x => Subtype.ext (hinv x.1) }
      let fC : GC ≃g GC :=
        { toEquiv := fCEquiv
          map_rel_iff' := fun {x y} => f.map_rel_iff }
      let SC : Set C := {x : C | x.1 ∈ S}
      refine ⟨SC, fC, huS, hvS, fun x => Subtype.ext (hinv x.1), fun x => hswap x.1, ?_⟩
      intro x hx y hy hxy
      exact Subtype.ext (hcross x.1 hx y.1 hy hxy)
    exact connected_mirror_isCoxeter GC hconn hsepC
  · by_cases hle : Nat.card V ≤ 1
    · exact Or.inl hle
    · right
      haveI : Fintype V := Fintype.ofFinite V
      rw [Nat.card_eq_fintype_card] at hle
      have hgt : 1 < Fintype.card V := by omega
      obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hgt
      obtain ⟨S, f, _, _, hinv, hswap, _⟩ := hsep u v huv
      let I := {x : V // OMA.S_mo_458322.Isolated G x}
      have hfI : ∀ x : V, OMA.S_mo_458322.Isolated G x → OMA.S_mo_458322.Isolated G (f x) := by
        intro x hx y hadj
        have hadj' : G.Adj x (f.symm y) := by
          have := f.symm.map_rel_iff.mpr hadj
          simpa using this
        exact hx (f.symm y) hadj'
      let fI : I ≃ I :=
        { toFun := fun x => ⟨f x.1, hfI x.1 x.2⟩
          invFun := fun x => ⟨f x.1, hfI x.1 x.2⟩
          left_inv := fun x => Subtype.ext (hinv x.1)
          right_inv := fun x => Subtype.ext (hinv x.1) }
      let SI : Set I := {x : I | x.1 ∈ S}
      exact even_card_of_fpf_invol SI fI (fun x => Subtype.ext (hinv x.1)) (fun x => hswap x.1)

/-- Backward direction: if every connected component is a Coxeter Cayley graph and isolated
vertices are paired (when `|V| > 1`), then every pair of distinct vertices has a separating
symmetric cut. -/
lemma backward_dir {V : Type*} [Finite V] (G : SimpleGraph V)
    (hcox : ∀ r : V, OMA.S_mo_458322.IsCoxeterCayleyGraph (G.induce {v | G.Reachable r v}))
    (hpar : Nat.card V ≤ 1 ∨ Even (Nat.card {x : V // OMA.S_mo_458322.Isolated G x})) :
    ∀ u v : V, u ≠ v → OMA.S_mo_458322.HasSeparatingSymmetricCut G u v := by
  intro u v huv
  haveI : Fintype V := Fintype.ofFinite V
  have hgt1 : ¬ Nat.card V ≤ 1 := by
    rw [Nat.card_eq_fintype_card]
    have := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
    omega
  have hevenI : Even (Nat.card {x : V // OMA.S_mo_458322.Isolated G x}) := hpar.resolve_left hgt1
  -- Quotient of V by G.Reachable (connected components)
  let compSetoid : Setoid V :=
    { r := G.Reachable
      iseqv := ⟨Reachable.refl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ }
  let Comp := Quotient compSetoid
  have hrep_eq : ∀ c : Comp, ∀ r : V, Quotient.mk compSetoid r = c →
      {x : V | Quotient.mk compSetoid x = c} = {x : V | G.Reachable r x} := by
    intro c r hrc
    ext x
    simp only [Set.mem_setOf_eq, ← hrc, Quotient.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  -- For any non-isolated component c, we can choose a symmetric cut on G.induce {x | mk x = c}
  -- placing u (if in c) in S and v (if in c) outside S!
  let NonIso (c : Comp) : Prop := ∃ x : V, Quotient.mk compSetoid x = c ∧ ¬ OMA.S_mo_458322.Isolated G x
  have hnoniso_cut : ∀ c : Comp, NonIso c →
      ∃ (Sc : Set {x : V // Quotient.mk compSetoid x = c})
        (fc : G.induce {x : V | Quotient.mk compSetoid x = c} ≃g
              G.induce {x : V | Quotient.mk compSetoid x = c}),
        IsCut (G.induce {x : V | Quotient.mk compSetoid x = c}) Sc fc ∧
        (∀ hu : Quotient.mk compSetoid u = c, (⟨u, hu⟩ : {x : V // Quotient.mk compSetoid x = c}) ∈ Sc) ∧
        (∀ hv : Quotient.mk compSetoid v = c, (⟨v, hv⟩ : {x : V // Quotient.mk compSetoid x = c}) ∉ Sc) := by
    intro c ⟨r, hrc, hr_niso⟩
    have hset : {x : V | Quotient.mk compSetoid x = c} = {x : V | G.Reachable r x} :=
      hrep_eq c r hrc
    have hcox_c : OMA.S_mo_458322.IsCoxeterCayleyGraph
        (G.induce {x : V | Quotient.mk compSetoid x = c}) := by
      rw [hset]; exact hcox r
    have hsep_c := coxeter_hasSeparatingSymmetricCut _ hcox_c
    by_cases hu : Quotient.mk compSetoid u = c
    · by_cases hv : Quotient.mk compSetoid v = c
      · obtain ⟨Sc, fc, huS, hvS, hinv, hswap, hcr⟩ :=
          hsep_c ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h))
        exact ⟨Sc, fc, ⟨hinv, hswap, hcr⟩, fun _ => huS, fun _ => hvS⟩
      · -- u ∈ c, v ∉ c: pick any neighbor of r to get a cut, then flip if u ∉ Sc
        have hex_nb : ∃ y : V, G.Adj r y := by
          unfold OMA.S_mo_458322.Isolated at hr_niso
          push_neg at hr_niso
          exact hr_niso
        obtain ⟨y, hry⟩ := hex_nb
        have hyc : Quotient.mk compSetoid y = c := by
          rw [← hrc, Quotient.eq]; exact hry.reachable.symm
        obtain ⟨Sc, fc, _, _, hinv, hswap, hcr⟩ :=
          hsep_c ⟨r, hrc⟩ ⟨y, hyc⟩ (fun h => hry.ne (congrArg Subtype.val h))
        have hcut : IsCut _ Sc fc := ⟨hinv, hswap, hcr⟩
        by_cases huS : (⟨u, hu⟩ : {x : V // Quotient.mk compSetoid x = c}) ∈ Sc
        · exact ⟨Sc, fc, hcut, fun _ => huS, fun hv' => absurd hv' hv⟩
        · exact ⟨Scᶜ, fc, hcut.compl, fun _ => huS, fun hv' => absurd hv' hv⟩
    · by_cases hv : Quotient.mk compSetoid v = c
      · have hex_nb : ∃ y : V, G.Adj r y := by
          unfold OMA.S_mo_458322.Isolated at hr_niso
          push_neg at hr_niso
          exact hr_niso
        obtain ⟨y, hry⟩ := hex_nb
        have hyc : Quotient.mk compSetoid y = c := by
          rw [← hrc, Quotient.eq]; exact hry.reachable.symm
        obtain ⟨Sc, fc, _, _, hinv, hswap, hcr⟩ :=
          hsep_c ⟨r, hrc⟩ ⟨y, hyc⟩ (fun h => hry.ne (congrArg Subtype.val h))
        have hcut : IsCut _ Sc fc := ⟨hinv, hswap, hcr⟩
        by_cases hvS : (⟨v, hv⟩ : {x : V // Quotient.mk compSetoid x = c}) ∈ Sc
        · exact ⟨Scᶜ, fc, hcut.compl, fun hu' => absurd hu' hu, fun _ => not_not.mpr hvS⟩
        · exact ⟨Sc, fc, hcut, fun hu' => absurd hu' hu, fun _ => hvS⟩
      · have hex_nb : ∃ y : V, G.Adj r y := by
          unfold OMA.S_mo_458322.Isolated at hr_niso
          push_neg at hr_niso
          exact hr_niso
        obtain ⟨y, hry⟩ := hex_nb
        have hyc : Quotient.mk compSetoid y = c := by
          rw [← hrc, Quotient.eq]; exact hry.reachable.symm
        obtain ⟨Sc, fc, _, _, hinv, hswap, hcr⟩ :=
          hsep_c ⟨r, hrc⟩ ⟨y, hyc⟩ (fun h => hry.ne (congrArg Subtype.val h))
        exact ⟨Sc, fc, ⟨hinv, hswap, hcr⟩, fun hu' => absurd hu' hu, fun hv' => absurd hv' hv⟩
  -- For isolated vertices I, pick a fixed-point-free involution split (SI, fI) respecting u and v
  let I := {x : V // OMA.S_mo_458322.Isolated G x}
  have hiso_cut : ∃ (SI : Set I) (fI : I ≃ I),
      Function.Involutive fI ∧ (∀ x : I, fI x ∈ SI ↔ x ∉ SI) ∧
      (∀ hu : OMA.S_mo_458322.Isolated G u, (⟨u, hu⟩ : I) ∈ SI) ∧
      (∀ hv : OMA.S_mo_458322.Isolated G v, (⟨v, hv⟩ : I) ∉ SI) := by
    by_cases hu : OMA.S_mo_458322.Isolated G u
    · by_cases hv : OMA.S_mo_458322.Isolated G v
      · obtain ⟨SI, fI, huS, hvS, hinv, hswap⟩ :=
          exists_fpf_invol_sep hevenI ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h))
        exact ⟨SI, fI, hinv, hswap, fun _ => huS, fun _ => hvS⟩
      · obtain ⟨SI, fI, hinv, hswap⟩ := exists_fpf_invol_of_even_card hevenI
        by_cases huS : (⟨u, hu⟩ : I) ∈ SI
        · exact ⟨SI, fI, hinv, hswap, fun _ => huS, fun hv' => absurd hv' hv⟩
        · exact ⟨SIᶜ, fI, hinv, fun x => by simp [hswap], fun _ => huS, fun hv' => absurd hv' hv⟩
    · by_cases hv : OMA.S_mo_458322.Isolated G v
      · obtain ⟨SI, fI, hinv, hswap⟩ := exists_fpf_invol_of_even_card hevenI
        by_cases hvS : (⟨v, hv⟩ : I) ∈ SI
        · exact ⟨SIᶜ, fI, hinv, fun x => by simp [hswap], fun hu' => absurd hu' hu, fun _ => not_not.mpr hvS⟩
        · exact ⟨SI, fI, hinv, hswap, fun hu' => absurd hu' hu, fun _ => hvS⟩
      · obtain ⟨SI, fI, hinv, hswap⟩ := exists_fpf_invol_of_even_card hevenI
        exact ⟨SI, fI, hinv, hswap, fun hu' => absurd hu' hu, fun hv' => absurd hv' hv⟩
  obtain ⟨SI, fI, hinvI, hswapI, huI, hvI⟩ := hiso_cut
  -- Choose (Sc, fc) for each non-isolated component
  let ScFun : ∀ c : Comp, NonIso c → Set {x : V // Quotient.mk compSetoid x = c} :=
    fun c hc => (hnoniso_cut c hc).choose
  let fcFun : ∀ c : Comp, NonIso c →
      G.induce {x : V | Quotient.mk compSetoid x = c} ≃g
      G.induce {x : V | Quotient.mk compSetoid x = c} :=
    fun c hc => (hnoniso_cut c hc).choose_spec.choose
  have hcutFun : ∀ (c : Comp) (hc : NonIso c),
      IsCut (G.induce {x : V | Quotient.mk compSetoid x = c}) (ScFun c hc) (fcFun c hc) ∧
      (∀ hu : Quotient.mk compSetoid u = c, (⟨u, hu⟩ : {x : V // Quotient.mk compSetoid x = c}) ∈ ScFun c hc) ∧
      (∀ hv : Quotient.mk compSetoid v = c, (⟨v, hv⟩ : {x : V // Quotient.mk compSetoid x = c}) ∉ ScFun c hc) :=
    fun c hc => (hnoniso_cut c hc).choose_spec.choose_spec
  -- Helper: if x is not isolated, its component is NonIso, and every vertex in its component is non-isolated!
  have hcomp_iso_iff : ∀ x y : V, G.Reachable x y →
      (OMA.S_mo_458322.Isolated G x ↔ OMA.S_mo_458322.Isolated G y) := by
    intro x y hxy
    constructor
    · intro hx z hyz
      obtain ⟨p⟩ := hxy
      cases p with
      | nil => exact hx z hyz
      | cons hadj _ => exact hx _ hadj
    · intro hy z hxz
      obtain ⟨p⟩ := hxy.symm
      cases p with
      | nil => exact hy z hxz
      | cons hadj _ => exact hy _ hadj
  -- Glue S and f on all of V
  have hfc_eq : ∀ {c₁ c₂ : Comp} (_ : c₁ = c₂) (hc₁ : NonIso c₁) (hc₂ : NonIso c₂)
      (z : V) (hz₁ : Quotient.mk compSetoid z = c₁) (hz₂ : Quotient.mk compSetoid z = c₂),
      (fcFun c₁ hc₁ ⟨z, hz₁⟩).1 = (fcFun c₂ hc₂ ⟨z, hz₂⟩).1 := by
    rintro c₁ _ rfl _ _ _ _ _; rfl
  have hSc_iff : ∀ {c₁ c₂ : Comp} (_ : c₁ = c₂) (hc₁ : NonIso c₁) (hc₂ : NonIso c₂)
      (z : V) (hz₁ : Quotient.mk compSetoid z = c₁) (hz₂ : Quotient.mk compSetoid z = c₂),
      ((⟨z, hz₁⟩ : {w : V // Quotient.mk compSetoid w = c₁}) ∈ ScFun c₁ hc₁) ↔
      ((⟨z, hz₂⟩ : {w : V // Quotient.mk compSetoid w = c₂}) ∈ ScFun c₂ hc₂) := by
    rintro c₁ _ rfl _ _ _ _ _; exact Iff.rfl
  let fFun : V → V := fun x =>
    if hx : OMA.S_mo_458322.Isolated G x then (fI ⟨x, hx⟩).1
    else (fcFun (Quotient.mk compSetoid x) ⟨x, rfl, hx⟩ ⟨x, rfl⟩).1
  let S : Set V := {x : V |
    if hx : OMA.S_mo_458322.Isolated G x then (⟨x, hx⟩ : I) ∈ SI
    else (⟨x, rfl⟩ : {y : V // Quotient.mk compSetoid y = Quotient.mk compSetoid x}) ∈
      ScFun (Quotient.mk compSetoid x) ⟨x, rfl, hx⟩}
  have hf_niso : ∀ (x : V) (hx : ¬ OMA.S_mo_458322.Isolated G x),
      Quotient.mk compSetoid (fFun x) = Quotient.mk compSetoid x ∧
      ¬ OMA.S_mo_458322.Isolated G (fFun x) := by
    intro x hx
    have hcomp : Quotient.mk compSetoid (fFun x) = Quotient.mk compSetoid x := by
      dsimp only [fFun]
      rw [dif_neg hx]
      exact (fcFun (Quotient.mk compSetoid x) ⟨x, rfl, hx⟩ ⟨x, rfl⟩).2
    refine ⟨hcomp, ?_⟩
    have hreach : G.Reachable (fFun x) x := Quotient.exact hcomp
    exact fun hiso => hx ((hcomp_iso_iff (fFun x) x hreach).mp hiso)
  have hf_invol : Function.Involutive fFun := by
    intro x
    by_cases hx : OMA.S_mo_458322.Isolated G x
    · dsimp only [fFun]
      rw [dif_pos hx, dif_pos (fI ⟨x, hx⟩).2]
      exact congrArg Subtype.val (hinvI ⟨x, hx⟩)
    · obtain ⟨hcomp, hniso⟩ := hf_niso x hx
      let c := Quotient.mk compSetoid x
      have hc : NonIso c := ⟨x, rfl, hx⟩
      have h1 : fFun x = (fcFun c hc ⟨x, rfl⟩).1 := dif_neg hx
      have h2 : fFun (fFun x) = (fcFun c hc ⟨fFun x, hcomp⟩).1 := by
        calc fFun (fFun x)
            = (fcFun (Quotient.mk compSetoid (fFun x)) ⟨fFun x, rfl, hniso⟩ ⟨fFun x, rfl⟩).1 :=
              dif_neg hniso
          _ = (fcFun c hc ⟨fFun x, hcomp⟩).1 := hfc_eq hcomp ⟨fFun x, rfl, hniso⟩ hc (fFun x) rfl hcomp
      rw [h2]
      have hsub : (⟨fFun x, hcomp⟩ : {y : V // Quotient.mk compSetoid y = c}) =
          fcFun c hc ⟨x, rfl⟩ := Subtype.ext h1
      rw [hsub]
      exact congrArg Subtype.val ((hcutFun c hc).1.1 ⟨x, rfl⟩)
  let fEquiv : V ≃ V := hf_invol.toPerm
  let f : G ≃g G :=
    { toEquiv := fEquiv
      map_rel_iff' := by
        intro x y
        change G.Adj (fFun x) (fFun y) ↔ G.Adj x y
        constructor
        · intro hadj
          have hfx_niso : ¬ OMA.S_mo_458322.Isolated G (fFun x) := fun h => h (fFun y) hadj
          have hfy_niso : ¬ OMA.S_mo_458322.Isolated G (fFun y) := fun h => h (fFun x) hadj.symm
          have hx_niso : ¬ OMA.S_mo_458322.Isolated G x := by
            intro hx
            have : fFun x = (fI ⟨x, hx⟩).1 := dif_pos hx
            exact hfx_niso (this ▸ (fI ⟨x, hx⟩).2)
          have hy_niso : ¬ OMA.S_mo_458322.Isolated G y := by
            intro hy
            have : fFun y = (fI ⟨y, hy⟩).1 := dif_pos hy
            exact hfy_niso (this ▸ (fI ⟨y, hy⟩).2)
          obtain ⟨hcx, _⟩ := hf_niso x hx_niso
          obtain ⟨hcy, _⟩ := hf_niso y hy_niso
          have hcxy : Quotient.mk compSetoid x = Quotient.mk compSetoid y := by
            rw [← hcx, ← hcy, Quotient.eq]; exact hadj.reachable
          let c := Quotient.mk compSetoid x
          have hc : NonIso c := ⟨x, rfl, hx_niso⟩
          have hx_eq : fFun x = (fcFun c hc ⟨x, rfl⟩).1 := dif_neg hx_niso
          have hy_eq : fFun y = (fcFun c hc ⟨y, hcxy.symm⟩).1 := by
            calc fFun y
                = (fcFun (Quotient.mk compSetoid y) ⟨y, rfl, hy_niso⟩ ⟨y, rfl⟩).1 := dif_neg hy_niso
              _ = (fcFun c hc ⟨y, hcxy.symm⟩).1 := hfc_eq hcxy.symm ⟨y, rfl, hy_niso⟩ hc y rfl hcxy.symm
          have hadj_c : (G.induce {z | Quotient.mk compSetoid z = c}).Adj
              (fcFun c hc ⟨x, rfl⟩) (fcFun c hc ⟨y, hcxy.symm⟩) := by
            change G.Adj (fcFun c hc ⟨x, rfl⟩).1 (fcFun c hc ⟨y, hcxy.symm⟩).1
            rw [← hx_eq, ← hy_eq]; exact hadj
          exact (fcFun c hc).map_rel_iff.mp hadj_c
        · intro hadj
          have hx_niso : ¬ OMA.S_mo_458322.Isolated G x := fun h => h y hadj
          have hy_niso : ¬ OMA.S_mo_458322.Isolated G y := fun h => h x hadj.symm
          have hcxy : Quotient.mk compSetoid x = Quotient.mk compSetoid y :=
            Quotient.sound hadj.reachable
          let c := Quotient.mk compSetoid x
          have hc : NonIso c := ⟨x, rfl, hx_niso⟩
          have hx_eq : fFun x = (fcFun c hc ⟨x, rfl⟩).1 := dif_neg hx_niso
          have hy_eq : fFun y = (fcFun c hc ⟨y, hcxy.symm⟩).1 := by
            calc fFun y
                = (fcFun (Quotient.mk compSetoid y) ⟨y, rfl, hy_niso⟩ ⟨y, rfl⟩).1 := dif_neg hy_niso
              _ = (fcFun c hc ⟨y, hcxy.symm⟩).1 := hfc_eq hcxy.symm ⟨y, rfl, hy_niso⟩ hc y rfl hcxy.symm
          rw [hx_eq, hy_eq]
          exact (fcFun c hc).map_rel_iff.mpr hadj }
  have hmemS : ∀ z : V, z ∈ S ↔
      if hz : OMA.S_mo_458322.Isolated G z then (⟨z, hz⟩ : I) ∈ SI
      else (⟨z, rfl⟩ : {y : V // Quotient.mk compSetoid y = Quotient.mk compSetoid z}) ∈
        ScFun (Quotient.mk compSetoid z) ⟨z, rfl, hz⟩ := fun _ => Iff.rfl
  refine ⟨S, f, ?_, ?_, hf_invol, ?_, ?_⟩
  · -- u ∈ S
    rw [hmemS]
    by_cases hu : OMA.S_mo_458322.Isolated G u
    · rw [dif_pos hu]; exact huI hu
    · rw [dif_neg hu]; exact (hcutFun _ ⟨u, rfl, hu⟩).2.1 rfl
  · -- v ∉ S
    rw [hmemS]
    by_cases hv : OMA.S_mo_458322.Isolated G v
    · rw [dif_pos hv]; exact hvI hv
    · rw [dif_neg hv]; exact (hcutFun _ ⟨v, rfl, hv⟩).2.2 rfl
  · -- f x ∈ S ↔ x ∉ S
    intro x
    change fFun x ∈ S ↔ x ∉ S
    rw [hmemS, hmemS]
    by_cases hx : OMA.S_mo_458322.Isolated G x
    · have h1 : fFun x = (fI ⟨x, hx⟩).1 := dif_pos hx
      have h2 : OMA.S_mo_458322.Isolated G (fFun x) := h1 ▸ (fI ⟨x, hx⟩).2
      rw [dif_pos h2, dif_pos hx]
      have hsub : (⟨fFun x, h2⟩ : I) = fI ⟨x, hx⟩ := Subtype.ext h1
      rw [hsub]
      exact hswapI ⟨x, hx⟩
    · obtain ⟨hcomp, hniso⟩ := hf_niso x hx
      let c := Quotient.mk compSetoid x
      have hc : NonIso c := ⟨x, rfl, hx⟩
      have h1 : fFun x = (fcFun c hc ⟨x, rfl⟩).1 := dif_neg hx
      rw [dif_neg hniso, dif_neg hx]
      have hLHS : ((⟨fFun x, rfl⟩ : {y : V // Quotient.mk compSetoid y = Quotient.mk compSetoid (fFun x)}) ∈
            ScFun (Quotient.mk compSetoid (fFun x)) ⟨fFun x, rfl, hniso⟩) ↔
          (fcFun c hc ⟨x, rfl⟩ ∈ ScFun c hc) := by
        rw [hSc_iff hcomp ⟨fFun x, rfl, hniso⟩ hc (fFun x) rfl hcomp]
        have hsub : (⟨fFun x, hcomp⟩ : {y : V // Quotient.mk compSetoid y = c}) =
            fcFun c hc ⟨x, rfl⟩ := Subtype.ext h1
        rw [hsub]
      rw [hLHS]
      exact (hcutFun c hc).1.2.1 ⟨x, rfl⟩
  · -- Crossing edge condition
    intro x hx y hy hxy
    have hx_niso : ¬ OMA.S_mo_458322.Isolated G x := fun h => h y hxy
    have hy_niso : ¬ OMA.S_mo_458322.Isolated G y := fun h => h x hxy.symm
    have hcxy : Quotient.mk compSetoid x = Quotient.mk compSetoid y :=
      Quotient.sound hxy.reachable
    let c := Quotient.mk compSetoid x
    have hc : NonIso c := ⟨x, rfl, hx_niso⟩
    have hx_mem : (⟨x, rfl⟩ : {z : V // Quotient.mk compSetoid z = c}) ∈ ScFun c hc := by
      rw [hmemS, dif_neg hx_niso] at hx
      exact hx
    have hy_nmem : (⟨y, hcxy.symm⟩ : {z : V // Quotient.mk compSetoid z = c}) ∉ ScFun c hc := by
      rw [hmemS, dif_neg hy_niso] at hy
      intro hmem
      exact hy ((hSc_iff hcxy.symm ⟨y, rfl, hy_niso⟩ hc y rfl hcxy.symm).mpr hmem)
    have hcr := (hcutFun c hc).1.2.2 ⟨x, rfl⟩ hx_mem ⟨y, hcxy.symm⟩ hy_nmem hxy
    change fFun x = y
    dsimp only [fFun]
    rw [dif_neg hx_niso]
    exact congrArg Subtype.val hcr

end ComponentAssembly

end OMA.X_mo_458322

theorem OMA.solution : type_of% @OMA.S_mo_458322.main := by
  intro V _ G
  exact ⟨OMA.X_mo_458322.forward_dir G, fun ⟨hcox, hpar⟩ => OMA.X_mo_458322.backward_dir G hcox hpar⟩
