import OMAStatements.S_mo_357042
import Mathlib

/-!
Proof of `OMA.S_mo_357042.main` (2-dimensional irreducible complex representations
of `A ⋊ ℤ` and `A ⋊ ℤ/k`, from Will Sawin's comment on
https://mathoverflow.net/q/357042).
-/

namespace MO357042Aux

open OMA.S_mo_357042 Matrix

private lemma mat2_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma exists_sqrt_complex (z : ℂ) : ∃ s : ℂ, s ^ 2 = z := by
  have hd : (Polynomial.X ^ 2 - Polynomial.C z : Polynomial ℂ).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2) z]; norm_num
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨s, ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hs
  exact hs

/-- Construct `GL (Fin 2) ℂ` from two linearly independent vectors as columns. -/
private noncomputable def glOfCols (v₁ v₂ : Fin 2 → ℂ)
    (hdet : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) : GeneralLinearGroup (Fin 2) ℂ :=
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then v₁ i else v₂ i
  let Q : Matrix (Fin 2) (Fin 2) ℂ :=
    ![![v₂ 1 / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0), -v₂ 0 / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)],
      ![-v₁ 1 / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0), v₁ 0 / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)]]
  have hdet' : v₂ 1 * v₁ 0 - v₁ 1 * v₂ 0 ≠ 0 := fun h => hdet (by linear_combination h)
  ⟨P, Q,
    by ext i j; rw [mat2_mul]; fin_cases i <;> fin_cases j <;>
        (simp [P, Q, Matrix.of_apply, Matrix.one_apply]; field_simp [hdet, hdet']; ring),
    by ext i j; rw [mat2_mul]; fin_cases i <;> fin_cases j <;>
        (simp [P, Q, Matrix.of_apply, Matrix.one_apply]; field_simp [hdet, hdet']; ring)⟩

/-- Any non-scalar `2 × 2` complex matrix of finite positive order has distinct eigenvalues
    and is diagonalizable. -/
private lemma diag_of_finite_order (M : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (hn : 0 < n)
    (hpow : M ^ n = 1) (hns : ¬ ∃ c : ℂ, M = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ (B : GeneralLinearGroup (Fin 2) ℂ) (lam₁ lam₂ : ℂ),
      lam₁ ≠ lam₂ ∧ (B.1 * M * (B⁻¹).1) = diagonal ![lam₁, lam₂] := by
  -- Find an eigenvalue lam₁ directly without the bad branch above
  let tr := M 0 0 + M 1 1
  let d := M 0 0 * M 1 1 - M 0 1 * M 1 0
  obtain ⟨s, hs⟩ := exists_sqrt_complex (tr ^ 2 - 4 * d)
  let lam₁ := (tr + s) / 2
  let lam₂ := (tr - s) / 2
  have hsum : lam₁ + lam₂ = tr := by simp only [lam₁, lam₂]; ring
  have hprod : lam₁ * lam₂ = d := by
    have : 4 * (lam₁ * lam₂ - d) = 0 := by simp only [lam₁, lam₂, tr, d] at hs ⊢; linear_combination -hs
    linear_combination (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hdet1 : (M 0 0 - lam₁) * (M 1 1 - lam₁) - M 0 1 * M 1 0 = 0 := by
    simp only [tr, d] at hsum hprod ⊢; linear_combination lam₁ * hsum - hprod
  have hv1 : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M.mulVec v = lam₁ • v := by
    by_cases h01 : M 0 1 ≠ 0
    · refine ⟨![M 0 1, lam₁ - M 0 0], fun h => h01 (by simpa using congr_fun h 0), ?_⟩
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hdet1
    · push_neg at h01
      by_cases h10 : M 1 0 ≠ 0
      · refine ⟨![lam₁ - M 1 1, M 1 0], fun h => h10 (by simpa using congr_fun h 1), ?_⟩
        ext i; fin_cases i
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, Fin.zero_eta, Fin.mk_one,
            Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
          rw [h01] at hdet1; linear_combination -hdet1
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
            Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]; ring
      · push_neg at h10
        have hdiag : (M 0 0 - lam₁) * (M 1 1 - lam₁) = 0 := by simpa [h01] using hdet1
        rcases mul_eq_zero.mp hdiag with h00 | h11
        · refine ⟨![1, 0], fun h => one_ne_zero (α := ℂ) (by simpa using congr_fun h 0), ?_⟩
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h10,
            sub_eq_zero.mp h00]
        · refine ⟨![0, 1], fun h => one_ne_zero (α := ℂ) (by simpa using congr_fun h 1), ?_⟩
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h10,
            sub_eq_zero.mp h11]
  obtain ⟨v₁, hv1_ne, hv1_eig⟩ := hv1
  -- Extend v₁ to a basis (v₁, w)
  have hw_ex : ∃ w : Fin 2 → ℂ, v₁ 0 * w 1 - v₁ 1 * w 0 ≠ 0 := by
    by_cases h0 : v₁ 0 ≠ 0
    · exact ⟨![0, 1], by simpa using h0⟩
    · push_neg at h0
      have h1 : v₁ 1 ≠ 0 := fun h1 => hv1_ne (by ext i; fin_cases i <;> assumption)
      exact ⟨![1, 0], by simpa [h0] using h1⟩
  obtain ⟨w, hdw⟩ := hw_ex
  let P := glOfCols v₁ w hdw
  let U : Matrix (Fin 2) (Fin 2) ℂ := (P⁻¹).1 * M * P.1
  have hU_col0 : U 0 0 = lam₁ ∧ U 1 0 = 0 := by
    have hP0 : P.1.mulVec ![1, 0] = v₁ := by
      ext i; fin_cases i <;> simp [P, glOfCols, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hU0 : U.mulVec ![1, 0] = lam₁ • ![1, 0] := by
      change ((P⁻¹).1 * M * P.1).mulVec ![1, 0] = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP0, hv1_eig, Matrix.mulVec_smul, ← hP0,
        Matrix.mulVec_mulVec]
      have hinv : (P⁻¹).1 * P.1 = 1 := by exact_mod_cast Units.inv_mul P
      rw [hinv, Matrix.one_mulVec]
    constructor
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hU0 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hU0 1
  have hUpow : U ^ n = 1 := by
    have : ∀ m : ℕ, U ^ m = (P⁻¹).1 * M ^ m * P.1 := by
      intro m; induction m with
      | zero =>
        simp only [pow_zero, mul_one]
        exact_mod_cast (Units.inv_mul P).symm
      | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        have hmul : P.1 * (P⁻¹).1 = 1 := by exact_mod_cast Units.mul_inv P
        calc (P⁻¹).1 * M ^ m * P.1 * ((P⁻¹).1 * M * P.1)
            = (P⁻¹).1 * M ^ m * (P.1 * (P⁻¹).1) * M * P.1 := by simp only [Matrix.mul_assoc]
          _ = (P⁻¹).1 * (M ^ m * M) * P.1 := by rw [hmul, mul_one]; simp only [Matrix.mul_assoc]
    rw [this n, hpow, mul_one]
    exact_mod_cast Units.inv_mul P
  have hU_ne : U 0 0 ≠ U 1 1 := by
    intro heq
    let Tm : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun m => ![![lam₁ ^ m, (m : ℂ) * lam₁ ^ (m - 1) * U 0 1], ![0, lam₁ ^ m]]
    have hUT : ∀ m : ℕ, U ^ m = Tm m := by
      intro m; induction m with
      | zero =>
        ext i j; fin_cases i <;> fin_cases j <;> simp [Tm]
      | succ m ih =>
        rw [pow_succ, ih]
        cases m with
        | zero =>
          ext i j; rw [mat2_mul (Tm 0) U i j]
          fin_cases i <;> fin_cases j <;> simp [Tm, hU_col0.1, hU_col0.2, ← heq]
        | succ m =>
          ext i j; rw [mat2_mul (Tm (m + 1)) U i j]
          fin_cases i <;> fin_cases j <;>
            (simp [Tm, hU_col0.1, hU_col0.2, ← heq, pow_succ]; try ring)
    have h1 := hUT n; rw [hUpow] at h1
    have hlam_pow : lam₁ ^ n = 1 := by
      simpa [Tm] using (congrFun (congrFun h1 0) 0).symm
    have hlam_ne : lam₁ ≠ 0 := fun h0 => by
      rw [h0, zero_pow hn.ne'] at hlam_pow; exact zero_ne_one hlam_pow
    have h01_eq : (n : ℂ) * lam₁ ^ (n - 1) * U 0 1 = 0 := by
      simpa [Tm] using (congrFun (congrFun h1 0) 1).symm
    have hU01 : U 0 1 = 0 :=
      (mul_eq_zero.mp h01_eq).resolve_left (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hlam_ne))
    have hU_sc : U = lam₁ • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hU_col0.1, hU_col0.2, hU01, ← heq]
    apply hns; refine ⟨lam₁, ?_⟩
    have hm1 : P.1 * (P⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel P)
    calc M = (P.1 * (P⁻¹).1) * M * (P.1 * (P⁻¹).1) := by rw [hm1, one_mul, mul_one]
      _ = P.1 * U * (P⁻¹).1 := by change _ = P.1 * ((P⁻¹).1 * M * P.1) * (P⁻¹).1; simp only [Matrix.mul_assoc]
      _ = P.1 * (lam₁ • 1) * (P⁻¹).1 := by rw [hU_sc]
      _ = lam₁ • (P.1 * (P⁻¹).1) := by simp
      _ = lam₁ • 1 := by rw [hm1]
  -- Diagonalize upper-triangular U using R = ![![1, U 0 1 / (U 1 1 - U 0 0)], ![0, 1]]
  let α : ℂ := U 0 1 / (U 1 1 - U 0 0)
  have hden : U 1 1 - U 0 0 ≠ 0 := sub_ne_zero.mpr hU_ne.symm
  let Rm : Matrix (Fin 2) (Fin 2) ℂ := ![![1, α], ![0, 1]]
  let Ri : Matrix (Fin 2) (Fin 2) ℂ := ![![1, -α], ![0, 1]]
  let R : GeneralLinearGroup (Fin 2) ℂ :=
    ⟨Rm, Ri,
      by ext i j; rw [mat2_mul Rm Ri]; fin_cases i <;> fin_cases j <;> simp [Rm, Ri, Matrix.one_apply],
      by ext i j; rw [mat2_mul Ri Rm]; fin_cases i <;> fin_cases j <;> simp [Rm, Ri, Matrix.one_apply]⟩
  have hRval : R.1 = Rm := rfl
  have hRinv : (R⁻¹).1 = Ri := rfl
  refine ⟨R⁻¹ * P⁻¹, U 0 0, U 1 1, hU_ne, ?_⟩
  have hinv_eq : ((R⁻¹ * P⁻¹)⁻¹).1 = P.1 * R.1 := by
    have : (R⁻¹ * P⁻¹)⁻¹ = P * R := by group
    rw [this]; rfl
  rw [hinv_eq]
  change (R⁻¹).1 * (P⁻¹).1 * M * (P.1 * R.1) = _
  rw [show (R⁻¹).1 * (P⁻¹).1 * M * (P.1 * R.1) = (R⁻¹).1 * U * R.1 by
    simp only [U, Matrix.mul_assoc]]
  ext i j; rw [hRval, hRinv, mat2_mul (Ri * U) Rm, mat2_mul Ri U, mat2_mul Ri U]
  fin_cases i <;> fin_cases j <;>
    (simp [Rm, Ri, α, hU_col0.2, diagonal]; try (field_simp [hden]; ring))

/-- Core lemma: given a finite abelian group `A`, an integer `m ≥ 2`, a group `G`,
    an embedding `ι : A →* G`, an element `f : G` with `f * ι a * f⁻¹ = ι (a ^ m)`,
    and a faithful-on-`A` irreducible 2D complex representation `ρ` of `G`:
    `ρ ∘ ι` diagonalizes into two distinct characters `χ₁ ≠ χ₂` swapped by `m`-th power,
    `IsCyclic A`, `|A| ∣ m^2 - 1`, `¬ (|A| ∣ m - 1)`, and `m` is coprime to `|A|`. -/
private lemma core_irrep2 {A G : Type*} [CommGroup A] [Fintype A] [Group G]
    (m : ℕ) (hm : 2 ≤ m)
    (ι : A →* G) (f : G) (hconj : ∀ a : A, f * ι a * f⁻¹ = ι (a ^ m))
    (ρ : G →* GeneralLinearGroup (Fin 2) ℂ)
    (hirr : IsIrrep2 ρ)
    (hgen : ∀ g : G, ∃ (a : A) (n : ℤ), g = ι a * f ^ n)
    (hfaith : ∀ a : A, ρ (ι a) = 1 → a = 1) :
    (∃ (B : GeneralLinearGroup (Fin 2) ℂ) (χ₁ χ₂ : A →* ℂˣ),
      χ₁ ≠ χ₂ ∧
      (∀ a : A, χ₂ a = χ₁ a ^ m ∧ χ₁ a = χ₂ a ^ m) ∧
      (∀ a : A, (B * ρ (ι a) * B⁻¹).1 = diagonal ![(χ₁ a : ℂ), (χ₂ a : ℂ)])) ∧
    IsCyclic A ∧
    Fintype.card A ∣ m ^ 2 - 1 ∧
    ¬ (Fintype.card A ∣ m - 1) ∧
    (∃ a₀ : A, a₀ ^ (m ^ 2) = a₀ ∧ a₀ ^ m ≠ a₀) := by
  -- First, not all ρ (ι a) can be scalar matrices (else ρ f has an eigenvector fixed by all of G)
  have hex_ns : ∃ a₀ : A, ¬ ∃ c : ℂ, (ρ (ι a₀)).1 = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    by_contra hall; push_neg at hall
    -- Find eigenvector of ρ f
    let M := (ρ f).1
    let tr := M 0 0 + M 1 1
    let d := M 0 0 * M 1 1 - M 0 1 * M 1 0
    obtain ⟨s, hs⟩ := exists_sqrt_complex (tr ^ 2 - 4 * d)
    let lam := (tr + s) / 2
    have hdet : (M 0 0 - lam) * (M 1 1 - lam) - M 0 1 * M 1 0 = 0 := by
      have : 4 * ((M 0 0 - lam) * (M 1 1 - lam) - M 0 1 * M 1 0) = 0 := by
        simp only [lam, tr, d] at hs ⊢; linear_combination hs
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hv : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M.mulVec v = lam • v := by
      by_cases h01 : M 0 1 ≠ 0
      · refine ⟨![M 0 1, lam - M 0 0], fun h => h01 (by simpa using congr_fun h 0), ?_⟩
        ext i; fin_cases i
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
            Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]; ring
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
            Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
          linear_combination -hdet
      · push_neg at h01
        by_cases h10 : M 1 0 ≠ 0
        · refine ⟨![lam - M 1 1, M 1 0], fun h => h10 (by simpa using congr_fun h 1), ?_⟩
          ext i; fin_cases i
          · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, Fin.zero_eta, Fin.mk_one,
              Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
            rw [h01] at hdet; linear_combination -hdet
          · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
              Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]; ring
        · push_neg at h10
          have hdiag_eq : (M 0 0 - lam) * (M 1 1 - lam) = 0 := by
            rw [h01, zero_mul, sub_zero] at hdet; exact hdet
          rcases mul_eq_zero.mp hdiag_eq with h00 | h11
          · refine ⟨![1, 0], fun h => one_ne_zero (α := ℂ) (by simpa using congr_fun h 0), ?_⟩
            ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h10,
              sub_eq_zero.mp h00]
          · refine ⟨![0, 1], fun h => one_ne_zero (α := ℂ) (by simpa using congr_fun h 1), ?_⟩
            ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h10,
              sub_eq_zero.mp h11]
    obtain ⟨v, hv_ne, hv_eig⟩ := hv
    have hfinv_eig : ∀ n : ℤ, ∃ c : ℂ, ((ρ f) ^ n).1.mulVec v = c • v := by
      have hlam_ne : lam ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hv_eig
        apply hv_ne
        have : ((ρ f)⁻¹).1.mulVec (M.mulVec v) = 0 := by rw [hv_eig, Matrix.mulVec_zero]
        rw [Matrix.mulVec_mulVec] at this
        have hinv : ((ρ f)⁻¹).1 * M = 1 := congrArg Units.val (inv_mul_cancel (ρ f))
        rw [hinv, Matrix.one_mulVec] at this; exact this
      intro n; refine ⟨lam ^ n, ?_⟩
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [_root_.zpow_add_one, Units.val_mul, ← Matrix.mulVec_mulVec,
          show (ρ f).1.mulVec v = lam • v from hv_eig, Matrix.mulVec_smul, ih, smul_smul,
          zpow_add_one₀ hlam_ne]
        congr 1; ring
      | pred k ih =>
        rw [_root_.zpow_sub_one, Units.val_mul, ← Matrix.mulVec_mulVec]
        have hinv_v : ((ρ f)⁻¹).1.mulVec v = lam⁻¹ • v := by
          have := congrArg (((ρ f)⁻¹).1.mulVec) hv_eig
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at this
          have hinv : ((ρ f)⁻¹).1 * M = 1 := congrArg Units.val (inv_mul_cancel (ρ f))
          rw [hinv, Matrix.one_mulVec] at this
          have := congrArg (lam⁻¹ • ·) this
          rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul] at this
          exact this.symm
        have hcomm : ((ρ f) ^ (-(k : ℤ))).1.mulVec (((ρ f)⁻¹).1.mulVec v) =
            ((ρ f)⁻¹).1.mulVec (((ρ f) ^ (-(k : ℤ))).1.mulVec v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          congr 1
          have : (ρ f) ^ (-(k : ℤ)) * (ρ f)⁻¹ = (ρ f)⁻¹ * (ρ f) ^ (-(k : ℤ)) := by
            rw [← _root_.zpow_neg_one, ← _root_.zpow_add, ← _root_.zpow_add, add_comm]
          exact congrArg Units.val this
        rw [hcomm, ih, Matrix.mulVec_smul, hinv_v, smul_smul, zpow_sub_one₀ hlam_ne]
    refine hirr v hv_ne fun g => ?_
    obtain ⟨a, n, rfl⟩ := hgen g
    obtain ⟨ca, hca⟩ := hall a
    obtain ⟨cn, hcn⟩ := hfinv_eig n
    refine ⟨ca * cn, ?_⟩
    rw [map_mul, map_zpow, Units.val_mul, ← Matrix.mulVec_mulVec, hcn, Matrix.mulVec_smul,
      hca, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, mul_comm]
  obtain ⟨a₀, ha₀_ns⟩ := hex_ns
  have ha₀_pow : (ρ (ι a₀)).1 ^ Fintype.card A = 1 := by
    have : (ρ (ι a₀)) ^ Fintype.card A = 1 := by
      rw [← map_pow, ← map_pow, pow_card_eq_one, map_one, map_one]
    exact congrArg Units.val this
  obtain ⟨B, lam₁, lam₂, hlam_ne, hB_a0⟩ :=
    diag_of_finite_order (ρ (ι a₀)).1 (Fintype.card A) Fintype.card_pos ha₀_pow ha₀_ns
  -- Every B * ρ (ι a) * B⁻¹ commutes with diagonal ![lam₁, lam₂], hence is diagonal!
  have hdiag : ∀ a : A,
      (B * ρ (ι a) * B⁻¹).1 0 1 = 0 ∧ (B * ρ (ι a) * B⁻¹).1 1 0 = 0 := by
    intro a
    have hcomm : (B * ρ (ι a) * B⁻¹).1 * diagonal ![lam₁, lam₂] =
        diagonal ![lam₁, lam₂] * (B * ρ (ι a) * B⁻¹).1 := by
      rw [← hB_a0]
      have : (B * ρ (ι a) * B⁻¹) * (B * ρ (ι a₀) * B⁻¹) =
          (B * ρ (ι a₀) * B⁻¹) * (B * ρ (ι a) * B⁻¹) := by
        have h1 : ι a * ι a₀ = ι a₀ * ι a := by rw [← map_mul, ← map_mul, mul_comm]
        calc (B * ρ (ι a) * B⁻¹) * (B * ρ (ι a₀) * B⁻¹)
            = B * ρ (ι a * ι a₀) * B⁻¹ := by rw [map_mul]; group
          _ = B * ρ (ι a₀ * ι a) * B⁻¹ := by rw [h1]
          _ = _ := by rw [map_mul]; group
      exact congrArg Units.val this
    have e01 := congrFun (congrFun hcomm 0) 1
    have e10 := congrFun (congrFun hcomm 1) 0
    rw [mat2_mul, mat2_mul] at e01 e10
    simp only [diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add] at e01 e10
    constructor
    · exact (mul_eq_zero.mp (show (lam₂ - lam₁) * (B * ρ (ι a) * B⁻¹).1 0 1 = 0 by
        linear_combination e01)).resolve_left (sub_ne_zero.mpr hlam_ne.symm)
    · exact (mul_eq_zero.mp (show (lam₁ - lam₂) * (B * ρ (ι a) * B⁻¹).1 1 0 = 0 by
        linear_combination e10)).resolve_left (sub_ne_zero.mpr hlam_ne)
  have hd00_ne : ∀ a : A, (B * ρ (ι a) * B⁻¹).1 0 0 ≠ 0 := by
    intro a h0
    have hmul : (B * ρ (ι a) * B⁻¹).1 * (B * ρ (ι a⁻¹) * B⁻¹).1 = 1 := by
      have : (B * ρ (ι a) * B⁻¹) * (B * ρ (ι a⁻¹) * B⁻¹) = 1 := by
        rw [map_inv, map_inv]; group
      exact congrArg Units.val this
    have e00 := congrFun (congrFun hmul 0) 0
    rw [mat2_mul, (hdiag a).1, h0, zero_mul, zero_mul, add_zero, Matrix.one_apply_eq] at e00
    exact zero_ne_one e00
  have hd11_ne : ∀ a : A, (B * ρ (ι a) * B⁻¹).1 1 1 ≠ 0 := by
    intro a h0
    have hmul : (B * ρ (ι a) * B⁻¹).1 * (B * ρ (ι a⁻¹) * B⁻¹).1 = 1 := by
      have : (B * ρ (ι a) * B⁻¹) * (B * ρ (ι a⁻¹) * B⁻¹) = 1 := by
        rw [map_inv, map_inv]; group
      exact congrArg Units.val this
    have e11 := congrFun (congrFun hmul 1) 1
    rw [mat2_mul, (hdiag a).2, h0, zero_mul, zero_mul, add_zero, Matrix.one_apply_eq] at e11
    exact zero_ne_one e11
  let χ₁ : A →* ℂˣ :=
    { toFun := fun a => Units.mk0 ((B * ρ (ι a) * B⁻¹).1 0 0) (hd00_ne a)
      map_one' := by ext; simp
      map_mul' := fun a b => by
        apply Units.ext
        have hmul : (B * ρ (ι (a * b)) * B⁻¹).1 = (B * ρ (ι a) * B⁻¹).1 * (B * ρ (ι b) * B⁻¹).1 := by
          have : B * ρ (ι (a * b)) * B⁻¹ = (B * ρ (ι a) * B⁻¹) * (B * ρ (ι b) * B⁻¹) := by
            rw [map_mul, map_mul]; group
          exact congrArg Units.val this
        change (B * ρ (ι (a * b)) * B⁻¹).1 0 0 =
          (B * ρ (ι a) * B⁻¹).1 0 0 * (B * ρ (ι b) * B⁻¹).1 0 0
        rw [hmul, mat2_mul, (hdiag a).1, zero_mul, add_zero] }
  let χ₂ : A →* ℂˣ :=
    { toFun := fun a => Units.mk0 ((B * ρ (ι a) * B⁻¹).1 1 1) (hd11_ne a)
      map_one' := by ext; simp
      map_mul' := fun a b => by
        apply Units.ext
        have hmul : (B * ρ (ι (a * b)) * B⁻¹).1 = (B * ρ (ι a) * B⁻¹).1 * (B * ρ (ι b) * B⁻¹).1 := by
          have : B * ρ (ι (a * b)) * B⁻¹ = (B * ρ (ι a) * B⁻¹) * (B * ρ (ι b) * B⁻¹) := by
            rw [map_mul, map_mul]; group
          exact congrArg Units.val this
        change (B * ρ (ι (a * b)) * B⁻¹).1 1 1 =
          (B * ρ (ι a) * B⁻¹).1 1 1 * (B * ρ (ι b) * B⁻¹).1 1 1
        rw [hmul, mat2_mul, (hdiag a).2, zero_mul, zero_add] }
  have hB_diag : ∀ a : A, (B * ρ (ι a) * B⁻¹).1 = diagonal ![(χ₁ a : ℂ), (χ₂ a : ℂ)] := by
    intro a; ext i j; fin_cases i <;> fin_cases j <;>
      simp [χ₁, χ₂, diagonal, (hdiag a).1, (hdiag a).2]
  have hχ_ne : χ₁ ≠ χ₂ := by
    intro heq
    have h0 := congrFun (congrFun ((hB_diag a₀).symm.trans hB_a0) 0) 0
    have h1 := congrFun (congrFun ((hB_diag a₀).symm.trans hB_a0) 1) 1
    simp [diagonal] at h0 h1
    exact hlam_ne (by rw [← h0, ← h1, heq])
  -- Conjugation by S = B * ρ f * B⁻¹ forces s01 ≠ 0 and s10 ≠ 0 (by irreducibility!)
  let S : GeneralLinearGroup (Fin 2) ℂ := B * ρ f * B⁻¹
  have hS_conj : ∀ a : A,
      S.1 * diagonal ![(χ₁ a : ℂ), (χ₂ a : ℂ)] =
      diagonal ![(χ₁ a ^ m : ℂ), (χ₂ a ^ m : ℂ)] * S.1 := by
    intro a
    have h1 := hconj a
    have h2 : S * (B * ρ (ι a) * B⁻¹) = (B * ρ (ι (a ^ m)) * B⁻¹) * S := by
      have : f * ι a = ι (a ^ m) * f := by rw [← h1]; group
      calc S * (B * ρ (ι a) * B⁻¹)
          = B * ρ (f * ι a) * B⁻¹ := by simp only [S, map_mul]; group
        _ = B * ρ (ι (a ^ m) * f) * B⁻¹ := by rw [this]
        _ = _ := by simp only [S, map_mul]; group
    have h3 : S.1 * (B * ρ (ι a) * B⁻¹).1 = (B * ρ (ι (a ^ m)) * B⁻¹).1 * S.1 :=
      congrArg Units.val h2
    rw [hB_diag a, hB_diag (a ^ m)] at h3
    simpa only [map_pow, Units.val_pow_eq_pow_val] using h3
  have hnot_eig : ∀ (e : Fin 2 → ℂ), e ≠ 0 →
      (∀ a : A, ∃ c : ℂ, (B * ρ (ι a) * B⁻¹).1.mulVec e = c • e) →
      ¬ (∃ c : ℂ, S.1.mulVec e = c • e) := by
    intro e he hAe ⟨cs, hcs⟩
    let v := (B⁻¹).1.mulVec e
    have hv_ne : v ≠ 0 := fun h0 => he (by
      have := congrArg (B.1.mulVec) h0
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
      have hmul : B.1 * (B⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel B)
      rw [hmul, Matrix.one_mulVec] at this; exact this)
    have hconj_eig : ∀ (M : GeneralLinearGroup (Fin 2) ℂ) (c : ℂ),
        (B * M * B⁻¹).1.mulVec e = c • e → M.1.mulVec v = c • v := by
      intro M c hc
      have h1 := congrArg ((B⁻¹).1.mulVec) hc
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h1
      have hLHS : (B⁻¹).1 * (B * M * B⁻¹).1 = M.1 * (B⁻¹).1 :=
        congrArg Units.val (show B⁻¹ * (B * M * B⁻¹) = M * B⁻¹ by group)
      rw [hLHS, ← Matrix.mulVec_mulVec] at h1
      exact h1
    have hfv : (ρ f).1.mulVec v = cs • v := hconj_eig (ρ f) cs hcs
    have hcs_ne : cs ≠ 0 := fun h0 => hv_ne (by
      rw [h0, zero_smul] at hfv
      have := congrArg (((ρ f)⁻¹).1.mulVec) hfv
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
      have hinv : ((ρ f)⁻¹).1 * (ρ f).1 = 1 := congrArg Units.val (inv_mul_cancel (ρ f))
      rw [hinv, Matrix.one_mulVec] at this; exact this)
    have hfnv : ∀ n : ℤ, ((ρ f) ^ n).1.mulVec v = cs ^ n • v := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [_root_.zpow_add_one, Units.val_mul, ← Matrix.mulVec_mulVec, hfv, Matrix.mulVec_smul,
          ih, smul_smul, zpow_add_one₀ hcs_ne]
        congr 1; ring
      | pred k ih =>
        have hinv_v : ((ρ f)⁻¹).1.mulVec v = cs⁻¹ • v := by
          have := congrArg (((ρ f)⁻¹).1.mulVec) hfv
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at this
          have hinv : ((ρ f)⁻¹).1 * (ρ f).1 = 1 := congrArg Units.val (inv_mul_cancel (ρ f))
          rw [hinv, Matrix.one_mulVec] at this
          have := congrArg (cs⁻¹ • ·) this
          rw [smul_smul, inv_mul_cancel₀ hcs_ne, one_smul] at this
          exact this.symm
        have hcomm : ((ρ f) ^ (-(k : ℤ)) * (ρ f)⁻¹).1 =
            ((ρ f)⁻¹).1 * ((ρ f) ^ (-(k : ℤ))).1 := by
          have : (ρ f) ^ (-(k : ℤ)) * (ρ f)⁻¹ = (ρ f)⁻¹ * (ρ f) ^ (-(k : ℤ)) := by
            rw [← _root_.zpow_neg_one, ← _root_.zpow_add, ← _root_.zpow_add, add_comm]
          exact congrArg Units.val this
        rw [_root_.zpow_sub_one, hcomm, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hinv_v,
          smul_smul, zpow_sub_one₀ hcs_ne]
    refine hirr v hv_ne fun g => ?_
    obtain ⟨a, n, rfl⟩ := hgen g
    obtain ⟨ca, hca⟩ := hAe a
    have hav : (ρ (ι a)).1.mulVec v = ca • v := hconj_eig (ρ (ι a)) ca hca
    refine ⟨ca * cs ^ n, ?_⟩
    rw [map_mul, map_zpow, Units.val_mul, ← Matrix.mulVec_mulVec, hfnv n, Matrix.mulVec_smul,
      hav, smul_smul, mul_comm]
  have hS10_ne : S.1 1 0 ≠ 0 := by
    intro h0
    refine hnot_eig ![1, 0] (fun h => one_ne_zero (α := ℂ) (by simpa using congr_fun h 0))
      (fun a => ⟨χ₁ a, by ext i; fin_cases i <;> simp [hB_diag a, diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩)
      ⟨S.1 0 0, by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]⟩
  have hS01_ne : S.1 0 1 ≠ 0 := by
    intro h0
    refine hnot_eig ![0, 1] (fun h => one_ne_zero (α := ℂ) (by simpa using congr_fun h 1))
      (fun a => ⟨χ₂ a, by ext i; fin_cases i <;> simp [hB_diag a, diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩)
      ⟨S.1 1 1, by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]⟩
  have hswap_χ : ∀ a : A, χ₂ a = χ₁ a ^ m ∧ χ₁ a = χ₂ a ^ m := by
    intro a
    have e01 := congrFun (congrFun (hS_conj a) 0) 1
    have e10 := congrFun (congrFun (hS_conj a) 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, diagonal] at e01 e10
    constructor
    · exact Units.ext (mul_right_cancel₀ hS01_ne (by simpa [mul_comm] using e01))
    · exact Units.ext (mul_right_cancel₀ hS10_ne (by simpa [mul_comm] using e10))
  have hχ1_inj : Function.Injective χ₁ := by
    rw [injective_iff_map_eq_one]
    intro a ha
    have h2 : χ₂ a = 1 := by rw [(hswap_χ a).1, ha, one_pow]
    have hB1 : B * ρ (ι a) * B⁻¹ = 1 := by
      apply Units.ext; rw [hB_diag a, ha, h2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal]
    have hρ1 : ρ (ι a) = 1 := by
      calc ρ (ι a) = B⁻¹ * (B * ρ (ι a) * B⁻¹) * B := by group
        _ = 1 := by rw [hB1]; group
    exact hfaith a hρ1
  have hcyc : IsCyclic A :=
    isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp χ₁) (Units.val_injective.comp hχ1_inj)
  have hpow_m2 : ∀ a : A, a ^ (m ^ 2) = a := by
    intro a; apply hχ1_inj
    have h1 := (hswap_χ a).1
    have h2 := (hswap_χ a).2
    rw [map_pow, show m ^ 2 = m * m by ring, pow_mul, ← h1, ← h2]
  have hdvd : Fintype.card A ∣ m ^ 2 - 1 := by
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hord : orderOf g = Fintype.card A := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
    rw [← hord]
    refine orderOf_dvd_of_pow_eq_one ?_
    have hge1 : 1 ≤ m ^ 2 := by nlinarith
    have := hpow_m2 g
    have : g ^ (m ^ 2 - 1) * g = 1 * g := by
      rw [← pow_succ, Nat.sub_add_cancel hge1, this, one_mul]
    exact mul_right_cancel this
  have hndvd : ¬ (Fintype.card A ∣ m - 1) := by
    intro hd
    apply hχ_ne; ext a
    have hpow1 : a ^ (m - 1) = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one]
      exact (orderOf_dvd_card).trans hd
    have hpm : a ^ m = a := by
      have : a ^ (m - 1) * a = 1 * a := by rw [hpow1]
      rwa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m), one_mul] at this
    rw [(hswap_χ a).1, ← map_pow, hpm]
  have hex_a0 : ∃ a : A, a ^ (m ^ 2) = a ∧ a ^ m ≠ a := by
    by_contra hall; push_neg at hall
    apply hχ_ne; ext a
    rw [(hswap_χ a).1, ← map_pow, hall a (hpow_m2 a)]
  exact ⟨⟨B, χ₁, χ₂, hχ_ne, hswap_χ, hB_diag⟩, hcyc, hdvd, hndvd, hex_a0⟩

private lemma main_proof : type_of% @OMA.S_mo_357042.main := by
  intro p k hp hk
  have hp2 : 2 ≤ p := hp.two_le
  have hpk2 : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  refine ⟨?_, ?_, ?_⟩
  -- Part 1: A ⋊ ℤ with f acting by a ↦ a^(p^k)
  · intro A _ _ φ hφ ρ hirr hfaith
    have hgen : ∀ g : SemidirectProduct A (Multiplicative ℤ) φ,
        ∃ (a : A) (n : ℤ), g = SemidirectProduct.inl a * (SemidirectProduct.inr (Multiplicative.ofAdd 1)) ^ n := by
      intro g
      refine ⟨g.left, Multiplicative.toAdd g.right, ?_⟩
      ext
      · simp [← map_zpow, SemidirectProduct.mul_left]
      · simp [← map_zpow, SemidirectProduct.mul_right]
    have hconj : ∀ a : A,
        SemidirectProduct.inr (N := A) (φ := φ) (Multiplicative.ofAdd (1 : ℤ)) *
          SemidirectProduct.inl a *
          (SemidirectProduct.inr (N := A) (φ := φ) (Multiplicative.ofAdd (1 : ℤ)))⁻¹ =
        SemidirectProduct.inl (a ^ (p ^ k)) := by
      intro a
      ext
      · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
          SemidirectProduct.mul_right, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
          SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one, MulAut.one_apply,
          mul_one, one_mul, inv_one, hφ a]
      · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
          SemidirectProduct.right_inl, SemidirectProduct.right_inr, mul_one, mul_inv_cancel]
    obtain ⟨hdiag, hcyc, hdvd, hndvd, _⟩ :=
      core_irrep2 (p ^ k) hpk2 SemidirectProduct.inl
        (SemidirectProduct.inr (N := A) (φ := φ) (Multiplicative.ofAdd (1 : ℤ))) hconj ρ hirr hgen hfaith
    have hdvd' : Fintype.card A ∣ p ^ (2 * k) - 1 := by
      rwa [show (p ^ k) ^ 2 = p ^ (2 * k) by rw [← pow_mul, mul_comm]] at hdvd
    have hcop : Nat.Coprime p (Fintype.card A) := by
      refine hp.coprime_iff_not_dvd.mpr fun hpa => ?_
      have h1 : p ∣ p ^ (2 * k) - 1 := hpa.trans hdvd'
      have h2 : p ∣ p ^ (2 * k) := dvd_pow_self p (by omega)
      have hge1 : 1 ≤ p ^ (2 * k) := Nat.one_le_pow _ _ hp.pos
      have h3 : p ∣ 1 := by
        have := Nat.dvd_sub h2 h1
        rwa [Nat.sub_sub_self hge1] at this
      exact hp.not_dvd_one h3
    exact ⟨hdiag, hcyc, hdvd', hndvd, hcop⟩
  -- Part 2: A ⋊ ℤ/k with f acting by a ↦ a^p
  · intro A _ _ ψ hψ ρ hirr hfaith
    have hgen : ∀ g : SemidirectProduct A (Multiplicative (ZMod k)) ψ,
        ∃ (a : A) (n : ℤ), g = SemidirectProduct.inl a *
          (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k))) ^ n := by
      intro g
      haveI : NeZero k := ⟨hk.ne'⟩
      refine ⟨g.left, (Multiplicative.toAdd g.right).val, ?_⟩
      ext
      · simp [← map_zpow, SemidirectProduct.mul_left]
      · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul, zpow_natCast,
          ← map_pow, SemidirectProduct.right_inr]
        apply Multiplicative.toAdd.injective
        simp [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
    have hconj : ∀ a : A,
        SemidirectProduct.inr (N := A) (φ := ψ) (Multiplicative.ofAdd (1 : ZMod k)) *
          SemidirectProduct.inl a *
          (SemidirectProduct.inr (N := A) (φ := ψ) (Multiplicative.ofAdd (1 : ZMod k)))⁻¹ =
        SemidirectProduct.inl (a ^ p) := by
      intro a
      ext
      · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
          SemidirectProduct.mul_right, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
          SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one, MulAut.one_apply,
          mul_one, one_mul, inv_one, hψ a]
      · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
          SemidirectProduct.right_inl, SemidirectProduct.right_inr, mul_one, mul_inv_cancel]
    obtain ⟨_, hcyc, hdvd, hndvd, a₀, ha0_m2, ha0_m⟩ :=
      core_irrep2 p hp2 SemidirectProduct.inl
        (SemidirectProduct.inr (N := A) (φ := ψ) (Multiplicative.ofAdd (1 : ZMod k))) hconj ρ hirr hgen hfaith
    have hpow_k : a₀ ^ (p ^ k) = a₀ := by
      have h1 : (Multiplicative.ofAdd (1 : ZMod k)) ^ k = 1 := by
        apply Multiplicative.toAdd.injective; simp [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self]
      have hact : ∀ j : ℕ, (ψ (Multiplicative.ofAdd (1 : ZMod k)) ^ j) a₀ = a₀ ^ (p ^ j) := by
        intro j; induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', MulAut.mul_apply, ih, map_pow, hψ a₀, ← pow_mul, pow_succ']
      have := hact k
      rw [← map_pow, h1, map_one, MulAut.one_apply] at this
      exact this.symm
    have heven : Even k := by
      have hstep : ∀ j : ℕ, a₀ ^ (p ^ j) = if Even j then a₀ else a₀ ^ p := by
        intro j; induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ, pow_mul, ih]
          by_cases hj : Even j
          · simp [hj, Nat.even_add_one]
          · simp [hj, Nat.even_add_one, ← pow_mul, ← pow_two, ha0_m2]
      by_contra hodd
      have := hstep k
      rw [if_neg hodd, hpow_k] at this
      exact ha0_m this.symm
    have hdvd_2k : Fintype.card A ∣ p ^ (2 * k) - 1 := by
      refine hdvd.trans ?_
      have hpos : 0 < k := hk
      have hpow_dvd : p ^ 2 - 1 ∣ (p ^ 2) ^ k - 1 := by
        have haux : ∀ m : ℕ, p ^ 2 - 1 ∣ (p ^ 2) ^ m - 1 := by
          intro m; induction m with
          | zero => simp
          | succ j ih =>
            have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
            have h2 : 1 ≤ (p ^ 2) ^ j := Nat.one_le_pow _ _ (Nat.pow_pos hp.pos)
            have h3 : 1 ≤ (p ^ 2) ^ (j + 1) := Nat.one_le_pow _ _ (Nat.pow_pos hp.pos)
            have heq : (p ^ 2) ^ (j + 1) - 1 = (p ^ 2) ^ j * (p ^ 2 - 1) + ((p ^ 2) ^ j - 1) := by
              zify [h1, h2, h3]; rw [pow_succ]; ring
            rw [heq]; exact dvd_add (dvd_mul_left _ _) ih
        exact haux k
      rwa [← pow_mul] at hpow_dvd
    have hcop : Nat.Coprime p (Fintype.card A) := by
      refine hp.coprime_iff_not_dvd.mpr fun hpa => ?_
      have h1 : p ∣ p ^ 2 - 1 := hpa.trans hdvd
      have h2 : p ∣ p ^ 2 := dvd_pow_self p (by decide)
      have h3 : p ∣ 1 := by
        have := Nat.dvd_sub h2 h1
        rwa [Nat.sub_sub_self (by nlinarith : 1 ≤ p ^ 2)] at this
      exact hp.not_dvd_one h3
    exact ⟨hcyc, heven, hdvd, hndvd, hdvd_2k, hcop⟩
  -- Part 3: Converse existence for d ∣ p^(2k) - 1, d ∤ p^k - 1
  · intro d hd hdvd hndvd
    haveI : NeZero d := ⟨hd.ne'⟩
    have hmod_2k : (p ^ k : ZMod d) * (p ^ k : ZMod d) = 1 := by
      have hcast : ((p ^ (2 * k) - 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have hge1 : 1 ≤ p ^ (2 * k) := Nat.one_le_pow _ _ hp.pos
      have : ((p ^ (2 * k) : ℕ) : ZMod d) = 1 := by
        rw [Nat.cast_sub hge1, sub_eq_zero] at hcast; simpa using hcast
      rw [show (p ^ k : ZMod d) * (p ^ k : ZMod d) = ((p ^ (2 * k) : ℕ) : ZMod d) by
        push_cast; rw [← pow_add, two_mul]]
      exact this
    let F : MulAut (Multiplicative (ZMod d)) :=
      { toFun := fun a => a ^ (p ^ k)
        invFun := fun a => a ^ (p ^ k)
        left_inv := fun a => by
          change (a ^ (p ^ k)) ^ (p ^ k) = a
          rw [← pow_mul]
          apply Multiplicative.toAdd.injective
          simp only [toAdd_pow, nsmul_eq_mul]
          rw [show ((p ^ k * p ^ k : ℕ) : ZMod d) = 1 by push_cast; exact hmod_2k, one_mul]
        right_inv := fun a => by
          change (a ^ (p ^ k)) ^ (p ^ k) = a
          rw [← pow_mul]
          apply Multiplicative.toAdd.injective
          simp only [toAdd_pow, nsmul_eq_mul]
          rw [show ((p ^ k * p ^ k : ℕ) : ZMod d) = 1 by push_cast; exact hmod_2k, one_mul]
        map_mul' := fun a b => mul_pow a b (p ^ k) }
    let φ : Multiplicative ℤ →* MulAut (Multiplicative (ZMod d)) :=
      { toFun := fun n => F ^ Multiplicative.toAdd n
        map_one' := by simp
        map_mul' := fun m n => by simp [_root_.zpow_add] }
    have hφ1 : ∀ a : Multiplicative (ZMod d), φ (Multiplicative.ofAdd 1) a = a ^ (p ^ k) :=
      fun a => by simp [φ, F]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
    have hζ_pow_d : ζ ^ d = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      rw [show (d : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) = 2 * Real.pi * Complex.I by
        field_simp [Nat.cast_ne_zero.mpr hd.ne']]
      exact Complex.exp_two_pi_mul_I
    have hζ_prim : ∀ x : ZMod d, ζ ^ x.val = 1 ↔ x = 0 := by
      intro x; constructor
      · intro hx
        simp only [ζ, ← Complex.exp_nat_mul] at hx
        rw [Complex.exp_eq_one_iff] at hx
        obtain ⟨n, hn⟩ := hx
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        have hxeq : (x.val : ℂ) = (n : ℂ) * (d : ℂ) := by
          have hpi2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          field_simp [hd_ne, hpi2, Complex.I_ne_zero] at hn
          linear_combination hn
        have hxint : (x.val : ℤ) = n * (d : ℤ) := by exact_mod_cast hxeq
        have hlt : x.val < d := x.val_lt
        have hn0 : n = 0 := by nlinarith
        have hval0 : x.val = 0 := by nlinarith
        exact (ZMod.val_eq_zero x).mp hval0
      · rintro rfl; simp
    have hζ_zmod : ∀ (n : ℕ), ζ ^ (n : ZMod d).val = ζ ^ n := by
      intro n
      have hdiv : d * (n / d) + n % d = n := Nat.div_add_mod n d
      rw [ZMod.val_natCast]
      conv_rhs => rw [← hdiv]
      rw [pow_add, pow_mul, hζ_pow_d, one_pow, one_mul]
    have hζ_ne : ζ ^ (p ^ k) ≠ ζ := by
      intro heq
      have h1 : ζ ^ (p ^ k - 1) = 1 := by
        have : ζ ^ (p ^ k - 1) * ζ = 1 * ζ := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p ^ k), heq, one_mul]
        exact mul_right_cancel₀ (Complex.exp_ne_zero _) this
      have hval := hζ_zmod (p ^ k - 1)
      have hz0 : ((p ^ k - 1 : ℕ) : ZMod d) = 0 := (hζ_prim _).mp (hval.trans h1)
      exact hndvd ((ZMod.natCast_eq_zero_iff _ _).mp hz0)
    let fA : Multiplicative (ZMod d) →* GeneralLinearGroup (Fin 2) ℂ :=
      { toFun := fun a =>
          let x := Multiplicative.toAdd a
          let w1 := ζ ^ x.val
          let w2 := ζ ^ (p ^ k * x.val)
          have hw1 : w1 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
          have hw2 : w2 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
          ⟨diagonal ![w1, w2], diagonal ![w1⁻¹, w2⁻¹],
            by ext i j; rw [mat2_mul]; fin_cases i <;> fin_cases j <;> simp [diagonal, Matrix.one_apply, hw1, hw2],
            by ext i j; rw [mat2_mul]; fin_cases i <;> fin_cases j <;> simp [diagonal, Matrix.one_apply, hw1, hw2]⟩
        map_one' := by
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal, Matrix.one_apply]
        map_mul' := fun a b => by
          apply Units.ext
          have hpow1 : ζ ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
              ζ ^ (Multiplicative.toAdd a).val * ζ ^ (Multiplicative.toAdd b).val := by
            rw [← pow_add, ← hζ_zmod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val)]
            simp
          have hpow2 : ζ ^ (p ^ k * (Multiplicative.toAdd a + Multiplicative.toAdd b).val) =
              ζ ^ (p ^ k * (Multiplicative.toAdd a).val) * ζ ^ (p ^ k * (Multiplicative.toAdd b).val) := by
            rw [mul_comm (p ^ k), pow_mul, hpow1, mul_pow, ← pow_mul, ← pow_mul,
              mul_comm _ (p ^ k), mul_comm _ (p ^ k)]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [diagonal, Matrix.mul_apply, hpow1, hpow2] }
    let Sm : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![1, 0]]
    let S : GeneralLinearGroup (Fin 2) ℂ :=
      ⟨Sm, Sm,
        by ext i j; rw [mat2_mul Sm Sm]; fin_cases i <;> fin_cases j <;> simp [Sm, Matrix.one_apply],
        by ext i j; rw [mat2_mul Sm Sm]; fin_cases i <;> fin_cases j <;> simp [Sm, Matrix.one_apply]⟩
    have hS_sq : S ^ 2 = 1 := by
      apply Units.ext; ext i j; rw [pow_two, Units.val_mul, Units.val_one, mat2_mul S.1 S.1]
      fin_cases i <;> fin_cases j <;> simp [S, Sm, Matrix.one_apply]
    let fG : Multiplicative ℤ →* GeneralLinearGroup (Fin 2) ℂ :=
      { toFun := fun n => S ^ Multiplicative.toAdd n
        map_one' := by simp
        map_mul' := fun m n => by simp [_root_.zpow_add] }
    let ρ : SemidirectProduct (Multiplicative (ZMod d)) (Multiplicative ℤ) φ →*
        GeneralLinearGroup (Fin 2) ℂ :=
      SemidirectProduct.lift fA fG (fun g => by
        apply MonoidHom.ext; intro a
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        have hstep : ∀ (a : Multiplicative (ZMod d)), S * fA a * S⁻¹ = fA (F a) := by
          intro a
          have hw1 : ζ ^ (Multiplicative.toAdd (F a)).val = ζ ^ (p ^ k * (Multiplicative.toAdd a).val) := by
            have : Multiplicative.toAdd (F a) = ((p ^ k * (Multiplicative.toAdd a).val : ℕ) : ZMod d) := by
              simp [F, toAdd_pow, nsmul_eq_mul]
            rw [this, hζ_zmod]
          have hw2 : ζ ^ (p ^ k * (Multiplicative.toAdd (F a)).val) = ζ ^ (Multiplicative.toAdd a).val := by
            rw [mul_comm (p ^ k), pow_mul, hw1, ← pow_mul,
              show p ^ k * (Multiplicative.toAdd a).val * p ^ k =
                p ^ (2 * k) * (Multiplicative.toAdd a).val by
                rw [two_mul, pow_add]; ring,
              ← hζ_zmod (p ^ (2 * k) * (Multiplicative.toAdd a).val)]
            have hcast : ((p ^ (2 * k) * (Multiplicative.toAdd a).val : ℕ) : ZMod d) =
                Multiplicative.toAdd a := by
              rw [Nat.cast_mul, show ((p ^ (2 * k) : ℕ) : ZMod d) = 1 by
                rw [show p ^ (2 * k) = p ^ k * p ^ k by rw [← pow_add, two_mul]]
                push_cast; exact hmod_2k, one_mul, ZMod.natCast_zmod_val]
            rw [hcast]
          have hSinv : (S⁻¹).1 = Sm := rfl
          apply Units.ext; ext i j
          change ((S.1 * (fA a).1) * (S⁻¹).1) i j = (fA (F a)).1 i j
          rw [hSinv, mat2_mul, mat2_mul, mat2_mul]; fin_cases i <;> fin_cases j <;>
            simp [S, Sm, fA, diagonal, hw1, hw2]
        have hF_sq : F ^ 2 = 1 := by
          ext a; exact F.left_inv a
        have hgen_conj : ∀ (n : ℤ) (a : Multiplicative (ZMod d)),
            S ^ n * fA a * (S ^ n)⁻¹ = fA ((F ^ n) a) := by
          intro n a
          rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have h1 : S ^ (m + m) = 1 := by
              rw [show m + m = 2 * m by ring, _root_.zpow_mul, zpow_ofNat, hS_sq, _root_.one_zpow]
            have h2 : F ^ (m + m) = 1 := by
              rw [show m + m = 2 * m by ring, _root_.zpow_mul, zpow_ofNat, hF_sq, _root_.one_zpow]
            rw [h1, h2]; simp
          · have h1 : S ^ (2 * m + 1) = S := by
              rw [_root_.zpow_add_one, _root_.zpow_mul, zpow_ofNat, hS_sq, _root_.one_zpow, one_mul]
            have h2 : F ^ (2 * m + 1) = F := by
              rw [_root_.zpow_add_one, _root_.zpow_mul, zpow_ofNat, hF_sq, _root_.one_zpow, one_mul]
            rw [h1, h2]; exact hstep a
        exact (hgen_conj (Multiplicative.toAdd g) a).symm)
    refine ⟨φ, ρ, hφ1, ?_, ?_⟩
    · intro v hv_ne hall
      obtain ⟨ca, hca⟩ := hall (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod d)))
      obtain ⟨cs, hcs⟩ := hall (SemidirectProduct.inr (Multiplicative.ofAdd 1))
      have hd2 : 1 < d := by
        by_contra hle; push_neg at hle
        have hd1 : d = 1 := by omega
        subst hd1; exact hndvd (one_dvd _)
      haveI : Fact (1 < d) := ⟨hd2⟩
      have h1val : (1 : ZMod d).val = 1 := ZMod.val_one d
      have hca0 : ζ * v 0 = ca * v 0 := by
        have := congr_fun hca 0
        simp only [ρ, SemidirectProduct.lift_inl, fA, MonoidHom.coe_mk, OneHom.coe_mk,
          toAdd_ofAdd, h1val, pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          diagonal_apply_eq, diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
          Matrix.cons_val_zero, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul] at this
        exact this
      have hca1 : ζ ^ (p ^ k) * v 1 = ca * v 1 := by
        have := congr_fun hca 1
        simp only [ρ, SemidirectProduct.lift_inl, fA, MonoidHom.coe_mk, OneHom.coe_mk,
          toAdd_ofAdd, h1val, mul_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          diagonal_apply_eq, diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
          Matrix.cons_val_one, Matrix.head_cons, zero_mul, zero_add, Pi.smul_apply, smul_eq_mul] at this
        exact this
      have hcs0 : v 1 = cs * v 0 := by
        have := congr_fun hcs 0
        simp [ρ, fG, S, Sm, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
        exact this
      have hcs1 : v 0 = cs * v 1 := by
        have := congr_fun hcs 1
        simp [ρ, fG, S, Sm, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
        exact this
      by_cases hv0 : v 0 = 0
      · have hv1 : v 1 = 0 := by rw [hcs0, hv0, mul_zero]
        exact hv_ne (by ext i; fin_cases i <;> assumption)
      · have hv1 : v 1 ≠ 0 := fun h1 => hv0 (by rw [hcs1, h1, mul_zero])
        have hca_eq : ca = ζ := (mul_right_cancel₀ hv0 hca0).symm
        have hca_eq' : ca = ζ ^ (p ^ k) := (mul_right_cancel₀ hv1 hca1).symm
        exact hζ_ne (hca_eq'.symm.trans hca_eq)
    · intro a ha
      have h00 := congrArg (fun M : GeneralLinearGroup (Fin 2) ℂ => M.1 0 0) ha
      simp [ρ, fA, diagonal] at h00
      have hx0 : Multiplicative.toAdd a = 0 := (hζ_prim _).mp h00
      exact Multiplicative.toAdd.injective hx0

end MO357042Aux

theorem OMA.solution : type_of% @OMA.S_mo_357042.main :=
  MO357042Aux.main_proof
