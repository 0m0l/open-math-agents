import OMAStatements.S_mo_125073
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic

namespace OMA.S_mo_125073_proof

open OMA.S_mo_125073

private lemma part1a :
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ),
      ∃! p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ,
        isSkewHermitian p.1 ∧ isSkewHermitian p.2 ∧ X = p.1 + Complex.I • p.2 := by
  intro n X
  refine ⟨((2 : ℂ)⁻¹ • (X - X.conjTranspose),
      (-(2 : ℂ)⁻¹ * Complex.I) • (X + X.conjTranspose)), ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold isSkewHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    ext i j
    simp [Matrix.smul_apply, Matrix.sub_apply]
    ring
  · unfold isSkewHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    ext i j
    simp [Matrix.smul_apply, Matrix.add_apply]
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination ((2:ℂ)⁻¹ * (X i j + X.conjTranspose i j)) * Complex.I_mul_I
  · rintro ⟨A, B⟩ ⟨hA, hB, hX⟩
    have hA' : A.conjTranspose = -A := hA
    have hB' : B.conjTranspose = -B := hB
    have hX' : X.conjTranspose = -A + Complex.I • B := by
      have := congr_arg Matrix.conjTranspose hX
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA', hB'] at this
      rw [this]
      ext i j
      simp
    ext i j
    · have h1 := congr_fun (congr_fun hX i) j
      have h2 := congr_fun (congr_fun hX' i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at h1 h2
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      linear_combination -(2 : ℂ)⁻¹ * h1 + (2 : ℂ)⁻¹ * h2
    · have h1 := congr_fun (congr_fun hX i) j
      have h2 := congr_fun (congr_fun hX' i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at h1 h2
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (2 : ℂ)⁻¹ * Complex.I * h1 + (2 : ℂ)⁻¹ * Complex.I * h2 + (B i j) * hI

private lemma skew_trace_re {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : isSkewHermitian A) : A.trace.re = 0 := by
  have h1 : star A.trace = -A.trace := by
    rw [← Matrix.trace_conjTranspose, hA, Matrix.trace_neg]
  have h2 := congr_arg Complex.re h1
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h2
  linarith

private lemma part1b :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
      isSkewHermitian A → isSkewHermitian B →
      ((A + Complex.I • B).trace = 0 ↔ A.trace = 0 ∧ B.trace = 0) := by
  intro n A B hA hB
  constructor
  · intro h
    rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at h
    have hreA := skew_trace_re hA
    have hreB := skew_trace_re hB
    have hre := congr_arg Complex.re h
    have him := congr_arg Complex.im h
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im,
      hreA, hreB, zero_mul, zero_add] at hre him
    constructor <;> apply Complex.ext
    · exact hreA
    · simp only [Complex.zero_im]; linarith
    · exact hreB
    · simp only [Complex.zero_im]; linarith
  · rintro ⟨h1, h2⟩
    rw [Matrix.trace_add, Matrix.trace_smul, h1, h2, smul_zero, add_zero]

private lemma mem_derivedIdeal_of_trace_zero {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.trace = 0) :
    M ∈ derivedIdeal ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
  set i₀ : Fin n := ⟨0, hn⟩
  have hsingle_ne : ∀ i j : Fin n, i ≠ j →
      Matrix.single i j (1 : ℂ) ∈ derivedIdeal ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
    intro i j hij
    apply Submodule.subset_span
    refine ⟨Matrix.single i j 1, Matrix.single j j 1, ?_⟩
    simp only [matBr, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      mul_one, sub_zero]
  have hsingle_diag : ∀ i : Fin n,
      Matrix.single i i (1 : ℂ) - Matrix.single i₀ i₀ 1 ∈
        derivedIdeal ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
    intro i
    apply Submodule.subset_span
    refine ⟨Matrix.single i i₀ 1, Matrix.single i₀ i 1, ?_⟩
    simp only [matBr, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one]
  let T : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ := fun i j =>
    if i = j then M i i • (Matrix.single i i (1 : ℂ) - Matrix.single i₀ i₀ 1)
    else M i j • Matrix.single i j 1
  have hT : ∀ i j, T i j ∈ derivedIdeal ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
    intro i j
    simp only [T]
    split_ifs with h
    · exact Submodule.smul_mem _ _ (hsingle_diag i)
    · exact Submodule.smul_mem _ _ (hsingle_ne i j h)
  have hdecomp : M = ∑ i, ∑ j, T i j := by
    have htr : ∑ i, M i i = 0 := hM
    ext a b
    simp only [T, Matrix.sum_apply]
    have : ∀ i j, (if i = j then M i i • (Matrix.single i i (1 : ℂ) - Matrix.single i₀ i₀ 1)
        else M i j • Matrix.single i j 1) a b =
        (if i = a ∧ j = b then M i j else 0) - (if i = j ∧ a = i₀ ∧ b = i₀ then M i i else 0) := by
      intro i j
      by_cases h : i = j
      · subst h
        simp only [if_true, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
        by_cases h1 : i = a <;> by_cases h2 : i = b <;> by_cases h3 : a = i₀ <;> by_cases h4 : b = i₀ <;>
          simp [h1, h2, h3, h4, eq_comm] <;> simp_all
      · simp only [h, if_false, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, false_and, sub_zero]
        by_cases h1 : i = a <;> by_cases h2 : j = b <;> simp [h1, h2]
    simp only [this, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp only [and_self, if_true]
      have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i = j ∧ a = i₀ ∧ b = i₀ then M i i else 0) = 0 := by
        by_cases hab : a = i₀ ∧ b = i₀
        · simp [hab, htr]
        · simp [hab]
      rw [h2, sub_zero]
    all_goals simp_all
  rw [hdecomp]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => hT i j

private lemma derivedIdeal_trace_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M ∈ derivedIdeal ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n)) : M.trace = 0 := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨u, v, rfl⟩
    simp only [matBr, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sub, Matrix.trace_mul_comm u v,
      sub_self]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

private lemma lieCenter_eq_scalar {n : ℕ} (hn : 1 ≤ n) {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : Z ∈ lieCenter ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n)) :
    Z = (Z ⟨0, hn⟩ ⟨0, hn⟩) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hcomm : ∀ X, Z * X = X * Z := fun X => sub_eq_zero.mp (hZ X)
  ext i j
  by_cases hij : i = j
  · subst hij
    have h := congr_fun (congr_fun (hcomm (Matrix.single i ⟨0, hn⟩ 1)) i) ⟨0, hn⟩
    simpa [Matrix.mul_apply, Matrix.single_apply] using h
  · have h := congr_fun (congr_fun (hcomm (Matrix.single j j 1)) i) j
    simpa [Matrix.mul_apply, Matrix.single_apply, hij, Ne.symm hij] using h

private lemma part1c :
    ∀ n : ℕ, 1 ≤ n → isReductiveLieAlg ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
  intro n hn
  constructor
  · rw [Submodule.eq_top_iff']
    intro X
    let c : ℂ := X.trace / (n : ℂ)
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hD : (X - c • (1 : Matrix (Fin n) (Fin n) ℂ)).trace = 0 := by
      simp [c, Matrix.trace_sub, Matrix.trace_smul, hn0]
    have hZ : c • (1 : Matrix (Fin n) (Fin n) ℂ) ∈
        lieCenter ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
      intro Y
      simp [matBr]
    have hsum : X = (X - c • 1) + c • 1 := (sub_add_cancel X (c • 1)).symm
    rw [hsum]
    exact Submodule.add_mem_sup (mem_derivedIdeal_of_trace_zero hn _ hD) hZ
  · rw [Submodule.eq_bot_iff]
    intro Z ⟨hZd, hZc⟩
    have htr : Z.trace = 0 := derivedIdeal_trace_zero hZd
    have hsc := lieCenter_eq_scalar hn hZc
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    rw [hsc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm] at htr
    have h0 : Z ⟨0, hn⟩ ⟨0, hn⟩ = 0 := (mul_eq_zero.mp htr).resolve_left hn0
    rw [hsc, h0, zero_smul]

private lemma unipMat_mul (z₁ z₂ : ℂ) : unipMat z₁ * unipMat z₂ = unipMat (z₁ + z₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma unipMat_pow (z : ℂ) (m : ℕ) : unipMat z ^ m = unipMat ((m : ℂ) * z) := by
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipMat]
  | succ k ih =>
    rw [pow_succ, ih, unipMat_mul]
    push_cast
    ring_nf

private lemma part2 :
    (∀ z₁ z₂ : ℂ, unipMat z₁ * unipMat z₂ = unipMat (z₁ + z₂) ∧
        matBr 2 (unipLie z₁) (unipLie z₂) = 0) ∧
    (∀ z : ℂ, (isUnitary (unipMat z) ∨ ∃ m : ℕ, 0 < m ∧ unipMat z ^ m = 1) → z = 0) ∧
    (∀ (φ : ℂ → ℂ), (∀ w₁ w₂ : ℂ, w₁ ≠ 0 → w₂ ≠ 0 → φ (w₁ * w₂) = φ w₁ + φ w₂) →
        ∀ (w : ℂ) (m : ℕ), 0 < m → w ^ m = 1 → φ w = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z₁ z₂
    refine ⟨unipMat_mul z₁ z₂, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matBr, unipLie, add_comm]
  · rintro z (hu | ⟨m, hm, hpow⟩)
    · have h := congr_fun (congr_fun hu 0) 1
      simpa [unipMat, Matrix.mul_apply, Fin.sum_univ_two] using h
    · rw [unipMat_pow] at hpow
      have h := congr_fun (congr_fun hpow 0) 1
      simp [unipMat] at h
      rcases h with h | h
      · omega
      · exact h
  · intro φ hφ w m hm hpow
    have hw : w ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.ne_of_gt hm)] at hpow
      exact zero_ne_one hpow
    have h1 : φ 1 = 0 := by
      have h := hφ 1 1 one_ne_zero one_ne_zero
      rw [mul_one] at h
      linear_combination -h
    have hpow_φ : ∀ k : ℕ, φ (w ^ k) = (k : ℂ) * φ w := by
      intro k
      induction k with
      | zero => simp [h1]
      | succ k ih =>
        rw [pow_succ, hφ (w ^ k) w (pow_ne_zero k hw) hw, ih]
        push_cast
        ring
    have hm_eq := hpow_φ m
    rw [hpow, h1] at hm_eq
    exact (mul_eq_zero.mp hm_eq.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))

private lemma part3 :
    ∀ (ψ : ℂ → ℂ), (∀ z₁ z₂ : ℂ, ψ (z₁ + z₂) = ψ z₁ + ψ z₂) →
      ψ 1 = 0 → ψ Complex.I = 0 →
      ∀ (a b : ℚ), ψ ((a : ℂ) + (b : ℂ) * Complex.I) = 0 := by
  intro ψ hψ h1 hI a b
  let f : ℂ →+ ℂ := AddMonoidHom.mk' ψ hψ
  have hrat : ∀ (q : ℚ) (x : ℂ), ψ x = 0 → ψ ((q : ℂ) * x) = 0 := by
    intro q x hx
    have hden : (q.den : ℕ) • ψ ((q : ℂ) * x) = 0 := by
      change (q.den : ℕ) • f ((q : ℂ) * x) = 0
      rw [← f.map_nsmul, nsmul_eq_mul, ← mul_assoc]
      have hq : (q.den : ℂ) * (q : ℂ) = (q.num : ℂ) := by
        exact_mod_cast Rat.den_mul_eq_num q
      rw [hq, ← zsmul_eq_mul]
      change f (q.num • x) = 0
      rw [f.map_zsmul]
      change q.num • ψ x = 0
      rw [hx, smul_zero]
    rw [nsmul_eq_mul] at hden
    exact (mul_eq_zero.mp hden).resolve_left (Nat.cast_ne_zero.mpr q.den_nz)
  rw [hψ]
  have ha : ψ (a : ℂ) = 0 := by
    simpa [mul_one] using hrat a 1 h1
  have hb : ψ ((b : ℂ) * Complex.I) = 0 := hrat b Complex.I hI
  rw [ha, hb, add_zero]

private lemma blockExt_mul (k m : ℕ) (v₁ v₂ : Fin k → ℂ) (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) :
    blockExt k m v₁ A₁ * blockExt k m v₂ A₂ = blockExt k m (v₁ + v₂) (A₁ * A₂) := by
  ext r c
  rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, blockExt, add_comm]

private lemma part4 :
    ∀ (k m : ℕ) (v₁ v₂ : Fin k → ℂ) (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ),
      blockExt k m v₁ A₁ * blockExt k m v₂ A₂ = blockExt k m (v₁ + v₂) (A₁ * A₂) ∧
      blockExt k m 0 (1 : Matrix (Fin m) (Fin m) ℂ) = 1 ∧
      blockExt k m v₁ 1 * blockExt k m v₂ A₂ = blockExt k m v₂ A₂ * blockExt k m v₁ 1 ∧
      (blockExt k m v₁ 1 - 1) ^ 2 = 0 ∧
      (blockExt k m v₁ A₁ = blockExt k m v₂ A₂ ↔ v₁ = v₂ ∧ A₁ = A₂) := by
  intro k m v₁ v₂ A₁ A₂
  refine ⟨blockExt_mul k m v₁ v₂ A₁ A₂, ?_, ?_, ?_, ?_⟩
  · ext r c
    rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;>
      simp [blockExt, Matrix.one_apply]
  · rw [blockExt_mul, blockExt_mul, one_mul, mul_one, add_comm]
  · rw [sq]
    ext r c
    rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, blockExt, Matrix.one_apply]
  · constructor
    · intro h
      constructor
      · funext i
        simpa [blockExt] using congr_fun (congr_fun h (Sum.inl i)) (Sum.inr (Sum.inl ()))
      · ext i j
        simpa [blockExt] using congr_fun (congr_fun h (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j))
    · rintro ⟨rfl, rfl⟩
      rfl

end OMA.S_mo_125073_proof

theorem OMA.solution : type_of% @OMA.S_mo_125073.main :=
  ⟨OMA.S_mo_125073_proof.part1a,
   OMA.S_mo_125073_proof.part1b,
   OMA.S_mo_125073_proof.part1c,
   OMA.S_mo_125073_proof.part2,
   OMA.S_mo_125073_proof.part3,
   OMA.S_mo_125073_proof.part4⟩
