import OMAStatements.S_mo_30976
import Mathlib

namespace OMA.S_mo_30976

open Matrix

lemma spec_finite {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    (spectrum ℝ S).Finite := by
  rw [hS.spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _

lemma quad_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (M : ℝ)
    (hM : ∀ l ∈ spectrum ℝ S, l ≤ M) (x : Fin n → ℝ) : x ⬝ᵥ (S *ᵥ x) ≤ M * (x ⬝ᵥ x) := by
  have hP : (M • (1 : Matrix (Fin n) (Fin n) ℝ) - S).PosSemidef := by
    rw [Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg]
    refine ⟨?_, ?_⟩
    · exact ((by unfold Matrix.IsHermitian; simp : (M • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian).sub hS)
    · intro l hl
      have h1 : M • (1 : Matrix (Fin n) (Fin n) ℝ) = algebraMap ℝ _ M := by
        rw [Algebra.algebraMap_eq_smul_one]
      rw [h1, ← spectrum.singleton_sub_eq] at hl
      obtain ⟨a, ha, b, hb, rfl⟩ := hl
      rw [Set.mem_singleton_iff] at ha
      show 0 ≤ a - b
      rw [ha]
      linarith [hM b hb]
  have := hP.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at this
  linarith

lemma quad_ge {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (m : ℝ)
    (hm : ∀ l ∈ spectrum ℝ S, m ≤ l) (x : Fin n → ℝ) : m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) := by
  have hP : (S - m • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg]
    refine ⟨?_, ?_⟩
    · exact (hS.sub (by unfold Matrix.IsHermitian; simp : (m • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian))
    · intro l hl
      have h1 : m • (1 : Matrix (Fin n) (Fin n) ℝ) = algebraMap ℝ _ m := by
        rw [Algebra.algebraMap_eq_smul_one]
      rw [h1, ← spectrum.sub_singleton_eq] at hl
      obtain ⟨a, ha, b, hb, rfl⟩ := hl
      rw [Set.mem_singleton_iff] at hb
      show 0 ≤ a - b
      rw [hb]
      linarith [hm a ha]
  have := hP.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at this
  linarith

lemma spec_sub_Icc {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (m M : ℝ)
    (h : ∀ x : Fin n → ℝ, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) ∧ x ⬝ᵥ (S *ᵥ x) ≤ M * (x ⬝ᵥ x)) :
    spectrum ℝ S ⊆ Set.Icc m M := by
  intro l hl
  rw [hS.spectrum_real_eq_range_eigenvalues] at hl
  obtain ⟨i, rfl⟩ := hl
  have h1 := hS.eigenvalues_eq i
  set v : Fin n → ℝ := ⇑(hS.eigenvectorBasis i) with hv
  have hn : v ⬝ᵥ v = 1 := by
    have := hS.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq] at this
    have h2 : ∑ j, ‖v j‖ ^ 2 = 1 := by
      have := congrArg (fun t => t ^ 2) this
      simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using this
    simpa [dotProduct, sq] using h2
  simp only [RCLike.re_to_real, star_trivial] at h1
  rw [h1]
  have := h v
  rw [hn] at this
  constructor <;> linarith [this.1, this.2]


lemma sym_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) : Sᵀ = S := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.eq

lemma sym_bil {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (x a : Fin n → ℝ) :
    x ⬝ᵥ (S *ᵥ a) = a ⬝ᵥ (S *ᵥ x) := by
  have := Matrix.vecMul_transpose S x
  rw [sym_eq hS] at this
  rw [Matrix.dotProduct_mulVec, this, dotProduct_comm]

lemma sandwich {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (a : Fin n → ℝ) :
    S * vecMulVec a a * S = vecMulVec (S *ᵥ a) (S *ᵥ a) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.vecMul_transpose, sym_eq hS]

lemma cut_quad {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (a x : Fin n → ℝ) :
    x ⬝ᵥ (cutUpdate S a *ᵥ x) = ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
      (x ⬝ᵥ (S *ᵥ x) - (2 / ((n : ℝ) + 1) / (a ⬝ᵥ (S *ᵥ a))) * (a ⬝ᵥ (S *ᵥ x)) ^ 2) := by
  unfold cutUpdate
  rw [sandwich hS, smul_mulVec, dotProduct_smul, sub_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_smul]
  have : x ⬝ᵥ (vecMulVec (S *ᵥ a) (S *ᵥ a) *ᵥ x) = (a ⬝ᵥ (S *ᵥ x)) ^ 2 := by
    rw [Matrix.vecMulVec_mulVec, dotProduct_smul]
    have h2 : (S *ᵥ a) ⬝ᵥ x = a ⬝ᵥ (S *ᵥ x) := by
      rw [dotProduct_comm]; exact (sym_bil hS a x).symm
    rw [dotProduct_comm x, h2]
    simp [sq, smul_eq_mul]
  rw [this]; simp [smul_eq_mul]


lemma cs_ineq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (a x : Fin n → ℝ) :
    (a ⬝ᵥ (S *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ (S *ᵥ x)) * (a ⬝ᵥ (S *ᵥ a)) := by
  have h := discrim_le_zero (a := a ⬝ᵥ (S *ᵥ a)) (b := 2 * (a ⬝ᵥ (S *ᵥ x))) (c := x ⬝ᵥ (S *ᵥ x))
    (fun t => by
      have := hS.dotProduct_mulVec_nonneg (x + t • a)
      simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul] at this
      rw [sym_bil hS.1 x a] at this
      nlinarith [this])
  unfold discrim at h
  nlinarith [h]

lemma step {n : ℕ} (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (a : Fin n → ℝ)
    (ha : a ≠ 0) (m M : ℝ) (hm : 0 < m) (hspec : ∀ l ∈ spectrum ℝ S, m ≤ l ∧ l ≤ M) :
    (cutUpdate S a).PosDef ∧ ∀ l ∈ spectrum ℝ (cutUpdate S a),
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) * m ≤ l ∧
        l ≤ ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * M := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hH := hS.1
  have haa : 0 < a ⬝ᵥ (S *ᵥ a) := by simpa using hS.dotProduct_mulVec_pos ha
  have hc : 0 < (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
    apply div_pos <;> nlinarith
  have hq : 0 < ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    apply div_pos <;> linarith
  set c := (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) with hcdef
  set q := ((n : ℝ) - 1) / ((n : ℝ) + 1) with hqdef
  have hqeq : 1 - 2 / ((n : ℝ) + 1) = q := by
    rw [hqdef]; field_simp; ring
  have hbd : ∀ x : Fin n → ℝ, c * q * (x ⬝ᵥ (S *ᵥ x)) ≤ x ⬝ᵥ (cutUpdate S a *ᵥ x) ∧
      x ⬝ᵥ (cutUpdate S a *ᵥ x) ≤ c * (x ⬝ᵥ (S *ᵥ x)) := by
    intro x
    rw [cut_quad hH]
    have hx : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg x
    have ht : 0 < 2 / ((n : ℝ) + 1) / (a ⬝ᵥ (S *ᵥ a)) := by
      apply div_pos _ haa; apply div_pos <;> linarith
    have h1 := cs_ineq hS.posSemidef a x
    have h2 : (2 / ((n : ℝ) + 1) / (a ⬝ᵥ (S *ᵥ a))) * (a ⬝ᵥ (S *ᵥ x)) ^ 2 ≤
        2 / ((n : ℝ) + 1) * (x ⬝ᵥ (S *ᵥ x)) := by
      calc _ ≤ (2 / ((n : ℝ) + 1) / (a ⬝ᵥ (S *ᵥ a))) * ((x ⬝ᵥ (S *ᵥ x)) * (a ⬝ᵥ (S *ᵥ a))) :=
            mul_le_mul_of_nonneg_left h1 ht.le
        _ = _ := by field_simp
    have h3 : 0 ≤ (2 / ((n : ℝ) + 1) / (a ⬝ᵥ (S *ᵥ a))) * (a ⬝ᵥ (S *ᵥ x)) ^ 2 :=
      mul_nonneg ht.le (sq_nonneg _)
    constructor
    · rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc.le
      nlinarith [hqeq]
    · apply mul_le_mul_of_nonneg_left _ hc.le
      linarith
  have hH' : (cutUpdate S a).IsHermitian := by
    unfold cutUpdate
    rw [sandwich hH]
    ext i j
    simp [Matrix.conjTranspose_apply, vecMulVec_apply]
    left
    have := hH.apply i j
    simp only [star_trivial] at this
    rw [this, mul_comm ((S *ᵥ a) j)]
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hH' fun x hx => ?_, ?_⟩
  · have := (hbd x).1
    have h0 : 0 < x ⬝ᵥ (S *ᵥ x) := by simpa using hS.dotProduct_mulVec_pos hx
    simp only [star_trivial]
    nlinarith [mul_pos hc hq]
  · intro l hl
    have := spec_sub_Icc hH' (c * q * m) (c * M) (fun x => by
      have h1 := quad_ge hH m (fun l hl => (hspec l hl).1) x
      have h2 := quad_le hH M (fun l hl => (hspec l hl).2) x
      have := hbd x
      have hcq : 0 < c * q := mul_pos hc hq
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left h1 hcq.le]
      · nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]) hl
    exact this


lemma spec_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∀ l ∈ spectrum ℝ S, 0 < l := by
  intro l hl
  rw [hS.1.spectrum_real_eq_range_eigenvalues] at hl
  obtain ⟨i, rfl⟩ := hl
  exact hS.eigenvalues_pos i

lemma spec_nonempty {n : ℕ} (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    (spectrum ℝ S).Nonempty := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [hS.spectrum_real_eq_range_eigenvalues]; exact Set.range_nonempty _

lemma spec_bounds {n : ℕ} (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    0 < sInf (spectrum ℝ S) ∧ ∀ l ∈ spectrum ℝ S, sInf (spectrum ℝ S) ≤ l ∧ l ≤ sSup (spectrum ℝ S) := by
  have hf := spec_finite hS.1
  refine ⟨spec_pos hS _ ((spec_nonempty hn hS.1).csInf_mem hf), fun l hl => ⟨?_, ?_⟩⟩
  · exact csInf_le hf.bddBelow hl
  · exact le_csSup hf.bddAbove hl

lemma part1 {n : ℕ} (hn : 2 ≤ n) (S0 : Matrix (Fin n) (Fin n) ℝ) (h0 : S0.PosDef)
    (a : ℕ → Fin n → ℝ) (ha : ∀ k, a k ≠ 0) (k : ℕ) :
    (shape S0 a k).PosDef ∧ ∀ l ∈ spectrum ℝ (shape S0 a k),
      (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1))) ^ k * sInf (spectrum ℝ S0) ≤ l ∧
        l ≤ ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k * sSup (spectrum ℝ S0) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
    apply div_pos <;> nlinarith
  have hq : 0 < ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    apply div_pos <;> linarith
  induction k with
  | zero =>
    obtain ⟨h1, h2⟩ := spec_bounds hn h0
    exact ⟨h0, fun l hl => by simpa using h2 l hl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := spec_bounds hn h0
    have hm : 0 < (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1))) ^ k *
        sInf (spectrum ℝ S0) := mul_pos (pow_pos (mul_pos hc hq) _) h3
    obtain ⟨h5, h6⟩ := step hn h1 (a k) (ha k) _ _ hm h2
    refine ⟨h5, fun l hl => ?_⟩
    obtain ⟨u, v⟩ := h6 l hl
    constructor
    · calc _ = _ := by rw [pow_succ]
        _ ≤ _ := by nlinarith [u]
    · calc _ ≤ _ := v
        _ = _ := by rw [pow_succ]; ring


lemma part1_final {n : ℕ} (hn : 2 ≤ n) (S0 : Matrix (Fin n) (Fin n) ℝ) (h0 : S0.PosDef)
    (a : ℕ → Fin n → ℝ) (ha : ∀ k, a k ≠ 0) (k : ℕ) :
    condNum (shape S0 a k) ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k * condNum S0 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
    apply div_pos <;> nlinarith
  have hq : 0 < ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    apply div_pos <;> linarith
  obtain ⟨hP, hB⟩ := part1 hn S0 h0 a ha k
  obtain ⟨h3, h4⟩ := spec_bounds hn h0
  obtain ⟨h5, h6⟩ := spec_bounds hn hP
  have hne := spec_nonempty hn hP.1
  have hsup : sSup (spectrum ℝ (shape S0 a k)) ≤
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k * sSup (spectrum ℝ S0) :=
    csSup_le hne fun l hl => (hB l hl).2
  have hinf : (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1))) ^ k *
      sInf (spectrum ℝ S0) ≤ sInf (spectrum ℝ (shape S0 a k)) :=
    le_csInf hne fun l hl => (hB l hl).1
  have hm : 0 < (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1))) ^ k *
      sInf (spectrum ℝ S0) := mul_pos (pow_pos (mul_pos hc hq) _) h3
  have hM0 : 0 ≤ sSup (spectrum ℝ S0) := by
    obtain ⟨l, hl⟩ := spec_nonempty hn h0.1
    exact h3.le.trans ((h4 l hl).1.trans (h4 l hl).2)
  unfold condNum
  calc sSup (spectrum ℝ (shape S0 a k)) / sInf (spectrum ℝ (shape S0 a k))
      ≤ (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k * sSup (spectrum ℝ S0)) /
        ((((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1))) ^ k *
          sInf (spectrum ℝ S0)) :=
        div_le_div₀ (mul_nonneg (pow_pos hc _).le hM0) hsup hm hinf
    _ = _ := by
        rw [mul_pow, show ((n : ℝ) + 1) / ((n : ℝ) - 1) = (((n : ℝ) - 1) / ((n : ℝ) + 1))⁻¹ from
          (inv_div _ _).symm, inv_pow]
        have := pow_pos hq k
        have := pow_pos hc k
        field_simp


lemma cut_aff {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (hN : 0 < a ⬝ᵥ a) (α γ : ℝ)
    (hl : 0 < α - γ * (a ⬝ᵥ a)) :
    cutUpdate ((α • (1 : Matrix (Fin n) (Fin n) ℝ) - γ • vecMulVec a a)) a =
      (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * α) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (γ + 2 / ((n : ℝ) + 1) * (α - γ * (a ⬝ᵥ a)) / (a ⬝ᵥ a)))
        • vecMulVec a a := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hH : (α • (1 : Matrix (Fin n) (Fin n) ℝ) - γ • vecMulVec a a).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
  have hSa : (α • (1 : Matrix (Fin n) (Fin n) ℝ) - γ • vecMulVec a a) *ᵥ a =
      (α - γ * (a ⬝ᵥ a)) • a := by
    ext i
    simp [sub_mulVec, smul_mulVec, vecMulVec_mulVec, sub_mul]
    ring
  unfold cutUpdate
  rw [sandwich hH, hSa, dotProduct_smul]
  have h1 : a ⬝ᵥ ((α - γ * (a ⬝ᵥ a)) • a) = (α - γ * (a ⬝ᵥ a)) * (a ⬝ᵥ a) := by
    rw [dotProduct_smul, smul_eq_mul]
  rw [smul_eq_mul]
  have hl' : (α - γ * (a ⬝ᵥ a)) ≠ 0 := hl.ne'
  have hN' : a ⬝ᵥ a ≠ 0 := hN.ne'
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  generalize a ⬝ᵥ a = N at *
  field_simp
  ring

lemma shape_formula {n : ℕ} (hn : 2 ≤ n) (a0 : Fin n → ℝ) (ha : a0 ≠ 0) (k : ℕ) :
    shape (1 : Matrix (Fin n) (Fin n) ℝ) (fun _ => a0) k =
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k • (1 : Matrix (Fin n) (Fin n) ℝ) -
      (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k * (1 - (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ k)
        / (a0 ⬝ᵥ a0)) • vecMulVec a0 a0 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < a0 ⬝ᵥ a0 := by
    rcases (dotProduct_self_star_nonneg (v := a0)).lt_or_eq with h | h
    · simpa using h
    · exact absurd (by simpa using h.symm) (by simpa using ha)
  have hc : 0 < (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
    apply div_pos <;> nlinarith
  have hq : 0 < ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    apply div_pos <;> linarith
  induction k with
  | zero => simp [shape]
  | succ k ih =>
    have hN' : a0 ⬝ᵥ a0 ≠ 0 := hN.ne'
    have hq1 : 1 - 2 / ((n : ℝ) + 1) = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
      field_simp; ring
    have hl : 0 < ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k -
        ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k * (1 - (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ k)
          / (a0 ⬝ᵥ a0) * (a0 ⬝ᵥ a0) := by
      have : ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k -
        ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k * (1 - (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ k)
          / (a0 ⬝ᵥ a0) * (a0 ⬝ᵥ a0) =
          ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k * (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ k := by
        field_simp; ring
      rw [this]; exact mul_pos (pow_pos hc _) (pow_pos hq _)
    show cutUpdate (shape (1 : Matrix (Fin n) (Fin n) ℝ) (fun _ => a0) k) a0 = _
    rw [ih, cut_aff hn a0 hN _ _ hl]
    have e1 : ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k =
        ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ (k + 1) := by ring
    have e2 : ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k *
        (1 - (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ k) / (a0 ⬝ᵥ a0) +
          2 / ((n : ℝ) + 1) * (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k -
        ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k * (1 - (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ k)
          / (a0 ⬝ᵥ a0) * (a0 ⬝ᵥ a0)) / (a0 ⬝ᵥ a0)) =
        ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ (k + 1) *
          (1 - (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ (k + 1)) / (a0 ⬝ᵥ a0) := by
      generalize a0 ⬝ᵥ a0 = N at *
      have hq1' : (2 : ℝ) / ((n : ℝ) + 1) = 1 - ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
        rw [← hq1]; ring
      rw [hq1']
      generalize ((n : ℝ) - 1) / ((n : ℝ) + 1) = q
      field_simp
      ring
    rw [e1, e2]


lemma mem_spec_of_eig {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (hv : v ≠ 0) (l : ℝ)
    (h : S *ᵥ v = l • v) : l ∈ spectrum ℝ S := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  intro hu
  have hd : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) l - S).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    rw [sub_mulVec, h, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_self]
  rw [hd] at hu
  exact not_isUnit_zero hu

lemma ortho_vec {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) : ∃ v : Fin n → ℝ, v ≠ 0 ∧ a ⬝ᵥ v = 0 := by
  by_cases h : a ⟨0, by omega⟩ = 0 ∧ a ⟨1, by omega⟩ = 0
  · refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_, ?_⟩
    · intro hv
      have := congrFun hv ⟨0, by omega⟩
      simp at this
    · simp [dotProduct_single, h.1]
  · refine ⟨Pi.single ⟨0, by omega⟩ (a ⟨1, by omega⟩) - Pi.single ⟨1, by omega⟩ (a ⟨0, by omega⟩), ?_, ?_⟩
    · intro hv
      have e0 := congrFun hv ⟨0, by omega⟩
      have e1 := congrFun hv ⟨1, by omega⟩
      simp [Pi.single_apply, Fin.ext_iff] at e0 e1
      exact h ⟨e1, e0⟩
    · simp [dotProduct_sub, dotProduct_single]
      ring

lemma aff_spec {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (hN : 0 < a ⬝ᵥ a) (α γ : ℝ) (hγ : 0 ≤ γ)
    (hl : 0 < α - γ * (a ⬝ᵥ a)) :
    sSup (spectrum ℝ (α • (1 : Matrix (Fin n) (Fin n) ℝ) - γ • vecMulVec a a)) = α ∧
    sInf (spectrum ℝ (α • (1 : Matrix (Fin n) (Fin n) ℝ) - γ • vecMulVec a a)) =
      α - γ * (a ⬝ᵥ a) := by
  set S := α • (1 : Matrix (Fin n) (Fin n) ℝ) - γ • vecMulVec a a with hSdef
  have hH : S.IsHermitian := by
    ext i j
    simp [hSdef, Matrix.conjTranspose_apply, vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
  have hq : ∀ x : Fin n → ℝ, x ⬝ᵥ (S *ᵥ x) = α * (x ⬝ᵥ x) - γ * (a ⬝ᵥ x) ^ 2 := by
    intro x
    simp only [hSdef, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      vecMulVec_mulVec, smul_eq_mul]
    rw [dotProduct_comm x a]
    simp [sq]
  have hIcc : spectrum ℝ S ⊆ Set.Icc (α - γ * (a ⬝ᵥ a)) α := by
    apply spec_sub_Icc hH
    intro x
    rw [hq x]
    have h1 := cs_ineq (S := (1 : Matrix (Fin n) (Fin n) ℝ)) Matrix.PosSemidef.one a x
    simp only [one_mulVec] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hγ
    have h3 := sq_nonneg (a ⬝ᵥ x)
    have h4 := mul_nonneg hγ h3
    have h5 : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_self_star_nonneg (v := x)
    constructor <;> nlinarith
  have hSa : S *ᵥ a = (α - γ * (a ⬝ᵥ a)) • a := by
    ext i
    simp [hSdef, sub_mulVec, smul_mulVec, vecMulVec_mulVec, sub_mul]
    ring
  obtain ⟨v, hv, hav⟩ := ortho_vec hn a
  have hSv : S *ᵥ v = α • v := by
    ext i
    simp [hSdef, sub_mulVec, smul_mulVec, vecMulVec_mulVec, sub_mul, hav]
  have hm1 : α - γ * (a ⬝ᵥ a) ∈ spectrum ℝ S :=
    mem_spec_of_eig S a (by rintro rfl; simp at hN) _ hSa
  have hm2 : α ∈ spectrum ℝ S := mem_spec_of_eig S v hv _ hSv
  have hf := spec_finite hH
  constructor
  · exact le_antisymm (csSup_le ⟨_, hm2⟩ fun l hl => (hIcc hl).2) (le_csSup hf.bddAbove hm2)
  · exact le_antisymm (csInf_le hf.bddBelow hm1) (le_csInf ⟨_, hm1⟩ fun l hl => (hIcc hl).1)


lemma part2 {n : ℕ} (hn : 2 ≤ n) (a0 : Fin n → ℝ) (ha : a0 ≠ 0) (k : ℕ) :
    condNum (shape (1 : Matrix (Fin n) (Fin n) ℝ) (fun _ => a0) k) =
      (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < a0 ⬝ᵥ a0 := by
    rcases (dotProduct_self_star_nonneg (v := a0)).lt_or_eq with h | h
    · simpa using h
    · exact absurd (by simpa using h.symm) (by simpa using ha)
  have hc : 0 < (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
    apply div_pos <;> nlinarith
  have hq : 0 < ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    apply div_pos <;> linarith
  have hq1 : ((n : ℝ) - 1) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hqk : (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ k ≤ 1 := pow_le_one₀ hq.le hq1
  have hγ : 0 ≤ ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k * (1 - (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ k)
        / (a0 ⬝ᵥ a0) :=
    div_nonneg (mul_nonneg (pow_pos hc _).le (by linarith)) hN.le
  have hl' : ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k -
        ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k * (1 - (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ k)
          / (a0 ⬝ᵥ a0) * (a0 ⬝ᵥ a0) =
          ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k * (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ k := by
    field_simp; ring
  have hl : 0 < ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k -
        ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k * (1 - (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ k)
          / (a0 ⬝ᵥ a0) * (a0 ⬝ᵥ a0) := by
    rw [hl']; exact mul_pos (pow_pos hc _) (pow_pos hq _)
  obtain ⟨h1, h2⟩ := aff_spec hn a0 hN _ _ hγ hl
  unfold condNum
  rw [shape_formula hn a0 ha k, h1, h2, hl']
  rw [show ((n : ℝ) + 1) / ((n : ℝ) - 1) = (((n : ℝ) - 1) / ((n : ℝ) + 1))⁻¹ from
    (inv_div _ _).symm, inv_pow]
  have := pow_pos hq k
  have := pow_pos hc k
  field_simp

end OMA.S_mo_30976

theorem OMA.solution : type_of% @OMA.S_mo_30976.main := by
  intro n hn
  refine ⟨fun S0 h0 a ha k => OMA.S_mo_30976.part1_final hn S0 h0 a ha k, fun a0 ha0 k => ?_⟩
  exact OMA.S_mo_30976.part2 hn a0 ha0 k
