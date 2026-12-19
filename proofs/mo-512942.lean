import OMAStatements.S_mo_512942

open Matrix OMA.S_mo_512942
open scoped ComplexOrder MatrixOrder Kronecker

namespace ConditionalBias

private lemma upper_bias (m M p q a : ℝ) (hmM : m < M) (hp : 0 < p)
    (hmp : m ≤ p) (hpM : p ≤ M) (h : Admissible m M p q a) :
    a / p - q ≤ fixedBias m M p := by
  obtain ⟨_, _, _, h1, h2, _⟩ := h
  have hpos₁ : 0 ≤ p - m := sub_nonneg.mpr hmp
  have hpos₂ : 0 ≤ M - p := sub_nonneg.mpr hpM
  have hfirst : a - p * q ≤ (M - p) * q := by linarith
  have hsecond : a - p * q ≤ (p - m) * (1 - q) := by linarith
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hfirst hpos₁)
    (mul_le_mul_of_nonneg_left hsecond hpos₂)
  have hb : a - p * q ≤ (M - p) * (p - m) / (M - m) := by
    apply (le_div_iff₀ (sub_pos.mpr hmM)).mpr
    nlinarith only [hsum]
  calc
    a / p - q = (a - p * q) / p := by field_simp [hp.ne']
    _ ≤ fixedBias m M p := by
      simpa [fixedBias, div_div, mul_comm] using div_le_div_of_nonneg_right hb hp.le

private lemma absolute_bound (m M p q a : ℝ) (hmM : m < M) (hp : 0 < p)
    (hmp : m ≤ p) (hpM : p ≤ M) (h : Admissible m M p q a) :
    |a / p - q| ≤ fixedBias m M p := by
  have hf := upper_bias m M p q a hmM hp hmp hpM h
  obtain ⟨hq₀, hq₁, ha₀, ha₁, hb₀, hb₁⟩ := h
  have hswap : Admissible m M p (1 - q) (p - a) := by
    unfold Admissible
    simp only [sub_sub_cancel]
    exact ⟨sub_nonneg.mpr hq₁, by linarith, hb₀, hb₁, ha₀, ha₁⟩
  have hb := upper_bias m M p (1 - q) (p - a) hmM hp hmp hpM hswap
  rw [show (p - a) / p - (1 - q) = -(a / p - q) by field_simp [hp.ne']; ring] at hb
  exact abs_le.mpr ⟨by linarith, hf⟩

private lemma fixed_attained (m M p : ℝ) (hmM : m < M) (hp : 0 < p)
    (hmp : m ≤ p) (hpM : p ≤ M) :
    ∃ q a, Admissible m M p q a ∧ |a / p - q| = fixedBias m M p := by
  let q := (p - m) / (M - m)
  have hM : 0 < M - m := sub_pos.mpr hmM
  have hq₀ : 0 ≤ q := div_nonneg (sub_nonneg.mpr hmp) hM.le
  have hq₁ : q ≤ 1 := (div_le_one hM).mpr (sub_le_sub_right hpM m)
  have hb : p - M * q = m * (1 - q) := by
    unfold q
    field_simp [hM.ne']
    ring
  refine ⟨q, M * q, ?_, ?_⟩
  · refine ⟨hq₀, hq₁, mul_le_mul_of_nonneg_right hmM.le hq₀, le_rfl, ?_, ?_⟩
    · rw [hb]
    · rw [hb]
      exact mul_le_mul_of_nonneg_right hmM.le (sub_nonneg.mpr hq₁)
  · have he : M * q / p - q = fixedBias m M p := by
      unfold q fixedBias
      field_simp [hp.ne', hM.ne']
    rw [he, abs_of_nonneg]
    unfold fixedBias
    positivity

private lemma gap_identity (l u p : ℝ) (hl : 0 < l) (hu : l < u) (hp : 0 < p) :
    (u - l) / (u + l) - fixedBias (l ^ 2) (u ^ 2) p =
      (p - l * u) ^ 2 / (p * (u ^ 2 - l ^ 2)) := by
  have hu₀ : 0 < u := hl.trans hu
  have hsq : 0 < u ^ 2 - l ^ 2 := by nlinarith
  have hsum : 0 < u + l := add_pos hu₀ hl
  unfold fixedBias
  field_simp [hp.ne', hsq.ne', hsum.ne']
  ring

private lemma all_success (l u : ℝ) (hl : 0 < l) (hu : l < u) :
    (∀ p q a, Admissible (l ^ 2) (u ^ 2) p q a → |a / p - q| ≤ (u - l) / (u + l)) ∧
      ∃ q a, Admissible (l ^ 2) (u ^ 2) (l * u) q a ∧
        |a / (l * u) - q| = (u - l) / (u + l) := by
  have hu₀ : 0 < u := hl.trans hu
  have hsq : l ^ 2 < u ^ 2 := by nlinarith
  constructor
  · intro p q a h
    have hmp : l ^ 2 ≤ p := by
      obtain ⟨_, _, h1, _, h2, _⟩ := h
      nlinarith only [add_le_add h1 h2]
    have hpM : p ≤ u ^ 2 := by
      obtain ⟨_, _, _, h1, _, h2⟩ := h
      nlinarith only [add_le_add h1 h2]
    have hp : 0 < p := (sq_pos_of_pos hl).trans_le hmp
    refine (absolute_bound _ _ _ _ _ hsq hp hmp hpM h).trans ?_
    have hh : 0 ≤ (p - l * u) ^ 2 / (p * (u ^ 2 - l ^ 2)) := by positivity
    linarith [gap_identity l u p hl hu hp]
  · have hp : 0 < l * u := mul_pos hl hu₀
    have hmp : l ^ 2 ≤ l * u := by nlinarith [mul_le_mul_of_nonneg_left hu.le hl.le]
    have hpM : l * u ≤ u ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hu.le hu₀.le]
    obtain ⟨q, a, hqa, he⟩ := fixed_attained _ _ _ hsq hp hmp hpM
    refine ⟨q, a, hqa, ?_⟩
    rw [he]
    have h := gap_identity l u (l * u) hl hu hp
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div] at h
    linarith

private lemma expectation_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ X : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ expectation ρ X := by
  obtain ⟨G, hG⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have he : (X * ρ).trace = (G * ρ * Gᴴ).trace := by
    rw [hG, star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [expectation, he]
  exact (RCLike.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same G).trace_nonneg).1

private lemma expectation_sub {n : Type*} [Fintype n] (ρ X Y : Matrix n n ℂ) :
    expectation ρ (X - Y) = expectation ρ X - expectation ρ Y := by
  simp [expectation, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

private lemma expectation_smul {n : Type*} [Fintype n] (ρ X : Matrix n n ℂ) (r : ℝ) :
    expectation ρ (r • X) = r * expectation ρ X := by
  simp [expectation, smul_mul_assoc, Matrix.trace_smul]

private lemma sub_kron_left {n k : Type*} (A B : Matrix n n ℂ) (T : Matrix k k ℂ) :
    (A - B) ⊗ₖ T = A ⊗ₖ T - B ⊗ₖ T := by
  ext ⟨i, j⟩ ⟨ι, κ⟩
  simp [Matrix.sub_apply, sub_mul]

private lemma sub_kron_right {n k : Type*} (E : Matrix n n ℂ) (A B : Matrix k k ℂ) :
    E ⊗ₖ (A - B) = E ⊗ₖ A - E ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨ι, κ⟩
  simp [Matrix.sub_apply, mul_sub]

private lemma from_quantum (n k : ℕ) (ρ : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ) (T : Matrix (Fin k) (Fin k) ℂ) (m M : ℝ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1)
    (hm : (E - m • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef)
    (hM : (M • (1 : Matrix (Fin n) (Fin n) ℂ) - E).PosSemidef)
    (hT : T.PosSemidef) (hTc : ((1 : Matrix (Fin k) (Fin k) ℂ) - T).PosSemidef) :
    Admissible m M
      (expectation ρ (E ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)))
      (expectation ρ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ T))
      (expectation ρ (E ⊗ₖ T)) := by
  let I : Matrix (Fin n) (Fin n) ℂ := 1
  let J : Matrix (Fin k) (Fin k) ℂ := 1
  have hI : I.PosSemidef := Matrix.PosSemidef.one
  have hcompare (F : Matrix (Fin k) (Fin k) ℂ) (hF : F.PosSemidef) :
      m * expectation ρ (I ⊗ₖ F) ≤ expectation ρ (E ⊗ₖ F) ∧
      expectation ρ (E ⊗ₖ F) ≤ M * expectation ρ (I ⊗ₖ F) := by
    have hlo := expectation_nonneg ρ _ hρ (hm.kronecker hF)
    have hhi := expectation_nonneg ρ _ hρ (hM.kronecker hF)
    rw [sub_kron_left, smul_kronecker, expectation_sub, expectation_smul] at hlo hhi
    exact ⟨sub_nonneg.mp hlo, sub_nonneg.mp hhi⟩
  have hq₀ := expectation_nonneg ρ _ hρ (hI.kronecker hT)
  have hq₁ := expectation_nonneg ρ _ hρ (hI.kronecker hTc)
  have htrace : expectation ρ (I ⊗ₖ J) = 1 := by
    simp [I, J, expectation, htr]
  have hq' : expectation ρ (I ⊗ₖ (J - T)) = 1 - expectation ρ (I ⊗ₖ T) := by
    rw [sub_kron_right, expectation_sub, htrace]
  have ha' : expectation ρ (E ⊗ₖ (J - T)) =
      expectation ρ (E ⊗ₖ J) - expectation ρ (E ⊗ₖ T) := by
    rw [sub_kron_right, expectation_sub]
  have hc := hcompare (J - T) hTc
  rw [hq', ha'] at hc
  change 0 ≤ expectation ρ (I ⊗ₖ (J - T)) at hq₁
  rw [hq'] at hq₁
  exact ⟨hq₀, sub_nonneg.mp hq₁, (hcompare T hT).1, (hcompare T hT).2, hc.1, hc.2⟩

private lemma diagonal_quantum (m M q : ℝ) (hm : 0 ≤ m) (hmM : m ≤ M) (hM : M ≤ 1)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    ∃ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (E T : Matrix (Fin 2) (Fin 2) ℂ),
      ρ.PosSemidef ∧ ρ.trace.re = 1 ∧
      E.PosSemidef ∧ ((1 : Matrix (Fin 2) (Fin 2) ℂ) - E).PosSemidef ∧
      (E - m • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef ∧
      (M • (1 : Matrix (Fin 2) (Fin 2) ℂ) - E).PosSemidef ∧
      T.PosSemidef ∧ ((1 : Matrix (Fin 2) (Fin 2) ℂ) - T).PosSemidef ∧
      expectation ρ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ T) = q ∧
      expectation ρ (E ⊗ₖ T) = M * q ∧
      expectation ρ (E ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = M * q + m * (1 - q) := by
  let r : Fin 2 × Fin 2 → ℂ := fun (i, j) =>
    if i = 0 ∧ j = 0 then ((1 - q : ℝ) : ℂ)
    else if i = 1 ∧ j = 1 then (q : ℂ) else 0
  let e : Fin 2 → ℂ := fun i => if i = 0 then (m : ℂ) else (M : ℂ)
  let t : Fin 2 → ℂ := fun i => if i = 0 then 0 else 1
  refine ⟨diagonal r, diagonal e, diagonal t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply PosSemidef.diagonal
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [r, Complex.le_def, hq₁, hq]
  · simp [r, Fintype.sum_prod_type, Fin.sum_univ_two]
  · apply PosSemidef.diagonal
    intro a
    fin_cases a <;> simp [e, hm, hm.trans hmM]
  · rw [← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
    intro a
    fin_cases a <;> simp [e, Complex.le_def, hmM.trans hM, hM]
  · rw [← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro a
    fin_cases a <;> simp [e, Complex.le_def, hmM]
  · rw [← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro a
    fin_cases a <;> simp [e, Complex.le_def, hmM]
  · apply PosSemidef.diagonal
    intro a
    fin_cases a <;> simp [t]
  · rw [← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
    intro a
    fin_cases a <;> simp [t]
  all_goals
    simp [← diagonal_one, diagonal_kronecker_diagonal, expectation, trace_diagonal,
      Fintype.sum_prod_type, Fin.sum_univ_two, r, e, t, Complex.mul_re, add_comm]

end ConditionalBias

open ConditionalBias in
theorem OMA.solution : type_of% @OMA.S_mo_512942.main := by
  refine ⟨?_, all_success, from_quantum, diagonal_quantum⟩
  intro m M p _ hmM hp hmp hpM
  exact ⟨fun q a => absolute_bound m M p q a hmM hp hmp hpM,
    fixed_attained m M p hmM hp hmp hpM⟩
