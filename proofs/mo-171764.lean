import OMAStatements.S_mo_171764
import Mathlib

namespace OMA_Helpers
open Matrix

lemma tr_eq {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℂ) :
    (Zᴴ * Z).trace.re = ∑ j, ∑ i, ‖Z i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp

lemma tr_nonneg {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ (Zᴴ * Z).trace.re := by
  rw [tr_eq]; positivity

lemma tr_zero {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℂ) (h : (Zᴴ * Z).trace.re = 0) : Z = 0 := by
  rw [tr_eq] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h j (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h1 i (Finset.mem_univ _)
  simpa using h2

lemma tr_sq_le {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℂ) :
    ((Zᴴ * Z) ^ 2).trace.re ≤ (Zᴴ * Z).trace.re ^ 2 := by
  have h : (Zᴴ * Z) ^ 2 = (Zᴴ * Z)ᴴ * (Zᴴ * Z) := by simp [pow_two]
  rw [h, tr_eq (Zᴴ * Z), tr_eq Z, pow_two (∑ j, ∑ i, ‖Z i j‖ ^ 2), Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(Zᴴ * Z) i j‖ ≤ ∑ k, ‖Z k j‖ * ‖Z k i‖ := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  calc _ ≤ (∑ k, ‖Z k j‖ * ‖Z k i‖) ^ 2 := by gcongr
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma tr_shift {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℂ) (t : ℝ) :
    ((Zᴴ * Z - (t : ℂ) • 1)ᴴ * (Zᴴ * Z - (t : ℂ) • 1)).trace.re =
      ((Zᴴ * Z) ^ 2).trace.re - 2 * t * (Zᴴ * Z).trace.re + n * t ^ 2 := by
  have h : (Zᴴ * Z - (t : ℂ) • 1)ᴴ * (Zᴴ * Z - (t : ℂ) • 1) =
      (Zᴴ * Z) ^ 2 - ((2 * t : ℝ) : ℂ) • (Zᴴ * Z) + ((t ^ 2 : ℝ) : ℂ) • 1 := by
    have : (Zᴴ * Z - (t : ℂ) • 1)ᴴ = Zᴴ * Z - (t : ℂ) • 1 := by
      simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
    rw [this]
    generalize Zᴴ * Z = H
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, pow_two]
    push_cast
    module
  rw [h, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Complex.add_re, Complex.sub_re, smul_eq_mul, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  simp [mul_comm]

lemma part1 {p q : ℕ} (hq : 1 ≤ q) (Z : Matrix (Fin p) (Fin q) ℂ) (hZ : Z ≠ 0) :
        0 < (Zᴴ * Z).trace.re ∧
        -1 ≤ -((Zᴴ * Z) ^ 2).trace.re / (Zᴴ * Z).trace.re ^ 2 ∧
        -((Zᴴ * Z) ^ 2).trace.re / (Zᴴ * Z).trace.re ^ 2 ≤ -(1 : ℝ) / q ∧
        (-((Zᴴ * Z) ^ 2).trace.re / (Zᴴ * Z).trace.re ^ 2 = -(1 : ℝ) / q ↔
          ∃ c : ℝ, 0 < c ∧ Zᴴ * Z = (c : ℂ) • 1) := by
  have hpos : 0 < (Zᴴ * Z).trace.re :=
    lt_of_le_of_ne (tr_nonneg Z) fun h => hZ (tr_zero Z h.symm)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hle := tr_sq_le Z
  have hs := tr_shift Z ((Zᴴ * Z).trace.re / q)
  have hn := tr_nonneg (Zᴴ * Z - (((Zᴴ * Z).trace.re / q : ℝ) : ℂ) • 1)
  have hz := tr_zero (Zᴴ * Z - (((Zᴴ * Z).trace.re / q : ℝ) : ℂ) • 1)
  have hc : ∀ c : ℝ, Zᴴ * Z = (c : ℂ) • 1 →
      ((Zᴴ * Z) ^ 2).trace.re = q * c ^ 2 ∧ (Zᴴ * Z).trace.re = q * c := by
    intro c h
    rw [h]
    constructor
    · rw [smul_pow, one_pow, Matrix.trace_smul, Matrix.trace_one, ← Complex.ofReal_pow,
        smul_eq_mul, Complex.re_ofReal_mul]
      simp [mul_comm]
    · rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.re_ofReal_mul]
      simp [mul_comm]
  rw [hs] at hn hz
  set T := (Zᴴ * Z).trace.re with hT
  set S := ((Zᴴ * Z) ^ 2).trace.re with hS
  have e : S - 2 * (T / q) * T + q * (T / q) ^ 2 = S - T ^ 2 / q := by field_simp; ring
  rw [e] at hn hz
  have hT2 : 0 < T ^ 2 := by positivity
  refine ⟨hpos, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hT2]; linarith
  · rw [div_le_iff₀ hT2]
    have : -(1 : ℝ) / q * T ^ 2 = - (T ^ 2 / q) := by ring
    linarith
  · constructor
    · intro h
      rw [div_eq_iff hT2.ne'] at h
      have : -(1 : ℝ) / q * T ^ 2 = - (T ^ 2 / q) := by ring
      exact ⟨T / q, by positivity, sub_eq_zero.1 (hz (by linarith))⟩
    · rintro ⟨c, hc0, h⟩
      obtain ⟨h1, h2⟩ := hc c h
      rw [h1, h2]
      field_simp

lemma fwd {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℂ) (hli : LinearIndependent ℂ ![A, B])
    (h : ∀ x y : ℂ, x • A + y • B ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ (x • A + y • B)ᴴ * (x • A + y • B) = (c : ℂ) • 1) : 2 * q ≤ p := by
  rw [LinearIndependent.pair_iff] at hli
  have h' : ∀ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) →
      ∃ c : ℝ, 0 < c ∧ (x • A + y • B)ᴴ * (x • A + y • B) = (c : ℂ) • 1 := by
    intro x y hxy
    refine h x y fun h0 => ?_
    have := hli x y h0
    tauto
  obtain ⟨a, ha, hA⟩ := h' 1 0 (by simp)
  obtain ⟨b, hb, hB⟩ := h' 0 1 (by simp)
  obtain ⟨c, hc, hC⟩ := h' 1 1 (by simp)
  obtain ⟨d, hd, hD⟩ := h' 1 Complex.I (by simp)
  simp only [one_smul, zero_smul, add_zero, zero_add] at hA hB
  simp only [one_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
    Matrix.mul_add, hA, hB, Matrix.smul_mul, Matrix.mul_smul, Complex.star_def, Complex.conj_I,
    smul_smul] at hC hD
  obtain ⟨s, hs⟩ : ∃ s : ℂ, Aᴴ * B = s • 1 := by
    refine ⟨((c - a - b) - Complex.I * (d - a - b)) / 2, ?_⟩
    ext i j
    have h1 := congrFun (congrFun hC i) j
    have h2 := congrFun (congrFun hD i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (1 / 2) * h1 - (Complex.I / 2) * h2 +
      (((Aᴴ * B) i j - (Bᴴ * A) i j) / 2 - Complex.I * b * (1 : Matrix (Fin q) (Fin q) ℂ) i j / 2) * Complex.I_sq
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  obtain ⟨e, he, hE⟩ := h' (-(s / a)) 1 (by simp)
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  set C := -(s / a) • A + (1 : ℂ) • B with hCdef
  have hAC : Aᴴ * C = 0 := by
    rw [hCdef, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hA, hs, smul_smul, one_smul,
      ← add_smul]
    have : -(s / a) * a + s = 0 := by field_simp; ring
    rw [this, zero_smul]
  have hCA : Cᴴ * A = 0 := by
    have := congrArg Matrix.conjTranspose hAC
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] at this
  have hone : Matrix.fromRows ((a : ℂ)⁻¹ • Aᴴ) ((e : ℂ)⁻¹ • Cᴴ) * Matrix.fromCols A C = 1 := by
    rw [Matrix.fromRows_mul_fromCols, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, hA, hE, hAC, hCA, smul_smul, smul_smul, inv_mul_cancel₀ ha',
      inv_mul_cancel₀ he', one_smul, smul_zero, smul_zero, Matrix.fromBlocks_one]
  have hr := Matrix.rank_mul_le_right (Matrix.fromRows ((a : ℂ)⁻¹ • Aᴴ) ((e : ℂ)⁻¹ • Cᴴ))
    (Matrix.fromCols A C)
  rw [hone, Matrix.rank_one] at hr
  have hr2 := hr.trans (Matrix.rank_le_card_height _)
  simp only [Fintype.card_sum, Fintype.card_fin] at hr2
  omega

lemma bwd {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q ≤ p) :
    ∃ A B : Matrix (Fin p) (Fin q) ℂ, LinearIndependent ℂ ![A, B] ∧
      ∀ x y : ℂ, x • A + y • B ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ (x • A + y • B)ᴴ * (x • A + y • B) = (c : ℂ) • 1 := by
  let f : Fin q → Fin p := fun j => ⟨j, by omega⟩
  let g : Fin q → Fin p := fun j => ⟨q + j, by omega⟩
  have hf : ∀ i j, f i = f j ↔ i = j := by intro i j; simp [f, Fin.ext_iff]
  have hg : ∀ i j, g i = g j ↔ i = j := by intro i j; simp [g, Fin.ext_iff]
  have hfg : ∀ i j, f i ≠ g j := by intro i j; simp [f, g, Fin.ext_iff]; omega
  have mk : ∀ u v : Fin q → Fin p, ∀ i j,
      ((Matrix.of fun i j => if i = u j then (1 : ℂ) else 0)ᴴ *
        (Matrix.of fun i j => if i = v j then (1 : ℂ) else 0)) i j =
        if u i = v j then 1 else 0 := by
    intro u v i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (u i)]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  obtain ⟨A, hAd⟩ : ∃ A : Matrix (Fin p) (Fin q) ℂ,
    A = Matrix.of fun i j => if i = f j then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : Matrix (Fin p) (Fin q) ℂ,
    B = Matrix.of fun i j => if i = g j then 1 else 0 := ⟨_, rfl⟩
  have hAA : Aᴴ * A = 1 := by
    ext i j
    rw [hAd, mk, Matrix.one_apply]; simp only [hf]
  have hBB : Bᴴ * B = 1 := by
    ext i j
    rw [hBd, mk, Matrix.one_apply]; simp only [hg]
  have hAB : Aᴴ * B = 0 := by
    ext i j
    rw [hAd, hBd, mk, if_neg (hfg i j)]; rfl
  have hBA : Bᴴ * A = 0 := by
    ext i j
    rw [hAd, hBd, mk, if_neg (hfg j i).symm]; rfl
  have key : ∀ x y : ℂ, (x • A + y • B)ᴴ * (x • A + y • B) =
      ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) • 1 := by
    intro x y
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hAA, hBB, hAB, hBA, smul_zero, add_zero,
      zero_add, smul_smul, ← add_smul]
    congr 1
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj']
    simp [mul_comm]
  refine ⟨A, B, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro x y h
    have h1 := key x y
    rw [h] at h1
    have h2 := congrFun (congrFun h1 ⟨0, hq⟩) ⟨0, hq⟩
    simp only [Matrix.mul_zero, Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h2
    have h3 : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 0 := by exact_mod_cast h2.symm
    constructor
    · rw [← norm_eq_zero]; nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
    · rw [← norm_eq_zero]; nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  · intro x y h
    refine ⟨_, ?_, key x y⟩
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by rintro rfl; simp [hx] at h
      have := norm_pos_iff.2 hy
      positivity
    · have := norm_pos_iff.2 hx
      positivity

end OMA_Helpers

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_171764.main := by
  intro p q hq hqp
  refine ⟨fun Z hZ => OMA_Helpers.part1 hq Z hZ, ?_, ?_⟩
  · rintro ⟨A, B, hli, h⟩
    refine OMA_Helpers.fwd A B hli fun x y hxy => ?_
    exact (OMA_Helpers.part1 hq _ hxy).2.2.2.1
      (h _ (Submodule.mem_span_pair.2 ⟨x, y, rfl⟩) hxy)
  · intro hpq
    obtain ⟨A, B, hli, h⟩ := OMA_Helpers.bwd hq hpq
    refine ⟨A, B, hli, fun Z hZ hZ0 => ?_⟩
    obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 hZ
    exact (OMA_Helpers.part1 hq _ hZ0).2.2.2.2 (h x y hZ0)
