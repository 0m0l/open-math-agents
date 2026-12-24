import OMAStatements.S_mo_165649
import Mathlib
open OMA.S_mo_165649
namespace OMA_H_O
lemma mem_inv {n : ℕ} (w : Equiv.Perm (Fin n)) (a : Fin n × Fin n) :
    a ∈ invSet w ↔ a.1 < a.2 ∧ w a.2 < w a.1 := by
  simp [invSet, posRoots]

lemma p1 (K : Type) [Field K] (x : K) (hx : x ≠ 0) :
      (!![(0 : K), -1; 1, 0] : Matrix (Fin 2) (Fin 2) K) * !![1, x; 0, 1] =
        !![x⁻¹, -1; 0, x] * !![1, 0; x⁻¹, 1] ∧
      (!![x⁻¹, -1; 0, x] : Matrix (Fin 2) (Fin 2) K).det = 1 ∧
      (!![1, 0; x⁻¹, 1] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx]
  · simp [Matrix.det_fin_two, hx]
  · simp [Matrix.det_fin_two]

lemma p2 (p : ℕ) (hp : 2 ≤ p) (z : ℂ) (hz : ‖z‖ < 1) :
      1 + (∑' k : ℕ, ((p : ℂ) ^ (k + 1) * (1 - (p : ℂ)⁻¹)) * ((p : ℂ)⁻¹) ^ (k + 1) * z ^ (k + 1)) =
        (1 - (p : ℂ)⁻¹ * z) / (1 - z) ∧
      (1 - (p : ℂ)⁻¹ * z) / (1 - z) = eulerFac z / eulerFac ((p : ℂ)⁻¹ * z) := by
  have hp0 : (p : ℂ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  have hz1 : 1 - z ≠ 0 := by
    intro h
    have : z = 1 := (sub_eq_zero.mp h).symm
    rw [this] at hz
    simp at hz
  constructor
  · have h : ∀ k : ℕ, ((p : ℂ) ^ (k + 1) * (1 - (p : ℂ)⁻¹)) * ((p : ℂ)⁻¹) ^ (k + 1) * z ^ (k + 1)
        = ((1 - (p : ℂ)⁻¹) * z) * z ^ k := by
      intro k
      have h1 : (p : ℂ) ^ (k + 1) * ((p : ℂ)⁻¹) ^ (k + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hp0, one_pow]
      calc _ = ((p : ℂ) ^ (k + 1) * ((p : ℂ)⁻¹) ^ (k + 1)) * ((1 - (p : ℂ)⁻¹) * z ^ (k+1)) := by ring
        _ = _ := by rw [h1]; ring
    rw [tsum_congr h, tsum_mul_left, tsum_geometric_of_norm_lt_one hz]
    generalize (p : ℂ)⁻¹ = q
    field_simp
    ring
  · simp [eulerFac, div_eq_mul_inv, mul_comm]

lemma p3 (n : ℕ) (w₁ w₂ : Equiv.Perm (Fin n)) (p : ℕ) (χ : Fin n × Fin n → ℂ)
      (H : ∀ α ∈ invSet w₁, w₂ (w₁ α.1) > w₂ (w₁ α.2)) :
      (invSet (w₂ * w₁) =
        invSet w₁ ∪ (invSet w₂).image (fun β ↦ (w₁⁻¹ β.1, w₁⁻¹ β.2)) ∧
      Disjoint (invSet w₁) ((invSet w₂).image (fun β ↦ (w₁⁻¹ β.1, w₁⁻¹ β.2))) ∧
      gkFactor p (w₂ * w₁) χ = gkFactor p w₁ χ * gkFactor p w₂ (weylAct w₁ χ)) := by
  have A : invSet (w₂ * w₁) =
        invSet w₁ ∪ (invSet w₂).image (fun β ↦ (w₁⁻¹ β.1, w₁⁻¹ β.2)) := by
    ext ⟨i, j⟩
    rw [Finset.mem_union, Finset.mem_image, mem_inv, mem_inv]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy (w₁ i) (w₁ j) with h | h | h
      · right
        exact ⟨(w₁ i, w₁ j), (mem_inv _ _).2 ⟨h, h2⟩, by simp⟩
      · exact absurd (w₁.injective h) (ne_of_lt h1)
      · exact Or.inl ⟨h1, h⟩
    · rintro (h | ⟨⟨a, b⟩, h, e⟩)
      · exact ⟨h.1, H (i, j) ((mem_inv _ _).2 h)⟩
      · obtain ⟨h1, h2⟩ := (mem_inv _ _).1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        dsimp only at h1 h2 ⊢
        refine ⟨?_, by simpa using h2⟩
        by_contra hc
        have hne : w₁⁻¹ b ≠ w₁⁻¹ a := fun e => (ne_of_gt h1) (w₁⁻¹.injective e)
        have hl := lt_of_le_of_ne (not_lt.1 hc) hne
        have := H (w₁⁻¹ b, w₁⁻¹ a) ((mem_inv _ _).2 ⟨hl, by simpa using h1⟩)
        simp at this
        exact lt_asymm this h2
  have B : Disjoint (invSet w₁) ((invSet w₂).image (fun β ↦ (w₁⁻¹ β.1, w₁⁻¹ β.2))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨⟨a, b⟩, h, rfl⟩ := Finset.mem_image.1 hx'
    have h1 := ((mem_inv _ _).1 h).1
    have h2 := ((mem_inv _ _).1 hx).2
    simp at h1 h2
    exact lt_asymm h1 h2
  refine ⟨A, B, ?_⟩
  unfold gkFactor
  rw [A, Finset.prod_union B, Finset.prod_image]
  · rfl
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (w₁⁻¹.injective e1) (w₁⁻¹.injective e2)

lemma p4 (n : ℕ) (bP bQ : Fin n → ℕ) (w : Equiv.Perm (Fin n))
      (mP : Monotone bP) (mQ : Monotone bQ)
      (hQ : ∀ i j : Fin n, i < j → bQ i = bQ j → w i < w j)
      (hP : ∀ i j : Fin n, i < j → bP i = bP j → w⁻¹ i < w⁻¹ j) :
      parDiffRoots bP bQ w = invSet w := by
  ext ⟨i, j⟩
  rw [mem_inv]
  simp only [parDiffRoots, unipRoots, posRoots, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, not_le.1 fun h => absurd (mP h) (not_le.2 h3)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, lt_of_le_of_ne (mQ h1.le) fun e => lt_asymm h2 (hQ _ _ h1 e)⟩,
      lt_of_le_of_ne (mP h2.le) fun e => ?_⟩
    have := hP _ _ h2 e
    simp at this
    exact lt_asymm h1 this

lemma p5 (p : ℕ) (hp : 2 ≤ p) :
      gkFactor p (Fin.revPerm (n := 2)) (fun α ↦ ((p : ℂ)⁻¹) ^ (α.2.val - α.1.val)) =
        1 + (p : ℂ)⁻¹ ∧
      gkFactor p (Fin.revPerm (n := 3)) (fun α ↦ ((p : ℂ)⁻¹) ^ (α.2.val - α.1.val)) =
        (1 + (p : ℂ)⁻¹) * (1 + (p : ℂ)⁻¹ + ((p : ℂ)⁻¹) ^ 2) := by
  have e2 : invSet (Fin.revPerm (n := 2)) = {(0, 1)} := by decide
  have e3 : invSet (Fin.revPerm (n := 3)) = {(0, 1), (0, 2), (1, 2)} := by decide
  have h1 : 1 - (p : ℂ)⁻¹ ≠ 0 := by
    intro h
    have h' : (p : ℂ) = 1 := inv_eq_one.1 (sub_eq_zero.1 h).symm
    have : p = 1 := by exact_mod_cast h'
    omega
  have h2 : 1 + (p : ℂ)⁻¹ ≠ 0 := by
    have h : (0 : ℝ) < 1 + (p : ℝ)⁻¹ := by positivity
    intro h0
    have h4 : ((1 + (p : ℝ)⁻¹ : ℝ) : ℂ) = 0 := by push_cast; exact h0
    exact h.ne' (Complex.ofReal_eq_zero.1 h4)
  unfold gkFactor
  rw [e2, e3, Finset.prod_singleton, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  have v1 : ((1 : Fin 2)).val - ((0 : Fin 2)).val = 1 := rfl
  have v2 : ((1 : Fin 3)).val - ((0 : Fin 3)).val = 1 := rfl
  have v3 : ((2 : Fin 3)).val - ((0 : Fin 3)).val = 2 := rfl
  have v4 : ((2 : Fin 3)).val - ((1 : Fin 3)).val = 1 := rfl
  simp only [v1, v2, v3, v4]
  generalize (p : ℂ)⁻¹ = q at *
  have a1 : (1 - q * q ^ 1) / (1 - q ^ 1) = 1 + q := by
    rw [pow_one, div_eq_iff h1]; ring
  have h3 : 1 - q ^ 2 ≠ 0 := by
    have : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  refine ⟨a1, ?_⟩
  rw [a1, div_mul_eq_mul_div, mul_div_assoc', div_eq_iff h3]
  ring
end OMA_H_O
theorem OMA.solution : type_of% @OMA.S_mo_165649.main := by
  refine ⟨fun K _ x hx => OMA_H_O.p1 K x hx, OMA_H_O.p2, OMA_H_O.p3, ?_, OMA_H_O.p5⟩
  intro n bP bQ w a b c d
  have h := OMA_H_O.p4 n bP bQ w a b c d
  exact ⟨h, fun p χ => by rw [h]; rfl⟩
