import OMAStatements.S_mo_433468
import Mathlib

/-!
Proof of `OMA.S_mo_433468.main`: minimality, exact shape-operator eigenaction and `‖A‖² = (p+q)/r²`,
Simons stability threshold `p + q ≥ 6` via Hardy's inequality, and the cylinder `C_{3,3} × ℝ`
(minimality, infinite singular locus, radial-axial Jacobi fields, and linearized Euler–Lagrange
operator).
-/

namespace MO433468Aux

open OMA.S_mo_433468

private lemma normSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ normSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma dot_self {n : ℕ} (x : Fin n → ℝ) : dot x x = normSq x := by
  simp only [dot, normSq, sq]

private lemma dot_comm {n : ℕ} (x y : Fin n → ℝ) : dot x y = dot y x := by
  simp only [dot]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma dot_single_right {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    dot x (Pi.single i 1) = x i := by
  simp [dot, Pi.single_apply]

private lemma dot_zero_right {n : ℕ} (x : Fin n → ℝ) : dot x 0 = 0 := by
  simp [dot]

private lemma lawson_geom {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (x : Fin (p + 1) → ℝ) (y : Fin (q + 1) → ℝ) (hx : inLawson x y) :
    0 < normSq x ∧ 0 < normSq y ∧
    0 < Real.sqrt (normSq x + normSq y) ∧
    0 < lawsonDen x y ∧
    lawsonDen x y = Real.sqrt ((p : ℝ) * (q : ℝ)) * Real.sqrt (normSq x + normSq y) ∧
    (lawsonDen x y) ^ 2 = (p : ℝ) * (q : ℝ) * (normSq x + normSq y) ∧
    (lawsonDen x y) ^ 2 = (q : ℝ) ^ 2 * normSq x + (p : ℝ) ^ 2 * normSq y ∧
    ((p : ℝ) + (q : ℝ)) * normSq x = (p : ℝ) * (normSq x + normSq y) ∧
    ((p : ℝ) + (q : ℝ)) * normSq y = (q : ℝ) * (normSq x + normSq y) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hbal : (q : ℝ) * normSq x = (p : ℝ) * normSq y := hx.1
  have hpos : 0 < normSq x + normSq y := hx.2
  have hpx : ((p : ℝ) + (q : ℝ)) * normSq x = (p : ℝ) * (normSq x + normSq y) := by
    linear_combination hbal
  have hpy : ((p : ℝ) + (q : ℝ)) * normSq y = (q : ℝ) * (normSq x + normSq y) := by
    linear_combination -hbal
  have hnsx : 0 < normSq x := by nlinarith
  have hnsy : 0 < normSq y := by nlinarith
  have hr : 0 < Real.sqrt (normSq x + normSq y) := Real.sqrt_pos.mpr hpos
  have hg_arg : (q : ℝ) ^ 2 * normSq x + (p : ℝ) ^ 2 * normSq y =
      (p : ℝ) * (q : ℝ) * (normSq x + normSq y) := by
    linear_combination ((q : ℝ) - (p : ℝ)) * hbal
  have hg_pos : 0 < lawsonDen x y := by
    unfold lawsonDen
    rw [hg_arg]
    exact Real.sqrt_pos.mpr (by positivity)
  have hg_sq1 : (lawsonDen x y) ^ 2 = (q : ℝ) ^ 2 * normSq x + (p : ℝ) ^ 2 * normSq y := by
    unfold lawsonDen
    exact Real.sq_sqrt (by positivity)
  have hg_sq2 : (lawsonDen x y) ^ 2 = (p : ℝ) * (q : ℝ) * (normSq x + normSq y) := by
    rw [hg_sq1, hg_arg]
  have hg_eq : lawsonDen x y =
      Real.sqrt ((p : ℝ) * (q : ℝ)) * Real.sqrt (normSq x + normSq y) := by
    unfold lawsonDen
    rw [hg_arg, Real.sqrt_mul (by positivity)]
  exact ⟨hnsx, hnsy, hr, hg_pos, hg_eq, hg_sq2, hg_sq1, hpx, hpy⟩

/-- Completeness of an orthonormal basis in `Fin n → ℝ`: if `e : Fin n → Fin n → ℝ`
    is orthonormal, then `∑ k, e k a * e k b = if a = b then 1 else 0`. -/
private lemma orthonormal_complete {n : ℕ} (e : Fin n → Fin n → ℝ)
    (horth : ∀ k l, (∑ a : Fin n, e k a * e l a) = if k = l then 1 else 0)
    (a b : Fin n) :
    (∑ k : Fin n, e k a * e k b) = if a = b then 1 else 0 := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of e
  have hMMt : M * M.transpose = 1 := by
    ext k l
    simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    exact horth k l
  have hdet : IsUnit M.det := by
    have h := congrArg Matrix.det hMMt
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact isUnit_iff_exists_inv.mpr ⟨_, h⟩
  have hMt_eq : M.transpose = M⁻¹ := by
    calc M.transpose = 1 * M.transpose := (Matrix.one_mul _).symm
      _ = (M⁻¹ * M) * M.transpose := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = M⁻¹ * (M * M.transpose) := Matrix.mul_assoc _ _ _
      _ = M⁻¹ * 1 := by rw [hMMt]
      _ = M⁻¹ := Matrix.mul_one _
  have hMtM : M.transpose * M = 1 := by rw [hMt_eq, Matrix.nonsing_inv_mul _ hdet]
  have h := congrFun (congrFun hMtM a) b
  simpa [M, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply] using h

private lemma lawson_part {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (x : Fin (p + 1) → ℝ) (y : Fin (q + 1) → ℝ) (hx : inLawson x y) :
    let ν := lawsonNormal x y
    let r := Real.sqrt (normSq x + normSq y)
    let g := lawsonDen x y
    normSq ν.1 + normSq ν.2 = 1 ∧
    g = Real.sqrt ((p : ℝ) * (q : ℝ)) * r ∧
    ((∑ i : Fin (p + 1), (lawsonDNormal x (Pi.single i 1) y 0).1 i) +
     (∑ j : Fin (q + 1), (lawsonDNormal x 0 y (Pi.single j 1)).2 j) = 0) ∧
    lawsonDNormal x x y y = (0, 0) ∧
    (∀ u : Fin (p + 1) → ℝ, dot x u = 0 →
      lawsonDNormal x u y 0 = (fun i => Real.sqrt ((q : ℝ) / (p : ℝ)) / r * u i, 0)) ∧
    (∀ w : Fin (q + 1) → ℝ, dot y w = 0 →
      lawsonDNormal x 0 y w = (0, fun j => -Real.sqrt ((p : ℝ) / (q : ℝ)) / r * w j)) ∧
    (∀ u w, isTangentLawson x u y w →
      dot ν.1 (lawsonDNormal x u y w).1 + dot ν.2 (lawsonDNormal x u y w).2 = 0) ∧
    (∀ e : Fin (p + q + 1) → (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ),
      isOrthonormalTangent x y e →
        ∑ k : Fin (p + q + 1),
          (normSq (lawsonDNormal x (e k).1 y (e k).2).1 +
           normSq (lawsonDNormal x (e k).1 y (e k).2).2) = ((p : ℝ) + (q : ℝ)) / r ^ 2) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hbal : (q : ℝ) * normSq x = (p : ℝ) * normSq y := hx.1
  have hpos : 0 < normSq x + normSq y := hx.2
  obtain ⟨hnsx, hnsy, hr_pos, hg_pos, hg_eq, hg_sq2, hg_sq1, hpx, hpy⟩ :=
    lawson_geom hp hq x y hx
  have hne_g : lawsonDen x y ≠ 0 := hg_pos.ne'
  have hne_r : Real.sqrt (normSq x + normSq y) ≠ 0 := hr_pos.ne'
  have hr_sq : (Real.sqrt (normSq x + normSq y)) ^ 2 = normSq x + normSq y :=
    Real.sq_sqrt hpos.le
  -- (1) Unit normal
  have hunit : normSq (lawsonNormal x y).1 + normSq (lawsonNormal x y).2 = 1 := by
    simp only [lawsonNormal, normSq]
    have h1 : (∑ i : Fin (p + 1), ((q : ℝ) * x i / lawsonDen x y) ^ 2) =
        (q : ℝ) ^ 2 * normSq x / (lawsonDen x y) ^ 2 := by
      simp only [normSq, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : (∑ j : Fin (q + 1), (-(p : ℝ) * y j / lawsonDen x y) ^ 2) =
        (p : ℝ) ^ 2 * normSq y / (lawsonDen x y) ^ 2 := by
      simp only [normSq, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, ← add_div, ← hg_sq1, div_self (pow_ne_zero 2 hne_g)]
  -- (2) Zero divergence (H = 0)
  have hdiv :
      (∑ i : Fin (p + 1), (lawsonDNormal x (Pi.single i 1) y 0).1 i) +
      (∑ j : Fin (q + 1), (lawsonDNormal x 0 y (Pi.single j 1)).2 j) = 0 := by
    have h1 : (∑ i : Fin (p + 1), (lawsonDNormal x (Pi.single i 1) y 0).1 i) =
        ((p : ℝ) + 1) * (q : ℝ) / lawsonDen x y -
        (q : ℝ) ^ 3 * normSq x / (lawsonDen x y) ^ 3 := by
      simp only [lawsonDNormal, dot_single_right, dot_zero_right, Pi.single_eq_same,
        mul_zero, add_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      congr 1
      · ring
      · simp only [normSq, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : (∑ j : Fin (q + 1), (lawsonDNormal x 0 y (Pi.single j 1)).2 j) =
        -((q : ℝ) + 1) * (p : ℝ) / lawsonDen x y +
        (p : ℝ) ^ 3 * normSq y / (lawsonDen x y) ^ 3 := by
      simp only [lawsonDNormal, dot_single_right, dot_zero_right, Pi.single_eq_same,
        mul_zero, zero_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      congr 1
      · ring
      · simp only [normSq, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]
    field_simp [hne_g]
    linear_combination ((q : ℝ) - (p : ℝ)) * hg_sq1 - (p : ℝ) * (q : ℝ) * hbal
  -- (3) Radial vector killed
  have hrad : lawsonDNormal x x y y = (0, 0) := by
    apply Prod.ext
    · ext i
      simp only [lawsonDNormal, dot_self, Pi.zero_apply]
      rw [← hg_sq1]
      field_simp [hne_g]; ring
    · ext j
      simp only [lawsonDNormal, dot_self, Pi.zero_apply]
      rw [← hg_sq1]
      field_simp [hne_g]; ring
  -- (4) Action on x⊥ × {0}
  have hq_div : (q : ℝ) / lawsonDen x y =
      Real.sqrt ((q : ℝ) / (p : ℝ)) / Real.sqrt (normSq x + normSq y) := by
    rw [hg_eq, Real.sqrt_mul hpR.le, Real.sqrt_div hqR.le]
    have hsp : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpR).ne'
    have hsq : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqR).ne'
    field_simp [hsp, hsq, hne_r]
    rw [Real.sq_sqrt hqR.le]
  have hp_div : (p : ℝ) / lawsonDen x y =
      Real.sqrt ((p : ℝ) / (q : ℝ)) / Real.sqrt (normSq x + normSq y) := by
    rw [hg_eq, Real.sqrt_mul hpR.le, Real.sqrt_div hpR.le]
    have hsp : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpR).ne'
    have hsq : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqR).ne'
    field_simp [hsp, hsq, hne_r]
    rw [Real.sq_sqrt hpR.le]
  have hact_x : ∀ u : Fin (p + 1) → ℝ, dot x u = 0 →
      lawsonDNormal x u y 0 =
        (fun i => Real.sqrt ((q : ℝ) / (p : ℝ)) / Real.sqrt (normSq x + normSq y) * u i, 0) := by
    intro u hu
    apply Prod.ext
    · ext i
      simp only [lawsonDNormal, hu, dot_zero_right, mul_zero, add_zero, zero_div, sub_zero]
      rw [← hq_div]; ring
    · ext j
      simp [lawsonDNormal, hu, dot_zero_right]
  -- (5) Action on {0} × y⊥
  have hact_y : ∀ w : Fin (q + 1) → ℝ, dot y w = 0 →
      lawsonDNormal x 0 y w =
        (0, fun j => -Real.sqrt ((p : ℝ) / (q : ℝ)) / Real.sqrt (normSq x + normSq y) * w j) := by
    intro w hw
    apply Prod.ext
    · ext i
      simp [lawsonDNormal, hw, dot_zero_right]
    · ext j
      simp only [lawsonDNormal, hw, dot_zero_right, mul_zero, add_zero, zero_div]
      rw [show -(p : ℝ) * w j / lawsonDen x y = -((p : ℝ) / lawsonDen x y) * w j by ring, hp_div]
      ring
  -- (6) Preserves tangent space
  have htgt : ∀ u w, isTangentLawson x u y w →
      dot (lawsonNormal x y).1 (lawsonDNormal x u y w).1 +
      dot (lawsonNormal x y).2 (lawsonDNormal x u y w).2 = 0 := by
    intro u w _
    set dg := ((q : ℝ) ^ 2 * dot x u + (p : ℝ) ^ 2 * dot y w) / (lawsonDen x y) ^ 3
    have h1 : dot (lawsonNormal x y).1 (lawsonDNormal x u y w).1 =
        (q : ℝ) ^ 2 * dot x u / (lawsonDen x y) ^ 2 - (q : ℝ) ^ 2 * normSq x / lawsonDen x y * dg := by
      change (∑ i, (q : ℝ) * x i / lawsonDen x y * ((q : ℝ) * u i / lawsonDen x y - (q : ℝ) * x i * dg)) = _
      have heq : ∀ i, (q : ℝ) * x i / lawsonDen x y * ((q : ℝ) * u i / lawsonDen x y - (q : ℝ) * x i * dg) =
          (q : ℝ) ^ 2 * (x i * u i) / (lawsonDen x y) ^ 2 - (q : ℝ) ^ 2 * x i ^ 2 / lawsonDen x y * dg :=
        fun i => by ring
      simp_rw [heq, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
      rfl
    have h2 : dot (lawsonNormal x y).2 (lawsonDNormal x u y w).2 =
        (p : ℝ) ^ 2 * dot y w / (lawsonDen x y) ^ 2 - (p : ℝ) ^ 2 * normSq y / lawsonDen x y * dg := by
      change (∑ j, -(p : ℝ) * y j / lawsonDen x y * (-(p : ℝ) * w j / lawsonDen x y + (p : ℝ) * y j * dg)) = _
      have heq : ∀ j, -(p : ℝ) * y j / lawsonDen x y * (-(p : ℝ) * w j / lawsonDen x y + (p : ℝ) * y j * dg) =
          (p : ℝ) ^ 2 * (y j * w j) / (lawsonDen x y) ^ 2 - (p : ℝ) ^ 2 * y j ^ 2 / lawsonDen x y * dg :=
        fun j => by ring
      simp_rw [heq, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
      rfl
    rw [h1, h2]
    dsimp only [dg]
    field_simp [hne_g]
    linear_combination ((q : ℝ) ^ 2 * dot x u + (p : ℝ) ^ 2 * dot y w) * hg_sq1
  -- (7) Exact squared norm ‖A‖² = (p + q) / r² for any orthonormal tangent basis
  have hnormA : ∀ e : Fin (p + q + 1) → (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ),
      isOrthonormalTangent x y e →
        ∑ k : Fin (p + q + 1),
          (normSq (lawsonDNormal x (e k).1 y (e k).2).1 +
           normSq (lawsonDNormal x (e k).1 y (e k).2).2) =
            ((p : ℝ) + (q : ℝ)) / (Real.sqrt (normSq x + normSq y)) ^ 2 := by
    intro e ⟨het, heo⟩
    let n : ℕ := p + q + 2
    -- Pack (u, w) ∈ ℝ^{p+1} × ℝ^{q+1} into Fin n → ℝ
    let pack : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) → Fin n → ℝ := fun v idx =>
      if h : idx.val < p + 1 then v.1 ⟨idx.val, h⟩
      else v.2 ⟨idx.val - (p + 1), by omega⟩
    have hpack_dot : ∀ v w : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ),
        (∑ idx : Fin n, pack v idx * pack w idx) = dot v.1 w.1 + dot v.2 w.2 := by
      intro v w
      let eIdx : Fin (p + 1) ⊕ Fin (q + 1) ≃ Fin n :=
        { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun j => ⟨p + 1 + j.val, by omega⟩)
          invFun := fun idx =>
            if h : idx.val < p + 1 then Sum.inl ⟨idx.val, h⟩
            else Sum.inr ⟨idx.val - (p + 1), by omega⟩
          left_inv := fun s => by
            cases s with
            | inl i => simp [i.isLt]
            | inr j =>
              have h : ¬ (p + 1 + j.val < p + 1) := by omega
              simp [h]
          right_inv := fun idx => by
            by_cases h : idx.val < p + 1
            · simp [h]
            · simp only [h, ↓reduceDIte, Sum.elim_inr]
              apply Fin.ext; dsimp only; omega }
      rw [← Equiv.sum_comp eIdx, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        change pack v ⟨i.val, _⟩ * pack w ⟨i.val, _⟩ = v.1 i * w.1 i
        dsimp only [pack]; rw [dif_pos i.isLt, dif_pos i.isLt]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have h : ¬ (p + 1 + j.val < p + 1) := by omega
        change pack v ⟨p + 1 + j.val, _⟩ * pack w ⟨p + 1 + j.val, _⟩ = v.2 j * w.2 j
        dsimp only [pack]; rw [dif_neg h, dif_neg h]
        have hj : (⟨p + 1 + j.val - (p + 1), by omega⟩ : Fin (q + 1)) = j := Fin.ext (by dsimp only; omega)
        simp
    -- Complete orthonormal basis by appending ν
    let f : Fin n → Fin n → ℝ := fun a =>
      if h : a.val < p + q + 1 then pack (e ⟨a.val, h⟩) else pack (lawsonNormal x y)
    have hf_orth : ∀ a b : Fin n, (∑ idx : Fin n, f a idx * f b idx) = if a = b then 1 else 0 := by
      intro a b
      by_cases ha : a.val < p + q + 1 <;> by_cases hb : b.val < p + q + 1
      · simp only [f, ha, hb, ↓reduceDIte, hpack_dot]
        rw [heo ⟨a.val, ha⟩ ⟨b.val, hb⟩]
        have heq : (⟨a.val, ha⟩ : Fin (p + q + 1)) = ⟨b.val, hb⟩ ↔ a = b := by
          simp [Fin.ext_iff]
        simp [heq]
      · simp only [f, ha, hb, ↓reduceDIte, hpack_dot]
        have hne : a ≠ b := fun h => hb (h ▸ ha)
        simp only [hne, ↓reduceIte]
        have htk : (q : ℝ) * dot x (e ⟨a.val, ha⟩).1 = (p : ℝ) * dot y (e ⟨a.val, ha⟩).2 :=
          het ⟨a.val, ha⟩
        have h1 : dot (e ⟨a.val, ha⟩).1 (lawsonNormal x y).1 =
            (q : ℝ) * dot x (e ⟨a.val, ha⟩).1 / lawsonDen x y := by
          simp only [lawsonNormal, dot, Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
        have h2 : dot (e ⟨a.val, ha⟩).2 (lawsonNormal x y).2 =
            -(p : ℝ) * dot y (e ⟨a.val, ha⟩).2 / lawsonDen x y := by
          simp only [lawsonNormal, dot, Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1, h2]; field_simp [hne_g]; linear_combination htk
      · simp only [f, ha, hb, ↓reduceDIte, hpack_dot]
        have hne : a ≠ b := fun h => ha (h ▸ hb)
        simp only [hne, ↓reduceIte]
        have htk : (q : ℝ) * dot x (e ⟨b.val, hb⟩).1 = (p : ℝ) * dot y (e ⟨b.val, hb⟩).2 :=
          het ⟨b.val, hb⟩
        have h1 : dot (lawsonNormal x y).1 (e ⟨b.val, hb⟩).1 =
            (q : ℝ) * dot x (e ⟨b.val, hb⟩).1 / lawsonDen x y := by
          simp only [lawsonNormal, dot, Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
        have h2 : dot (lawsonNormal x y).2 (e ⟨b.val, hb⟩).2 =
            -(p : ℝ) * dot y (e ⟨b.val, hb⟩).2 / lawsonDen x y := by
          simp only [lawsonNormal, dot, Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1, h2]; field_simp [hne_g]; linear_combination htk
      · have hab : a = b := Fin.ext (by omega)
        simp only [f, hb, ↓reduceDIte, hpack_dot, hab, ↓reduceIte, dot_self]
        exact hunit
    -- Parseval for any vector v ∈ ℝ^{p+1} × ℝ^{q+1}:
    -- ∑ k, ⟨e k, v⟩² = ‖v‖² - ⟨ν, v⟩²
    have hparseval : ∀ v : (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ),
        (∑ k : Fin (p + q + 1), (dot (e k).1 v.1 + dot (e k).2 v.2) ^ 2) =
          (normSq v.1 + normSq v.2) -
          (dot (lawsonNormal x y).1 v.1 + dot (lawsonNormal x y).2 v.2) ^ 2 := by
      intro v
      have hsum_all :
          (∑ a : Fin n, (∑ idx : Fin n, f a idx * pack v idx) ^ 2) =
            ∑ idx : Fin n, (pack v idx) ^ 2 := by
        calc (∑ a : Fin n, (∑ idx : Fin n, f a idx * pack v idx) ^ 2)
            = ∑ a : Fin n, ∑ idx₁ : Fin n, ∑ idx₂ : Fin n,
                f a idx₁ * f a idx₂ * (pack v idx₁ * pack v idx₂) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun idx₁ _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun idx₂ _ => by ring
          _ = ∑ idx₁ : Fin n, ∑ idx₂ : Fin n,
                (∑ a : Fin n, f a idx₁ * f a idx₂) * (pack v idx₁ * pack v idx₂) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun idx₁ _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun idx₂ _ => by rw [Finset.sum_mul]
          _ = ∑ idx₁ : Fin n, ∑ idx₂ : Fin n,
                (if idx₁ = idx₂ then (1 : ℝ) else 0) * (pack v idx₁ * pack v idx₂) := by
              refine Finset.sum_congr rfl fun idx₁ _ =>
                Finset.sum_congr rfl fun idx₂ _ => by rw [orthonormal_complete f hf_orth]
          _ = ∑ idx : Fin n, (pack v idx) ^ 2 := by
              refine Finset.sum_congr rfl fun idx _ => ?_
              simp [sq]
      rw [show (∑ idx : Fin n, (pack v idx) ^ 2) = normSq v.1 + normSq v.2 by
        have h := hpack_dot v v; rw [dot_self, dot_self] at h
        rw [← h]; exact Finset.sum_congr rfl fun idx _ => by ring] at hsum_all
      rw [Fin.sum_univ_castSucc] at hsum_all
      have hinit : (∑ k : Fin (p + q + 1),
          (∑ idx : Fin n, f (Fin.castSucc k) idx * pack v idx) ^ 2) =
          ∑ k : Fin (p + q + 1), (dot (e k).1 v.1 + dot (e k).2 v.2) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : (Fin.castSucc k).val < p + q + 1 := k.isLt
        simp only [f, hk, ↓reduceDIte, hpack_dot]
        rfl
      have hlast : (∑ idx : Fin n, f (Fin.last (p + q + 1)) idx * pack v idx) ^ 2 =
          (dot (lawsonNormal x y).1 v.1 + dot (lawsonNormal x y).2 v.2) ^ 2 := by
        have hnl : ¬ (Fin.last (p + q + 1)).val < p + q + 1 := by simp
        simp only [f, hnl, ↓reduceDIte, hpack_dot]
      rw [hinit, hlast] at hsum_all
      linarith
    -- Compute ∑_k ‖(e k).1‖², ∑_k ‖(e k).2‖², ∑_k (dot x (e k).1)², ∑_k (dot y (e k).2)²
    have hP1 : (∑ k : Fin (p + q + 1), normSq (e k).1) =
        ((p : ℝ) + 1) - (q : ℝ) ^ 2 * normSq x / (lawsonDen x y) ^ 2 := by
      have : (∑ k : Fin (p + q + 1), normSq (e k).1) =
          ∑ i : Fin (p + 1), ∑ k : Fin (p + q + 1),
            (dot (e k).1 (Pi.single i 1) + dot (e k).2 0) ^ 2 := by
        simp only [normSq, dot_single_right, dot_zero_right, add_zero]
        exact Finset.sum_comm
      rw [this]
      have hterm : ∀ i : Fin (p + 1),
          (∑ k : Fin (p + q + 1), (dot (e k).1 (Pi.single i 1) + dot (e k).2 0) ^ 2) =
            1 - ((q : ℝ) * x i / lawsonDen x y) ^ 2 := by
        intro i
        rw [hparseval (Pi.single i 1, 0)]
        simp [normSq, dot_single_right, dot_zero_right, lawsonNormal, Pi.single_apply]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      congr 1
      simp only [normSq, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hP2 : (∑ k : Fin (p + q + 1), normSq (e k).2) =
        ((q : ℝ) + 1) - (p : ℝ) ^ 2 * normSq y / (lawsonDen x y) ^ 2 := by
      have : (∑ k : Fin (p + q + 1), normSq (e k).2) =
          ∑ j : Fin (q + 1), ∑ k : Fin (p + q + 1),
            (dot (e k).1 0 + dot (e k).2 (Pi.single j 1)) ^ 2 := by
        simp only [normSq, dot_single_right, dot_zero_right, zero_add]
        exact Finset.sum_comm
      rw [this]
      have hterm : ∀ j : Fin (q + 1),
          (∑ k : Fin (p + q + 1), (dot (e k).1 0 + dot (e k).2 (Pi.single j 1)) ^ 2) =
            1 - (-(p : ℝ) * y j / lawsonDen x y) ^ 2 := by
        intro j
        rw [hparseval (0, Pi.single j 1)]
        simp [normSq, dot_single_right, dot_zero_right, lawsonNormal, Pi.single_apply]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      congr 1
      simp only [normSq, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hSx : (∑ k : Fin (p + q + 1), (dot x (e k).1) ^ 2) =
        normSq x - ((q : ℝ) * normSq x / lawsonDen x y) ^ 2 := by
      have h := hparseval (x, 0)
      have hl : (∑ k : Fin (p + q + 1), (dot (e k).1 x + dot (e k).2 0) ^ 2) =
          ∑ k : Fin (p + q + 1), (dot x (e k).1) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by rw [dot_zero_right, add_zero, dot_comm]
      have hνx : dot (lawsonNormal x y).1 x = (q : ℝ) * normSq x / lawsonDen x y := by
        simp only [lawsonNormal, dot, normSq, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hl, dot_zero_right, add_zero, show normSq (0 : Fin (q + 1) → ℝ) = 0 by simp [normSq],
        add_zero, hνx] at h
      exact h
    have hSy : (∑ k : Fin (p + q + 1), (dot y (e k).2) ^ 2) =
        normSq y - (-(p : ℝ) * normSq y / lawsonDen x y) ^ 2 := by
      have h := hparseval (0, y)
      have hl : (∑ k : Fin (p + q + 1), (dot (e k).1 0 + dot (e k).2 y) ^ 2) =
          ∑ k : Fin (p + q + 1), (dot y (e k).2) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by rw [dot_zero_right, zero_add, dot_comm]
      have hνy : dot (lawsonNormal x y).2 y = -(p : ℝ) * normSq y / lawsonDen x y := by
        simp only [lawsonNormal, dot, normSq, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hl, dot_zero_right, zero_add, show normSq (0 : Fin (p + 1) → ℝ) = 0 by simp [normSq],
        zero_add, hνy] at h
      exact h
    -- Express ‖Dν(e k)‖² pointwise in terms of ‖(e k).1‖², ‖(e k).2‖², (dot x (e k).1)², (dot y (e k).2)²
    have hpt : ∀ k : Fin (p + q + 1),
        normSq (lawsonDNormal x (e k).1 y (e k).2).1 +
        normSq (lawsonDNormal x (e k).1 y (e k).2).2 =
          ((q : ℝ) / lawsonDen x y) ^ 2 * (normSq (e k).1 - (dot x (e k).1) ^ 2 / normSq x) +
          ((p : ℝ) / lawsonDen x y) ^ 2 * (normSq (e k).2 - (dot y (e k).2) ^ 2 / normSq y) := by
      intro k
      have htk : (q : ℝ) * dot x (e k).1 = (p : ℝ) * dot y (e k).2 := het k
      let c : ℝ := (q : ℝ) * dot x (e k).1
      let t : ℝ := c / ((q : ℝ) * normSq x)
      have hdx : dot x (e k).1 = t * normSq x := by
        dsimp only [t, c]; field_simp [hqR.ne', hnsx.ne']
      have hdy : dot y (e k).2 = t * normSq y := by
        dsimp only [t, c]; rw [hbal, htk]; field_simp [hpR.ne', hnsy.ne']
      let u0 : Fin (p + 1) → ℝ := fun i => (e k).1 i - t * x i
      let w0 : Fin (q + 1) → ℝ := fun j => (e k).2 j - t * y j
      have hdg : ((q : ℝ) ^ 2 * dot x (e k).1 + (p : ℝ) ^ 2 * dot y (e k).2) /
          (lawsonDen x y) ^ 3 = t / lawsonDen x y := by
        rw [hdx, hdy, show (q : ℝ) ^ 2 * (t * normSq x) + (p : ℝ) ^ 2 * (t * normSq y) =
          t * ((q : ℝ) ^ 2 * normSq x + (p : ℝ) ^ 2 * normSq y) by ring, ← hg_sq1]
        field_simp [hne_g]
      have hd1 : (lawsonDNormal x (e k).1 y (e k).2).1 =
          fun i => (q : ℝ) / lawsonDen x y * u0 i := by
        ext i; simp only [lawsonDNormal, hdg, u0]; field_simp [hne_g]
      have hd2 : (lawsonDNormal x (e k).1 y (e k).2).2 =
          fun j => -(p : ℝ) / lawsonDen x y * w0 j := by
        ext j; simp only [lawsonDNormal, hdg, w0]; field_simp [hne_g]; ring
      have hnu0 : normSq u0 = normSq (e k).1 - (dot x (e k).1) ^ 2 / normSq x := by
        have hexp : normSq u0 = normSq (e k).1 - 2 * t * dot x (e k).1 + t ^ 2 * normSq x := by
          simp only [normSq, dot, u0, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hexp, hdx]; field_simp [hnsx.ne']; ring
      have hnw0 : normSq w0 = normSq (e k).2 - (dot y (e k).2) ^ 2 / normSq y := by
        have hexp : normSq w0 = normSq (e k).2 - 2 * t * dot y (e k).2 + t ^ 2 * normSq y := by
          simp only [normSq, dot, w0, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hexp, hdy]; field_simp [hnsy.ne']; ring
      rw [hd1, hd2]
      have hs1 : normSq (fun i => (q : ℝ) / lawsonDen x y * u0 i) =
          ((q : ℝ) / lawsonDen x y) ^ 2 * normSq u0 := by
        simp only [normSq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hs2 : normSq (fun j => -(p : ℝ) / lawsonDen x y * w0 j) =
          ((p : ℝ) / lawsonDen x y) ^ 2 * normSq w0 := by
        simp only [normSq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hs1, hs2, hnu0, hnw0]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
      hP1, hP2, hSx, hSy]
    -- Final scalar simplification
    have hqx : (q : ℝ) ^ 2 * normSq x / (lawsonDen x y) ^ 2 = (q : ℝ) / ((p : ℝ) + (q : ℝ)) := by
      rw [hg_sq2]
      field_simp [hpR.ne', hqR.ne', hpos.ne', (show (p : ℝ) + q ≠ 0 by positivity)]
      linear_combination hbal
    have hpy' : (p : ℝ) ^ 2 * normSq y / (lawsonDen x y) ^ 2 = (p : ℝ) / ((p : ℝ) + (q : ℝ)) := by
      rw [hg_sq2]
      field_simp [hpR.ne', hqR.ne', hpos.ne', (show (p : ℝ) + q ≠ 0 by positivity)]
      linear_combination -hbal
    have hSx_div : (normSq x - ((q : ℝ) * normSq x / lawsonDen x y) ^ 2) / normSq x =
        (p : ℝ) / ((p : ℝ) + (q : ℝ)) := by
      have : ((q : ℝ) * normSq x / lawsonDen x y) ^ 2 / normSq x =
          (q : ℝ) ^ 2 * normSq x / (lawsonDen x y) ^ 2 := by field_simp [hnsx.ne', hne_g]
      rw [sub_div, div_self hnsx.ne', this, hqx]
      field_simp [(show (p : ℝ) + q ≠ 0 by positivity)]; ring
    have hSy_div : (normSq y - (-(p : ℝ) * normSq y / lawsonDen x y) ^ 2) / normSq y =
        (q : ℝ) / ((p : ℝ) + (q : ℝ)) := by
      have : (-(p : ℝ) * normSq y / lawsonDen x y) ^ 2 / normSq y =
          (p : ℝ) ^ 2 * normSq y / (lawsonDen x y) ^ 2 := by field_simp [hnsy.ne', hne_g]
      rw [sub_div, div_self hnsy.ne', this, hpy']
      field_simp [(show (p : ℝ) + q ≠ 0 by positivity)]; ring
    rw [hqx, hpy', hSx_div, hSy_div]
    have htr1 : (p : ℝ) + 1 - (q : ℝ) / ((p : ℝ) + (q : ℝ)) - (p : ℝ) / ((p : ℝ) + (q : ℝ)) =
        (p : ℝ) := by field_simp [(show (p : ℝ) + q ≠ 0 by positivity)]; ring
    have htr2 : (q : ℝ) + 1 - (p : ℝ) / ((p : ℝ) + (q : ℝ)) - (q : ℝ) / ((p : ℝ) + (q : ℝ)) =
        (q : ℝ) := by field_simp [(show (p : ℝ) + q ≠ 0 by positivity)]; ring
    rw [htr1, htr2, div_pow, div_pow, hg_sq2, hr_sq]
    field_simp [hpR.ne', hqR.ne', hpos.ne']; ring
  exact ⟨hunit, hg_eq, hdiv, hrad, hact_x, hact_y, htgt, hnormA⟩

private lemma stability_iff (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (((p : ℝ) + (q : ℝ) - 1) ^ 2 - 4 * ((p : ℝ) + (q : ℝ)) ≥ 0 ↔ 6 ≤ p + q) := by
  constructor
  · intro h
    by_contra hlt
    have hle : p + q ≤ 5 := by omega
    have hge : 2 ≤ p + q := by omega
    have hcast : ((p + q : ℕ) : ℝ) = (p : ℝ) + (q : ℝ) := Nat.cast_add p q
    rw [← hcast] at h
    interval_cases (p + q) <;> norm_num at h
  · intro hge
    have hm : (6 : ℝ) ≤ (p : ℝ) + (q : ℝ) := by exact_mod_cast hge
    nlinarith

private lemma hardy_stability (m : ℕ) (hm : 6 ≤ m) (a b : ℝ) (φ : ℝ → ℝ)
    (ha : 0 < a) (hab : a < b) (hφ : ContDiff ℝ 1 φ) (hφa : φ a = 0) (hφb : φ b = 0) :
    0 ≤ ∫ r in a..b, ((deriv φ r) ^ 2 - (m : ℝ) / r ^ 2 * (φ r) ^ 2) * r ^ m := by
  have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdisc : (m : ℝ) ≤ (((m : ℝ) - 1) / 2) ^ 2 := by nlinarith
  let α : ℝ := ((m : ℝ) - 1) / 2
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ'_cont : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  have hmem_pos : ∀ r ∈ Set.Icc a b, 0 < r := fun r hr => lt_of_lt_of_le ha hr.1
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  -- Antiderivative F(r) = α * (φ r)^2 * r^(m - 1)
  let F : ℝ → ℝ := fun r => α * (φ r) ^ 2 * r ^ (m - 1)
  let F' : ℝ → ℝ := fun r =>
    2 * α * φ r * deriv φ r * r ^ (m - 1) + 2 * α ^ 2 * (φ r) ^ 2 * r ^ (m - 2)
  have hF_deriv : ∀ r ∈ Set.uIcc a b, HasDerivAt F (F' r) r := by
    intro r hr
    rw [huIcc] at hr
    have hpos : 0 < r := hmem_pos r hr
    have hd1 : HasDerivAt (fun t => (φ t) ^ 2) (2 * φ r * deriv φ r) r :=
      ((hφ_diff r).hasDerivAt.pow 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t => t ^ (m - 1)) (((m - 1 : ℕ) : ℝ) * r ^ (m - 2)) r := by
      have := hasDerivAt_pow (m - 1) r
      have hsub : m - 1 - 1 = m - 2 := by omega
      rwa [hsub] at this
    have hm1 : ((m - 1 : ℕ) : ℝ) = 2 * α := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]; dsimp only [α]; ring
    exact ((hd1.const_mul α).mul hd2).congr_deriv (by rw [hm1]; dsimp only [F']; ring)
  have hF'_int : IntervalIntegrable F' MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    exact (((((continuous_const.mul hφ_cont).mul hφ'_cont).mul (continuous_pow (m - 1)))).add
      (((continuous_const.mul (hφ_cont.pow 2)).mul (continuous_pow (m - 2)))))
  have hF_int0 : ∫ r in a..b, F' r = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int]
    simp [F, hφa, hφb]
  -- Pointwise identity & inequality on [a, b]
  let G : ℝ → ℝ := fun r => (deriv φ r + α / r * φ r) ^ 2 * r ^ m
  let H : ℝ → ℝ := fun r => ((deriv φ r) ^ 2 - (m : ℝ) / r ^ 2 * (φ r) ^ 2) * r ^ m
  have hG_contOn : ContinuousOn G (Set.Icc a b) := by
    intro r hr
    have hne : r ≠ 0 := (hmem_pos r hr).ne'
    exact ((((hφ'_cont.continuousAt.add
      ((continuousAt_const.div continuousAt_id hne).mul hφ_cont.continuousAt)).pow 2).mul
      (continuousAt_id.pow m))).continuousWithinAt
  have hH_contOn : ContinuousOn H (Set.Icc a b) := by
    intro r hr
    have hne : r ≠ 0 := (hmem_pos r hr).ne'
    exact (((hφ'_cont.continuousAt.pow 2).sub
      ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hne)).mul
        (hφ_cont.continuousAt.pow 2))).mul (continuousAt_id.pow m)).continuousWithinAt
  have hG_int : IntervalIntegrable G MeasureTheory.volume a b :=
    (huIcc ▸ hG_contOn).intervalIntegrable
  have hH_int : IntervalIntegrable H MeasureTheory.volume a b :=
    (huIcc ▸ hH_contOn).intervalIntegrable
  have hG_nonneg : 0 ≤ ∫ r in a..b, G r :=
    intervalIntegral.integral_nonneg hab.le fun r hr =>
      mul_nonneg (sq_nonneg _) (pow_nonneg (hmem_pos r hr).le m)
  have hpw : ∀ r ∈ Set.Icc a b, G r - F' r ≤ H r := by
    intro r hr
    have hpos : 0 < r := hmem_pos r hr
    have hne : r ≠ 0 := hpos.ne'
    have hpow1 : r ^ (m - 1) * r = r ^ m := by
      rw [← pow_succ, show m - 1 + 1 = m by omega]
    have hpow2 : r ^ (m - 2) * r ^ 2 = r ^ m := by
      rw [← pow_add, show m - 2 + 2 = m by omega]
    have hid : G r - F' r = ((deriv φ r) ^ 2 - α ^ 2 / r ^ 2 * (φ r) ^ 2) * r ^ m := by
      dsimp only [G, F']
      have h1 : 2 * α * φ r * deriv φ r * r ^ (m - 1) =
          2 * α / r * φ r * deriv φ r * r ^ m := by
        rw [← hpow1]; field_simp [hne]
      have h2 : 2 * α ^ 2 * (φ r) ^ 2 * r ^ (m - 2) =
          2 * α ^ 2 / r ^ 2 * (φ r) ^ 2 * r ^ m := by
        rw [← hpow2]; field_simp [hne]
      rw [h1, h2]; field_simp [hne]; ring
    rw [hid]; dsimp only [H]
    have hsq_nonneg : 0 ≤ (φ r) ^ 2 / r ^ 2 * r ^ m := by positivity
    have hcmp : (m : ℝ) * ((φ r) ^ 2 / r ^ 2 * r ^ m) ≤ α ^ 2 * ((φ r) ^ 2 / r ^ 2 * r ^ m) :=
      mul_le_mul_of_nonneg_right hdisc hsq_nonneg
    have hdiff : ((deriv φ r) ^ 2 - (m : ℝ) / r ^ 2 * (φ r) ^ 2) * r ^ m -
        ((deriv φ r) ^ 2 - α ^ 2 / r ^ 2 * (φ r) ^ 2) * r ^ m =
        α ^ 2 * ((φ r) ^ 2 / r ^ 2 * r ^ m) - (m : ℝ) * ((φ r) ^ 2 / r ^ 2 * r ^ m) := by ring
    linarith [hcmp, hdiff]
  have hmono : ∫ r in a..b, (G r - F' r) ≤ ∫ r in a..b, H r :=
    intervalIntegral.integral_mono_on hab.le (hG_int.sub hF'_int) hH_int hpw
  rw [intervalIntegral.integral_sub hG_int hF'_int, hF_int0, sub_zero] at hmono
  linarith

private lemma deriv_zpow_pos (k : ℤ) (r : ℝ) (hr : 0 < r) :
    deriv (fun t : ℝ => t ^ k) r = (k : ℝ) * r ^ (k - 1) :=
  (hasDerivAt_zpow k r (Or.inl hr.ne')).deriv

private lemma deriv2_zpow_pos (k : ℤ) (r : ℝ) (hr : 0 < r) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => t ^ k) s) r =
      (k : ℝ) * ((k : ℝ) - 1) * r ^ (k - 2) := by
  have hev : (fun s : ℝ => deriv (fun t : ℝ => t ^ k) s) =ᶠ[nhds r]
      fun s : ℝ => (k : ℝ) * s ^ (k - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    exact deriv_zpow_pos k s hs
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun s : ℝ => (k : ℝ) * s ^ (k - 1))
      ((k : ℝ) * (((k - 1 : ℤ) : ℝ) * r ^ (k - 1 - 1))) r :=
    (hasDerivAt_zpow (k - 1) r (Or.inl hr.ne')).const_mul (k : ℝ)
  rw [hd.deriv, show k - 1 - 1 = k - 2 by omega]
  push_cast; ring

private lemma jacobi_fields (r z : ℝ) (hr : 0 < r) :
    let L := fun u : ℝ × ℝ → ℝ =>
      deriv (fun s => deriv (fun t => u (t, z)) s) r +
      6 / r * deriv (fun t => u (t, z)) r +
      deriv (fun s => deriv (fun t => u (r, t)) s) z +
      6 / r ^ 2 * u (r, z)
    L (fun p => p.1 ^ (-2 : ℤ)) = 0 ∧
    L (fun p => p.1 ^ (-3 : ℤ)) = 0 ∧
    L (fun p => p.2 * p.1 ^ (-2 : ℤ)) = 0 ∧
    L (fun p => p.2 * p.1 ^ (-3 : ℤ)) = 0 := by
  have hne : r ≠ 0 := hr.ne'
  have hconst_d : ∀ c : ℝ, deriv (fun s : ℝ => deriv (fun _ : ℝ => c) s) z = 0 := by
    intro c
    simp only [deriv_const']
  have hlin_d : ∀ c : ℝ, deriv (fun s : ℝ => deriv (fun t : ℝ => t * c) s) z = 0 := by
    intro c
    have h1 : ∀ s : ℝ, deriv (fun t : ℝ => t * c) s = c := fun s => by
      simpa using ((hasDerivAt_id s).mul_const c).deriv
    simp_rw [h1, deriv_const']
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [deriv2_zpow_pos (-2) r hr, deriv_zpow_pos (-2) r hr, hconst_d]
    have h1 : r ^ (-2 : ℤ) = (r ^ 2)⁻¹ := zpow_neg r 2
    have h2 : r ^ (-2 - 1 : ℤ) = (r ^ 3)⁻¹ := by
      rw [show (-2 - 1 : ℤ) = -(3 : ℤ) by norm_num]; exact zpow_neg r 3
    have h3 : r ^ (-2 - 2 : ℤ) = (r ^ 4)⁻¹ := by
      rw [show (-2 - 2 : ℤ) = -(4 : ℤ) by norm_num]; exact zpow_neg r 4
    rw [h1, h2, h3]; push_cast; field_simp [hne]; ring
  · dsimp only
    rw [deriv2_zpow_pos (-3) r hr, deriv_zpow_pos (-3) r hr, hconst_d]
    have h1 : r ^ (-3 : ℤ) = (r ^ 3)⁻¹ := zpow_neg r 3
    have h2 : r ^ (-3 - 1 : ℤ) = (r ^ 4)⁻¹ := by
      rw [show (-3 - 1 : ℤ) = -(4 : ℤ) by norm_num]; exact zpow_neg r 4
    have h3 : r ^ (-3 - 2 : ℤ) = (r ^ 5)⁻¹ := by
      rw [show (-3 - 2 : ℤ) = -(5 : ℤ) by norm_num]; exact zpow_neg r 5
    rw [h1, h2, h3]; push_cast; field_simp [hne]; ring
  · dsimp only
    have hd1 : ∀ s : ℝ, deriv (fun t : ℝ => z * t ^ (-2 : ℤ)) s =
        z * deriv (fun t : ℝ => t ^ (-2 : ℤ)) s := fun s => deriv_const_mul_field z
    have hd2 : deriv (fun s : ℝ => z * deriv (fun t : ℝ => t ^ (-2 : ℤ)) s) r =
        z * deriv (fun s : ℝ => deriv (fun t : ℝ => t ^ (-2 : ℤ)) s) r :=
      deriv_const_mul_field z
    simp_rw [hd1]
    rw [hd2, deriv2_zpow_pos (-2) r hr, deriv_zpow_pos (-2) r hr, hlin_d]
    have h1 : r ^ (-2 : ℤ) = (r ^ 2)⁻¹ := zpow_neg r 2
    have h2 : r ^ (-2 - 1 : ℤ) = (r ^ 3)⁻¹ := by
      rw [show (-2 - 1 : ℤ) = -(3 : ℤ) by norm_num]; exact zpow_neg r 3
    have h3 : r ^ (-2 - 2 : ℤ) = (r ^ 4)⁻¹ := by
      rw [show (-2 - 2 : ℤ) = -(4 : ℤ) by norm_num]; exact zpow_neg r 4
    rw [h1, h2, h3]; push_cast; field_simp [hne]; ring
  · dsimp only
    have hd1 : ∀ s : ℝ, deriv (fun t : ℝ => z * t ^ (-3 : ℤ)) s =
        z * deriv (fun t : ℝ => t ^ (-3 : ℤ)) s := fun s => deriv_const_mul_field z
    have hd2 : deriv (fun s : ℝ => z * deriv (fun t : ℝ => t ^ (-3 : ℤ)) s) r =
        z * deriv (fun s : ℝ => deriv (fun t : ℝ => t ^ (-3 : ℤ)) s) r :=
      deriv_const_mul_field z
    simp_rw [hd1]
    rw [hd2, deriv2_zpow_pos (-3) r hr, deriv_zpow_pos (-3) r hr, hlin_d]
    have h1 : r ^ (-3 : ℤ) = (r ^ 3)⁻¹ := zpow_neg r 3
    have h2 : r ^ (-3 - 1 : ℤ) = (r ^ 4)⁻¹ := by
      rw [show (-3 - 1 : ℤ) = -(4 : ℤ) by norm_num]; exact zpow_neg r 4
    have h3 : r ^ (-3 - 2 : ℤ) = (r ^ 5)⁻¹ := by
      rw [show (-3 - 2 : ℤ) = -(5 : ℤ) by norm_num]; exact zpow_neg r 5
    rw [h1, h2, h3]; push_cast; field_simp [hne]; ring

private lemma cylEL_linearize (r u ur uz urr urz uzz : ℝ) (hr : 0 < r) :
    HasDerivAt
      (fun ε : ℝ => cylEL r (ε * u) (ε * ur) (ε * uz) (ε * urr) (ε * urz) (ε * uzz))
      (r ^ 6 * (urr + 6 / r * ur + uzz + 6 / r ^ 2 * u)) 0 := by
  have hd_lin : ∀ c : ℝ, HasDerivAt (fun ε : ℝ => ε * c) c 0 := fun c => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  let s : ℝ → ℝ := fun ε => r ^ 2 - (ε * u) ^ 2
  let w : ℝ → ℝ := fun ε => Real.sqrt (1 + (ε * ur) ^ 2 + (ε * uz) ^ 2)
  have hs0 : s 0 = r ^ 2 := by simp [s]
  have hw0 : w 0 = 1 := by simp [w]
  have hds : HasDerivAt s 0 0 :=
    ((hasDerivAt_const (0 : ℝ) (r ^ 2)).sub ((hd_lin u).pow 2)).congr_deriv (by ring)
  have hdw_in : HasDerivAt (fun ε : ℝ => 1 + (ε * ur) ^ 2 + (ε * uz) ^ 2) 0 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hd_lin ur).pow 2)).add ((hd_lin uz).pow 2)).congr_deriv (by ring)
  have hdw : HasDerivAt w 0 0 :=
    (hdw_in.sqrt (by norm_num : (1 : ℝ) + (0 * ur) ^ 2 + (0 * uz) ^ 2 ≠ 0)).congr_deriv (by ring)
  have hds2 : HasDerivAt (fun ε => s ε ^ 2) 0 0 := (hds.pow 2).congr_deriv (by ring)
  have hds3 : HasDerivAt (fun ε => s ε ^ 3) 0 0 := (hds.pow 3).congr_deriv (by ring)
  have hdw2 : HasDerivAt (fun ε => w ε ^ 2) 0 0 := (hdw.pow 2).congr_deriv (by ring)
  have hdw3 : HasDerivAt (fun ε => w ε ^ 3) 0 0 := (hdw.pow 3).congr_deriv (by ring)
  have ha1 : HasDerivAt (fun ε => r * (ε * ur) - ε * u * ((ε * ur) ^ 2 + (ε * uz) ^ 2))
      (r * ur) 0 :=
    (((hd_lin ur).const_mul r).sub
      ((hd_lin u).mul (((hd_lin ur).pow 2).add ((hd_lin uz).pow 2)))).congr_deriv
      (by simp only [Pi.pow_apply, Pi.add_apply]; ring)
  have ht1 : HasDerivAt
      (fun ε => 6 * s ε ^ 2 * (r * (ε * ur) - ε * u * ((ε * ur) ^ 2 + (ε * uz) ^ 2)) / w ε)
      (6 * r ^ 5 * ur) 0 :=
    (((hds2.const_mul 6).mul ha1).div hdw (by rw [hw0]; norm_num)).congr_deriv
      (by simp only [hs0, hw0]; ring)
  have ha2 : HasDerivAt
      (fun ε => (ε * urr + ε * uzz) * w ε ^ 2 -
        ((ε * ur) ^ 2 * (ε * urr) + 2 * (ε * ur) * (ε * uz) * (ε * urz) +
         (ε * uz) ^ 2 * (ε * uzz)))
      (urr + uzz) 0 := by
    have hp1 := ((hd_lin urr).add (hd_lin uzz)).mul hdw2
    have hp2 := (((hd_lin ur).pow 2).mul (hd_lin urr)).add
      ((((hd_lin ur).const_mul 2).mul (hd_lin uz)).mul (hd_lin urz))
    have hp3 := ((hd_lin uz).pow 2).mul (hd_lin uzz)
    exact (hp1.sub (hp2.add hp3)).congr_deriv
      (by simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, hw0]; ring)
  have ht2 : HasDerivAt
      (fun ε => s ε ^ 3 *
        ((ε * urr + ε * uzz) * w ε ^ 2 -
          ((ε * ur) ^ 2 * (ε * urr) + 2 * (ε * ur) * (ε * uz) * (ε * urz) +
           (ε * uz) ^ 2 * (ε * uzz))) / w ε ^ 3)
      (r ^ 6 * (urr + uzz)) 0 :=
    ((hds3.mul ha2).div hdw3 (by rw [hw0]; norm_num)).congr_deriv
      (by simp only [hs0, hw0]; ring)
  have ht3 : HasDerivAt (fun ε => 6 * s ε ^ 2 * (ε * u) * w ε) (6 * r ^ 4 * u) 0 :=
    (((hds2.const_mul 6).mul (hd_lin u)).mul hdw).congr_deriv
      (by simp only [hs0, hw0]; ring)
  have htot : HasDerivAt
      (fun ε : ℝ => cylEL r (ε * u) (ε * ur) (ε * uz) (ε * urr) (ε * urz) (ε * uzz))
      (r ^ 6 * (urr + 6 / r * ur + uzz + 6 / r ^ 2 * u)) 0 :=
    ((ht1.add ht2).add ht3).congr_deriv (by field_simp [hr.ne']; ring)
  exact htot

end MO433468Aux

theorem OMA.solution : type_of% @OMA.S_mo_433468.main := by
  refine ⟨fun p q hp hq x y hx => MO433468Aux.lawson_part hp hq x y hx,
    MO433468Aux.stability_iff,
    MO433468Aux.hardy_stability,
    ?_, ?_, MO433468Aux.jacobi_fields, MO433468Aux.cylEL_linearize⟩
  · intro x y hx
    have h33 := MO433468Aux.lawson_part (p := 3) (q := 3) (by omega) (by omega) x y hx
    obtain ⟨hunit, _, hdiv, _, _, _, _, hnormA⟩ := h33
    refine ⟨by simpa using hunit, by simpa using hdiv, fun e he => ?_⟩
    have := hnormA e he
    rw [this]; norm_num
  · apply Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((0 : Fin 4 → ℝ), (0 : Fin 4 → ℝ), (n : ℝ)))
    · intro m n h
      have := congrArg (fun p => p.2.2) h
      exact Nat.cast_injective this
    · intro n
      refine ⟨?_, fun _ => by simp, fun _ => by simp⟩
      simp [OMA.S_mo_433468.normSq]
