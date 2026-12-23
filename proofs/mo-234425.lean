import OMAStatements.S_mo_234425
import Mathlib

open OMA.S_mo_234425

namespace OMA.S_mo_234425.Proof

private lemma sym3_ext {K : Type} {a b c d e f a' b' c' d' e' f' : K}
    (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') (h5 : e = e') (h6 : f = f') :
    (Sym3.mk a b c d e f : Sym3 K) = Sym3.mk a' b' c' d' e' f' := by
  subst h1 h2 h3 h4 h5 h6; rfl

private lemma vec3_ext {K : Type} {v w : Fin 3 → K}
    (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma det_secant_zero {K : Type} [Field K] (u v : Fin 3 → K) (c₁ c₂ : K) :
    detSym3 (sym3Add (sym3Smul c₁ (veronese u)) (sym3Smul c₂ (veronese v))) = 0 := by
  simp [detSym3, sym3Add, sym3Smul, veronese]
  ring

private lemma det_tangent_zero {K : Type} [Field K] (u v : Fin 3 → K) (c₁ c₂ : K) :
    detSym3 (sym3Add (sym3Smul c₁ (veronese u)) (sym3Smul c₂ (veroneseTangent u v))) = 0 := by
  simp [detSym3, sym3Add, sym3Smul, veronese, veroneseTangent]
  ring

private def swap01 {K : Type} (M : Sym3 K) : Sym3 K :=
  ⟨M.a11, M.a00, M.a22, M.a01, M.a12, M.a02⟩

private def swap02 {K : Type} (M : Sym3 K) : Sym3 K :=
  ⟨M.a22, M.a11, M.a00, M.a12, M.a02, M.a01⟩

private lemma det_swap01 {K : Type} [CommRing K] (M : Sym3 K) :
    detSym3 (swap01 M) = detSym3 M := by
  simp [detSym3, swap01]; ring

private lemma det_swap02 {K : Type} [CommRing K] (M : Sym3 K) :
    detSym3 (swap02 M) = detSym3 M := by
  simp [detSym3, swap02]; ring

private lemma secant_of_swap01 {K : Type} [CommRing K] {M : Sym3 K}
    (h : IsSecantPoint (swap01 M)) : IsSecantPoint M := by
  rcases h with ⟨u, v, c₁, c₂, hM⟩
  refine ⟨![u 1, u 0, u 2], ![v 1, v 0, v 2], c₁, c₂, ?_⟩
  have h1 : M = swap01 (swap01 M) := by cases M; rfl
  rw [h1, hM]
  simp only [swap01, sym3Add, sym3Smul, veronese, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact sym3_ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma secant_of_swap02 {K : Type} [CommRing K] {M : Sym3 K}
    (h : IsSecantPoint (swap02 M)) : IsSecantPoint M := by
  rcases h with ⟨u, v, c₁, c₂, hM⟩
  refine ⟨![u 2, u 1, u 0], ![v 2, v 1, v 0], c₁, c₂, ?_⟩
  have h1 : M = swap02 (swap02 M) := by cases M; rfl
  rw [h1, hM]
  simp only [swap02, sym3Add, sym3Smul, veronese, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact sym3_ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma secant_of_a00_ne_zero {K : Type} [Field K] {M : Sym3 K}
    (ha : M.a00 ≠ 0) (hdet : detSym3 M = 0) : IsSecantPoint M := by
  obtain ⟨m00, m11, m22, m01, m02, m12⟩ := M
  simp only [detSym3] at hdet ha
  have hb : (m11 * m00 - m01 * m01) * (m22 * m00 - m02 * m02) -
      (m12 * m00 - m01 * m02) * (m12 * m00 - m01 * m02) = 0 := by
    have : m00 * ((m11 * m00 - m01 * m01) * (m22 * m00 - m02 * m02) -
      (m12 * m00 - m01 * m02) * (m12 * m00 - m01 * m02)) = 0 := by
      linear_combination (m00 * m00) * hdet
    exact (mul_eq_zero.mp this).resolve_left ha
  set p := m11 * m00 - m01 * m01 with hp
  set q := m22 * m00 - m02 * m02 with hq
  set r := m12 * m00 - m01 * m02 with hr
  by_cases hp0 : p = 0
  · have hr0 : r = 0 := by
      rw [hp0, zero_mul, zero_sub, neg_eq_zero, mul_self_eq_zero] at hb
      exact hb
    refine ⟨![1, m01 / m00, m02 / m00], ![0, 0, 1], m00, q / m00, ?_⟩
    simp only [sym3Add, sym3Smul, veronese, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine sym3_ext ?_ ?_ ?_ ?_ ?_ ?_
    · field_simp; ring
    · field_simp; linear_combination hp0
    · rw [hq]; field_simp; ring
    · field_simp; ring
    · field_simp; ring
    · field_simp; linear_combination hr0
  · refine ⟨![1, m01 / m00, m02 / m00], ![0, 1, r / p], m00, p / m00, ?_⟩
    simp only [sym3Add, sym3Smul, veronese, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine sym3_ext ?_ ?_ ?_ ?_ ?_ ?_
    · field_simp; ring
    · rw [hp]; field_simp; ring
    · have hq' : q = r * r / p := by
        field_simp; linear_combination hb
      have hq2 : m22 = (q + m02 * m02) / m00 := by rw [hq]; field_simp; ring
      rw [hq2, hq']; field_simp; ring
    · field_simp; ring
    · field_simp; ring
    · rw [hr]; field_simp; ring

private lemma secant_of_diag_zero_a12_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {M : Sym3 K} (h0 : M.a00 = 0) (h1 : M.a11 = 0) (h22 : M.a22 = 0) (h12 : M.a12 = 0) :
    IsSecantPoint M := by
  refine ⟨![1, M.a01, M.a02], ![-1, M.a01, M.a02], (2 : K)⁻¹, -(2 : K)⁻¹, ?_⟩
  obtain ⟨m00, m11, m22, m01, m02, m12⟩ := M
  simp only at h0 h1 h22 h12
  subst h0 h1 h22 h12
  simp only [sym3Add, sym3Smul, veronese, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  refine sym3_ext ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · field_simp; ring

private lemma isSecantPoint_iff_det_eq_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (M : Sym3 K) : IsSecantPoint M ↔ detSym3 M = 0 := by
  constructor
  · rintro ⟨u, v, c₁, c₂, rfl⟩
    exact det_secant_zero u v c₁ c₂
  · intro hdet
    by_cases h00 : M.a00 ≠ 0
    · exact secant_of_a00_ne_zero h00 hdet
    · by_cases h11 : M.a11 ≠ 0
      · apply secant_of_swap01
        exact secant_of_a00_ne_zero h11 (by rw [det_swap01]; exact hdet)
      · by_cases h22 : M.a22 ≠ 0
        · apply secant_of_swap02
          exact secant_of_a00_ne_zero h22 (by rw [det_swap02]; exact hdet)
        · simp only [ne_eq, not_not] at h00 h11 h22
          have hprod : 2 * M.a01 * M.a02 * M.a12 = 0 := by
            have hd := hdet
            simp only [detSym3, h00, h11, h22] at hd
            linear_combination hd
          have hzero : M.a01 = 0 ∨ M.a02 = 0 ∨ M.a12 = 0 := by
            rcases mul_eq_zero.mp hprod with hprod2 | h12
            · rcases mul_eq_zero.mp hprod2 with hprod1 | h02
              · rcases mul_eq_zero.mp hprod1 with h2z | h01
                · exact absurd h2z h2
                · exact Or.inl h01
              · exact Or.inr (Or.inl h02)
            · exact Or.inr (Or.inr h12)
          rcases hzero with h01 | h02 | h12
          · apply secant_of_swap02
            exact secant_of_diag_zero_a12_zero h2 h22 h11 h00 h01
          · apply secant_of_swap01
            exact secant_of_diag_zero_a12_zero h2 h11 h00 h22 h02
          · exact secant_of_diag_zero_a12_zero h2 h00 h11 h22 h12

private lemma tangent_proj_zero {K : Type} [Field K]
    (u v : Fin 3 → K) (c₁ c₂ t : K)
    (h : sym3Add (sym3Smul c₁ (veronese u)) (sym3Smul c₂ (veroneseTangent u v)) =
      sym3Smul t (sym3One (K := K))) : t = 0 := by
  have hdet : detSym3 (sym3Smul t (sym3One (K := K))) = 0 := by
    rw [← h]
    exact det_tangent_zero u v c₁ c₂
  have hcube : t * (t * t) = 0 := by
    simpa [detSym3, sym3Smul, sym3One] using hdet
  rcases mul_eq_zero.mp hcube with ht | ht2
  · exact ht
  · exact (mul_eq_zero.mp ht2).elim id id

private lemma entry_locus_ortho {K : Type} [Field K]
    (u v w : Fin 3 → K) (c₁ c₂ : K) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hlin : LinIndep2 u v)
    (hmul : sym3MulVec (sym3Add (sym3Smul c₁ (veronese u)) (sym3Smul c₂ (veronese v))) w = 0) :
    dot3 u w = 0 ∧ dot3 v w = 0 := by
  have h0 := congr_fun hmul 0
  have h1 := congr_fun hmul 1
  have h2 := congr_fun hmul 2
  simp only [sym3MulVec, sym3Add, sym3Smul, veronese, Pi.zero_apply] at h0 h1 h2
  have hvec : (c₁ * dot3 u w) • u + (c₂ * dot3 v w) • v = 0 := by
    apply vec3_ext <;>
    · simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      first | linear_combination h0 | linear_combination h1 | linear_combination h2
  have ⟨e1, e2⟩ := hlin (c₁ * dot3 u w) (c₂ * dot3 v w) hvec
  exact ⟨(mul_eq_zero.mp e1).resolve_left hc₁, (mul_eq_zero.mp e2).resolve_left hc₂⟩

private lemma cross_key {K : Type} [Field K] (x y : Fin 3 → K)
    (hxy0 : x 1 * y 2 - x 2 * y 1 = 0)
    (hxy1 : x 2 * y 0 - x 0 * y 2 = 0)
    (hxy2 : x 0 * y 1 - x 1 * y 0 = 0) : ∀ i j : Fin 3, x j * y i = x i * y j := by
  intro i j
  fin_cases i <;> fin_cases j
  · ring
  · show x 1 * y 0 = x 0 * y 1
    linear_combination (-1 : K) * hxy2
  · show x 2 * y 0 = x 0 * y 2
    linear_combination hxy1
  · show x 0 * y 1 = x 1 * y 0
    linear_combination hxy2
  · ring
  · show x 2 * y 1 = x 1 * y 2
    linear_combination (-1 : K) * hxy0
  · show x 0 * y 2 = x 2 * y 0
    linear_combination (-1 : K) * hxy1
  · show x 1 * y 2 = x 2 * y 1
    linear_combination hxy0
  · ring

private lemma cross3_ne_zero_of_linIndep2 {K : Type} [Field K]
    (w₁ w₂ : Fin 3 → K) (hlin : LinIndep2 w₁ w₂) : cross3 w₁ w₂ ≠ 0 := by
  intro hc
  by_cases hw1 : w₁ = 0
  · have h := hlin 1 0 (by simp [hw1])
    exact one_ne_zero h.1
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw1
    have hc0 := congr_fun hc 0
    have hc1 := congr_fun hc 1
    have hc2 := congr_fun hc 2
    simp only [cross3, Pi.zero_apply] at hc0 hc1 hc2
    have key := cross_key w₁ w₂ hc0 hc1 hc2
    have hcomb : w₂ i • w₁ + (-w₁ i) • w₂ = 0 := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination key i j
    have hres := hlin (w₂ i) (-w₁ i) hcomb
    exact hi (neg_eq_zero.mp hres.2)

private lemma dot3_cross3_left {K : Type} [CommRing K] (w₁ w₂ : Fin 3 → K) :
    dot3 (cross3 w₁ w₂) w₁ = 0 := by
  simp [dot3, cross3]; ring

private lemma dot3_cross3_right {K : Type} [CommRing K] (w₁ w₂ : Fin 3 → K) :
    dot3 (cross3 w₁ w₂) w₂ = 0 := by
  simp [dot3, cross3]; ring

private lemma prop_of_cross {K : Type} [Field K] (x y : Fin 3 → K)
    (hxy0 : x 1 * y 2 - x 2 * y 1 = 0)
    (hxy1 : x 2 * y 0 - x 0 * y 2 = 0)
    (hxy2 : x 0 * y 1 - x 1 * y 0 = 0) (i : Fin 3) (hi : y i ≠ 0) :
    x = (x i / y i) • y := by
  have key := cross_key x y hxy0 hxy1 hxy2
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination key i j

private lemma unique_intersection_conic {K : Type} [Field K]
    (w₁ w₂ : Fin 3 → K) (hlin : LinIndep2 w₁ w₂)
    (x : Fin 3 → K) (hx1 : dot3 x w₁ = 0) (hx2 : dot3 x w₂ = 0) :
    ∃ c : K, x = c • cross3 w₁ w₂ ∧ veronese x = sym3Smul (c * c) (veronese (cross3 w₁ w₂)) := by
  have hy : cross3 w₁ w₂ ≠ 0 := cross3_ne_zero_of_linIndep2 w₁ w₂ hlin
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  have hx_eq : x = (x i / cross3 w₁ w₂ i) • cross3 w₁ w₂ := by
    simp only [dot3] at hx1 hx2
    apply prop_of_cross x (cross3 w₁ w₂) _ _ _ i hi
    · simp only [cross3]; linear_combination w₁ 0 * hx2 - w₂ 0 * hx1
    · simp only [cross3]; linear_combination w₁ 1 * hx2 - w₂ 1 * hx1
    · simp only [cross3]; linear_combination w₁ 2 * hx2 - w₂ 2 * hx1
  refine ⟨x i / cross3 w₁ w₂ i, hx_eq, ?_⟩
  generalize x i / cross3 w₁ w₂ i = c at hx_eq
  rw [hx_eq]
  simp only [veronese, sym3Smul, Pi.smul_apply, smul_eq_mul]
  exact sym3_ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma quad_form_repr {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (f : (Fin 3 → K) → K) (hf : IsQuadraticForm f) (x : Fin 3 → K) :
    let e₀ : Fin 3 → K := ![1, 0, 0]
    let e₁ : Fin 3 → K := ![0, 1, 0]
    let e₂ : Fin 3 → K := ![0, 0, 1]
    f x = f e₀ * (x 0 * x 0) + f e₁ * (x 1 * x 1) + f e₂ * (x 2 * x 2) +
      (f (e₀ + e₁) - f e₀ - f e₁) * (x 0 * x 1) +
      (f (e₀ + e₂) - f e₀ - f e₂) * (x 0 * x 2) +
      (f (e₁ + e₂) - f e₁ - f e₂) * (x 1 * x 2) := by
  intro e₀ e₁ e₂
  let B : (Fin 3 → K) → (Fin 3 → K) → K := fun u v => f (u + v) - f u - f v
  have hB_symm : ∀ u v, B u v = B v u := fun u v => by dsimp [B]; rw [add_comm u v]; ring
  have hB_addL : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v := hf.2.1
  have hB_smulL : ∀ c u v, B (c • u) v = c * B u v := hf.2.2
  have hB_addR : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂ := fun u v₁ v₂ => by
    rw [hB_symm, hB_addL, hB_symm v₁, hB_symm v₂]
  have hB_smulR : ∀ c u v, B u (c • v) = c * B u v := fun c u v => by
    rw [hB_symm, hB_smulL, hB_symm]
  have hB_self : ∀ u, B u u = 2 * f u := fun u => by
    dsimp [B]
    have hxx : u + u = (2 : K) • u := (two_smul K u).symm
    rw [hxx, hf.1 2 u]
    ring
  have hx : x = x 0 • e₀ + (x 1 • e₁ + x 2 • e₂) := by
    apply vec3_ext <;> simp [e₀, e₁, e₂]
  have hexp : B x x =
      x 0 * x 0 * B e₀ e₀ + x 1 * x 1 * B e₁ e₁ + x 2 * x 2 * B e₂ e₂ +
      2 * (x 0 * x 1) * B e₀ e₁ + 2 * (x 0 * x 2) * B e₀ e₂ + 2 * (x 1 * x 2) * B e₁ e₂ := by
    conv_lhs => rw [hx]
    simp only [hB_addL, hB_addR, hB_smulL, hB_smulR]
    rw [hB_symm e₁ e₀, hB_symm e₂ e₀, hB_symm e₂ e₁]
    ring
  rw [hB_self x, hB_self e₀, hB_self e₁, hB_self e₂] at hexp
  apply mul_left_cancel₀ h2
  dsimp [B] at hexp
  linear_combination hexp

private lemma severi_russo {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (psi : (Fin 3 → K) → (Fin 6 → K))
    (hquad : ∀ i : Fin 6, IsQuadraticForm (fun x => psi x i))
    (hnondeg : IsNondegenerate6 psi) :
    ∃ A : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K), ∀ x : Fin 3 → K, psi x = A (veroneseVec x) := by
  let e₀ : Fin 3 → K := ![1, 0, 0]
  let e₁ : Fin 3 → K := ![0, 1, 0]
  let e₂ : Fin 3 → K := ![0, 0, 1]
  let M : Fin 6 → Fin 6 → K := fun i j =>
    match j with
    | 0 => psi e₀ i
    | 1 => psi e₁ i
    | 2 => psi e₂ i
    | 3 => psi (e₀ + e₁) i - psi e₀ i - psi e₁ i
    | 4 => psi (e₀ + e₂) i - psi e₀ i - psi e₂ i
    | 5 => psi (e₁ + e₂) i - psi e₁ i - psi e₂ i
  let L : (Fin 6 → K) →ₗ[K] (Fin 6 → K) :=
    { toFun := fun y i => ∑ j : Fin 6, M i j * y j
      map_add' := fun y z => by
        ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring }
  have hpsi : ∀ x : Fin 3 → K, psi x = L (veroneseVec x) := by
    intro x
    ext i
    have hq := quad_form_repr h2 (fun z => psi z i) (hquad i) x
    dsimp at hq
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_six, M, veroneseVec]
    exact hq
  let LT : (Fin 6 → K) →ₗ[K] (Fin 6 → K) :=
    { toFun := fun α j => ∑ i : Fin 6, α i * M i j
      map_add' := fun α β => by
        ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring }
  have hLT_inj : Function.Injective LT := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    apply hnondeg α
    intro x
    have h1 : ∑ i : Fin 6, α i * psi x i = ∑ j : Fin 6, LT α j * veroneseVec x j := by
      simp only [hpsi x, L, LT, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, hα]
    simp
  have hLT_surj : Function.Surjective LT :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hLT_inj
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    ext k
    obtain ⟨α, hα⟩ := hLT_surj (Pi.single k 1)
    have hsum : ∑ j : Fin 6, LT α j * y j = 0 := by
      have h2 : ∑ j : Fin 6, LT α j * y j = ∑ i : Fin 6, α i * L y i := by
        simp only [L, LT, LinearMap.coe_mk, AddHom.coe_mk]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h2, hy]
      simp
    rw [hα] at hsum
    simpa [Pi.single_apply] using hsum
  have hL_surj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hL_inj
  have hbij : Function.Bijective L := ⟨hL_inj, hL_surj⟩
  exact ⟨LinearEquiv.ofBijective L hbij, fun x => by
    rw [LinearEquiv.ofBijective_apply]; exact hpsi x⟩

end OMA.S_mo_234425.Proof

theorem OMA.solution : type_of% @OMA.S_mo_234425.main := by
  intro K _ h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_234425.Proof.isSecantPoint_iff_det_eq_zero h2
  · refine ⟨?_, ?_, ?_⟩
    · simp [detSym3, sym3One]
    · intro hsec
      have hdet := (OMA.S_mo_234425.Proof.isSecantPoint_iff_det_eq_zero h2 sym3One).mp hsec
      simp [detSym3, sym3One] at hdet
    · exact OMA.S_mo_234425.Proof.tangent_proj_zero
  · exact OMA.S_mo_234425.Proof.entry_locus_ortho
  · intro w₁ w₂ hlin
    refine ⟨OMA.S_mo_234425.Proof.cross3_ne_zero_of_linIndep2 w₁ w₂ hlin,
      OMA.S_mo_234425.Proof.dot3_cross3_left w₁ w₂,
      OMA.S_mo_234425.Proof.dot3_cross3_right w₁ w₂,
      OMA.S_mo_234425.Proof.unique_intersection_conic w₁ w₂ hlin⟩
  · exact OMA.S_mo_234425.Proof.severi_russo h2
