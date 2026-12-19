import OMAStatements.S_mo_372557

namespace ColorInvolutionProof

open OMA.S_mo_372557
open scoped BigOperators Matrix

variable {G k : Type} [AddCommGroup G] [Field k] {n : ℕ}

private abbrev Mat (n : ℕ) (k : Type) := Matrix (Fin n) (Fin n) k

private abbrev E (i j : Fin n) : Mat n k := Matrix.single i j 1

private theorem linear_ext_units {f g : Mat n k →ₗ[k] Mat n k}
    (h : ∀ i j : Fin n, f (E i j) = g (E i j)) : f = g := by
  apply Matrix.ext_linearMap
  intro i j
  apply LinearMap.ext
  intro a
  change f (Matrix.single i j a) = g (Matrix.single i j a)
  have ha : a • (E i j : Mat n k) = Matrix.single i j a := by
    simp only [E, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [← ha, f.map_smul, g.map_smul, h i j]

private theorem exists_entry {X : Mat n k} (h : X ≠ 0) :
    ∃ i j, X i j ≠ 0 := by
  by_contra hn
  simp only [not_exists, not_not] at hn
  exact h (Matrix.ext fun i j => hn i j)

private theorem unit_ne_zero [NeZero n] (B : (Mat n k)ˣ) : B.val ≠ 0 := by
  intro hz
  have h : (0 : Mat n k) = 1 := by
    simpa only [hz, zero_mul] using B.mul_inv
  have hh := congrArg (fun X : Mat n k => X (0 : Fin n) 0) h
  exact (zero_ne_one : (0 : k) ≠ 1)
    (by simpa only [Matrix.zero_apply, Matrix.one_apply_eq] using hh)

private theorem mul_entry_witness {X Y : Mat n k} {i j : Fin n}
    (h : (X * Y) i j ≠ 0) : ∃ l, X i l ≠ 0 ∧ Y l j ≠ 0 := by
  by_contra hn
  apply h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hx : X i l = 0
  · rw [hx, zero_mul]
  · have hy : Y l j = 0 := by
      by_contra hny
      exact hn ⟨l, hx, hny⟩
    rw [hy, mul_zero]

private theorem smul_unit_cancel (u : kˣ) {X Y : Mat n k}
    (h : (u : k) • X = (u : k) • Y) : X = Y := by
  have hh := congrArg (fun Z : Mat n k => ((u⁻¹ : kˣ) : k) • Z) h
  simpa only [smul_smul, Units.inv_mul, one_smul] using hh

private def weightedTranspose (c : Fin n → Fin n → k) : Mat n k →ₗ[k] Mat n k where
  toFun X := Matrix.of fun i j => c j i * X j i
  map_add' X Y := Matrix.ext fun i j => mul_add (c j i) (X j i) (Y j i)
  map_smul' a X := Matrix.ext fun i j => mul_left_comm (c j i) a (X j i)

private abbrev F (gr : Fin n → G) (ε : Bicharacter G k) : Mat n k →ₗ[k] Mat n k :=
  weightedTranspose fun i j => ((twistCoeff gr ε i j)⁻¹ : kˣ).val

private abbrev J (gr : Fin n → G) (ε : Bicharacter G k) : Mat n k →ₗ[k] Mat n k :=
  weightedTranspose fun i j => (twistCoeff gr ε j i).val

private theorem F_apply (gr : Fin n → G) (ε : Bicharacter G k) (X : Mat n k)
    (i j : Fin n) :
    F gr ε X i j = ((twistCoeff gr ε j i)⁻¹ : kˣ).val * X j i := rfl

private theorem weightedTranspose_E (c : Fin n → Fin n → k) (i j : Fin n) :
    weightedTranspose c (E i j) = c i j • (E j i : Mat n k) := by
  apply Matrix.ext
  intro r s
  change c s r * (E i j : Mat n k) s r = c i j * (E j i : Mat n k) r s
  by_cases hi : i = s
  · subst s
    by_cases hj : j = r
    · subst r
      simp only [E, Matrix.single_apply_same]
    · simp only [E, Matrix.single_apply, hj, false_and, and_false, if_false, mul_zero]
  · simp only [E, Matrix.single_apply, hi, false_and, and_false, if_false, mul_zero]

private theorem F_E (gr : Fin n → G) (ε : Bicharacter G k) (i j : Fin n) :
    F gr ε (E i j) = ((twistCoeff gr ε i j)⁻¹ : kˣ).val • (E j i : Mat n k) :=
  weightedTranspose_E _ _ _

private theorem J_E (gr : Fin n → G) (ε : Bicharacter G k) (i j : Fin n) :
    J gr ε (E i j) = (twistCoeff gr ε j i).val • (E j i : Mat n k) :=
  weightedTranspose_E _ _ _

private theorem F_J (gr : Fin n → G) (ε : Bicharacter G k) (X : Mat n k) :
    F gr ε (J gr ε X) = X := by
  apply Matrix.ext
  intro i j
  change ((twistCoeff gr ε j i)⁻¹ : kˣ).val * ((twistCoeff gr ε j i).val * X i j) =
    X i j
  exact Units.inv_mul_cancel_left _ _

private theorem J_F (gr : Fin n → G) (ε : Bicharacter G k) (X : Mat n k) :
    J gr ε (F gr ε X) = X := by
  apply Matrix.ext
  intro i j
  change (twistCoeff gr ε i j).val * (((twistCoeff gr ε i j)⁻¹ : kˣ).val * X i j) =
    X i j
  exact Units.mul_inv_cancel_left _ _

private theorem homogeneous_E (gr : Fin n → G) (i j : Fin n) :
    IsHomogeneous gr (gr i - gr j) (E i j : Mat n k) := by
  intro r s h
  by_cases he : i = r ∧ j = s
  · rcases he with ⟨rfl, rfl⟩
    rfl
  · exact False.elim (h (by simp only [E, Matrix.single_apply, if_neg he]))

private theorem homogeneous_smul {gr : Fin n → G} {g : G} {X : Mat n k}
    (h : IsHomogeneous gr g X) (a : k) : IsHomogeneous gr g (a • X) := by
  intro i j hij
  apply h i j
  intro hz
  exact hij (by simp only [Matrix.smul_apply, hz, smul_zero])

private theorem E_mul (i j l : Fin n) :
    (E i j : Mat n k) * E j l = E i l := by
  simp only [E, Matrix.single_mul_single_same, mul_one]

private theorem E_mul_of_ne (i : Fin n) {j l : Fin n} (s : Fin n) (h : j ≠ l) :
    (E i j : Mat n k) * E l s = 0 :=
  Matrix.single_mul_single_of_ne (c := (1 : k)) i j l h 1

private theorem coeff_degree {ε : Bicharacter G k} (hs : ε.IsSkewSymmetric)
    (gr : Fin n → G) (i j : Fin n) :
    twistCoeff gr ε i j = ε.toFun (gr i - gr j) (gr j) := by
  have h : ε.toFun (gr i) (gr j) =
      ε.toFun (gr i - gr j) (gr j) * ε.toFun (gr j) (gr j) := by
    rw [← ε.map_add_left, sub_add_cancel]
  change ε.toFun (gr i) (gr j) * ε.toFun (gr j) (gr j) = _
  rw [h, mul_assoc, hs (gr j) (gr j), mul_one]

private theorem coeff_cocycle {ε : Bicharacter G k} (hs : ε.IsSkewSymmetric)
    (gr : Fin n → G) (i j l : Fin n) :
    twistCoeff gr ε i j * twistCoeff gr ε j l =
      ε.toFun (gr i - gr j) (gr j - gr l) * twistCoeff gr ε i l := by
  have h₁ : ε.toFun (gr i - gr j) (gr j) =
      ε.toFun (gr i - gr j) (gr j - gr l) * ε.toFun (gr i - gr j) (gr l) := by
    rw [← ε.map_add_right, sub_add_cancel]
  have h₂ : gr i - gr l = (gr i - gr j) + (gr j - gr l) := by abel
  simp only [coeff_degree hs gr]
  rw [h₁, h₂, ε.map_add_left]
  ac_rfl

private theorem inv_cocycle {ε : Bicharacter G k} (hs : ε.IsSkewSymmetric)
    (gr : Fin n → G) (i j l : Fin n) :
    ((twistCoeff gr ε i l)⁻¹ : kˣ).val =
      (ε.toFun (gr i - gr j) (gr j - gr l)).val *
        ((twistCoeff gr ε j l)⁻¹ : kˣ).val * ((twistCoeff gr ε i j)⁻¹ : kˣ).val := by
  let e := ε.toFun (gr i - gr j) (gr j - gr l)
  have h : (twistCoeff gr ε i l)⁻¹ =
      (e * (twistCoeff gr ε j l)⁻¹) * (twistCoeff gr ε i j)⁻¹ := calc
    _ = e * (e * twistCoeff gr ε i l)⁻¹ := by
      rw [mul_inv_rev, mul_inv_cancel_comm_assoc]
    _ = e * (twistCoeff gr ε i j * twistCoeff gr ε j l)⁻¹ := by
      rw [coeff_cocycle hs gr i j l]
    _ = _ := by rw [mul_inv_rev, ← mul_assoc]
  exact congrArg (fun u : kˣ => u.val) h

private theorem F_mul {gr : Fin n → G} {ε : Bicharacter G k}
    (hs : ε.IsSkewSymmetric) {g h : G} {X Y : Mat n k}
    (hx : IsHomogeneous gr g X) (hy : IsHomogeneous gr h Y) :
    F gr ε (X * Y) = (ε.toFun g h : k) • (F gr ε Y * F gr ε X) := by
  apply Matrix.ext
  intro i j
  simp only [F_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hX : X j l = 0
  · simp only [hX, zero_mul, mul_zero]
  by_cases hY : Y l i = 0
  · simp only [hY, zero_mul, mul_zero]
  rw [← hx j l hX, ← hy l i hY, inv_cocycle hs gr j l i]
  ac_rfl

private theorem skew_on_units (gr : Fin n → G) (ε : Bicharacter G k)
    (τ : Mat n k →ₗ[k] Mat n k) (hτ : IsColorInvolution gr ε τ) (i j l : Fin n) :
    ε.toFun (gr i - gr j) (gr j - gr l) * ε.toFun (gr j - gr l) (gr i - gr j) = 1 := by
  let X : Mat n k := E i j
  let Y : Mat n k := E j l
  have hx : IsHomogeneous gr (gr i - gr j) X := homogeneous_E gr i j
  have hy : IsHomogeneous gr (gr j - gr l) Y := homogeneous_E gr j l
  have h₁ := hτ.2.2 _ _ X Y hx hy
  have h₂ := hτ.2.2 _ _ (τ Y) (τ X) (hτ.2.1 _ _ hy) (hτ.2.1 _ _ hx)
  have h := congrArg (fun Z : Mat n k => τ Z) h₁
  change τ (τ (X * Y)) =
    τ ((ε.toFun (gr i - gr j) (gr j - gr l) : k) • (τ Y * τ X)) at h
  rw [τ.map_smul, h₂, hτ.1 X, hτ.1 Y, hτ.1 (X * Y), smul_smul] at h
  have hm : X * Y = E i l := E_mul i j l
  rw [hm] at h
  apply Units.ext
  have he := congrArg (fun Z : Mat n k => Z i l) h
  simpa only [E, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply_same,
    mul_one, Units.val_mul, Units.val_one] using he.symm

private def conj (B : (Mat n k)ˣ) : Mat n k →ₗ[k] Mat n k :=
  (LinearMap.mulRight k B.val).comp (LinearMap.mulLeft k (B⁻¹).val)

private theorem conj_apply (B : (Mat n k)ˣ) (X : Mat n k) :
    conj B X = (B⁻¹).val * X * B.val := rfl

private theorem conj_iff (B : (Mat n k)ˣ) (X Y : Mat n k) :
    conj B X = Y ↔ X * B.val = B.val * Y := by
  rw [conj_apply, mul_assoc]
  exact Units.inv_mul_eq_iff_eq_mul B

private theorem conj_mul (B : (Mat n k)ˣ) (X Y : Mat n k) :
    conj B (X * Y) = conj B X * conj B Y := by
  simp only [conj_apply, mul_assoc, Units.mul_inv_cancel_left]

private theorem conj_inv (B : (Mat n k)ˣ) (X : Mat n k) :
    conj B (conj B⁻¹ X) = X := by
  simp only [conj_apply, inv_inv, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul,
    mul_one]

private theorem color_apply (gr : Fin n → G) (ε : Bicharacter G k)
    (B : (Mat n k)ˣ) (X : Mat n k) :
    matrixColorMap gr ε B X = conj B (F gr ε X) := rfl

private theorem inner_of_units [NeZero n] (A : Mat n k →ₗ[k] Mat n k)
    (ha : Function.Injective A)
    (hm : ∀ i j l s : Fin n, A ((E i j : Mat n k) * E l s) = A (E i j) * A (E l s)) :
    ∃ B : (Mat n k)ˣ, A = conj B := by
  let o : Fin n := 0
  have he : (E o o : Mat n k) ≠ 0 := by
    intro h
    have hz := congrArg (fun X : Mat n k => X o o) h
    exact (one_ne_zero : (1 : k) ≠ 0)
      (by simpa only [E, Matrix.single_apply_same, Matrix.zero_apply] using hz)
  have haoo : A (E o o) ≠ 0 := by
    intro hz
    exact he (ha (hz.trans A.map_zero.symm))
  obtain ⟨r, s, hrs⟩ := exists_entry haoo
  let v : Fin n → k := A (E o o) *ᵥ Pi.single s 1
  have hv : v r ≠ 0 := by
    simpa only [v, Matrix.mulVec_single_one, Matrix.col_apply] using hrs
  have hfix : A (E o o) *ᵥ v = v := by
    change A (E o o) *ᵥ (A (E o o) *ᵥ Pi.single s 1) = v
    rw [Matrix.mulVec_mulVec, ← hm, E_mul]
  let U : Mat n k := Matrix.of fun a b => (A (E b o) *ᵥ v) a
  let L : Mat n k := Matrix.of fun a b => A (E o a) r b * (v r)⁻¹
  have hLU : L * U = 1 := by
    apply Matrix.ext
    intro i j
    have hij : (L * U) i j = (A (E o i) *ᵥ (A (E j o) *ᵥ v)) r * (v r)⁻¹ := by
      simp only [Matrix.mul_apply, Matrix.mulVec_apply_eq_sum, Finset.sum_mul,
        L, U, Matrix.of_apply]
      apply Finset.sum_congr rfl
      intro a _
      ac_rfl
    rw [hij, Matrix.mulVec_mulVec, ← hm]
    by_cases h : i = j
    · subst j
      rw [E_mul, hfix, Matrix.one_apply_eq, mul_inv_cancel₀ hv]
    · rw [E_mul_of_ne o o h, A.map_zero, Matrix.zero_mulVec, Pi.zero_apply,
        zero_mul, Matrix.one_apply_ne h]
  obtain ⟨W, hW⟩ := isUnit_iff_exists_inv'.mpr ⟨L, hLU⟩
  change W.val = U at hW
  refine ⟨W⁻¹, linear_ext_units fun i j => ?_⟩
  symm
  -- The columns of the intertwining matrix are the vectors A(E_{i,o}) v.
  have hcol : A (E i j) * W.val = W.val * E i j := by
    rw [hW]
    apply Matrix.ext
    intro a b
    have hb : (A (E i j) * U) a b =
        (A (E i j) *ᵥ (A (E b o) *ᵥ v)) a := by
      simp only [Matrix.mul_apply, Matrix.mulVec_apply_eq_sum, U, Matrix.of_apply]
    rw [hb, Matrix.mulVec_mulVec, ← hm]
    by_cases hj : j = b
    · subst b
      rw [E_mul]
      symm
      exact (Matrix.mul_single_apply_same (c := (1 : k)) i j a U).trans (mul_one _)
    · rw [E_mul_of_ne i o hj, A.map_zero, Matrix.zero_mulVec, Pi.zero_apply]
      exact (Matrix.mul_single_apply_of_ne (c := (1 : k)) i j a b (Ne.symm hj) U).symm
  rw [conj_apply, inv_inv, ← hcol, Units.mul_inv_cancel_right]

private theorem color_is_conj [NeZero n] {gr : Fin n → G} {ε : Bicharacter G k}
    (hs : ε.IsSkewSymmetric) {τ : Mat n k →ₗ[k] Mat n k}
    (hτ : IsColorInvolution gr ε τ) : ∃ B : (Mat n k)ˣ, τ = matrixColorMap gr ε B := by
  let A := τ.comp (J gr ε)
  have hinj : Function.Injective A := by
    intro X Y h
    change τ (J gr ε X) = τ (J gr ε Y) at h
    have hj : J gr ε X = J gr ε Y := by
      simpa only [hτ.1] using congrArg (fun Z : Mat n k => τ Z) h
    simpa only [F_J] using congrArg (fun Z : Mat n k => F gr ε Z) hj
  have hm : ∀ i j l s : Fin n, A ((E i j : Mat n k) * E l s) =
      A (E i j) * A (E l s) := by
    intro i j l s
    have h₁ : IsHomogeneous gr (gr j - gr i) (J gr ε (E i j)) := by
      rw [J_E]
      exact homogeneous_smul (homogeneous_E gr j i) _
    have h₂ : IsHomogeneous gr (gr s - gr l) (J gr ε (E l s)) := by
      rw [J_E]
      exact homogeneous_smul (homogeneous_E gr s l) _
    have hf := F_mul hs h₂ h₁
    have hj := congrArg (fun Z : Mat n k => J gr ε Z) hf
    change J gr ε (F gr ε (J gr ε (E l s) * J gr ε (E i j))) =
      J gr ε ((ε.toFun (gr s - gr l) (gr j - gr i) : k) •
        (F gr ε (J gr ε (E i j)) * F gr ε (J gr ε (E l s)))) at hj
    simp only [J_F, F_J, LinearMap.map_smul] at hj
    have ht := hτ.2.2 _ _ _ _ h₂ h₁
    rw [hj, τ.map_smul] at ht
    exact smul_unit_cancel _ ht
  obtain ⟨B, hB⟩ := inner_of_units A hinj hm
  refine ⟨B, LinearMap.ext fun X => ?_⟩
  have h := LinearMap.congr_fun hB (F gr ε X)
  change τ (J gr ε (F gr ε X)) = conj B (F gr ε X) at h
  simpa only [J_F, color_apply] using h

private theorem conj_eq_iff [NeZero n] (B₁ B₂ : (Mat n k)ˣ) :
    conj B₁ = conj B₂ ↔ ∃ c : kˣ, B₂.val = (c : k) • B₁.val := by
  constructor
  · intro h
    let U : (Mat n k)ˣ := B₂ * B₁⁻¹
    have hc : U.val ∈ Set.range (Matrix.scalar (Fin n)) := by
      apply Matrix.mem_range_scalar_iff_commute_single'.2
      intro i j
      let X : Mat n k := E i j
      have hh := congrArg (fun Z : Mat n k => B₂.val * Z * (B₁⁻¹).val)
        (LinearMap.congr_fun h X)
      change X * U.val = U.val * X
      symm
      simpa only [conj_apply, U, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left,
        Units.mul_inv, mul_one] using hh
    obtain ⟨a, ha⟩ := hc
    have hscalar : U.val = a • (1 : Mat n k) := by
      rw [← ha, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    have ha0 : a ≠ 0 := by
      intro hz
      exact unit_ne_zero U (by simpa only [hz, zero_smul] using hscalar)
    refine ⟨Units.mk0 a ha0, ?_⟩
    change B₂.val = a • B₁.val
    have hh := congrArg (fun Z : Mat n k => Z * B₁.val) hscalar
    simpa only [U, Units.val_mul, Units.inv_mul_cancel_right, Matrix.smul_mul,
      one_mul] using hh
  · rintro ⟨c, hc⟩
    apply LinearMap.ext
    intro X
    symm
    apply (conj_iff B₂ X (conj B₁ X)).2
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, (conj_iff B₁ X _).1 rfl]

private theorem color_eq_iff [NeZero n] (gr : Fin n → G) (ε : Bicharacter G k)
    (B₁ B₂ : (Mat n k)ˣ) :
    matrixColorMap gr ε B₁ = matrixColorMap gr ε B₂ ↔
      ∃ c : kˣ, B₂.val = (c : k) • B₁.val := by
  rw [← conj_eq_iff]
  constructor
  · intro h
    apply LinearMap.ext
    intro X
    simpa only [color_apply, F_J] using LinearMap.congr_fun h (J gr ε X)
  · intro h
    apply LinearMap.ext
    intro X
    simpa only [color_apply] using LinearMap.congr_fun h (F gr ε X)

private theorem support_inverse (f g : Fin n → G) (B : (Mat n k)ˣ)
    (h : ∀ i j, B.val i j ≠ 0 → f i = g j) :
    ∀ i j, (B⁻¹).val i j ≠ 0 → g i = f j := by
  classical
  let D (u : Fin n → G) (a : G) : Mat n k :=
    Matrix.diagonal fun i => if u i = a then 1 else 0
  have hD (a : G) : D f a * B.val = B.val * D g a := by
    apply Matrix.ext
    intro i j
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : B.val i j = 0
    · rw [hij, mul_zero, zero_mul]
    · rw [h i j hij, mul_comm]
  intro i j hij
  by_contra hn
  have he : D g (g i) * (B⁻¹).val = (B⁻¹).val * D f (g i) := by
    have hh := congrArg (fun X : Mat n k => (B⁻¹).val * X * (B⁻¹).val) (hD (g i))
    symm
    simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one] using hh
  have hh := congrArg (fun X : Mat n k => X i j) he
  exact hij (by
    simpa only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, if_true,
      if_neg (Ne.symm hn), one_mul, mul_zero] using hh)

private theorem form_inverse {gr : Fin n → G} {d : G} {B : (Mat n k)ˣ}
    (h : IsFormHomogeneous gr d B.val) : IsFormHomogeneous gr d (B⁻¹).val := by
  intro i j hij
  have hh := support_inverse gr (fun a => d - gr a) B
    (fun a b hab => (eq_sub_iff_add_eq).2 (h a b hab)) i j hij
  change d - gr i = gr j at hh
  have he := (eq_sub_iff_add_eq).1 hh.symm
  simpa only [add_comm] using he

private theorem mul_E_mul_entry (X Y : Mat n k) (i j r s : Fin n) :
    (X * (E i j : Mat n k) * Y : Mat n k) r s = X r i * Y j s := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  calc
    (∑ a : Fin n, X r a * ((E i j : Mat n k) * Y) a s) =
        X r i * ((E i j : Mat n k) * Y) i s :=
      Fintype.sum_eq_single i (fun a ha => by
        rw [Matrix.single_mul_apply_of_ne (c := (1 : k)) i j a s ha Y, mul_zero])
    _ = _ := by rw [Matrix.single_mul_apply_same (c := (1 : k)) i j s Y, one_mul]

private theorem color_E_entry (gr : Fin n → G) (ε : Bicharacter G k)
    (B : (Mat n k)ˣ) (i j r s : Fin n) :
    matrixColorMap gr ε B (E i j) r s =
      ((twistCoeff gr ε i j)⁻¹ : kˣ).val * ((B⁻¹).val r j * B.val i s) := by
  rw [color_apply, F_E, (conj B).map_smul, conj_apply, Matrix.smul_apply, smul_eq_mul,
    mul_E_mul_entry]

private theorem form_of_preserves [NeZero n] {gr : Fin n → G} {ε : Bicharacter G k}
    {B : (Mat n k)ˣ}
    (h : ∀ g X, IsHomogeneous gr g X → IsHomogeneous gr g (matrixColorMap gr ε B X)) :
    ∃ d, IsFormHomogeneous gr d B.val := by
  obtain ⟨r, j, hrj⟩ := exists_entry (unit_ne_zero B⁻¹)
  refine ⟨gr r + gr j, ?_⟩
  intro i s his
  have hx : matrixColorMap gr ε B (E i j) r s ≠ 0 := by
    rw [color_E_entry]
    exact mul_ne_zero (Units.ne_zero _) (mul_ne_zero hrj his)
  have hh := h _ _ (homogeneous_E gr i j) r s hx
  calc
    gr i + gr s = (gr i - gr j) + gr s + gr j := by abel
    _ = gr r + gr j := by rw [← hh, sub_add_cancel]

private theorem preserves_of_form {gr : Fin n → G} (ε : Bicharacter G k)
    {B : (Mat n k)ˣ} {d : G} (hb : IsFormHomogeneous gr d B.val)
    {g : G} {X : Mat n k} (hx : IsHomogeneous gr g X) :
    IsHomogeneous gr g (matrixColorMap gr ε B X) := by
  intro i j hij
  rw [color_apply, conj_apply] at hij
  obtain ⟨r, hr, hrj⟩ := mul_entry_witness hij
  obtain ⟨s, his, hsr⟩ := mul_entry_witness hr
  have hxr : X r s ≠ 0 := by
    intro hz
    exact hsr (by rw [F_apply, hz, mul_zero])
  have h₁ := form_inverse hb i s his
  have h₂ := hb r j hrj
  have h₃ := hx r s hxr
  calc
    gr i - gr j = (gr i + gr s) - (gr r + gr j) + (gr r - gr s) := by abel
    _ = g := by rw [h₁, h₂, sub_self, zero_add, h₃]

private def transposeUnit (B : (Mat n k)ˣ) : (Mat n k)ˣ where
  val := B.valᵀ
  inv := (B⁻¹).valᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

private theorem transposeUnit_val (B : (Mat n k)ˣ) : (transposeUnit B).val = B.valᵀ := rfl

private theorem transposeUnit_inv_val (B : (Mat n k)ˣ) :
    ((transposeUnit B)⁻¹).val = (B⁻¹).valᵀ := rfl

private def diagonalUnit (u : Fin n → kˣ) : (Mat n k)ˣ where
  val := Matrix.diagonal fun i => (u i).val
  inv := Matrix.diagonal fun i => ((u i)⁻¹ : kˣ).val
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal']
    simp only [Units.mul_inv, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal']
    simp only [Units.inv_mul, Matrix.diagonal_one]

private theorem diagonalUnit_val (u : Fin n → kˣ) :
    (diagonalUnit u).val = Matrix.diagonal (fun i => (u i).val) := rfl

private theorem diagonalUnit_inv_val (u : Fin n → kˣ) :
    ((diagonalUnit u)⁻¹).val = Matrix.diagonal (fun i => ((u i)⁻¹ : kˣ).val) := rfl

private def χ (ε : Bicharacter G k) (d a : G) : kˣ :=
  ε.toFun a d * ε.toFun a a

private theorem χ_add {ε : Bicharacter G k} (hs : ε.IsSkewSymmetric) (d a b : G) :
    χ ε d (a + b) = χ ε d a * χ ε d b := by
  unfold χ
  simp only [ε.map_add_left, ε.map_add_right]
  calc
    _ = ((ε.toFun a d * ε.toFun a a) * (ε.toFun b d * ε.toFun b b)) *
        (ε.toFun a b * ε.toFun b a) := by ac_rfl
    _ = _ := by rw [hs a b, mul_one]

private theorem square_coeff {ε : Bicharacter G k} (hs : ε.IsSkewSymmetric)
    (gr : Fin n → G) (d : G) (i j : Fin n) :
    (twistCoeff gr ε i j)⁻¹ * (ε.toFun (gr i - gr j) (d - gr i))⁻¹ =
      (χ ε d (gr i))⁻¹ * χ ε d (gr j) := by
  let g := gr i - gr j
  have hg : g + gr j = gr i := sub_add_cancel _ _
  have hc : χ ε d (gr i) = χ ε d g * χ ε d (gr j) := by
    rw [← χ_add hs d, hg]
  have hd : gr j + (d - gr i) + g = d := by
    dsimp [g]
    abel
  have hprod : twistCoeff gr ε i j * ε.toFun g (d - gr i) = χ ε d g := calc
    _ = ε.toFun g (gr j + (d - gr i)) := by
      rw [coeff_degree hs gr, ε.map_add_right]
    _ = ε.toFun g (gr j + (d - gr i)) * (ε.toFun g g * ε.toFun g g) := by
      rw [hs g g, mul_one]
    _ = χ ε d g := by
      rw [← mul_assoc, ← ε.map_add_right, hd, χ]
  change (twistCoeff gr ε i j)⁻¹ * (ε.toFun g (d - gr i))⁻¹ = _
  calc
    _ = (twistCoeff gr ε i j * ε.toFun g (d - gr i))⁻¹ := by rw [mul_inv_rev, mul_comm]
    _ = (χ ε d g)⁻¹ := by rw [hprod]
    _ = _ := by rw [hc, mul_inv_rev, inv_mul_cancel_comm]

private abbrev colorDiagonal (gr : Fin n → G) (ε : Bicharacter G k) (d : G) :
    (Mat n k)ˣ := diagonalUnit fun i => χ ε d (gr i)

private abbrev transposeRatio (B : (Mat n k)ˣ) : (Mat n k)ˣ := B⁻¹ * transposeUnit B

private theorem conj_diagonal_E (u : Fin n → kˣ) (i j : Fin n) :
    conj (diagonalUnit u) (E i j) = (((u i)⁻¹ * u j : kˣ) : k) • (E i j : Mat n k) := by
  apply Matrix.ext
  intro r s
  simp only [conj_apply, diagonalUnit_val, diagonalUnit_inv_val, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Units.val_mul]
  by_cases hr : i = r
  · subst r
    by_cases hs : j = s
    · subst s
      simp only [E, Matrix.single_apply_same, mul_one]
    · simp only [E, Matrix.single_apply, hs, and_false, if_false, mul_zero, zero_mul]
  · simp only [E, Matrix.single_apply, hr, false_and, if_false, mul_zero, zero_mul]

private theorem conjugate_transpose_twice (B : (Mat n k)ˣ) (X : Mat n k) :
    conj B (conj B Xᵀ)ᵀ = conj (transposeRatio B)⁻¹ X := by
  simp only [conj_apply, Matrix.transpose_mul, Matrix.transpose_transpose, mul_inv_rev,
    inv_inv, Units.val_mul, transposeUnit_val, transposeUnit_inv_val, mul_assoc]

private theorem F_color_E {gr : Fin n → G} {ε : Bicharacter G k}
    (hs : ε.IsSkewSymmetric) {B : (Mat n k)ˣ} {d : G}
    (hb : IsFormHomogeneous gr d B.val) (i j : Fin n) :
    F gr ε (matrixColorMap gr ε B (E i j)) =
      ((ε.toFun (gr i - gr j) (d - gr i))⁻¹ : kˣ).val •
        (matrixColorMap gr ε B (E i j))ᵀ := by
  let X := matrixColorMap gr ε B (E i j)
  have hX : IsHomogeneous gr (gr i - gr j) X :=
    preserves_of_form ε hb (homogeneous_E gr i j)
  apply Matrix.ext
  intro r s
  change F gr ε X r s = ((ε.toFun (gr i - gr j) (d - gr i))⁻¹ : kˣ).val * X s r
  rw [F_apply]
  by_cases h : X s r = 0
  · simp only [h, mul_zero]
  · have hB : B.val i r ≠ 0 := by
      intro hz
      apply h
      change matrixColorMap gr ε B (E i j) s r = 0
      simp only [color_E_entry, hz, mul_zero]
    have hr : gr r = d - gr i :=
      eq_sub_iff_add_eq.2 (by simpa only [add_comm] using hb i r hB)
    rw [coeff_degree hs gr, hX s r h, hr]

private theorem color_square {gr : Fin n → G} {ε : Bicharacter G k}
    (hs : ε.IsSkewSymmetric) {B : (Mat n k)ˣ} {d : G}
    (hb : IsFormHomogeneous gr d B.val) (X : Mat n k) :
    matrixColorMap gr ε B (matrixColorMap gr ε B X) =
      conj (transposeRatio B)⁻¹ (conj (colorDiagonal gr ε d) X) := by
  let T := matrixColorMap gr ε B
  have hh : T.comp T = (conj (transposeRatio B)⁻¹).comp (conj (colorDiagonal gr ε d)) := by
    apply linear_ext_units
    intro i j
    let u := (twistCoeff gr ε i j)⁻¹
    let v := (ε.toFun (gr i - gr j) (d - gr i))⁻¹
    have hE : T (E i j) = (u : k) • conj B (E j i) := by
      change matrixColorMap gr ε B (E i j) = _
      rw [color_apply, F_E, (conj B).map_smul]
    change matrixColorMap gr ε B (T (E i j)) =
      conj (transposeRatio B)⁻¹ (conj (colorDiagonal gr ε d) (E i j))
    calc
      _ = (v : k) • conj B (T (E i j))ᵀ := by
        rw [color_apply, F_color_E hs hb, (conj B).map_smul]
      _ = ((v * u : kˣ) : k) • conj (transposeRatio B)⁻¹ (E i j) := by
        have ht : (E j i : Mat n k) = (E i j : Mat n k)ᵀ :=
          (Matrix.transpose_single i j (1 : k)).symm
        rw [hE, Matrix.transpose_smul, (conj B).map_smul, smul_smul, Units.val_mul,
          ht, conjugate_transpose_twice]
      _ = _ := by
        have hc : v * u = (χ ε d (gr i))⁻¹ * χ ε d (gr j) :=
          (mul_comm v u).trans (square_coeff hs gr d i j)
        rw [hc, conj_diagonal_E, (conj (transposeRatio B)⁻¹).map_smul]
  exact LinearMap.congr_fun hh X

private theorem square_iff_conj {gr : Fin n → G} {ε : Bicharacter G k}
    (hs : ε.IsSkewSymmetric) {B : (Mat n k)ˣ} {d : G}
    (hb : IsFormHomogeneous gr d B.val) :
    (∀ X, matrixColorMap gr ε B (matrixColorMap gr ε B X) = X) ↔
      conj (colorDiagonal gr ε d) = conj (transposeRatio B) := by
  constructor
  · intro h
    apply LinearMap.ext
    intro X
    have h' := (color_square hs hb X).symm.trans (h X)
    have hh := congrArg (fun Z : Mat n k => conj (transposeRatio B) Z) h'
    simpa only [conj_inv] using hh
  · intro h X
    rw [color_square hs hb X, h]
    simpa only [inv_inv] using conj_inv (transposeRatio B)⁻¹ X

private theorem symmetry_iff_ratio {gr : Fin n → G} {ε : Bicharacter G k}
    {B : (Mat n k)ˣ} {d : G} {a : k} :
    IsColorSymmetric gr ε d a B.val ↔
      (transposeRatio B).val = a • (colorDiagonal gr ε d).val := by
  have he : IsColorSymmetric gr ε d a B.val ↔
      B.valᵀ = B.val * (a • (colorDiagonal gr ε d).val) := by
    rw [Matrix.mul_smul]
    constructor
    · intro h
      apply Matrix.ext
      intro i j
      calc
        B.valᵀ i j = a * (ε.toFun (gr j) d : k) * (ε.toFun (gr j) (gr j) : k) *
            B.val i j := h i j
        _ = (a • (B.val * (colorDiagonal gr ε d).val)) i j := by
          simp only [diagonalUnit_val, Matrix.smul_apply, Matrix.mul_diagonal, χ,
            Units.val_mul, smul_eq_mul]
          ac_rfl
    · intro h i j
      have hh := congrArg (fun X : Mat n k => X i j) h
      change B.val j i = (a • (B.val * (colorDiagonal gr ε d).val)) i j at hh
      simp only [diagonalUnit_val, Matrix.smul_apply, Matrix.mul_diagonal, χ,
        Units.val_mul, smul_eq_mul] at hh
      exact hh.trans (by ac_rfl)
  rw [he]
  exact (Units.inv_mul_eq_iff_eq_mul B).symm

private theorem sign_square [NeZero n] {gr : Fin n → G} {ε : Bicharacter G k}
    (hs : ε.IsSkewSymmetric) {B : (Mat n k)ˣ} {d : G} {a : k}
    (hb : IsFormHomogeneous gr d B.val) (ha : IsColorSymmetric gr ε d a B.val) :
    a ^ 2 = 1 := by
  obtain ⟨i, j, hij⟩ := exists_entry (unit_ne_zero B)
  have hc : (χ ε d (gr i) * χ ε d (gr j)) = 1 := by
    rw [← χ_add hs, hb i j hij, χ, hs d d]
  have hc' : (χ ε d (gr i)).val * (χ ε d (gr j)).val = 1 :=
    congrArg (fun u : kˣ => u.val) hc
  have h₁ : B.val j i = a * (χ ε d (gr j)).val * B.val i j := by
    simpa only [χ, Units.val_mul, mul_assoc] using ha i j
  have h₂ : B.val i j = a * (χ ε d (gr i)).val * B.val j i := by
    simpa only [χ, Units.val_mul, mul_assoc] using ha j i
  apply mul_right_cancel₀ hij
  calc
    a ^ 2 * B.val i j = (a * (χ ε d (gr i)).val) *
        (a * (χ ε d (gr j)).val * B.val i j) := by
      rw [pow_two, ← mul_one (a * a), ← hc']
      ac_rfl
    _ = B.val i j := by rw [← h₁, ← h₂]
    _ = 1 * B.val i j := (one_mul _).symm

private theorem classify [NeZero n] (gr : Fin n → G) (ε : Bicharacter G k)
    (hs : ε.IsSkewSymmetric) (τ : Mat n k →ₗ[k] Mat n k) :
    IsColorInvolution gr ε τ ↔
      ∃ (B : (Mat n k)ˣ) (d : G) (a : k), a ^ 2 = 1 ∧
        IsFormHomogeneous gr d B.val ∧ IsColorSymmetric gr ε d a B.val ∧
        τ = matrixColorMap gr ε B := by
  constructor
  · intro h
    obtain ⟨B, rfl⟩ := color_is_conj hs h
    obtain ⟨d, hd⟩ := form_of_preserves h.2.1
    have hc := (square_iff_conj hs hd).1 h.1
    obtain ⟨a, ha⟩ := (conj_eq_iff (colorDiagonal gr ε d) (transposeRatio B)).1 hc
    have hsym : IsColorSymmetric gr ε d (a : k) B.val := symmetry_iff_ratio.2 ha
    exact ⟨B, d, a, sign_square hs hd hsym, hd, hsym, rfl⟩
  · rintro ⟨B, d, a, ha, hd, hsym, rfl⟩
    have ha0 : a ≠ 0 := by
      intro hz
      exact (zero_ne_one : (0 : k) ≠ 1)
        (by simpa only [hz, pow_two, zero_mul] using ha)
    have hratio := symmetry_iff_ratio.1 hsym
    have hc := (conj_eq_iff (colorDiagonal gr ε d) (transposeRatio B)).2
      ⟨Units.mk0 a ha0, hratio⟩
    refine ⟨(square_iff_conj hs hd).2 hc, fun g X hx => preserves_of_form ε hd hx, ?_⟩
    intro g h X Y hx hy
    simp only [color_apply, F_mul hs hx hy, LinearMap.map_smul, conj_mul]

private theorem grading_inverse {gr : Fin n → G} {P : (Mat n k)ˣ}
    (hp : IsGradingPreserving gr P.val) : IsGradingPreserving gr (P⁻¹).val :=
  support_inverse gr gr P hp

private theorem F_mul_left {gr : Fin n → G} (ε : Bicharacter G k)
    {P : Mat n k} (hp : IsGradingPreserving gr P) (X : Mat n k) :
    F gr ε (P * X) = F gr ε X * Pᵀ := by
  apply Matrix.ext
  intro i j
  simp only [F_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : P j l = 0
  · simp only [h, mul_zero, zero_mul]
  · have hc : twistCoeff gr ε j i = twistCoeff gr ε l i := by
      unfold twistCoeff
      rw [hp j l h]
    rw [hc]
    ac_rfl

private theorem F_mul_right {gr : Fin n → G} (ε : Bicharacter G k)
    {P : Mat n k} (hp : IsGradingPreserving gr P) (X : Mat n k) :
    F gr ε (X * P) = Pᵀ * F gr ε X := by
  apply Matrix.ext
  intro i j
  simp only [F_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : P l i = 0
  · simp only [h, mul_zero, zero_mul]
  · have hc : twistCoeff gr ε j i = twistCoeff gr ε j l := by
      unfold twistCoeff
      rw [hp l i h]
    rw [hc]
    ac_rfl

private abbrev congruenceUnit (B P : (Mat n k)ˣ) : (Mat n k)ˣ :=
  transposeUnit P⁻¹ * B * P⁻¹

private theorem color_covariance {gr : Fin n → G} (ε : Bicharacter G k)
    {P : (Mat n k)ˣ} (hp : IsGradingPreserving gr P.val) (B : (Mat n k)ˣ) (X : Mat n k) :
    matrixColorMap gr ε (congruenceUnit B P) (P.val * X * (P⁻¹).val) =
      P.val * matrixColorMap gr ε B X * (P⁻¹).val := by
  have hc (Z : Mat n k) : P.valᵀ * ((P⁻¹).valᵀ * Z) = Z :=
    Units.mul_inv_cancel_left (transposeUnit P) Z
  simp only [color_apply, F_mul_right ε (grading_inverse hp), F_mul_left ε hp, conj_apply,
    congruenceUnit, mul_inv_rev, inv_inv, Units.val_mul, transposeUnit_val,
    transposeUnit_inv_val, mul_assoc, hc]

private theorem classify_conjugate [NeZero n] (gr : Fin n → G) (ε : Bicharacter G k)
    (B₁ B₂ : (Mat n k)ˣ) :
    (∃ P : (Mat n k)ˣ, IsGradingPreserving gr P.val ∧
      ∀ X, matrixColorMap gr ε B₂ (P.val * X * (P⁻¹).val) =
        P.val * matrixColorMap gr ε B₁ X * (P⁻¹).val) ↔
    (∃ (P : (Mat n k)ˣ) (c : kˣ), IsGradingPreserving gr P.val ∧
      B₂.val = (c : k) • ((P⁻¹).valᵀ * B₁.val * (P⁻¹).val)) := by
  constructor
  · rintro ⟨P, hp, h⟩
    have he : matrixColorMap gr ε B₂ = matrixColorMap gr ε (congruenceUnit B₁ P) := by
      apply LinearMap.ext
      intro Y
      have hy : P.val * conj P Y * (P⁻¹).val = Y := by
        simpa only [conj_apply, inv_inv] using conj_inv P⁻¹ Y
      simpa only [hy] using (h (conj P Y)).trans (color_covariance ε hp B₁ (conj P Y)).symm
    obtain ⟨c, hc⟩ := (color_eq_iff gr ε (congruenceUnit B₁ P) B₂).1 he.symm
    exact ⟨P, c, hp, hc⟩
  · rintro ⟨P, c, hp, hc⟩
    have he := (color_eq_iff gr ε (congruenceUnit B₁ P) B₂).2 ⟨c, hc⟩
    refine ⟨P, hp, fun X => ?_⟩
    rw [← he]
    exact color_covariance ε hp B₁ X

theorem main_proof :
    (∀ (G k : Type) [AddCommGroup G] [Field k] (n : ℕ) [NeZero n]
      (gr : Fin n → G) (ε : Bicharacter G k)
      (τ : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k),
      IsColorInvolution gr ε τ →
      ∀ i j l : Fin n,
        ε.toFun (gr i - gr j) (gr j - gr l) * ε.toFun (gr j - gr l) (gr i - gr j) = 1) ∧
    (∀ (G k : Type) [AddCommGroup G] [Field k] (n : ℕ) [NeZero n]
      (gr : Fin n → G) (ε : Bicharacter G k),
      ε.IsSkewSymmetric →
      ∀ (τ : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k),
        IsColorInvolution gr ε τ ↔
          ∃ (B : (Matrix (Fin n) (Fin n) k)ˣ) (d : G) (lam : k),
            lam ^ 2 = 1 ∧
            IsFormHomogeneous gr d B.val ∧
            IsColorSymmetric gr ε d lam B.val ∧
            τ = matrixColorMap gr ε B) ∧
    (∀ (G k : Type) [AddCommGroup G] [Field k] (n : ℕ) [NeZero n]
      (gr : Fin n → G) (ε : Bicharacter G k)
      (B₁ B₂ : (Matrix (Fin n) (Fin n) k)ˣ),
      matrixColorMap gr ε B₁ = matrixColorMap gr ε B₂ ↔
        ∃ c : kˣ, B₂.val = (c : k) • B₁.val) ∧
    (∀ (G k : Type) [AddCommGroup G] [Field k] (n : ℕ) [NeZero n]
      (gr : Fin n → G) (ε : Bicharacter G k)
      (B₁ B₂ : (Matrix (Fin n) (Fin n) k)ˣ),
      (∃ P : (Matrix (Fin n) (Fin n) k)ˣ,
        IsGradingPreserving gr P.val ∧
        ∀ X, matrixColorMap gr ε B₂ (P.val * X * (P⁻¹).val) =
          P.val * matrixColorMap gr ε B₁ X * (P⁻¹).val) ↔
      (∃ (P : (Matrix (Fin n) (Fin n) k)ˣ) (c : kˣ),
        IsGradingPreserving gr P.val ∧
        B₂.val = (c : k) • ((P⁻¹).valᵀ * B₁.val * (P⁻¹).val))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G k _ _ n _ gr ε τ h i j l
    exact skew_on_units gr ε τ h i j l
  · intro G k _ _ n _ gr ε hs τ
    exact classify gr ε hs τ
  · intro G k _ _ n _ gr ε B₁ B₂
    exact color_eq_iff gr ε B₁ B₂
  · intro G k _ _ n _ gr ε B₁ B₂
    exact classify_conjugate gr ε B₁ B₂

end ColorInvolutionProof

theorem OMA.solution : type_of% @OMA.S_mo_372557.main := ColorInvolutionProof.main_proof
