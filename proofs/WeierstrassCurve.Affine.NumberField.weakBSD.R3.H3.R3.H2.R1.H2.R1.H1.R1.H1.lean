import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H1_R1
import Mathlib

-- Formalization by @oskarfreye of the finite-group step posed by @fd44fdg.
private abbrev CircleQ := AddCircle (1 : ℚ)

-- An element of order m exhausts the m-torsion in the rational circle.
private theorem fullTorsion {m : ℕ} (hm : m ≠ 0) {g : CircleQ}
    (hg : addOrderOf g = m) (z : CircleQ) (hz : m • z = 0) :
    ∃ i : ℤ, i • g = z := by
  have reg : IsSMulRegular ℚ m := by
    intro a b hab
    simp only [nsmul_eq_mul] at hab
    exact mul_left_cancel₀ (by exact_mod_cast hm : (m : ℚ) ≠ 0) hab
  let T := {w : CircleQ | m • w = 0}
  let C : Set CircleQ := AddSubgroup.zmultiples g
  have hsub : C ⊆ T := by
    rintro w ⟨i, rfl⟩
    change m • (i • g) = 0
    rw [smul_comm, ← hg, addOrderOf_nsmul_eq_zero, smul_zero]
  have hT := AddCircle.finite_torsion_of_isSMulRegular (1 : ℚ) m reg
  have : Finite (AddSubgroup.zmultiples g) := (hT.subset hsub).to_subtype
  have hC : C.encard = m := by
    change ENat.card (AddSubgroup.zmultiples g) = _
    rw [ENat.card_eq_coe_natCard, Nat.card_zmultiples, hg]
  have heq : C = T := hT.eq_of_subset_of_encard_le' hsub (by
    rw [hC]
    exact AddCircle.card_torsion_le_of_isSMulRegular (1 : ℚ) m hm reg)
  have := heq.symm ▸ (show z ∈ T from hz)
  exact this

-- A character pairing with a maximal-order element attains the full exponent.
private theorem fullPair {A : Type} [AddCommGroup A] [Finite A]
    (e : A →+ A →+ CircleQ) (nd : ∀ a : A, (∀ b, e a b = 0) → a = 0) :
    ∃ x y : A, addOrderOf x = AddMonoid.exponent A ∧
      addOrderOf y = AddMonoid.exponent A ∧ addOrderOf (e x y) = AddMonoid.exponent A := by
  obtain ⟨x, hx⟩ := AddMonoid.exists_addOrderOf_eq_exponent (G := A) AddMonoid.ExponentExists.of_finite
  let h := e x
  let B := h.range
  have : Finite B := Finite.of_surjective h.rangeRestrict h.rangeRestrict_surjective
  obtain ⟨b, hb⟩ := AddMonoid.exists_addOrderOf_eq_exponent (G := B) AddMonoid.ExponentExists.of_finite
  obtain ⟨y, hy⟩ := h.rangeRestrict_surjective b
  have hord : addOrderOf (e x y) = AddMonoid.exponent B := by
    change addOrderOf ((h.rangeRestrict y : B) : CircleQ) = _
    rw [hy, AddSubgroup.addOrderOf_coe, hb]
  have hxy : addOrderOf (e x y) ∣ addOrderOf y := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  have hxe : addOrderOf x ∣ addOrderOf (e x y) := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply nd
    intro a
    rw [map_nsmul, AddMonoidHom.nsmul_apply, hord]
    exact congrArg Subtype.val (AddMonoid.exponent_nsmul_eq_zero (h.rangeRestrict a))
  have hyx : addOrderOf y ∣ addOrderOf x := hx ▸ AddMonoid.addOrder_dvd_exponent y
  have hgy := Nat.dvd_antisymm hxy (hyx.trans hxe)
  have hgx := Nat.dvd_antisymm (hxy.trans hyx) hxe
  exact ⟨x, y, hx, hgy.symm.trans (hgx.trans hx), hgx.trans hx⟩

private noncomputable abbrev torsCount (A : Type) [AddCommGroup A] :=
  Nat.card {x : A // (3 : ℕ) • x = 0}

private theorem torsCongr {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A ≃+ B) :
    torsCount A = torsCount B := by
  apply Nat.card_congr
  exact
    { toFun := fun x => ⟨f x.1, by rw [← map_nsmul, x.2, map_zero]⟩
      invFun := fun y => ⟨f.symm y.1, by rw [← map_nsmul, y.2, map_zero]⟩
      left_inv := fun _ => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (f.apply_symm_apply _) }

private theorem torsProd (A B : Type) [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] : torsCount (A × B) = torsCount A * torsCount B := by
  let F : {x : A × B // (3 : ℕ) • x = 0} ≃
      {x : A // (3 : ℕ) • x = 0} × {y : B // (3 : ℕ) • y = 0} :=
    { toFun := fun x => (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), Prod.ext y.1.2 y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr F).trans (Nat.card_prod _ _)

private abbrev perpendicular {A : Type} [AddCommGroup A] (e : A →+ A →+ CircleQ) (x y : A) :=
  (e x).ker ⊓ (e.flip y).ker

private def sumPlane {A : Type} [AddCommGroup A] (e : A →+ A →+ CircleQ) (x y : A) :
    (AddSubgroup.zmultiples x × AddSubgroup.zmultiples y) × perpendicular e x y →+ A where
  toFun t := (t.1.1 : A) + t.1.2 + t.2
  map_zero' := by simp
  map_add' u v := by
    change ((_ + _ : A) + (_ + _) + (_ + _)) = ((_ + _) + _) + ((_ + _) + _)
    abel

private theorem skewPair {A : Type} [AddCommGroup A] (e : A →+ A →+ CircleQ)
    (alt : ∀ a, e a a = 0) (x y : A) : e x y = -e y x := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [map_add, AddMonoidHom.add_apply, alt, zero_add, add_zero] using alt (y + x)

-- Coordinates along the two cyclic summands are detected by the two pairings.
private theorem planeBijective {A : Type} [AddCommGroup A] [Finite A] (e : A →+ A →+ CircleQ)
    (alt : ∀ a, e a a = 0) (x y : A) (hx : addOrderOf x = AddMonoid.exponent A)
    (hy : addOrderOf y = AddMonoid.exponent A) (hg : addOrderOf (e x y) = AddMonoid.exponent A) :
    Function.Bijective (sumPlane e x y) := by
  have multiples (a b : A) : ∃ i : ℤ, i • e x y = e a b := by
    apply fullTorsion AddMonoid.exponent_ne_zero_of_finite hg
    rw [← map_nsmul, AddMonoid.exponent_nsmul_eq_zero, map_zero]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨⟨⟨_, i, rfl⟩, ⟨_, j, rfl⟩⟩, k⟩ ht
    change i • x + j • y + k.val = 0 at ht
    have hkx : e x k.val = 0 := k.property.1
    have hky : e k.val y = 0 := k.property.2
    have hi : i • e x y = 0 := by
      have hh := congrArg (fun a : A => e a y) ht
      simpa only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply,
        alt, zsmul_zero, hky, add_zero, map_zero, AddMonoidHom.zero_apply] using hh
    have hj : j • e x y = 0 := by
      have hh := congrArg (e x) ht
      simpa only [map_add, map_zsmul, alt, zsmul_zero, hkx, zero_add, add_zero, map_zero] using hh
    have hix : i • x = 0 := by
      rwa [← addOrderOf_dvd_iff_zsmul_eq_zero, hx, ← hg, addOrderOf_dvd_iff_zsmul_eq_zero]
    have hjy : j • y = 0 := by
      rwa [← addOrderOf_dvd_iff_zsmul_eq_zero, hy, ← hg, addOrderOf_dvd_iff_zsmul_eq_zero]
    have hk : k.val = 0 := by simpa only [hix, hjy, zero_add] using ht
    exact Prod.ext (Prod.ext (Subtype.ext hix) (Subtype.ext hjy)) (Subtype.ext hk)
  · intro a
    obtain ⟨i, hi⟩ := multiples a y
    obtain ⟨j, hj⟩ := multiples x a
    let k := a - i • x - j • y
    have hk : k ∈ perpendicular e x y := by
      constructor
      · change e x (a - i • x - j • y) = 0
        simp only [map_sub, map_zsmul, alt, zsmul_zero, sub_zero, hj, sub_self]
      · change e (a - i • x - j • y) y = 0
        simp only [map_sub, map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.zsmul_apply,
          alt, zsmul_zero, hi, sub_self]
    refine ⟨((⟨i • x, i, rfl⟩, ⟨j • y, j, rfl⟩), ⟨k, hk⟩), ?_⟩
    change i • x + j • y + (a - i • x - j • y) = a
    abel

private theorem restrictNondegenerate {A : Type} [AddCommGroup A] (e : A →+ A →+ CircleQ)
    (alt : ∀ a, e a a = 0) (nd : ∀ a : A, (∀ b, e a b = 0) → a = 0)
    (x y : A) (surj : Function.Surjective (sumPlane e x y)) :
    ∀ k : perpendicular e x y,
      (∀ k' : perpendicular e x y, e k.val k'.val = 0) → k = 0 := by
  intro k hk
  apply Subtype.ext
  apply nd
  intro a
  obtain ⟨⟨⟨⟨_, i, rfl⟩, ⟨_, j, rfl⟩⟩, u⟩, rfl⟩ := surj a
  have hx : e x k.val = 0 := k.property.1
  have hx' : e k.val x = 0 := by rw [skewPair e alt, hx, neg_zero]
  have hy : e k.val y = 0 := k.property.2
  change e k.val (i • x + j • y + u.val) = 0
  simp only [map_add, map_zsmul, hx', hy, hk, zsmul_zero, add_zero]

-- The orthogonal complement is smaller and the two cyclic factors are isomorphic.
private theorem squareByCard (n : ℕ) :
    ∀ (A : Type) [AddCommGroup A] [Finite A], Nat.card A = n →
      ∀ (e : A →+ A →+ CircleQ), (∀ a, e a a = 0) →
      (∀ a : A, (∀ b, e a b = 0) → a = 0) → IsSquare (torsCount A) := by
  induction n using Nat.strong_induction_on with | _ n ih
  intro A _ _ hn e alt nd
  classical
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : Nonempty {a : A // (3 : ℕ) • a = 0} := ⟨⟨0, nsmul_zero _⟩⟩
    exact ⟨1, by simp only [torsCount, Nat.card_unique, mul_one]⟩
  obtain ⟨x, y, hx, hy, hg⟩ := fullPair e nd
  let X := AddSubgroup.zmultiples x
  let Y := AddSubgroup.zmultiples y
  let K := perpendicular e x y
  have bij := planeBijective e alt x y hx hy hg
  let F : (X × Y) × K ≃+ A := AddEquiv.ofBijective (sumPlane e x y) bij
  have small : Nat.card K < Nat.card A := by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_of_notMem (fun k : K => k.val) Subtype.val_injective (b := y)
    rintro ⟨k, hk⟩
    have hz : e x y = 0 := by
      rw [← hk]
      exact k.property.1
    have he : AddMonoid.exponent A = 1 := by rw [← hg, hz, addOrderOf_zero]
    exact (ne_of_gt AddMonoid.one_lt_exponent) he
  let eK := (e.comp K.subtype).compl₂ K.subtype
  obtain ⟨q, hq⟩ := ih (Nat.card K) (small.trans_eq hn) K rfl eK
    (fun k => alt k.val) (restrictNondegenerate e alt nd x y bij.2)
  have heq : Nat.card X = Nat.card Y := by
    change Nat.card (AddSubgroup.zmultiples x) = Nat.card (AddSubgroup.zmultiples y)
    rw [Nat.card_zmultiples, Nat.card_zmultiples, hx, hy]
  have hxy : torsCount X = torsCount Y :=
    torsCongr (addEquivOfAddCyclicCardEq heq : X ≃+ Y)
  refine ⟨torsCount X * q, ?_⟩
  rw [← torsCongr F, torsProd, torsProd, ← hxy, hq]
  ring

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro A _ _ e alt nd
  exact squareByCard (Nat.card A) A rfl e alt nd
