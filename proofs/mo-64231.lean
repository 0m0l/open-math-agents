/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit 16bcce2962a7911e97a7bcddadd2c97c1d4c7cf9).
Proof from @csjune (PR #210870, commit ece45025e04201723942cc138b57bfb1de027a2b).
Source: https://github.com/csjune/open-math-agents/blob/ece45025e04201723942cc138b57bfb1de027a2b/proofs/mo-64231.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_64231

open CategoryTheory TensorProduct

universe u

namespace OMA.P_mo_64231

noncomputable section

/-! ### 1. Square-zero extensions `SqZero R M` -/

private structure SqZero (R : Type u) (M : Type u) where
  fst : R
  snd : M

private lemma SqZero.ext {R M : Type u} {x y : SqZero R M} (h1 : x.fst = y.fst)
    (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

section SqZeroInstances

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

private instance : CommRing (SqZero R M) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  mul x y := ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩
  one := ⟨1, 0⟩
  add_assoc a b c := SqZero.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := SqZero.ext (zero_add _) (zero_add _)
  add_zero a := SqZero.ext (add_zero _) (add_zero _)
  add_comm a b := SqZero.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := SqZero.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := SqZero.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero x := SqZero.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := SqZero.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' x := SqZero.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := SqZero.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.fst = (n : ℤ) • x.fst + x.fst
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]) (by
    change ((n + 1 : ℕ) : ℤ) • x.snd = (n : ℤ) • x.snd + x.snd
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := SqZero.ext (by
    change Int.negSucc n • x.fst = -(((n + 1 : ℕ) : ℤ) • x.fst)
    rw [negSucc_zsmul, natCast_zsmul]) (by
    change Int.negSucc n • x.snd = -(((n + 1 : ℕ) : ℤ) • x.snd)
    rw [negSucc_zsmul, natCast_zsmul])
  left_distrib a b c := SqZero.ext (left_distrib _ _ _) (by
    change a.fst • (b.snd + c.snd) + (b.fst + c.fst) • a.snd =
      (a.fst • b.snd + b.fst • a.snd) + (a.fst • c.snd + c.fst • a.snd)
    rw [smul_add, add_smul]; abel)
  right_distrib a b c := SqZero.ext (right_distrib _ _ _) (by
    change (a.fst + b.fst) • c.snd + c.fst • (a.snd + b.snd) =
      (a.fst • c.snd + c.fst • a.snd) + (b.fst • c.snd + c.fst • b.snd)
    rw [add_smul, smul_add]; abel)
  zero_mul a := SqZero.ext (zero_mul _) (by
    change (0 : R) • a.snd + a.fst • (0 : M) = 0
    simp)
  mul_zero a := SqZero.ext (mul_zero _) (by
    change a.fst • (0 : M) + (0 : R) • a.snd = 0
    simp)
  mul_assoc a b c := SqZero.ext (mul_assoc _ _ _) (by
    change (a.fst * b.fst) • c.snd + c.fst • (a.fst • b.snd + b.fst • a.snd) =
      a.fst • (b.fst • c.snd + c.fst • b.snd) + (b.fst * c.fst) • a.snd
    rw [smul_add, smul_add, mul_smul, mul_smul, smul_comm c.fst a.fst, smul_comm c.fst b.fst]
    abel)
  one_mul a := SqZero.ext (one_mul _) (by
    change (1 : R) • a.snd + a.fst • (0 : M) = a.snd
    simp)
  mul_one a := SqZero.ext (mul_one _) (by
    change a.fst • (0 : M) + (1 : R) • a.snd = a.snd
    simp)
  mul_comm a b := SqZero.ext (mul_comm _ _) (by
    change a.fst • b.snd + b.fst • a.snd = b.fst • a.snd + a.fst • b.snd
    exact add_comm _ _)

private instance : Algebra R (SqZero R M) where
  smul r x := ⟨r * x.fst, r • x.snd⟩
  algebraMap :=
    { toFun := fun r => ⟨r, 0⟩
      map_one' := rfl
      map_mul' := fun r s => SqZero.ext rfl (by change (0 : M) = r • (0 : M) + s • (0 : M); simp)
      map_zero' := rfl
      map_add' := fun r s => SqZero.ext rfl (by change (0 : M) = (0 : M) + (0 : M); simp) }
  commutes' _ _ := mul_comm _ _
  smul_def' r x := SqZero.ext rfl (by
    change r • x.snd = r • x.snd + x.fst • (0 : M)
    simp)

private def SqZero.fstAlgHom (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] :
    SqZero R M →ₐ[R] R where
  toFun x := x.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def SqZero.mapAlgHom {N : Type u} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    SqZero R M →ₐ[R] SqZero R N where
  toFun x := ⟨x.fst, f x.snd⟩
  map_one' := SqZero.ext rfl (map_zero f)
  map_mul' x y := SqZero.ext rfl (by
    change f (x.fst • y.snd + y.fst • x.snd) = x.fst • f y.snd + y.fst • f x.snd
    rw [map_add, map_smul, map_smul])
  map_zero' := SqZero.ext rfl (map_zero f)
  map_add' x y := SqZero.ext rfl (map_add f _ _)
  commutes' _ := SqZero.ext rfl (map_zero f)

end SqZeroInstances

@[local simp] private lemma SqZero.fst_zero {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] :
    (0 : SqZero R M).fst = 0 := rfl
@[local simp] private lemma SqZero.snd_zero {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] :
    (0 : SqZero R M).snd = 0 := rfl
@[local simp] private lemma SqZero.fst_one {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] :
    (1 : SqZero R M).fst = 1 := rfl
@[local simp] private lemma SqZero.snd_one {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] :
    (1 : SqZero R M).snd = 0 := rfl
@[local simp] private lemma SqZero.fst_add {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : SqZero R M) : (x + y).fst = x.fst + y.fst := rfl
@[local simp] private lemma SqZero.snd_add {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : SqZero R M) : (x + y).snd = x.snd + y.snd := rfl
@[local simp] private lemma SqZero.fst_sub {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : SqZero R M) : (x - y).fst = x.fst - y.fst := rfl
@[local simp] private lemma SqZero.snd_sub {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : SqZero R M) : (x - y).snd = x.snd - y.snd := rfl
@[local simp] private lemma SqZero.fst_mul {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : SqZero R M) : (x * y).fst = x.fst * y.fst := rfl
@[local simp] private lemma SqZero.snd_mul {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : SqZero R M) : (x * y).snd = x.fst • y.snd + y.fst • x.snd := rfl
@[local simp] private lemma SqZero.fst_algebraMap {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] (r : R) : (algebraMap R (SqZero R M) r).fst = r := rfl
@[local simp] private lemma SqZero.snd_algebraMap {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] (r : R) : (algebraMap R (SqZero R M) r).snd = 0 := rfl

private abbrev rZero (R : CommRingCat.{u}) : Under R :=
  Under.mk (𝟙 R)

private abbrev sqzUnder (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M] :
    Under R :=
  Under.mk (CommRingCat.ofHom (algebraMap R (SqZero R M)))

private def sqzAug (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M] :
    sqzUnder R M ⟶ rZero R :=
  Under.homMk (CommRingCat.ofHom (SqZero.fstAlgHom R M).toRingHom) (by
    ext x
    rfl)

private def sqzMap (R : CommRingCat.{u}) {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    sqzUnder R M ⟶ sqzUnder R N :=
  Under.homMk (CommRingCat.ofHom (SqZero.mapAlgHom f).toRingHom) (by
    ext r
    exact (SqZero.mapAlgHom f).commutes r)

/-! ### 2. Uniqueness (Part 2 of `main`) -/

private lemma uniqueness_part (R : CommRingCat.{u}) (σ τ : R ≅ R)
    (he : Nonempty (Under.map σ.hom ≅ Under.map τ.hom)) : σ = τ := by
  obtain ⟨e⟩ := he
  let D : Under R := sqzUnder R R
  let R₀ : Under R := rZero R
  let f : SqZero R R →+* SqZero R R := (e.app D).hom.right.hom
  let g : SqZero R R →+* SqZero R R := (e.app D).inv.right.hom
  have hf_w : ∀ x : R, f ⟨σ.hom x, 0⟩ = ⟨τ.hom x, 0⟩ := by
    intro x
    exact congrArg (fun k : R ⟶ CommRingCat.of (SqZero R R) => k x) (e.app D).hom.w
  have hf_inl : ∀ r : R, f ⟨r, 0⟩ = ⟨τ.hom (σ.inv r), 0⟩ := by
    intro r
    have h := hf_w (σ.inv r)
    have hinv : σ.hom (σ.inv r) = r :=
      congrArg (fun k : R ⟶ R => k r) σ.inv_hom_id
    rw [hinv] at h
    exact h
  have hf_fst_inr : (f ⟨0, 1⟩).fst = 0 := by
    let f₀ : R →+* R := (e.app R₀).hom.right.hom
    have hnat := e.hom.naturality (sqzAug R R)
    have hpt := congrArg (fun (k : (Under.map σ.hom).obj D ⟶ (Under.map τ.hom).obj R₀) =>
      k.right ⟨0, 1⟩) hnat
    have hpt' : f₀ (0 : R) = (f ⟨0, 1⟩).fst := hpt
    rw [map_zero] at hpt'
    exact hpt'.symm
  have hg_fst_inr : (g ⟨0, 1⟩).fst = 0 := by
    let g₀ : R →+* R := (e.app R₀).inv.right.hom
    have hnat := e.inv.naturality (sqzAug R R)
    have hpt := congrArg (fun (k : (Under.map τ.hom).obj D ⟶ (Under.map σ.hom).obj R₀) =>
      k.right ⟨0, 1⟩) hnat
    have hpt' : g₀ (0 : R) = (g ⟨0, 1⟩).fst := hpt
    rw [map_zero] at hpt'
    exact hpt'.symm
  let u : R := (f ⟨0, 1⟩).snd
  let v : R := (g ⟨0, 1⟩).snd
  have hf_inr : f ⟨0, 1⟩ = ⟨0, u⟩ := SqZero.ext hf_fst_inr rfl
  have hg_inr : g ⟨0, 1⟩ = ⟨0, v⟩ := SqZero.ext hg_fst_inr rfl
  have hfg : ∀ z : SqZero R R, f (g z) = z := by
    intro z
    exact congrArg (fun (k : (Under.map τ.hom).obj D ⟶ (Under.map τ.hom).obj D) => k.right z)
      (e.app D).inv_hom_id
  have hwu : τ.hom (σ.inv v) * u = 1 := by
    have h1 := hfg ⟨0, 1⟩
    rw [hg_inr] at h1
    have hmul : (⟨0, v⟩ : SqZero R R) = ⟨v, 0⟩ * ⟨0, 1⟩ := SqZero.ext (by
      change (0 : R) = v * 0; ring) (by
      change v = v * 1 + 0 * 0; ring)
    rw [hmul, map_mul, hf_inl, hf_inr] at h1
    have hsnd := congrArg SqZero.snd h1
    change τ.hom (σ.inv v) * u + 0 * 0 = 1 at hsnd
    simpa using hsnd
  have hmain : ∀ r : R, τ.hom (σ.inv r) = r := by
    intro r
    let mr : D ⟶ D := sqzMap R (Algebra.lsmul R R R r)
    have hnat := e.hom.naturality mr
    have hpt := congrArg (fun (k : (Under.map σ.hom).obj D ⟶ (Under.map τ.hom).obj D) =>
      k.right ⟨0, 1⟩) hnat
    have h1 : mr.right (f ⟨0, 1⟩) = f (mr.right ⟨0, 1⟩) := hpt.symm
    have hmr_inr : mr.right ⟨0, 1⟩ = ⟨0, r⟩ := SqZero.ext rfl (by
      change r • (1 : R) = r; simp)
    have hmr_u : mr.right ⟨0, u⟩ = ⟨0, r * u⟩ := SqZero.ext rfl rfl
    rw [hf_inr, hmr_u, hmr_inr] at h1
    have hmul : (⟨0, r⟩ : SqZero R R) = ⟨r, 0⟩ * ⟨0, 1⟩ := SqZero.ext (by
      change (0 : R) = r * 0; ring) (by
      change r = r * 1 + 0 * 0; ring)
    rw [hmul, map_mul, hf_inl, hf_inr] at h1
    have hsnd := congrArg SqZero.snd h1
    have heq : r * u = τ.hom (σ.inv r) * u := by
      change r * u = τ.hom (σ.inv r) * u + 0 * 0 at hsnd
      simpa using hsnd
    calc
      τ.hom (σ.inv r) = τ.hom (σ.inv r) * (τ.hom (σ.inv v) * u) := by rw [hwu, mul_one]
      _ = τ.hom (σ.inv v) * (τ.hom (σ.inv r) * u) := by ring
      _ = τ.hom (σ.inv v) * (r * u) := by rw [← heq]
      _ = r * (τ.hom (σ.inv v) * u) := by ring
      _ = r := by rw [hwu, mul_one]
  apply Iso.ext
  ext x
  have h := hmain (σ.hom x)
  have hinv : σ.inv (σ.hom x) = x :=
    congrArg (fun k : R ⟶ R => k x) σ.hom_inv_id
  rw [hinv] at h
  exact h.symm

/-! ### 3. Explicit pullbacks over `B` and Beck classification -/

private def eqSubalg {B : CommRingCat.{u}} {E : Under B} (p : E ⟶ rZero B) :
    Subalgebra B (E.right × E.right) where
  carrier := {q | p.right q.1 = p.right q.2}
  mul_mem' {a b} ha hb := by
    show p.right (a.1 * b.1) = p.right (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  one_mem' := by
    show p.right 1 = p.right 1
    rfl
  add_mem' {a b} ha hb := by
    show p.right (a.1 + b.1) = p.right (a.2 + b.2)
    rw [map_add, map_add, ha, hb]
  zero_mem' := by
    show p.right 0 = p.right 0
    rfl
  algebraMap_mem' _ := rfl

private abbrev eqSubalgObj {B : CommRingCat.{u}} {E : Under B} (p : E ⟶ rZero B) : Under B :=
  Under.mk (CommRingCat.ofHom (algebraMap B (eqSubalg p)))

private def augKer {B : CommRingCat.{u}} {E : Under B} (p : E ⟶ rZero B) :
    Submodule B E.right :=
  LinearMap.ker (CommRingCat.toAlgHom p).toLinearMap

private lemma aug_comp_str {B : CommRingCat.{u}} {E : Under B} (p : E ⟶ rZero B) (r : B) :
    p.right (E.hom r) = r :=
  congrArg (fun k : B ⟶ B => k r) p.w

private lemma beck_add_unique {B : CommRingCat.{u}} {E : Under B} (p : E ⟶ rZero B)
    (m : eqSubalgObj p ⟶ E)
    (hleft : ∀ y : E.right, m.right ⟨(E.hom (p.right y), y), aug_comp_str p (p.right y)⟩ = y)
    (hright : ∀ x : E.right, m.right ⟨(x, E.hom (p.right x)), (aug_comp_str p (p.right x)).symm⟩ = x) :
    (∀ u v : E.right, p.right u = 0 → p.right v = 0 → u * v = 0) ∧
    (∀ (x y : E.right) (h : p.right x = p.right y),
      m.right ⟨(x, y), h⟩ = x + y - E.hom (p.right x)) := by
  have hdiag : ∀ r : B, m.right ⟨(E.hom r, E.hom r), rfl⟩ = E.hom r := fun r =>
    congrArg (fun k : B ⟶ E.right => k r) m.w
  have hker_l : ∀ u : E.right, (hu : p.right u = 0) →
      m.right ⟨(u, 0), show p.right u = p.right 0 by rw [hu, map_zero]⟩ = u := by
    intro u hu
    have h := hright u
    have heq : (⟨(u, 0), show p.right u = p.right 0 by rw [hu, map_zero]⟩ : eqSubalg p) =
        ⟨(u, E.hom (p.right u)), (aug_comp_str p (p.right u)).symm⟩ := by
      apply Subtype.ext; apply Prod.ext; · rfl
      · change (0 : E.right) = E.hom (p.right u); rw [hu, map_zero]
    rw [heq]; exact h
  have hker_r : ∀ v : E.right, (hv : p.right v = 0) →
      m.right ⟨(0, v), show p.right 0 = p.right v by rw [hv, map_zero]⟩ = v := by
    intro v hv
    have h := hleft v
    have heq : (⟨(0, v), show p.right 0 = p.right v by rw [hv, map_zero]⟩ : eqSubalg p) =
        ⟨(E.hom (p.right v), v), aug_comp_str p (p.right v)⟩ := by
      apply Subtype.ext; apply Prod.ext
      · change (0 : E.right) = E.hom (p.right v); rw [hv, map_zero]
      · rfl
    rw [heq]; exact h
  constructor
  · intro u v hu hv
    let a : eqSubalg p := ⟨(u, 0), show p.right u = p.right 0 by rw [hu, map_zero]⟩
    let b : eqSubalg p := ⟨(0, v), show p.right 0 = p.right v by rw [hv, map_zero]⟩
    have hab : a * b = 0 := by
      apply Subtype.ext
      apply Prod.ext <;> simp [a, b]
    have hmul : m.right a * m.right b = 0 := by
      rw [← map_mul, hab, map_zero]
    rw [hker_l u hu, hker_r v hv] at hmul
    exact hmul
  · intro x y h
    let r : B := p.right x
    have hu : p.right (x - E.hom r) = 0 := by
      rw [map_sub, aug_comp_str p, sub_self]
    have hv : p.right (y - E.hom r) = 0 := by
      rw [map_sub, aug_comp_str p, ← h, sub_self]
    let d : eqSubalg p := ⟨(E.hom r, E.hom r), rfl⟩
    let a : eqSubalg p := ⟨(x - E.hom r, 0), show p.right (x - E.hom r) = p.right 0 by rw [hu, map_zero]⟩
    let b : eqSubalg p := ⟨(0, y - E.hom r), show p.right 0 = p.right (y - E.hom r) by rw [hv, map_zero]⟩
    have hsum : (⟨(x, y), h⟩ : eqSubalg p) = d + a + b := by
      apply Subtype.ext
      apply Prod.ext <;> simp [d, a, b]
    rw [hsum, map_add, map_add, hdiag r, hker_l _ hu, hker_r _ hv]
    abel

private def beckAlgEquiv {B : CommRingCat.{u}} {E : Under B} (p : E ⟶ rZero B)
    (hsq : ∀ u v : E.right, p.right u = 0 → p.right v = 0 → u * v = 0) :
    E.right ≃ₐ[B] SqZero B (augKer p) where
  toFun x := ⟨p.right x, ⟨x - E.hom (p.right x), by
    change p.right (x - E.hom (p.right x)) = 0
    rw [map_sub, aug_comp_str p, sub_self]⟩⟩
  invFun z := E.hom z.fst + z.snd.1
  left_inv x := by simp
  right_inv z := by
    apply SqZero.ext
    · have hz : p.right z.snd.1 = 0 := z.snd.2
      simp only [map_add, aug_comp_str p, hz, add_zero]
    · apply Subtype.ext
      have hz : p.right z.snd.1 = 0 := z.snd.2
      simp only [map_add, aug_comp_str p, hz, add_zero, add_sub_cancel_left]
  map_mul' x y := by
    apply SqZero.ext
    · simp only [map_mul, SqZero.fst_mul]
    · apply Subtype.ext
      have hux : p.right (x - E.hom (p.right x)) = 0 := by
        rw [map_sub, aug_comp_str p, sub_self]
      have huy : p.right (y - E.hom (p.right y)) = 0 := by
        rw [map_sub, aug_comp_str p, sub_self]
      have hzero := hsq _ _ hux huy
      change x * y - E.hom (p.right (x * y)) =
        E.hom (p.right x) * (y - E.hom (p.right y)) +
        E.hom (p.right y) * (x - E.hom (p.right x))
      rw [map_mul, map_mul]
      linear_combination hzero
  map_add' x y := by
    apply SqZero.ext
    · simp only [map_add, SqZero.fst_add]
    · apply Subtype.ext
      change (x + y) - E.hom (p.right (x + y)) =
        (x - E.hom (p.right x)) + (y - E.hom (p.right y))
      rw [map_add, map_add]
      abel
  commutes' r := by
    apply SqZero.ext
    · exact aug_comp_str p r
    · apply Subtype.ext
      change E.hom r - E.hom (p.right (E.hom r)) = 0
      rw [aug_comp_str p, sub_self]

private def sqzAdd {B : CommRingCat.{u}} (M : Type u) [AddCommGroup M] [Module B M] :
    eqSubalgObj (sqzAug B M) ⟶ sqzUnder B M :=
  Under.homMk
    (CommRingCat.ofHom
      { toFun := fun q => ⟨q.1.1.fst, q.1.1.snd + q.1.2.snd⟩
        map_one' := SqZero.ext rfl (show (0 : M) + 0 = 0 by simp)
        map_mul' := fun x y => by
          have hx : x.1.1.fst = x.1.2.fst := x.2
          have hy : y.1.1.fst = y.1.2.fst := y.2
          apply SqZero.ext
          · rfl
          · change (x.1.1.fst • y.1.1.snd + y.1.1.fst • x.1.1.snd) +
              (x.1.2.fst • y.1.2.snd + y.1.2.fst • x.1.2.snd) =
              x.1.1.fst • (y.1.1.snd + y.1.2.snd) + y.1.1.fst • (x.1.1.snd + x.1.2.snd)
            rw [← hx, ← hy, smul_add, smul_add]
            abel
        map_zero' := SqZero.ext rfl (show (0 : M) + 0 = 0 by simp)
        map_add' := fun x y => SqZero.ext rfl (by
          change (x.1.1.snd + y.1.1.snd) + (x.1.2.snd + y.1.2.snd) =
            (x.1.1.snd + x.1.2.snd) + (y.1.1.snd + y.1.2.snd)
          abel) })
    (by
      ext r
      apply SqZero.ext
      · rfl
      · change (0 : M) + (0 : M) = 0; simp)

/-! ### 4. Pullbacks in `Under R` over any base `A : Under R`, initial object iso, and Beck equivalence -/

private def initHom {R : CommRingCat.{u}} (A : Under R) : rZero R ⟶ A :=
  Under.homMk A.hom (by simp [rZero])

private lemma init_hom_ext {R : CommRingCat.{u}} {A : Under R} (f g : rZero R ⟶ A) : f = g := by
  ext x
  exact (congrArg (fun k : R ⟶ A.right => k x) f.w).trans
    (congrArg (fun k : R ⟶ A.right => k x) g.w).symm

private def eqSubalgOver {R : CommRingCat.{u}} {A E : Under R} (p : E ⟶ A) :
    Subalgebra R (E.right × E.right) where
  carrier := {q | p.right q.1 = p.right q.2}
  mul_mem' {a b} ha hb := by
    show p.right (a.1 * b.1) = p.right (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  one_mem' := rfl
  add_mem' {a b} ha hb := by
    show p.right (a.1 + b.1) = p.right (a.2 + b.2)
    rw [map_add, map_add, ha, hb]
  zero_mem' := rfl
  algebraMap_mem' _ := rfl

private abbrev eqSubalgOverObj {R : CommRingCat.{u}} {A E : Under R} (p : E ⟶ A) : Under R :=
  Under.mk (CommRingCat.ofHom (algebraMap R (eqSubalgOver p)))

private def eqSubalgOverFst {R : CommRingCat.{u}} {A E : Under R} (p : E ⟶ A) :
    eqSubalgOverObj p ⟶ E :=
  Under.homMk
    (CommRingCat.ofHom ((RingHom.fst E.right E.right).comp (eqSubalgOver p).val.toRingHom))
    (by ext x; rfl)

private def eqSubalgOverSnd {R : CommRingCat.{u}} {A E : Under R} (p : E ⟶ A) :
    eqSubalgOverObj p ⟶ E :=
  Under.homMk
    (CommRingCat.ofHom ((RingHom.snd E.right E.right).comp (eqSubalgOver p).val.toRingHom))
    (by ext x; rfl)

private def eqSubalgOverLift {R : CommRingCat.{u}} {A E T : Under R} (p : E ⟶ A)
    (f g : T ⟶ E) (h : f ≫ p = g ≫ p) : T ⟶ eqSubalgOverObj p :=
  Under.homMk
    (CommRingCat.ofHom
      { toFun := fun t => ⟨(f.right t, g.right t), congrArg (fun k : T ⟶ A => k.right t) h⟩
        map_one' := by ext <;> simp
        map_mul' := fun x y => by ext <;> simp
        map_zero' := by ext <;> simp
        map_add' := fun x y => by ext <;> simp })
    (by
      ext x
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun k : R ⟶ E.right => k x) f.w
      · exact congrArg (fun k : R ⟶ E.right => k x) g.w)

private lemma eqSubalgOverFst_comp_p {R : CommRingCat.{u}} {A E : Under R} (p : E ⟶ A) :
    eqSubalgOverFst p ≫ p = eqSubalgOverSnd p ≫ p := by
  ext x
  exact x.2

private lemma eqSubalgOverLift_fst {R : CommRingCat.{u}} {A E T : Under R} (p : E ⟶ A)
    (f g : T ⟶ E) (h : f ≫ p = g ≫ p) :
    eqSubalgOverLift p f g h ≫ eqSubalgOverFst p = f := by
  ext x; rfl

private lemma eqSubalgOverLift_snd {R : CommRingCat.{u}} {A E T : Under R} (p : E ⟶ A)
    (f g : T ⟶ E) (h : f ≫ p = g ≫ p) :
    eqSubalgOverLift p f g h ≫ eqSubalgOverSnd p = g := by
  ext x; rfl

private lemma eqSubalgOver_hom_ext {R : CommRingCat.{u}} {A E T : Under R} (p : E ⟶ A)
    {u v : T ⟶ eqSubalgOverObj p}
    (h1 : u ≫ eqSubalgOverFst p = v ≫ eqSubalgOverFst p)
    (h2 : u ≫ eqSubalgOverSnd p = v ≫ eqSubalgOverSnd p) : u = v := by
  ext x
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun k : T ⟶ E => k.right x) h1
  · exact congrArg (fun k : T ⟶ E => k.right x) h2

private def pbTransportIso {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    {A E : Under R} (p : E ⟶ A) :
    eqSubalgOverObj (F.functor.map p) ≅ F.functor.obj (eqSubalgOverObj p) := by
  let P := eqSubalgOverObj p
  let P' := eqSubalgOverObj (F.functor.map p)
  have h1 : F.inverse.map (eqSubalgOverFst (F.functor.map p)) ≫ F.unitIso.inv.app E ≫ p =
      F.inverse.map (eqSubalgOverSnd (F.functor.map p)) ≫ F.unitIso.inv.app E ≫ p := by
    have hnat : F.inverse.map (F.functor.map p) ≫ F.unitIso.inv.app A =
        F.unitIso.inv.app E ≫ p := by
      simp
    have hfeq : F.inverse.map (eqSubalgOverFst (F.functor.map p)) ≫ F.inverse.map (F.functor.map p) =
        F.inverse.map (eqSubalgOverSnd (F.functor.map p)) ≫ F.inverse.map (F.functor.map p) := by
      rw [← F.inverse.map_comp, ← F.inverse.map_comp, eqSubalgOverFst_comp_p]
    rw [← hnat, ← Category.assoc, hfeq, Category.assoc]
  let toF : F.inverse.obj P' ⟶ P :=
    eqSubalgOverLift p
      (F.inverse.map (eqSubalgOverFst (F.functor.map p)) ≫ F.unitIso.inv.app E)
      (F.inverse.map (eqSubalgOverSnd (F.functor.map p)) ≫ F.unitIso.inv.app E)
      (by simpa [Category.assoc] using h1)
  let fwd : P' ⟶ F.functor.obj P :=
    F.counitIso.inv.app P' ≫ F.functor.map toF
  let bwd : F.functor.obj P ⟶ P' :=
    eqSubalgOverLift (F.functor.map p)
      (F.functor.map (eqSubalgOverFst p))
      (F.functor.map (eqSubalgOverSnd p))
      (by rw [← F.functor.map_comp, ← F.functor.map_comp, eqSubalgOverFst_comp_p])
  have hfc : F.counitIso.inv.app (F.functor.obj E) ≫ F.functor.map (F.unitIso.inv.app E) =
      𝟙 (F.functor.obj E) := by
    have h2' : F.counitIso.inv.app (F.functor.obj E) = F.functor.map (F.unitIso.hom.app E) :=
      (cancel_mono (F.counitIso.hom.app (F.functor.obj E))).mp (by simp)
    rw [h2', ← F.functor.map_comp]
    simp
  have hfwd_fst : fwd ≫ F.functor.map (eqSubalgOverFst p) = eqSubalgOverFst (F.functor.map p) := by
    dsimp [fwd]
    rw [Category.assoc, ← F.functor.map_comp, eqSubalgOverLift_fst, F.functor.map_comp]
    have hnat : eqSubalgOverFst (F.functor.map p) ≫ F.counitIso.inv.app (F.functor.obj E) =
        F.counitIso.inv.app P' ≫ F.functor.map (F.inverse.map (eqSubalgOverFst (F.functor.map p))) := by
      simp
    rw [← Category.assoc, ← hnat, Category.assoc, hfc, Category.comp_id]
  have hfwd_snd : fwd ≫ F.functor.map (eqSubalgOverSnd p) = eqSubalgOverSnd (F.functor.map p) := by
    dsimp [fwd]
    rw [Category.assoc, ← F.functor.map_comp, eqSubalgOverLift_snd, F.functor.map_comp]
    have hnat : eqSubalgOverSnd (F.functor.map p) ≫ F.counitIso.inv.app (F.functor.obj E) =
        F.counitIso.inv.app P' ≫ F.functor.map (F.inverse.map (eqSubalgOverSnd (F.functor.map p))) := by
      simp
    rw [← Category.assoc, ← hnat, Category.assoc, hfc, Category.comp_id]
  refine ⟨fwd, bwd, ?_, ?_⟩
  · apply eqSubalgOver_hom_ext (F.functor.map p)
    · rw [Category.assoc, eqSubalgOverLift_fst, hfwd_fst, Category.id_comp]
    · rw [Category.assoc, eqSubalgOverLift_snd, hfwd_snd, Category.id_comp]
  · apply F.inverse.map_injective
    rw [F.inverse.map_id]
    have hcomp : F.unitIso.hom.app P ≫ F.inverse.map (bwd ≫ fwd) ≫ F.unitIso.inv.app P = 𝟙 P := by
      apply eqSubalgOver_hom_ext p
      · have hnat1 : F.inverse.map (F.functor.map (eqSubalgOverFst p)) ≫ F.unitIso.inv.app E =
            F.unitIso.inv.app P ≫ eqSubalgOverFst p := F.unitIso.inv.naturality (eqSubalgOverFst p)
        have hnat2 : eqSubalgOverFst p ≫ F.unitIso.hom.app E =
            F.unitIso.hom.app P ≫ F.inverse.map (F.functor.map (eqSubalgOverFst p)) :=
          F.unitIso.hom.naturality (eqSubalgOverFst p)
        simp only [Category.assoc]
        rw [← hnat1, ← Category.assoc (F.inverse.map _), ← F.inverse.map_comp, Category.assoc bwd,
          hfwd_fst, eqSubalgOverLift_fst, ← Category.assoc, ← hnat2, Category.assoc,
          Iso.hom_inv_id_app]
        simp
      · have hnat1 : F.inverse.map (F.functor.map (eqSubalgOverSnd p)) ≫ F.unitIso.inv.app E =
            F.unitIso.inv.app P ≫ eqSubalgOverSnd p := F.unitIso.inv.naturality (eqSubalgOverSnd p)
        have hnat2 : eqSubalgOverSnd p ≫ F.unitIso.hom.app E =
            F.unitIso.hom.app P ≫ F.inverse.map (F.functor.map (eqSubalgOverSnd p)) :=
          F.unitIso.hom.naturality (eqSubalgOverSnd p)
        simp only [Category.assoc]
        rw [← hnat1, ← Category.assoc (F.inverse.map _), ← F.inverse.map_comp, Category.assoc bwd,
          hfwd_snd, eqSubalgOverLift_snd, ← Category.assoc, ← hnat2, Category.assoc,
          Iso.hom_inv_id_app]
        simp
    calc
      F.inverse.map (bwd ≫ fwd) =
          F.unitIso.inv.app P ≫ (F.unitIso.hom.app P ≫ F.inverse.map (bwd ≫ fwd) ≫ F.unitIso.inv.app P) ≫
            F.unitIso.hom.app P := by
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
        exact (Category.comp_id _).symm
      _ = F.unitIso.inv.app P ≫ 𝟙 P ≫ F.unitIso.hom.app P := by rw [hcomp]
      _ = 𝟙 (F.inverse.obj (F.functor.obj P)) := by simp

private def alphaIso {R : CommRingCat.{u}} (F : Under R ≌ Under R) :
    rZero R ≅ F.functor.obj (rZero R) where
  hom := initHom (F.functor.obj (rZero R))
  inv := F.functor.map (initHom (F.inverse.obj (rZero R))) ≫ F.counitIso.hom.app (rZero R)
  hom_inv_id := init_hom_ext _ _
  inv_hom_id := by
    apply F.inverse.map_injective
    have h := init_hom_ext
      (F.unitIso.hom.app (rZero R) ≫ F.inverse.map (F.functor.map (initHom (F.inverse.obj (rZero R))) ≫
        F.counitIso.hom.app (rZero R) ≫ initHom (F.functor.obj (rZero R))))
      (F.unitIso.hom.app (rZero R) ≫ F.inverse.map (𝟙 (F.functor.obj (rZero R))))
    have h' := (cancel_epi (F.unitIso.hom.app (rZero R))).mp h
    simpa [Category.assoc] using h'

private def phiAug {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    (M : Type u) [AddCommGroup M] [Module R M] :
    F.functor.obj (sqzUnder R M) ⟶ rZero R :=
  F.functor.map (sqzAug R M) ≫ (alphaIso F).inv

private abbrev PhiObj {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    (M : Type u) [AddCommGroup M] [Module R M] : Type u :=
  augKer (phiAug F M)

private def PhiMap {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : PhiObj F M →ₗ[R] PhiObj F N where
  toFun x := ⟨(F.functor.map (sqzMap R f)).right x.1, by
    change (phiAug F N).right ((F.functor.map (sqzMap R f)).right x.1) = 0
    have hcomp : F.functor.map (sqzMap R f) ≫ phiAug F N = phiAug F M := by
      dsimp [phiAug]
      rw [← Category.assoc, ← F.functor.map_comp]
      congr 1
    have hpt := congrArg (fun k : F.functor.obj (sqzUnder R M) ⟶ rZero R => k.right x.1) hcomp
    have hx : (phiAug F M).right x.1 = 0 := x.2
    exact hpt.trans hx⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' r x := Subtype.ext (by
    change (F.functor.map (sqzMap R f)).right ((F.functor.obj (sqzUnder R M)).hom r * x.1) =
      (F.functor.obj (sqzUnder R N)).hom r * (F.functor.map (sqzMap R f)).right x.1
    rw [map_mul]
    have hw := congrArg (fun k : R ⟶ (F.functor.obj (sqzUnder R N)).right => k r)
      (F.functor.map (sqzMap R f)).w
    exact congrArg (· * _) hw)

private lemma PhiMap_id {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    (M : Type u) [AddCommGroup M] [Module R M] :
    PhiMap F (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext x
  have h : sqzMap R (LinearMap.id : M →ₗ[R] M) = 𝟙 (sqzUnder R M) := by
    ext z; apply SqZero.ext <;> rfl
  change (F.functor.map (sqzMap R LinearMap.id)).right x.1 = x.1
  rw [h, F.functor.map_id]
  rfl

private lemma PhiMap_comp {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    {M N P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    PhiMap F (g.comp f) = (PhiMap F g).comp (PhiMap F f) := by
  ext x
  have h : sqzMap R (g.comp f) = sqzMap R f ≫ sqzMap R g := by
    ext z; apply SqZero.ext <;> rfl
  change (F.functor.map (sqzMap R (g.comp f))).right x.1 =
    (F.functor.map (sqzMap R g)).right ((F.functor.map (sqzMap R f)).right x.1)
  rw [h, F.functor.map_comp]
  rfl

private lemma PhiMap_zero {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    PhiMap F (0 : M →ₗ[R] N) = 0 := by
  ext x
  have h : sqzMap R (0 : M →ₗ[R] N) = sqzAug R M ≫ initHom (sqzUnder R N) := by
    ext z; apply SqZero.ext <;> rfl
  change (F.functor.map (sqzMap R 0)).right x.1 = 0
  rw [h, F.functor.map_comp]
  have hfac : F.functor.map (sqzAug R M) ≫ F.functor.map (initHom (sqzUnder R N)) =
      phiAug F M ≫ (alphaIso F).hom ≫ F.functor.map (initHom (sqzUnder R N)) := by
    dsimp [phiAug]
    rw [Category.assoc, ← Category.assoc (alphaIso F).inv, Iso.inv_hom_id, Category.id_comp]
  have hpt := congrArg (fun k : F.functor.obj (sqzUnder R M) ⟶ F.functor.obj (sqzUnder R N) =>
    k.right x.1) hfac
  have hx : (phiAug F M).right x.1 = 0 := x.2
  have hzero : ((alphaIso F).hom ≫ F.functor.map (initHom (sqzUnder R N))).right
      ((phiAug F M).right x.1) = 0 := by
    rw [hx, map_zero]
  exact hpt.trans hzero

private lemma pbTransportIso_hom_fst {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    {A E : Under R} (p : E ⟶ A) :
    (pbTransportIso F p).hom ≫ F.functor.map (eqSubalgOverFst p) = eqSubalgOverFst (F.functor.map p) := by
  have hinv : (pbTransportIso F p).inv =
      eqSubalgOverLift (F.functor.map p)
        (F.functor.map (eqSubalgOverFst p))
        (F.functor.map (eqSubalgOverSnd p))
        (by rw [← F.functor.map_comp, ← F.functor.map_comp, eqSubalgOverFst_comp_p]) := rfl
  have h1 : (pbTransportIso F p).inv ≫ eqSubalgOverFst (F.functor.map p) =
      F.functor.map (eqSubalgOverFst p) := by
    rw [hinv, eqSubalgOverLift_fst]
  rw [← h1, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

private lemma pbTransportIso_hom_snd {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    {A E : Under R} (p : E ⟶ A) :
    (pbTransportIso F p).hom ≫ F.functor.map (eqSubalgOverSnd p) = eqSubalgOverSnd (F.functor.map p) := by
  have hinv : (pbTransportIso F p).inv =
      eqSubalgOverLift (F.functor.map p)
        (F.functor.map (eqSubalgOverFst p))
        (F.functor.map (eqSubalgOverSnd p))
        (by rw [← F.functor.map_comp, ← F.functor.map_comp, eqSubalgOverFst_comp_p]) := rfl
  have h1 : (pbTransportIso F p).inv ≫ eqSubalgOverSnd (F.functor.map p) =
      F.functor.map (eqSubalgOverSnd p) := by
    rw [hinv, eqSubalgOverLift_snd]
  rw [← h1, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

private lemma beckSqZero {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    (M : Type u) [AddCommGroup M] [Module R M] :
    ∀ u v : (F.functor.obj (sqzUnder R M)).right,
      (phiAug F M).right u = 0 → (phiAug F M).right v = 0 → u * v = 0 := by
  let E := F.functor.obj (sqzUnder R M)
  let p := phiAug F M
  let q := F.functor.map (sqzAug R M)
  have hqp : ∀ x y : E.right, p.right x = p.right y ↔ q.right x = q.right y := by
    intro x y
    constructor
    · intro h
      have h1 := congrArg (fun z => (alphaIso F).hom.right z) h
      have hcomp : p ≫ (alphaIso F).hom = q := by
        dsimp [p, q, phiAug]
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hx := congrArg (fun k : E ⟶ F.functor.obj (rZero R) => k.right x) hcomp
      have hy := congrArg (fun k : E ⟶ F.functor.obj (rZero R) => k.right y) hcomp
      exact hx.symm.trans (h1.trans hy)
    · intro h
      exact congrArg (fun z => (alphaIso F).inv.right z) h
  let bridge : eqSubalgObj p ⟶ eqSubalgOverObj q :=
    Under.homMk
      (CommRingCat.ofHom
        { toFun := fun z => ⟨z.1, (hqp z.1.1 z.1.2).mp z.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl })
      (by ext r; rfl)
  let addObj : eqSubalgOverObj (sqzAug R M) ⟶ sqzUnder R M := sqzAdd M
  let m : eqSubalgObj p ⟶ E := bridge ≫ (pbTransportIso F (sqzAug R M)).hom ≫ F.functor.map addObj
  have hleft_cat : eqSubalgOverLift (sqzAug R M) (sqzAug R M ≫ initHom (sqzUnder R M))
      (𝟙 (sqzUnder R M)) (by ext x; rfl) ≫ addObj = 𝟙 (sqzUnder R M) := by
    ext x
    apply SqZero.ext
    · rfl
    · change (0 : M) + x.snd = x.snd; simp
  have hright_cat : eqSubalgOverLift (sqzAug R M) (𝟙 (sqzUnder R M))
      (sqzAug R M ≫ initHom (sqzUnder R M)) (by ext x; rfl) ≫ addObj = 𝟙 (sqzUnder R M) := by
    ext x
    apply SqZero.ext
    · rfl
    · change x.snd + (0 : M) = x.snd; simp
  have hinitF : F.functor.map (initHom (sqzUnder R M)) = (alphaIso F).inv ≫ initHom E := by
    have := init_hom_ext ((alphaIso F).hom ≫ F.functor.map (initHom (sqzUnder R M))) (initHom E)
    rw [← this, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hleft : ∀ y : E.right, m.right ⟨(E.hom (p.right y), y), aug_comp_str p (p.right y)⟩ = y := by
    intro y
    let lq : E ⟶ eqSubalgOverObj q :=
      eqSubalgOverLift q (p ≫ initHom E) (𝟙 E) (by
        ext z
        have hcomp : initHom E ≫ q = (alphaIso F).hom := by
          have := init_hom_ext (initHom E ≫ q) (alphaIso F).hom
          exact this
        have hpt := congrArg (fun k : rZero R ⟶ F.functor.obj (rZero R) => k.right (p.right z)) hcomp
        have hcomp2 : p ≫ (alphaIso F).hom = q := by
          dsimp [p, q, phiAug]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        have hpt2 := congrArg (fun k : E ⟶ F.functor.obj (rZero R) => k.right z) hcomp2
        exact hpt.trans hpt2)
    have hlq_eq : lq ≫ (pbTransportIso F (sqzAug R M)).hom =
        F.functor.map (eqSubalgOverLift (sqzAug R M) (sqzAug R M ≫ initHom (sqzUnder R M))
          (𝟙 (sqzUnder R M)) (by ext x; rfl)) := by
      rw [← cancel_mono (pbTransportIso F (sqzAug R M)).inv, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
      apply eqSubalgOver_hom_ext q
      · rw [Category.assoc, eqSubalgOverLift_fst]
        have hinv_fst : (pbTransportIso F (sqzAug R M)).inv ≫ eqSubalgOverFst q =
            F.functor.map (eqSubalgOverFst (sqzAug R M)) := by
          rw [← pbTransportIso_hom_fst, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        rw [hinv_fst, ← F.functor.map_comp, eqSubalgOverLift_fst, F.functor.map_comp, hinitF]
        dsimp [p, phiAug]
        rw [Category.assoc]
      · rw [Category.assoc, eqSubalgOverLift_snd]
        have hinv_snd : (pbTransportIso F (sqzAug R M)).inv ≫ eqSubalgOverSnd q =
            F.functor.map (eqSubalgOverSnd (sqzAug R M)) := by
          rw [← pbTransportIso_hom_snd, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        rw [hinv_snd, ← F.functor.map_comp, eqSubalgOverLift_snd, F.functor.map_id]
    have hlq_m : lq ≫ (pbTransportIso F (sqzAug R M)).hom ≫ F.functor.map addObj = 𝟙 E := by
      rw [← Category.assoc, hlq_eq, ← F.functor.map_comp, hleft_cat, F.functor.map_id]
    have hpt := congrArg (fun k : E ⟶ E => k.right y) hlq_m
    exact hpt
  have hright : ∀ x : E.right, m.right ⟨(x, E.hom (p.right x)), (aug_comp_str p (p.right x)).symm⟩ = x := by
    intro x
    let rq : E ⟶ eqSubalgOverObj q :=
      eqSubalgOverLift q (𝟙 E) (p ≫ initHom E) (by
        ext z
        have hcomp : initHom E ≫ q = (alphaIso F).hom := init_hom_ext _ _
        have hpt := congrArg (fun k : rZero R ⟶ F.functor.obj (rZero R) => k.right (p.right z)) hcomp
        have hcomp2 : p ≫ (alphaIso F).hom = q := by
          dsimp [p, q, phiAug]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        have hpt2 := congrArg (fun k : E ⟶ F.functor.obj (rZero R) => k.right z) hcomp2
        exact (hpt.trans hpt2).symm)
    have hrq_eq : rq ≫ (pbTransportIso F (sqzAug R M)).hom =
        F.functor.map (eqSubalgOverLift (sqzAug R M) (𝟙 (sqzUnder R M))
          (sqzAug R M ≫ initHom (sqzUnder R M)) (by ext z; rfl)) := by
      rw [← cancel_mono (pbTransportIso F (sqzAug R M)).inv, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
      apply eqSubalgOver_hom_ext q
      · rw [Category.assoc, eqSubalgOverLift_fst]
        have hinv_fst : (pbTransportIso F (sqzAug R M)).inv ≫ eqSubalgOverFst q =
            F.functor.map (eqSubalgOverFst (sqzAug R M)) := by
          rw [← pbTransportIso_hom_fst, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        rw [hinv_fst, ← F.functor.map_comp, eqSubalgOverLift_fst, F.functor.map_id]
      · rw [Category.assoc, eqSubalgOverLift_snd]
        have hinv_snd : (pbTransportIso F (sqzAug R M)).inv ≫ eqSubalgOverSnd q =
            F.functor.map (eqSubalgOverSnd (sqzAug R M)) := by
          rw [← pbTransportIso_hom_snd, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        rw [hinv_snd, ← F.functor.map_comp, eqSubalgOverLift_snd, F.functor.map_comp, hinitF]
        dsimp [p, phiAug]
        rw [Category.assoc]
    have hrq_m : rq ≫ (pbTransportIso F (sqzAug R M)).hom ≫ F.functor.map addObj = 𝟙 E := by
      rw [← Category.assoc, hrq_eq, ← F.functor.map_comp, hright_cat, F.functor.map_id]
    have hpt := congrArg (fun k : E ⟶ E => k.right x) hrq_m
    exact hpt
  exact (beck_add_unique p m hleft hright).1

private def beckIso {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    (M : Type u) [AddCommGroup M] [Module R M] :
    F.functor.obj (sqzUnder R M) ≅ sqzUnder R (PhiObj F M) :=
  let e := beckAlgEquiv (phiAug F M) (beckSqZero F M)
  { hom := Under.homMk (CommRingCat.ofHom e.toRingHom) (by
      ext r
      exact e.commutes r)
    inv := Under.homMk (CommRingCat.ofHom e.symm.toRingHom) (by
      ext r
      exact e.symm.commutes r)
    hom_inv_id := by ext x; exact e.left_inv x
    inv_hom_id := by ext x; exact e.right_inv x }

private lemma beckIso_hom_aug {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    (M : Type u) [AddCommGroup M] [Module R M] :
    (beckIso F M).hom ≫ sqzAug R (PhiObj F M) = phiAug F M := by
  ext x; rfl

private lemma beckIso_natural {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    F.functor.map (sqzMap R f) ≫ (beckIso F N).hom =
      (beckIso F M).hom ≫ sqzMap R (PhiMap F f) := by
  ext x
  have hcomp : F.functor.map (sqzMap R f) ≫ phiAug F N = phiAug F M := by
    dsimp [phiAug]
    rw [← Category.assoc, ← F.functor.map_comp]
    congr 1
  have haug : (phiAug F N).right ((F.functor.map (sqzMap R f)).right x) = (phiAug F M).right x :=
    congrArg (fun k : F.functor.obj (sqzUnder R M) ⟶ rZero R => k.right x) hcomp
  apply SqZero.ext
  · exact haug
  · apply Subtype.ext
    change (F.functor.map (sqzMap R f)).right x -
        (F.functor.obj (sqzUnder R N)).hom ((phiAug F N).right ((F.functor.map (sqzMap R f)).right x)) =
      (F.functor.map (sqzMap R f)).right (x - (F.functor.obj (sqzUnder R M)).hom ((phiAug F M).right x))
    rw [haug, map_sub]
    have hw : (F.functor.map (sqzMap R f)).right
        ((F.functor.obj (sqzUnder R M)).hom ((phiAug F M).right x)) =
        (F.functor.obj (sqzUnder R N)).hom ((phiAug F M).right x) :=
      congrArg (fun k : R ⟶ (F.functor.obj (sqzUnder R N)).right =>
        k ((phiAug F M).right x)) (F.functor.map (sqzMap R f)).w
    rw [hw]

private def sqzEquivOfAugIso {R : CommRingCat.{u}}
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : sqzUnder R M ≅ sqzUnder R N) (haug : e.hom ≫ sqzAug R N = sqzAug R M) :
    M ≃ₗ[R] N where
  toFun m := (e.hom.right ⟨0, m⟩).snd
  invFun n := (e.inv.right ⟨0, n⟩).snd
  map_add' m₁ m₂ := by
    have h : (⟨0, m₁ + m₂⟩ : SqZero R M) = ⟨0, m₁⟩ + ⟨0, m₂⟩ :=
      SqZero.ext (show (0 : R) = 0 + 0 by simp) rfl
    rw [h, map_add]; rfl
  map_smul' r m := by
    have h : (⟨0, r • m⟩ : SqZero R M) = ⟨r, 0⟩ * ⟨0, m⟩ :=
      SqZero.ext (show (0 : R) = r * 0 by simp) (by
        change r • m = r • m + (0 : R) • (0 : M); simp)
    have hw : e.hom.right ⟨r, 0⟩ = ⟨r, 0⟩ :=
      congrArg (fun k : R ⟶ CommRingCat.of (SqZero R N) => k r) e.hom.w
    rw [h, map_mul, hw]
    change r • (e.hom.right ⟨0, m⟩).snd + (e.hom.right ⟨0, m⟩).fst • (0 : N) =
      r • (e.hom.right ⟨0, m⟩).snd
    simp
  left_inv m := by
    have hfst : (e.hom.right ⟨0, m⟩).fst = 0 :=
      congrArg (fun k : sqzUnder R M ⟶ rZero R => k.right ⟨0, m⟩) haug
    have heq : e.hom.right ⟨0, m⟩ = ⟨0, (e.hom.right ⟨0, m⟩).snd⟩ := SqZero.ext hfst rfl
    have hid := congrArg (fun k : sqzUnder R M ⟶ sqzUnder R M => k.right ⟨0, m⟩) e.hom_inv_id
    change e.inv.right (e.hom.right ⟨0, m⟩) = ⟨0, m⟩ at hid
    rw [heq] at hid
    exact congrArg SqZero.snd hid
  right_inv n := by
    have haug_inv : e.inv ≫ sqzAug R M = sqzAug R N := by
      rw [← haug, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hfst : (e.inv.right ⟨0, n⟩).fst = 0 :=
      congrArg (fun k : sqzUnder R N ⟶ rZero R => k.right ⟨0, n⟩) haug_inv
    have heq : e.inv.right ⟨0, n⟩ = ⟨0, (e.inv.right ⟨0, n⟩).snd⟩ := SqZero.ext hfst rfl
    have hid := congrArg (fun k : sqzUnder R N ⟶ sqzUnder R N => k.right ⟨0, n⟩) e.inv_hom_id
    change e.hom.right (e.inv.right ⟨0, n⟩) = ⟨0, n⟩ at hid
    rw [heq] at hid
    exact congrArg SqZero.snd hid

private def unitMod {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    (M : Type u) [AddCommGroup M] [Module R M] :
    PhiObj F.symm (PhiObj F M) ≃ₗ[R] M := by
  let e : sqzUnder R (PhiObj F.symm (PhiObj F M)) ≅ sqzUnder R M :=
    (beckIso F.symm (PhiObj F M)).symm ≪≫
      F.inverse.mapIso (beckIso F M).symm ≪≫
      (F.unitIso.app (sqzUnder R M)).symm
  refine sqzEquivOfAugIso e ?_
  have h1 : (beckIso F.symm (PhiObj F M)).inv ≫ phiAug F.symm (PhiObj F M) =
      sqzAug R (PhiObj F.symm (PhiObj F M)) :=
    (cancel_epi (beckIso F.symm (PhiObj F M)).hom).mp (by
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, beckIso_hom_aug])
  have h2 : F.inverse.map (beckIso F M).inv ≫ F.inverse.map (phiAug F M) =
      F.inverse.map (sqzAug R (PhiObj F M)) := by
    rw [← F.inverse.map_comp]
    congr 1
    exact (cancel_epi (beckIso F M).hom).mp (by
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, beckIso_hom_aug])
  have h3 : F.unitIso.inv.app (sqzUnder R M) ≫ sqzAug R M =
      F.inverse.map (F.functor.map (sqzAug R M)) ≫ F.unitIso.inv.app (rZero R) :=
    (F.unitIso.inv.naturality (sqzAug R M)).symm
  have h4 : (alphaIso F.symm).hom ≫ F.inverse.map (alphaIso F).hom =
      F.unitIso.hom.app (rZero R) := init_hom_ext _ _
  have h5 : F.inverse.map (alphaIso F).inv ≫ (alphaIso F.symm).inv =
      F.unitIso.inv.app (rZero R) := by
    rw [← cancel_epi (F.unitIso.hom.app (rZero R)), Iso.hom_inv_id_app, ← h4,
      Category.assoc, ← Category.assoc (F.inverse.map _), ← F.inverse.map_comp, Iso.hom_inv_id,
      F.inverse.map_id, Category.id_comp, Iso.hom_inv_id]
  dsimp [e]
  rw [Category.assoc, Category.assoc, h3, ← h5, ← Category.assoc (F.inverse.map (F.functor.map _)),
    ← F.inverse.map_comp]
  change (beckIso F.symm (PhiObj F M)).inv ≫ F.inverse.map (beckIso F M).inv ≫
      F.inverse.map (phiAug F M) ≫ (alphaIso F.symm).inv = sqzAug R (PhiObj F.symm (PhiObj F M))
  rw [← Category.assoc (F.inverse.map (beckIso F M).inv), h2]
  exact h1

private lemma unitMod_natural {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    (unitMod F N).toLinearMap.comp (PhiMap F.symm (PhiMap F f)) =
      f.comp (unitMod F M).toLinearMap := by
  apply LinearMap.ext
  intro x
  let eM : sqzUnder R (PhiObj F.symm (PhiObj F M)) ≅ sqzUnder R M :=
    (beckIso F.symm (PhiObj F M)).symm ≪≫
      F.inverse.mapIso (beckIso F M).symm ≪≫ (F.unitIso.app (sqzUnder R M)).symm
  let eN : sqzUnder R (PhiObj F.symm (PhiObj F N)) ≅ sqzUnder R N :=
    (beckIso F.symm (PhiObj F N)).symm ≪≫
      F.inverse.mapIso (beckIso F N).symm ≪≫ (F.unitIso.app (sqzUnder R N)).symm
  have hcomm : sqzMap R (PhiMap F.symm (PhiMap F f)) ≫ eN.hom = eM.hom ≫ sqzMap R f := by
    have h1 : sqzMap R (PhiMap F.symm (PhiMap F f)) ≫ (beckIso F.symm (PhiObj F N)).inv =
        (beckIso F.symm (PhiObj F M)).inv ≫ F.inverse.map (sqzMap R (PhiMap F f)) := by
      rw [← cancel_epi (beckIso F.symm (PhiObj F M)).hom, ← Category.assoc,
        ← beckIso_natural F.symm (PhiMap F f), Category.assoc, Iso.hom_inv_id, Category.comp_id,
        ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      rfl
    have h2 : F.inverse.map (sqzMap R (PhiMap F f)) ≫ F.inverse.map (beckIso F N).inv =
        F.inverse.map (beckIso F M).inv ≫ F.inverse.map (F.functor.map (sqzMap R f)) := by
      rw [← F.inverse.map_comp, ← F.inverse.map_comp]
      congr 1
      rw [← cancel_epi (beckIso F M).hom, ← Category.assoc, ← beckIso_natural F f,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Category.assoc, Iso.hom_inv_id,
        Category.id_comp]
    have h3 : F.inverse.map (F.functor.map (sqzMap R f)) ≫ F.unitIso.inv.app (sqzUnder R N) =
        F.unitIso.inv.app (sqzUnder R M) ≫ sqzMap R f :=
      F.unitIso.inv.naturality (sqzMap R f)
    dsimp [eM, eN]
    calc
      sqzMap R (PhiMap F.symm (PhiMap F f)) ≫
          ((beckIso F.symm (PhiObj F N)).inv ≫ F.inverse.map (beckIso F N).inv ≫
            F.unitIso.inv.app (sqzUnder R N))
          = (sqzMap R (PhiMap F.symm (PhiMap F f)) ≫ (beckIso F.symm (PhiObj F N)).inv) ≫
            F.inverse.map (beckIso F N).inv ≫ F.unitIso.inv.app (sqzUnder R N) := by
              simp only [Category.assoc]
      _ = ((beckIso F.symm (PhiObj F M)).inv ≫ F.inverse.map (sqzMap R (PhiMap F f))) ≫
            F.inverse.map (beckIso F N).inv ≫ F.unitIso.inv.app (sqzUnder R N) := by rw [h1]
      _ = (beckIso F.symm (PhiObj F M)).inv ≫
            (F.inverse.map (sqzMap R (PhiMap F f)) ≫ F.inverse.map (beckIso F N).inv) ≫
            F.unitIso.inv.app (sqzUnder R N) := by simp only [Category.assoc]
      _ = (beckIso F.symm (PhiObj F M)).inv ≫
            (F.inverse.map (beckIso F M).inv ≫ F.inverse.map (F.functor.map (sqzMap R f))) ≫
            F.unitIso.inv.app (sqzUnder R N) := by rw [h2]
      _ = (beckIso F.symm (PhiObj F M)).inv ≫ F.inverse.map (beckIso F M).inv ≫
            (F.inverse.map (F.functor.map (sqzMap R f)) ≫ F.unitIso.inv.app (sqzUnder R N)) := by
              simp only [Category.assoc]
      _ = (beckIso F.symm (PhiObj F M)).inv ≫ F.inverse.map (beckIso F M).inv ≫
            (F.unitIso.inv.app (sqzUnder R M) ≫ sqzMap R f) := by rw [h3]
      _ = ((beckIso F.symm (PhiObj F M)).inv ≫ F.inverse.map (beckIso F M).inv ≫
            F.unitIso.inv.app (sqzUnder R M)) ≫ sqzMap R f := by simp only [Category.assoc]
  have hpt := congrArg (fun k : sqzUnder R (PhiObj F.symm (PhiObj F M)) ⟶ sqzUnder R N =>
    (k.right ⟨0, x⟩).snd) hcomm
  exact hpt

private lemma PhiMap_injective {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f g : M →ₗ[R] N} (h : PhiMap F f = PhiMap F g) : f = g := by
  have h1 := unitMod_natural F f
  have h2 := unitMod_natural F g
  rw [h] at h1
  have h3 : f.comp (unitMod F M).toLinearMap = g.comp (unitMod F M).toLinearMap := h1.symm.trans h2
  apply LinearMap.ext
  intro x
  have := LinearMap.congr_fun h3 ((unitMod F M).symm x)
  simpa using this

private lemma PhiMap_surjective {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : PhiObj F M →ₗ[R] PhiObj F N) : ∃ f : M →ₗ[R] N, PhiMap F f = h := by
  let f : M →ₗ[R] N := (unitMod F N).toLinearMap.comp ((PhiMap F.symm h).comp (unitMod F M).symm.toLinearMap)
  refine ⟨f, ?_⟩
  apply PhiMap_injective F.symm
  have hnat := unitMod_natural F f
  have hnat' : (unitMod F N).toLinearMap.comp (PhiMap F.symm (PhiMap F f)) =
      (unitMod F N).toLinearMap.comp (PhiMap F.symm h) := by
    rw [hnat]
    apply LinearMap.ext; intro x
    simp [f]
  apply LinearMap.ext; intro x
  exact (unitMod F N).injective (LinearMap.congr_fun hnat' x)

private lemma PhiMap_surj_of_surj {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (hf : Function.Surjective f) : Function.Surjective (PhiMap F f) := by
  let g := PhiMap F f
  rw [← LinearMap.range_eq_top]
  by_contra hne
  let q : PhiObj F N →ₗ[R] (PhiObj F N ⧸ LinearMap.range g) := Submodule.mkQ (LinearMap.range g)
  have hqg : q.comp g = 0 := by
    apply LinearMap.ext; intro x; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  have hq0 : PhiMap F.symm q = 0 := by
    have hcomp : (PhiMap F.symm q).comp (PhiMap F.symm g) = 0 := by
      rw [← PhiMap_comp, hqg, PhiMap_zero]
    have hnat := unitMod_natural F f
    apply LinearMap.ext; intro y
    obtain ⟨m, hm⟩ := hf (unitMod F N y)
    have hy : y = (unitMod F N).symm (f m) := by rw [hm, LinearEquiv.symm_apply_apply]
    have hlin : PhiMap F.symm g ((unitMod F M).symm m) = (unitMod F N).symm (f m) := by
      apply (unitMod F N).injective
      have := LinearMap.congr_fun hnat ((unitMod F M).symm m)
      simpa [g] using this
    rw [hy, ← hlin]
    exact LinearMap.congr_fun hcomp ((unitMod F M).symm m)
  have hq_zero : q = 0 := PhiMap_injective F.symm (hq0.trans (PhiMap_zero F.symm).symm)
  apply hne
  rw [eq_top_iff]
  intro y _
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun hq_zero y)

private lemma exists_dual_basis {R : CommRingCat.{u}} (F : Under R ≌ Under R) :
    ∃ (n : ℕ) (s : PhiObj F R →ₗ[R] (Fin n → R)) (q : (Fin n → R) →ₗ[R] PhiObj F R),
      q.comp s = LinearMap.id := by
  let L := PhiObj F R
  let π : (L →₀ R) →ₗ[R] L := Finsupp.linearCombination R (id : L → L)
  have hπ_surj : Function.Surjective π := fun x => ⟨Finsupp.single x 1, by simp [π]⟩
  have hsurj : Function.Surjective (PhiMap F.symm π) := PhiMap_surj_of_surj F.symm hπ_surj
  obtain ⟨x₀, hx₀⟩ := hsurj ((unitMod F R).symm (1 : R))
  let toF : (L →₀ PhiObj F.symm R) →ₗ[R] PhiObj F.symm (L →₀ R) :=
    Finsupp.lsum R (fun a : L => PhiMap F.symm (Finsupp.lsingle a))
  have htoF_surj : Function.Surjective toF := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    let q := Submodule.mkQ (LinearMap.range toF)
    have hq_comp : ∀ a : L, q.comp (PhiMap F.symm (Finsupp.lsingle a)) = 0 := by
      intro a; apply LinearMap.ext; intro y
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨Finsupp.single a y, by simp [toF]⟩
    have hFq0 : (PhiMap F.symm.symm q).comp (unitMod F.symm (L →₀ R)).symm.toLinearMap = 0 := by
      apply Finsupp.lhom_ext'
      intro a; apply LinearMap.ext; intro r
      have hnat := unitMod_natural F.symm (Finsupp.lsingle a : R →ₗ[R] (L →₀ R))
      have h1 : (PhiMap F.symm.symm q).comp (PhiMap F.symm.symm (PhiMap F.symm (Finsupp.lsingle a))) = 0 := by
        rw [← PhiMap_comp, hq_comp a, PhiMap_zero]
      have h2 := LinearMap.congr_fun hnat ((unitMod F.symm R).symm r)
      have h3 : (unitMod F.symm (L →₀ R)).symm ((Finsupp.lsingle a : R →ₗ[R] (L →₀ R)) r) =
          PhiMap F.symm.symm (PhiMap F.symm (Finsupp.lsingle a)) ((unitMod F.symm R).symm r) := by
        apply (unitMod F.symm (L →₀ R)).injective
        simpa using h2.symm
      change PhiMap F.symm.symm q
          ((unitMod F.symm (L →₀ R)).symm ((Finsupp.lsingle a : R →ₗ[R] (L →₀ R)) r)) = 0
      rw [h3]
      exact LinearMap.congr_fun h1 ((unitMod F.symm R).symm r)
    have hFq : PhiMap F.symm.symm q = 0 := by
      apply LinearMap.ext; intro z
      have := LinearMap.congr_fun hFq0 (unitMod F.symm (L →₀ R) z)
      simpa using this
    have hq0 : q = 0 := PhiMap_injective F.symm.symm (hFq.trans (PhiMap_zero F.symm.symm).symm)
    apply hne
    rw [eq_top_iff]
    intro y _
    exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun hq0 y)
  obtain ⟨y₀, hy₀⟩ := htoF_surj x₀
  let S : Finset L := y₀.support
  let n : ℕ := S.card
  let eS : Fin n ≃ S := S.equivFin.symm
  let inclFin : (Fin n → R) →ₗ[R] (L →₀ R) :=
    { toFun := fun v => ∑ i : Fin n, Finsupp.single (eS i).1 (v i)
      map_add' := fun v w => by simp [Finsupp.single_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finsupp.smul_single, Finset.smul_sum] }
  let z₀ : PhiObj F.symm (Fin n → R) :=
    ∑ i : Fin n, PhiMap F.symm (LinearMap.single R (fun _ : Fin n => R) i) (y₀ (eS i).1)
  have hz₀ : PhiMap F.symm inclFin z₀ = x₀ := by
    rw [← hy₀]
    dsimp [z₀]
    rw [map_sum]
    have hterm : ∀ i : Fin n,
        PhiMap F.symm inclFin (PhiMap F.symm (LinearMap.single R (fun _ : Fin n => R) i) (y₀ (eS i).1)) =
          PhiMap F.symm (Finsupp.lsingle (eS i).1) (y₀ (eS i).1) := by
      intro i
      have hcomp : inclFin.comp (LinearMap.single R (fun _ : Fin n => R) i) =
          Finsupp.lsingle (eS i).1 := by
        apply LinearMap.ext; intro r
        change (∑ j : Fin n, Finsupp.single (eS j).1 (Pi.single i r j)) = Finsupp.single (eS i).1 r
        rw [Finset.sum_eq_single i
          (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
          (fun h => absurd (Finset.mem_univ i) h)]
        simp
      rw [← LinearMap.comp_apply, ← PhiMap_comp, hcomp]
    simp_rw [hterm]
    have hsum : (∑ i : Fin n, PhiMap F.symm (Finsupp.lsingle (eS i).1) (y₀ (eS i).1)) =
        ∑ a ∈ S, PhiMap F.symm (Finsupp.lsingle a) (y₀ a) := by
      rw [← Finset.sum_coe_sort S]
      exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
    rw [hsum]
    change (∑ a ∈ y₀.support, PhiMap F.symm (Finsupp.lsingle a) (y₀ a)) = toF y₀
    rfl
  let q : (Fin n → R) →ₗ[R] L := π.comp inclFin
  let s₀ : R →ₗ[R] PhiObj F.symm (Fin n → R) := LinearMap.toSpanSingleton R _ z₀
  have hqs₀ : (unitMod F R).toLinearMap.comp ((PhiMap F.symm q).comp s₀) = LinearMap.id := by
    apply LinearMap.ext; intro r
    change unitMod F R (PhiMap F.symm (π.comp inclFin) (r • z₀)) = r
    rw [map_smul, map_smul, PhiMap_comp, LinearMap.comp_apply, hz₀, hx₀,
      LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  obtain ⟨s, hs⟩ := PhiMap_surjective F.symm
    (s₀.comp (unitMod F R).toLinearMap : PhiObj F.symm L →ₗ[R] PhiObj F.symm (Fin n → R))
  refine ⟨n, s, q, ?_⟩
  apply PhiMap_injective F.symm
  rw [PhiMap_comp, hs, PhiMap_id]
  apply LinearMap.ext; intro z
  apply (unitMod F R).injective
  have hpt := LinearMap.congr_fun hqs₀ (unitMod F R z)
  simpa using hpt

private lemma end_comm {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    (f g : Module.End R (PhiObj F R)) : f * g = g * f := by
  obtain ⟨a, rfl⟩ := PhiMap_surjective F f
  obtain ⟨b, rfl⟩ := PhiMap_surjective F g
  change PhiMap F a ∘ₗ PhiMap F b = PhiMap F b ∘ₗ PhiMap F a
  rw [← PhiMap_comp, ← PhiMap_comp]
  congr 1
  apply LinearMap.ext; intro r
  have ha : a r = r * a 1 := by simpa [smul_eq_mul] using map_smul a r (1 : R)
  have hb : b r = r * b 1 := by simpa [smul_eq_mul] using map_smul b r (1 : R)
  have hab : a (b r) = (b r) * a 1 := by simpa [smul_eq_mul] using map_smul a (b r) (1 : R)
  have hba : b (a r) = (a r) * b 1 := by simpa [smul_eq_mul] using map_smul b (a r) (1 : R)
  change a (b r) = b (a r)
  rw [hab, hba, ha, hb]
  ring

private lemma nontrivial_tensor_at_maximal {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    (m : Ideal R) [m.IsMaximal] :
    Nontrivial (Localization.AtPrime m ⊗[R] PhiObj F R) := by
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have hnt_psi : Nontrivial (PhiObj F.symm (R ⧸ m)) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hid0 : (LinearMap.id : PhiObj F.symm (R ⧸ m) →ₗ[R] PhiObj F.symm (R ⧸ m)) = 0 := by
      apply LinearMap.ext; intro x; exact Subsingleton.elim _ _
    have hPhi0 : (LinearMap.id : PhiObj F (PhiObj F.symm (R ⧸ m)) →ₗ[R]
        PhiObj F (PhiObj F.symm (R ⧸ m))) = 0 := by
      rw [← PhiMap_id F, hid0, PhiMap_zero]
    have h10 : (1 : R ⧸ m) = 0 := by
      have h := LinearMap.congr_fun hPhi0 ((unitMod F.symm (R ⧸ m)).symm 1)
      have h' := congrArg (unitMod F.symm (R ⧸ m)) h
      simp at h'
    exact one_ne_zero h10
  obtain ⟨v, hv⟩ := exists_ne (0 : PhiObj F.symm (R ⧸ m))
  let f₀ : R →ₗ[R] PhiObj F.symm (R ⧸ m) := LinearMap.toSpanSingleton R _ v
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    apply hv
    have := LinearMap.congr_fun h0 1
    simpa [f₀] using this
  let f : PhiObj F R →ₗ[R] (R ⧸ m) :=
    (unitMod F.symm (R ⧸ m)).toLinearMap.comp (PhiMap F f₀)
  have hf_ne : f ≠ 0 := by
    intro h0
    apply hf₀_ne
    apply PhiMap_injective F
    rw [PhiMap_zero]
    apply LinearMap.ext; intro x
    exact (unitMod F.symm (R ⧸ m)).injective (by simpa [f] using LinearMap.congr_fun h0 x)
  let toField : Localization.AtPrime m →+* (R ⧸ m) :=
    IsLocalization.lift (M := m.primeCompl) (g := Ideal.Quotient.mk m) (fun y => by
      have hy : Ideal.Quotient.mk m y.1 ≠ 0 := by
        intro h0
        exact y.2 ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
      exact isUnit_iff_ne_zero.mpr hy)
  let _ : Algebra (Localization.AtPrime m) (R ⧸ m) := toField.toAlgebra
  have _ : IsScalarTower R (Localization.AtPrime m) (R ⧸ m) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change Ideal.Quotient.mk m r = toField (algebraMap R (Localization.AtPrime m) r)
      exact (IsLocalization.lift_eq _ r).symm)
  let fm : (Localization.AtPrime m ⊗[R] PhiObj F R) →ₗ[Localization.AtPrime m] (R ⧸ m) :=
    LinearMap.liftBaseChange (Localization.AtPrime m) f
  obtain ⟨l, hl⟩ : ∃ l : PhiObj F R, f l ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf_ne (LinearMap.ext hall)
  refine ⟨⟨1 ⊗ₜ[R] l, 0, fun h0 => hl ?_⟩⟩
  have := congrArg fm h0
  simpa [fm] using this

/-! ### 5. Dual-basis base change and local-to-global isomorphism `B ≃+* Module.End B (B ⊗[R] L)` -/

section DualBasis

variable {R : Type u} [CommRing R] {L : Type u} [AddCommGroup L] [Module R L]

private def endBaseChange {n : ℕ} (s : L →ₗ[R] (Fin n → R)) (q : (Fin n → R) →ₗ[R] L)
    (hqs : q.comp s = LinearMap.id)
    (B : Type u) [CommRing B] [Algebra R B] :
    B ⊗[R] Module.End R L ≃ₗ[B] Module.End B (B ⊗[R] L) := by
  let e : Fin n → L := fun i => q (Pi.single i 1)
  let α : Fin n → (L →ₗ[R] R) := fun i => (LinearMap.proj i).comp s
  have hbasis : ∀ l : L, ∑ i : Fin n, α i l • e i = l := by
    intro l
    have hsum : s l = ∑ i : Fin n, (α i l) • Pi.single i (1 : R) := by
      ext j
      simp [α, Finset.sum_apply, Pi.single_apply]
    have hq := congrArg q hsum
    rw [map_sum] at hq
    simp_rw [map_smul] at hq
    have hid : q (s l) = l := LinearMap.congr_fun hqs l
    exact hq.symm.trans hid
  let rankOne : Fin n → L →ₗ[R] Module.End R L := fun i =>
    { toFun := fun y => (α i).smulRight y
      map_add' := fun y₁ y₂ => by
        apply LinearMap.ext; intro x
        change α i x • (y₁ + y₂) = α i x • y₁ + α i x • y₂
        exact smul_add _ _ _
      map_smul' := fun r y => by
        apply LinearMap.ext; intro x
        change α i x • (r • y) = r • (α i x • y)
        exact smul_comm _ _ _ }
  let fwdBilin : B →ₗ[B] Module.End R L →ₗ[R] Module.End B (B ⊗[R] L) :=
    { toFun := fun b =>
        { toFun := fun f => b • f.baseChange B
          map_add' := fun f₁ f₂ => by
            ext x
            change (b • (f₁ + f₂).baseChange B) (1 ⊗ₜ x) =
              (b • f₁.baseChange B + b • f₂.baseChange B) (1 ⊗ₜ x)
            simp [smul_add]
          map_smul' := fun r f => by
            ext x
            change b • ((1 : B) ⊗ₜ[R] (r • f x)) = r • (b • ((1 : B) ⊗ₜ[R] f x))
            rw [TensorProduct.tmul_smul, smul_comm] }
      map_add' := fun b₁ b₂ => by
        ext f x
        change ((b₁ + b₂) • f.baseChange B) (1 ⊗ₜ x) =
          (b₁ • f.baseChange B + b₂ • f.baseChange B) (1 ⊗ₜ x)
        simp [add_smul]
      map_smul' := fun b₁ b₂ => by
        ext f x
        change ((b₁ * b₂) • f.baseChange B) (1 ⊗ₜ x) = (b₁ • (b₂ • f.baseChange B)) (1 ⊗ₜ x)
        simp [mul_smul] }
  let fwd : B ⊗[R] Module.End R L →ₗ[B] Module.End B (B ⊗[R] L) :=
    AlgebraTensorModule.lift fwdBilin
  let bwd : Module.End B (B ⊗[R] L) →ₗ[B] B ⊗[R] Module.End R L :=
    ∑ i : Fin n,
      (AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B) (rankOne i)).comp
        (LinearMap.applyₗ ((1 : B) ⊗ₜ[R] e i))
  refine
    { toLinearMap := fwd
      invFun := bwd
      left_inv := fun t => ?_
      right_inv := fun g => ?_ }
  · induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ ih₁ ih₂ =>
      change bwd (fwd (t₁ + t₂)) = t₁ + t₂
      rw [map_add, map_add]
      change bwd (fwd.toFun t₁) + bwd (fwd.toFun t₂) = t₁ + t₂
      rw [ih₁, ih₂]
    | tmul b f =>
      change bwd (fwd (b ⊗ₜ f)) = b ⊗ₜ f
      have hfv : ∀ i : Fin n, fwd (b ⊗ₜ f) ((1 : B) ⊗ₜ[R] e i) = b ⊗ₜ f (e i) := by
        intro i
        change (b • f.baseChange B) ((1 : B) ⊗ₜ[R] e i) = b ⊗ₜ[R] f (e i)
        simp [TensorProduct.smul_tmul']
      dsimp [bwd]
      rw [LinearMap.sum_apply]
      have hterm : ∀ i : Fin n,
          (AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B) (rankOne i))
              (fwd (b ⊗ₜ f) ((1 : B) ⊗ₜ[R] e i)) = b ⊗ₜ rankOne i (f (e i)) := by
        intro i
        rw [hfv i]
        rfl
      simp_rw [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, hterm]
      rw [← TensorProduct.tmul_sum]
      congr 1
      apply LinearMap.ext; intro l
      simp only [LinearMap.sum_apply, rankOne, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.smulRight_apply]
      calc
        ∑ i : Fin n, α i l • f (e i) = ∑ i : Fin n, f (α i l • e i) := by
          simp_rw [map_smul]
        _ = f (∑ i : Fin n, α i l • e i) := (map_sum f _ _).symm
        _ = f l := by rw [hbasis l]
  · ext l
    change fwd (bwd g) ((1 : B) ⊗ₜ[R] l) = g ((1 : B) ⊗ₜ[R] l)
    have hstep : ∀ (i : Fin n) (t : B ⊗[R] L),
        fwd ((AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B) (rankOne i)) t) ((1 : B) ⊗ₜ[R] l) =
          α i l • t := by
      intro i t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul b y =>
        change b • ((rankOne i y).baseChange B ((1 : B) ⊗ₜ[R] l)) = α i l • (b ⊗ₜ[R] y)
        change b • ((1 : B) ⊗ₜ[R] (α i l • y)) = α i l • (b ⊗ₜ[R] y)
        rw [TensorProduct.tmul_smul, smul_comm, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add t₁ t₂ ih₁ ih₂ =>
        rw [map_add, map_add, LinearMap.add_apply, ih₁, ih₂, smul_add]
    have hsum : fwd (bwd g) ((1 : B) ⊗ₜ[R] l) = ∑ i : Fin n, α i l • g ((1 : B) ⊗ₜ[R] e i) := by
      dsimp [bwd]
      rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => hstep i (g ((1 : B) ⊗ₜ[R] e i))
    rw [hsum]
    calc
      ∑ i : Fin n, α i l • g ((1 : B) ⊗ₜ[R] e i)
          = ∑ i : Fin n, g ((1 : B) ⊗ₜ[R] (α i l • e i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← algebraMap_smul B (α i l), ← map_smul, algebraMap_smul, TensorProduct.tmul_smul]
      _ = g (∑ i : Fin n, (1 : B) ⊗ₜ[R] (α i l • e i)) := (map_sum g _ _).symm
      _ = g ((1 : B) ⊗ₜ[R] ∑ i : Fin n, α i l • e i) := by rw [← TensorProduct.tmul_sum]
      _ = g ((1 : B) ⊗ₜ[R] l) := by rw [hbasis l]

private lemma endBaseChange_tmul_apply {n : ℕ} (s : L →ₗ[R] (Fin n → R)) (q : (Fin n → R) →ₗ[R] L)
    (hqs : q.comp s = LinearMap.id) (B : Type u) [CommRing B] [Algebra R B]
    (b b' : B) (f : Module.End R L) (l : L) :
    endBaseChange s q hqs B (b ⊗ₜ[R] f) (b' ⊗ₜ[R] l) = (b * b') ⊗ₜ[R] f l := by
  change (b • f.baseChange B) (b' ⊗ₜ[R] l) = (b * b') ⊗ₜ[R] f l
  simp [TensorProduct.smul_tmul']

private lemma end_baseChange_comm {n : ℕ} (s : L →ₗ[R] (Fin n → R)) (q : (Fin n → R) →ₗ[R] L)
    (hqs : q.comp s = LinearMap.id)
    (hcomm : ∀ f g : Module.End R L, f * g = g * f)
    (B : Type u) [CommRing B] [Algebra R B]
    (u v : Module.End B (B ⊗[R] L)) : u * v = v * u := by
  let E := endBaseChange s q hqs B
  have htmul : ∀ (b₁ b₂ : B) (f₁ f₂ : Module.End R L),
      E (b₁ ⊗ₜ f₁) * E (b₂ ⊗ₜ f₂) = E (b₂ ⊗ₜ f₂) * E (b₁ ⊗ₜ f₁) := by
    intro b₁ b₂ f₁ f₂
    ext l
    change E (b₁ ⊗ₜ f₁) (E (b₂ ⊗ₜ f₂) (1 ⊗ₜ l)) = E (b₂ ⊗ₜ f₂) (E (b₁ ⊗ₜ f₁) (1 ⊗ₜ l))
    rw [endBaseChange_tmul_apply, endBaseChange_tmul_apply, endBaseChange_tmul_apply,
      endBaseChange_tmul_apply, mul_one, mul_one, mul_comm b₁ b₂]
    have hfg : f₁ (f₂ l) = f₂ (f₁ l) := LinearMap.congr_fun (hcomm f₁ f₂) l
    rw [hfg]
  have hlin : ∀ (t₁ t₂ : B ⊗[R] Module.End R L), E t₁ * E t₂ = E t₂ * E t₁ := by
    intro t₁ t₂
    induction t₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul b₁ f₁ =>
      induction t₂ using TensorProduct.induction_on with
      | zero => simp
      | tmul b₂ f₂ => exact htmul b₁ b₂ f₁ f₂
      | add x y ihx ihy => rw [map_add, mul_add, add_mul, ihx, ihy]
    | add x y ihx ihy => rw [map_add, add_mul, mul_add, ihx, ihy]
  have hu := hlin (E.symm u) (E.symm v)
  simpa using hu

private lemma lsmul_bijective_of_dual_basis {n : ℕ} (s : L →ₗ[R] (Fin n → R))
    (q : (Fin n → R) →ₗ[R] L) (hqs : q.comp s = LinearMap.id)
    (hcomm : ∀ f g : Module.End R L, f * g = g * f)
    (hnt : ∀ (m : Ideal R) [m.IsMaximal], Nontrivial (Localization.AtPrime m ⊗[R] L)) :
    Function.Bijective (Algebra.lsmul (A := R) R R L).toLinearMap := by
  let fR : ∀ (m : Ideal R) [m.IsMaximal], R →ₗ[R] (Localization.AtPrime m ⊗[R] R) :=
    fun m _ => TensorProduct.mk R (Localization.AtPrime m) R 1
  let fE : ∀ (m : Ideal R) [m.IsMaximal], Module.End R L →ₗ[R]
      (Localization.AtPrime m ⊗[R] Module.End R L) :=
    fun m _ => TensorProduct.mk R (Localization.AtPrime m) (Module.End R L) 1
  refine bijective_of_isLocalized_maximal
    (fun m _ => Localization.AtPrime m ⊗[R] R) fR
    (fun m _ => Localization.AtPrime m ⊗[R] Module.End R L) fE
    (Algebra.lsmul (A := R) R R L).toLinearMap fun m _ => ?_
  let Rm := Localization.AtPrime m
  have _ : Nontrivial (Rm ⊗[R] L) := hnt m
  have hqs_m : (q.baseChange Rm).comp (s.baseChange Rm) = LinearMap.id := by
    ext l
    change (q.baseChange Rm) ((s.baseChange Rm) ((1 : Rm) ⊗ₜ[R] l)) = (1 : Rm) ⊗ₜ[R] l
    simp only [LinearMap.baseChange_tmul]
    have hql : q (s l) = l := LinearMap.congr_fun hqs l
    rw [hql]
  have _ : Module.Projective Rm (Rm ⊗[R] L) :=
    Module.Projective.of_split (s.baseChange Rm) (q.baseChange Rm) hqs_m
  have hq_surj : Function.Surjective (q.baseChange Rm) :=
    Function.LeftInverse.surjective (LinearMap.congr_fun hqs_m)
  have _ : Module.Finite Rm (Rm ⊗[R] (Fin n → R)) := inferInstance
  have _ : Module.Finite Rm (Rm ⊗[R] L) := Module.Finite.of_surjective (q.baseChange Rm) hq_surj
  have _ : Module.Free Rm (Rm ⊗[R] L) := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis Rm (Rm ⊗[R] L)
  let ι := Module.Free.ChooseBasisIndex Rm (Rm ⊗[R] L)
  have hι_ne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have _ : Subsingleton (Rm ⊗[R] L) := b.equivFun.subsingleton
    exact false_of_nontrivial_of_subsingleton (Rm ⊗[R] L)
  have hcomm_m : ∀ u v : Module.End Rm (Rm ⊗[R] L), u * v = v * u :=
    end_baseChange_comm s q hqs hcomm Rm
  have hι_sub : Subsingleton ι := by
    classical
    refine ⟨fun i j => ?_⟩
    by_contra hij
    let eij : Module.End Rm (Rm ⊗[R] L) := b.constr Rm (fun k => if k = j then b i else 0)
    let eji : Module.End Rm (Rm ⊗[R] L) := b.constr Rm (fun k => if k = i then b j else 0)
    have h1 : (eij * eji) (b i) = b i := by
      change eij (eji (b i)) = b i
      simp [eij, eji]
    have h2 : (eji * eij) (b i) = 0 := by
      change eji (eij (b i)) = 0
      simp [eij, eji, hij]
    have hbi0 : b i = 0 := h1.symm.trans ((LinearMap.congr_fun (hcomm_m eij eji) (b i)).trans h2)
    exact b.ne_zero i hbi0
  obtain ⟨i₀⟩ := hι_ne
  let _ : Unique ι := ⟨⟨i₀⟩, fun k => Subsingleton.elim k i₀⟩
  have hlsmul_m_bij : Function.Bijective (Algebra.lsmul (A := Rm) Rm Rm (Rm ⊗[R] L)).toLinearMap := by
    constructor
    · intro x y hxy
      have hpt := LinearMap.congr_fun hxy (b i₀)
      change x • b i₀ = y • b i₀ at hpt
      have hcoord := congrArg (fun z => b.repr z i₀) hpt
      simpa using hcoord
    · intro g
      refine ⟨b.repr (g (b i₀)) i₀, ?_⟩
      apply b.ext
      intro j
      have hj : j = i₀ := Subsingleton.elim j i₀
      rw [hj]
      change (b.repr (g (b i₀)) i₀) • b i₀ = g (b i₀)
      have hsum := (b.sum_repr (g (b i₀))).symm
      rw [Fintype.sum_eq_single i₀ (fun k hk => absurd (Subsingleton.elim k i₀) hk)] at hsum
      exact hsum.symm
  let E := endBaseChange s q hqs Rm
  let rid := TensorProduct.rid R Rm
  have hmap_eq : (IsLocalizedModule.map m.primeCompl (fR m) (fE m)
      (Algebra.lsmul (A := R) R R L).toLinearMap :
      (Rm ⊗[R] R) → (Rm ⊗[R] Module.End R L)) =
      fun t => E.symm (Algebra.lsmul (A := Rm) Rm Rm (Rm ⊗[R] L) (rid t)) := by
    have hlin : IsLocalizedModule.map m.primeCompl (fR m) (fE m)
        (Algebra.lsmul (A := R) R R L).toLinearMap =
        E.symm.toLinearMap.restrictScalars R ∘ₗ
          ((Algebra.lsmul (A := Rm) Rm Rm (Rm ⊗[R] L)).toLinearMap.restrictScalars R ∘ₗ
            rid.toLinearMap.restrictScalars R) := by
      apply IsLocalizedModule.linearMap_ext m.primeCompl (fR m) (fE m)
      apply LinearMap.ext; intro r
      change (IsLocalizedModule.map m.primeCompl (fR m) (fE m)
          (Algebra.lsmul (A := R) R R L).toLinearMap) (fR m r) =
        E.symm (Algebra.lsmul (A := Rm) Rm Rm (Rm ⊗[R] L) (rid ((1 : Rm) ⊗ₜ[R] r)))
      rw [IsLocalizedModule.map_apply]
      apply E.injective
      rw [LinearEquiv.apply_symm_apply]
      ext l
      change E ((1 : Rm) ⊗ₜ[R] Algebra.lsmul (A := R) R R L r) ((1 : Rm) ⊗ₜ[R] l) =
        Algebra.lsmul (A := Rm) Rm Rm (Rm ⊗[R] L) (rid ((1 : Rm) ⊗ₜ[R] r)) ((1 : Rm) ⊗ₜ[R] l)
      rw [endBaseChange_tmul_apply, one_mul]
      change (1 : Rm) ⊗ₜ[R] (r • l) = (r • (1 : Rm)) • ((1 : Rm) ⊗ₜ[R] l)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
    exact congrArg DFunLike.coe hlin
  rw [hmap_eq]
  exact E.symm.bijective.comp (hlsmul_m_bij.comp rid.bijective)

private def lsmulRingEquiv {n : ℕ} (s : L →ₗ[R] (Fin n → R))
    (q : (Fin n → R) →ₗ[R] L) (hqs : q.comp s = LinearMap.id)
    (hbij : Function.Bijective (Algebra.lsmul (A := R) R R L).toLinearMap)
    (B : Type u) [CommRing B] [Algebra R B] :
    B ≃+* Module.End B (B ⊗[R] L) := by
  let eR : R ≃ₗ[R] Module.End R L :=
    LinearEquiv.ofBijective (Algebra.lsmul (A := R) R R L).toLinearMap hbij
  let compEquiv : B ≃ₗ[B] Module.End B (B ⊗[R] L) :=
    (AlgebraTensorModule.rid R B B).symm.trans
      ((AlgebraTensorModule.congr (LinearEquiv.refl B B) eR).trans (endBaseChange s q hqs B))
  have hcoe : ∀ b : B, compEquiv b = Algebra.lsmul (A := B) B B (B ⊗[R] L) b := by
    intro b
    ext l
    change endBaseChange s q hqs B (b ⊗ₜ[R] Algebra.lsmul (A := R) R R L 1) ((1 : B) ⊗ₜ[R] l) =
      b • ((1 : B) ⊗ₜ[R] l)
    rw [endBaseChange_tmul_apply, mul_one]
    change b ⊗ₜ[R] ((1 : R) • l) = b • ((1 : B) ⊗ₜ[R] l)
    rw [one_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact RingEquiv.ofBijective (Algebra.lsmul (A := B) B B (B ⊗[R] L)).toRingHom
    (by
      have hfun : (Algebra.lsmul (A := B) B B (B ⊗[R] L) : B → Module.End B (B ⊗[R] L)) =
          compEquiv :=
        funext fun b => (hcoe b).symm
      change Function.Bijective (Algebra.lsmul (A := B) B B (B ⊗[R] L))
      rw [hfun]
      exact compEquiv.bijective)

end DualBasis

/-! ### 6. Tensoring with `SqZero`, coproduct transport, and construction of `Θ_A : A ≃+* F(A)` -/

section Existence

private def tensorSqzEquiv (R : Type u) [CommRing R] (B : Type u) [CommRing B] [Algebra R B]
    (M : Type u) [AddCommGroup M] [Module R M] :
    (B ⊗[R] SqZero R M) ≃ₐ[B] SqZero B (B ⊗[R] M) := by
  let _ : Algebra R (SqZero B (B ⊗[R] M)) := Algebra.compHom (SqZero B (B ⊗[R] M)) (algebraMap R B)
  have _ : IsScalarTower R B (SqZero B (B ⊗[R] M)) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let g : SqZero R M →ₐ[R] SqZero B (B ⊗[R] M) :=
    { toFun := fun x => ⟨algebraMap R B x.fst, (1 : B) ⊗ₜ[R] x.snd⟩
      map_one' := SqZero.ext (map_one _) (by simp)
      map_mul' := fun x y => SqZero.ext (map_mul _ _ _) (by
        change (1 : B) ⊗ₜ[R] (x.fst • y.snd + y.fst • x.snd) =
          (algebraMap R B x.fst) • ((1 : B) ⊗ₜ[R] y.snd) +
            (algebraMap R B y.fst) • ((1 : B) ⊗ₜ[R] x.snd)
        rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
          algebraMap_smul, algebraMap_smul])
      map_zero' := SqZero.ext (map_zero _) (by simp)
      map_add' := fun x y => SqZero.ext (map_add _ _ _) (by
        change (1 : B) ⊗ₜ[R] (x.snd + y.snd) = (1 : B) ⊗ₜ[R] x.snd + (1 : B) ⊗ₜ[R] y.snd
        exact TensorProduct.tmul_add _ _ _)
      commutes' := fun r => SqZero.ext rfl (by change (1 : B) ⊗ₜ[R] (0 : M) = 0; simp) }
  let fwd : (B ⊗[R] SqZero R M) →ₐ[B] SqZero B (B ⊗[R] M) :=
    Algebra.TensorProduct.lift (Algebra.ofId B (SqZero B (B ⊗[R] M))) g (fun _ _ => Commute.all _ _)
  let inrLin : M →ₗ[R] SqZero R M :=
    { toFun := fun m => ⟨0, m⟩
      map_add' := fun m₁ m₂ => SqZero.ext (show (0 : R) = 0 + 0 by simp) rfl
      map_smul' := fun r m => SqZero.ext (show (0 : R) = r * 0 by simp) rfl }
  let inrB : (B ⊗[R] M) →ₗ[B] (B ⊗[R] SqZero R M) := inrLin.baseChange B
  have hinr_mul : ∀ t₁ t₂ : B ⊗[R] M, inrB t₁ * inrB t₂ = 0 := by
    intro t₁ t₂
    induction t₁ using TensorProduct.induction_on with
    | zero => simp
    | add x y ihx ihy => rw [map_add, add_mul, ihx, ihy, add_zero]
    | tmul b₁ m₁ =>
      induction t₂ using TensorProduct.induction_on with
      | zero => simp
      | add x y ihx ihy => rw [map_add, mul_add, ihx, ihy, add_zero]
      | tmul b₂ m₂ =>
        change (b₁ ⊗ₜ[R] (⟨0, m₁⟩ : SqZero R M)) * (b₂ ⊗ₜ[R] (⟨0, m₂⟩ : SqZero R M)) = 0
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        have h0 : (⟨0, m₁⟩ : SqZero R M) * ⟨0, m₂⟩ = 0 :=
          SqZero.ext (by simp) (by change (0 : R) • m₂ + (0 : R) • m₁ = 0; simp)
        rw [h0, TensorProduct.tmul_zero]
  have hinl_mul : ∀ (b : B) (t : B ⊗[R] M),
      (b ⊗ₜ[R] (1 : SqZero R M)) * inrB t = inrB (b • t) := by
    intro b t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y ihx ihy => rw [smul_add, map_add, map_add, mul_add, ihx, ihy]
    | tmul b' m =>
      change (b ⊗ₜ[R] (1 : SqZero R M)) * (b' ⊗ₜ[R] (⟨0, m⟩ : SqZero R M)) =
        inrB (b • (b' ⊗ₜ[R] m))
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
      rfl
  let bwd : SqZero B (B ⊗[R] M) →ₐ[B] (B ⊗[R] SqZero R M) :=
    { toFun := fun z => z.fst ⊗ₜ[R] (1 : SqZero R M) + inrB z.snd
      map_one' := by
        change (1 : B) ⊗ₜ[R] (1 : SqZero R M) + inrB 0 = 1
        rw [map_zero, add_zero]; rfl
      map_mul' := fun x y => by
        change (x.fst * y.fst) ⊗ₜ[R] (1 : SqZero R M) + inrB (x.fst • y.snd + y.fst • x.snd) =
          (x.fst ⊗ₜ[R] (1 : SqZero R M) + inrB x.snd) * (y.fst ⊗ₜ[R] (1 : SqZero R M) + inrB y.snd)
        rw [add_mul, mul_add, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          hinl_mul x.fst y.snd, mul_comm (inrB x.snd), hinl_mul y.fst x.snd,
          hinr_mul x.snd y.snd, map_add]
        abel
      map_zero' := by
        change (0 : B) ⊗ₜ[R] (1 : SqZero R M) + inrB 0 = 0
        rw [TensorProduct.zero_tmul, map_zero, add_zero]
      map_add' := fun x y => by
        change (x.fst + y.fst) ⊗ₜ[R] (1 : SqZero R M) + inrB (x.snd + y.snd) =
          (x.fst ⊗ₜ[R] (1 : SqZero R M) + inrB x.snd) + (y.fst ⊗ₜ[R] (1 : SqZero R M) + inrB y.snd)
        rw [TensorProduct.add_tmul, map_add]
        abel
      commutes' := fun b => by
        change b ⊗ₜ[R] (1 : SqZero R M) + inrB 0 = b ⊗ₜ[R] (1 : SqZero R M)
        rw [map_zero, add_zero] }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext; intro z
    change fwd (z.fst ⊗ₜ[R] (1 : SqZero R M) + inrB z.snd) = z
    rw [map_add]
    have h1 : fwd (z.fst ⊗ₜ[R] (1 : SqZero R M)) = ⟨z.fst, 0⟩ := by
      dsimp [fwd]
      rw [map_one, mul_one]
      rfl
    have h2 : ∀ t : B ⊗[R] M, fwd (inrB t) = ⟨0, t⟩ := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp; rfl
      | add x y ihx ihy =>
        rw [map_add, map_add, ihx, ihy]
        exact SqZero.ext (by simp) rfl
      | tmul b m =>
        change fwd (b ⊗ₜ[R] (⟨0, m⟩ : SqZero R M)) = ⟨0, b ⊗ₜ[R] m⟩
        dsimp [fwd]
        apply SqZero.ext
        · change b * algebraMap R B 0 = 0; simp
        · change b • ((1 : B) ⊗ₜ[R] m) + (algebraMap R B 0) • (0 : B ⊗[R] M) = b ⊗ₜ[R] m
          rw [smul_zero, add_zero, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, h2 z.snd]
    exact SqZero.ext (by simp) (by simp)
  · apply Algebra.TensorProduct.ext'
    intro b x
    change bwd (fwd (b ⊗ₜ[R] x)) = b ⊗ₜ[R] x
    have hf : fwd (b ⊗ₜ[R] x) = ⟨b * algebraMap R B x.fst, b ⊗ₜ[R] x.snd⟩ := by
      dsimp [fwd]
      apply SqZero.ext
      · rfl
      · change b • ((1 : B) ⊗ₜ[R] x.snd) + (algebraMap R B x.fst) • (0 : B ⊗[R] M) = b ⊗ₜ[R] x.snd
        rw [smul_zero, add_zero, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hf]
    change (b * algebraMap R B x.fst) ⊗ₜ[R] (1 : SqZero R M) + inrB (b ⊗ₜ[R] x.snd) = b ⊗ₜ[R] x
    have hfst : (b * algebraMap R B x.fst) ⊗ₜ[R] (1 : SqZero R M) = b ⊗ₜ[R] ⟨x.fst, 0⟩ := by
      rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
      congr 1
      exact SqZero.ext (by change x.fst * 1 = x.fst; simp) (by change x.fst • (0 : M) = 0; simp)
    rw [hfst]
    change b ⊗ₜ[R] (⟨x.fst, 0⟩ : SqZero R M) + b ⊗ₜ[R] (⟨0, x.snd⟩ : SqZero R M) = b ⊗ₜ[R] x
    rw [← TensorProduct.tmul_add]
    congr 1
    exact SqZero.ext (by simp) (by simp)

private abbrev tenObj {R : CommRingCat.{u}} (A D : Under R) : Under R :=
  Under.mk (CommRingCat.ofHom (algebraMap R (A.right ⊗[R] D.right)))

private def tenInl {R : CommRingCat.{u}} (A D : Under R) : A ⟶ tenObj A D :=
  Under.homMk (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A.right →+* A.right ⊗[R] D.right))
    (by
      ext r
      change (A.hom r) ⊗ₜ[R] (1 : D.right) = algebraMap R (A.right ⊗[R] D.right) r
      rfl)

private def tenInr {R : CommRingCat.{u}} (A D : Under R) : D ⟶ tenObj A D :=
  Under.homMk (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A.right) (B := D.right)).toRingHom)
    (by
      ext r
      change (1 : A.right) ⊗ₜ[R] (D.hom r) = algebraMap R (A.right ⊗[R] D.right) r
      exact (Algebra.TensorProduct.includeRight.commutes r))

private def tenLift {R : CommRingCat.{u}} {A D C : Under R} (f : A ⟶ C) (g : D ⟶ C) :
    tenObj A D ⟶ C :=
  Under.homMk
    (CommRingCat.ofHom
      (Algebra.TensorProduct.lift (CommRingCat.toAlgHom f) (CommRingCat.toAlgHom g)
        (fun _ _ => Commute.all _ _)).toRingHom)
    (by
      ext r
      exact (Algebra.TensorProduct.lift (CommRingCat.toAlgHom f) (CommRingCat.toAlgHom g)
        (fun _ _ => Commute.all _ _)).commutes r)

private lemma tenLift_inl {R : CommRingCat.{u}} {A D C : Under R} (f : A ⟶ C) (g : D ⟶ C) :
    tenInl A D ≫ tenLift f g = f := by
  ext a
  change Algebra.TensorProduct.lift (CommRingCat.toAlgHom f) (CommRingCat.toAlgHom g)
    (fun _ _ => Commute.all _ _) (a ⊗ₜ[R] (1 : D.right)) = f.right a
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

private lemma tenLift_inr {R : CommRingCat.{u}} {A D C : Under R} (f : A ⟶ C) (g : D ⟶ C) :
    tenInr A D ≫ tenLift f g = g := by
  ext d
  change Algebra.TensorProduct.lift (CommRingCat.toAlgHom f) (CommRingCat.toAlgHom g)
    (fun _ _ => Commute.all _ _) ((1 : A.right) ⊗ₜ[R] d) = g.right d
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

private lemma ten_hom_ext {R : CommRingCat.{u}} {A D C : Under R} {u v : tenObj A D ⟶ C}
    (h1 : tenInl A D ≫ u = tenInl A D ≫ v) (h2 : tenInr A D ≫ u = tenInr A D ≫ v) : u = v := by
  ext t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]
  | tmul a d =>
    have ha : u.right (a ⊗ₜ[R] (1 : D.right)) = v.right (a ⊗ₜ[R] (1 : D.right)) :=
      congrArg (fun k : A ⟶ C => k.right a) h1
    have hd : u.right ((1 : A.right) ⊗ₜ[R] d) = v.right ((1 : A.right) ⊗ₜ[R] d) :=
      congrArg (fun k : D ⟶ C => k.right d) h2
    have hmul : a ⊗ₜ[R] d = (a ⊗ₜ[R] (1 : D.right)) * ((1 : A.right) ⊗ₜ[R] d) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    change u.right (a ⊗ₜ[R] d) = v.right (a ⊗ₜ[R] d)
    rw [hmul, map_mul, map_mul, ha, hd]

private def tenMap {R : CommRingCat.{u}} {A A' D D' : Under R} (f : A ⟶ A') (g : D ⟶ D') :
    tenObj A D ⟶ tenObj A' D' :=
  tenLift (f ≫ tenInl A' D') (g ≫ tenInr A' D')

private lemma tenMap_inl {R : CommRingCat.{u}} {A A' D D' : Under R} (f : A ⟶ A') (g : D ⟶ D') :
    tenInl A D ≫ tenMap f g = f ≫ tenInl A' D' := tenLift_inl _ _

private lemma tenMap_inr {R : CommRingCat.{u}} {A A' D D' : Under R} (f : A ⟶ A') (g : D ⟶ D') :
    tenInr A D ≫ tenMap f g = g ≫ tenInr A' D' := tenLift_inr _ _

private lemma tenMap_tmul {R : CommRingCat.{u}} {A A' D D' : Under R} (f : A ⟶ A') (g : D ⟶ D')
    (a : A.right) (d : D.right) :
    (tenMap f g).right (a ⊗ₜ[R] d) = (f.right a) ⊗ₜ[R] (g.right d) := by
  have h1 := congrArg (fun k : A ⟶ tenObj A' D' => k.right a) (tenMap_inl f g)
  have h2 := congrArg (fun k : D ⟶ tenObj A' D' => k.right d) (tenMap_inr f g)
  have hmul : a ⊗ₜ[R] d = (a ⊗ₜ[R] (1 : D.right)) * ((1 : A.right) ⊗ₜ[R] d) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hmul, map_mul]
  have ha : (tenMap f g).right (a ⊗ₜ[R] (1 : D.right)) = (f.right a) ⊗ₜ[R] (1 : D'.right) := h1
  have hd : (tenMap f g).right ((1 : A.right) ⊗ₜ[R] d) = (1 : A'.right) ⊗ₜ[R] (g.right d) := h2
  rw [ha, hd, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private def tenMapIso {R : CommRingCat.{u}} {A A' D D' : Under R} (f : A ≅ A') (g : D ≅ D') :
    tenObj A D ≅ tenObj A' D' where
  hom := tenMap f.hom g.hom
  inv := tenMap f.inv g.inv
  hom_inv_id := by
    apply ten_hom_ext
    · rw [← Category.assoc, tenMap_inl, Category.assoc, tenMap_inl, ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, tenMap_inr, Category.assoc, tenMap_inr, ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp, Category.comp_id]
  inv_hom_id := by
    apply ten_hom_ext
    · rw [← Category.assoc, tenMap_inl, Category.assoc, tenMap_inl, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, tenMap_inr, Category.assoc, tenMap_inr, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp, Category.comp_id]

private def kappaIso {R : CommRingCat.{u}} (F : Under R ≌ Under R) (A D : Under R) :
    tenObj (F.functor.obj A) (F.functor.obj D) ≅ F.functor.obj (tenObj A D) := by
  let fwd : tenObj (F.functor.obj A) (F.functor.obj D) ⟶ F.functor.obj (tenObj A D) :=
    tenLift (F.functor.map (tenInl A D)) (F.functor.map (tenInr A D))
  let fromAD : tenObj A D ⟶ F.inverse.obj (tenObj (F.functor.obj A) (F.functor.obj D)) :=
    tenLift
      (F.unitIso.hom.app A ≫ F.inverse.map (tenInl (F.functor.obj A) (F.functor.obj D)))
      (F.unitIso.hom.app D ≫ F.inverse.map (tenInr (F.functor.obj A) (F.functor.obj D)))
  let bwd : F.functor.obj (tenObj A D) ⟶ tenObj (F.functor.obj A) (F.functor.obj D) :=
    F.functor.map fromAD ≫ F.counitIso.hom.app (tenObj (F.functor.obj A) (F.functor.obj D))
  have hbwd_inl : F.functor.map (tenInl A D) ≫ bwd = tenInl (F.functor.obj A) (F.functor.obj D) := by
    dsimp [bwd]
    rw [← Category.assoc, ← F.functor.map_comp, tenLift_inl, F.functor.map_comp, Category.assoc]
    have hnat : F.functor.map (F.inverse.map (tenInl (F.functor.obj A) (F.functor.obj D))) ≫
        F.counitIso.hom.app (tenObj (F.functor.obj A) (F.functor.obj D)) =
        F.counitIso.hom.app (F.functor.obj A) ≫ tenInl (F.functor.obj A) (F.functor.obj D) :=
      F.counitIso.hom.naturality (tenInl (F.functor.obj A) (F.functor.obj D))
    rw [hnat, ← Category.assoc, F.functor_unitIso_comp A, Category.id_comp]
  have hbwd_inr : F.functor.map (tenInr A D) ≫ bwd = tenInr (F.functor.obj A) (F.functor.obj D) := by
    dsimp [bwd]
    rw [← Category.assoc, ← F.functor.map_comp, tenLift_inr, F.functor.map_comp, Category.assoc]
    have hnat : F.functor.map (F.inverse.map (tenInr (F.functor.obj A) (F.functor.obj D))) ≫
        F.counitIso.hom.app (tenObj (F.functor.obj A) (F.functor.obj D)) =
        F.counitIso.hom.app (F.functor.obj D) ≫ tenInr (F.functor.obj A) (F.functor.obj D) :=
      F.counitIso.hom.naturality (tenInr (F.functor.obj A) (F.functor.obj D))
    rw [hnat, ← Category.assoc, F.functor_unitIso_comp D, Category.id_comp]
  refine ⟨fwd, bwd, ?_, ?_⟩
  · apply ten_hom_ext
    · rw [← Category.assoc, tenLift_inl, hbwd_inl, Category.comp_id]
    · rw [← Category.assoc, tenLift_inr, hbwd_inr, Category.comp_id]
  · apply F.inverse.map_injective
    rw [F.inverse.map_id]
    let X := tenObj A D
    have hcomp : F.unitIso.hom.app X ≫ F.inverse.map (bwd ≫ fwd) ≫ F.unitIso.inv.app X = 𝟙 X := by
      apply ten_hom_ext
      · have hnat1 : tenInl A D ≫ F.unitIso.hom.app X =
            F.unitIso.hom.app A ≫ F.inverse.map (F.functor.map (tenInl A D)) :=
          F.unitIso.hom.naturality (tenInl A D)
        have hnat2 : F.inverse.map (F.functor.map (tenInl A D)) ≫ F.unitIso.inv.app X =
            F.unitIso.inv.app A ≫ tenInl A D :=
          F.unitIso.inv.naturality (tenInl A D)
        rw [Category.comp_id, ← Category.assoc, hnat1, Category.assoc,
          ← Category.assoc (F.inverse.map _), ← F.inverse.map_comp, ← Category.assoc (F.functor.map _),
          hbwd_inl, tenLift_inl, hnat2, ← Category.assoc, Iso.hom_inv_id_app]
        simp
      · have hnat1 : tenInr A D ≫ F.unitIso.hom.app X =
            F.unitIso.hom.app D ≫ F.inverse.map (F.functor.map (tenInr A D)) :=
          F.unitIso.hom.naturality (tenInr A D)
        have hnat2 : F.inverse.map (F.functor.map (tenInr A D)) ≫ F.unitIso.inv.app X =
            F.unitIso.inv.app D ≫ tenInr A D :=
          F.unitIso.inv.naturality (tenInr A D)
        rw [Category.comp_id, ← Category.assoc, hnat1, Category.assoc,
          ← Category.assoc (F.inverse.map _), ← F.inverse.map_comp, ← Category.assoc (F.functor.map _),
          hbwd_inr, tenLift_inr, hnat2, ← Category.assoc, Iso.hom_inv_id_app]
        simp
    calc
      F.inverse.map (bwd ≫ fwd) =
          F.unitIso.inv.app X ≫ (F.unitIso.hom.app X ≫ F.inverse.map (bwd ≫ fwd) ≫
            F.unitIso.inv.app X) ≫ F.unitIso.hom.app X := by
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
        exact (Category.comp_id _).symm
      _ = F.unitIso.inv.app X ≫ 𝟙 X ≫ F.unitIso.hom.app X := by rw [hcomp]
      _ = 𝟙 (F.inverse.obj (F.functor.obj X)) := by simp

private abbrev augA {R : CommRingCat.{u}} (A : Under R) : tenObj A (sqzUnder R R) ⟶ A :=
  tenLift (𝟙 A) (sqzAug R R ≫ initHom A)

private abbrev augAL {R : CommRingCat.{u}} (F : Under R ≌ Under R) (A : Under R) :
    tenObj (F.functor.obj A) (sqzUnder R (PhiObj F R)) ⟶ F.functor.obj A :=
  tenLift (𝟙 (F.functor.obj A)) (sqzAug R (PhiObj F R) ≫ initHom (F.functor.obj A))

private def midIso {R : CommRingCat.{u}} (F : Under R ≌ Under R) (A : Under R) :
    tenObj (F.functor.obj A) (sqzUnder R (PhiObj F R)) ≅ F.functor.obj (tenObj A (sqzUnder R R)) :=
  tenMapIso (Iso.refl (F.functor.obj A)) (beckIso F R).symm ≪≫ kappaIso F A (sqzUnder R R)

private lemma midIso_inl {R : CommRingCat.{u}} (F : Under R ≌ Under R) (A : Under R) :
    tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R)) ≫ (midIso F A).hom =
      F.functor.map (tenInl A (sqzUnder R R)) := by
  dsimp [midIso, tenMapIso, tenMap, kappaIso]
  rw [← Category.assoc, tenLift_inl, Category.id_comp, tenLift_inl]

private lemma midIso_inr {R : CommRingCat.{u}} (F : Under R ≌ Under R) (A : Under R) :
    tenInr (F.functor.obj A) (sqzUnder R (PhiObj F R)) ≫ (midIso F A).hom =
      (beckIso F R).inv ≫ F.functor.map (tenInr A (sqzUnder R R)) := by
  dsimp [midIso, tenMapIso, tenMap, kappaIso]
  rw [← Category.assoc, tenLift_inr, Category.assoc, tenLift_inr]

private lemma midIso_aug {R : CommRingCat.{u}} (F : Under R ≌ Under R) (A : Under R) :
    (midIso F A).hom ≫ F.functor.map (augA A) = augAL F A := by
  apply ten_hom_ext
  · rw [← Category.assoc, midIso_inl, ← F.functor.map_comp]
    have h1 : tenInl A (sqzUnder R R) ≫ augA A = 𝟙 A := tenLift_inl _ _
    rw [h1, F.functor.map_id]
    exact (tenLift_inl _ _).symm
  · rw [← Category.assoc, midIso_inr, Category.assoc, ← F.functor.map_comp]
    have h1 : tenInr A (sqzUnder R R) ≫ augA A = sqzAug R R ≫ initHom A := tenLift_inr _ _
    rw [h1, F.functor.map_comp]
    have hinit : F.functor.map (initHom A) = (alphaIso F).inv ≫ initHom (F.functor.obj A) := by
      have := init_hom_ext ((alphaIso F).hom ≫ F.functor.map (initHom A)) (initHom (F.functor.obj A))
      rw [← this, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [hinit, ← Category.assoc (F.functor.map (sqzAug R R))]
    change (beckIso F R).inv ≫ phiAug F R ≫ initHom (F.functor.obj A) =
      tenInr (F.functor.obj A) (sqzUnder R (PhiObj F R)) ≫
        tenLift (𝟙 (F.functor.obj A)) (sqzAug R (PhiObj F R) ≫ initHom (F.functor.obj A))
    rw [tenLift_inr, ← Category.assoc]
    have hbeck : (beckIso F R).inv ≫ phiAug F R = sqzAug R (PhiObj F R) :=
      (cancel_epi (beckIso F R).hom).mp (by
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, beckIso_hom_aug])
    rw [hbeck]

private lemma midIso_natural {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    {A B : Under R} (φ : A ⟶ B) :
    tenMap (F.functor.map φ) (𝟙 (sqzUnder R (PhiObj F R))) ≫ (midIso F B).hom =
      (midIso F A).hom ≫ F.functor.map (tenMap φ (𝟙 (sqzUnder R R))) := by
  apply ten_hom_ext
  · rw [← Category.assoc, tenMap_inl, Category.assoc, midIso_inl,
      ← Category.assoc, midIso_inl, ← F.functor.map_comp, ← F.functor.map_comp, tenMap_inl]
  · rw [← Category.assoc, tenMap_inr, Category.id_comp, midIso_inr,
      ← Category.assoc, midIso_inr, Category.assoc, ← F.functor.map_comp, tenMap_inr,
      Category.id_comp]

private def tenSqzEquiv {R : CommRingCat.{u}} (B : Under R) (M : Type u)
    [AddCommGroup M] [Module R M] :
    (B.right ⊗[R] (sqzUnder R M).right) ≃ₐ[B.right] SqZero B.right (B.right ⊗[R] M) := by
  let e1 : (sqzUnder R M).right ≃ₐ[R] SqZero R M :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let e2 : (B.right ⊗[R] (sqzUnder R M).right) ≃ₐ[B.right] (B.right ⊗[R] SqZero R M) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl (R := B.right) (A₁ := B.right)) e1
  exact e2.trans (tensorSqzEquiv R B.right M)

private lemma tenSqzEquiv_tmul {R : CommRingCat.{u}} (B : Under R) (M : Type u)
    [AddCommGroup M] [Module R M] (b : B.right) (x : (sqzUnder R M).right) :
    tenSqzEquiv B M (b ⊗ₜ[R] x) = ⟨b * B.hom x.fst, b ⊗ₜ[R] x.snd⟩ := by
  change tensorSqzEquiv R B.right M (b ⊗ₜ[R] (x : SqZero R M)) = ⟨b * B.hom x.fst, b ⊗ₜ[R] x.snd⟩
  dsimp [tensorSqzEquiv]
  apply SqZero.ext
  · rfl
  · change b • ((1 : B.right) ⊗ₜ[R] x.snd) + (B.hom x.fst) • (0 : B.right ⊗[R] M) = b ⊗ₜ[R] x.snd
    rw [smul_zero, add_zero, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private lemma tenSqzEquiv_symm_inl {R : CommRingCat.{u}} (B : Under R) (M : Type u)
    [AddCommGroup M] [Module R M] (b : B.right) :
    (tenSqzEquiv B M).symm ⟨b, 0⟩ = (tenInl B (sqzUnder R M)).right b :=
  (tenSqzEquiv B M).symm.commutes b

private def sqzInr (R : CommRingCat.{u}) {M : Type u} [AddCommGroup M] [Module R M] (m : M) :
    (sqzUnder R M).right :=
  (⟨0, m⟩ : SqZero R M)

private lemma tenSqzEquiv_symm_inr {R : CommRingCat.{u}} (B : Under R) (M : Type u)
    [AddCommGroup M] [Module R M] (b : B.right) (m : M) :
    (tenSqzEquiv B M).symm ⟨0, b ⊗ₜ[R] m⟩ = b ⊗ₜ[R] sqzInr R m := by
  apply (tenSqzEquiv B M).injective
  rw [AlgEquiv.apply_symm_apply, tenSqzEquiv_tmul]
  apply SqZero.ext
  · change (0 : B.right) = b * B.hom 0; simp
  · rfl

private lemma aug_eq_tenSqzEquiv_fst {R : CommRingCat.{u}} (B : Under R) (M : Type u)
    [AddCommGroup M] [Module R M] (t : (tenObj B (sqzUnder R M)).right) :
    (tenLift (𝟙 B) (sqzAug R M ≫ initHom B)).right t = (tenSqzEquiv B M t).fst := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; rfl
  | add x y ihx ihy => rw [map_add, map_add, SqZero.fst_add, ihx, ihy]
  | tmul b x =>
    rw [tenSqzEquiv_tmul]
    change Algebra.TensorProduct.lift (CommRingCat.toAlgHom (𝟙 B))
        (CommRingCat.toAlgHom (sqzAug R M ≫ initHom B)) (fun _ _ => Commute.all _ _) (b ⊗ₜ[R] x) =
      b * B.hom x.fst
    rw [Algebra.TensorProduct.lift_tmul]
    rfl

private lemma augA_inl {R : CommRingCat.{u}} (A : Under R) :
    tenInl A (sqzUnder R R) ≫ augA A = 𝟙 A :=
  tenLift_inl _ _

private def scaleA {R : CommRingCat.{u}} (A : Under R) (a : A.right) :
    tenObj A (sqzUnder R R) ⟶ tenObj A (sqzUnder R R) :=
  let e := tenSqzEquiv A R
  let m : SqZero A.right (A.right ⊗[R] R) →ₐ[A.right] SqZero A.right (A.right ⊗[R] R) :=
    SqZero.mapAlgHom (Algebra.lsmul (A := A.right) A.right A.right (A.right ⊗[R] R) a)
  let h : (A.right ⊗[R] (sqzUnder R R).right) →ₐ[A.right] (A.right ⊗[R] (sqzUnder R R).right) :=
    e.symm.toAlgHom.comp (m.comp e.toAlgHom)
  Under.homMk (CommRingCat.ofHom h.toRingHom) (by
    ext r
    exact h.commutes (A.hom r))

private lemma scaleA_inl {R : CommRingCat.{u}} (A : Under R) (a : A.right) :
    tenInl A (sqzUnder R R) ≫ scaleA A a = tenInl A (sqzUnder R R) := by
  ext x
  let e := tenSqzEquiv A R
  let m : SqZero A.right (A.right ⊗[R] R) →ₐ[A.right] SqZero A.right (A.right ⊗[R] R) :=
    SqZero.mapAlgHom (Algebra.lsmul (A := A.right) A.right A.right (A.right ⊗[R] R) a)
  exact (e.symm.toAlgHom.comp (m.comp e.toAlgHom)).commutes x

private lemma scaleA_apply {R : CommRingCat.{u}} (A : Under R) (a : A.right)
    (t : A.right ⊗[R] (sqzUnder R R).right) :
    tenSqzEquiv A R ((scaleA A a).right t) = ⟨(tenSqzEquiv A R t).fst, a • (tenSqzEquiv A R t).snd⟩ := by
  change tenSqzEquiv A R ((tenSqzEquiv A R).symm ⟨(tenSqzEquiv A R t).fst, a • (tenSqzEquiv A R t).snd⟩) = _
  rw [AlgEquiv.apply_symm_apply]

private lemma scaleA_aug {R : CommRingCat.{u}} (A : Under R) (a : A.right) :
    scaleA A a ≫ augA A = augA A := by
  ext t
  change (augA A).right ((scaleA A a).right t) = (augA A).right t
  rw [aug_eq_tenSqzEquiv_fst, aug_eq_tenSqzEquiv_fst, scaleA_apply]

private lemma scaleA_one {R : CommRingCat.{u}} (A : Under R) :
    scaleA A (1 : A.right) = 𝟙 (tenObj A (sqzUnder R R)) := by
  ext t
  change (tenSqzEquiv A R).symm
    (SqZero.mapAlgHom (Algebra.lsmul (A := A.right) A.right A.right (A.right ⊗[R] R) 1)
      (tenSqzEquiv A R t)) = t
  have hm : SqZero.mapAlgHom (Algebra.lsmul (A := A.right) A.right A.right (A.right ⊗[R] R) 1) =
      AlgHom.id A.right _ := by
    apply AlgHom.ext; intro z
    exact SqZero.ext rfl (one_smul _ _)
  rw [hm]
  exact (tenSqzEquiv A R).symm_apply_apply t

private lemma scaleA_mul {R : CommRingCat.{u}} (A : Under R) (a b : A.right) :
    scaleA A (a * b) = scaleA A b ≫ scaleA A a := by
  ext t
  change (tenSqzEquiv A R).symm
    (SqZero.mapAlgHom (Algebra.lsmul (A := A.right) A.right A.right (A.right ⊗[R] R) (a * b))
      (tenSqzEquiv A R t)) =
    (tenSqzEquiv A R).symm
      (SqZero.mapAlgHom (Algebra.lsmul (A := A.right) A.right A.right (A.right ⊗[R] R) a)
        (tenSqzEquiv A R ((tenSqzEquiv A R).symm
          (SqZero.mapAlgHom (Algebra.lsmul (A := A.right) A.right A.right (A.right ⊗[R] R) b)
            (tenSqzEquiv A R t)))))
  rw [AlgEquiv.apply_symm_apply]
  congr 1
  exact SqZero.ext rfl (mul_smul a b _)

private lemma scaleA_natural {R : CommRingCat.{u}} {A B : Under R} (φ : A ⟶ B) (a : A.right) :
    scaleA A a ≫ tenMap φ (𝟙 (sqzUnder R R)) =
      tenMap φ (𝟙 (sqzUnder R R)) ≫ scaleA B (φ.right a) := by
  apply ten_hom_ext
  · rw [← Category.assoc, scaleA_inl, ← Category.assoc, tenMap_inl, Category.assoc, scaleA_inl]
  · ext x
    have hscale : ∀ (C : Under R) (c : C.right) (z : (sqzUnder R R).right),
        (scaleA C c).right ((1 : C.right) ⊗ₜ[R] z) =
          (C.hom z.fst) ⊗ₜ[R] (1 : (sqzUnder R R).right) + c ⊗ₜ[R] sqzInr R z.snd := by
      intro C c z
      apply (tenSqzEquiv C R).injective
      rw [scaleA_apply, map_add, tenSqzEquiv_tmul, tenSqzEquiv_tmul, tenSqzEquiv_tmul]
      apply SqZero.ext
      · change 1 * C.hom z.fst = C.hom z.fst * C.hom 1 + c * C.hom 0
        rw [one_mul, map_one, mul_one, map_zero, mul_zero, add_zero]
      · change c • ((1 : C.right) ⊗ₜ[R] z.snd) =
          (C.hom z.fst) ⊗ₜ[R] (0 : R) + c ⊗ₜ[R] z.snd
        rw [TensorProduct.tmul_zero, zero_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change (tenMap φ (𝟙 (sqzUnder R R))).right ((scaleA A a).right ((1 : A.right) ⊗ₜ[R] x)) =
      (scaleA B (φ.right a)).right ((tenMap φ (𝟙 (sqzUnder R R))).right ((1 : A.right) ⊗ₜ[R] x))
    rw [hscale A a x, map_add, tenMap_tmul, tenMap_tmul, tenMap_tmul, map_one, map_one]
    change (φ.right (A.hom x.fst)) ⊗ₜ[R] (1 : (sqzUnder R R).right) + (φ.right a) ⊗ₜ[R] sqzInr R x.snd =
      (scaleA B (φ.right a)).right ((1 : B.right) ⊗ₜ[R] x)
    rw [hscale B (φ.right a) x]
    have hw : φ.right (A.hom x.fst) = B.hom x.fst :=
      congrArg (fun k : R ⟶ B.right => k x.fst) φ.w
    rw [hw]

private def addA {R : CommRingCat.{u}} (A : Under R) :
    eqSubalgOverObj (augA A) ⟶ tenObj A (sqzUnder R R) := by
  let e := tenSqzEquiv A R
  refine Under.homMk
    (CommRingCat.ofHom
      { toFun := fun q => e.symm ⟨(e q.1.1).fst, (e q.1.1).snd + (e q.1.2).snd⟩
        map_one' := by
          have h1 : (⟨(e 1).fst, (e 1).snd + (e 1).snd⟩ : SqZero A.right (A.right ⊗[R] R)) = 1 := by
            rw [map_one]
            exact SqZero.ext rfl (by change (0 : A.right ⊗[R] R) + 0 = 0; simp)
          change e.symm ⟨(e 1).fst, (e 1).snd + (e 1).snd⟩ = 1
          rw [h1, map_one]
        map_mul' := fun x y => by
          have hx : (e x.1.1).fst = (e x.1.2).fst := by
            rw [← aug_eq_tenSqzEquiv_fst, ← aug_eq_tenSqzEquiv_fst]; exact x.2
          have hy : (e y.1.1).fst = (e y.1.2).fst := by
            rw [← aug_eq_tenSqzEquiv_fst, ← aug_eq_tenSqzEquiv_fst]; exact y.2
          rw [← map_mul e.symm]
          congr 1
          apply SqZero.ext
          · simp [map_mul]
          · simp only [Subalgebra.coe_mul, Prod.fst_mul, Prod.snd_mul, map_mul, SqZero.snd_mul]
            rw [← hx, ← hy, smul_add, smul_add]
            abel
        map_zero' := by
          have h0 : (⟨(e 0).fst, (e 0).snd + (e 0).snd⟩ : SqZero A.right (A.right ⊗[R] R)) = 0 := by
            rw [map_zero]
            exact SqZero.ext rfl (by change (0 : A.right ⊗[R] R) + 0 = 0; simp)
          change e.symm ⟨(e 0).fst, (e 0).snd + (e 0).snd⟩ = 0
          rw [h0, map_zero]
        map_add' := fun x y => by
          rw [← map_add e.symm]
          congr 1
          apply SqZero.ext
          · simp [map_add]
          · simp only [Subalgebra.coe_add, Prod.fst_add, Prod.snd_add, map_add, SqZero.snd_add]
            abel })
    (by
      ext r
      have hr : e (algebraMap R (A.right ⊗[R] (sqzUnder R R).right) r) = ⟨A.hom r, 0⟩ := by
        change e ((A.hom r) ⊗ₜ[R] (1 : (sqzUnder R R).right)) = ⟨A.hom r, 0⟩
        exact e.commutes (A.hom r)
      change e.symm ⟨(e (algebraMap R (A.right ⊗[R] (sqzUnder R R).right) r)).fst,
          (e (algebraMap R (A.right ⊗[R] (sqzUnder R R).right) r)).snd +
            (e (algebraMap R (A.right ⊗[R] (sqzUnder R R).right) r)).snd⟩ =
        algebraMap R (A.right ⊗[R] (sqzUnder R R).right) r
      have hz : (⟨(e (algebraMap R (A.right ⊗[R] (sqzUnder R R).right) r)).fst,
          (e (algebraMap R (A.right ⊗[R] (sqzUnder R R).right) r)).snd +
            (e (algebraMap R (A.right ⊗[R] (sqzUnder R R).right) r)).snd⟩ :
          SqZero A.right (A.right ⊗[R] R)) = e (algebraMap R (A.right ⊗[R] (sqzUnder R R).right) r) := by
        rw [hr]
        exact SqZero.ext rfl (by change (0 : A.right ⊗[R] R) + 0 = 0; simp)
      rw [hz, e.symm_apply_apply])

private lemma addA_scale {R : CommRingCat.{u}} (A : Under R) (a b : A.right) :
    eqSubalgOverLift (augA A) (scaleA A a) (scaleA A b)
      (by rw [scaleA_aug, scaleA_aug]) ≫ addA A = scaleA A (a + b) := by
  ext t
  let e := tenSqzEquiv A R
  change e.symm ⟨(e ((scaleA A a).right t)).fst,
      (e ((scaleA A a).right t)).snd + (e ((scaleA A b).right t)).snd⟩ =
    e.symm ⟨(e t).fst, (a + b) • (e t).snd⟩
  rw [scaleA_apply, scaleA_apply]
  congr 1
  exact SqZero.ext rfl (add_smul a b _).symm

private lemma addA_left_unit {R : CommRingCat.{u}} (A : Under R) :
    eqSubalgOverLift (augA A) (augA A ≫ tenInl A (sqzUnder R R)) (𝟙 (tenObj A (sqzUnder R R)))
      (by rw [Category.assoc, augA_inl, Category.comp_id, Category.id_comp]) ≫ addA A =
      𝟙 (tenObj A (sqzUnder R R)) := by
  ext t
  let e := tenSqzEquiv A R
  have h1 : e ((tenInl A (sqzUnder R R)).right ((augA A).right t)) = ⟨(e t).fst, 0⟩ := by
    rw [aug_eq_tenSqzEquiv_fst]
    exact e.commutes (e t).fst
  change e.symm ⟨(e ((tenInl A (sqzUnder R R)).right ((augA A).right t))).fst,
      (e ((tenInl A (sqzUnder R R)).right ((augA A).right t))).snd + (e t).snd⟩ = t
  rw [h1]
  have hz : (⟨(e t).fst, (0 : A.right ⊗[R] R) + (e t).snd⟩ : SqZero A.right (A.right ⊗[R] R)) = e t :=
    SqZero.ext rfl (zero_add _)
  rw [hz, e.symm_apply_apply]

private lemma addA_right_unit {R : CommRingCat.{u}} (A : Under R) :
    eqSubalgOverLift (augA A) (𝟙 (tenObj A (sqzUnder R R))) (augA A ≫ tenInl A (sqzUnder R R))
      (by rw [Category.assoc, augA_inl, Category.comp_id, Category.id_comp]) ≫ addA A =
      𝟙 (tenObj A (sqzUnder R R)) := by
  ext t
  let e := tenSqzEquiv A R
  have h1 : e ((tenInl A (sqzUnder R R)).right ((augA A).right t)) = ⟨(e t).fst, 0⟩ := by
    rw [aug_eq_tenSqzEquiv_fst]
    exact e.commutes (e t).fst
  change e.symm ⟨(e t).fst,
      (e t).snd + (e ((tenInl A (sqzUnder R R)).right ((augA A).right t))).snd⟩ = t
  rw [h1]
  have hz : (⟨(e t).fst, (e t).snd + (0 : A.right ⊗[R] R)⟩ : SqZero A.right (A.right ⊗[R] R)) = e t :=
    SqZero.ext rfl (add_zero _)
  rw [hz, e.symm_apply_apply]

private def conjEnd {R : CommRingCat.{u}} (F : Under R ≌ Under R) (A : Under R)
    (h : tenObj A (sqzUnder R R) ⟶ tenObj A (sqzUnder R R))
    (hinl : tenInl A (sqzUnder R R) ≫ h = tenInl A (sqzUnder R R))
    (_haug : h ≫ augA A = augA A) :
    Module.End (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R) := by
  let e := tenSqzEquiv (F.functor.obj A) (PhiObj F R)
  let k : tenObj (F.functor.obj A) (sqzUnder R (PhiObj F R)) ⟶
      tenObj (F.functor.obj A) (sqzUnder R (PhiObj F R)) :=
    (midIso F A).hom ≫ F.functor.map h ≫ (midIso F A).inv
  have hkinl : tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R)) ≫ k =
      tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R)) := by
    dsimp [k]
    rw [← Category.assoc, midIso_inl, ← Category.assoc, ← F.functor.map_comp, hinl,
      ← midIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let psi : SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R) →+*
      SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R) :=
    e.toRingHom.comp (k.right.hom.comp e.symm.toRingHom)
  have hpsi_inl : ∀ x : (F.functor.obj A).right, psi ⟨x, 0⟩ = ⟨x, 0⟩ := by
    intro x
    change e (k.right (e.symm ⟨x, 0⟩)) = ⟨x, 0⟩
    have h1 : e.symm ⟨x, 0⟩ = (tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R))).right x :=
      tenSqzEquiv_symm_inl _ _ x
    have h2 : k.right ((tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R))).right x) =
        (tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R))).right x :=
      congrArg (fun u : F.functor.obj A ⟶ tenObj (F.functor.obj A) (sqzUnder R (PhiObj F R)) =>
        u.right x) hkinl
    rw [h1, h2]
    exact e.commutes x
  exact
    { toFun := fun t => (psi ⟨0, t⟩).snd
      map_add' := fun t₁ t₂ => by
        have hsum : (⟨0, t₁ + t₂⟩ : SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R)) =
            ⟨0, t₁⟩ + ⟨0, t₂⟩ :=
          SqZero.ext (show (0 : (F.functor.obj A).right) = 0 + 0 by simp) rfl
        rw [hsum, map_add]; rfl
      map_smul' := fun x t => by
        have hmul : (⟨0, x • t⟩ : SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R)) =
            ⟨x, 0⟩ * ⟨0, t⟩ :=
          SqZero.ext (show (0 : (F.functor.obj A).right) = x * 0 by simp) (by
            change x • t = x • t + (0 : (F.functor.obj A).right) • (0 : (F.functor.obj A).right ⊗[R] PhiObj F R)
            simp)
        rw [hmul, map_mul, hpsi_inl x]
        change x • (psi ⟨0, t⟩).snd + (psi ⟨0, t⟩).fst • (0 : (F.functor.obj A).right ⊗[R] PhiObj F R) =
          x • (psi ⟨0, t⟩).snd
        simp }

private lemma conjEnd_eq_of_eq {R : CommRingCat.{u}} (F : Under R ≌ Under R) (A : Under R)
    {h₁ h₂ : tenObj A (sqzUnder R R) ⟶ tenObj A (sqzUnder R R)} (heq : h₁ = h₂)
    (hinl₁ : tenInl A (sqzUnder R R) ≫ h₁ = tenInl A (sqzUnder R R))
    (haug₁ : h₁ ≫ augA A = augA A)
    (hinl₂ : tenInl A (sqzUnder R R) ≫ h₂ = tenInl A (sqzUnder R R))
    (haug₂ : h₂ ≫ augA A = augA A) :
    conjEnd F A h₁ hinl₁ haug₁ = conjEnd F A h₂ hinl₂ haug₂ := by
  subst heq; rfl

private lemma conjEnd_psi_eq {R : CommRingCat.{u}} (F : Under R ≌ Under R) (A : Under R)
    (h : tenObj A (sqzUnder R R) ⟶ tenObj A (sqzUnder R R))
    (hinl : tenInl A (sqzUnder R R) ≫ h = tenInl A (sqzUnder R R))
    (haug : h ≫ augA A = augA A)
    (z : SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R)) :
    tenSqzEquiv (F.functor.obj A) (PhiObj F R)
      (((midIso F A).hom ≫ F.functor.map h ≫ (midIso F A).inv).right
        ((tenSqzEquiv (F.functor.obj A) (PhiObj F R)).symm z)) =
      ⟨z.fst, conjEnd F A h hinl haug z.snd⟩ := by
  let e := tenSqzEquiv (F.functor.obj A) (PhiObj F R)
  let k := (midIso F A).hom ≫ F.functor.map h ≫ (midIso F A).inv
  have hkinl : tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R)) ≫ k =
      tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R)) := by
    dsimp [k]
    rw [← Category.assoc, midIso_inl, ← Category.assoc, ← F.functor.map_comp, hinl,
      ← midIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hkaug : k ≫ augAL F A = augAL F A := by
    dsimp [k]
    rw [Category.assoc, Category.assoc, ← midIso_aug F A, ← Category.assoc (midIso F A).inv,
      Iso.inv_hom_id, Category.id_comp, ← F.functor.map_comp, haug, midIso_aug F A]
  have hz : z = ⟨z.fst, 0⟩ + ⟨0, z.snd⟩ := SqZero.ext (by simp) (by simp)
  have h1 : e (k.right (e.symm ⟨z.fst, 0⟩)) = ⟨z.fst, 0⟩ := by
    have h1' : e.symm ⟨z.fst, 0⟩ = (tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R))).right z.fst :=
      tenSqzEquiv_symm_inl _ _ z.fst
    have h2' : k.right ((tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R))).right z.fst) =
        (tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R))).right z.fst :=
      congrArg (fun u : F.functor.obj A ⟶ tenObj (F.functor.obj A) (sqzUnder R (PhiObj F R)) =>
        u.right z.fst) hkinl
    rw [h1', h2']
    exact e.commutes z.fst
  have h2_fst : (e (k.right (e.symm ⟨0, z.snd⟩))).fst = 0 := by
    rw [← aug_eq_tenSqzEquiv_fst]
    have hpt := congrArg (fun u : tenObj (F.functor.obj A) (sqzUnder R (PhiObj F R)) ⟶ F.functor.obj A =>
      u.right (e.symm ⟨0, z.snd⟩)) hkaug
    change (augAL F A).right (k.right (e.symm ⟨0, z.snd⟩)) = (augAL F A).right (e.symm ⟨0, z.snd⟩) at hpt
    rw [hpt, aug_eq_tenSqzEquiv_fst, e.apply_symm_apply]
  change e (k.right (e.symm z)) = ⟨z.fst, (e (k.right (e.symm ⟨0, z.snd⟩))).snd⟩
  conv_lhs => rw [hz]
  rw [map_add, map_add, map_add, h1]
  apply SqZero.ext
  · change z.fst + (e (k.right (e.symm ⟨0, z.snd⟩))).fst = z.fst
    rw [h2_fst, add_zero]
  · change (0 : (F.functor.obj A).right ⊗[R] PhiObj F R) + (e (k.right (e.symm ⟨0, z.snd⟩))).snd =
      (e (k.right (e.symm ⟨0, z.snd⟩))).snd
    rw [zero_add]

private lemma conjEnd_id {R : CommRingCat.{u}} (F : Under R ≌ Under R) (A : Under R) :
    conjEnd F A (𝟙 (tenObj A (sqzUnder R R))) (Category.comp_id _) (Category.id_comp _) = 1 := by
  apply LinearMap.ext; intro t
  change (tenSqzEquiv (F.functor.obj A) (PhiObj F R)
    (((midIso F A).hom ≫ F.functor.map (𝟙 _) ≫ (midIso F A).inv).right
      ((tenSqzEquiv (F.functor.obj A) (PhiObj F R)).symm ⟨0, t⟩))).snd = t
  rw [F.functor.map_id, Category.id_comp, Iso.hom_inv_id]
  change (tenSqzEquiv (F.functor.obj A) (PhiObj F R)
    ((tenSqzEquiv (F.functor.obj A) (PhiObj F R)).symm ⟨0, t⟩)).snd = t
  rw [AlgEquiv.apply_symm_apply]

private lemma conjEnd_comp {R : CommRingCat.{u}} (F : Under R ≌ Under R) (A : Under R)
    (h₁ h₂ : tenObj A (sqzUnder R R) ⟶ tenObj A (sqzUnder R R))
    (hinl₁ : tenInl A (sqzUnder R R) ≫ h₁ = tenInl A (sqzUnder R R))
    (haug₁ : h₁ ≫ augA A = augA A)
    (hinl₂ : tenInl A (sqzUnder R R) ≫ h₂ = tenInl A (sqzUnder R R))
    (haug₂ : h₂ ≫ augA A = augA A) :
    conjEnd F A (h₂ ≫ h₁)
      (by rw [← Category.assoc, hinl₂, hinl₁])
      (by rw [Category.assoc, haug₁, haug₂]) =
      conjEnd F A h₁ hinl₁ haug₁ * conjEnd F A h₂ hinl₂ haug₂ := by
  apply LinearMap.ext; intro t
  let e := tenSqzEquiv (F.functor.obj A) (PhiObj F R)
  have hcomp : (midIso F A).hom ≫ F.functor.map (h₂ ≫ h₁) ≫ (midIso F A).inv =
      ((midIso F A).hom ≫ F.functor.map h₂ ≫ (midIso F A).inv) ≫
        ((midIso F A).hom ≫ F.functor.map h₁ ≫ (midIso F A).inv) := by
    rw [F.functor.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change (e (((midIso F A).hom ≫ F.functor.map (h₂ ≫ h₁) ≫ (midIso F A).inv).right
      (e.symm ⟨0, t⟩))).snd =
    conjEnd F A h₁ hinl₁ haug₁ (conjEnd F A h₂ hinl₂ haug₂ t)
  rw [hcomp]
  change (e (((midIso F A).hom ≫ F.functor.map h₁ ≫ (midIso F A).inv).right
      (((midIso F A).hom ≫ F.functor.map h₂ ≫ (midIso F A).inv).right (e.symm ⟨0, t⟩)))).snd = _
  have h2 := conjEnd_psi_eq F A h₂ hinl₂ haug₂ ⟨0, t⟩
  have h2' : ((midIso F A).hom ≫ F.functor.map h₂ ≫ (midIso F A).inv).right (e.symm ⟨0, t⟩) =
      e.symm ⟨0, conjEnd F A h₂ hinl₂ haug₂ t⟩ := by
    apply e.injective; rw [e.apply_symm_apply]; exact h2
  rw [h2']
  have h1 := conjEnd_psi_eq F A h₁ hinl₁ haug₁ ⟨0, conjEnd F A h₂ hinl₂ haug₂ t⟩
  rw [h1]

private lemma pbTransportIso_lift {R : CommRingCat.{u}} (F : Under R ≌ Under R)
    {A E T : Under R} (p : E ⟶ A) (f₁ f₂ : T ⟶ E) (hf : f₁ ≫ p = f₂ ≫ p) :
    eqSubalgOverLift (F.functor.map p) (F.functor.map f₁) (F.functor.map f₂)
      (by rw [← F.functor.map_comp, ← F.functor.map_comp, hf]) ≫ (pbTransportIso F p).hom =
      F.functor.map (eqSubalgOverLift p f₁ f₂ hf) := by
  rw [← cancel_mono (pbTransportIso F p).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply eqSubalgOver_hom_ext (F.functor.map p)
  · rw [Category.assoc, eqSubalgOverLift_fst]
    have hinv_fst : (pbTransportIso F p).inv ≫ eqSubalgOverFst (F.functor.map p) =
        F.functor.map (eqSubalgOverFst p) := by
      rw [← pbTransportIso_hom_fst, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [hinv_fst, ← F.functor.map_comp, eqSubalgOverLift_fst]
  · rw [Category.assoc, eqSubalgOverLift_snd]
    have hinv_snd : (pbTransportIso F p).inv ≫ eqSubalgOverSnd (F.functor.map p) =
        F.functor.map (eqSubalgOverSnd p) := by
      rw [← pbTransportIso_hom_snd, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [hinv_snd, ← F.functor.map_comp, eqSubalgOverLift_snd]

private def pbBridgeHom {R : CommRingCat.{u}} (F : Under R ≌ Under R) (A : Under R) :
    eqSubalg (sqzAug (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R)) →+*
      eqSubalgOver (F.functor.map (augA A)) := by
  let e := tenSqzEquiv (F.functor.obj A) (PhiObj F R)
  exact
    { toFun := fun q => ⟨((midIso F A).hom.right (e.symm q.1.1),
          (midIso F A).hom.right (e.symm q.1.2)), by
        have h1 := congrArg (fun u : tenObj (F.functor.obj A) (sqzUnder R (PhiObj F R)) ⟶ F.functor.obj A =>
          u.right (e.symm q.1.1)) (midIso_aug F A)
        have h2 := congrArg (fun u : tenObj (F.functor.obj A) (sqzUnder R (PhiObj F R)) ⟶ F.functor.obj A =>
          u.right (e.symm q.1.2)) (midIso_aug F A)
        have hq : q.1.1.fst = q.1.2.fst := q.2
        change (F.functor.map (augA A)).right ((midIso F A).hom.right (e.symm q.1.1)) =
          (F.functor.map (augA A)).right ((midIso F A).hom.right (e.symm q.1.2))
        have he1 : (augAL F A).right (e.symm q.1.1) = q.1.1.fst := by
          rw [aug_eq_tenSqzEquiv_fst, e.apply_symm_apply]
        have he2 : (augAL F A).right (e.symm q.1.2) = q.1.2.fst := by
          rw [aug_eq_tenSqzEquiv_fst, e.apply_symm_apply]
        exact h1.trans (he1.trans (hq.trans (he2.symm.trans h2.symm)))⟩
      map_one' := by apply Subtype.ext; apply Prod.ext <;> simp
      map_mul' := fun x y => by apply Subtype.ext; apply Prod.ext <;> simp
      map_zero' := by apply Subtype.ext; apply Prod.ext <;> simp
      map_add' := fun x y => by apply Subtype.ext; apply Prod.ext <;> simp }

private def addTransport {R : CommRingCat.{u}} (F : Under R ≌ Under R) (A : Under R) :
    eqSubalgObj (sqzAug (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R)) ⟶
      sqzUnder (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R) := by
  let e := tenSqzEquiv (F.functor.obj A) (PhiObj F R)
  let mFun : eqSubalg (sqzAug (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R)) →+*
      SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R) :=
    e.toRingHom.comp (((midIso F A).inv.right.hom.comp
      ((F.functor.map (addA A)).right.hom.comp
        ((pbTransportIso F (augA A)).hom.right.hom.comp (pbBridgeHom F A)))))
  refine Under.homMk (CommRingCat.ofHom mFun) (by
    ext x
    have hdiag_cat : eqSubalgOverLift (augA A) (tenInl A (sqzUnder R R)) (tenInl A (sqzUnder R R)) rfl ≫
        addA A = tenInl A (sqzUnder R R) := by
      have h1 : tenInl A (sqzUnder R R) ≫ eqSubalgOverLift (augA A)
          (augA A ≫ tenInl A (sqzUnder R R)) (𝟙 (tenObj A (sqzUnder R R)))
          (by rw [Category.assoc, augA_inl, Category.comp_id, Category.id_comp]) =
          eqSubalgOverLift (augA A) (tenInl A (sqzUnder R R)) (tenInl A (sqzUnder R R)) rfl := by
        apply eqSubalgOver_hom_ext (augA A)
        · rw [Category.assoc, eqSubalgOverLift_fst, eqSubalgOverLift_fst, ← Category.assoc,
            augA_inl, Category.id_comp]
        · rw [Category.assoc, eqSubalgOverLift_snd, eqSubalgOverLift_snd, Category.comp_id]
      rw [← h1, Category.assoc, addA_left_unit, Category.comp_id]
    have hdiag_F : F.functor.map (eqSubalgOverLift (augA A) (tenInl A (sqzUnder R R))
          (tenInl A (sqzUnder R R)) rfl) ≫ F.functor.map (addA A) =
        F.functor.map (tenInl A (sqzUnder R R)) := by
      rw [← F.functor.map_comp, hdiag_cat]
    have hpt' := congrArg (fun u : F.functor.obj A ⟶ F.functor.obj (tenObj A (sqzUnder R R)) =>
      e ((midIso F A).inv.right (u.right x))) hdiag_F
    have hlhs : (pbTransportIso F (augA A)).hom.right (pbBridgeHom F A ⟨(⟨x, 0⟩, ⟨x, 0⟩), rfl⟩) =
        (F.functor.map (eqSubalgOverLift (augA A) (tenInl A (sqzUnder R R))
          (tenInl A (sqzUnder R R)) rfl)).right x := by
      have hcat := pbTransportIso_lift F (augA A)
        (tenInl A (sqzUnder R R)) (tenInl A (sqzUnder R R)) rfl
      have hmid_x : (midIso F A).hom.right (e.symm ⟨x, 0⟩) =
          (F.functor.map (tenInl A (sqzUnder R R))).right x := by
        rw [tenSqzEquiv_symm_inl]
        exact congrArg (fun u : F.functor.obj A ⟶ F.functor.obj (tenObj A (sqzUnder R R)) => u.right x)
          (midIso_inl F A)
      have hbr : pbBridgeHom F A ⟨(⟨x, 0⟩, ⟨x, 0⟩), rfl⟩ =
          (eqSubalgOverLift (F.functor.map (augA A))
            (F.functor.map (tenInl A (sqzUnder R R))) (F.functor.map (tenInl A (sqzUnder R R))) rfl).right x := by
        apply Subtype.ext; apply Prod.ext <;> exact hmid_x
      rw [hbr]
      exact congrArg (fun u : F.functor.obj A ⟶ F.functor.obj (eqSubalgOverObj (augA A)) => u.right x) hcat
    change e ((midIso F A).inv.right ((F.functor.map (addA A)).right
      ((pbTransportIso F (augA A)).hom.right (pbBridgeHom F A ⟨(⟨x, 0⟩, ⟨x, 0⟩), rfl⟩)))) = ⟨x, 0⟩
    rw [hlhs]
    rw [show e ((midIso F A).inv.right ((F.functor.map (addA A)).right
        ((F.functor.map (eqSubalgOverLift (augA A) (tenInl A (sqzUnder R R))
          (tenInl A (sqzUnder R R)) rfl)).right x))) =
        e ((midIso F A).inv.right ((F.functor.map (tenInl A (sqzUnder R R))).right x)) from hpt']
    rw [← midIso_inl F A]
    have hc : ((tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R)) ≫ (midIso F A).hom) ≫
        (midIso F A).inv).right x =
        (tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R))).right x := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change e (((tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R)) ≫ (midIso F A).hom) ≫
      (midIso F A).inv).right x) = ⟨x, 0⟩
    rw [hc]
    exact e.commutes x)

private lemma addTransport_lift {R : CommRingCat.{u}} (F : Under R ≌ Under R) (A : Under R)
    (f₁ f₂ : tenObj A (sqzUnder R R) ⟶ tenObj A (sqzUnder R R))
    (hf : f₁ ≫ augA A = f₂ ≫ augA A)
    (z : SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R))
    (hq : (tenSqzEquiv (F.functor.obj A) (PhiObj F R)
        (((midIso F A).hom ≫ F.functor.map f₁ ≫ (midIso F A).inv).right
          ((tenSqzEquiv (F.functor.obj A) (PhiObj F R)).symm z))).fst =
      (tenSqzEquiv (F.functor.obj A) (PhiObj F R)
        (((midIso F A).hom ≫ F.functor.map f₂ ≫ (midIso F A).inv).right
          ((tenSqzEquiv (F.functor.obj A) (PhiObj F R)).symm z))).fst) :
    (addTransport F A).right
        ⟨(tenSqzEquiv (F.functor.obj A) (PhiObj F R)
            (((midIso F A).hom ≫ F.functor.map f₁ ≫ (midIso F A).inv).right
              ((tenSqzEquiv (F.functor.obj A) (PhiObj F R)).symm z)),
          tenSqzEquiv (F.functor.obj A) (PhiObj F R)
            (((midIso F A).hom ≫ F.functor.map f₂ ≫ (midIso F A).inv).right
              ((tenSqzEquiv (F.functor.obj A) (PhiObj F R)).symm z))), hq⟩ =
      tenSqzEquiv (F.functor.obj A) (PhiObj F R)
        (((midIso F A).hom ≫ F.functor.map (eqSubalgOverLift (augA A) f₁ f₂ hf ≫ addA A) ≫
          (midIso F A).inv).right ((tenSqzEquiv (F.functor.obj A) (PhiObj F R)).symm z)) := by
  let e := tenSqzEquiv (F.functor.obj A) (PhiObj F R)
  have hcat := pbTransportIso_lift F (augA A) f₁ f₂ hf
  have hbr : pbBridgeHom F A
        ⟨(e (((midIso F A).hom ≫ F.functor.map f₁ ≫ (midIso F A).inv).right (e.symm z)),
          e (((midIso F A).hom ≫ F.functor.map f₂ ≫ (midIso F A).inv).right (e.symm z))), hq⟩ =
      (eqSubalgOverLift (F.functor.map (augA A)) (F.functor.map f₁) (F.functor.map f₂)
        (by rw [← F.functor.map_comp, ← F.functor.map_comp, hf])).right
          ((midIso F A).hom.right (e.symm z)) := by
    apply Subtype.ext; apply Prod.ext
    · change (midIso F A).hom.right (e.symm (e (((midIso F A).hom ≫ F.functor.map f₁ ≫
          (midIso F A).inv).right (e.symm z)))) =
        (F.functor.map f₁).right ((midIso F A).hom.right (e.symm z))
      rw [e.symm_apply_apply]
      have hsimp : ((midIso F A).hom ≫ F.functor.map f₁ ≫ (midIso F A).inv) ≫ (midIso F A).hom =
          (midIso F A).hom ≫ F.functor.map f₁ := by
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact congrArg (fun u : tenObj (F.functor.obj A) (sqzUnder R (PhiObj F R)) ⟶
        F.functor.obj (tenObj A (sqzUnder R R)) => u.right (e.symm z)) hsimp
    · change (midIso F A).hom.right (e.symm (e (((midIso F A).hom ≫ F.functor.map f₂ ≫
          (midIso F A).inv).right (e.symm z)))) =
        (F.functor.map f₂).right ((midIso F A).hom.right (e.symm z))
      rw [e.symm_apply_apply]
      have hsimp : ((midIso F A).hom ≫ F.functor.map f₂ ≫ (midIso F A).inv) ≫ (midIso F A).hom =
          (midIso F A).hom ≫ F.functor.map f₂ := by
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact congrArg (fun u : tenObj (F.functor.obj A) (sqzUnder R (PhiObj F R)) ⟶
        F.functor.obj (tenObj A (sqzUnder R R)) => u.right (e.symm z)) hsimp
  change e ((midIso F A).inv.right ((F.functor.map (addA A)).right
    ((pbTransportIso F (augA A)).hom.right (pbBridgeHom F A _)))) = _
  rw [hbr]
  have hpt := congrArg (fun u : F.functor.obj (tenObj A (sqzUnder R R)) ⟶
      F.functor.obj (eqSubalgOverObj (augA A)) =>
    e ((midIso F A).inv.right ((F.functor.map (addA A)).right (u.right ((midIso F A).hom.right (e.symm z))))))
    hcat
  refine hpt.trans ?_
  simp only [F.functor.map_comp]
  rfl

private lemma eqSubalg_ext {R : CommRingCat.{u}} {E : Under R} (p : E ⟶ rZero R)
    {x₁ y₁ x₂ y₂ : E.right} {h₁ : (x₁, y₁) ∈ eqSubalg p} {h₂ : (x₂, y₂) ∈ eqSubalg p}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    (⟨(x₁, y₁), h₁⟩ : eqSubalg p) = ⟨(x₂, y₂), h₂⟩ := by
  subst hx; subst hy; rfl

private lemma conjEnd_add {R : CommRingCat.{u}} (F : Under R ≌ Under R) (A : Under R)
    (a b : A.right) :
    conjEnd F A (scaleA A (a + b)) (scaleA_inl A (a + b)) (scaleA_aug A (a + b)) =
      conjEnd F A (scaleA A a) (scaleA_inl A a) (scaleA_aug A a) +
        conjEnd F A (scaleA A b) (scaleA_inl A b) (scaleA_aug A b) := by
  let e := tenSqzEquiv (F.functor.obj A) (PhiObj F R)
  let E_FA : Under (F.functor.obj A).right :=
    sqzUnder (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R)
  let p_FA : E_FA ⟶ rZero (F.functor.obj A).right :=
    sqzAug (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R)
  have haug_end : ∀ z : SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R),
      e (((midIso F A).hom ≫ F.functor.map (augA A ≫ tenInl A (sqzUnder R R)) ≫
        (midIso F A).inv).right (e.symm z)) = ⟨z.fst, 0⟩ := by
    intro z
    have hcat : (midIso F A).hom ≫ F.functor.map (augA A ≫ tenInl A (sqzUnder R R)) ≫
        (midIso F A).inv = augAL F A ≫ tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R)) := by
      rw [F.functor.map_comp, ← Category.assoc, ← Category.assoc, midIso_aug F A,
        Category.assoc, ← midIso_inl F A, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hcat]
    change e ((tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R))).right ((augAL F A).right (e.symm z))) =
      ⟨z.fst, 0⟩
    rw [aug_eq_tenSqzEquiv_fst, e.apply_symm_apply]
    exact e.commutes z.fst
  have hid_end : ∀ z : SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R),
      e (((midIso F A).hom ≫ F.functor.map (𝟙 (tenObj A (sqzUnder R R))) ≫
        (midIso F A).inv).right (e.symm z)) = z := by
    intro z
    rw [F.functor.map_id, Category.id_comp, Iso.hom_inv_id]
    exact e.apply_symm_apply z
  have hleft : ∀ y : SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R),
      (addTransport F A).right ⟨(E_FA.hom (p_FA.right y), y), aug_comp_str p_FA (p_FA.right y)⟩ = y := by
    intro y
    have hbl := addTransport_lift F A (augA A ≫ tenInl A (sqzUnder R R)) (𝟙 (tenObj A (sqzUnder R R)))
      (by rw [Category.assoc, augA_inl, Category.comp_id, Category.id_comp]) y
      (by rw [haug_end y, hid_end y])
    rw [addA_left_unit] at hbl
    have hbl' := hbl.trans (hid_end y)
    have heq : (⟨(E_FA.hom (p_FA.right y), y), aug_comp_str p_FA (p_FA.right y)⟩ : eqSubalg p_FA) =
        ⟨(e (((midIso F A).hom ≫ F.functor.map (augA A ≫ tenInl A (sqzUnder R R)) ≫
            (midIso F A).inv).right (e.symm y)),
          e (((midIso F A).hom ≫ F.functor.map (𝟙 (tenObj A (sqzUnder R R))) ≫
            (midIso F A).inv).right (e.symm y))), by show (e _).fst = (e _).fst; rw [haug_end y, hid_end y]⟩ :=
      eqSubalg_ext p_FA (haug_end y).symm (hid_end y).symm
    rw [heq]
    exact hbl'
  have hright : ∀ x : SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R),
      (addTransport F A).right ⟨(x, E_FA.hom (p_FA.right x)), (aug_comp_str p_FA (p_FA.right x)).symm⟩ = x := by
    intro x
    have hbl := addTransport_lift F A (𝟙 (tenObj A (sqzUnder R R))) (augA A ≫ tenInl A (sqzUnder R R))
      (by rw [Category.assoc, augA_inl, Category.comp_id, Category.id_comp]) x
      (by rw [haug_end x, hid_end x])
    rw [addA_right_unit] at hbl
    have hbl' := hbl.trans (hid_end x)
    have heq : (⟨(x, E_FA.hom (p_FA.right x)), (aug_comp_str p_FA (p_FA.right x)).symm⟩ : eqSubalg p_FA) =
        ⟨(e (((midIso F A).hom ≫ F.functor.map (𝟙 (tenObj A (sqzUnder R R))) ≫
            (midIso F A).inv).right (e.symm x)),
          e (((midIso F A).hom ≫ F.functor.map (augA A ≫ tenInl A (sqzUnder R R)) ≫
            (midIso F A).inv).right (e.symm x))), by show (e _).fst = (e _).fst; rw [haug_end x, hid_end x]⟩ :=
      eqSubalg_ext p_FA (hid_end x).symm (haug_end x).symm
    rw [heq]
    exact hbl'
  have hbeck := (beck_add_unique p_FA (addTransport F A) hleft hright).2
  apply LinearMap.ext; intro t
  have ha := conjEnd_psi_eq F A (scaleA A a) (scaleA_inl A a) (scaleA_aug A a) ⟨0, t⟩
  have hb := conjEnd_psi_eq F A (scaleA A b) (scaleA_inl A b) (scaleA_aug A b) ⟨0, t⟩
  have hab := conjEnd_psi_eq F A (scaleA A (a + b)) (scaleA_inl A (a + b)) (scaleA_aug A (a + b)) ⟨0, t⟩
  have hbl := addTransport_lift F A (scaleA A a) (scaleA A b)
    (by rw [scaleA_aug, scaleA_aug]) ⟨0, t⟩ (by rw [ha, hb])
  rw [addA_scale A a b] at hbl
  have hbl' := hbl.trans hab
  have hq_eq : (⟨(e (((midIso F A).hom ≫ F.functor.map (scaleA A a) ≫ (midIso F A).inv).right (e.symm ⟨0, t⟩)),
        e (((midIso F A).hom ≫ F.functor.map (scaleA A b) ≫ (midIso F A).inv).right (e.symm ⟨0, t⟩))),
        by show (e _).fst = (e _).fst; rw [ha, hb]⟩ : eqSubalg p_FA) =
      ⟨(⟨0, conjEnd F A (scaleA A a) (scaleA_inl A a) (scaleA_aug A a) t⟩,
        ⟨0, conjEnd F A (scaleA A b) (scaleA_inl A b) (scaleA_aug A b) t⟩), rfl⟩ :=
    eqSubalg_ext p_FA ha hb
  rw [hq_eq] at hbl'
  have hsum := hbeck ⟨0, conjEnd F A (scaleA A a) (scaleA_inl A a) (scaleA_aug A a) t⟩
    ⟨0, conjEnd F A (scaleA A b) (scaleA_inl A b) (scaleA_aug A b) t⟩ rfl
  have hcomb := hbl'.symm.trans hsum
  have hsnd := congrArg SqZero.snd hcomb
  change conjEnd F A (scaleA A (a + b)) (scaleA_inl A (a + b)) (scaleA_aug A (a + b)) t =
    (conjEnd F A (scaleA A a) (scaleA_inl A a) (scaleA_aug A a) t +
      conjEnd F A (scaleA A b) (scaleA_inl A b) (scaleA_aug A b) t) - 0 at hsnd
  simpa using hsnd

private lemma existence_part (R : CommRingCat.{u}) (F : Under R ≌ Under R) :
    ∃ σ : R ≅ R, Nonempty (F.functor ≅ Under.map σ.hom) := by
  obtain ⟨n, s, q, hqs⟩ := exists_dual_basis F
  have hbij : Function.Bijective (Algebra.lsmul (A := R) R R (PhiObj F R)).toLinearMap :=
    lsmul_bijective_of_dual_basis s q hqs (end_comm F) (nontrivial_tensor_at_maximal F)
  let eqv (A : Under R) : (F.functor.obj A).right ≃+*
      Module.End (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R) :=
    lsmulRingEquiv s q hqs hbij (F.functor.obj A).right
  let thetaHom (A : Under R) : A.right →+* (F.functor.obj A).right :=
    { toFun := fun a => (eqv A).symm (conjEnd F A (scaleA A a) (scaleA_inl A a) (scaleA_aug A a))
      map_one' := by
        have h1 : conjEnd F A (scaleA A 1) (scaleA_inl A 1) (scaleA_aug A 1) = 1 :=
          (conjEnd_eq_of_eq F A (scaleA_one A) _ _ _ _).trans (conjEnd_id F A)
        change (eqv A).symm (conjEnd F A (scaleA A 1) (scaleA_inl A 1) (scaleA_aug A 1)) = 1
        rw [h1, map_one]
      map_mul' := fun a b => by
        have hm : conjEnd F A (scaleA A (a * b)) (scaleA_inl A (a * b)) (scaleA_aug A (a * b)) =
            conjEnd F A (scaleA A a) (scaleA_inl A a) (scaleA_aug A a) *
              conjEnd F A (scaleA A b) (scaleA_inl A b) (scaleA_aug A b) :=
          (conjEnd_eq_of_eq F A (scaleA_mul A a b) _ _ _ _).trans
            (conjEnd_comp F A (scaleA A a) (scaleA A b) (scaleA_inl A a) (scaleA_aug A a)
              (scaleA_inl A b) (scaleA_aug A b))
        change (eqv A).symm _ = (eqv A).symm _ * (eqv A).symm _
        rw [hm, map_mul]
      map_zero' := by
        have hadd := conjEnd_add F A 0 0
        have h1 : conjEnd F A (scaleA A (0 + 0)) (scaleA_inl A (0 + 0)) (scaleA_aug A (0 + 0)) =
            conjEnd F A (scaleA A 0) (scaleA_inl A 0) (scaleA_aug A 0) :=
          conjEnd_eq_of_eq F A (congrArg (scaleA A) (add_zero 0)) _ _ _ _
        rw [h1] at hadd
        have he := congrArg (eqv A).symm hadd
        rw [map_add] at he
        exact (add_left_cancel ((add_zero _).trans he)).symm
      map_add' := fun a b => by
        change (eqv A).symm _ = (eqv A).symm _ + (eqv A).symm _
        rw [conjEnd_add F A a b, map_add] }
  have htheta_bij : ∀ A : Under R, Function.Bijective (thetaHom A) := by
    intro A
    let eA := tenSqzEquiv A R
    let eFA := tenSqzEquiv (F.functor.obj A) (PhiObj F R)
    constructor
    · intro a b hab
      have heq : conjEnd F A (scaleA A a) (scaleA_inl A a) (scaleA_aug A a) =
          conjEnd F A (scaleA A b) (scaleA_inl A b) (scaleA_aug A b) :=
        (eqv A).symm.injective hab
      have hmid : (midIso F A).hom ≫ F.functor.map (scaleA A a) ≫ (midIso F A).inv =
          (midIso F A).hom ≫ F.functor.map (scaleA A b) ≫ (midIso F A).inv := by
        ext t
        apply eFA.injective
        have h1 := conjEnd_psi_eq F A (scaleA A a) (scaleA_inl A a) (scaleA_aug A a) (eFA t)
        have h2 := conjEnd_psi_eq F A (scaleA A b) (scaleA_inl A b) (scaleA_aug A b) (eFA t)
        rw [eFA.symm_apply_apply] at h1 h2
        rw [h1, h2, heq]
      have hF : F.functor.map (scaleA A a) = F.functor.map (scaleA A b) :=
        (cancel_mono (midIso F A).inv).mp ((cancel_epi (midIso F A).hom).mp hmid)
      have hs : scaleA A a = scaleA A b := F.functor.map_injective hF
      have hpt := congrArg (fun u : tenObj A (sqzUnder R R) ⟶ tenObj A (sqzUnder R R) =>
        TensorProduct.rid R A.right (eA (u.right (eA.symm ⟨0, (1 : A.right) ⊗ₜ[R] (1 : R)⟩))).snd) hs
      have hval : ∀ c : A.right,
          TensorProduct.rid R A.right (eA ((scaleA A c).right (eA.symm ⟨0, (1 : A.right) ⊗ₜ[R] (1 : R)⟩))).snd = c := by
        intro c
        rw [scaleA_apply, eA.apply_symm_apply]
        change TensorProduct.rid R A.right (c • ((1 : A.right) ⊗ₜ[R] (1 : R))) = c
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.rid_tmul, one_smul]
      rw [hval a, hval b] at hpt
      exact hpt
    · intro u
      let mu : SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R) →ₐ[(F.functor.obj A).right]
          SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R) :=
        SqZero.mapAlgHom (Algebra.lsmul (A := (F.functor.obj A).right)
          (F.functor.obj A).right (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R) u)
      let ku : tenObj (F.functor.obj A) (sqzUnder R (PhiObj F R)) ⟶
          tenObj (F.functor.obj A) (sqzUnder R (PhiObj F R)) :=
        Under.homMk (CommRingCat.ofHom (eFA.symm.toAlgHom.comp (mu.comp eFA.toAlgHom)).toRingHom) (by
          ext r
          exact (eFA.symm.toAlgHom.comp (mu.comp eFA.toAlgHom)).commutes ((F.functor.obj A).hom r))
      have hku_inl : tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R)) ≫ ku =
          tenInl (F.functor.obj A) (sqzUnder R (PhiObj F R)) := by
        ext x
        exact (eFA.symm.toAlgHom.comp (mu.comp eFA.toAlgHom)).commutes x
      have hku_aug : ku ≫ augAL F A = augAL F A := by
        ext t
        change (augAL F A).right (ku.right t) = (augAL F A).right t
        rw [aug_eq_tenSqzEquiv_fst, aug_eq_tenSqzEquiv_fst]
        change (eFA (eFA.symm (mu (eFA t)))).fst = (eFA t).fst
        rw [eFA.apply_symm_apply]
        rfl
      let h : tenObj A (sqzUnder R R) ⟶ tenObj A (sqzUnder R R) :=
        F.functor.preimage ((midIso F A).inv ≫ ku ≫ (midIso F A).hom)
      have hFh : F.functor.map h = (midIso F A).inv ≫ ku ≫ (midIso F A).hom :=
        F.functor.map_preimage _
      have h_inl : tenInl A (sqzUnder R R) ≫ h = tenInl A (sqzUnder R R) := by
        apply F.functor.map_injective
        rw [F.functor.map_comp, hFh, ← midIso_inl F A, Category.assoc,
          ← Category.assoc (midIso F A).hom, Iso.hom_inv_id, Category.id_comp, ← Category.assoc,
          hku_inl]
      have h_aug : h ≫ augA A = augA A := by
        apply F.functor.map_injective
        rw [F.functor.map_comp, hFh]
        simp only [Category.assoc]
        rw [midIso_aug F A, hku_aug, ← midIso_aug F A, ← Category.assoc,
          Iso.inv_hom_id, Category.id_comp]
      let psiA : SqZero A.right (A.right ⊗[R] R) →+* SqZero A.right (A.right ⊗[R] R) :=
        eA.toRingHom.comp (h.right.hom.comp eA.symm.toRingHom)
      have hpsiA_inl : ∀ x : A.right, psiA ⟨x, 0⟩ = ⟨x, 0⟩ := by
        intro x
        change eA (h.right (eA.symm ⟨x, 0⟩)) = ⟨x, 0⟩
        have h1 : eA.symm ⟨x, 0⟩ = (tenInl A (sqzUnder R R)).right x := tenSqzEquiv_symm_inl _ _ x
        have h2 : h.right ((tenInl A (sqzUnder R R)).right x) = (tenInl A (sqzUnder R R)).right x :=
          congrArg (fun w : A ⟶ tenObj A (sqzUnder R R) => w.right x) h_inl
        rw [h1, h2]
        exact eA.commutes x
      have hpsiA_fst : ∀ z : SqZero A.right (A.right ⊗[R] R), (psiA z).fst = z.fst := by
        intro z
        change (eA (h.right (eA.symm z))).fst = z.fst
        rw [← aug_eq_tenSqzEquiv_fst]
        have hpt := congrArg (fun w : tenObj A (sqzUnder R R) ⟶ A => w.right (eA.symm z)) h_aug
        change (augA A).right (h.right (eA.symm z)) = (augA A).right (eA.symm z) at hpt
        rw [hpt, aug_eq_tenSqzEquiv_fst, eA.apply_symm_apply]
      let a : A.right := TensorProduct.rid R A.right (psiA ⟨0, (1 : A.right) ⊗ₜ[R] (1 : R)⟩).snd
      have hpsiA_eq : ∀ z : SqZero A.right (A.right ⊗[R] R), psiA z = ⟨z.fst, a • z.snd⟩ := by
        intro z
        have hlin : ∀ t : A.right ⊗[R] R, (psiA ⟨0, t⟩).snd = a • t := by
          intro t
          have hmul : ∀ x : A.right, (psiA ⟨0, x ⊗ₜ[R] (1 : R)⟩).snd = a • (x ⊗ₜ[R] (1 : R)) := by
            intro x
            have hx : (⟨0, x ⊗ₜ[R] (1 : R)⟩ : SqZero A.right (A.right ⊗[R] R)) =
                ⟨x, 0⟩ * ⟨0, (1 : A.right) ⊗ₜ[R] (1 : R)⟩ := by
              apply SqZero.ext
              · change (0 : A.right) = x * 0; simp
              · change x ⊗ₜ[R] (1 : R) = x • ((1 : A.right) ⊗ₜ[R] (1 : R)) + (0 : A.right) • 0
                rw [smul_zero, add_zero, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            rw [hx, map_mul, hpsiA_inl x]
            change x • (psiA ⟨0, (1 : A.right) ⊗ₜ[R] (1 : R)⟩).snd +
                (psiA ⟨0, (1 : A.right) ⊗ₜ[R] (1 : R)⟩).fst • (0 : A.right ⊗[R] R) =
              a • (x ⊗ₜ[R] (1 : R))
            rw [smul_zero, add_zero]
            have ha_eq : (psiA ⟨0, (1 : A.right) ⊗ₜ[R] (1 : R)⟩).snd = a ⊗ₜ[R] (1 : R) := by
              apply (TensorProduct.rid R A.right).injective
              change a = (1 : R) • a
              rw [one_smul]
            rw [ha_eq, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
              mul_comm]
          induction t using TensorProduct.induction_on with
          | zero =>
            have h0 : (⟨0, 0⟩ : SqZero A.right (A.right ⊗[R] R)) = 0 := rfl
            rw [h0, map_zero, smul_zero]; rfl
          | add t₁ t₂ ih₁ ih₂ =>
            have hsum : (⟨0, t₁ + t₂⟩ : SqZero A.right (A.right ⊗[R] R)) = ⟨0, t₁⟩ + ⟨0, t₂⟩ :=
              SqZero.ext (by simp) rfl
            rw [hsum, map_add, SqZero.snd_add, ih₁, ih₂, smul_add]
          | tmul x r =>
            have hxr : x ⊗ₜ[R] r = (x * A.hom r) ⊗ₜ[R] (1 : R) := by
              change x ⊗ₜ[R] r = (x * algebraMap R A.right r) ⊗ₜ[R] (1 : R)
              rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
            rw [hxr]
            exact hmul (x * A.hom r)
        have hz : z = ⟨z.fst, 0⟩ + ⟨0, z.snd⟩ := SqZero.ext (by simp) (by simp)
        conv_lhs => rw [hz]
        rw [map_add, hpsiA_inl z.fst]
        apply SqZero.ext
        · change z.fst + (psiA ⟨0, z.snd⟩).fst = z.fst
          rw [hpsiA_fst ⟨0, z.snd⟩, add_zero]
        · change (0 : A.right ⊗[R] R) + (psiA ⟨0, z.snd⟩).snd = a • z.snd
          rw [zero_add, hlin z.snd]
      have h_eq : h = scaleA A a := by
        ext t
        apply eA.injective
        have h1 := hpsiA_eq (eA t)
        change eA (h.right (eA.symm (eA t))) = ⟨(eA t).fst, a • (eA t).snd⟩ at h1
        rw [eA.symm_apply_apply] at h1
        rw [scaleA_apply]
        exact h1
      refine ⟨a, ?_⟩
      change (eqv A).symm (conjEnd F A (scaleA A a) (scaleA_inl A a) (scaleA_aug A a)) = u
      apply (eqv A).injective
      rw [RingEquiv.apply_symm_apply]
      apply LinearMap.ext; intro t
      have hconj : conjEnd F A (scaleA A a) (scaleA_inl A a) (scaleA_aug A a) t =
          (eFA (((midIso F A).hom ≫ F.functor.map h ≫ (midIso F A).inv).right (eFA.symm ⟨0, t⟩))).snd := by
        have hce := conjEnd_eq_of_eq F A h_eq.symm (scaleA_inl A a) (scaleA_aug A a) h_inl h_aug
        exact LinearMap.congr_fun hce t
      rw [hconj, hFh]
      have hsimp : (midIso F A).hom ≫ ((midIso F A).inv ≫ ku ≫ (midIso F A).hom) ≫ (midIso F A).inv = ku := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hsimp]
      have hku_apply : ∀ z, eFA (ku.right (eFA.symm z)) = ⟨z.fst, u • z.snd⟩ := fun z => by
        change eFA (eFA.symm ⟨(eFA (eFA.symm z)).fst, u • (eFA (eFA.symm z)).snd⟩) = _
        rw [eFA.apply_symm_apply, eFA.apply_symm_apply]
      rw [hku_apply]
      rfl
  have htheta_nat : ∀ {A B : Under R} (φ : A ⟶ B) (a : A.right),
      (F.functor.map φ).right (thetaHom A a) = thetaHom B (φ.right a) := by
    intro A B φ a
    let eFA := tenSqzEquiv (F.functor.obj A) (PhiObj F R)
    let eFB := tenSqzEquiv (F.functor.obj B) (PhiObj F R)
    have hnat_cat : ((midIso F A).hom ≫ F.functor.map (scaleA A a) ≫ (midIso F A).inv) ≫
          tenMap (F.functor.map φ) (𝟙 (sqzUnder R (PhiObj F R))) =
        tenMap (F.functor.map φ) (𝟙 (sqzUnder R (PhiObj F R))) ≫
          ((midIso F B).hom ≫ F.functor.map (scaleA B (φ.right a)) ≫ (midIso F B).inv) := by
      rw [← cancel_mono (midIso F B).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [midIso_natural F φ, ← Category.assoc (midIso F A).inv, Iso.inv_hom_id, Category.id_comp,
        ← F.functor.map_comp, scaleA_natural φ a, F.functor.map_comp,
        ← Category.assoc (midIso F A).hom, ← midIso_natural F φ, Category.assoc]
    have hmap_e : ∀ (z : SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R)),
        eFB ((tenMap (F.functor.map φ) (𝟙 (sqzUnder R (PhiObj F R)))).right (eFA.symm z)) =
          ⟨(F.functor.map φ).right z.fst,
            (AlgebraTensorModule.map (CommRingCat.toAlgHom (F.functor.map φ)).toLinearMap
              (LinearMap.id : PhiObj F R →ₗ[R] PhiObj F R)) z.snd⟩ := by
      intro z
      have hten : ∀ (u : (F.functor.obj A).right) (w : (sqzUnder R (PhiObj F R)).right),
          (tenMap (F.functor.map φ) (𝟙 (sqzUnder R (PhiObj F R)))).right (u ⊗ₜ[R] w) =
            ((F.functor.map φ).right u) ⊗ₜ[R] w :=
        fun u w => tenMap_tmul (F.functor.map φ) (𝟙 (sqzUnder R (PhiObj F R))) u w
      have h2 : ∀ t : (F.functor.obj A).right ⊗[R] PhiObj F R,
          eFB ((tenMap (F.functor.map φ) (𝟙 (sqzUnder R (PhiObj F R)))).right (eFA.symm ⟨0, t⟩)) =
            ⟨0, (AlgebraTensorModule.map (CommRingCat.toAlgHom (F.functor.map φ)).toLinearMap
              (LinearMap.id : PhiObj F R →ₗ[R] PhiObj F R)) t⟩ := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero =>
          have h0 : (⟨0, 0⟩ : SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R)) = 0 := rfl
          rw [h0, map_zero, map_zero, map_zero, map_zero]; rfl
        | add t₁ t₂ ih₁ ih₂ =>
          have hsum : (⟨0, t₁ + t₂⟩ : SqZero (F.functor.obj A).right ((F.functor.obj A).right ⊗[R] PhiObj F R)) =
              ⟨0, t₁⟩ + ⟨0, t₂⟩ :=
            SqZero.ext (by simp) rfl
          rw [hsum, map_add, map_add, map_add, map_add, ih₁, ih₂]
          exact SqZero.ext (by simp) rfl
        | tmul x l =>
          rw [tenSqzEquiv_symm_inr, hten, tenSqzEquiv_tmul]
          apply SqZero.ext
          · change (F.functor.map φ).right x * (F.functor.obj B).hom 0 = 0; simp
          · rfl
      have hz : z = ⟨z.fst, 0⟩ + ⟨0, z.snd⟩ := SqZero.ext (by simp) (by simp)
      conv_lhs => rw [hz]
      rw [map_add, map_add, map_add, h2 z.snd]
      have h1 : eFB ((tenMap (F.functor.map φ) (𝟙 (sqzUnder R (PhiObj F R)))).right (eFA.symm ⟨z.fst, 0⟩)) =
          ⟨(F.functor.map φ).right z.fst, 0⟩ := by
        rw [tenSqzEquiv_symm_inl]
        change eFB ((tenMap (F.functor.map φ) (𝟙 (sqzUnder R (PhiObj F R)))).right
          (z.fst ⊗ₜ[R] (1 : (sqzUnder R (PhiObj F R)).right))) = _
        rw [hten]
        exact eFB.commutes ((F.functor.map φ).right z.fst)
      rw [h1]
      exact SqZero.ext (by simp) (by simp)
    apply (eqv B).injective
    apply LinearMap.ext; intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | tmul b l =>
      have hpt := congrArg (fun u : tenObj (F.functor.obj A) (sqzUnder R (PhiObj F R)) ⟶
          tenObj (F.functor.obj B) (sqzUnder R (PhiObj F R)) =>
        (eFB (u.right (eFA.symm ⟨0, (1 : (F.functor.obj A).right) ⊗ₜ[R] l⟩))).snd) hnat_cat
      have hlhs : (eFB (((tenMap (F.functor.map φ) (𝟙 (sqzUnder R (PhiObj F R))))).right
          (((midIso F A).hom ≫ F.functor.map (scaleA A a) ≫ (midIso F A).inv).right
            (eFA.symm ⟨0, (1 : (F.functor.obj A).right) ⊗ₜ[R] l⟩)))).snd =
          ((F.functor.map φ).right (thetaHom A a)) ⊗ₜ[R] l := by
        have h1 := conjEnd_psi_eq F A (scaleA A a) (scaleA_inl A a) (scaleA_aug A a)
          ⟨0, (1 : (F.functor.obj A).right) ⊗ₜ[R] l⟩
        have h1' : ((midIso F A).hom ≫ F.functor.map (scaleA A a) ≫ (midIso F A).inv).right
            (eFA.symm ⟨0, (1 : (F.functor.obj A).right) ⊗ₜ[R] l⟩) =
            eFA.symm ⟨0, (thetaHom A a) • ((1 : (F.functor.obj A).right) ⊗ₜ[R] l)⟩ := by
          apply eFA.injective
          rw [eFA.apply_symm_apply, h1]
          congr 1
          have heq : conjEnd F A (scaleA A a) (scaleA_inl A a) (scaleA_aug A a) =
              eqv A (thetaHom A a) := (RingEquiv.apply_symm_apply (eqv A) _).symm
          rw [heq]; rfl
        rw [h1', hmap_e]
        change (AlgebraTensorModule.map (CommRingCat.toAlgHom (F.functor.map φ)).toLinearMap
          LinearMap.id) ((thetaHom A a) • ((1 : (F.functor.obj A).right) ⊗ₜ[R] l)) = _
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rfl
      have hrhs : (eFB (((midIso F B).hom ≫ F.functor.map (scaleA B (φ.right a)) ≫
          (midIso F B).inv).right ((tenMap (F.functor.map φ) (𝟙 (sqzUnder R (PhiObj F R)))).right
            (eFA.symm ⟨0, (1 : (F.functor.obj A).right) ⊗ₜ[R] l⟩)))).snd =
          (thetaHom B (φ.right a)) ⊗ₜ[R] l := by
        have h1 : (tenMap (F.functor.map φ) (𝟙 (sqzUnder R (PhiObj F R)))).right
            (eFA.symm ⟨0, (1 : (F.functor.obj A).right) ⊗ₜ[R] l⟩) =
            eFB.symm ⟨0, (1 : (F.functor.obj B).right) ⊗ₜ[R] l⟩ := by
          apply eFB.injective
          rw [eFB.apply_symm_apply, hmap_e]
          apply SqZero.ext
          · exact map_zero _
          · change ((F.functor.map φ).right 1) ⊗ₜ[R] l = (1 : (F.functor.obj B).right) ⊗ₜ[R] l
            rw [map_one]
        rw [h1]
        have h2 := conjEnd_psi_eq F B (scaleA B (φ.right a)) (scaleA_inl B (φ.right a))
          (scaleA_aug B (φ.right a)) ⟨0, (1 : (F.functor.obj B).right) ⊗ₜ[R] l⟩
        rw [h2]
        have heq : conjEnd F B (scaleA B (φ.right a)) (scaleA_inl B (φ.right a))
            (scaleA_aug B (φ.right a)) = eqv B (thetaHom B (φ.right a)) :=
          (RingEquiv.apply_symm_apply (eqv B) _).symm
        change conjEnd F B _ _ _ ((1 : (F.functor.obj B).right) ⊗ₜ[R] l) = _
        rw [heq]
        change (thetaHom B (φ.right a)) • ((1 : (F.functor.obj B).right) ⊗ₜ[R] l) = _
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have h1l : ((F.functor.map φ).right (thetaHom A a)) ⊗ₜ[R] l =
          (thetaHom B (φ.right a)) ⊗ₜ[R] l := hlhs.symm.trans (hpt.trans hrhs)
      change ((F.functor.map φ).right (thetaHom A a)) • (b ⊗ₜ[R] l) =
        (thetaHom B (φ.right a)) • (b ⊗ₜ[R] l)
      have hsm : ∀ c : (F.functor.obj B).right, c • (b ⊗ₜ[R] l) = b • (c ⊗ₜ[R] l) := fun c => by
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_comm]
      rw [hsm, hsm, h1l]
  let thetaIso (A : Under R) : A.right ≅ (F.functor.obj A).right :=
    let e := RingEquiv.ofBijective (thetaHom A) (htheta_bij A)
    { hom := CommRingCat.ofHom e.toRingHom
      inv := CommRingCat.ofHom e.symm.toRingHom
      hom_inv_id := by ext x; exact e.symm_apply_apply x
      inv_hom_id := by ext x; exact e.apply_symm_apply x }
  let τ : R ≅ R := thetaIso (rZero R) ≪≫ (Under.forget R).mapIso (alphaIso F).symm
  let σ : R ≅ R := τ.symm
  refine ⟨σ, ⟨?_⟩⟩
  refine (NatIso.ofComponents (fun A => Under.isoMk (thetaIso A) ?_) ?_).symm
  · ext x
    have hnat := htheta_nat (initHom A) (σ.hom x)
    have hinit : (F.functor.map (initHom A)).right =
        (alphaIso F).inv.right ≫ (F.functor.obj A).hom := by
      have hcat : (alphaIso F).hom ≫ F.functor.map (initHom A) = initHom (F.functor.obj A) :=
        init_hom_ext _ _
      have hcat' : F.functor.map (initHom A) = (alphaIso F).inv ≫ initHom (F.functor.obj A) := by
        rw [← hcat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      exact congrArg Under.Hom.right hcat'
    have hτ : (alphaIso F).inv.right (thetaHom (rZero R) (σ.hom x)) = x :=
      congrArg (fun k : R ⟶ R => k x) τ.inv_hom_id
    change (thetaHom A) ((initHom A).right (σ.hom x)) = (F.functor.obj A).hom x
    rw [← hnat]
    have hpt := congrArg (fun k : (F.functor.obj (rZero R)).right ⟶ (F.functor.obj A).right =>
      k (thetaHom (rZero R) (σ.hom x))) hinit
    exact hpt.trans (congrArg (fun z => (F.functor.obj A).hom z) hτ)
  · intro A B φ
    ext a
    exact (htheta_nat φ a).symm

end Existence

end

end OMA.P_mo_64231

theorem OMA.solution : type_of% @OMA.S_mo_64231.main := by
  intro R
  exact ⟨OMA.P_mo_64231.existence_part R, OMA.P_mo_64231.uniqueness_part R⟩
