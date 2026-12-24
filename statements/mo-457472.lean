import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Proper smooth dg-categories and colimit

Source: https://mathoverflow.net/questions/457472

Let `I` be a filtered category and `{k_i}_{i ∈ I}` be a system of commutative rings over `I` with
colimit `k = colim_{i ∈ I} k_i`. Extending Bertrand Toën's theorem for smooth and proper
dg-algebras, this asks whether the canonical derived base-change functor
`Colim_{i ∈ I} (- ⊗^L_{k_i} k) : Colim_{i ∈ I} Ho(smooth proper dg-cat / k_i) ⥤
Ho(smooth proper dg-cat / k)` is an equivalence of categories.

Here `Ho(smooth proper dg-cat / R)` is the full subcategory of the Dwyer-Kan localization
`Ho(dg-cat / R)` of small `R`-dg-categories at quasi-equivalences spanned by smooth and proper
`R`-dg-categories (locally proper, admitting a compact generator of the derived category, and
having perfect diagonal bimodule in the derived category of dg-bimodules over a locally
h-projective resolution), and the filtered colimit of categories is the pseudocolimit (Grothendieck
construction localized at cocartesian morphisms) of the coherent derived base-change system over
`I`.
-/

namespace OMA.S_mo_457472

open CategoryTheory CategoryTheory.Limits

universe u v w

/-- A cohomologically `ℤ`-graded cochain complex of `R`-modules with degree-`+1` differential. -/
structure CochainMod (R : Type u) [CommRing R] where
  obj : ℤ → Type u
  [instAdd : ∀ n : ℤ, AddCommGroup (obj n)]
  [instMod : ∀ n : ℤ, Module R (obj n)]
  diff : ∀ n : ℤ, obj n →ₗ[R] obj (n + 1)
  diff_diff : ∀ (n : ℤ) (x : obj n), diff (n + 1) (diff n x) = 0

instance cochainModAdd {R : Type u} [CommRing R] (M : CochainMod.{u} R) (n : ℤ) :
    AddCommGroup (M.obj n) := M.instAdd n

instance cochainModModule {R : Type u} [CommRing R] (M : CochainMod.{u} R) (n : ℤ) :
    Module R (M.obj n) := M.instMod n

/-- The zero cochain complex of `R`-modules. -/
def zeroCochain (R : Type u) [CommRing R] : CochainMod.{u} R where
  obj _ := PUnit.{u + 1}
  diff _ := 0
  diff_diff _ _ := rfl

/-- The unit cochain complex `R[0]` concentrated in degree `0`. -/
def unitCochain (R : Type u) [CommRing R] : CochainMod.{u} R where
  obj n := PLift (n = 0) → R
  diff _ := 0
  diff_diff _ _ := rfl

/-- A degree-`0` cochain map of `R`-module cochain complexes. -/
structure CochainHom {R : Type u} [CommRing R] (M N : CochainMod.{u} R) where
  app : ∀ n : ℤ, M.obj n →ₗ[R] N.obj n
  comm : ∀ (n : ℤ) (x : M.obj n), app (n + 1) (M.diff n x) = N.diff n (app n x)

/-- Identity cochain map. -/
def CochainHom.id {R : Type u} [CommRing R] (M : CochainMod.{u} R) : CochainHom M M where
  app _ := LinearMap.id
  comm _ _ := rfl

/-- Composition of cochain maps. -/
def CochainHom.comp {R : Type u} [CommRing R] {L M N : CochainMod.{u} R}
    (g : CochainHom M N) (f : CochainHom L M) : CochainHom L N where
  app n := (g.app n).comp (f.app n)
  comm n x := (congrArg (g.app (n + 1)) (f.comm n x)).trans (g.comm n (f.app n x))

/-- Zero cochain map. -/
def CochainHom.zero {R : Type u} [CommRing R] (M N : CochainMod.{u} R) : CochainHom M N where
  app _ := 0
  comm n _ := (map_zero (N.diff n)).symm

instance cochainModCategory (R : Type u) [CommRing R] : Category (CochainMod.{u} R) where
  Hom := CochainHom
  id := CochainHom.id
  comp f g := CochainHom.comp g f

/-- Acyclicity (exactness in all degrees) of a cochain complex. -/
def IsAcyclic {R : Type u} [CommRing R] (M : CochainMod.{u} R) : Prop :=
  ∀ (n : ℤ) (x : M.obj (n + 1)), M.diff (n + 1) x = 0 → ∃ y : M.obj n, M.diff n y = x

/-- A cochain map is a quasi-isomorphism if it induces a bijection on cohomology in all degrees. -/
def IsQuasiIso {R : Type u} [CommRing R] {M N : CochainMod.{u} R} (f : CochainHom M N) : Prop :=
  (∀ (n : ℤ) (y : N.obj (n + 1)), N.diff (n + 1) y = 0 →
    ∃ (x : M.obj (n + 1)) (z : N.obj n),
      M.diff (n + 1) x = 0 ∧ f.app (n + 1) x + N.diff n z = y) ∧
  (∀ (n : ℤ) (x : M.obj (n + 1)), M.diff (n + 1) x = 0 →
    (∃ z : N.obj n, N.diff n z = f.app (n + 1) x) →
    ∃ w : M.obj n, M.diff n w = x)

/-- Morphism property of quasi-isomorphisms of `R`-module cochain complexes. -/
def cochainQuasiIso (R : Type u) [CommRing R] : MorphismProperty (CochainMod.{u} R) :=
  fun _ _ f => IsQuasiIso f

/-- Cochain homotopy between two cochain maps. -/
def CochainHomotopic {R : Type u} [CommRing R] {M N : CochainMod.{u} R}
    (f g : CochainHom M N) : Prop :=
  ∃ h : ∀ n : ℤ, M.obj (n + 1) →ₗ[R] N.obj n,
    ∀ (n : ℤ) (x : M.obj (n + 1)),
      f.app (n + 1) x - g.app (n + 1) x = N.diff n (h n x) + h (n + 1) (M.diff (n + 1) x)

/-- An `R`-module cochain complex is h-projective if every cochain map into an acyclic complex is
null-homotopic. -/
def IsHProjective {R : Type u} [CommRing R] (P : CochainMod.{u} R) : Prop :=
  ∀ (A : CochainMod.{u} R), IsAcyclic A →
    ∀ f : CochainHom P A, CochainHomotopic f (CochainHom.zero P A)

/-- Koszul sign `(-1)^p` in `ℤ` for an integer degree `p`. -/
def koszulSign (p : ℤ) : ℤ :=
  if Even p then 1 else -1

/-- Linear transport along a degree equality in a cochain complex. -/
def cochainCast {R : Type u} [CommRing R] (M : CochainMod.{u} R) {a b : ℤ} (h : a = b) :
    M.obj a →ₗ[R] M.obj b :=
  Eq.casesOn h LinearMap.id

/-- Cochain shift `M[k]` with `M[k]^n = M^{n+k}` and differential `(-1)^k d_M`. -/
def shiftCochain {R : Type u} [CommRing R] (M : CochainMod.{u} R) (k : ℤ) : CochainMod.{u} R where
  obj n := M.obj (n + k)
  diff n := koszulSign k • (cochainCast M (add_right_comm n k 1)).comp (M.diff (n + k))
  diff_diff n m :=
    have hstep : M.diff (n + 1 + k) (cochainCast M (add_right_comm n k 1) (M.diff (n + k) m)) =
        0 :=
      @Eq.rec ℤ (n + k + 1)
        (fun t e => M.diff t (cochainCast M e (M.diff (n + k) m)) = 0)
        (M.diff_diff (n + k) m) (n + 1 + k) (add_right_comm n k 1)
    let c2 := cochainCast M (add_right_comm (n + 1) k 1)
    let d2 : M.obj (n + 1 + k) →ₗ[R] M.obj (n + 1 + 1 + k) :=
      koszulSign k • c2.comp (M.diff (n + 1 + k))
    (map_zsmul d2 (koszulSign k) (cochainCast M (add_right_comm n k 1) (M.diff (n + k) m))).trans
      ((congrArg (fun w => koszulSign k • (koszulSign k • c2 w)) hstep).trans
        ((congrArg (fun w => koszulSign k • (koszulSign k • w)) (map_zero c2)).trans
          ((congrArg (koszulSign k • ·) (smul_zero _)).trans (smul_zero _))))

/-- Mapping cone of a cochain map `f : M ⟶ N`. -/
def coneCochain {R : Type u} [CommRing R] {M N : CochainMod.{u} R}
    (f : CochainHom M N) : CochainMod.{u} R where
  obj n := N.obj n × M.obj (n + 1)
  diff n :=
    { toFun := fun nm => (N.diff n nm.1 + f.app (n + 1) nm.2, -M.diff (n + 1) nm.2)
      map_add' := fun a b =>
        Prod.ext
          ((congrArg₂ (· + ·) (map_add _ a.1 b.1) (map_add _ a.2 b.2)).trans
            (add_add_add_comm _ _ _ _))
          ((congrArg Neg.neg (map_add _ a.2 b.2)).trans (neg_add _ _))
      map_smul' := fun r a =>
        Prod.ext
          ((congrArg₂ (· + ·) (map_smul _ r a.1) (map_smul _ r a.2)).trans (smul_add r _ _).symm)
          ((congrArg Neg.neg (map_smul _ r a.2)).trans (smul_neg r _).symm) }
  diff_diff n nm :=
    Prod.ext
      ((congrArg₂ (· + ·)
        ((map_add (N.diff (n + 1)) _ _).trans
          ((congrArg₂ (· + ·) (N.diff_diff n nm.1) (f.comm (n + 1) nm.2).symm).trans (zero_add _)))
        (map_neg (f.app (n + 1 + 1)) (M.diff (n + 1) nm.2))).trans
        (add_neg_cancel (f.app (n + 1 + 1) (M.diff (n + 1) nm.2))))
      ((congrArg Neg.neg
        ((map_neg (M.diff (n + 1 + 1)) _).trans
          ((congrArg Neg.neg (M.diff_diff (n + 1) nm.2)).trans neg_zero))).trans neg_zero)

/-- Perfect `R`-module cochain complexes: the thick triangulated subcategory of `D(R)` generated by
`R[0]`. -/
inductive IsPerfectComplex (R : Type u) [CommRing R] : CochainMod.{u} R → Prop where
  | zero : IsPerfectComplex R (zeroCochain R)
  | unit : IsPerfectComplex R (unitCochain R)
  | shift {C : CochainMod.{u} R} (k : ℤ) :
      IsPerfectComplex R C → IsPerfectComplex R (shiftCochain C k)
  | cone {C₁ C₂ : CochainMod.{u} R} (f : CochainHom C₁ C₂) :
      IsPerfectComplex R C₁ → IsPerfectComplex R C₂ → IsPerfectComplex R (coneCochain f)
  | ofIso {C₁ C₂ : CochainMod.{u} R} :
      IsPerfectComplex R C₁ →
      Nonempty ((cochainQuasiIso R).Q.obj C₁ ≅ (cochainQuasiIso R).Q.obj C₂) →
      IsPerfectComplex R C₂
  | retract {C₁ C₂ : CochainMod.{u} R}
      (i : (cochainQuasiIso R).Q.obj C₂ ⟶ (cochainQuasiIso R).Q.obj C₁)
      (r : (cochainQuasiIso R).Q.obj C₁ ⟶ (cochainQuasiIso R).Q.obj C₂) :
      i ≫ r = 𝟙 ((cochainQuasiIso R).Q.obj C₂) →
      IsPerfectComplex R C₁ → IsPerfectComplex R C₂

/-- Bidegree index subtype `{(p, q) ∈ ℤ × ℤ | p + q = n}`. -/
abbrev Bideg (n : ℤ) : Type :=
  {pq : ℤ × ℤ // pq.1 + pq.2 = n}

/-- Pure-tensor inclusion into degree `n` of the total tensor complex of `M` and `N`. -/
noncomputable def tensorIncl {R : Type u} [CommRing R] (M N : CochainMod.{u} R)
    {p q n : ℤ} (h : p + q = n) :
    M.obj p →ₗ[R] N.obj q →ₗ[R]
      DirectSum (Bideg n) (fun pq => TensorProduct R (M.obj pq.1.1) (N.obj pq.1.2)) :=
  let lof : TensorProduct R (M.obj p) (N.obj q) →ₗ[R]
      DirectSum (Bideg n) (fun pq => TensorProduct R (M.obj pq.1.1) (N.obj pq.1.2)) :=
    DirectSum.lof R (Bideg n)
      (fun pq => TensorProduct R (M.obj pq.1.1) (N.obj pq.1.2)) ⟨(p, q), h⟩
  LinearMap.mk₂ R
    (fun a b => lof (a ⊗ₜ[R] b))
    (fun a₁ a₂ b =>
      (congrArg lof (TensorProduct.add_tmul a₁ a₂ b)).trans
        (map_add lof (a₁ ⊗ₜ[R] b) (a₂ ⊗ₜ[R] b)))
    (fun r a b =>
      (congrArg lof (TensorProduct.smul_tmul' r a b)).trans (map_smul lof r (a ⊗ₜ[R] b)))
    (fun a b₁ b₂ =>
      (congrArg lof (TensorProduct.tmul_add a b₁ b₂)).trans
        (map_add lof (a ⊗ₜ[R] b₁) (a ⊗ₜ[R] b₂)))
    (fun r a b =>
      (congrArg lof (TensorProduct.tmul_smul r a b)).trans (map_smul lof r (a ⊗ₜ[R] b)))

/-- Koszul differential of the total tensor complex of `M` and `N` in degree `n`. -/
noncomputable def tensorDiff {R : Type u} [CommRing R] (M N : CochainMod.{u} R) (n : ℤ) :
    DirectSum (Bideg n) (fun pq => TensorProduct R (M.obj pq.1.1) (N.obj pq.1.2)) →ₗ[R]
      DirectSum (Bideg (n + 1)) (fun pq => TensorProduct R (M.obj pq.1.1) (N.obj pq.1.2)) :=
  DirectSum.toModule R (Bideg n) _ (fun pq =>
    let h1 : (pq.1.1 + 1) + pq.1.2 = n + 1 :=
      (add_right_comm pq.1.1 1 pq.1.2).trans (congrArg (· + 1) pq.2)
    let h2 : pq.1.1 + (pq.1.2 + 1) = n + 1 :=
      (add_assoc pq.1.1 pq.1.2 1).symm.trans (congrArg (· + 1) pq.2)
    TensorProduct.lift
      (LinearMap.mk₂ R
        (fun a b =>
          tensorIncl M N h1 (M.diff pq.1.1 a) b +
            koszulSign pq.1.1 • tensorIncl M N h2 a (N.diff pq.1.2 b))
        (fun a₁ a₂ b =>
          (congrArg₂ (· + ·)
            ((congrArg (fun w => tensorIncl M N h1 w b) (map_add (M.diff pq.1.1) a₁ a₂)).trans
              (LinearMap.map_add₂ (tensorIncl M N h1) _ _ b))
            ((congrArg (koszulSign pq.1.1 • ·)
              (LinearMap.map_add₂ (tensorIncl M N h2) a₁ a₂ _)).trans
              (smul_add (koszulSign pq.1.1) _ _))).trans
            (add_add_add_comm _ _ _ _))
        (fun r a b =>
          (congrArg₂ (· + ·)
            ((congrArg (fun w => tensorIncl M N h1 w b) (map_smul (M.diff pq.1.1) r a)).trans
              (LinearMap.map_smul₂ (tensorIncl M N h1) r _ b))
            ((congrArg (koszulSign pq.1.1 • ·)
              (LinearMap.map_smul₂ (tensorIncl M N h2) r a _)).trans
              (smul_comm (koszulSign pq.1.1) r _))).trans
            (smul_add r _ _).symm)
        (fun a b₁ b₂ =>
          (congrArg₂ (· + ·)
            (map_add (tensorIncl M N h1 (M.diff pq.1.1 a)) b₁ b₂)
            ((congrArg (fun w => koszulSign pq.1.1 • tensorIncl M N h2 a w)
              (map_add (N.diff pq.1.2) b₁ b₂)).trans
              ((congrArg (koszulSign pq.1.1 • ·) (map_add (tensorIncl M N h2 a) _ _)).trans
                (smul_add (koszulSign pq.1.1) _ _)))).trans
            (add_add_add_comm _ _ _ _))
        (fun r a b =>
          (congrArg₂ (· + ·)
            (map_smul (tensorIncl M N h1 (M.diff pq.1.1 a)) r b)
            ((congrArg (fun w => koszulSign pq.1.1 • tensorIncl M N h2 a w)
              (map_smul (N.diff pq.1.2) r b)).trans
              ((congrArg (koszulSign pq.1.1 • ·) (map_smul (tensorIncl M N h2 a) r _)).trans
                (smul_comm (koszulSign pq.1.1) r _)))).trans
            (smul_add r _ _).symm)))

/-- Total tensor product of two `R`-module cochain complexes with Koszul differential. -/
noncomputable def tensorCochain {R : Type u} [CommRing R]
    (M N : CochainMod.{u} R) : CochainMod.{u} R where
  obj n := DirectSum (Bideg n) (fun pq => TensorProduct R (M.obj pq.1.1) (N.obj pq.1.2))
  diff := tensorDiff M N
  diff_diff n x :=
    have dPure : ∀ {p q k : ℤ} (h : p + q = k) (a : M.obj p) (b : N.obj q),
        tensorDiff M N k (tensorIncl M N h a b) =
          tensorIncl M N ((add_right_comm p 1 q).trans (congrArg (· + 1) h)) (M.diff p a) b +
          koszulSign p •
            tensorIncl M N ((add_assoc p q 1).symm.trans (congrArg (· + 1) h)) a (N.diff q b) :=
      fun {p q k} h a b =>
        DirectSum.toModule_lof R (ι := Bideg k)
          (M := fun pq => TensorProduct R (M.obj pq.1.1) (N.obj pq.1.2))
          (⟨(p, q), h⟩ : Bideg k) (a ⊗ₜ[R] b)
    have hfn : (tensorDiff M N (n + 1)).comp (tensorDiff M N n) = 0 :=
      DirectSum.linearMap_ext R (fun pq =>
        TensorProduct.ext' (fun a b =>
          let p := pq.1.1
          let q := pq.1.2
          let h1 : (p + 1) + q = n + 1 :=
            (add_right_comm p 1 q).trans (congrArg (· + 1) pq.2)
          let h2 : p + (q + 1) = n + 1 :=
            (add_assoc p q 1).symm.trans (congrArg (· + 1) pq.2)
          let h11 : (p + 1 + 1) + q = n + 1 + 1 :=
            (add_right_comm (p + 1) 1 q).trans (congrArg (· + 1) h1)
          let h12 : (p + 1) + (q + 1) = n + 1 + 1 :=
            (add_assoc (p + 1) q 1).symm.trans (congrArg (· + 1) h1)
          let h22 : p + (q + 1 + 1) = n + 1 + 1 :=
            (add_assoc p (q + 1) 1).symm.trans (congrArg (· + 1) h2)
          let u2 := tensorIncl M N h12 (M.diff p a) (N.diff q b)
          have eu1 : tensorIncl M N h11 (M.diff (p + 1) (M.diff p a)) b = 0 :=
            (congrArg (fun z => tensorIncl M N h11 z b) (M.diff_diff p a)).trans
              (LinearMap.map_zero₂ (tensorIncl M N h11) b)
          have eu3 : tensorIncl M N h22 a (N.diff (q + 1) (N.diff q b)) = 0 :=
            (congrArg (tensorIncl M N h22 a) (N.diff_diff q b)).trans
              (map_zero (tensorIncl M N h22 a))
          have step1 : tensorDiff M N (n + 1) (tensorIncl M N h1 (M.diff p a) b) =
              koszulSign (p + 1) • u2 :=
            (dPure h1 (M.diff p a) b).trans
              ((congrArg (· + koszulSign (p + 1) • u2) eu1).trans (zero_add _))
          have step2 : tensorDiff M N (n + 1) (tensorIncl M N h2 a (N.diff q b)) = u2 :=
            (dPure h2 a (N.diff q b)).trans
              ((congrArg (u2 + ·)
                ((congrArg (koszulSign p • ·) eu3).trans (smul_zero _))).trans (add_zero _))
          have hsign : koszulSign (p + 1) + koszulSign p = 0 :=
            dite (Even p)
              (fun hp =>
                have hp1 : ¬ Even (p + 1) :=
                  fun h => Int.not_even_one ((Int.even_add.mp h).mp hp)
                congrArg₂ (· + ·) (if_neg hp1) (if_pos hp))
              (fun hp =>
                have hp1 : Even (p + 1) :=
                  Int.even_add.mpr (iff_of_false hp Int.not_even_one)
                congrArg₂ (· + ·) (if_pos hp1) (if_neg hp))
          (congrArg (tensorDiff M N (n + 1)) (dPure pq.2 a b)).trans
            (((map_add (tensorDiff M N (n + 1)) _ _).trans
              (congrArg₂ (· + ·) step1
                ((map_zsmul (tensorDiff M N (n + 1)) (koszulSign p) _).trans
                  (congrArg (koszulSign p • ·) step2)))).trans
              ((add_smul (koszulSign (p + 1)) (koszulSign p) u2).symm.trans
                ((congrArg (· • u2) hsign).trans (zero_smul ℤ u2))))))
    congrArg (fun K => K x) hfn

/-- A small differential graded category over a commutative ring `R`. -/
structure DGCat (R : Type u) [CommRing R] where
  Obj : Type u
  hom : Obj → Obj → CochainMod.{u} R
  idElem : ∀ x : Obj, (hom x x).obj 0
  id_closed : ∀ x : Obj, (hom x x).diff 0 (idElem x) = 0
  comp : ∀ {x y z : Obj} {p q pq : ℤ}, p + q = pq →
    (hom y z).obj p →ₗ[R] (hom x y).obj q →ₗ[R] (hom x z).obj pq
  comp_id : ∀ {x y : Obj} (p : ℤ) (f : (hom x y).obj p),
    comp (add_zero p) f (idElem x) = f
  id_comp : ∀ {x y : Obj} (q : ℤ) (f : (hom x y).obj q),
    comp (zero_add q) (idElem y) f = f
  comp_assoc : ∀ {x₀ x₁ x₂ x₃ : Obj} {p q r pq qr pqr : ℤ}
    (hpq : p + q = pq) (hqr : q + r = qr) (h₁ : pq + r = pqr) (h₂ : p + qr = pqr)
    (a : (hom x₂ x₃).obj p) (b : (hom x₁ x₂).obj q) (c : (hom x₀ x₁).obj r),
    comp h₁ (comp hpq a b) c = comp h₂ a (comp hqr b c)
  diff_comp : ∀ {x y z : Obj} {p q pq : ℤ} (h : p + q = pq)
    (g : (hom y z).obj p) (f : (hom x y).obj q),
    (hom x z).diff pq (comp h g f) =
      comp ((add_right_comm p 1 q).trans (congrArg (· + 1) h)) ((hom y z).diff p g) f +
      koszulSign p •
        comp ((add_assoc p q 1).symm.trans (congrArg (· + 1) h)) g ((hom x y).diff q f)

/-- A dg-functor between small `R`-dg-categories. -/
structure DGFunctor {R : Type u} [CommRing R] (T₁ T₂ : DGCat.{u} R) where
  onObj : T₁.Obj → T₂.Obj
  onHom : ∀ x y : T₁.Obj, CochainHom (T₁.hom x y) (T₂.hom (onObj x) (onObj y))
  map_id : ∀ x : T₁.Obj, (onHom x x).app 0 (T₁.idElem x) = T₂.idElem (onObj x)
  map_comp : ∀ {x y z : T₁.Obj} {p q pq : ℤ} (h : p + q = pq)
    (g : (T₁.hom y z).obj p) (f : (T₁.hom x y).obj q),
    (onHom x z).app pq (T₁.comp h g f) =
      T₂.comp h ((onHom y z).app p g) ((onHom x y).app q f)

instance dgCatCategory (R : Type u) [CommRing R] : Category (DGCat.{u} R) where
  Hom := DGFunctor
  id T :=
    { onObj := id
      onHom := fun x y => CochainHom.id (T.hom x y)
      map_id := fun _ => rfl
      map_comp := fun _ _ _ => rfl }
  comp F G :=
    { onObj := G.onObj ∘ F.onObj
      onHom := fun x y => CochainHom.comp (G.onHom (F.onObj x) (F.onObj y)) (F.onHom x y)
      map_id := fun x =>
        (congrArg ((G.onHom _ _).app 0) (F.map_id x)).trans (G.map_id (F.onObj x))
      map_comp := fun h g f =>
        (congrArg ((G.onHom _ _).app _) (F.map_comp h g f)).trans
          (G.map_comp h ((F.onHom _ _).app _ g) ((F.onHom _ _).app _ f)) }

/-- Isomorphism of objects in the homotopy category `H^0(T)` of an `R`-dg-category `T`. -/
def IsH0Iso {R : Type u} [CommRing R] (T : DGCat.{u} R) (x y : T.Obj) : Prop :=
  ∃ (f : (T.hom x y).obj 0) (g : (T.hom y x).obj 0)
    (hx : (T.hom x x).obj (-1)) (hy : (T.hom y y).obj (-1)),
    (T.hom x y).diff 0 f = 0 ∧
    (T.hom y x).diff 0 g = 0 ∧
    T.comp (zero_add 0) g f - T.idElem x = (T.hom x x).diff (-1) hx ∧
    T.comp (zero_add 0) f g - T.idElem y = (T.hom y y).diff (-1) hy

/-- Quasi-equivalences of small `R`-dg-categories: quasi-isomorphisms on all hom-complexes and
essential surjectivity on `H^0`. -/
def quasiEquiv (R : Type u) [CommRing R] : MorphismProperty (DGCat.{u} R) :=
  fun T₁ T₂ F =>
    (∀ x y : T₁.Obj, IsQuasiIso (F.onHom x y)) ∧
    (∀ y : T₂.Obj, ∃ x : T₁.Obj, IsH0Iso T₂ (F.onObj x) y)

/-- A small `R`-dg-category is locally h-projective if all its hom-complexes are h-projective. -/
def IsLocHProj {R : Type u} [CommRing R] (T : DGCat.{u} R) : Prop :=
  ∀ x y : T.Obj, IsHProjective (T.hom x y)

/-- A small `R`-dg-category is locally proper if all its hom-complexes are perfect over `R`. -/
def IsLocallyProper {R : Type u} [CommRing R] (T : DGCat.{u} R) : Prop :=
  ∀ x y : T.Obj, IsPerfectComplex R (T.hom x y)

/-- A right dg-module over a small `R`-dg-category `T`. -/
structure RightDGMod {R : Type u} [CommRing R] (T : DGCat.{u} R) where
  val : T.Obj → CochainMod.{u} R
  act : ∀ {x y : T.Obj} {p q pq : ℤ}, p + q = pq →
    (val y).obj p →ₗ[R] (T.hom x y).obj q →ₗ[R] (val x).obj pq
  act_id : ∀ (x : T.Obj) (p : ℤ) (m : (val x).obj p),
    act (add_zero p) m (T.idElem x) = m
  act_comp : ∀ {x y z : T.Obj} {p q r pq qr pqr : ℤ}
    (hpq : p + q = pq) (hqr : q + r = qr) (h₁ : pq + r = pqr) (h₂ : p + qr = pqr)
    (m : (val z).obj p) (g : (T.hom y z).obj q) (f : (T.hom x y).obj r),
    act h₁ (act hpq m g) f = act h₂ m (T.comp hqr g f)
  diff_act : ∀ {x y : T.Obj} {p q pq : ℤ} (h : p + q = pq)
    (m : (val y).obj p) (f : (T.hom x y).obj q),
    (val x).diff pq (act h m f) =
      act ((add_right_comm p 1 q).trans (congrArg (· + 1) h)) ((val y).diff p m) f +
      koszulSign p •
        act ((add_assoc p q 1).symm.trans (congrArg (· + 1) h)) m ((T.hom x y).diff q f)

/-- A morphism of right dg-modules over `T`. -/
structure RightDGModHom {R : Type u} [CommRing R] {T : DGCat.{u} R}
    (M N : RightDGMod T) where
  app : ∀ x : T.Obj, CochainHom (M.val x) (N.val x)
  comm_act : ∀ {x y : T.Obj} {p q pq : ℤ} (h : p + q = pq)
    (m : (M.val y).obj p) (f : (T.hom x y).obj q),
    (app x).app pq (M.act h m f) = N.act h ((app y).app p m) f

/-- Zero morphism of right dg-modules. -/
def RightDGModHom.zero {R : Type u} [CommRing R] {T : DGCat.{u} R}
    (M N : RightDGMod T) : RightDGModHom M N where
  app x := CochainHom.zero (M.val x) (N.val x)
  comm_act h _ f := (LinearMap.map_zero₂ (N.act h) f).symm

instance rightDGModCategory {R : Type u} [CommRing R] (T : DGCat.{u} R) :
    Category (RightDGMod T) where
  Hom := RightDGModHom
  id M :=
    { app := fun x => CochainHom.id (M.val x)
      comm_act := fun _ _ _ => rfl }
  comp u v :=
    { app := fun x => CochainHom.comp (v.app x) (u.app x)
      comm_act := fun h m f =>
        (congrArg ((v.app _).app _) (u.comm_act h m f)).trans
          (v.comm_act h ((u.app _).app _ m) f) }

/-- Objectwise quasi-isomorphisms of right dg-modules over `T`. -/
def dgModQuasiIso {R : Type u} [CommRing R] (T : DGCat.{u} R) :
    MorphismProperty (RightDGMod T) :=
  fun _ _ u => ∀ x : T.Obj, IsQuasiIso (u.app x)

/-- Cochain shift `M[k]` of a right dg-module `M`. -/
def shiftMod {R : Type u} [CommRing R] {T : DGCat.{u} R}
    (M : RightDGMod T) (k : ℤ) : RightDGMod T where
  val x := shiftCochain (M.val x) k
  act {_ _ p q _} h := M.act ((add_right_comm p k q).trans (congrArg (· + k) h))
  act_id x p m := M.act_id x (p + k) m
  act_comp {_ _ _ p q r pq qr _} hpq hqr h₁ h₂ m g f :=
    M.act_comp ((add_right_comm p k q).trans (congrArg (· + k) hpq)) hqr
      ((add_right_comm pq k r).trans (congrArg (· + k) h₁))
      ((add_right_comm p k qr).trans (congrArg (· + k) h₂)) m g f
  diff_act {x y p q pq} h m f :=
    have hcastY : ∀ {a b : ℤ} (e : a = b) (w : (M.val y).obj a)
        (ha : a + q = pq + 1 + k) (hb : b + q = pq + 1 + k),
        M.act hb (cochainCast (M.val y) e w) f = M.act ha w f :=
      fun e _ ha hb => Eq.casesOn e (fun _ _ => rfl) ha hb
    have hcastX : ∀ {a r s : ℤ} (hr : a + q = r) (e : r = s) (w : (M.val y).obj a),
        cochainCast (M.val x) e (M.act hr w f) = M.act (hr.trans e) w f :=
      fun _ e _ => Eq.casesOn e rfl
    have hcastX2 : ∀ {r s : ℤ} (hr : (p + k) + (q + 1) = r) (e : r = s),
        cochainCast (M.val x) e (M.act hr m ((T.hom x y).diff q f)) =
          M.act (hr.trans e) m ((T.hom x y).diff q f) :=
      fun _ e => Eq.casesOn e rfl
    let e0 : p + k + q = pq + k := (add_right_comm p k q).trans (congrArg (· + k) h)
    let ec : pq + k + 1 = pq + 1 + k := add_right_comm pq k 1
    have hs : koszulSign k * koszulSign (p + k) = koszulSign p :=
      dite (Even k)
        (fun hk => dite (Even p)
          (fun hp =>
            (congrArg₂ (· * ·) (if_pos hk) (if_pos (hp.add hk))).trans (if_pos hp).symm)
          (fun hp =>
            (congrArg₂ (· * ·) (if_pos hk)
              (if_neg (fun hpk => hp ((Int.even_add.mp hpk).mpr hk)))).trans (if_neg hp).symm))
        (fun hk => dite (Even p)
          (fun hp =>
            (congrArg₂ (· * ·) (if_neg hk)
              (if_neg (fun hpk => hk ((Int.even_add.mp hpk).mp hp)))).trans (if_pos hp).symm)
          (fun hp =>
            (congrArg₂ (· * ·) (if_neg hk)
              (if_pos (Int.even_add.mpr (iff_of_false hp hk)))).trans (if_neg hp).symm))
    (congrArg (fun w => koszulSign k • cochainCast (M.val x) ec w) (M.diff_act e0 m f)).trans
      ((congrArg (koszulSign k • ·)
        ((map_add _ _ _).trans
          (congrArg₂ (· + ·)
            (hcastX _ ec ((M.val y).diff (p + k) m))
            ((map_zsmul _ (koszulSign (p + k)) _).trans
              (congrArg (koszulSign (p + k) • ·) (hcastX2 _ ec)))))).trans
        ((smul_add (koszulSign k) _ _).trans
          (congrArg₂ (· + ·)
            ((map_zsmul ((M.act _).flip f) (koszulSign k) _).trans
              (congrArg (koszulSign k • ·) (hcastY (add_right_comm p k 1) _ _ _))).symm
            ((mul_smul (koszulSign k) (koszulSign (p + k)) _).symm.trans
              (congrArg (· • _) hs)))))

/-- Small direct sum `⨁_{j : J} F j` of right dg-modules over `T`. -/
noncomputable def sigmaMod {R : Type u} [CommRing R] {T : DGCat.{u} R} {J : Type u}
    (F : J → RightDGMod T) : RightDGMod T where
  val x :=
    { obj := fun n => DirectSum J (fun i => ((F i).val x).obj n)
      diff := fun n =>
        let _ : DecidableEq J := Classical.decEq J
        DirectSum.toModule R J _ (fun j =>
          (DirectSum.lof R J (fun i => ((F i).val x).obj (n + 1)) j).comp (((F j).val x).diff n))
      diff_diff := fun n m =>
        let _ : DecidableEq J := Classical.decEq J
        let lofJ : ∀ (k : ℤ) (j : J),
            ((F j).val x).obj k →ₗ[R] DirectSum J (fun i => ((F i).val x).obj k) :=
          fun k j => DirectSum.lof R J (fun i => ((F i).val x).obj k) j
        let diffJ : ∀ k : ℤ,
            DirectSum J (fun i => ((F i).val x).obj k) →ₗ[R]
              DirectSum J (fun i => ((F i).val x).obj (k + 1)) :=
          fun k => DirectSum.toModule R J _ (fun j => (lofJ (k + 1) j).comp (((F j).val x).diff k))
        have hfn : (diffJ (n + 1)).comp (diffJ n) = 0 :=
          DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun (a : ((F j).val x).obj n) =>
            have hd1 : diffJ n (lofJ n j a) = lofJ (n + 1) j (((F j).val x).diff n a) :=
              DirectSum.toModule_lof R (M := fun i => ((F i).val x).obj n) j a
            have hd2 : diffJ (n + 1) (lofJ (n + 1) j (((F j).val x).diff n a)) =
                lofJ (n + 1 + 1) j (((F j).val x).diff (n + 1) (((F j).val x).diff n a)) :=
              DirectSum.toModule_lof R (M := fun i => ((F i).val x).obj (n + 1)) j _
            (congrArg (diffJ (n + 1)) hd1).trans
              (hd2.trans
                ((congrArg (lofJ (n + 1 + 1) j) (((F j).val x).diff_diff n a)).trans
                  (map_zero _)))))
        congrArg (fun K => K m) hfn }
  act {x y p q pq} h :=
    let _ : DecidableEq J := Classical.decEq J
    let lofJ : ∀ j : J, ((F j).val x).obj pq →ₗ[R] DirectSum J (fun i => ((F i).val x).obj pq) :=
      fun j => DirectSum.lof R J (fun i => ((F i).val x).obj pq) j
    let actF : (T.hom x y).obj q →
        (DirectSum J (fun i => ((F i).val y).obj p) →ₗ[R]
          DirectSum J (fun i => ((F i).val x).obj pq)) :=
      fun f => DirectSum.toModule R J _ (fun j => (lofJ j).comp (((F j).act h).flip f))
    have evalAct : ∀ (f : (T.hom x y).obj q) (j : J) (a : ((F j).val y).obj p),
        actF f (DirectSum.lof R J (fun i => ((F i).val y).obj p) j a) =
          lofJ j ((F j).act h a f) :=
      fun _ j a => DirectSum.toModule_lof R (M := fun i => ((F i).val y).obj p) j a
    LinearMap.flip
      { toFun := actF
        map_add' := fun f₁ f₂ => DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun a =>
          (evalAct (f₁ + f₂) j a).trans
            (((congrArg (lofJ j) (map_add ((F j).act h a) f₁ f₂)).trans
              (map_add (lofJ j) _ _)).trans
              (congrArg₂ (· + ·) (evalAct f₁ j a) (evalAct f₂ j a)).symm)))
        map_smul' := fun r f => DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun a =>
          (evalAct (r • f) j a).trans
            (((congrArg (lofJ j) (map_smul ((F j).act h a) r f)).trans
              (map_smul (lofJ j) r ((F j).act h a f))).trans
              (congrArg (r • ·) (evalAct f j a).symm)))) }
  act_id x p m :=
    let _ : DecidableEq J := Classical.decEq J
    let lofJ : ∀ j : J, ((F j).val x).obj p →ₗ[R] DirectSum J (fun i => ((F i).val x).obj p) :=
      fun j => DirectSum.lof R J (fun i => ((F i).val x).obj p) j
    let act0 : DirectSum J (fun i => ((F i).val x).obj p) →ₗ[R]
        DirectSum J (fun i => ((F i).val x).obj p) :=
      DirectSum.toModule R J _ (fun j => (lofJ j).comp (((F j).act (add_zero p)).flip (T.idElem x)))
    have hfn : act0 = LinearMap.id :=
      DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun (a : ((F j).val x).obj p) =>
        have h0 : act0 (lofJ j a) = lofJ j ((F j).act (add_zero p) a (T.idElem x)) :=
          DirectSum.toModule_lof R (M := fun i => ((F i).val x).obj p) j a
        h0.trans (congrArg (lofJ j) ((F j).act_id x p a))))
    congrArg (fun K => K m) hfn
  act_comp {x y z p _ _ pq _ pqr} hpq hqr h₁ h₂ m g f :=
    let _ : DecidableEq J := Classical.decEq J
    let A1 : DirectSum J (fun i => ((F i).val z).obj p) →ₗ[R]
        DirectSum J (fun i => ((F i).val y).obj pq) :=
      DirectSum.toModule R J _ (fun j =>
        (DirectSum.lof R J _ j).comp (((F j).act hpq).flip g))
    let A2 : DirectSum J (fun i => ((F i).val y).obj pq) →ₗ[R]
        DirectSum J (fun i => ((F i).val x).obj pqr) :=
      DirectSum.toModule R J _ (fun j =>
        (DirectSum.lof R J _ j).comp (((F j).act h₁).flip f))
    let A3 : DirectSum J (fun i => ((F i).val z).obj p) →ₗ[R]
        DirectSum J (fun i => ((F i).val x).obj pqr) :=
      DirectSum.toModule R J _ (fun j =>
        (DirectSum.lof R J _ j).comp (((F j).act h₂).flip (T.comp hqr g f)))
    have hfn : A2.comp A1 = A3 :=
      DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun (a : ((F j).val z).obj p) =>
        have hA1 : A1 (DirectSum.lof R J (fun i => ((F i).val z).obj p) j a) =
            DirectSum.lof R J (fun i => ((F i).val y).obj pq) j ((F j).act hpq a g) :=
          DirectSum.toModule_lof R (M := fun i => ((F i).val z).obj p) j a
        have hA2 : A2 (DirectSum.lof R J (fun i => ((F i).val y).obj pq) j ((F j).act hpq a g)) =
            DirectSum.lof R J (fun i => ((F i).val x).obj pqr) j
              ((F j).act h₁ ((F j).act hpq a g) f) :=
          DirectSum.toModule_lof R (M := fun i => ((F i).val y).obj pq) j _
        have hA3 : A3 (DirectSum.lof R J (fun i => ((F i).val z).obj p) j a) =
            DirectSum.lof R J (fun i => ((F i).val x).obj pqr) j
              ((F j).act h₂ a (T.comp hqr g f)) :=
          DirectSum.toModule_lof R (M := fun i => ((F i).val z).obj p) j a
        ((congrArg A2 hA1).trans hA2).trans
          ((congrArg (DirectSum.lof R J (fun i => ((F i).val x).obj pqr) j)
            ((F j).act_comp hpq hqr h₁ h₂ a g f)).trans hA3.symm)))
    congrArg (fun K => K m) hfn
  diff_act {x y p q pq} h m f :=
    let _ : DecidableEq J := Classical.decEq J
    let h1 : (p + 1) + q = pq + 1 := (add_right_comm p 1 q).trans (congrArg (· + 1) h)
    let h2 : p + (q + 1) = pq + 1 := (add_assoc p q 1).symm.trans (congrArg (· + 1) h)
    let lof1 : ∀ j : J,
        ((F j).val x).obj (pq + 1) →ₗ[R] DirectSum J (fun i => ((F i).val x).obj (pq + 1)) :=
      fun j => DirectSum.lof R J (fun i => ((F i).val x).obj (pq + 1)) j
    let dx : DirectSum J (fun i => ((F i).val x).obj pq) →ₗ[R]
        DirectSum J (fun i => ((F i).val x).obj (pq + 1)) :=
      DirectSum.toModule R J _ (fun j => (lof1 j).comp (((F j).val x).diff pq))
    let dy : DirectSum J (fun i => ((F i).val y).obj p) →ₗ[R]
        DirectSum J (fun i => ((F i).val y).obj (p + 1)) :=
      DirectSum.toModule R J _ (fun j =>
        (DirectSum.lof R J (fun i => ((F i).val y).obj (p + 1)) j).comp (((F j).val y).diff p))
    let A0 : DirectSum J (fun i => ((F i).val y).obj p) →ₗ[R]
        DirectSum J (fun i => ((F i).val x).obj pq) :=
      DirectSum.toModule R J _ (fun j =>
        (DirectSum.lof R J (fun i => ((F i).val x).obj pq) j).comp (((F j).act h).flip f))
    let A1 : DirectSum J (fun i => ((F i).val y).obj (p + 1)) →ₗ[R]
        DirectSum J (fun i => ((F i).val x).obj (pq + 1)) :=
      DirectSum.toModule R J _ (fun j => (lof1 j).comp (((F j).act h1).flip f))
    let A2 : DirectSum J (fun i => ((F i).val y).obj p) →ₗ[R]
        DirectSum J (fun i => ((F i).val x).obj (pq + 1)) :=
      DirectSum.toModule R J _ (fun j => (lof1 j).comp (((F j).act h2).flip ((T.hom x y).diff q f)))
    have hfn : dx.comp A0 = A1.comp dy + koszulSign p • A2 :=
      DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun (a : ((F j).val y).obj p) =>
        have hA0 : A0 (DirectSum.lof R J (fun i => ((F i).val y).obj p) j a) =
            DirectSum.lof R J (fun i => ((F i).val x).obj pq) j ((F j).act h a f) :=
          DirectSum.toModule_lof R (M := fun i => ((F i).val y).obj p) j a
        have hdx : dx (DirectSum.lof R J (fun i => ((F i).val x).obj pq) j ((F j).act h a f)) =
            lof1 j (((F j).val x).diff pq ((F j).act h a f)) :=
          DirectSum.toModule_lof R (M := fun i => ((F i).val x).obj pq) j ((F j).act h a f)
        have hdy : dy (DirectSum.lof R J (fun i => ((F i).val y).obj p) j a) =
            DirectSum.lof R J (fun i => ((F i).val y).obj (p + 1)) j (((F j).val y).diff p a) :=
          DirectSum.toModule_lof R (M := fun i => ((F i).val y).obj p) j a
        have hA1 : A1 (DirectSum.lof R J (fun i => ((F i).val y).obj (p + 1)) j
            (((F j).val y).diff p a)) =
            lof1 j ((F j).act h1 (((F j).val y).diff p a) f) :=
          DirectSum.toModule_lof R (M := fun i => ((F i).val y).obj (p + 1)) j _
        have hA2 : A2 (DirectSum.lof R J (fun i => ((F i).val y).obj p) j a) =
            lof1 j ((F j).act h2 a ((T.hom x y).diff q f)) :=
          DirectSum.toModule_lof R (M := fun i => ((F i).val y).obj p) j a
        ((congrArg dx hA0).trans hdx).trans
          (((congrArg (lof1 j) ((F j).diff_act h a f)).trans
            ((map_add (lof1 j) _ _).trans
              (congrArg (_ + ·) (map_zsmul (lof1 j) (koszulSign p) _)))).trans
            (congrArg₂ (· + ·)
              ((congrArg A1 hdy).trans hA1).symm
              (congrArg (koszulSign p • ·) hA2.symm)))))
    congrArg (fun K => K m) hfn

/-- Canonical inclusion of a finite subsum `⨁_{j ∈ S} F j` into `⨁_{j : J} F j`. -/
noncomputable def subSigmaIncl {R : Type u} [CommRing R] {T : DGCat.{u} R} {J : Type u}
    (F : J → RightDGMod T) (S : Finset J) :
    sigmaMod (fun s : {j : J // j ∈ S} => F s.1) ⟶ sigmaMod F where
  app x :=
    let _ : DecidableEq J := Classical.decEq J
    let _ : DecidableEq {j : J // j ∈ S} := Classical.decEq _
    let incl : ∀ n : ℤ,
        DirectSum {j : J // j ∈ S} (fun s => ((F s.1).val x).obj n) →ₗ[R]
          DirectSum J (fun i => ((F i).val x).obj n) :=
      fun n => DirectSum.toModule R {j : J // j ∈ S} _ (fun s =>
        DirectSum.lof R J (fun i => ((F i).val x).obj n) s.1)
    { app := incl
      comm := fun n m =>
        have hfn :
            (incl (n + 1)).comp
              (((sigmaMod (fun s : {j : J // j ∈ S} => F s.1)).val x).diff n) =
            (((sigmaMod F).val x).diff n).comp (incl n) :=
          DirectSum.linearMap_ext R (fun (s : {j : J // j ∈ S}) =>
            LinearMap.ext (fun (a : ((F s.1).val x).obj n) =>
              have h1 : ((sigmaMod (fun t : {j : J // j ∈ S} => F t.1)).val x).diff n
                  (DirectSum.lof R {j : J // j ∈ S} (fun t => ((F t.1).val x).obj n) s a) =
                  DirectSum.lof R {j : J // j ∈ S} (fun t => ((F t.1).val x).obj (n + 1)) s
                    (((F s.1).val x).diff n a) :=
                DirectSum.toModule_lof R (M := fun t : {j : J // j ∈ S} => ((F t.1).val x).obj n)
                  (N := DirectSum {j : J // j ∈ S} (fun t => ((F t.1).val x).obj (n + 1)))
                  (φ := fun t =>
                    (DirectSum.lof R {j : J // j ∈ S} (fun k => ((F k.1).val x).obj (n + 1))
                      t).comp (((F t.1).val x).diff n)) s a
              have h2 : incl (n + 1)
                  (DirectSum.lof R {j : J // j ∈ S} (fun t => ((F t.1).val x).obj (n + 1)) s
                    (((F s.1).val x).diff n a)) =
                  DirectSum.lof R J (fun i => ((F i).val x).obj (n + 1)) s.1
                    (((F s.1).val x).diff n a) :=
                DirectSum.toModule_lof R
                  (M := fun t : {j : J // j ∈ S} => ((F t.1).val x).obj (n + 1))
                  (N := DirectSum J (fun i => ((F i).val x).obj (n + 1)))
                  (φ := fun t => DirectSum.lof R J (fun i => ((F i).val x).obj (n + 1)) t.1) s _
              have h3 : incl n
                  (DirectSum.lof R {j : J // j ∈ S} (fun t => ((F t.1).val x).obj n) s a) =
                  DirectSum.lof R J (fun i => ((F i).val x).obj n) s.1 a :=
                DirectSum.toModule_lof R (M := fun t : {j : J // j ∈ S} => ((F t.1).val x).obj n)
                  (N := DirectSum J (fun i => ((F i).val x).obj n))
                  (φ := fun t => DirectSum.lof R J (fun i => ((F i).val x).obj n) t.1) s a
              have h4 : ((sigmaMod F).val x).diff n
                  (DirectSum.lof R J (fun i => ((F i).val x).obj n) s.1 a) =
                  DirectSum.lof R J (fun i => ((F i).val x).obj (n + 1)) s.1
                    (((F s.1).val x).diff n a) :=
                DirectSum.toModule_lof R (M := fun i => ((F i).val x).obj n)
                  (N := DirectSum J (fun i => ((F i).val x).obj (n + 1)))
                  (φ := fun i =>
                    (DirectSum.lof R J (fun k => ((F k).val x).obj (n + 1)) i).comp
                      (((F i).val x).diff n)) s.1 a
              ((congrArg (incl (n + 1)) h1).trans h2).trans
                ((congrArg (((sigmaMod F).val x).diff n) h3).trans h4).symm))
        congrArg (fun K => K m) hfn }
  comm_act {x y p _ pq} h m f :=
    let _ : DecidableEq J := Classical.decEq J
    let _ : DecidableEq {j : J // j ∈ S} := Classical.decEq _
    let iy : DirectSum {j : J // j ∈ S} (fun s => ((F s.1).val y).obj p) →ₗ[R]
        DirectSum J (fun i => ((F i).val y).obj p) :=
      DirectSum.toModule R {j : J // j ∈ S} _ (fun s =>
        DirectSum.lof R J (fun i => ((F i).val y).obj p) s.1)
    let ix : DirectSum {j : J // j ∈ S} (fun s => ((F s.1).val x).obj pq) →ₗ[R]
        DirectSum J (fun i => ((F i).val x).obj pq) :=
      DirectSum.toModule R {j : J // j ∈ S} _ (fun s =>
        DirectSum.lof R J (fun i => ((F i).val x).obj pq) s.1)
    have hfn :
        ix.comp (((sigmaMod (fun s : {j : J // j ∈ S} => F s.1)).act h).flip f) =
        (((sigmaMod F).act h).flip f).comp iy :=
      DirectSum.linearMap_ext R (fun (s : {j : J // j ∈ S}) =>
        LinearMap.ext (fun (a : ((F s.1).val y).obj p) =>
          have h1 : (sigmaMod (fun t : {j : J // j ∈ S} => F t.1)).act h
              (DirectSum.lof R {j : J // j ∈ S} (fun t => ((F t.1).val y).obj p) s a) f =
              DirectSum.lof R {j : J // j ∈ S} (fun t => ((F t.1).val x).obj pq) s
                ((F s.1).act h a f) :=
            DirectSum.toModule_lof R (M := fun t : {j : J // j ∈ S} => ((F t.1).val y).obj p)
              (φ := fun t =>
                (DirectSum.lof R {j : J // j ∈ S} (fun k => ((F k.1).val x).obj pq) t).comp
                  (((F t.1).act h).flip f)) s a
          have h2 : ix (DirectSum.lof R {j : J // j ∈ S} (fun t => ((F t.1).val x).obj pq) s
              ((F s.1).act h a f)) =
              DirectSum.lof R J (fun i => ((F i).val x).obj pq) s.1 ((F s.1).act h a f) :=
            DirectSum.toModule_lof R (M := fun t : {j : J // j ∈ S} => ((F t.1).val x).obj pq) s _
          have h3 : iy (DirectSum.lof R {j : J // j ∈ S} (fun t => ((F t.1).val y).obj p) s a) =
              DirectSum.lof R J (fun i => ((F i).val y).obj p) s.1 a :=
            DirectSum.toModule_lof R (M := fun t : {j : J // j ∈ S} => ((F t.1).val y).obj p) s a
          have h4 : (sigmaMod F).act h (DirectSum.lof R J (fun i => ((F i).val y).obj p) s.1 a) f =
              DirectSum.lof R J (fun i => ((F i).val x).obj pq) s.1 ((F s.1).act h a f) :=
            DirectSum.toModule_lof R (M := fun i => ((F i).val y).obj p)
              (φ := fun i =>
                (DirectSum.lof R J (fun k => ((F k).val x).obj pq) i).comp
                  (((F i).act h).flip f)) s.1 a
          ((congrArg ix h1).trans h2).trans
            ((congrArg (fun w => (sigmaMod F).act h w f) h3).trans h4).symm))
    congrArg (fun K => K m) hfn

/-- Compactness of `G` in `D(T)`: every morphism into a small direct sum factors through a finite
subsum (equivalently, `Hom_{D(T)}(G, -)` commutes with all small direct sums). -/
def IsCompactObj {R : Type u} [CommRing R] (T : DGCat.{u} R) (G : RightDGMod T) : Prop :=
  ∀ (J : Type u) (F : J → RightDGMod T)
    (f : (dgModQuasiIso T).Q.obj G ⟶ (dgModQuasiIso T).Q.obj (sigmaMod F)),
    ∃ (S : Finset J)
      (g : (dgModQuasiIso T).Q.obj G ⟶
        (dgModQuasiIso T).Q.obj (sigmaMod (fun s : {j : J // j ∈ S} => F s.1))),
      g ≫ (dgModQuasiIso T).Q.map (subSigmaIncl F S) = f

/-- Existence of a compact generator of the derived category `D(T)`. -/
def HasCompactGenerator {R : Type u} [CommRing R] (T : DGCat.{u} R) : Prop :=
  ∃ G : RightDGMod T, IsCompactObj T G ∧
    ∀ M : RightDGMod T,
      (∀ (k : ℤ) (f : (dgModQuasiIso T).Q.obj G ⟶ (dgModQuasiIso T).Q.obj (shiftMod M k)),
        f = (dgModQuasiIso T).Q.map (RightDGModHom.zero G (shiftMod M k))) →
      ∀ x : T.Obj, IsAcyclic (M.val x)

/-- Properness of a small `R`-dg-category (Toën-Vaquié): locally proper with a compactly generated
derived category. -/
def IsProper {R : Type u} [CommRing R] (T : DGCat.{u} R) : Prop :=
  IsLocallyProper T ∧ HasCompactGenerator T

/-- A `(T, T)`-dg-bimodule (equivalently, a right `(T^op ⊗_R T)`-dg-module) assigning to `(x, y)`
a cochain complex `val x y`, covariant in `y` (left `T`-action) and contravariant in `x` (right
`T`-action). -/
structure DGBimodule {R : Type u} [CommRing R] (T : DGCat.{u} R) where
  val : T.Obj → T.Obj → CochainMod.{u} R
  actL : ∀ {x y y' : T.Obj} {p q pq : ℤ}, p + q = pq →
    (T.hom y y').obj p →ₗ[R] (val x y).obj q →ₗ[R] (val x y').obj pq
  actR : ∀ {x' x y : T.Obj} {p q pq : ℤ}, p + q = pq →
    (val x y).obj p →ₗ[R] (T.hom x' x).obj q →ₗ[R] (val x' y).obj pq
  actL_id : ∀ (x y : T.Obj) (q : ℤ) (b : (val x y).obj q),
    actL (zero_add q) (T.idElem y) b = b
  actR_id : ∀ (x y : T.Obj) (p : ℤ) (b : (val x y).obj p),
    actR (add_zero p) b (T.idElem x) = b
  actL_comp : ∀ {x y₀ y₁ y₂ : T.Obj} {p q r pq qr pqr : ℤ}
    (hpq : p + q = pq) (hqr : q + r = qr) (h₁ : pq + r = pqr) (h₂ : p + qr = pqr)
    (g₁ : (T.hom y₁ y₂).obj p) (g₂ : (T.hom y₀ y₁).obj q) (b : (val x y₀).obj r),
    actL h₁ (T.comp hpq g₁ g₂) b = actL h₂ g₁ (actL hqr g₂ b)
  actR_comp : ∀ {x₀ x₁ x₂ y : T.Obj} {p q r pq qr pqr : ℤ}
    (hpq : p + q = pq) (hqr : q + r = qr) (h₁ : pq + r = pqr) (h₂ : p + qr = pqr)
    (b : (val x₂ y).obj p) (f₁ : (T.hom x₁ x₂).obj q) (f₂ : (T.hom x₀ x₁).obj r),
    actR h₁ (actR hpq b f₁) f₂ = actR h₂ b (T.comp hqr f₁ f₂)
  actL_actR : ∀ {x' x y y' : T.Obj} {p q r pq qr pqr : ℤ}
    (hpq : p + q = pq) (hqr : q + r = qr) (h₁ : pq + r = pqr) (h₂ : p + qr = pqr)
    (g : (T.hom y y').obj p) (b : (val x y).obj q) (f : (T.hom x' x).obj r),
    actR h₁ (actL hpq g b) f = actL h₂ g (actR hqr b f)
  diff_actL : ∀ {x y y' : T.Obj} {p q pq : ℤ} (h : p + q = pq)
    (g : (T.hom y y').obj p) (b : (val x y).obj q),
    (val x y').diff pq (actL h g b) =
      actL ((add_right_comm p 1 q).trans (congrArg (· + 1) h)) ((T.hom y y').diff p g) b +
      koszulSign p •
        actL ((add_assoc p q 1).symm.trans (congrArg (· + 1) h)) g ((val x y).diff q b)
  diff_actR : ∀ {x' x y : T.Obj} {p q pq : ℤ} (h : p + q = pq)
    (b : (val x y).obj p) (f : (T.hom x' x).obj q),
    (val x' y).diff pq (actR h b f) =
      actR ((add_right_comm p 1 q).trans (congrArg (· + 1) h)) ((val x y).diff p b) f +
      koszulSign p •
        actR ((add_assoc p q 1).symm.trans (congrArg (· + 1) h)) b ((T.hom x' x).diff q f)

/-- A morphism of `(T, T)`-dg-bimodules. -/
structure DGBimoduleHom {R : Type u} [CommRing R] {T : DGCat.{u} R}
    (B₁ B₂ : DGBimodule T) where
  app : ∀ x y : T.Obj, CochainHom (B₁.val x y) (B₂.val x y)
  comm_actL : ∀ {x y y' : T.Obj} {p q pq : ℤ} (h : p + q = pq)
    (g : (T.hom y y').obj p) (b : (B₁.val x y).obj q),
    (app x y').app pq (B₁.actL h g b) = B₂.actL h g ((app x y).app q b)
  comm_actR : ∀ {x' x y : T.Obj} {p q pq : ℤ} (h : p + q = pq)
    (b : (B₁.val x y).obj p) (f : (T.hom x' x).obj q),
    (app x' y).app pq (B₁.actR h b f) = B₂.actR h ((app x y).app p b) f

instance dgBimoduleCategory {R : Type u} [CommRing R] (T : DGCat.{u} R) :
    Category (DGBimodule T) where
  Hom := DGBimoduleHom
  id B :=
    { app := fun x y => CochainHom.id (B.val x y)
      comm_actL := fun _ _ _ => rfl
      comm_actR := fun _ _ _ => rfl }
  comp u v :=
    { app := fun x y => CochainHom.comp (v.app x y) (u.app x y)
      comm_actL := fun h g b =>
        (congrArg ((v.app _ _).app _) (u.comm_actL h g b)).trans
          (v.comm_actL h g ((u.app _ _).app _ b))
      comm_actR := fun h b f =>
        (congrArg ((v.app _ _).app _) (u.comm_actR h b f)).trans
          (v.comm_actR h ((u.app _ _).app _ b) f) }

/-- Objectwise quasi-isomorphisms of `(T, T)`-dg-bimodules. -/
def dgBimodQuasiIso {R : Type u} [CommRing R] (T : DGCat.{u} R) :
    MorphismProperty (DGBimodule T) :=
  fun _ _ u => ∀ x y : T.Obj, IsQuasiIso (u.app x y)

/-- The zero `(T, T)`-dg-bimodule. -/
def zeroBimodule {R : Type u} [CommRing R] (T : DGCat.{u} R) : DGBimodule T where
  val _ _ := zeroCochain R
  actL _ := 0
  actR _ := 0
  actL_id _ _ _ _ := rfl
  actR_id _ _ _ _ := rfl
  actL_comp _ _ _ _ _ _ _ := rfl
  actR_comp _ _ _ _ _ _ _ := rfl
  actL_actR _ _ _ _ _ _ _ := rfl
  diff_actL _ _ _ := rfl
  diff_actR _ _ _ := rfl

/-- The diagonal `(T, T)`-dg-bimodule `(x, y) ↦ T(x, y)`. -/
def diagBimodule {R : Type u} [CommRing R] (T : DGCat.{u} R) : DGBimodule T where
  val := T.hom
  actL h := T.comp h
  actR h := T.comp h
  actL_id _ _ := T.id_comp
  actR_id _ _ := T.comp_id
  actL_comp := T.comp_assoc
  actR_comp := T.comp_assoc
  actL_actR := T.comp_assoc
  diff_actL := T.diff_comp
  diff_actR := T.diff_comp

/-- Representable `(T, T)`-dg-bimodule `(x, y) ↦ T(y₀, y) ⊗_R T(x, x₀)` corresponding to the
Yoneda module over `T^op ⊗_R T` at `(y₀, x₀)`. -/
noncomputable def repBimodule {R : Type u} [CommRing R] (T : DGCat.{u} R)
    (y₀ x₀ : T.Obj) : DGBimodule T :=
  have signAdd : ∀ a b : ℤ, koszulSign (a + b) = koszulSign a * koszulSign b :=
    fun a b =>
      dite (Even a)
        (fun ha => dite (Even b)
          (fun hb =>
            (if_pos (ha.add hb)).trans
              (congrArg₂ (· * ·) (if_pos ha : koszulSign a = 1)
                (if_pos hb : koszulSign b = 1)).symm)
          (fun hb =>
            (if_neg (fun h => hb ((Int.even_add.mp h).mp ha))).trans
              (congrArg₂ (· * ·) (if_pos ha : koszulSign a = 1)
                (if_neg hb : koszulSign b = -1)).symm))
        (fun ha => dite (Even b)
          (fun hb =>
            (if_neg (fun h => ha ((Int.even_add.mp h).mpr hb))).trans
              (congrArg₂ (· * ·) (if_neg ha : koszulSign a = -1)
                (if_pos hb : koszulSign b = 1)).symm)
          (fun hb =>
            (if_pos (Int.even_add.mpr (iff_of_false ha hb))).trans
              (congrArg₂ (· * ·) (if_neg ha : koszulSign a = -1)
                (if_neg hb : koszulSign b = -1)).symm))
  have dPure : ∀ (M N : CochainMod.{u} R) {p q k : ℤ} (h : p + q = k)
      (a : M.obj p) (b : N.obj q),
      tensorDiff M N k (tensorIncl M N h a b) =
        tensorIncl M N ((add_right_comm p 1 q).trans (congrArg (· + 1) h)) (M.diff p a) b +
        koszulSign p •
          tensorIncl M N ((add_assoc p q 1).symm.trans (congrArg (· + 1) h)) a (N.diff q b) :=
    fun M N {p q k} h a b =>
      DirectSum.toModule_lof R (ι := Bideg k)
        (M := fun pq => TensorProduct R (M.obj pq.1.1) (N.obj pq.1.2))
        (⟨(p, q), h⟩ : Bideg k) (a ⊗ₜ[R] b)
  let mkL1 : ∀ {x y y' : T.Obj} {p q pq : ℤ}, p + q = pq → (T.hom y y').obj p →
      ((tensorCochain (T.hom y₀ y) (T.hom x x₀)).obj q →ₗ[R]
        (tensorCochain (T.hom y₀ y') (T.hom x x₀)).obj pq) :=
    fun {x _ y' p q pq} h g =>
      DirectSum.toModule R (Bideg q) _ (fun c =>
        let hc : (p + c.1.1) + c.1.2 = pq :=
          (add_assoc p c.1.1 c.1.2).trans ((congrArg (p + ·) c.2).trans h)
        TensorProduct.lift
          ((tensorIncl (T.hom y₀ y') (T.hom x x₀) hc).comp (T.comp rfl g)))
  let mkR1 : ∀ {x' x y : T.Obj} {p q pq : ℤ}, p + q = pq → (T.hom x' x).obj q →
      ((tensorCochain (T.hom y₀ y) (T.hom x x₀)).obj p →ₗ[R]
        (tensorCochain (T.hom y₀ y) (T.hom x' x₀)).obj pq) :=
    fun {x' _ y p q pq} h f =>
      DirectSum.toModule R (Bideg p) _ (fun c =>
        let hc : c.1.1 + (c.1.2 + q) = pq :=
          (add_assoc c.1.1 c.1.2 q).symm.trans ((congrArg (· + q) c.2).trans h)
        TensorProduct.lift
          (LinearMap.mk₂ R
            (fun a b => tensorIncl (T.hom y₀ y) (T.hom x' x₀) hc a (T.comp rfl b f))
            (fun a₁ a₂ b => LinearMap.map_add₂ (tensorIncl _ _ hc) a₁ a₂ (T.comp rfl b f))
            (fun r a b => LinearMap.map_smul₂ (tensorIncl _ _ hc) r a (T.comp rfl b f))
            (fun a b₁ b₂ =>
              (congrArg (tensorIncl _ _ hc a) (LinearMap.map_add₂ (T.comp rfl) b₁ b₂ f)).trans
                (map_add (tensorIncl _ _ hc a) _ _))
            (fun r a b =>
              (congrArg (tensorIncl _ _ hc a) (LinearMap.map_smul₂ (T.comp rfl) r b f)).trans
                (map_smul (tensorIncl _ _ hc a) r _))))
  have evalL : ∀ {x y y' : T.Obj} {p q pq q₁ q₂ r₁ : ℤ}
      (h : p + q = pq) (hq : q₁ + q₂ = q) (h₁ : p + q₁ = r₁) (hr : r₁ + q₂ = pq)
      (g : (T.hom y y').obj p) (a : (T.hom y₀ y).obj q₁) (b : (T.hom x x₀).obj q₂),
      mkL1 h g (tensorIncl (T.hom y₀ y) (T.hom x x₀) hq a b) =
        tensorIncl (T.hom y₀ y') (T.hom x x₀) hr (T.comp h₁ g a) b :=
    fun {x y _ _ q _ _ _ _} _ hq h₁ hr _ a b =>
      (DirectSum.toModule_lof R (ι := Bideg q)
        (M := fun c => TensorProduct R ((T.hom y₀ y).obj c.1.1) ((T.hom x x₀).obj c.1.2))
        (⟨(_, _), hq⟩ : Bideg q) (a ⊗ₜ[R] b)).trans
        (Eq.casesOn h₁ (fun _ => rfl) hr)
  have evalR : ∀ {x' x y : T.Obj} {p q pq p₁ p₂ r₂ : ℤ}
      (h : p + q = pq) (hp : p₁ + p₂ = p) (h₂ : p₂ + q = r₂) (hr : p₁ + r₂ = pq)
      (a : (T.hom y₀ y).obj p₁) (b : (T.hom x x₀).obj p₂) (f : (T.hom x' x).obj q),
      mkR1 h f (tensorIncl (T.hom y₀ y) (T.hom x x₀) hp a b) =
        tensorIncl (T.hom y₀ y) (T.hom x' x₀) hr a (T.comp h₂ b f) :=
    fun {_ x y p _ _ _ _ _} _ hp h₂ hr a b _ =>
      (DirectSum.toModule_lof R (ι := Bideg p)
        (M := fun c => TensorProduct R ((T.hom y₀ y).obj c.1.1) ((T.hom x x₀).obj c.1.2))
        (⟨(_, _), hp⟩ : Bideg p) (a ⊗ₜ[R] b)).trans
        (Eq.casesOn h₂ (fun _ => rfl) hr)
  let mkL : ∀ {x y y' : T.Obj} {p q pq : ℤ}, p + q = pq →
      (T.hom y y').obj p →ₗ[R]
        (tensorCochain (T.hom y₀ y) (T.hom x x₀)).obj q →ₗ[R]
          (tensorCochain (T.hom y₀ y') (T.hom x x₀)).obj pq :=
    fun {_ _ _ p _ pq} h =>
      { toFun := mkL1 h
        map_add' := fun g₁ g₂ =>
          DirectSum.linearMap_ext R (fun c => TensorProduct.ext' (fun a b =>
            let hc : (p + c.1.1) + c.1.2 = pq :=
              (add_assoc p c.1.1 c.1.2).trans ((congrArg (p + ·) c.2).trans h)
            (evalL h c.2 rfl hc (g₁ + g₂) a b).trans
              (((congrArg (fun w => tensorIncl _ _ hc w b)
                (LinearMap.map_add₂ (T.comp rfl) g₁ g₂ a)).trans
                (LinearMap.map_add₂ (tensorIncl _ _ hc) _ _ b)).trans
                (congrArg₂ (· + ·) (evalL h c.2 rfl hc g₁ a b)
                  (evalL h c.2 rfl hc g₂ a b)).symm)))
        map_smul' := fun r g =>
          DirectSum.linearMap_ext R (fun c => TensorProduct.ext' (fun a b =>
            let hc : (p + c.1.1) + c.1.2 = pq :=
              (add_assoc p c.1.1 c.1.2).trans ((congrArg (p + ·) c.2).trans h)
            (evalL h c.2 rfl hc (r • g) a b).trans
              (((congrArg (fun w => tensorIncl _ _ hc w b)
                (LinearMap.map_smul₂ (T.comp rfl) r g a)).trans
                (LinearMap.map_smul₂ (tensorIncl _ _ hc) r _ b)).trans
                (congrArg (r • ·) (evalL h c.2 rfl hc g a b).symm)))) }
  let mkR : ∀ {x' x y : T.Obj} {p q pq : ℤ}, p + q = pq →
      (tensorCochain (T.hom y₀ y) (T.hom x x₀)).obj p →ₗ[R]
        (T.hom x' x).obj q →ₗ[R]
          (tensorCochain (T.hom y₀ y) (T.hom x' x₀)).obj pq :=
    fun {_ _ _ _ q pq} h =>
      LinearMap.flip
        { toFun := mkR1 h
          map_add' := fun f₁ f₂ =>
            DirectSum.linearMap_ext R (fun c => TensorProduct.ext' (fun a b =>
              let hc : c.1.1 + (c.1.2 + q) = pq :=
                (add_assoc c.1.1 c.1.2 q).symm.trans ((congrArg (· + q) c.2).trans h)
              (evalR h c.2 rfl hc a b (f₁ + f₂)).trans
                (((congrArg (tensorIncl _ _ hc a) (map_add (T.comp rfl b) f₁ f₂)).trans
                  (map_add (tensorIncl _ _ hc a) _ _)).trans
                  (congrArg₂ (· + ·) (evalR h c.2 rfl hc a b f₁)
                    (evalR h c.2 rfl hc a b f₂)).symm)))
          map_smul' := fun r f =>
            DirectSum.linearMap_ext R (fun c => TensorProduct.ext' (fun a b =>
              let hc : c.1.1 + (c.1.2 + q) = pq :=
                (add_assoc c.1.1 c.1.2 q).symm.trans ((congrArg (· + q) c.2).trans h)
              (evalR h c.2 rfl hc a b (r • f)).trans
                (((congrArg (tensorIncl _ _ hc a) (map_smul (T.comp rfl b) r f)).trans
                  (map_smul (tensorIncl _ _ hc a) r _)).trans
                  (congrArg (r • ·) (evalR h c.2 rfl hc a b f).symm)))) }
  { val := fun x y => tensorCochain (T.hom y₀ y) (T.hom x x₀)
    actL := fun h => mkL h
    actR := fun h => mkR h
    actL_id := fun x y q u =>
      have hfn : mkL (x := x) (zero_add q) (T.idElem y) = LinearMap.id :=
        DirectSum.linearMap_ext R (fun c => TensorProduct.ext' (fun a b =>
          (evalL (zero_add q) c.2 (zero_add c.1.1) c.2 (T.idElem y) a b).trans
            (congrArg (fun w => tensorIncl _ _ c.2 w b) (T.id_comp c.1.1 a))))
      congrArg (fun K => K u) hfn
    actR_id := fun x y p u =>
      have hfn : (mkR (y := y) (add_zero p)).flip (T.idElem x) = LinearMap.id :=
        DirectSum.linearMap_ext R (fun c => TensorProduct.ext' (fun a b =>
          (evalR (add_zero p) c.2 (add_zero c.1.2) c.2 a b (T.idElem x)).trans
            (congrArg (tensorIncl _ _ c.2 a) (T.comp_id c.1.2 b))))
      congrArg (fun K => K u) hfn
    actL_comp := fun {x _ _ _ p q _ pq _ pqr} hpq hqr h₁ h₂ g₁ g₂ u =>
      have hfn : mkL (x := x) h₁ (T.comp hpq g₁ g₂) = (mkL h₂ g₁).comp (mkL hqr g₂) :=
        DirectSum.linearMap_ext R (fun c => TensorProduct.ext' (fun a b =>
          let hr : (pq + c.1.1) + c.1.2 = pqr :=
            (add_assoc pq c.1.1 c.1.2).trans ((congrArg (pq + ·) c.2).trans h₁)
          let hpa : p + (q + c.1.1) = pq + c.1.1 :=
            (add_assoc p q c.1.1).symm.trans (congrArg (· + c.1.1) hpq)
          (evalL h₁ c.2 rfl hr (T.comp hpq g₁ g₂) a b).trans
            ((congrArg (fun w => tensorIncl _ _ hr w b)
              (T.comp_assoc hpq rfl rfl hpa g₁ g₂ a)).trans
              ((congrArg (mkL h₂ g₁) (evalL hqr c.2 rfl
                  ((add_assoc q c.1.1 c.1.2).trans
                    ((congrArg (q + ·) c.2).trans hqr)) g₂ a b)).trans
                (evalL h₂ _ hpa hr g₁ (T.comp rfl g₂ a) b)).symm)))
      congrArg (fun K => K u) hfn
    actR_comp := fun {_ _ _ y _ q r _ qr pqr} hpq hqr h₁ h₂ u f₁ f₂ =>
      have hfn : ((mkR (y := y) h₁).flip f₂).comp ((mkR hpq).flip f₁) =
          (mkR h₂).flip (T.comp hqr f₁ f₂) :=
        DirectSum.linearMap_ext R (fun c => TensorProduct.ext' (fun a b =>
          let hr : c.1.1 + (c.1.2 + qr) = pqr :=
            (add_assoc c.1.1 c.1.2 qr).symm.trans ((congrArg (· + qr) c.2).trans h₂)
          let hbf : (c.1.2 + q) + r = c.1.2 + qr :=
            (add_assoc c.1.2 q r).trans (congrArg (c.1.2 + ·) hqr)
          ((congrArg ((mkR h₁).flip f₂)
              (evalR hpq c.2 rfl
                ((add_assoc c.1.1 c.1.2 q).symm.trans ((congrArg (· + q) c.2).trans hpq))
                a b f₁)).trans
            (evalR h₁ _ hbf hr a (T.comp rfl b f₁) f₂)).trans
            ((congrArg (tensorIncl _ _ hr a) (T.comp_assoc rfl hqr hbf rfl b f₁ f₂)).trans
              (evalR h₂ c.2 rfl hr a b (T.comp hqr f₁ f₂)).symm)))
      congrArg (fun K => K u) hfn
    actL_actR := fun {_ _ _ _ p _ r _ _ pqr} hpq hqr h₁ h₂ g u f =>
      have hfn : ((mkR h₁).flip f).comp (mkL hpq g) = (mkL h₂ g).comp ((mkR hqr).flip f) :=
        DirectSum.linearMap_ext R (fun c => TensorProduct.ext' (fun a b =>
          let hr : (p + c.1.1) + (c.1.2 + r) = pqr :=
            (add_assoc (p + c.1.1) c.1.2 r).symm.trans
              ((congrArg (· + r)
                ((add_assoc p c.1.1 c.1.2).trans ((congrArg (p + ·) c.2).trans hpq))).trans h₁)
          ((congrArg ((mkR h₁).flip f)
              (evalL hpq c.2 rfl
                ((add_assoc p c.1.1 c.1.2).trans ((congrArg (p + ·) c.2).trans hpq)) g a b)).trans
            (evalR h₁ _ rfl hr (T.comp rfl g a) b f)).trans
            ((congrArg (mkL h₂ g)
                (evalR hqr c.2 rfl
                  ((add_assoc c.1.1 c.1.2 r).symm.trans ((congrArg (· + r) c.2).trans hqr))
                  a b f)).trans
              (evalL h₂ _ rfl hr g a (T.comp rfl b f))).symm))
      congrArg (fun K => K u) hfn
    diff_actL := fun {x y y' p q pq} h g u =>
      let h1 : (p + 1) + q = pq + 1 := (add_right_comm p 1 q).trans (congrArg (· + 1) h)
      let h2 : p + (q + 1) = pq + 1 := (add_assoc p q 1).symm.trans (congrArg (· + 1) h)
      let R1 : (tensorCochain (T.hom y₀ y) (T.hom x x₀)).obj q →ₗ[R]
          (tensorCochain (T.hom y₀ y') (T.hom x x₀)).obj (pq + 1) :=
        mkL (x := x) h1 ((T.hom y y').diff p g)
      let R2 : (tensorCochain (T.hom y₀ y) (T.hom x x₀)).obj q →ₗ[R]
          (tensorCochain (T.hom y₀ y') (T.hom x x₀)).obj (pq + 1) :=
        (mkL (x := x) h2 g).comp (tensorDiff (T.hom y₀ y) (T.hom x x₀) q)
      have hfn : (tensorDiff (T.hom y₀ y') (T.hom x x₀) pq).comp (mkL (x := x) h g) =
          R1 + koszulSign p • R2 :=
        DirectSum.linearMap_ext R (fun (c : Bideg q) => TensorProduct.ext' (fun a b =>
          let hc : (p + c.1.1) + c.1.2 = pq :=
            (add_assoc p c.1.1 c.1.2).trans ((congrArg (p + ·) c.2).trans h)
          let e1 : (p + c.1.1 + 1) + c.1.2 = pq + 1 :=
            (add_right_comm (p + c.1.1) 1 c.1.2).trans (congrArg (· + 1) hc)
          let e2 : (p + c.1.1) + (c.1.2 + 1) = pq + 1 :=
            (add_assoc (p + c.1.1) c.1.2 1).symm.trans (congrArg (· + 1) hc)
          let t1 := tensorIncl (T.hom y₀ y') (T.hom x x₀) e1
            (T.comp (add_right_comm p 1 c.1.1) ((T.hom y y').diff p g) a) b
          let t2 := tensorIncl (T.hom y₀ y') (T.hom x x₀) e1
            (T.comp (add_assoc p c.1.1 1).symm g ((T.hom y₀ y).diff c.1.1 a)) b
          let t3 := tensorIncl (T.hom y₀ y') (T.hom x x₀) e2
            (T.comp rfl g a) ((T.hom x x₀).diff c.1.2 b)
          ((congrArg (tensorDiff _ _ pq) (evalL h c.2 rfl hc g a b)).trans
            ((dPure _ _ hc (T.comp rfl g a) b).trans
              ((congrArg (· + koszulSign (p + c.1.1) • t3)
                ((congrArg (fun w => tensorIncl _ _ e1 w b) (T.diff_comp rfl g a)).trans
                  ((LinearMap.map_add₂ _ _ _ b).trans
                    (congrArg (t1 + ·) (map_zsmul ((tensorIncl _ _ e1).flip b) _ _))))).trans
                ((add_assoc t1 _ _).trans
                  (congrArg (fun s => t1 + (koszulSign p • t2 + s • t3))
                    (signAdd p c.1.1)))))).trans
            (congrArg₂ (· + ·)
              (evalL h1 c.2 (add_right_comm p 1 c.1.1) e1 ((T.hom y y').diff p g) a b).symm
              (((congrArg (koszulSign p • t2 + ·) (mul_smul _ _ t3)).trans
                (smul_add (koszulSign p) t2 _).symm).trans
                (congrArg (koszulSign p • ·)
                  ((congrArg (mkL h2 g) (dPure _ _ c.2 a b)).trans
                    ((map_add (mkL h2 g) _ _).trans
                      (congrArg₂ (· + ·)
                        (evalL h2 _ (add_assoc p c.1.1 1).symm e1 g _ b)
                        ((map_zsmul (mkL h2 g) (koszulSign c.1.1) _).trans
                          (congrArg (koszulSign c.1.1 • ·) (evalL h2 _ rfl e2 g a _)))))).symm)))))
      congrArg (fun K => K u) hfn
    diff_actR := fun {x' x y p q pq} h u f =>
      let h1 : (p + 1) + q = pq + 1 := (add_right_comm p 1 q).trans (congrArg (· + 1) h)
      let h2 : p + (q + 1) = pq + 1 := (add_assoc p q 1).symm.trans (congrArg (· + 1) h)
      let R1 : (tensorCochain (T.hom y₀ y) (T.hom x x₀)).obj p →ₗ[R]
          (tensorCochain (T.hom y₀ y) (T.hom x' x₀)).obj (pq + 1) :=
        ((mkR (y := y) h1).flip f).comp (tensorDiff (T.hom y₀ y) (T.hom x x₀) p)
      let R2 : (tensorCochain (T.hom y₀ y) (T.hom x x₀)).obj p →ₗ[R]
          (tensorCochain (T.hom y₀ y) (T.hom x' x₀)).obj (pq + 1) :=
        (mkR (y := y) h2).flip ((T.hom x' x).diff q f)
      have hfn : (tensorDiff (T.hom y₀ y) (T.hom x' x₀) pq).comp ((mkR (y := y) h).flip f) =
          R1 + koszulSign p • R2 :=
        DirectSum.linearMap_ext R (fun (c : Bideg p) => TensorProduct.ext' (fun a b =>
          let hc : c.1.1 + (c.1.2 + q) = pq :=
            (add_assoc c.1.1 c.1.2 q).symm.trans ((congrArg (· + q) c.2).trans h)
          let e1 : (c.1.1 + 1) + (c.1.2 + q) = pq + 1 :=
            (add_right_comm c.1.1 1 (c.1.2 + q)).trans (congrArg (· + 1) hc)
          let e2 : c.1.1 + (c.1.2 + q + 1) = pq + 1 :=
            (add_assoc c.1.1 (c.1.2 + q) 1).symm.trans (congrArg (· + 1) hc)
          let t1 := tensorIncl (T.hom y₀ y) (T.hom x' x₀) e1
            ((T.hom y₀ y).diff c.1.1 a) (T.comp rfl b f)
          let t2 := tensorIncl (T.hom y₀ y) (T.hom x' x₀) e2
            a (T.comp (add_right_comm c.1.2 1 q) ((T.hom x x₀).diff c.1.2 b) f)
          let t3 := tensorIncl (T.hom y₀ y) (T.hom x' x₀) e2
            a (T.comp (add_assoc c.1.2 q 1).symm b ((T.hom x' x).diff q f))
          have hs : koszulSign c.1.1 * koszulSign c.1.2 = koszulSign p :=
            (signAdd c.1.1 c.1.2).symm.trans (congrArg koszulSign c.2)
          ((congrArg (tensorDiff _ _ pq) (evalR h c.2 rfl hc a b f)).trans
            ((dPure _ _ hc a (T.comp rfl b f)).trans
              ((congrArg (t1 + ·)
                ((congrArg (koszulSign c.1.1 • ·)
                  ((congrArg (tensorIncl _ _ e2 a) (T.diff_comp rfl b f)).trans
                    ((map_add _ _ _).trans (congrArg (t2 + ·) (map_zsmul _ _ _))))).trans
                  ((smul_add (koszulSign c.1.1) t2 _).trans
                    (congrArg (koszulSign c.1.1 • t2 + ·)
                      ((mul_smul _ _ t3).symm.trans (congrArg (· • t3) hs)))))).trans
                (add_assoc t1 _ _).symm))).trans
            (congrArg₂ (· + ·)
              ((congrArg ((mkR h1).flip f) (dPure _ _ c.2 a b)).trans
                ((map_add ((mkR h1).flip f) _ _).trans
                  (congrArg₂ (· + ·)
                    (evalR h1 _ rfl e1 _ b f)
                    ((map_zsmul ((mkR h1).flip f) (koszulSign c.1.1) _).trans
                      (congrArg (koszulSign c.1.1 • ·)
                        (evalR h1 _ (add_right_comm c.1.2 1 q) e2 a _ f)))))).symm
              (congrArg (koszulSign p • ·)
                (evalR h2 c.2 (add_assoc c.1.2 q 1).symm e2 a b _).symm))))
      congrArg (fun K => K u) hfn }

/-- Cochain shift `B[k]` of a `(T, T)`-dg-bimodule. -/
def shiftBimodule {R : Type u} [CommRing R] {T : DGCat.{u} R}
    (B : DGBimodule T) (k : ℤ) : DGBimodule T where
  val x y := shiftCochain (B.val x y) k
  actL {_ _ _ p q _} h :=
    koszulSign (p * k) • B.actL ((add_assoc p q k).symm.trans (congrArg (· + k) h))
  actR {_ _ _ p q _} h := B.actR ((add_right_comm p k q).trans (congrArg (· + k) h))
  actL_id x y q b :=
    (congrArg (· • B.actL (zero_add (q + k)) (T.idElem y) b)
      (congrArg koszulSign (zero_mul k))).trans ((one_smul ℤ _).trans (B.actL_id x y (q + k) b))
  actR_id x y p b := B.actR_id x y (p + k) b
  actL_comp {_ _ _ _ p q r pq qr _} hpq hqr h₁ h₂ g₁ g₂ b :=
    have signAdd : ∀ a c : ℤ, koszulSign (a + c) = koszulSign a * koszulSign c :=
      fun a c =>
        dite (Even a)
          (fun ha =>
            have ea : koszulSign a = 1 := if_pos ha
            dite (Even c)
              (fun hc =>
                have ec : koszulSign c = 1 := if_pos hc
                (if_pos (ha.add hc)).trans (congrArg₂ (· * ·) ea ec).symm)
              (fun hc =>
                have ec : koszulSign c = -1 := if_neg hc
                (if_neg (fun h => hc ((Int.even_add.mp h).mp ha))).trans
                  (congrArg₂ (· * ·) ea ec).symm))
          (fun ha =>
            have ea : koszulSign a = -1 := if_neg ha
            dite (Even c)
              (fun hc =>
                have ec : koszulSign c = 1 := if_pos hc
                (if_neg (fun h => ha ((Int.even_add.mp h).mpr hc))).trans
                  (congrArg₂ (· * ·) ea ec).symm)
              (fun hc =>
                have ec : koszulSign c = -1 := if_neg hc
                (if_pos (Int.even_add.mpr (iff_of_false ha hc))).trans
                  (congrArg₂ (· * ·) ea ec).symm))
    have hs : koszulSign (pq * k) = koszulSign (p * k) * koszulSign (q * k) :=
      (congrArg koszulSign ((congrArg (· * k) hpq.symm).trans (add_mul p q k))).trans
        (signAdd (p * k) (q * k))
    (congrArg₂ (· • ·) hs
      (B.actL_comp hpq ((add_assoc q r k).symm.trans (congrArg (· + k) hqr))
        ((add_assoc pq r k).symm.trans (congrArg (· + k) h₁))
        ((add_assoc p qr k).symm.trans (congrArg (· + k) h₂)) g₁ g₂ b)).trans
      ((mul_smul _ _ _).trans (congrArg (koszulSign (p * k) • ·) (map_zsmul _ _ _).symm))
  actR_comp hpq hqr h₁ h₂ b f₁ f₂ :=
    B.actR_comp ((add_right_comm _ k _).trans (congrArg (· + k) hpq)) hqr
      ((add_right_comm _ k _).trans (congrArg (· + k) h₁))
      ((add_right_comm _ k _).trans (congrArg (· + k) h₂)) b f₁ f₂
  actL_actR {_ _ _ _ p q r pq qr _} hpq hqr h₁ h₂ g b f :=
    (map_zsmul ((B.actR _).flip f) (koszulSign (p * k)) _).trans
      (congrArg (koszulSign (p * k) • ·)
        (B.actL_actR ((add_assoc p q k).symm.trans (congrArg (· + k) hpq))
          ((add_right_comm q k r).trans (congrArg (· + k) hqr))
          ((add_right_comm pq k r).trans (congrArg (· + k) h₁))
          ((add_assoc p qr k).symm.trans (congrArg (· + k) h₂)) g b f))
  diff_actL {x y y' p q pq} h g b :=
    have hcastX : ∀ {a r s : ℤ} (hr : a + (q + k) = r) (e : r = s) (w : (T.hom y y').obj a),
        cochainCast (B.val x y') e (B.actL hr w b) = B.actL (hr.trans e) w b :=
      fun _ e _ => Eq.casesOn e rfl
    have hcastX2 : ∀ {a r s : ℤ} (hr : p + a = r) (e : r = s) (w : (B.val x y).obj a),
        cochainCast (B.val x y') e (B.actL hr g w) = B.actL (hr.trans e) g w :=
      fun _ e _ => Eq.casesOn e rfl
    have hcastB : ∀ {a c : ℤ} (e : a = c) (w : (B.val x y).obj a)
        (ha : p + a = pq + 1 + k) (hc : p + c = pq + 1 + k),
        B.actL hc g (cochainCast (B.val x y) e w) = B.actL ha g w :=
      fun e _ ha hc => Eq.casesOn e (fun _ _ => rfl) ha hc
    let e0 : p + (q + k) = pq + k := (add_assoc p q k).symm.trans (congrArg (· + k) h)
    let ec : pq + k + 1 = pq + 1 + k := add_right_comm pq k 1
    have hs1 : koszulSign k * koszulSign (p * k) = koszulSign ((p + 1) * k) :=
      dite (Even k)
        (fun hk =>
          have e1 : Even (p * k) := hk.mul_left p
          have e2 : Even ((p + 1) * k) := hk.mul_left (p + 1)
          (congrArg₂ (· * ·) (if_pos hk) (if_pos e1)).trans (if_pos e2).symm)
        (fun hk => dite (Even p)
          (fun hp =>
            have e1 : Even (p * k) := hp.mul_right k
            have hp1 : ¬ Even (p + 1) := fun e => Int.not_even_one ((Int.even_add.mp e).mp hp)
            have e2 : ¬ Even ((p + 1) * k) := fun e => (Int.even_mul.mp e).elim hp1 hk
            (congrArg₂ (· * ·) (if_neg hk) (if_pos e1)).trans (if_neg e2).symm)
          (fun hp =>
            have e1 : ¬ Even (p * k) := fun e => (Int.even_mul.mp e).elim hp hk
            have e2 : Even ((p + 1) * k) :=
              (Int.even_add.mpr (iff_of_false hp Int.not_even_one)).mul_right k
            (congrArg₂ (· * ·) (if_neg hk) (if_neg e1)).trans (if_pos e2).symm))
    ((map_zsmul _ (koszulSign (p * k)) _).trans
      ((smul_comm (koszulSign (p * k)) (koszulSign k) _).trans
        ((mul_smul (koszulSign k) (koszulSign (p * k)) _).symm.trans
          ((congrArg (fun w => (koszulSign k * koszulSign (p * k)) •
              cochainCast (B.val x y') ec w) (B.diff_actL e0 g b)).trans
            ((congrArg ((koszulSign k * koszulSign (p * k)) • ·)
              ((map_add _ _ _).trans
                (congrArg₂ (· + ·)
                  (hcastX _ ec ((T.hom y y').diff p g))
                  ((map_zsmul _ (koszulSign p) _).trans
                    (congrArg (koszulSign p • ·) (hcastX2 _ ec _)))))).trans
              (smul_add _ _ _)))))).trans
      (congrArg₂ (· + ·)
        (congrArg (· • _) hs1)
        ((mul_smul _ (koszulSign p) _).symm.trans
          ((congrArg (· • _)
            ((mul_comm (koszulSign k * koszulSign (p * k)) (koszulSign p)).trans
              (congrArg (koszulSign p * ·)
                (mul_comm (koszulSign k) (koszulSign (p * k)))))).trans
            ((mul_smul (koszulSign p) (koszulSign (p * k) * koszulSign k) _).trans
              (congrArg (koszulSign p • ·)
                ((mul_smul (koszulSign (p * k)) (koszulSign k) _).trans
                  (congrArg (koszulSign (p * k) • ·)
                    ((map_zsmul (B.actL _ g) (koszulSign k) _).trans
                      (congrArg (koszulSign k • ·)
                        (hcastB (add_right_comm q k 1) _ _ _))).symm)))))))
  diff_actR {x' x y p q pq} h b f :=
    have hcastY : ∀ {a c : ℤ} (e : a = c) (w : (B.val x y).obj a)
        (ha : a + q = pq + 1 + k) (hc : c + q = pq + 1 + k),
        B.actR hc (cochainCast (B.val x y) e w) f = B.actR ha w f :=
      fun e _ ha hc => Eq.casesOn e (fun _ _ => rfl) ha hc
    have hcastX : ∀ {a r s : ℤ} (hr : a + q = r) (e : r = s) (w : (B.val x y).obj a),
        cochainCast (B.val x' y) e (B.actR hr w f) = B.actR (hr.trans e) w f :=
      fun _ e _ => Eq.casesOn e rfl
    have hcastX2 : ∀ {r s : ℤ} (hr : (p + k) + (q + 1) = r) (e : r = s),
        cochainCast (B.val x' y) e (B.actR hr b ((T.hom x' x).diff q f)) =
          B.actR (hr.trans e) b ((T.hom x' x).diff q f) :=
      fun _ e => Eq.casesOn e rfl
    let e0 : p + k + q = pq + k := (add_right_comm p k q).trans (congrArg (· + k) h)
    let ec : pq + k + 1 = pq + 1 + k := add_right_comm pq k 1
    have hs : koszulSign k * koszulSign (p + k) = koszulSign p :=
      dite (Even k)
        (fun hk => dite (Even p)
          (fun hp =>
            (congrArg₂ (· * ·) (if_pos hk) (if_pos (hp.add hk))).trans (if_pos hp).symm)
          (fun hp =>
            (congrArg₂ (· * ·) (if_pos hk)
              (if_neg (fun hpk => hp ((Int.even_add.mp hpk).mpr hk)))).trans (if_neg hp).symm))
        (fun hk => dite (Even p)
          (fun hp =>
            (congrArg₂ (· * ·) (if_neg hk)
              (if_neg (fun hpk => hk ((Int.even_add.mp hpk).mp hp)))).trans (if_pos hp).symm)
          (fun hp =>
            (congrArg₂ (· * ·) (if_neg hk)
              (if_pos (Int.even_add.mpr (iff_of_false hp hk)))).trans (if_neg hp).symm))
    (congrArg (fun w => koszulSign k • cochainCast (B.val x' y) ec w) (B.diff_actR e0 b f)).trans
      ((congrArg (koszulSign k • ·)
        ((map_add _ _ _).trans
          (congrArg₂ (· + ·)
            (hcastX _ ec ((B.val x y).diff (p + k) b))
            ((map_zsmul _ (koszulSign (p + k)) _).trans
              (congrArg (koszulSign (p + k) • ·) (hcastX2 _ ec)))))).trans
        ((smul_add (koszulSign k) _ _).trans
          (congrArg₂ (· + ·)
            ((map_zsmul ((B.actR _).flip f) (koszulSign k) _).trans
              (congrArg (koszulSign k • ·) (hcastY (add_right_comm p k 1) _ _ _))).symm
            ((mul_smul (koszulSign k) (koszulSign (p + k)) _).symm.trans
              (congrArg (· • _) hs)))))

/-- Mapping cone of a morphism `u : B₁ ⟶ B₂` of `(T, T)`-dg-bimodules. -/
def coneBimodule {R : Type u} [CommRing R] {T : DGCat.{u} R} {B₁ B₂ : DGBimodule T}
    (u : B₁ ⟶ B₂) : DGBimodule T where
  val x y := coneCochain (u.app x y)
  actL {_ _ _ p q pq} h :=
    let h1 : p + (q + 1) = pq + 1 := (add_assoc p q 1).symm.trans (congrArg (· + 1) h)
    { toFun := fun g =>
        { toFun := fun b => (B₂.actL h g b.1, koszulSign p • B₁.actL h1 g b.2)
          map_add' := fun a c =>
            Prod.ext (map_add _ a.1 c.1)
              ((congrArg (koszulSign p • ·) (map_add _ a.2 c.2)).trans (smul_add _ _ _))
          map_smul' := fun r a =>
            Prod.ext (map_smul _ r a.1)
              ((congrArg (koszulSign p • ·) (map_smul _ r a.2)).trans (smul_comm _ r _)) }
      map_add' := fun g₁ g₂ => LinearMap.ext (fun b =>
        Prod.ext (LinearMap.map_add₂ _ g₁ g₂ b.1)
          ((congrArg (koszulSign p • ·) (LinearMap.map_add₂ _ g₁ g₂ b.2)).trans
            (smul_add _ _ _)))
      map_smul' := fun r g => LinearMap.ext (fun b =>
        Prod.ext (LinearMap.map_smul₂ _ r g b.1)
          ((congrArg (koszulSign p • ·) (LinearMap.map_smul₂ _ r g b.2)).trans
            (smul_comm _ r _))) }
  actR {_ _ _ p q pq} h :=
    let h1 : (p + 1) + q = pq + 1 := (add_right_comm p 1 q).trans (congrArg (· + 1) h)
    LinearMap.mk₂ R
      (fun b f => (B₂.actR h b.1 f, B₁.actR h1 b.2 f))
      (fun a c f => Prod.ext (LinearMap.map_add₂ _ a.1 c.1 f) (LinearMap.map_add₂ _ a.2 c.2 f))
      (fun r a f => Prod.ext (LinearMap.map_smul₂ _ r a.1 f) (LinearMap.map_smul₂ _ r a.2 f))
      (fun _ f₁ f₂ => Prod.ext (map_add _ f₁ f₂) (map_add _ f₁ f₂))
      (fun r _ f => Prod.ext (map_smul _ r f) (map_smul _ r f))
  actL_id x y q b := Prod.ext (B₂.actL_id x y q b.1) ((one_smul ℤ _).trans (B₁.actL_id x y _ b.2))
  actR_id x y p b := Prod.ext (B₂.actR_id x y p b.1) (B₁.actR_id x y (p + 1) b.2)
  actL_comp {_ _ _ _ p q r pq qr _} hpq hqr h₁ h₂ g₁ g₂ b :=
    have hs : koszulSign pq = koszulSign p * koszulSign q :=
      hpq ▸ dite (Even p)
        (fun hp =>
          have ep : koszulSign p = 1 := if_pos hp
          dite (Even q)
            (fun hq =>
              have eq' : koszulSign q = 1 := if_pos hq
              (if_pos (hp.add hq)).trans (congrArg₂ (· * ·) ep eq').symm)
            (fun hq =>
              have eq' : koszulSign q = -1 := if_neg hq
              (if_neg (fun e => hq ((Int.even_add.mp e).mp hp))).trans
                (congrArg₂ (· * ·) ep eq').symm))
        (fun hp =>
          have ep : koszulSign p = -1 := if_neg hp
          dite (Even q)
            (fun hq =>
              have eq' : koszulSign q = 1 := if_pos hq
              (if_neg (fun e => hp ((Int.even_add.mp e).mpr hq))).trans
                (congrArg₂ (· * ·) ep eq').symm)
            (fun hq =>
              have eq' : koszulSign q = -1 := if_neg hq
              (if_pos (Int.even_add.mpr (iff_of_false hp hq))).trans
                (congrArg₂ (· * ·) ep eq').symm))
    Prod.ext (B₂.actL_comp hpq hqr h₁ h₂ g₁ g₂ b.1)
      ((congrArg₂ (· • ·) hs
        (B₁.actL_comp hpq ((add_assoc q r 1).symm.trans (congrArg (· + 1) hqr))
          ((add_assoc pq r 1).symm.trans (congrArg (· + 1) h₁))
          ((add_assoc p qr 1).symm.trans (congrArg (· + 1) h₂)) g₁ g₂ b.2)).trans
        ((mul_smul _ _ _).trans (congrArg (koszulSign p • ·) (map_zsmul _ _ _).symm)))
  actR_comp hpq hqr h₁ h₂ b f₁ f₂ :=
    Prod.ext (B₂.actR_comp hpq hqr h₁ h₂ b.1 f₁ f₂)
      (B₁.actR_comp ((add_right_comm _ 1 _).trans (congrArg (· + 1) hpq)) hqr
        ((add_right_comm _ 1 _).trans (congrArg (· + 1) h₁))
        ((add_right_comm _ 1 _).trans (congrArg (· + 1) h₂)) b.2 f₁ f₂)
  actL_actR {_ _ _ _ p q r pq qr _} hpq hqr h₁ h₂ g b f :=
    Prod.ext (B₂.actL_actR hpq hqr h₁ h₂ g b.1 f)
      ((map_zsmul ((B₁.actR _).flip f) (koszulSign p) _).trans
        (congrArg (koszulSign p • ·)
          (B₁.actL_actR ((add_assoc p q 1).symm.trans (congrArg (· + 1) hpq))
            ((add_right_comm q 1 r).trans (congrArg (· + 1) hqr))
            ((add_right_comm pq 1 r).trans (congrArg (· + 1) h₁))
            ((add_assoc p qr 1).symm.trans (congrArg (· + 1) h₂)) g b.2 f)))
  diff_actL {x _ y' p q pq} h g b :=
    let h1 : p + (q + 1) = pq + 1 := (add_assoc p q 1).symm.trans (congrArg (· + 1) h)
    have hs1 : koszulSign (p + 1) = -koszulSign p :=
      dite (Even p)
        (fun hp =>
          (if_neg (fun e => Int.not_even_one ((Int.even_add.mp e).mp hp))).trans
            (congrArg Neg.neg (if_pos hp)).symm)
        (fun hp =>
          have e1 : koszulSign (p + 1) = 1 :=
            if_pos (Int.even_add.mpr (iff_of_false hp Int.not_even_one))
          have e2 : koszulSign p = -1 := if_neg hp
          e1.trans (congrArg Neg.neg e2).symm)
    Prod.ext
      ((congrArg₂ (· + ·)
        (B₂.diff_actL h g b.1)
        ((map_zsmul ((u.app x y').app (pq + 1)) (koszulSign p) _).trans
          (congrArg (koszulSign p • ·) (u.comm_actL h1 g b.2)))).trans
        ((add_assoc _ _ _).trans
          (congrArg (_ + ·)
            ((smul_add (koszulSign p) _ _).symm.trans
              (congrArg (koszulSign p • ·) (map_add (B₂.actL h1 g) _ _).symm)))))
      (((congrArg Neg.neg
          ((map_zsmul ((B₁.val x y').diff (pq + 1)) (koszulSign p) _).trans
            ((congrArg (koszulSign p • ·) (B₁.diff_actL h1 g b.2)).trans
              (smul_add (koszulSign p) _ _)))).trans
        (neg_add _ _)).trans
        (congrArg₂ (· + ·)
          ((neg_smul (koszulSign p) _).symm.trans (congrArg (· • _) hs1.symm))
          ((congrArg (koszulSign p • ·)
            ((congrArg (koszulSign p • ·) (map_neg (B₁.actL _ g) _)).trans
              (smul_neg (koszulSign p) _))).trans
            (smul_neg (koszulSign p) _)).symm))
  diff_actR {_ _ _ p q pq} h b f :=
    let h1 : (p + 1) + q = pq + 1 := (add_right_comm p 1 q).trans (congrArg (· + 1) h)
    have hs : -koszulSign (p + 1) = koszulSign p :=
      dite (Even p)
        (fun hp =>
          (congrArg Neg.neg
            (if_neg (fun e => Int.not_even_one ((Int.even_add.mp e).mp hp)))).trans
            (if_pos hp).symm)
        (fun hp =>
          (congrArg Neg.neg
            (if_pos (Int.even_add.mpr (iff_of_false hp Int.not_even_one)))).trans
            (if_neg hp).symm)
    Prod.ext
      ((congrArg₂ (· + ·) (B₂.diff_actR h b.1 f) (u.comm_actR h1 b.2 f)).trans
        ((add_right_comm _ _ _).trans
          (congrArg (· + _) (LinearMap.map_add₂ (B₂.actR h1) _ _ f).symm)))
      ((congrArg Neg.neg (B₁.diff_actR h1 b.2 f)).trans
        ((neg_add _ _).trans
          (congrArg₂ (· + ·)
            (map_neg ((B₁.actR _).flip f) _).symm
            ((neg_smul (koszulSign (p + 1)) _).symm.trans (congrArg (· • _) hs)))))

/-- Perfect `(T, T)`-dg-bimodules: the thick triangulated subcategory of `D(T^op ⊗_R T)` generated
by the representable bimodules `T(y₀, -) ⊗_R T(-, x₀)`. -/
inductive IsPerfectBimodule {R : Type u} [CommRing R] (T : DGCat.{u} R) :
    DGBimodule T → Prop where
  | zero : IsPerfectBimodule T (zeroBimodule T)
  | rep (y₀ x₀ : T.Obj) : IsPerfectBimodule T (repBimodule T y₀ x₀)
  | shift {B : DGBimodule T} (k : ℤ) :
      IsPerfectBimodule T B → IsPerfectBimodule T (shiftBimodule B k)
  | cone {B₁ B₂ : DGBimodule T} (u : B₁ ⟶ B₂) :
      IsPerfectBimodule T B₁ → IsPerfectBimodule T B₂ → IsPerfectBimodule T (coneBimodule u)
  | ofIso {B₁ B₂ : DGBimodule T} :
      IsPerfectBimodule T B₁ →
      Nonempty ((dgBimodQuasiIso T).Q.obj B₁ ≅ (dgBimodQuasiIso T).Q.obj B₂) →
      IsPerfectBimodule T B₂
  | retract {B₁ B₂ : DGBimodule T}
      (i : (dgBimodQuasiIso T).Q.obj B₂ ⟶ (dgBimodQuasiIso T).Q.obj B₁)
      (r : (dgBimodQuasiIso T).Q.obj B₁ ⟶ (dgBimodQuasiIso T).Q.obj B₂) :
      i ≫ r = 𝟙 ((dgBimodQuasiIso T).Q.obj B₂) →
      IsPerfectBimodule T B₁ → IsPerfectBimodule T B₂

/-- Smoothness of a small `R`-dg-category (Toën-Vaquié): there exists a locally h-projective
quasi-equivalent resolution `Q ⟶ T` whose diagonal bimodule is perfect in `D(Q^op ⊗_R Q)`. -/
def IsSmooth {R : Type u} [CommRing R] (T : DGCat.{u} R) : Prop :=
  ∃ (Q : DGCat.{u} R) (p : Q ⟶ T),
    IsLocHProj Q ∧ quasiEquiv R p ∧ IsPerfectBimodule Q (diagBimodule Q)

/-- A small `R`-dg-category is smooth and proper if it is both smooth and proper. -/
def IsSmoothProper {R : Type u} [CommRing R] (T : DGCat.{u} R) : Prop :=
  IsSmooth T ∧ IsProper T

/-- The homotopy category `Ho(dg-cat / R)`, localization of small `R`-dg-categories at the
quasi-equivalences. -/
abbrev HoDGCat (R : Type u) [CommRing R] : Type (u + 1) :=
  (quasiEquiv R).Localization

/-- The full subcategory `Ho(smooth proper dg-cat / R)` of `Ho(dg-cat / R)` spanned by smooth and
proper `R`-dg-categories. -/
def HoSmoothProperDGCat (R : Type u) [CommRing R] : Type (u + 1) :=
  {X : HoDGCat.{u} R //
    ∃ T : DGCat.{u} R, IsSmoothProper T ∧ Nonempty (X ≅ (quasiEquiv R).Q.obj T)}

noncomputable instance hoSmoothProperCategory (R : Type u) [CommRing R] :
    Category (HoSmoothProperDGCat.{u} R) where
  Hom X Y := X.1 ⟶ Y.1
  id X := 𝟙 X.1
  comp f g := f ≫ g

/-- Extension of scalars `S ⊗_R M` of a cochain complex along `φ : R →+* S`. -/
noncomputable def baseChangeCochain {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : CochainMod.{u} R) : CochainMod.{u} S where
  obj n := @TensorProduct R _ S (M.obj n) _ _ (RingHom.toAlgebra φ).toModule _
  instAdd _ :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    inferInstance
  instMod _ :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    inferInstance
  diff n :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    LinearMap.baseChange S (M.diff n)
  diff_diff n x :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    TensorProduct.induction_on x (map_zero _)
      (fun s m => (congrArg (s ⊗ₜ[R] ·) (M.diff_diff n m)).trans (TensorProduct.tmul_zero _ s))
      (fun u v hu hv =>
        (congrArg (LinearMap.baseChange S (M.diff (n + 1))) (map_add _ u v)).trans
          ((map_add _ _ _).trans ((congrArg₂ (· + ·) hu hv).trans (add_zero 0))))

/-- Bilinear extension of scalars `(S ⊗_R M) →ₗ[S] (S ⊗_R N) →ₗ[S] (S ⊗_R P)` of an `R`-bilinear
map `b : M →ₗ[R] N →ₗ[R] P`. -/
noncomputable def baseChangeBilin {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {M N P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (b : M →ₗ[R] N →ₗ[R] P) :
    TensorProduct R S M →ₗ[S] TensorProduct R S N →ₗ[S] TensorProduct R S P :=
  let stepR : S → M → (TensorProduct R S N →ₗ[S] TensorProduct R S P) := fun s₁ m =>
    LinearMap.lsmul S (TensorProduct R S P) s₁ ∘ₗ LinearMap.baseChange S (b m)
  let stepM : S → (M →ₗ[R] (TensorProduct R S N →ₗ[S] TensorProduct R S P)) := fun s₁ =>
    { toFun := stepR s₁
      map_add' := fun m₁ m₂ => LinearMap.ext (fun z =>
        TensorProduct.induction_on z (add_zero 0).symm
          (fun s₂ n =>
            (congrArg ((s₁ * s₂) ⊗ₜ[R] ·) (LinearMap.map_add₂ b m₁ m₂ n)).trans
              (TensorProduct.tmul_add _ _ _))
          (fun u v hu hv =>
            (map_add _ u v).trans
              ((congrArg₂ (· + ·) hu hv).trans
                ((add_add_add_comm _ _ _ _).trans
                  (congrArg₂ (· + ·) (map_add (stepR s₁ m₁) u v)
                    (map_add (stepR s₁ m₂) u v)).symm))))
      map_smul' := fun r m => LinearMap.ext (fun z =>
        TensorProduct.induction_on z (smul_zero r).symm
          (fun s₂ n =>
            (congrArg ((s₁ * s₂) ⊗ₜ[R] ·) (LinearMap.map_smul₂ b r m n)).trans
              ((TensorProduct.smul_tmul r (s₁ * s₂) (b m n)).symm.trans
                (congrArg (· ⊗ₜ[R] b m n)
                  ((Algebra.smul_def r (s₁ * s₂)).trans
                    (Algebra.smul_def r (s₁ • s₂)).symm))))
          (fun u v hu hv =>
            (map_add _ u v).trans
              ((congrArg₂ (· + ·) hu hv).trans
                ((smul_add r _ _).symm.trans (congrArg (r • ·) (map_add _ u v).symm))))) }
  TensorProduct.AlgebraTensorModule.lift
    { toFun := stepM
      map_add' := fun s₁ s₁' => LinearMap.ext (fun m => LinearMap.ext (fun z =>
        TensorProduct.induction_on z (add_zero 0).symm
          (fun s₂ n =>
            (congrArg (· ⊗ₜ[R] b m n) (add_mul s₁ s₁' s₂)).trans (TensorProduct.add_tmul _ _ _))
          (fun u v hu hv =>
            (map_add _ u v).trans
              ((congrArg₂ (· + ·) hu hv).trans
                ((add_add_add_comm _ _ _ _).trans
                  (congrArg₂ (· + ·) (map_add (stepR s₁ m) u v)
                    (map_add (stepR s₁' m) u v)).symm)))))
      map_smul' := fun s s₁ => LinearMap.ext (fun m => LinearMap.ext (fun z =>
        TensorProduct.induction_on z (smul_zero s).symm
          (fun s₂ n => congrArg (· ⊗ₜ[R] b m n) (mul_assoc s s₁ s₂))
          (fun u v hu hv =>
            (map_add _ u v).trans
              ((congrArg₂ (· + ·) hu hv).trans
                ((smul_add s _ _).symm.trans (congrArg (s • ·) (map_add _ u v).symm)))))) }

/-- Extension of scalars `S ⊗_R Q` of a small `R`-dg-category along `φ : R →+* S`. -/
noncomputable def baseChange {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (Q : DGCat.{u} R) : DGCat.{u} S where
  Obj := Q.Obj
  hom x y := baseChangeCochain φ (Q.hom x y)
  idElem x :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    (1 : S) ⊗ₜ[R] Q.idElem x
  id_closed x :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    (congrArg ((1 : S) ⊗ₜ[R] ·) (Q.id_closed x)).trans (TensorProduct.tmul_zero _ (1 : S))
  comp h :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    baseChangeBilin (Q.comp h)
  comp_id {x y} p u :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    let B := baseChangeBilin (Q.comp (x := x) (y := x) (z := y) (add_zero p))
    let e : TensorProduct R S ((Q.hom x x).obj 0) := (1 : S) ⊗ₜ[R] Q.idElem x
    TensorProduct.induction_on u (LinearMap.map_zero₂ B e)
      (fun s g => congrArg₂ (TensorProduct.tmul R) (mul_one s) (Q.comp_id p g))
      (fun w₁ w₂ h₁ h₂ => (LinearMap.map_add₂ B w₁ w₂ e).trans (congrArg₂ (· + ·) h₁ h₂))
  id_comp {x y} q u :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    let B := baseChangeBilin (Q.comp (x := x) (y := y) (z := y) (zero_add q))
      ((1 : S) ⊗ₜ[R] Q.idElem y)
    TensorProduct.induction_on u (map_zero B)
      (fun s f => congrArg₂ (TensorProduct.tmul R) (one_mul s) (Q.id_comp q f))
      (fun w₁ w₂ h₁ h₂ => (map_add B w₁ w₂).trans (congrArg₂ (· + ·) h₁ h₂))
  comp_assoc {_ _ _ _ _ _ _ _ _ _} hpq hqr h₁ h₂ a b c :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    let Bpq := baseChangeBilin (Q.comp hpq)
    let Bqr := baseChangeBilin (Q.comp hqr)
    let B1 := baseChangeBilin (Q.comp h₁)
    let B2 := baseChangeBilin (Q.comp h₂)
    TensorProduct.induction_on a
      ((congrArg (fun w => B1 w c) (LinearMap.map_zero₂ Bpq b)).trans
        ((LinearMap.map_zero₂ B1 c).trans (LinearMap.map_zero₂ B2 (Bqr b c)).symm))
      (fun s₁ u₁ =>
        TensorProduct.induction_on b
          ((congrArg (fun w => B1 w c) (map_zero (Bpq _))).trans
            ((LinearMap.map_zero₂ B1 c).trans
              ((congrArg (B2 _) (LinearMap.map_zero₂ Bqr c)).trans (map_zero (B2 _))).symm))
          (fun s₂ u₂ =>
            TensorProduct.induction_on c
              ((map_zero (B1 _)).trans
                ((congrArg (B2 _) (map_zero (Bqr _))).trans (map_zero (B2 _))).symm)
              (fun s₃ u₃ =>
                congrArg₂ (TensorProduct.tmul R) (mul_assoc s₁ s₂ s₃)
                  (Q.comp_assoc hpq hqr h₁ h₂ u₁ u₂ u₃))
              (fun c₁ c₂ hc₁ hc₂ =>
                (map_add (B1 _) c₁ c₂).trans
                  ((congrArg₂ (· + ·) hc₁ hc₂).trans
                    ((congrArg (B2 _) (map_add (Bqr _) c₁ c₂)).trans
                      (map_add (B2 _) _ _)).symm)))
          (fun b₁ b₂ hb₁ hb₂ =>
            ((congrArg (fun w => B1 w c) (map_add (Bpq _) b₁ b₂)).trans
              ((LinearMap.map_add₂ B1 _ _ c).trans (congrArg₂ (· + ·) hb₁ hb₂))).trans
              ((congrArg (B2 _) (LinearMap.map_add₂ Bqr b₁ b₂ c)).trans
                (map_add (B2 _) _ _)).symm))
      (fun a₁ a₂ ha₁ ha₂ =>
        ((congrArg (fun w => B1 w c) (LinearMap.map_add₂ Bpq a₁ a₂ b)).trans
          ((LinearMap.map_add₂ B1 _ _ c).trans (congrArg₂ (· + ·) ha₁ ha₂))).trans
          (LinearMap.map_add₂ B2 a₁ a₂ (Bqr b c)).symm)
  diff_comp {x y z p q pq} h g f :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    let hp1 : (p + 1) + q = pq + 1 := (add_right_comm p 1 q).trans (congrArg (· + 1) h)
    let hq1 : p + (q + 1) = pq + 1 := (add_assoc p q 1).symm.trans (congrArg (· + 1) h)
    let L := (baseChangeBilin (Q.comp h)).compr₂ (LinearMap.baseChange S ((Q.hom x z).diff pq))
    let K1 : TensorProduct R S ((Q.hom y z).obj p) →ₗ[S]
        TensorProduct R S ((Q.hom x y).obj q) →ₗ[S]
        TensorProduct R S ((Q.hom x z).obj (pq + 1)) :=
      (baseChangeBilin (Q.comp hp1)).comp (LinearMap.baseChange S ((Q.hom y z).diff p))
    let K2 : TensorProduct R S ((Q.hom y z).obj p) →ₗ[S]
        TensorProduct R S ((Q.hom x y).obj q) →ₗ[S]
        TensorProduct R S ((Q.hom x z).obj (pq + 1)) :=
      LinearMap.flip
        ((LinearMap.flip (baseChangeBilin (Q.comp hq1))).comp
          (LinearMap.baseChange S ((Q.hom x y).diff q)))
    let K := K1 + koszulSign p • K2
    have hLK : L g f = K g f :=
      TensorProduct.induction_on g
        ((LinearMap.map_zero₂ L f).trans (LinearMap.map_zero₂ K f).symm)
        (fun s₁ u₁ =>
          TensorProduct.induction_on f
            ((map_zero (L (s₁ ⊗ₜ[R] u₁))).trans (map_zero (K (s₁ ⊗ₜ[R] u₁))).symm)
            (fun s₂ u₂ =>
              (congrArg ((s₁ * s₂) ⊗ₜ[R] ·) (Q.diff_comp h u₁ u₂)).trans
                ((TensorProduct.tmul_add _ _ _).trans
                  (congrArg (_ + ·) (map_zsmul (TensorProduct.mk R S _ (s₁ * s₂)) _ _))))
            (fun v₁ v₂ hv₁ hv₂ =>
              (map_add (L (s₁ ⊗ₜ[R] u₁)) v₁ v₂).trans
                ((congrArg₂ (· + ·) hv₁ hv₂).trans (map_add (K (s₁ ⊗ₜ[R] u₁)) v₁ v₂).symm)))
        (fun u₁ u₂ hu₁ hu₂ =>
          (LinearMap.map_add₂ L u₁ u₂ f).trans
            ((congrArg₂ (· + ·) hu₁ hu₂).trans (LinearMap.map_add₂ K u₁ u₂ f).symm))
    hLK

/-- Functorial action of `baseChange φ` on dg-functors. -/
noncomputable def baseChangeMap {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {Q₁ Q₂ : DGCat.{u} R} (F : Q₁ ⟶ Q₂) :
    baseChange φ Q₁ ⟶ baseChange φ Q₂ where
  onObj := F.onObj
  onHom x y :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    { app := fun n => LinearMap.baseChange S ((F.onHom x y).app n)
      comm := fun n (u : TensorProduct R S ((Q₁.hom x y).obj n)) =>
        have hfn :
            (LinearMap.baseChange S ((F.onHom x y).app (n + 1))).comp
              (LinearMap.baseChange S ((Q₁.hom x y).diff n)) =
            (LinearMap.baseChange S ((Q₂.hom (F.onObj x) (F.onObj y)).diff n)).comp
              (LinearMap.baseChange S ((F.onHom x y).app n)) :=
          LinearMap.ext (fun w =>
            TensorProduct.induction_on w
              ((map_zero _).trans (map_zero _).symm)
              (fun s m => congrArg (s ⊗ₜ[R] ·) ((F.onHom x y).comm n m))
              (fun a b ha hb =>
                (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ a b).symm)))
        congrArg (fun H => H u) hfn }
  map_id x :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    congrArg ((1 : S) ⊗ₜ[R] ·) (F.map_id x)
  map_comp {x y z p q pq} h g f :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    let L := (baseChangeBilin (Q₁.comp (x := x) (y := y) (z := z) h)).compr₂
      (LinearMap.baseChange S ((F.onHom x z).app pq))
    let K := LinearMap.flip
      ((LinearMap.flip ((baseChangeBilin (Q₂.comp h)).comp
        (LinearMap.baseChange S ((F.onHom y z).app p)))).comp
        (LinearMap.baseChange S ((F.onHom x y).app q)))
    have hLK : ∀ (g' : TensorProduct R S ((Q₁.hom y z).obj p))
        (f' : TensorProduct R S ((Q₁.hom x y).obj q)), L g' f' = K g' f' :=
      fun g' f' =>
        TensorProduct.induction_on g'
          ((LinearMap.map_zero₂ L f').trans (LinearMap.map_zero₂ K f').symm)
          (fun s₁ u₁ =>
            TensorProduct.induction_on f'
              ((map_zero (L (s₁ ⊗ₜ[R] u₁))).trans (map_zero (K (s₁ ⊗ₜ[R] u₁))).symm)
              (fun s₂ u₂ => congrArg ((s₁ * s₂) ⊗ₜ[R] ·) (F.map_comp h u₁ u₂))
              (fun a b ha hb =>
                (map_add (L (s₁ ⊗ₜ[R] u₁)) a b).trans
                  ((congrArg₂ (· + ·) ha hb).trans (map_add (K (s₁ ⊗ₜ[R] u₁)) a b).symm)))
          (fun a b ha hb =>
            (LinearMap.map_add₂ L a b f').trans
              ((congrArg₂ (· + ·) ha hb).trans (LinearMap.map_add₂ K a b f').symm))
    hLK g f

/-- Canonical dg-functor `R ⊗_R Q ⟶ Q` for `RingHom.id R`. -/
noncomputable def baseChangeIdStd {R : Type u} [CommRing R] (Q : DGCat.{u} R) :
    baseChange (RingHom.id R) Q ⟶ Q where
  onObj := id
  onHom x y :=
    { app := fun n => (TensorProduct.lid R ((Q.hom x y).obj n)).toLinearMap
      comm := fun n (u : TensorProduct R R ((Q.hom x y).obj n)) =>
        let L := ((TensorProduct.lid R ((Q.hom x y).obj (n + 1))).toLinearMap).comp
          (LinearMap.baseChange R ((Q.hom x y).diff n))
        let K := ((Q.hom x y).diff n).comp (TensorProduct.lid R ((Q.hom x y).obj n)).toLinearMap
        have hLK : L u = K u :=
          TensorProduct.induction_on u
            ((map_zero L).trans (map_zero K).symm)
            (fun r m => (map_smul ((Q.hom x y).diff n) r m).symm)
            (fun a b ha hb =>
              (map_add L a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add K a b).symm))
        hLK }
  map_id x := one_smul R (Q.idElem x)
  map_comp {x y z p q pq} h g f :=
    let L := (baseChangeBilin (S := R) (Q.comp (x := x) (y := y) (z := z) h)).compr₂
      (TensorProduct.lid R ((Q.hom x z).obj pq)).toLinearMap
    let K := LinearMap.flip
      ((LinearMap.flip ((Q.comp h).comp
        (TensorProduct.lid R ((Q.hom y z).obj p)).toLinearMap)).comp
        (TensorProduct.lid R ((Q.hom x y).obj q)).toLinearMap)
    have hLK : ∀ (g' : TensorProduct R R ((Q.hom y z).obj p))
        (f' : TensorProduct R R ((Q.hom x y).obj q)), L g' f' = K g' f' :=
      fun g' f' =>
        TensorProduct.induction_on g'
          ((LinearMap.map_zero₂ L f').trans (LinearMap.map_zero₂ K f').symm)
          (fun r₁ u₁ =>
            TensorProduct.induction_on f'
              ((map_zero (L (r₁ ⊗ₜ[R] u₁))).trans (map_zero (K (r₁ ⊗ₜ[R] u₁))).symm)
              (fun r₂ u₂ =>
                (mul_smul r₁ r₂ (Q.comp h u₁ u₂)).trans
                  ((congrArg (r₁ • ·) (map_smul (Q.comp h u₁) r₂ u₂).symm).trans
                    (LinearMap.map_smul₂ (Q.comp h) r₁ u₁ (r₂ • u₂)).symm))
              (fun a b ha hb =>
                (map_add (L (r₁ ⊗ₜ[R] u₁)) a b).trans
                  ((congrArg₂ (· + ·) ha hb).trans (map_add (K (r₁ ⊗ₜ[R] u₁)) a b).symm)))
          (fun a b ha hb =>
            (LinearMap.map_add₂ L a b f').trans
              ((congrArg₂ (· + ·) ha hb).trans (LinearMap.map_add₂ K a b f').symm))
    hLK g f

/-- Canonical dg-functor `R ⊗_R Q ⟶ Q` along `φ = RingHom.id R`. -/
noncomputable def baseChangeId {R : Type u} [CommRing R] {φ : R →+* R}
    (hφ : φ = RingHom.id R) (Q : DGCat.{u} R) : baseChange φ Q ⟶ Q :=
  Eq.casesOn hφ.symm (baseChangeIdStd Q)

/-- Canonical associativity dg-functor `S₂ ⊗_{S₁} (S₁ ⊗_R Q) ⟶ S₂ ⊗_R Q`. -/
noncomputable def baseChangeCompStd {R S₁ S₂ : Type u} [CommRing R] [CommRing S₁] [CommRing S₂]
    (φ₁ : R →+* S₁) (φ₂ : S₁ →+* S₂) (Q : DGCat.{u} R) :
    baseChange φ₂ (baseChange φ₁ Q) ⟶ baseChange (φ₂.comp φ₁) Q where
  onObj := id
  onHom x y :=
    let _ : Algebra R S₁ := RingHom.toAlgebra φ₁
    let _ : Algebra S₁ S₂ := RingHom.toAlgebra φ₂
    let _ : Algebra R S₂ := RingHom.toAlgebra (φ₂.comp φ₁)
    let _ : IsScalarTower R S₁ S₂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let asc : ∀ n : ℤ,
        TensorProduct S₁ S₂ (TensorProduct R S₁ ((Q.hom x y).obj n)) →ₗ[S₂]
          TensorProduct R S₂ ((Q.hom x y).obj n) :=
      fun n =>
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R S₁ S₂ S₂
          ((Q.hom x y).obj n)).toLinearMap
    { app := asc
      comm := fun n u =>
        let L := (asc (n + 1)).comp
          (LinearMap.baseChange S₂ (LinearMap.baseChange S₁ ((Q.hom x y).diff n)))
        let K := (LinearMap.baseChange S₂ ((Q.hom x y).diff n)).comp (asc n)
        have hLK : ∀ w : TensorProduct S₁ S₂ (TensorProduct R S₁ ((Q.hom x y).obj n)),
            L w = K w :=
          fun w =>
            TensorProduct.induction_on w
              ((map_zero L).trans (map_zero K).symm)
              (fun s₂ z =>
                TensorProduct.induction_on z
                  ((congrArg L (TensorProduct.tmul_zero _ s₂)).trans
                    ((map_zero L).trans
                      ((congrArg K (TensorProduct.tmul_zero _ s₂)).trans (map_zero K)).symm))
                  (fun _ _ => rfl)
                  (fun a b ha hb =>
                    ((congrArg L (TensorProduct.tmul_add s₂ a b)).trans
                      ((map_add L _ _).trans (congrArg₂ (· + ·) ha hb))).trans
                      ((congrArg K (TensorProduct.tmul_add s₂ a b)).trans (map_add K _ _)).symm))
              (fun a b ha hb =>
                (map_add L a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add K a b).symm))
        hLK u }
  map_id x :=
    let _ : Algebra R S₁ := RingHom.toAlgebra φ₁
    let _ : Algebra S₁ S₂ := RingHom.toAlgebra φ₂
    let _ : Algebra R S₂ := RingHom.toAlgebra (φ₂.comp φ₁)
    let _ : IsScalarTower R S₁ S₂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    congrArg (· ⊗ₜ[R] Q.idElem x)
      ((Algebra.smul_def (1 : S₁) (1 : S₂)).trans
        ((congrArg (· * (1 : S₂)) (map_one φ₂)).trans (mul_one 1)))
  map_comp {x y z p q pq} h g f :=
    let _ : Algebra R S₁ := RingHom.toAlgebra φ₁
    let _ : Algebra S₁ S₂ := RingHom.toAlgebra φ₂
    let _ : Algebra R S₂ := RingHom.toAlgebra (φ₂.comp φ₁)
    let _ : IsScalarTower R S₁ S₂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let asc : ∀ {a b : Q.Obj} (n : ℤ),
        TensorProduct S₁ S₂ (TensorProduct R S₁ ((Q.hom a b).obj n)) →ₗ[S₂]
          TensorProduct R S₂ ((Q.hom a b).obj n) :=
      fun {a b} n =>
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R S₁ S₂ S₂
          ((Q.hom a b).obj n)).toLinearMap
    let L := (baseChangeBilin (S := S₂) (baseChangeBilin (S := S₁)
      (Q.comp (x := x) (y := y) (z := z) h))).compr₂ (asc pq)
    let K := LinearMap.flip
      ((LinearMap.flip ((baseChangeBilin (S := S₂) (Q.comp h)).comp (asc p))).comp (asc q))
    have hLK : ∀ (g' : TensorProduct S₁ S₂ (TensorProduct R S₁ ((Q.hom y z).obj p)))
        (f' : TensorProduct S₁ S₂ (TensorProduct R S₁ ((Q.hom x y).obj q))),
        L g' f' = K g' f' :=
      fun g' f' =>
        TensorProduct.induction_on g'
          ((LinearMap.map_zero₂ L f').trans (LinearMap.map_zero₂ K f').symm)
          (fun t₁ w₁ =>
            TensorProduct.induction_on f'
              ((map_zero (L (t₁ ⊗ₜ[S₁] w₁))).trans (map_zero (K (t₁ ⊗ₜ[S₁] w₁))).symm)
              (fun t₂ w₂ =>
                TensorProduct.induction_on w₁
                  ((congrArg (fun k => L k (t₂ ⊗ₜ[S₁] w₂))
                      (TensorProduct.tmul_zero _ t₁)).trans
                    ((LinearMap.map_zero₂ L _).trans
                      ((congrArg (fun k => K k (t₂ ⊗ₜ[S₁] w₂))
                        (TensorProduct.tmul_zero _ t₁)).trans (LinearMap.map_zero₂ K _)).symm))
                  (fun s₁ u₁ =>
                    TensorProduct.induction_on w₂
                      ((congrArg (L _) (TensorProduct.tmul_zero _ t₂)).trans
                        ((map_zero _).trans
                          ((congrArg (K _) (TensorProduct.tmul_zero _ t₂)).trans
                            (map_zero _)).symm))
                      (fun s₂ u₂ =>
                        congrArg (· ⊗ₜ[R] Q.comp h u₁ u₂)
                          ((Algebra.smul_def (s₁ * s₂) (t₁ * t₂)).trans
                            ((congrArg (· * (t₁ * t₂)) (map_mul φ₂ s₁ s₂)).trans
                              ((mul_mul_mul_comm (φ₂ s₁) (φ₂ s₂) t₁ t₂).trans
                                (congrArg₂ (· * ·)
                                  (Algebra.smul_def s₁ t₁).symm
                                  (Algebra.smul_def s₂ t₂).symm)))))
                      (fun a b ha hb =>
                        ((congrArg (L _) (TensorProduct.tmul_add t₂ a b)).trans
                          ((map_add _ _ _).trans (congrArg₂ (· + ·) ha hb))).trans
                          ((congrArg (K _) (TensorProduct.tmul_add t₂ a b)).trans
                            (map_add _ _ _)).symm))
                  (fun a b ha hb =>
                    ((congrArg (fun k => L k (t₂ ⊗ₜ[S₁] w₂))
                        (TensorProduct.tmul_add t₁ a b)).trans
                      ((LinearMap.map_add₂ L _ _ _).trans (congrArg₂ (· + ·) ha hb))).trans
                      ((congrArg (fun k => K k (t₂ ⊗ₜ[S₁] w₂))
                        (TensorProduct.tmul_add t₁ a b)).trans
                        (LinearMap.map_add₂ K _ _ _)).symm))
              (fun a b ha hb =>
                (map_add (L (t₁ ⊗ₜ[S₁] w₁)) a b).trans
                  ((congrArg₂ (· + ·) ha hb).trans (map_add (K (t₁ ⊗ₜ[S₁] w₁)) a b).symm)))
          (fun a b ha hb =>
            (LinearMap.map_add₂ L a b f').trans
              ((congrArg₂ (· + ·) ha hb).trans (LinearMap.map_add₂ K a b f').symm))
    hLK g f

/-- Canonical associativity dg-functor `S₂ ⊗_{S₁} (S₁ ⊗_R Q) ⟶ S₂ ⊗_R Q` along
`φ₂.comp φ₁ = φ₁₂`. -/
noncomputable def baseChangeComp {R S₁ S₂ : Type u} [CommRing R] [CommRing S₁] [CommRing S₂]
    {φ₁ : R →+* S₁} {φ₂ : S₁ →+* S₂} {φ₁₂ : R →+* S₂} (hφ : φ₂.comp φ₁ = φ₁₂)
    (Q : DGCat.{u} R) :
    baseChange φ₂ (baseChange φ₁ Q) ⟶ baseChange φ₁₂ Q :=
  Eq.casesOn hφ (baseChangeCompStd φ₁ φ₂ Q)

/-- Left-derived base-change functor `- ⊗^L_R S : Ho(dg-cat / R) ⥤ Ho(dg-cat / S)` along a ring
homomorphism `φ : R →+* S`, preserving smooth proper dg-categories and identified with `S ⊗_R Q` on
all locally h-projective dg-categories `Q`. -/
structure DerivedBaseChange {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) where
  functor : HoDGCat.{u} R ⥤ HoDGCat.{u} S
  map_sp : ∀ T : DGCat.{u} R, IsSmoothProper T →
    ∃ T' : DGCat.{u} S, IsSmoothProper T' ∧
      Nonempty (functor.obj ((quasiEquiv R).Q.obj T) ≅ (quasiEquiv S).Q.obj T')
  app : ∀ (Q : DGCat.{u} R), IsLocHProj Q →
    (functor.obj ((quasiEquiv R).Q.obj Q) ≅ (quasiEquiv S).Q.obj (baseChange φ Q))
  naturality : ∀ {Q₁ Q₂ : DGCat.{u} R} (h₁ : IsLocHProj Q₁) (h₂ : IsLocHProj Q₂) (F : Q₁ ⟶ Q₂),
    functor.map ((quasiEquiv R).Q.map F) ≫ (app Q₂ h₂).hom =
      (app Q₁ h₁).hom ≫ (quasiEquiv S).Q.map (baseChangeMap φ F)

/-- Restriction of a derived base-change functor to `Ho(smooth proper dg-cat / -)`. -/
def DerivedBaseChange.restrictSP {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}
    (D : DerivedBaseChange.{u} φ) :
    HoSmoothProperDGCat.{u} R ⥤ HoSmoothProperDGCat.{u} S where
  obj X :=
    ⟨D.functor.obj X.1,
      Exists.elim X.2 (fun T hT =>
        Exists.elim (D.map_sp T hT.1) (fun T' hT' =>
          ⟨T', hT'.1, Nonempty.elim hT.2 (fun e₁ =>
            Nonempty.elim hT'.2 (fun e₂ => ⟨D.functor.mapIso e₁ ≪≫ e₂⟩))⟩))⟩
  map f := D.functor.map f
  map_id X := D.functor.map_id X.1
  map_comp f g := D.functor.map_comp f g

/-- A coherent pseudofunctor and pseudococone of derived base-change functors `- ⊗^L_{k_i} -` and
`- ⊗^L_{k_i} k` for a diagram of commutative rings `K : I ⥤ CommRingCat.{u}` with colimit cocone
`c`. -/
structure FilteredBaseChangeSystem {I : Type v} [Category.{w} I]
    (K : I ⥤ CommRingCat.{u}) (c : Cocone K) where
  step : ∀ {i j : I} (u : i ⟶ j), DerivedBaseChange.{u} (K.map u).hom
  stepId : ∀ i : I, (step (𝟙 i)).functor ≅ 𝟭 (HoDGCat.{u} (K.obj i))
  stepId_app : ∀ (i : I) (Q : DGCat.{u} (K.obj i)) (hQ : IsLocHProj Q),
    (stepId i).hom.app ((quasiEquiv (K.obj i)).Q.obj Q) =
      ((step (𝟙 i)).app Q hQ).hom ≫
        (quasiEquiv (K.obj i)).Q.map
          (baseChangeId (congrArg CommRingCat.Hom.hom (K.map_id i)) Q)
  stepComp : ∀ {i j l : I} (u : i ⟶ j) (v : j ⟶ l),
    (step u).functor ⋙ (step v).functor ≅ (step (u ≫ v)).functor
  stepComp_app : ∀ {i j l : I} (u : i ⟶ j) (v : j ⟶ l)
    (Q : DGCat.{u} (K.obj i)) (hQ : IsLocHProj Q) (hQu : IsLocHProj (baseChange (K.map u).hom Q)),
    (stepComp u v).hom.app ((quasiEquiv (K.obj i)).Q.obj Q) =
      (step v).functor.map (((step u).app Q hQ).hom) ≫
        ((step v).app (baseChange (K.map u).hom Q) hQu).hom ≫
        (quasiEquiv (K.obj l)).Q.map
          (baseChangeComp (congrArg CommRingCat.Hom.hom (K.map_comp u v)).symm Q) ≫
        ((step (u ≫ v)).app Q hQ).inv
  left_unitor : ∀ {i j : I} (u : i ⟶ j) (X : HoDGCat.{u} (K.obj i)),
    (stepComp (𝟙 i) u).hom.app X ≫
      (eqToIso (congrArg (fun t => (step t).functor) (Category.id_comp u))).hom.app X =
      (step u).functor.map ((stepId i).hom.app X)
  right_unitor : ∀ {i j : I} (u : i ⟶ j) (X : HoDGCat.{u} (K.obj i)),
    (stepComp u (𝟙 j)).hom.app X ≫
      (eqToIso (congrArg (fun t => (step t).functor) (Category.comp_id u))).hom.app X =
      (stepId j).hom.app ((step u).functor.obj X)
  pentagon : ∀ {i₀ i₁ i₂ i₃ : I} (u : i₀ ⟶ i₁) (v : i₁ ⟶ i₂) (w : i₂ ⟶ i₃)
    (X : HoDGCat.{u} (K.obj i₀)),
    (step w).functor.map ((stepComp u v).hom.app X) ≫
      (stepComp (u ≫ v) w).hom.app X ≫
      (eqToIso (congrArg (fun t => (step t).functor) (Category.assoc u v w))).hom.app X =
      (stepComp v w).hom.app ((step u).functor.obj X) ≫ (stepComp u (v ≫ w)).hom.app X
  toColim : ∀ i : I, DerivedBaseChange.{u} (c.ι.app i).hom
  toColimComp : ∀ {i j : I} (u : i ⟶ j),
    (step u).functor ⋙ (toColim j).functor ≅ (toColim i).functor
  toColimComp_app : ∀ {i j : I} (u : i ⟶ j) (Q : DGCat.{u} (K.obj i))
    (hQ : IsLocHProj Q) (hQu : IsLocHProj (baseChange (K.map u).hom Q)),
    (toColimComp u).hom.app ((quasiEquiv (K.obj i)).Q.obj Q) =
      (toColim j).functor.map (((step u).app Q hQ).hom) ≫
        ((toColim j).app (baseChange (K.map u).hom Q) hQu).hom ≫
        (quasiEquiv c.pt).Q.map
          (baseChangeComp (congrArg CommRingCat.Hom.hom (c.w u)) Q) ≫
        ((toColim i).app Q hQ).inv
  toColim_id : ∀ (i : I) (X : HoDGCat.{u} (K.obj i)),
    (toColimComp (𝟙 i)).hom.app X = (toColim i).functor.map ((stepId i).hom.app X)
  toColim_comp : ∀ {i j l : I} (u : i ⟶ j) (v : j ⟶ l) (X : HoDGCat.{u} (K.obj i)),
    (toColimComp v).hom.app ((step u).functor.obj X) ≫ (toColimComp u).hom.app X =
      (toColim l).functor.map ((stepComp u v).hom.app X) ≫ (toColimComp (u ≫ v)).hom.app X

/-- Grothendieck construction `∫_{i ∈ I} Ho(smooth proper dg-cat / k_i)`. -/
structure SPGrothendieck {I : Type v} [Category.{w} I]
    {K : I ⥤ CommRingCat.{u}} {c : Cocone K}
    (_ : FilteredBaseChangeSystem.{u, v, w} K c) where
  idx : I
  obj : HoSmoothProperDGCat.{u} (K.obj idx)

/-- Morphisms in `SPGrothendieck sys`. -/
structure SPGrothendieckHom {I : Type v} [Category.{w} I]
    {K : I ⥤ CommRingCat.{u}} {c : Cocone K}
    (sys : FilteredBaseChangeSystem.{u, v, w} K c)
    (A B : SPGrothendieck sys) where
  base : A.idx ⟶ B.idx
  fiber : (sys.step base).functor.obj A.obj.1 ⟶ B.obj.1

noncomputable instance spGrothendieckCategory {I : Type v} [Category.{w} I]
    {K : I ⥤ CommRingCat.{u}} {c : Cocone K}
    (sys : FilteredBaseChangeSystem.{u, v, w} K c) :
    Category (SPGrothendieck sys) where
  Hom := SPGrothendieckHom sys
  id A := ⟨𝟙 A.idx, (sys.stepId A.idx).hom.app A.obj.1⟩
  comp {A _ _} f g :=
    ⟨f.base ≫ g.base,
      (sys.stepComp f.base g.base).inv.app A.obj.1 ≫
        (sys.step g.base).functor.map f.fiber ≫ g.fiber⟩
  id_comp {A B} f :=
    SPGrothendieckHom.casesOn f (fun bf ff =>
      have hf :
          (eqToIso (congrArg (fun t => (sys.step t).functor)
            (Category.id_comp bf))).inv.app A.obj.1 ≫
            ((sys.stepComp (𝟙 A.idx) bf).inv.app A.obj.1 ≫
              (sys.step bf).functor.map ((sys.stepId A.idx).hom.app A.obj.1) ≫ ff) = ff :=
        let e := eqToIso (congrArg (fun t => (sys.step t).functor) (Category.id_comp bf))
        have hu : e.inv.app A.obj.1 ≫
            (sys.stepComp (𝟙 A.idx) bf).inv.app A.obj.1 ≫
            (sys.step bf).functor.map ((sys.stepId A.idx).hom.app A.obj.1) = 𝟙 _ :=
          (congrArg (fun k => e.inv.app A.obj.1 ≫
              (sys.stepComp (𝟙 A.idx) bf).inv.app A.obj.1 ≫ k)
            (sys.left_unitor bf A.obj.1).symm).trans
            ((congrArg (e.inv.app A.obj.1 ≫ ·)
              (Iso.inv_hom_id_assoc ((sys.stepComp (𝟙 A.idx) bf).app A.obj.1) _)).trans
              (Iso.inv_hom_id (e.app A.obj.1)))
        ((congrArg (e.inv.app A.obj.1 ≫ ·) (Category.assoc _ _ ff).symm).trans
          ((Category.assoc _ _ ff).symm.trans (congrArg (· ≫ ff) hu))).trans
          (Category.id_comp ff)
      (fun {b₁ b₂ : A.idx ⟶ B.idx} (hb : b₁ = b₂)
          (f₁ : (sys.step b₁).functor.obj A.obj.1 ⟶ B.obj.1)
          (f₂ : (sys.step b₂).functor.obj A.obj.1 ⟶ B.obj.1) =>
        @Eq.rec _ b₁
          (fun b e => ∀ (g₂ : (sys.step b).functor.obj A.obj.1 ⟶ B.obj.1),
            (eqToIso (congrArg (fun t => (sys.step t).functor) e)).inv.app A.obj.1 ≫ f₁ = g₂ →
            SPGrothendieckHom.mk b₁ f₁ = SPGrothendieckHom.mk b g₂)
          (fun _ h => congrArg (SPGrothendieckHom.mk b₁) ((Category.id_comp f₁).symm.trans h))
          b₂ hb f₂) (Category.id_comp bf) _ ff hf)
  comp_id {A B} f :=
    SPGrothendieckHom.casesOn f (fun bf ff =>
      have hf :
          (eqToIso (congrArg (fun t => (sys.step t).functor)
            (Category.comp_id bf))).inv.app A.obj.1 ≫
            ((sys.stepComp bf (𝟙 B.idx)).inv.app A.obj.1 ≫
              (sys.step (𝟙 B.idx)).functor.map ff ≫ (sys.stepId B.idx).hom.app B.obj.1) = ff :=
        let e := eqToIso (congrArg (fun t => (sys.step t).functor) (Category.comp_id bf))
        have hu : e.inv.app A.obj.1 ≫
            (sys.stepComp bf (𝟙 B.idx)).inv.app A.obj.1 ≫
            (sys.stepId B.idx).hom.app ((sys.step bf).functor.obj A.obj.1) = 𝟙 _ :=
          (congrArg (fun k => e.inv.app A.obj.1 ≫
              (sys.stepComp bf (𝟙 B.idx)).inv.app A.obj.1 ≫ k)
            (sys.right_unitor bf A.obj.1).symm).trans
            ((congrArg (e.inv.app A.obj.1 ≫ ·)
              (Iso.inv_hom_id_assoc ((sys.stepComp bf (𝟙 B.idx)).app A.obj.1) _)).trans
              (Iso.inv_hom_id (e.app A.obj.1)))
        (congrArg (fun k => e.inv.app A.obj.1 ≫ _ ≫ k)
          ((sys.stepId B.idx).hom.naturality ff)).trans
          (((congrArg (e.inv.app A.obj.1 ≫ ·) (Category.assoc _ _ ff).symm).trans
            ((Category.assoc _ _ ff).symm.trans (congrArg (· ≫ ff) hu))).trans
            (Category.id_comp ff))
      (fun {b₁ b₂ : A.idx ⟶ B.idx} (hb : b₁ = b₂)
          (f₁ : (sys.step b₁).functor.obj A.obj.1 ⟶ B.obj.1)
          (f₂ : (sys.step b₂).functor.obj A.obj.1 ⟶ B.obj.1) =>
        @Eq.rec _ b₁
          (fun b e => ∀ (g₂ : (sys.step b).functor.obj A.obj.1 ⟶ B.obj.1),
            (eqToIso (congrArg (fun t => (sys.step t).functor) e)).inv.app A.obj.1 ≫ f₁ = g₂ →
            SPGrothendieckHom.mk b₁ f₁ = SPGrothendieckHom.mk b g₂)
          (fun _ h => congrArg (SPGrothendieckHom.mk b₁) ((Category.id_comp f₁).symm.trans h))
          b₂ hb f₂) (Category.comp_id bf) _ ff hf)
  assoc {A₀ _ _ A₃} f g h :=
    let e := eqToIso (congrArg (fun t => (sys.step t).functor)
      (Category.assoc f.base g.base h.base))
    let rInv := (sys.stepComp f.base (g.base ≫ h.base)).inv.app A₀.obj.1 ≫
      (sys.stepComp g.base h.base).inv.app ((sys.step f.base).functor.obj A₀.obj.1)
    have hpent :
        (sys.step h.base).functor.map ((sys.stepComp f.base g.base).hom.app A₀.obj.1) ≫
          ((sys.stepComp (f.base ≫ g.base) h.base).hom.app A₀.obj.1 ≫
            (e.hom.app A₀.obj.1 ≫ rInv)) = 𝟙 _ :=
      ((congrArg ((sys.step h.base).functor.map _ ≫ ·)
          (Category.assoc _ (e.hom.app A₀.obj.1) rInv).symm).trans
        ((Category.assoc _ _ rInv).symm.trans
          (congrArg (· ≫ rInv) (sys.pentagon f.base g.base h.base A₀.obj.1)))).trans
        ((Category.assoc _ _ rInv).trans
          ((congrArg (_ ≫ ·)
            (Iso.hom_inv_id_assoc ((sys.stepComp f.base (g.base ≫ h.base)).app A₀.obj.1) _)).trans
            (Iso.hom_inv_id
              ((sys.stepComp g.base h.base).app ((sys.step f.base).functor.obj A₀.obj.1)))))
    have hp : e.inv.app A₀.obj.1 ≫
        (sys.stepComp (f.base ≫ g.base) h.base).inv.app A₀.obj.1 ≫
        (sys.step h.base).functor.map ((sys.stepComp f.base g.base).inv.app A₀.obj.1) = rInv :=
      (Iso.inv_comp_eq (e.app A₀.obj.1)).mpr
        ((Iso.inv_comp_eq ((sys.stepComp (f.base ≫ g.base) h.base).app A₀.obj.1)).mpr
          ((Category.comp_id
            ((sys.step h.base).functor.map
              ((sys.stepComp f.base g.base).inv.app A₀.obj.1))).symm.trans
            ((Iso.inv_comp_eq
              ((sys.step h.base).functor.mapIso
                ((sys.stepComp f.base g.base).app A₀.obj.1))).mpr hpent.symm)))
    have hf :=
      (congrArg (fun k => e.inv.app A₀.obj.1 ≫
          (sys.stepComp (f.base ≫ g.base) h.base).inv.app A₀.obj.1 ≫ (k ≫ h.fiber))
        (((sys.step h.base).functor.map_comp _ _).trans
          (congrArg (_ ≫ ·) ((sys.step h.base).functor.map_comp _ _)))).trans
        ((congrArg (e.inv.app A₀.obj.1 ≫
            (sys.stepComp (f.base ≫ g.base) h.base).inv.app A₀.obj.1 ≫ ·)
          ((Category.assoc _ _ h.fiber).trans
            (congrArg (_ ≫ ·) (Category.assoc _ _ h.fiber)))).trans
          (((congrArg (e.inv.app A₀.obj.1 ≫ ·) (Category.assoc _ _ _).symm).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hp))).trans
            ((Category.assoc _ _ _).trans
              (congrArg ((sys.stepComp f.base (g.base ≫ h.base)).inv.app A₀.obj.1 ≫ ·)
                (((Category.assoc _ _ _).symm.trans
                  (congrArg (· ≫ _)
                    ((sys.stepComp g.base h.base).inv.naturality f.fiber).symm)).trans
                  (Category.assoc _ _ _))))))
    (fun {b₁ b₂ : A₀.idx ⟶ A₃.idx} (hb : b₁ = b₂)
        (f₁ : (sys.step b₁).functor.obj A₀.obj.1 ⟶ A₃.obj.1)
        (f₂ : (sys.step b₂).functor.obj A₀.obj.1 ⟶ A₃.obj.1) =>
      @Eq.rec _ b₁
        (fun b eqb => ∀ (g₂ : (sys.step b).functor.obj A₀.obj.1 ⟶ A₃.obj.1),
          (eqToIso (congrArg (fun t => (sys.step t).functor) eqb)).inv.app A₀.obj.1 ≫ f₁ = g₂ →
          SPGrothendieckHom.mk b₁ f₁ = SPGrothendieckHom.mk b g₂)
        (fun _ h' => congrArg (SPGrothendieckHom.mk b₁) ((Category.id_comp f₁).symm.trans h'))
        b₂ hb f₂) (Category.assoc f.base g.base h.base) _ _ hf

/-- Cocartesian morphisms in `SPGrothendieck sys`. -/
def spCocartesian {I : Type v} [Category.{w} I]
    {K : I ⥤ CommRingCat.{u}} {c : Cocone K}
    (sys : FilteredBaseChangeSystem.{u, v, w} K c) :
    MorphismProperty (SPGrothendieck sys) :=
  fun _ _ f => IsIso (SPGrothendieckHom.fiber f)

/-- The colimit category `Colim_{i ∈ I} Ho(smooth proper dg-cat / k_i)`, realized as the
pseudocolimit (localization of `SPGrothendieck sys` at cocartesian morphisms). -/
abbrev FilteredPseudoColim {I : Type v} [Category.{w} I]
    {K : I ⥤ CommRingCat.{u}} {c : Cocone K}
    (sys : FilteredBaseChangeSystem.{u, v, w} K c) : Type (max (u + 1) v) :=
  (spCocartesian sys).Localization

/-- Functor `SPGrothendieck sys ⥤ Ho(smooth proper dg-cat / k)` induced by `- ⊗^L_{k_i} k`. -/
noncomputable def grothendieckToColim {I : Type v} [Category.{w} I]
    {K : I ⥤ CommRingCat.{u}} {c : Cocone K}
    (sys : FilteredBaseChangeSystem.{u, v, w} K c) :
    SPGrothendieck sys ⥤ HoSmoothProperDGCat.{u} c.pt where
  obj A := (sys.toColim A.idx).restrictSP.obj A.obj
  map {A B} (f : SPGrothendieckHom sys A B) :=
    ((sys.toColimComp f.base).inv.app A.obj.1 ≫ (sys.toColim B.idx).functor.map f.fiber :
      (sys.toColim A.idx).functor.obj A.obj.1 ⟶ (sys.toColim B.idx).functor.obj B.obj.1)
  map_id A :=
    (congrArg ((sys.toColimComp (𝟙 A.idx)).inv.app A.obj.1 ≫ ·)
      (sys.toColim_id A.idx A.obj.1).symm).trans
      (Iso.inv_hom_id ((sys.toColimComp (𝟙 A.idx)).app A.obj.1))
  map_comp {A₀ A₁ A₂} (f : SPGrothendieckHom sys A₀ A₁) (g : SPGrothendieckHom sys A₁ A₂) :=
    have hc : (sys.toColimComp (f.base ≫ g.base)).inv.app A₀.obj.1 ≫
        (sys.toColim A₂.idx).functor.map ((sys.stepComp f.base g.base).inv.app A₀.obj.1) =
        (sys.toColimComp f.base).inv.app A₀.obj.1 ≫
        (sys.toColimComp g.base).inv.app ((sys.step f.base).functor.obj A₀.obj.1) :=
      (Iso.inv_comp_eq ((sys.toColimComp (f.base ≫ g.base)).app A₀.obj.1)).mpr
        ((Category.comp_id
          ((sys.toColim A₂.idx).functor.map
            ((sys.stepComp f.base g.base).inv.app A₀.obj.1))).symm.trans
          ((Iso.inv_comp_eq
            ((sys.toColim A₂.idx).functor.mapIso ((sys.stepComp f.base g.base).app A₀.obj.1))).mpr
            (((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (sys.toColim_comp f.base g.base A₀.obj.1).symm)).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·)
                  (Iso.hom_inv_id_assoc ((sys.toColimComp f.base).app A₀.obj.1) _)).trans
                  (Iso.hom_inv_id
                    ((sys.toColimComp g.base).app
                      ((sys.step f.base).functor.obj A₀.obj.1)))))).symm))
    (((congrArg ((sys.toColimComp (f.base ≫ g.base)).inv.app A₀.obj.1 ≫ ·)
      (((sys.toColim A₂.idx).functor.map_comp _ _).trans
        (congrArg (_ ≫ ·) ((sys.toColim A₂.idx).functor.map_comp _ _)))).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hc)).trans
        ((Category.assoc _ _ _).trans
          (congrArg ((sys.toColimComp f.base).inv.app A₀.obj.1 ≫ ·)
            (((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) ((sys.toColimComp g.base).inv.naturality f.fiber).symm)).trans
              (Category.assoc _ _ _)))))).trans
      (Category.assoc ((sys.toColimComp f.base).inv.app A₀.obj.1)
        ((sys.toColim A₁.idx).functor.map f.fiber) _).symm)

/-- The canonical comparison functor
`Colim_{i ∈ I} (- ⊗^L_{k_i} k) : Colim_{i ∈ I} Ho(smooth proper dg-cat / k_i) ⥤
Ho(smooth proper dg-cat / k)`. -/
noncomputable def colimComparison {I : Type v} [Category.{w} I]
    {K : I ⥤ CommRingCat.{u}} {c : Cocone K}
    (sys : FilteredBaseChangeSystem.{u, v, w} K c) :
    FilteredPseudoColim sys ⥤ HoSmoothProperDGCat.{u} c.pt :=
  Localization.lift (grothendieckToColim sys)
    (fun {A B} (f : A ⟶ B) (hf : spCocartesian sys f) =>
      let _ : IsIso (SPGrothendieckHom.fiber f) := hf
      let m : (sys.toColim A.idx).functor.obj A.obj.1 ⟶
          (sys.toColim B.idx).functor.obj B.obj.1 :=
        (sys.toColimComp (SPGrothendieckHom.base f)).inv.app A.obj.1 ≫
          (sys.toColim B.idx).functor.map (SPGrothendieckHom.fiber f)
      have hi : IsIso m :=
        @IsIso.comp_isIso _ _ _ _ _
          ((sys.toColimComp (SPGrothendieckHom.base f)).inv.app A.obj.1)
          ((sys.toColim B.idx).functor.map (SPGrothendieckHom.fiber f))
          inferInstance (Functor.map_isIso (sys.toColim B.idx).functor (SPGrothendieckHom.fiber f))
      Exists.elim hi.out (fun g hg =>
        ⟨⟨(g : (grothendieckToColim sys).obj B ⟶ (grothendieckToColim sys).obj A),
          hg.1, hg.2⟩⟩))
    (spCocartesian sys).Q

/-- For every filtered category `I`, system `K : I ⥤ CommRingCat.{u}` of commutative rings over `I`
with colimit cocone `c`, and coherent derived base-change system `sys`, is the canonical functor
`Colim_{i ∈ I} (- ⊗^L_{k_i} k) : Colim_{i ∈ I} Ho(smooth proper dg-cat / k_i) ⥤
Ho(smooth proper dg-cat / k)` an equivalence of categories? -/
theorem main :
    ∀ (I : Type v) [Category.{w} I] [IsFiltered I]
      (K : I ⥤ CommRingCat.{u}) (c : Cocone K),
      IsColimit c →
      ∀ (sys : FilteredBaseChangeSystem.{u, v, w} K c),
        (colimComparison sys).IsEquivalence := by
  sorry

end OMA.S_mo_457472
