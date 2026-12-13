import Mathlib

/-!
# Behavior of K₀ towers

Source: https://mathoverflow.net/questions/436592
Credit: @kent234535

For a commutative ring `R`, `K0 R` is the Grothendieck ring of finitely generated projective
`R`-modules under direct sum and tensor product. Starting from `R`, the `K₀`-tower iterates
`R ↦ K0 R ↦ K0 (K0 R) ↦ ...`. Both `0` and `ℤ` are fixed points (`K0 0 ≃+* 0` and
`K0 ℤ ≃+* ℤ`). The question asks whether there exist other fixed points or cycles.

Here we formalize `K0` on `Type` by representing every finitely generated projective `R`-module
as a projective quotient `(Fin n → R) ⧸ rel`, so `K0` stays in `Type` and can be iterated.
-/

namespace OMA.S_mo_436592

/-- Equivalence relation defining the Grothendieck ring of a commutative semiring `M`. -/
def GrothendieckRingSetoid (M : Type) [CommSemiring M] : Setoid (M × M) where
  r x y := ∃ e : M, x.1 + y.2 + e = y.1 + x.2 + e
  iseqv :=
    { refl := fun x => ⟨0, by simp⟩
      symm := fun ⟨e, h⟩ => ⟨e, h.symm⟩
      trans := fun {x y z} ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ =>
        ⟨y.1 + y.2 + e₁ + e₂, by
          calc x.1 + z.2 + (y.1 + y.2 + e₁ + e₂)
              = (x.1 + y.2 + e₁) + (z.2 + y.1 + e₂) := by abel
            _ = (y.1 + x.2 + e₁) + (z.2 + y.1 + e₂) := by rw [h₁]
            _ = (y.1 + z.2 + e₂) + (x.2 + y.1 + e₁) := by abel
            _ = (z.1 + y.2 + e₂) + (x.2 + y.1 + e₁) := by rw [h₂]
            _ = z.1 + x.2 + (y.1 + y.2 + e₁ + e₂) := by abel⟩ }

/-- The Grothendieck ring of a commutative semiring `M`. -/
def GrothendieckRing (M : Type) [CommSemiring M] : Type :=
  Quotient (GrothendieckRingSetoid M)

namespace GrothendieckRing

def mk {M : Type} [CommSemiring M] (a b : M) : GrothendieckRing M :=
  Quotient.mk (GrothendieckRingSetoid M) (a, b)

instance {M : Type} [CommSemiring M] : Zero (GrothendieckRing M) := ⟨mk 0 0⟩

instance {M : Type} [CommSemiring M] : One (GrothendieckRing M) := ⟨mk 1 0⟩

instance {M : Type} [CommSemiring M] : Add (GrothendieckRing M) :=
  ⟨Quotient.map₂ (fun x y => (x.1 + y.1, x.2 + y.2)) (by
    rintro ⟨a₁, b₁⟩ ⟨c₁, d₁⟩ ⟨e₁, h₁⟩ ⟨a₂, b₂⟩ ⟨c₂, d₂⟩ ⟨e₂, h₂⟩
    dsimp only at h₁ h₂
    refine ⟨e₁ + e₂, ?_⟩
    calc a₁ + a₂ + (d₁ + d₂) + (e₁ + e₂)
        = (a₁ + d₁ + e₁) + (a₂ + d₂ + e₂) := by abel
      _ = (c₁ + b₁ + e₁) + (c₂ + b₂ + e₂) := by rw [h₁, h₂]
      _ = c₁ + c₂ + (b₁ + b₂) + (e₁ + e₂) := by abel)⟩

instance {M : Type} [CommSemiring M] : Neg (GrothendieckRing M) :=
  ⟨Quotient.map (fun x => (x.2, x.1)) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, h⟩
    dsimp only at h
    exact ⟨e, by calc b + c + e = c + b + e := by abel
      _ = a + d + e := h.symm
      _ = d + a + e := by abel⟩)⟩

instance {M : Type} [CommSemiring M] : Mul (GrothendieckRing M) :=
  ⟨Quotient.map₂ (fun x y => (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)) (by
    rintro ⟨a₁, b₁⟩ ⟨c₁, d₁⟩ ⟨e₁, h₁⟩ ⟨a₂, b₂⟩ ⟨c₂, d₂⟩ ⟨e₂, h₂⟩
    dsimp only at h₁ h₂
    refine ⟨c₁ * a₂ + d₁ * b₂ + d₁ * a₂ + c₁ * b₂ + e₁ * (a₂ + b₂) + (c₁ + d₁) * e₂, ?_⟩
    calc a₁ * a₂ + b₁ * b₂ + (c₁ * d₂ + d₁ * c₂) +
          (c₁ * a₂ + d₁ * b₂ + d₁ * a₂ + c₁ * b₂ + e₁ * (a₂ + b₂) + (c₁ + d₁) * e₂)
        = ((a₁ + d₁ + e₁) * a₂ + (c₁ + b₁ + e₁) * b₂) +
          (c₁ * (a₂ + d₂ + e₂) + d₁ * (c₂ + b₂ + e₂)) := by ring
      _ = ((c₁ + b₁ + e₁) * a₂ + (a₁ + d₁ + e₁) * b₂) +
          (c₁ * (c₂ + b₂ + e₂) + d₁ * (a₂ + d₂ + e₂)) := by rw [h₁, h₂]
      _ = c₁ * c₂ + d₁ * d₂ + (a₁ * b₂ + b₁ * a₂) +
          (c₁ * a₂ + d₁ * b₂ + d₁ * a₂ + c₁ * b₂ + e₁ * (a₂ + b₂) + (c₁ + d₁) * e₂) := by ring)⟩

instance {M : Type} [CommSemiring M] : CommRing (GrothendieckRing M) where
  add := (· + ·)
  add_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact Quotient.sound ⟨0, by simp [add_assoc]⟩
  zero := 0
  zero_add := by
    rintro ⟨a⟩
    exact Quotient.sound ⟨0, by simp⟩
  add_zero := by
    rintro ⟨a⟩
    exact Quotient.sound ⟨0, by simp⟩
  nsmul := nsmulRec
  neg := (- ·)
  zsmul := zsmulRec
  neg_add_cancel := by
    rintro ⟨a⟩
    exact Quotient.sound ⟨0, by simp [add_comm]⟩
  add_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact Quotient.sound ⟨0, by simp [add_comm]⟩
  mul := (· * ·)
  left_distrib := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact Quotient.sound ⟨0, by ring⟩
  right_distrib := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact Quotient.sound ⟨0, by ring⟩
  zero_mul := by
    rintro ⟨a⟩
    exact Quotient.sound ⟨0, by simp⟩
  mul_zero := by
    rintro ⟨a⟩
    exact Quotient.sound ⟨0, by simp⟩
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact Quotient.sound ⟨0, by ring⟩
  one := 1
  one_mul := by
    rintro ⟨a⟩
    exact Quotient.sound ⟨0, by simp⟩
  mul_one := by
    rintro ⟨a⟩
    exact Quotient.sound ⟨0, by simp⟩
  mul_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact Quotient.sound ⟨0, by ring⟩

end GrothendieckRing

/-- A finitely generated projective `R`-module, represented as a projective quotient of `Fin n → R`. -/
structure FGProj (R : Type) [CommRing R] where
  n : ℕ
  rel : Submodule R (Fin n → R)
  proj : Module.Projective R ((Fin n → R) ⧸ rel)

namespace FGProj

abbrev mod {R : Type} [CommRing R] (P : FGProj R) : Type :=
  (Fin P.n → R) ⧸ P.rel

instance {R : Type} [CommRing R] (P : FGProj R) : Module.Projective R P.mod :=
  P.proj

def isoSetoid (R : Type) [CommRing R] : Setoid (FGProj R) where
  r P Q := Nonempty (P.mod ≃ₗ[R] Q.mod)
  iseqv :=
    { refl := fun P => ⟨LinearEquiv.refl R P.mod⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }

noncomputable def zero (R : Type) [CommRing R] : FGProj R where
  n := 0
  rel := ⊥
  proj := by
    have e : ((Fin 0 → R) ⧸ (⊥ : Submodule R (Fin 0 → R))) ≃ₗ[R] (Fin 0 → R) :=
      Submodule.quotEquivOfEqBot ⊥ rfl
    exact Module.Projective.of_equiv e.symm

noncomputable def one (R : Type) [CommRing R] : FGProj R where
  n := 1
  rel := ⊥
  proj := by
    have e : ((Fin 1 → R) ⧸ (⊥ : Submodule R (Fin 1 → R))) ≃ₗ[R] (Fin 1 → R) :=
      Submodule.quotEquivOfEqBot ⊥ rfl
    exact Module.Projective.of_equiv e.symm

def addMap {R : Type} [CommRing R] (P Q : FGProj R) :
    { f : (Fin (P.n + Q.n) → R) →ₗ[R] P.mod × Q.mod // Function.Surjective f } :=
  ⟨{ toFun := fun v => (P.rel.mkQ (fun i => v (Fin.castAdd Q.n i)),
       Q.rel.mkQ (fun j => v (Fin.natAdd P.n j)))
     map_add' := fun _ _ => Prod.ext (map_add P.rel.mkQ _ _) (map_add Q.rel.mkQ _ _)
     map_smul' := fun _ _ => Prod.ext (map_smul P.rel.mkQ _ _) (map_smul Q.rel.mkQ _ _) },
   by
     rintro ⟨x, y⟩
     obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
     obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
     refine ⟨Fin.append a b, ?_⟩
     ext <;> simp [Fin.append_left, Fin.append_right]⟩

noncomputable def add {R : Type} [CommRing R] (P Q : FGProj R) : FGProj R where
  n := P.n + Q.n
  rel := LinearMap.ker (addMap P Q).1
  proj := by
    have e := LinearMap.quotKerEquivOfSurjective (addMap P Q).1 (addMap P Q).2
    exact Module.Projective.of_equiv e.symm

def mulMap {R : Type} [CommRing R] (P Q : FGProj R) :
    { f : (Fin (P.n * Q.n) → R) →ₗ[R] TensorProduct R P.mod Q.mod // Function.Surjective f } :=
  ⟨{ toFun := fun v => ∑ i : Fin P.n, ∑ j : Fin Q.n,
       v (finProdFinEquiv (i, j)) •
         (P.rel.mkQ (Pi.single i (1 : R)) ⊗ₜ[R] Q.rel.mkQ (Pi.single j (1 : R)))
     map_add' := fun u v => by
       simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
     map_smul' := fun r v => by
       simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] },
   by
     intro t
     induction t using TensorProduct.induction_on with
     | zero => exact ⟨0, map_zero _⟩
     | tmul x y =>
       obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
       obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
       refine ⟨fun k => a (finProdFinEquiv.symm k).1 * b (finProdFinEquiv.symm k).2, ?_⟩
       have ha : a = ∑ i : Fin P.n, a i • Pi.single i (1 : R) := by
         ext k; simp [Finset.sum_apply, Pi.single_apply]
       have hb : b = ∑ j : Fin Q.n, b j • Pi.single j (1 : R) := by
         ext k; simp [Finset.sum_apply, Pi.single_apply]
       change (∑ i : Fin P.n, ∑ j : Fin Q.n,
         (a (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 *
           b (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) •
           (P.rel.mkQ (Pi.single i (1 : R)) ⊗ₜ[R] Q.rel.mkQ (Pi.single j (1 : R)))) =
         P.rel.mkQ a ⊗ₜ[R] Q.rel.mkQ b
       simp only [Equiv.symm_apply_apply]
       conv_rhs => rw [ha, hb]
       simp only [map_sum, map_smul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
         TensorProduct.smul_tmul, TensorProduct.tmul_smul, Finset.smul_sum, smul_smul]
       rw [Finset.sum_comm]
       refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
       rw [mul_comm]
     | add x y hx hy =>
       obtain ⟨u, rfl⟩ := hx
       obtain ⟨v, rfl⟩ := hy
       exact ⟨u + v, map_add _ u v⟩⟩

noncomputable def mul {R : Type} [CommRing R] (P Q : FGProj R) : FGProj R where
  n := P.n * Q.n
  rel := LinearMap.ker (mulMap P Q).1
  proj := by
    have e := LinearMap.quotKerEquivOfSurjective (mulMap P Q).1 (mulMap P Q).2
    exact Module.Projective.of_equiv e.symm

end FGProj

/-- Isomorphism classes of finitely generated projective `R`-modules. -/
def IsoClass (R : Type) [CommRing R] : Type :=
  Quotient (FGProj.isoSetoid R)

namespace IsoClass

noncomputable def addEquiv {R : Type} [CommRing R] (P Q : FGProj R) :
    (FGProj.add P Q).mod ≃ₗ[R] P.mod × Q.mod :=
  LinearMap.quotKerEquivOfSurjective (FGProj.addMap P Q).1 (FGProj.addMap P Q).2

noncomputable def mulEquiv {R : Type} [CommRing R] (P Q : FGProj R) :
    (FGProj.mul P Q).mod ≃ₗ[R] TensorProduct R P.mod Q.mod :=
  LinearMap.quotKerEquivOfSurjective (FGProj.mulMap P Q).1 (FGProj.mulMap P Q).2

noncomputable instance {R : Type} [CommRing R] : Zero (IsoClass R) :=
  ⟨Quotient.mk _ (FGProj.zero R)⟩

noncomputable instance {R : Type} [CommRing R] : One (IsoClass R) :=
  ⟨Quotient.mk _ (FGProj.one R)⟩

noncomputable instance {R : Type} [CommRing R] : Add (IsoClass R) :=
  ⟨Quotient.map₂ FGProj.add (by
    rintro P₁ Q₁ ⟨e₁⟩ P₂ Q₂ ⟨e₂⟩
    exact ⟨(addEquiv P₁ P₂).trans ((LinearEquiv.prodCongr e₁ e₂).trans (addEquiv Q₁ Q₂).symm)⟩)⟩

noncomputable instance {R : Type} [CommRing R] : Mul (IsoClass R) :=
  ⟨Quotient.map₂ FGProj.mul (by
    rintro P₁ Q₁ ⟨e₁⟩ P₂ Q₂ ⟨e₂⟩
    exact ⟨(mulEquiv P₁ P₂).trans ((TensorProduct.congr e₁ e₂).trans (mulEquiv Q₁ Q₂).symm)⟩)⟩

noncomputable instance {R : Type} [CommRing R] : CommSemiring (IsoClass R) where
  add := (· + ·)
  add_assoc := by
    rintro ⟨P⟩ ⟨Q⟩ ⟨S⟩
    refine Quotient.sound ⟨?_⟩
    let e₁ : (FGProj.add (FGProj.add P Q) S).mod ≃ₗ[R] ((P.mod × Q.mod) × S.mod) :=
      (addEquiv (FGProj.add P Q) S).trans
        (LinearEquiv.prodCongr (addEquiv P Q) (LinearEquiv.refl R S.mod))
    let e₂ : ((P.mod × Q.mod) × S.mod) ≃ₗ[R] (P.mod × (Q.mod × S.mod)) :=
      LinearEquiv.prodAssoc R P.mod Q.mod S.mod
    let e₃ : (P.mod × (Q.mod × S.mod)) ≃ₗ[R] (FGProj.add P (FGProj.add Q S)).mod :=
      (LinearEquiv.prodCongr (LinearEquiv.refl R P.mod) (addEquiv Q S).symm).trans
        (addEquiv P (FGProj.add Q S)).symm
    exact e₁.trans (e₂.trans e₃)
  zero := 0
  zero_add := by
    rintro ⟨P⟩
    refine Quotient.sound ⟨?_⟩
    have h0 : Subsingleton (FGProj.zero R).mod := by
      dsimp [FGProj.zero, FGProj.mod]
      exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)
    have e : ((FGProj.zero R).mod × P.mod) ≃ₗ[R] P.mod :=
      LinearEquiv.ofBijective (LinearMap.snd R (FGProj.zero R).mod P.mod)
        ⟨fun x y h => Prod.ext (Subsingleton.elim _ _) h, fun y => ⟨(0, y), rfl⟩⟩
    exact (addEquiv (FGProj.zero R) P).trans e
  add_zero := by
    rintro ⟨P⟩
    refine Quotient.sound ⟨?_⟩
    have h0 : Subsingleton (FGProj.zero R).mod := by
      dsimp [FGProj.zero, FGProj.mod]
      exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)
    have e : (P.mod × (FGProj.zero R).mod) ≃ₗ[R] P.mod :=
      LinearEquiv.ofBijective (LinearMap.fst R P.mod (FGProj.zero R).mod)
        ⟨fun x y h => Prod.ext h (Subsingleton.elim _ _), fun x => ⟨(x, 0), rfl⟩⟩
    exact (addEquiv P (FGProj.zero R)).trans e
  nsmul := nsmulRec
  add_comm := by
    rintro ⟨P⟩ ⟨Q⟩
    refine Quotient.sound ⟨?_⟩
    exact (addEquiv P Q).trans ((LinearEquiv.prodComm R P.mod Q.mod).trans (addEquiv Q P).symm)
  mul := (· * ·)
  left_distrib := by
    rintro ⟨P⟩ ⟨Q⟩ ⟨S⟩
    refine Quotient.sound ⟨?_⟩
    let e₁ : (FGProj.mul P (FGProj.add Q S)).mod ≃ₗ[R] TensorProduct R P.mod (Q.mod × S.mod) :=
      (mulEquiv P (FGProj.add Q S)).trans
        (TensorProduct.congr (LinearEquiv.refl R P.mod) (addEquiv Q S))
    let e₂ : TensorProduct R P.mod (Q.mod × S.mod) ≃ₗ[R]
        (TensorProduct R P.mod Q.mod × TensorProduct R P.mod S.mod) :=
      TensorProduct.prodRight R R P.mod Q.mod S.mod
    let e₃ : (TensorProduct R P.mod Q.mod × TensorProduct R P.mod S.mod) ≃ₗ[R]
        (FGProj.add (FGProj.mul P Q) (FGProj.mul P S)).mod :=
      (LinearEquiv.prodCongr (mulEquiv P Q).symm (mulEquiv P S).symm).trans
        (addEquiv (FGProj.mul P Q) (FGProj.mul P S)).symm
    exact e₁.trans (e₂.trans e₃)
  right_distrib := by
    rintro ⟨P⟩ ⟨Q⟩ ⟨S⟩
    refine Quotient.sound ⟨?_⟩
    let e₁ : (FGProj.mul (FGProj.add P Q) S).mod ≃ₗ[R] TensorProduct R (P.mod × Q.mod) S.mod :=
      (mulEquiv (FGProj.add P Q) S).trans
        (TensorProduct.congr (addEquiv P Q) (LinearEquiv.refl R S.mod))
    let e₂ : TensorProduct R (P.mod × Q.mod) S.mod ≃ₗ[R]
        (TensorProduct R P.mod S.mod × TensorProduct R Q.mod S.mod) :=
      TensorProduct.prodLeft R R P.mod Q.mod S.mod
    let e₃ : (TensorProduct R P.mod S.mod × TensorProduct R Q.mod S.mod) ≃ₗ[R]
        (FGProj.add (FGProj.mul P S) (FGProj.mul Q S)).mod :=
      (LinearEquiv.prodCongr (mulEquiv P S).symm (mulEquiv Q S).symm).trans
        (addEquiv (FGProj.mul P S) (FGProj.mul Q S)).symm
    exact e₁.trans (e₂.trans e₃)
  zero_mul := by
    rintro ⟨P⟩
    refine Quotient.sound ⟨?_⟩
    have h0 : Subsingleton (FGProj.zero R).mod := by
      dsimp [FGProj.zero, FGProj.mod]
      exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)
    have ht : Subsingleton (TensorProduct R (FGProj.zero R).mod P.mod) := by
      refine ⟨fun x y => ?_⟩
      have hx : ∀ t : TensorProduct R (FGProj.zero R).mod P.mod, t = 0 := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => rfl
        | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
        | add a b ha hb => rw [ha, hb, add_zero]
      rw [hx x, hx y]
    have e : TensorProduct R (FGProj.zero R).mod P.mod ≃ₗ[R] (FGProj.zero R).mod :=
      LinearEquiv.ofBijective 0
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    exact (mulEquiv (FGProj.zero R) P).trans e
  mul_zero := by
    rintro ⟨P⟩
    refine Quotient.sound ⟨?_⟩
    have h0 : Subsingleton (FGProj.zero R).mod := by
      dsimp [FGProj.zero, FGProj.mod]
      exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)
    have ht : Subsingleton (TensorProduct R P.mod (FGProj.zero R).mod) := by
      refine ⟨fun x y => ?_⟩
      have hx : ∀ t : TensorProduct R P.mod (FGProj.zero R).mod, t = 0 := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => rfl
        | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      rw [hx x, hx y]
    have e : TensorProduct R P.mod (FGProj.zero R).mod ≃ₗ[R] (FGProj.zero R).mod :=
      LinearEquiv.ofBijective 0
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    exact (mulEquiv P (FGProj.zero R)).trans e
  mul_assoc := by
    rintro ⟨P⟩ ⟨Q⟩ ⟨S⟩
    refine Quotient.sound ⟨?_⟩
    let e₁ : (FGProj.mul (FGProj.mul P Q) S).mod ≃ₗ[R]
        TensorProduct R (TensorProduct R P.mod Q.mod) S.mod :=
      (mulEquiv (FGProj.mul P Q) S).trans
        (TensorProduct.congr (mulEquiv P Q) (LinearEquiv.refl R S.mod))
    let e₂ : TensorProduct R (TensorProduct R P.mod Q.mod) S.mod ≃ₗ[R]
        TensorProduct R P.mod (TensorProduct R Q.mod S.mod) :=
      TensorProduct.assoc R P.mod Q.mod S.mod
    let e₃ : TensorProduct R P.mod (TensorProduct R Q.mod S.mod) ≃ₗ[R]
        (FGProj.mul P (FGProj.mul Q S)).mod :=
      (TensorProduct.congr (LinearEquiv.refl R P.mod) (mulEquiv Q S).symm).trans
        (mulEquiv P (FGProj.mul Q S)).symm
    exact e₁.trans (e₂.trans e₃)
  one := 1
  one_mul := by
    rintro ⟨P⟩
    refine Quotient.sound ⟨?_⟩
    have e1 : (FGProj.one R).mod ≃ₗ[R] R :=
      (Submodule.quotEquivOfEqBot ⊥ rfl).trans (LinearEquiv.funUnique (Fin 1) R R)
    let e : (FGProj.mul (FGProj.one R) P).mod ≃ₗ[R] TensorProduct R R P.mod :=
      (mulEquiv (FGProj.one R) P).trans (TensorProduct.congr e1 (LinearEquiv.refl R P.mod))
    exact e.trans (TensorProduct.lid R P.mod)
  mul_one := by
    rintro ⟨P⟩
    refine Quotient.sound ⟨?_⟩
    have e1 : (FGProj.one R).mod ≃ₗ[R] R :=
      (Submodule.quotEquivOfEqBot ⊥ rfl).trans (LinearEquiv.funUnique (Fin 1) R R)
    let e : (FGProj.mul P (FGProj.one R)).mod ≃ₗ[R] TensorProduct R P.mod R :=
      (mulEquiv P (FGProj.one R)).trans (TensorProduct.congr (LinearEquiv.refl R P.mod) e1)
    exact e.trans (TensorProduct.rid R P.mod)
  mul_comm := by
    rintro ⟨P⟩ ⟨Q⟩
    refine Quotient.sound ⟨?_⟩
    exact (mulEquiv P Q).trans ((TensorProduct.comm R P.mod Q.mod).trans (mulEquiv Q P).symm)

end IsoClass

/-- The Grothendieck ring `K₀(R)` of finitely generated projective `R`-modules. -/
def K0 (R : Type) [CommRing R] : Type :=
  GrothendieckRing (IsoClass R)

noncomputable instance (R : Type) [CommRing R] : CommRing (K0 R) :=
  inferInstanceAs (CommRing (GrothendieckRing (IsoClass R)))

/-- A bundled commutative ring in `Type`, used for iterating `K₀`. -/
structure RingObj where
  carrier : Type
  inst : CommRing carrier

instance (x : RingObj) : CommRing x.carrier := x.inst

/-- Iterated `K₀` operator on commutative rings in `Type`. -/
noncomputable def iterK0 : ℕ → RingObj → RingObj
  | 0, x => x
  | n + 1, x =>
    let y := iterK0 n x
    ⟨K0 y.carrier, inferInstance⟩

/-- Are there fixed points or cycles in the `K₀`-tower besides `0` and `ℤ`? -/
theorem main :
    ∃ (R : Type) (inst : CommRing R),
      (∀ k : ℕ, ¬ Subsingleton (iterK0 k ⟨R, inst⟩).carrier ∧
        IsEmpty ((iterK0 k ⟨R, inst⟩).carrier ≃+* ℤ)) ∧
      ∃ n : ℕ, 0 < n ∧ Nonempty ((iterK0 n ⟨R, inst⟩).carrier ≃+* R) := by
  sorry

end OMA.S_mo_436592
