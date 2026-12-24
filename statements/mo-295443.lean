import Mathlib

namespace OMA.S_mo_295443
noncomputable section
open Module

/- For any syzygy M in a minimal free resolution, Ext in that degree is
Hom_A(M,K), since restriction from the preceding free module is zero.
For residue field K these are precisely the forms vanishing on m M.
Use all finite modules, so this interpretation also applies outside HF 1,n,n,1. -/
def pointForms (K A M : Type) [Field K] [CommRing A] [Algebra K A] [IsLocalRing A]
    [AddCommGroup M] [Module K M] [Module A M] : Submodule K (M →ₗ[K] K) where
  carrier := {f | ∀ a ∈ IsLocalRing.maximalIdeal A, ∀ x : M, f (a • x) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg a ha x
    simp [hf a ha x, hg a ha x]
  smul_mem' := by
    intro c f hf a ha x
    simp [hf a ha x]

/-- Projective coordinates for the length-one quotients at the closed point.
Two quotient maps specify the same hyperplane exactly when proportional. -/
def Geometry (K : Type) [Field K] : Prop :=
  ∀ (A M : Type) [CommRing A] [Algebra K A] [IsLocalRing A] [AddCommGroup M]
    [Module K M] [Module A M] [IsScalarTower K A M] [FiniteDimensional K M],
    let H := pointForms K A M
    -- Applied to F_l → Ω^l K, this identifies the degree-l cochain space
    -- of a minimal resolution with the forms on its syzygy.
    (∀ (F : Type) [AddCommGroup F] [Module K F] [Module A F] [IsScalarTower K A F]
      (π : F →ₗ[A] M), Function.Surjective π →
      LinearMap.ker (π.restrictScalars K) ≤ Submodule.span K
        {z : F | ∃ a ∈ IsLocalRing.maximalIdeal A, ∃ x : F, a • x = z} →
      ∃ e : H ≃ₗ[K] pointForms K A F, ∀ f x, (e f).val x = f.val (π x)) ∧
    ((∀ a : A, ∃ c : K, a - algebraMap K A c ∈ IsLocalRing.maximalIdeal A) →
      ∀ f : M →ₗ[K] K, f ∈ H ↔ ∀ a : A, ∀ x : M, f x = 0 → f (a • x) = 0) ∧
    ∃ e : H ≃ₗ[K] (Fin (finrank K H) → K), ∀ f g : H, f ≠ 0 → g ≠ 0 →
      (LinearMap.ker f.val = LinearMap.ker g.val ↔ ∃ c : Kˣ, e f = c • e g)

structure LocalVec (K A : Type) [Field K] [CommRing A] [Algebra K A] where
  E : Type
  [group : AddCommGroup E]
  [modK : Module K E]
  [modA : Module A E]
  [tower : IsScalarTower K A E]
  [fd : FiniteDimensional K E]

instance {K A : Type} [Field K] [CommRing A] [Algebra K A] (V : LocalVec K A) :
    AddCommGroup V.E := V.group
instance {K A : Type} [Field K] [CommRing A] [Algebra K A] (V : LocalVec K A) :
    Module K V.E := V.modK
instance {K A : Type} [Field K] [CommRing A] [Algebra K A] (V : LocalVec K A) :
    Module A V.E := V.modA
instance {K A : Type} [Field K] [CommRing A] [Algebra K A] (V : LocalVec K A) :
    IsScalarTower K A V.E := V.tower
instance {K A : Type} [Field K] [CommRing A] [Algebra K A] (V : LocalVec K A) :
    FiniteDimensional K V.E := V.fd

/-- A minimal free resolution as short exact sequences
0 → Ω^(l+1) → F_l → Ω^l → 0, with Ω^0 identified with S = K. -/
structure MinRes (K A : Type) [Field K] [CommRing A] [Algebra K A] [IsLocalRing A]
    [Module A K] where
  F : ℕ → LocalVec K A
  syz : ℕ → LocalVec K A
  free : ∀ l, Module.Free A (F l).E
  aug : (syz 0).E ≃ₗ[A] K
  cover : ∀ l, (F l).E →ₗ[A] (syz l).E
  inc : ∀ l, (syz (l+1)).E →ₗ[A] (F l).E
  onto : ∀ l, Function.Surjective (cover l)
  mono : ∀ l, Function.Injective (inc l)
  exactness : ∀ l, LinearMap.range (inc l) = LinearMap.ker (cover l)
  minimal : ∀ l, LinearMap.ker ((cover l).restrictScalars K) ≤ Submodule.span K
    {z : (F l).E | ∃ a ∈ IsLocalRing.maximalIdeal A, ∃ x : (F l).E, a • x = z}

namespace MinRes
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [IsLocalRing A]
  [Module A K] [SMulCommClass A K K] (R : MinRes K A)

abbrev C (l : ℕ) := (R.F l).E →ₗ[A] K

def delta (l : ℕ) : R.C l →ₗ[K] R.C (l+1) where
  toFun f := f.comp ((R.inc l).comp (R.cover (l+1)))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def boundaries : ∀ l, Submodule K (R.C l)
  | 0 => ⊥
  | l+1 => LinearMap.range (R.delta l)

abbrev cohomology {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (d : V →ₗ[K] W) (B : Submodule K V) :=
  (LinearMap.ker d) ⧸ B.comap (LinearMap.ker d).subtype

/-- Ext by the free resolution definition, H^l(Hom_A(F_•,S)).
The comap regards the boundaries as a subspace of the cocycles. -/
abbrev Ext (l : ℕ) := cohomology (R.delta l) (R.boundaries l)
end MinRes

/-- The residue action makes K the simple module S. In every degree
P(Ext) parametrizes A-stable hyperplanes in Ω^l S. -/
def ExtGeometry (K : Type) [Field K] : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra K A] [IsLocalRing A]
    [Module A K] [IsScalarTower K A K] [SMulCommClass A K K],
    (∀ a ∈ IsLocalRing.maximalIdeal A, ∀ c : K, a • c = 0) →
    (∀ a : A, ∃ c : K, a - algebraMap K A c ∈ IsLocalRing.maximalIdeal A) →
    ∀ (R : MinRes K A) (l : ℕ),
      R.delta l = 0 ∧ R.boundaries l = ⊥ ∧
      ∃ e : R.Ext l ≃ₗ[K] pointForms K A (R.syz l).E,
        (∀ (x y : R.Ext l) (hx : x ≠ 0) (hy : y ≠ 0),
          Projectivization.mk K x hx = Projectivization.mk K y hy ↔
            LinearMap.ker (e x).val = LinearMap.ker (e y).val) ∧
        (∀ f : (R.syz l).E →ₗ[K] K, f ≠ 0 →
          ((∀ a : A, ∀ z, f z = 0 → f (a • z) = 0) ↔
            ∃ x : R.Ext l, x ≠ 0 ∧ (e x).val = f))

structure Vec (K : Type) [Field K] where
  E : Type
  [group : AddCommGroup E]
  [modK : Module K E]
  [fd : FiniteDimensional K E]

instance {K : Type} [Field K] (V : Vec K) : AddCommGroup V.E := V.group
instance {K : Type} [Field K] (V : Vec K) : Module K V.E := V.modK
instance {K : Type} [Field K] (V : Vec K) : FiniteDimensional K V.E := V.fd

/-- Coordinates of A ⊗ V in the basis 1, xᵢ, xᵢ², s of
A = K[xᵢ]/(xᵢxⱼ for i ≠ j, xᵢ³ - xⱼ³), n ≥ 2.
Here s is the common cube, and every monomial of degree ≥ 4 vanishes. -/
abbrev FF (n : ℕ) (V : Type) := V × (Fin n → V) × (Fin n → V) × V

/-- Multiplication by a matrix ∑ xᵢ Xᵢ + ∑ xᵢ² Yᵢ, in free module coordinates. -/
def diff {K : Type} [Field K] {n : ℕ} {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (X Y : Fin n → V →ₗ[K] W) (p : FF n V) : FF n W :=
  (0, fun i => X i p.1, fun i => Y i p.1 + X i (p.2.1 i),
    ∑ i, (Y i (p.2.1 i) + X i (p.2.2.1 i)))

/-- Exhibit an entire minimal free resolution of the residue field.
The ranks are dim Ext^l_A(K,K) by the minimal resolution definition:
applying Hom_A(-,K) kills every entry of the differentials. -/
def FermatRanks (K : Type) [Field K] (n : ℕ) (a : ℕ → ℕ) : Prop :=
  ∃ (V : ℕ → Vec K) (X Y : ∀ l : ℕ, Fin n → (V (l+1)).E →ₗ[K] (V l).E),
    (∀ l, finrank K (V l).E = a l) ∧
    -- On applying Hom_A(-,K), cochains are the duals of the generators,
    -- evaluated via the constant coefficient. The coboundaries vanish.
    (∀ l, finrank K ((V l).E →ₗ[K] K) = a l ∧
      ∀ (f : (V l).E →ₗ[K] K) (p : FF n (V (l+1)).E),
        f (diff (X l) (Y l) p).1 = 0) ∧
    (∀ p : FF n (V 0).E, (∃ q, diff (X 0) (Y 0) q = p) ↔ p.1 = 0) ∧
    (∀ l, ∀ p : FF n (V (l+1)).E,
      (∃ q, diff (X (l+1)) (Y (l+1)) q = p) ↔ diff (X l) (Y l) p = 0)

-- A001353 starts with 0,1. Hom is in degree zero, so the shift is one.
def pell4 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | l+2 => 4 * pell4 (l+1) - pell4 l

/-- A linear section of projective space on V³, described by its affine cone.
T cuts it out by W-valued linear equations; on each coordinate block the
equations have full rank. The three projections of the cone are the sums of
the degree-one and degree-two matrices of the next resolution map. -/
def TripleSection (K : Type) [Field K] (W V U : Vec K)
    (X Y : Fin 3 → U.E →ₗ[K] V.E) : Prop :=
  ∃ (T : (Fin 3 → V.E) →ₗ[K] W.E) (e : U.E ≃ₗ[K] LinearMap.ker T),
    (∀ i : Fin 3, ∀ w : W.E, ∃ v : V.E, T (Pi.single i v) = w) ∧
    (∀ i : Fin 3, ∀ u : U.E, (e u).val i = X i u + Y i u) ∧
    (∀ i : Fin 3, ∀ v : V.E, ∃ u : U.E, (e u).val i = v)

/-- For the ternary Fermat algebra the successive generator spaces of the
same exact resolution are linear sections. Their cone dimensions obey the
recurrence by the codimension of each section. -/
def ThreeGeometry (K : Type) [Field K] (a : ℕ → ℕ) : Prop :=
  (∃ (V : ℕ → Vec K) (X Y : ∀ l : ℕ, Fin 3 → (V (l+1)).E →ₗ[K] (V l).E),
    (∀ l, finrank K (V l).E = a l) ∧
    (∀ p : FF 3 (V 0).E, (∃ q, diff (X 0) (Y 0) q = p) ↔ p.1 = 0) ∧
    (∀ l, ∀ p : FF 3 (V (l+1)).E,
      (∃ q, diff (X (l+1)) (Y (l+1)) q = p) ↔ diff (X l) (Y l) p = 0) ∧
    ∀ l, TripleSection K (V l) (V (l+1)) (V (l+2)) (X (l+1)) (Y (l+1))) ∧
  ∀ l, a (l+2) + a l = 3 * a (l+1)

theorem main : ∀ (K : Type) [Field K], Geometry K ∧ ExtGeometry K ∧
    ∀ n : ℕ, 2 ≤ n → ∃ a : ℕ → ℕ, FermatRanks K n a ∧
      a 0 = 1 ∧ a 1 = n ∧ (∀ l, a (l+2) + a l = n * a (l+1)) ∧
      (n = 3 → ThreeGeometry K a ∧ ∀ l, a l = Nat.fib (2*l+2)) ∧
      (n = 4 → ∀ l, a l = pell4 (l+1)) := by sorry

end
end OMA.S_mo_295443
