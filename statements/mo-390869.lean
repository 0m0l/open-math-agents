import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Operations

namespace OMA.S_mo_390869

open scoped TensorProduct

/-!
# Independence of flat resolutions for almost Tor (Gabber-Ramero 2.4.10)

Let V be a commutative ring and m an idempotent ideal (m * m = m).
In the category of almost V-modules, there are generally no nonzero projectives
so the classical projective comparison theorem fails. We show why almost Tor is
nevertheless well-defined and independent of the choice of almost-flat resolution
without any chain-map lifting between resolutions:
1. Idempotence m * m = m implies m^(k+1) = m for all k and closure of almost-zero
   modules under extensions (Serre subcategory property).
2. Almost Acyclic Assembly Theorem: for any first-quadrant double complex D of
   V-modules whose augmented rows D_{.,q} -> B_q are almost acyclic, the canonical
   projection Tot(D) -> B is an almost quasi-isomorphism in every degree.
3. For any augmented resolutions P -> M and F -> N such that each P_p (x) F_. -> P_p (x) N
   and P_. (x) F_q -> M (x) F_q are almost acyclic, the tensor double complex yields
   explicit almost quasi-isomorphisms linking M (x) F_. and N (x) P_. via Tot(P (x) F),
   establishing resolution-independence of almost Tor without lifting maps F -> G.
-/

/-- A V-module M is almost zero with respect to an ideal m if m annihilates M. -/
def IsAlmostZero {V : Type} [CommRing V] (m : Ideal V)
    (M : Type) [AddCommGroup M] [Module V M] : Prop :=
  ∀ ε ∈ m, ∀ x : M, ε • x = 0

/-- A non-negatively graded chain complex of V-modules. -/
structure ChainCx (V : Type) [CommRing V] where
  X : ℕ → Type
  [addCommGroup : ∀ n, AddCommGroup (X n)]
  [module : ∀ n, Module V (X n)]
  d : ∀ n, X (n + 1) →ₗ[V] X n
  d_comp_d : ∀ n x, d n (d (n + 1) x) = 0

instance {V : Type} [CommRing V] (C : ChainCx V) (n : ℕ) : AddCommGroup (C.X n) :=
  C.addCommGroup n

instance {V : Type} [CommRing V] (C : ChainCx V) (n : ℕ) : Module V (C.X n) :=
  C.module n

/-- Cycle predicate in degree n of a non-negatively graded chain complex. -/
def IsCycle {V : Type} [CommRing V] (C : ChainCx V) : ∀ n, C.X n → Prop
  | 0, _ => True
  | n + 1, x => C.d n x = 0

/-- A chain map between non-negatively graded chain complexes of V-modules. -/
structure ChainMap {V : Type} [CommRing V] (C D : ChainCx V) where
  f : ∀ n, C.X n →ₗ[V] D.X n
  comm : ∀ n x, D.d n (f (n + 1) x) = f n (C.d n x)

/-- A chain map is an almost quasi-isomorphism with respect to m if it induces an
almost isomorphism on homology in every degree n. -/
def IsAlmostQuasiIso {V : Type} [CommRing V] (m : Ideal V)
    {C D : ChainCx V} (φ : ChainMap C D) : Prop :=
  ∀ n,
    (∀ z : C.X n, IsCycle C n z → ∀ b : D.X (n + 1), φ.f n z = D.d n b →
      ∀ ε ∈ m, ∃ c : C.X (n + 1), C.d n c = ε • z) ∧
    (∀ w : D.X n, IsCycle D n w → ∀ ε ∈ m,
      ∃ z : C.X n, IsCycle C n z ∧ ∃ b : D.X (n + 1), φ.f n z + D.d n b = ε • w)

/-- An augmented non-negatively graded chain complex C_. -> M of V-modules. -/
structure AugChainCx (V : Type) [CommRing V] where
  C : ChainCx V
  M : Type
  [addCommGroupM : AddCommGroup M]
  [moduleM : Module V M]
  aug : C.X 0 →ₗ[V] M
  aug_d : ∀ x, aug (C.d 0 x) = 0

instance {V : Type} [CommRing V] (A : AugChainCx V) : AddCommGroup A.M := A.addCommGroupM
instance {V : Type} [CommRing V] (A : AugChainCx V) : Module V A.M := A.moduleM

/-- An augmented chain complex is almost acyclic with respect to m if its
augmentation is almost surjective and all homology groups vanish almost. -/
def IsAlmostAcyclic {V : Type} [CommRing V] (m : Ideal V) (A : AugChainCx V) : Prop :=
  (∀ ε ∈ m, ∀ y : A.M, ∃ x : A.C.X 0, A.aug x = ε • y) ∧
  (∀ ε ∈ m, ∀ x : A.C.X 0, A.aug x = 0 → ∃ y : A.C.X 1, A.C.d 0 y = ε • x) ∧
  (∀ n, ∀ ε ∈ m, ∀ x : A.C.X (n + 1), A.C.d n x = 0 → ∃ y : A.C.X (n + 2), A.C.d (n + 1) y = ε • x)

/-- A first-quadrant double complex of V-modules with commuting horizontal and
vertical differentials. -/
structure DoubleCx (V : Type) [CommRing V] where
  X : ℕ → ℕ → Type
  [addCommGroup : ∀ p q, AddCommGroup (X p q)]
  [module : ∀ p q, Module V (X p q)]
  dh : ∀ p q, X (p + 1) q →ₗ[V] X p q
  dv : ∀ p q, X p (q + 1) →ₗ[V] X p q
  dh_dh : ∀ p q x, dh p q (dh (p + 1) q x) = 0
  dv_dv : ∀ p q x, dv p q (dv p (q + 1) x) = 0
  comm : ∀ p q x, dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x)

instance {V : Type} [CommRing V] (D : DoubleCx V) (p q : ℕ) : AddCommGroup (D.X p q) :=
  D.addCommGroup p q

instance {V : Type} [CommRing V] (D : DoubleCx V) (p q : ℕ) : Module V (D.X p q) :=
  D.module p q

/-- Helper for total complex degree-n carrier: dependent family over p in Fin (n + 1)
of D.X p (n - p). -/
abbrev TotTerm {V : Type} [CommRing V] (D : DoubleCx V) (n : ℕ) : Type :=
  ∀ p : Fin (n + 1), D.X p.1 (n - p.1)

/-- Transport along q₁ = q₂ in the second index of a double complex. -/
def doubleCast {V : Type} [CommRing V] (D : DoubleCx V) {p q₁ q₂ : ℕ} (h : q₁ = q₂) :
    D.X p q₁ →ₗ[V] D.X p q₂ :=
  h ▸ LinearMap.id

/-- Horizontal differential piece in Tot(D): D_{p+1, n-p} -> D_{p, n-p}. -/
def totDh {V : Type} [CommRing V] (D : DoubleCx V) (n : ℕ) (p : Fin (n + 1)) :
    TotTerm D (n + 1) →ₗ[V] D.X p.1 (n - p.1) where
  toFun x := D.dh p.1 (n - p.1) (doubleCast D (Nat.succ_sub_succ_eq_sub n p.1) (x ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩))
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]

/-- Vertical differential piece in Tot(D) with Koszul sign (-1)^p: D_{p, n+1-p} -> D_{p, n-p}. -/
def totDv {V : Type} [CommRing V] (D : DoubleCx V) (n : ℕ) (p : Fin (n + 1)) :
    TotTerm D (n + 1) →ₗ[V] D.X p.1 (n - p.1) where
  toFun x :=
    ((-1 : ℤ) ^ p.1) •
      D.dv p.1 (n - p.1)
        (doubleCast D (Nat.sub_add_comm (Nat.lt_succ_iff.mp p.2))
          (x ⟨p.1, Nat.lt_succ_of_lt p.2⟩))
  map_add' x y := by simp [map_add, smul_add]
  map_smul' r x := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    exact smul_comm ((-1 : ℤ) ^ p.1) r _

/-- Total differential d_n : Tot_{n+1}(D) -> Tot_n(D). -/
def totDiff {V : Type} [CommRing V] (D : DoubleCx V) (n : ℕ) :
    TotTerm D (n + 1) →ₗ[V] TotTerm D n where
  toFun x p := totDh D n p x + totDv D n p x
  map_add' x y := by ext p; simp [map_add, add_add_add_comm]
  map_smul' r x := by ext p; simp [map_smul, smul_add]

/-- A row-augmented double complex: a double complex D with horizontal augmentations
D_{0,q} -> B_q into a chain complex B. -/
structure RowAugDoubleCx (V : Type) [CommRing V] where
  D : DoubleCx V
  B : ChainCx V
  aug : ∀ q, D.X 0 q →ₗ[V] B.X q
  aug_dh : ∀ q x, aug q (D.dh 0 q x) = 0
  aug_dv : ∀ q x, B.d q (aug (q + 1) x) = aug q (D.dv 0 q x)

/-- The q-th augmented row D_{.,q} -> B_q of a row-augmented double complex. -/
def rowAugCx {V : Type} [CommRing V] (R : RowAugDoubleCx V) (q : ℕ) : AugChainCx V where
  C :=
    { X := fun p => R.D.X p q
      d := fun p => R.D.dh p q
      d_comp_d := fun p x => R.D.dh_dh p q x }
  M := R.B.X q
  aug := R.aug q
  aug_d := R.aug_dh q

/-- Tensor product of an augmented complex P -> M with a single module N on the right. -/
noncomputable def augTensorRight {V : Type} [CommRing V] (P : AugChainCx V)
    (N : Type) [AddCommGroup N] [Module V N] : AugChainCx V where
  C :=
    { X := fun p => P.C.X p ⊗[V] N
      d := fun p => (P.C.d p).rTensor N
      d_comp_d := fun p x => by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
        have h0 : (P.C.d p).comp (P.C.d (p + 1)) = 0 := by
          ext y; exact P.C.d_comp_d p y
        rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply] }
  M := P.M ⊗[V] N
  aug := P.aug.rTensor N
  aug_d := fun x => by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have h0 : P.aug.comp (P.C.d 0) = 0 := by
      ext y; exact P.aug_d y
    rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- Chain complex M (x) F_. obtained by tensoring M on the left with F.C. -/
noncomputable def leftTensorCx {V : Type} [CommRing V]
    (M : Type) [AddCommGroup M] [Module V M] (F : ChainCx V) : ChainCx V where
  X := fun q => M ⊗[V] F.X q
  d := fun q => (F.d q).lTensor M
  d_comp_d := fun q x => by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have h0 : (F.d q).comp (F.d (q + 1)) = 0 := by
      ext y; exact F.d_comp_d q y
    rw [h0, LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- Tensor double complex P_. (x) F_. of two augmented complexes P -> M and F -> N,
horizontally augmented to M (x) F_.. -/
noncomputable def tensorRowAug {V : Type} [CommRing V]
    (P F : AugChainCx V) : RowAugDoubleCx V where
  D :=
    { X := fun p q => P.C.X p ⊗[V] F.C.X q
      dh := fun p q => (P.C.d p).rTensor (F.C.X q)
      dv := fun p q => (F.C.d q).lTensor (P.C.X p)
      dh_dh := fun p q x => by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
        have h0 : (P.C.d p).comp (P.C.d (p + 1)) = 0 := by
          ext y; exact P.C.d_comp_d p y
        rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply]
      dv_dv := fun p q x => by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
        have h0 : (F.C.d q).comp (F.C.d (q + 1)) = 0 := by
          ext y; exact F.C.d_comp_d q y
        rw [h0, LinearMap.lTensor_zero, LinearMap.zero_apply]
      comm := fun p q x => by
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
            LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor] }
  B := leftTensorCx P.M F.C
  aug := fun q => P.aug.rTensor (F.C.X q)
  aug_dh := fun q x => by
    change (P.aug.rTensor (F.C.X q)) (((P.C.d 0).rTensor (F.C.X q)) x) = 0
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have h0 : P.aug.comp (P.C.d 0) = 0 := by
      ext y; exact P.aug_d y
    rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply]
  aug_dv := fun q x => by
    change ((F.C.d q).lTensor P.M) ((P.aug.rTensor (F.C.X (q + 1))) x) =
      (P.aug.rTensor (F.C.X q)) (((F.C.d q).lTensor (P.C.X 0)) x)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
        LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

/-- Main theorem for mo-390869 (Gabber-Ramero 2.4.10):
1. Idempotent ideal m * m = m implies m^(k+1) = m and extension-closure of IsAlmostZero.
2. Almost Acyclic Assembly: for any row-augmented first-quadrant double complex R
   whose rows are almost acyclic, there is a total complex T with X n = TotTerm R.D n
   and d n = totDiff R.D n such that projection onto R.B is an almost quasi-isomorphism.
3. Resolution-independence of almost Tor without lifting maps: for any two augmented
   resolutions P -> M and F -> N such that all rows P_. (x) F_q -> M (x) F_q and
   all columns F_. (x) P_p -> N (x) P_p are almost acyclic, there exist a chain complex
   T and explicit almost quasi-isomorphisms T -> M (x) F_. and T -> N (x) P_.. -/
theorem main :
    (∀ {V : Type} [CommRing V] (m : Ideal V), m * m = m →
      (∀ k : ℕ, m ^ (k + 1) = m) ∧
      (∀ {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
        [Module V A] [Module V B] [Module V C]
        (i : A →ₗ[V] B) (p : B →ₗ[V] C),
        (∀ x : B, p x = 0 → ∃ a : A, i a = x) →
        IsAlmostZero m A → IsAlmostZero m C → IsAlmostZero m B)) ∧
    (∀ {V : Type} [CommRing V] (m : Ideal V), m * m = m →
      ∀ (R : RowAugDoubleCx V),
        (∀ q, IsAlmostAcyclic m (rowAugCx R q)) →
        ∃ (h : ∀ n x, totDiff R.D n (totDiff R.D (n + 1) x) = 0),
          ∃ (φ : ChainMap { X := TotTerm R.D, d := totDiff R.D, d_comp_d := h } R.B),
            (∀ n x, φ.f n x = R.aug n (x ⟨0, Nat.zero_lt_succ n⟩)) ∧
            IsAlmostQuasiIso m φ) ∧
    (∀ {V : Type} [CommRing V] (m : Ideal V), m * m = m →
      ∀ (P F : AugChainCx V),
        (∀ q, IsAlmostAcyclic m (augTensorRight P (F.C.X q))) →
        (∀ p, IsAlmostAcyclic m (augTensorRight F (P.C.X p))) →
        ∃ (h : ∀ n x, totDiff (tensorRowAug P F).D n (totDiff (tensorRowAug P F).D (n + 1) x) = 0),
          let T : ChainCx V := { X := TotTerm (tensorRowAug P F).D, d := totDiff (tensorRowAug P F).D, d_comp_d := h }
          ∃ (φ₁ : ChainMap T (leftTensorCx P.M F.C))
            (φ₂ : ChainMap T (leftTensorCx F.M P.C)),
            IsAlmostQuasiIso m φ₁ ∧ IsAlmostQuasiIso m φ₂) := by
  sorry

end OMA.S_mo_390869
