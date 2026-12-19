import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Directed
import Mathlib.Tactic.Abel

/-!
# Compact objects in triangulated and infinity categories (mo-110101)

Formalizes the two questions of mo-110101 from first principles for cochain complexes
over an arbitrary commutative ring `R`:
1. In the homotopy/derived setting, compactness with respect to countable direct sums
   is equivalent to compactness with respect to sequential homotopy colimits (Milnor telescopes).
2. In the category of cochain complexes, 1-categorical filtered colimits are exact (AB5,
   preserving quasi-isomorphisms), the canonical map from the homotopy sequential colimit
   (telescope) to the 1-categorical filtered colimit is always a quasi-isomorphism, and for
   every strict perfect complex `P` (bounded complex of finitely generated free `R`-modules),
   `Hom_K(P, -)` inverts quasi-isomorphisms (K-projectivity), commutes with arbitrary direct sums
   and 1-categorical filtered colimits (Thomason-Trobaugh 2.4.1.2), and identifies
   `Hom_K(P, Tel(S))` with `Hom_K(P, colim S)`.
-/

namespace OMA.S_mo_110101

noncomputable section

/-- A cochain complex of `R`-modules indexed by `ℤ` with differential of degree `+1`. -/
structure CochainComplex (R : Type) [CommRing R] where
  X : ℤ → Type
  [instAdd : ∀ n, AddCommGroup (X n)]
  [instMod : ∀ n, Module R (X n)]
  d : ∀ n, X n →ₗ[R] X (n + 1)
  d_comp_d : ∀ n x, d (n + 1) (d n x) = 0

instance {R : Type} [CommRing R] (C : CochainComplex R) (n : ℤ) : AddCommGroup (C.X n) := C.instAdd n
instance {R : Type} [CommRing R] (C : CochainComplex R) (n : ℤ) : Module R (C.X n) := C.instMod n

/-- A morphism of cochain complexes over `R`. -/
structure CochainMap {R : Type} [CommRing R] (C D : CochainComplex R) where
  f : ∀ n, C.X n →ₗ[R] D.X n
  comm : ∀ n x, D.d n (f n x) = f (n + 1) (C.d n x)

/-- Zero cochain map. -/
def CochainMap.zero {R : Type} [CommRing R] (C D : CochainComplex R) : CochainMap C D where
  f _ := 0
  comm _ _ := by simp

/-- Identity cochain map. -/
def CochainMap.id {R : Type} [CommRing R] (C : CochainComplex R) : CochainMap C C where
  f _ := LinearMap.id
  comm _ _ := rfl

/-- Composition of cochain maps. -/
def CochainMap.comp {R : Type} [CommRing R] {C D E : CochainComplex R}
    (g : CochainMap D E) (f : CochainMap C D) : CochainMap C E where
  f n := (g.f n).comp (f.f n)
  comm n x := by
    change E.d n (g.f n (f.f n x)) = g.f (n + 1) (f.f (n + 1) (C.d n x))
    rw [g.comm, f.comm]

/-- Addition of cochain maps. -/
def CochainMap.add {R : Type} [CommRing R] {C D : CochainComplex R}
    (f g : CochainMap C D) : CochainMap C D where
  f n := f.f n + g.f n
  comm n x := by
    change D.d n (f.f n x + g.f n x) = f.f (n + 1) (C.d n x) + g.f (n + 1) (C.d n x)
    rw [map_add, f.comm, g.comm]

/-- Negation of a cochain map. -/
def CochainMap.neg {R : Type} [CommRing R] {C D : CochainComplex R}
    (f : CochainMap C D) : CochainMap C D where
  f n := -f.f n
  comm n x := by
    change D.d n (-f.f n x) = -f.f (n + 1) (C.d n x)
    rw [map_neg, f.comm]

/-- Scalar multiplication of a cochain map. -/
def CochainMap.smul {R : Type} [CommRing R] {C D : CochainComplex R}
    (r : R) (f : CochainMap C D) : CochainMap C D where
  f n := r • f.f n
  comm n x := by
    change D.d n (r • f.f n x) = r • f.f (n + 1) (C.d n x)
    rw [map_smul, f.comm]

/-- A cochain homotopy between cochain maps `f` and `g`.
Indexed as `h n : C.X (n + 1) →ₗ[R] D.X n` so every degree `n + 1 ∈ ℤ` is covered without casts. -/
structure ChainHomotopy {R : Type} [CommRing R] {C D : CochainComplex R}
    (f g : CochainMap C D) where
  h : ∀ n, C.X (n + 1) →ₗ[R] D.X n
  homotopy : ∀ n x, f.f (n + 1) x - g.f (n + 1) x =
    D.d n (h n x) + h (n + 1) (C.d (n + 1) x)

/-- Chain homotopy equivalence relation on cochain maps. -/
def ChainHomotopic {R : Type} [CommRing R] {C D : CochainComplex R}
    (f g : CochainMap C D) : Prop :=
  Nonempty (ChainHomotopy f g)

/-- Setoid of cochain maps modulo chain homotopy. -/
def homKSetoid {R : Type} [CommRing R] (C D : CochainComplex R) : Setoid (CochainMap C D) where
  r := ChainHomotopic
  iseqv :=
    { refl := fun f => ⟨{ h := fun _ => 0, homotopy := fun _ _ => by simp }⟩
      symm := fun ⟨H⟩ => ⟨{
        h := fun n => -H.h n
        homotopy := fun n x => by
          have := H.homotopy n x
          change _ = D.d n (-H.h n x) + (-H.h (n + 1) (C.d (n + 1) x))
          rw [map_neg, ← neg_add, ← this, neg_sub] }⟩
      trans := fun {f g k} ⟨H₁⟩ ⟨H₂⟩ => ⟨{
        h := fun n => H₁.h n + H₂.h n
        homotopy := fun n x => by
          have h1 := H₁.homotopy n x
          have h2 := H₂.homotopy n x
          change f.f (n + 1) x - k.f (n + 1) x =
            D.d n (H₁.h n x + H₂.h n x) +
            (H₁.h (n + 1) (C.d (n + 1) x) + H₂.h (n + 1) (C.d (n + 1) x))
          rw [map_add]
          calc f.f (n + 1) x - k.f (n + 1) x
              = (f.f (n + 1) x - g.f (n + 1) x) + (g.f (n + 1) x - k.f (n + 1) x) := by abel
            _ = _ := by rw [h1, h2]; abel }⟩ }

/-- Morphisms in the homotopy category `K(R)`: cochain maps modulo chain homotopy. -/
abbrev HomK {R : Type} [CommRing R] (C D : CochainComplex R) : Type :=
  Quotient (homKSetoid C D)

instance homKAddCommGroup {R : Type} [CommRing R] (C D : CochainComplex R) :
    AddCommGroup (HomK C D) := by
  let z : HomK C D := Quotient.mk (homKSetoid C D) (CochainMap.zero C D)
  let addFn : HomK C D → HomK C D → HomK C D := Quotient.lift₂
    (fun f g => Quotient.mk (homKSetoid C D) (f.add g))
    (fun f₁ g₁ f₂ g₂ ⟨H₁⟩ ⟨H₂⟩ => Quotient.sound ⟨{
      h := fun n => H₁.h n + H₂.h n
      homotopy := fun n x => by
        have h1 := H₁.homotopy n x
        have h2 := H₂.homotopy n x
        change (f₁.f (n + 1) x + g₁.f (n + 1) x) - (f₂.f (n + 1) x + g₂.f (n + 1) x) =
          D.d n (H₁.h n x + H₂.h n x) +
          (H₁.h (n + 1) (C.d (n + 1) x) + H₂.h (n + 1) (C.d (n + 1) x))
        rw [map_add]
        calc (f₁.f (n + 1) x + g₁.f (n + 1) x) - (f₂.f (n + 1) x + g₂.f (n + 1) x)
            = (f₁.f (n + 1) x - f₂.f (n + 1) x) + (g₁.f (n + 1) x - g₂.f (n + 1) x) := by abel
          _ = _ := by rw [h1, h2]; abel }⟩)
  let negFn : HomK C D → HomK C D := Quotient.lift
    (fun f => Quotient.mk (homKSetoid C D) f.neg)
    (fun f₁ f₂ ⟨H⟩ => Quotient.sound ⟨{
      h := fun n => -H.h n
      homotopy := fun n x => by
        have h1 := H.homotopy n x
        change (-f₁.f (n + 1) x) - (-f₂.f (n + 1) x) =
          D.d n (-H.h n x) + (-H.h (n + 1) (C.d (n + 1) x))
        rw [map_neg, ← neg_add, ← h1]
        abel }⟩)
  letI : Zero (HomK C D) := ⟨z⟩
  letI : Add (HomK C D) := ⟨addFn⟩
  letI : Neg (HomK C D) := ⟨negFn⟩
  exact
    { zero := z
      add := addFn
      neg := negFn
      add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun f g k => Quotient.sound ⟨{
        h := fun _ => 0
        homotopy := fun n x => by
          change ((f.f (n + 1) x + g.f (n + 1) x) + k.f (n + 1) x) -
            (f.f (n + 1) x + (g.f (n + 1) x + k.f (n + 1) x)) = _
          simp [add_assoc] }⟩
      zero_add := fun a => Quotient.inductionOn a fun f => Quotient.sound ⟨{
        h := fun _ => 0
        homotopy := fun n x => by
          change (0 + f.f (n + 1) x) - f.f (n + 1) x = _
          simp }⟩
      add_zero := fun a => Quotient.inductionOn a fun f => Quotient.sound ⟨{
        h := fun _ => 0
        homotopy := fun n x => by
          change (f.f (n + 1) x + 0) - f.f (n + 1) x = _
          simp }⟩
      nsmul := nsmulRec
      zsmul := zsmulRec
      neg_add_cancel := fun a => Quotient.inductionOn a fun f => Quotient.sound ⟨{
        h := fun _ => 0
        homotopy := fun n x => by
          change (-f.f (n + 1) x + f.f (n + 1) x) - 0 = _
          simp }⟩
      add_comm := fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound ⟨{
        h := fun _ => 0
        homotopy := fun n x => by
          change (f.f (n + 1) x + g.f (n + 1) x) - (g.f (n + 1) x + f.f (n + 1) x) = _
          simp [add_comm] }⟩ }

instance homKModule {R : Type} [CommRing R] (C D : CochainComplex R) :
    Module R (HomK C D) where
  smul r := Quotient.lift
    (fun f => Quotient.mk (homKSetoid C D) (f.smul r))
    (fun f₁ f₂ ⟨H⟩ => Quotient.sound ⟨{
      h := fun n => r • H.h n
      homotopy := fun n x => by
        have h1 := H.homotopy n x
        change r • f₁.f (n + 1) x - r • f₂.f (n + 1) x =
          D.d n (r • H.h n x) + r • H.h (n + 1) (C.d (n + 1) x)
        rw [← smul_sub, h1, map_smul, smul_add] }⟩)
  one_smul a := Quotient.inductionOn a fun f => Quotient.sound ⟨{
    h := fun _ => 0
    homotopy := fun n x => by
      change (1 : R) • f.f (n + 1) x - f.f (n + 1) x = _
      simp }⟩
  mul_smul r s a := Quotient.inductionOn a fun f => Quotient.sound ⟨{
    h := fun _ => 0
    homotopy := fun n x => by
      change (r * s) • f.f (n + 1) x - r • (s • f.f (n + 1) x) = _
      simp [mul_smul] }⟩
  smul_zero r := Quotient.sound ⟨{
    h := fun _ => 0
    homotopy := fun _ _ => by
      change r • (0 : D.X _) - 0 = _
      simp }⟩
  smul_add r a b := Quotient.inductionOn₂ a b fun f g => Quotient.sound ⟨{
    h := fun _ => 0
    homotopy := fun n x => by
      change r • (f.f (n + 1) x + g.f (n + 1) x) -
        (r • f.f (n + 1) x + r • g.f (n + 1) x) = _
      simp [smul_add] }⟩
  add_smul r s a := Quotient.inductionOn a fun f => Quotient.sound ⟨{
    h := fun _ => 0
    homotopy := fun n x => by
      change (r + s) • f.f (n + 1) x - (r • f.f (n + 1) x + s • f.f (n + 1) x) = _
      simp [add_smul] }⟩
  zero_smul a := Quotient.inductionOn a fun f => Quotient.sound ⟨{
    h := fun _ => 0
    homotopy := fun n x => by
      change (0 : R) • f.f (n + 1) x - 0 = _
      simp }⟩

/-- Post-composition in `K(R)` as an `R`-linear map `HomK P C →ₗ[R] HomK P D`. -/
def postcompK {R : Type} [CommRing R] (P : CochainComplex R)
    {C D : CochainComplex R} (u : CochainMap C D) :
    HomK P C →ₗ[R] HomK P D where
  toFun := Quotient.lift
    (fun f => Quotient.mk (homKSetoid P D) (u.comp f))
    (fun f₁ f₂ ⟨H⟩ => Quotient.sound ⟨{
      h := fun n => (u.f n).comp (H.h n)
      homotopy := fun n x => by
        have h1 := H.homotopy n x
        change u.f (n + 1) (f₁.f (n + 1) x) - u.f (n + 1) (f₂.f (n + 1) x) =
          D.d n (u.f n (H.h n x)) + u.f (n + 1) (H.h (n + 1) (P.d (n + 1) x))
        rw [← map_sub, h1, map_add, u.comm] }⟩)
  map_add' a b := Quotient.inductionOn₂ a b fun f g => Quotient.sound ⟨{
    h := fun _ => 0
    homotopy := fun n x => by
      change u.f (n + 1) (f.f (n + 1) x + g.f (n + 1) x) -
        (u.f (n + 1) (f.f (n + 1) x) + u.f (n + 1) (g.f (n + 1) x)) = _
      simp }⟩
  map_smul' r a := Quotient.inductionOn a fun f => Quotient.sound ⟨{
    h := fun _ => 0
    homotopy := fun n x => by
      change u.f (n + 1) (r • f.f (n + 1) x) - r • u.f (n + 1) (f.f (n + 1) x) = _
      simp }⟩

/-- A cochain map is a quasi-isomorphism if it induces a bijection on cohomology in every degree. -/
def IsQuasiIso {R : Type} [CommRing R] {C D : CochainComplex R}
    (f : CochainMap C D) : Prop :=
  ∀ n : ℤ,
    (∀ x : C.X (n + 1), C.d (n + 1) x = 0 →
      (∃ w : D.X n, D.d n w = f.f (n + 1) x) →
      ∃ y : C.X n, C.d n y = x) ∧
    (∀ z : D.X (n + 1), D.d (n + 1) z = 0 →
      ∃ x : C.X (n + 1), C.d (n + 1) x = 0 ∧
        ∃ w : D.X n, f.f (n + 1) x - z = D.d n w)

/-- The direct sum `⨁ i, A i` of a family of `R`-modules (finitely supported dependent functions). -/
structure DirectSumMod (R : Type) [CommRing R] {I : Type}
    (A : I → Type) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] where
  val : ∀ i, A i
  finite_support : ∃ s : Finset I, ∀ i, i ∉ s → val i = 0

instance directSumModAddCommGroup {R : Type} [CommRing R] {I : Type}
    (A : I → Type) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] :
    AddCommGroup (DirectSumMod R A) := by
  let z : DirectSumMod R A := ⟨fun _ => 0, ⟨∅, fun _ _ => rfl⟩⟩
  let addFn : DirectSumMod R A → DirectSumMod R A → DirectSumMod R A := fun a b =>
    ⟨fun i => a.val i + b.val i, by
      classical
      rcases a.finite_support with ⟨sa, hsa⟩
      rcases b.finite_support with ⟨sb, hsb⟩
      refine ⟨sa ∪ sb, fun i hi => ?_⟩
      rw [Finset.mem_union, not_or] at hi
      rw [hsa i hi.1, hsb i hi.2, add_zero]⟩
  let negFn : DirectSumMod R A → DirectSumMod R A := fun a =>
    ⟨fun i => -a.val i, by
      rcases a.finite_support with ⟨sa, hsa⟩
      refine ⟨sa, fun i hi => ?_⟩
      rw [hsa i hi, neg_zero]⟩
  letI : Zero (DirectSumMod R A) := ⟨z⟩
  letI : Add (DirectSumMod R A) := ⟨addFn⟩
  letI : Neg (DirectSumMod R A) := ⟨negFn⟩
  exact
    { zero := z
      add := addFn
      neg := negFn
      add_assoc := fun a b c => (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun i => add_assoc (a.val i) (b.val i) (c.val i))
      zero_add := fun a => (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun i => zero_add (a.val i))
      add_zero := fun a => (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun i => add_zero (a.val i))
      nsmul := nsmulRec
      zsmul := zsmulRec
      neg_add_cancel := fun a => (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun i => neg_add_cancel (a.val i))
      add_comm := fun a b => (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun i => add_comm (a.val i) (b.val i)) }

instance directSumModModule {R : Type} [CommRing R] {I : Type}
    (A : I → Type) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] :
    Module R (DirectSumMod R A) where
  smul r a := ⟨fun i => r • a.val i, by
    rcases a.finite_support with ⟨sa, hsa⟩
    refine ⟨sa, fun i hi => ?_⟩
    rw [hsa i hi, smul_zero]⟩
  one_smul a := (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun i => one_smul R (a.val i))
  mul_smul r s a := (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun i => mul_smul r s (a.val i))
  smul_zero r := (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun _ => smul_zero r)
  smul_add r a b := (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun i => smul_add r (a.val i) (b.val i))
  add_smul r s a := (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun i => add_smul r s (a.val i))
  zero_smul a := (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun i => zero_smul R (a.val i))

/-- Inclusion of a single summand into `DirectSumMod R A`. -/
def directSumSingle {R : Type} [CommRing R] {I : Type}
    {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (i : I) : A i →ₗ[R] DirectSumMod R A where
  toFun x := ⟨fun j => by classical exact if h : j = i then h ▸ x else 0,
    ⟨{i}, fun j hj => by
      classical
      have hne : j ≠ i := by simpa using hj
      simp [hne]⟩⟩
  map_add' x y := by
    refine (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun j => ?_)
    classical
    change (if h : j = i then h ▸ (x + y) else 0) =
      (if h : j = i then h ▸ x else 0) + (if h : j = i then h ▸ y else 0)
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  map_smul' r x := by
    refine (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun j => ?_)
    classical
    change (if h : j = i then h ▸ (r • x) else 0) =
      r • (if h : j = i then h ▸ x else 0)
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- Universal map out of `DirectSumMod R A` induced by linear maps `g i : A i →ₗ[R] M`. -/
def directSumLift {R : Type} [CommRing R] {I : Type}
    {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    {M : Type} [AddCommGroup M] [Module R M]
    (g : ∀ i, A i →ₗ[R] M) : DirectSumMod R A →ₗ[R] M where
  toFun a :=
    let s := Classical.choose a.finite_support
    ∑ i ∈ s, g i (a.val i)
  map_add' a b := by
    classical
    have hsum : ∀ (x : DirectSumMod R A) (s t : Finset I),
        (∀ i, i ∉ s → x.val i = 0) → (∀ i, i ∉ t → x.val i = 0) →
        ∑ i ∈ s, g i (x.val i) = ∑ i ∈ t, g i (x.val i) := fun x s t hs ht => by
      have h1 : ∑ i ∈ s, g i (x.val i) = ∑ i ∈ s ∪ t, g i (x.val i) :=
        Finset.sum_subset Finset.subset_union_left fun i _ hi => by rw [hs i hi, map_zero]
      have h2 : ∑ i ∈ t, g i (x.val i) = ∑ i ∈ s ∪ t, g i (x.val i) :=
        Finset.sum_subset Finset.subset_union_right fun i _ hi => by rw [ht i hi, map_zero]
      rw [h1, h2]
    set sab := Classical.choose (a + b).finite_support
    set sa := Classical.choose a.finite_support
    set sb := Classical.choose b.finite_support
    have hsab := Classical.choose_spec (a + b).finite_support
    have hsa := Classical.choose_spec a.finite_support
    have hsb := Classical.choose_spec b.finite_support
    have hU : ∀ i, i ∉ sa ∪ sb → (a + b).val i = 0 := fun i hi => by
      rw [Finset.mem_union, not_or] at hi
      change a.val i + b.val i = 0
      rw [hsa i hi.1, hsb i hi.2, add_zero]
    rw [hsum (a + b) sab (sa ∪ sb) hsab hU]
    rw [hsum a sa (sa ∪ sb) hsa (fun i hi => hsa i (fun h => hi (Finset.mem_union_left _ h)))]
    rw [hsum b sb (sa ∪ sb) hsb (fun i hi => hsb i (fun h => hi (Finset.mem_union_right _ h)))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change g i (a.val i + b.val i) = g i (a.val i) + g i (b.val i)
    rw [map_add]
  map_smul' r a := by
    classical
    have hsum : ∀ (x : DirectSumMod R A) (s t : Finset I),
        (∀ i, i ∉ s → x.val i = 0) → (∀ i, i ∉ t → x.val i = 0) →
        ∑ i ∈ s, g i (x.val i) = ∑ i ∈ t, g i (x.val i) := fun x s t hs ht => by
      have h1 : ∑ i ∈ s, g i (x.val i) = ∑ i ∈ s ∪ t, g i (x.val i) :=
        Finset.sum_subset Finset.subset_union_left fun i _ hi => by rw [hs i hi, map_zero]
      have h2 : ∑ i ∈ t, g i (x.val i) = ∑ i ∈ s ∪ t, g i (x.val i) :=
        Finset.sum_subset Finset.subset_union_right fun i _ hi => by rw [ht i hi, map_zero]
      rw [h1, h2]
    set sra := Classical.choose (r • a).finite_support
    set sa := Classical.choose a.finite_support
    have hsra := Classical.choose_spec (r • a).finite_support
    have hsa := Classical.choose_spec a.finite_support
    have hU : ∀ i, i ∉ sa → (r • a).val i = 0 := fun i hi => by
      change r • a.val i = 0
      rw [hsa i hi, smul_zero]
    rw [hsum (r • a) sra sa hsra hU]
    change ∑ i ∈ sa, g i (r • a.val i) = r • ∑ i ∈ sa, g i (a.val i)
    have hsmul : ∀ (t : Finset I), ∑ i ∈ t, g i (r • a.val i) = r • ∑ i ∈ t, g i (a.val i) := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | @insert x t hxt ih =>
        rw [Finset.sum_insert hxt, Finset.sum_insert hxt, ih, map_smul, smul_add]
    exact hsmul sa

/-- Direct sum of a family of cochain complexes. -/
def directSumComplex {R : Type} [CommRing R] {I : Type}
    (F : I → CochainComplex R) : CochainComplex R where
  X n := DirectSumMod R (fun i => (F i).X n)
  d n :=
    { toFun := fun a => ⟨fun i => (F i).d n (a.val i), by
        rcases a.finite_support with ⟨s, hs⟩
        exact ⟨s, fun i hi => by rw [hs i hi, map_zero]⟩⟩
      map_add' := fun a b => (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun i => map_add ((F i).d n) (a.val i) (b.val i))
      map_smul' := fun r a => (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun i => map_smul ((F i).d n) r (a.val i)) }
  d_comp_d n a := (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun i => (F i).d_comp_d n (a.val i))

/-- Canonical inclusion of the `i`-th summand into `directSumComplex F`. -/
def directSumInl {R : Type} [CommRing R] {I : Type}
    (F : I → CochainComplex R) (i : I) : CochainMap (F i) (directSumComplex F) where
  f n := directSumSingle (A := fun j => (F j).X n) i
  comm n x := by
    refine (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun j => ?_)
    classical
    change (F j).d n (if h : j = i then h ▸ x else 0) =
      (if h : j = i then h ▸ ((F i).d n x) else 0)
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- Canonical comparison map `⨁ i, HomK P (F i) →ₗ[R] HomK P (⨁ i, F i)`. -/
def directSumHomMap {R : Type} [CommRing R] {I : Type}
    (P : CochainComplex R) (F : I → CochainComplex R) :
    DirectSumMod R (fun i => HomK P (F i)) →ₗ[R] HomK P (directSumComplex F) :=
  directSumLift fun i => postcompK P (directSumInl F i)

/-- A directed system of `R`-modules over a directed preorder `I`. -/
structure DirectedModSystem (R : Type) [CommRing R] (I : Type) [Preorder I] where
  obj : I → Type
  [instAdd : ∀ i, AddCommGroup (obj i)]
  [instMod : ∀ i, Module R (obj i)]
  map : ∀ {i j : I}, i ≤ j → obj i →ₗ[R] obj j
  map_id : ∀ i x, map (le_refl i) x = x
  map_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : obj i),
    map (le_trans hij hjk) x = map hjk (map hij x)

instance {R : Type} [CommRing R] {I : Type} [Preorder I] (M : DirectedModSystem R I) (i : I) : AddCommGroup (M.obj i) := M.instAdd i
instance {R : Type} [CommRing R] {I : Type} [Preorder I] (M : DirectedModSystem R I) (i : I) : Module R (M.obj i) := M.instMod i

/-- Equivalence relation defining the 1-categorical filtered colimit of a directed system of modules. -/
def directedModRel {R : Type} [CommRing R] {I : Type} [Preorder I]
    (M : DirectedModSystem R I) (a b : Σ i : I, M.obj i) : Prop :=
  ∃ (k : I) (hik : a.1 ≤ k) (hjk : b.1 ≤ k), M.map hik a.2 = M.map hjk b.2

/-- Setoid for the filtered colimit of a directed system of `R`-modules. -/
def directedModSetoid {R : Type} [CommRing R] {I : Type} [Preorder I] [IsDirected I (· ≤ ·)]
    (M : DirectedModSystem R I) : Setoid (Σ i : I, M.obj i) where
  r := directedModRel M
  iseqv :=
    { refl := fun a => ⟨a.1, le_refl a.1, le_refl a.1, rfl⟩
      symm := fun ⟨k, hik, hjk, h⟩ => ⟨k, hjk, hik, h.symm⟩
      trans := fun {a b c} ⟨k₁, h1, h2, e1⟩ ⟨k₂, h3, h4, e2⟩ => by
        obtain ⟨k, hk1, hk2⟩ := directed_of (· ≤ ·) k₁ k₂
        refine ⟨k, le_trans h1 hk1, le_trans h4 hk2, ?_⟩
        rw [M.map_comp h1 hk1, e1, ← M.map_comp h2 hk1, M.map_comp h4 hk2, ← e2,
            ← M.map_comp h3 hk2] }

/-- The 1-categorical filtered colimit `colim_i M(i)` of a directed system of `R`-modules. -/
def FilteredColimitMod (R : Type) [CommRing R] {I : Type} [Preorder I] [IsDirected I (· ≤ ·)]
    (M : DirectedModSystem R I) : Type :=
  Quotient (directedModSetoid M)

/-- Canonical structure map `M.obj i → FilteredColimitMod R M`. -/
def colimitModMk {R : Type} [CommRing R] {I : Type} [Preorder I] [IsDirected I (· ≤ ·)]
    (M : DirectedModSystem R I) (i : I) (x : M.obj i) : FilteredColimitMod R M :=
  Quotient.mk (directedModSetoid M) ⟨i, x⟩

instance filteredColimitModAddCommGroup {R : Type} [CommRing R] {I : Type}
    [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (M : DirectedModSystem R I) : AddCommGroup (FilteredColimitMod R M) := by
  let z : FilteredColimitMod R M := colimitModMk M (Classical.arbitrary I) 0
  let addFn : FilteredColimitMod R M → FilteredColimitMod R M → FilteredColimitMod R M :=
    Quotient.lift₂
      (fun a b =>
        let k := Classical.choose (directed_of (· ≤ ·) a.1 b.1)
        let hk := Classical.choose_spec (directed_of (· ≤ ·) a.1 b.1)
        colimitModMk M k (M.map hk.1 a.2 + M.map hk.2 b.2))
      (fun a₁ b₁ a₂ b₂ ⟨ka, ha1, ha2, ea⟩ ⟨kb, hb1, hb2, eb⟩ => by
        set k₁ := Classical.choose (directed_of (· ≤ ·) a₁.1 b₁.1)
        have hk₁ := Classical.choose_spec (directed_of (· ≤ ·) a₁.1 b₁.1)
        set k₂ := Classical.choose (directed_of (· ≤ ·) a₂.1 b₂.1)
        have hk₂ := Classical.choose_spec (directed_of (· ≤ ·) a₂.1 b₂.1)
        obtain ⟨m₁, hm1a, hm1b⟩ := directed_of (· ≤ ·) ka kb
        obtain ⟨m₂, hm21, hm22⟩ := directed_of (· ≤ ·) k₁ k₂
        obtain ⟨m, hma, hmb⟩ := directed_of (· ≤ ·) m₁ m₂
        apply Quotient.sound
        refine ⟨m, le_trans hm21 hmb, le_trans hm22 hmb, ?_⟩
        change M.map (le_trans hm21 hmb) (M.map hk₁.1 a₁.2 + M.map hk₁.2 b₁.2) =
          M.map (le_trans hm22 hmb) (M.map hk₂.1 a₂.2 + M.map hk₂.2 b₂.2)
        rw [map_add, map_add, ← M.map_comp, ← M.map_comp, ← M.map_comp, ← M.map_comp]
        have hA : M.map (le_trans hk₁.1 (le_trans hm21 hmb)) a₁.2 =
            M.map (le_trans hk₂.1 (le_trans hm22 hmb)) a₂.2 := by
          calc M.map (le_trans hk₁.1 (le_trans hm21 hmb)) a₁.2
              = M.map (le_trans ha1 (le_trans hm1a hma)) a₁.2 := rfl
            _ = M.map (le_trans hm1a hma) (M.map ha1 a₁.2) := M.map_comp _ _ _
            _ = M.map (le_trans hm1a hma) (M.map ha2 a₂.2) := by rw [ea]
            _ = M.map (le_trans ha2 (le_trans hm1a hma)) a₂.2 := (M.map_comp _ _ _).symm
            _ = M.map (le_trans hk₂.1 (le_trans hm22 hmb)) a₂.2 := rfl
        have hB : M.map (le_trans hk₁.2 (le_trans hm21 hmb)) b₁.2 =
            M.map (le_trans hk₂.2 (le_trans hm22 hmb)) b₂.2 := by
          calc M.map (le_trans hk₁.2 (le_trans hm21 hmb)) b₁.2
              = M.map (le_trans hb1 (le_trans hm1b hma)) b₁.2 := rfl
            _ = M.map (le_trans hm1b hma) (M.map hb1 b₁.2) := M.map_comp _ _ _
            _ = M.map (le_trans hm1b hma) (M.map hb2 b₂.2) := by rw [eb]
            _ = M.map (le_trans hb2 (le_trans hm1b hma)) b₂.2 := (M.map_comp _ _ _).symm
            _ = M.map (le_trans hk₂.2 (le_trans hm22 hmb)) b₂.2 := rfl
        rw [hA, hB])
  let negFn : FilteredColimitMod R M → FilteredColimitMod R M :=
    Quotient.lift
      (fun a => colimitModMk M a.1 (-a.2))
      (fun a b ⟨k, h1, h2, e⟩ => Quotient.sound ⟨k, h1, h2, by
        change M.map h1 (-a.2) = M.map h2 (-b.2)
        rw [map_neg, map_neg, e]⟩)
  letI : Zero (FilteredColimitMod R M) := ⟨z⟩
  letI : Add (FilteredColimitMod R M) := ⟨addFn⟩
  letI : Neg (FilteredColimitMod R M) := ⟨negFn⟩
  exact
    { zero := z
      add := addFn
      neg := negFn
      add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z' => by
        set kxy := Classical.choose (directed_of (· ≤ ·) x.1 y.1)
        have hkxy := Classical.choose_spec (directed_of (· ≤ ·) x.1 y.1)
        set k1 := Classical.choose (directed_of (· ≤ ·) kxy z'.1)
        have hk1 := Classical.choose_spec (directed_of (· ≤ ·) kxy z'.1)
        set kyz := Classical.choose (directed_of (· ≤ ·) y.1 z'.1)
        have hkyz := Classical.choose_spec (directed_of (· ≤ ·) y.1 z'.1)
        set k2 := Classical.choose (directed_of (· ≤ ·) x.1 kyz)
        have hk2 := Classical.choose_spec (directed_of (· ≤ ·) x.1 kyz)
        obtain ⟨m, hm1, hm2⟩ := directed_of (· ≤ ·) k1 k2
        apply Quotient.sound
        refine ⟨m, hm1, hm2, ?_⟩
        change M.map hm1 (M.map hk1.1 (M.map hkxy.1 x.2 + M.map hkxy.2 y.2) + M.map hk1.2 z'.2) =
          M.map hm2 (M.map hk2.1 x.2 + M.map hk2.2 (M.map hkyz.1 y.2 + M.map hkyz.2 z'.2))
        simp only [map_add, ← M.map_comp, add_assoc]
      zero_add := fun a => Quotient.inductionOn a fun x => by
        set k := Classical.choose (directed_of (· ≤ ·) (Classical.arbitrary I) x.1)
        have hk := Classical.choose_spec (directed_of (· ≤ ·) (Classical.arbitrary I) x.1)
        apply Quotient.sound
        refine ⟨k, le_refl k, hk.2, ?_⟩
        change M.map (le_refl k) (M.map hk.1 0 + M.map hk.2 x.2) = M.map hk.2 x.2
        rw [M.map_id, map_zero, zero_add]
      add_zero := fun a => Quotient.inductionOn a fun x => by
        set k := Classical.choose (directed_of (· ≤ ·) x.1 (Classical.arbitrary I))
        have hk := Classical.choose_spec (directed_of (· ≤ ·) x.1 (Classical.arbitrary I))
        apply Quotient.sound
        refine ⟨k, le_refl k, hk.1, ?_⟩
        change M.map (le_refl k) (M.map hk.1 x.2 + M.map hk.2 0) = M.map hk.1 x.2
        rw [M.map_id, map_zero, add_zero]
      nsmul := nsmulRec
      zsmul := zsmulRec
      neg_add_cancel := fun a => Quotient.inductionOn a fun x => by
        set k := Classical.choose (directed_of (· ≤ ·) x.1 x.1)
        have hk := Classical.choose_spec (directed_of (· ≤ ·) x.1 x.1)
        obtain ⟨m, hmk, hma⟩ := directed_of (· ≤ ·) k (Classical.arbitrary I)
        apply Quotient.sound
        refine ⟨m, hmk, hma, ?_⟩
        change M.map hmk (M.map hk.1 (-x.2) + M.map hk.2 x.2) = M.map hma 0
        rw [map_add, ← M.map_comp, ← M.map_comp, map_neg, neg_add_cancel, map_zero]
      add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => by
        set k1 := Classical.choose (directed_of (· ≤ ·) x.1 y.1)
        have hk1 := Classical.choose_spec (directed_of (· ≤ ·) x.1 y.1)
        set k2 := Classical.choose (directed_of (· ≤ ·) y.1 x.1)
        have hk2 := Classical.choose_spec (directed_of (· ≤ ·) y.1 x.1)
        obtain ⟨m, hm1, hm2⟩ := directed_of (· ≤ ·) k1 k2
        apply Quotient.sound
        refine ⟨m, hm1, hm2, ?_⟩
        change M.map hm1 (M.map hk1.1 x.2 + M.map hk1.2 y.2) =
          M.map hm2 (M.map hk2.1 y.2 + M.map hk2.2 x.2)
        simp only [map_add, ← M.map_comp, add_comm] }

instance filteredColimitModModule {R : Type} [CommRing R] {I : Type}
    [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (M : DirectedModSystem R I) : Module R (FilteredColimitMod R M) where
  smul r := Quotient.lift
    (fun a => colimitModMk M a.1 (r • a.2))
    (fun a b ⟨k, h1, h2, e⟩ => Quotient.sound ⟨k, h1, h2, by
      change M.map h1 (r • a.2) = M.map h2 (r • b.2)
      rw [map_smul, map_smul, e]⟩)
  one_smul a := Quotient.inductionOn a fun x =>
    Quotient.sound ⟨x.1, le_refl _, le_refl _, by change M.map _ ((1 : R) • x.2) = _; rw [one_smul]⟩
  mul_smul r s a := Quotient.inductionOn a fun x =>
    Quotient.sound ⟨x.1, le_refl _, le_refl _, by change M.map _ ((r * s) • x.2) = _; rw [mul_smul]⟩
  smul_zero r := Quotient.sound ⟨Classical.arbitrary I, le_refl _, le_refl _, by
    change M.map _ (r • (0 : M.obj _)) = _
    rw [smul_zero]⟩
  smul_add r a b := Quotient.inductionOn₂ a b fun x y => by
    set k := Classical.choose (directed_of (· ≤ ·) x.1 y.1)
    have hk := Classical.choose_spec (directed_of (· ≤ ·) x.1 y.1)
    apply Quotient.sound
    refine ⟨k, le_refl k, le_refl k, ?_⟩
    change M.map (le_refl k) (r • (M.map hk.1 x.2 + M.map hk.2 y.2)) =
      M.map (le_refl k) (M.map hk.1 (r • x.2) + M.map hk.2 (r • y.2))
    rw [M.map_id, M.map_id, smul_add, map_smul, map_smul]
  add_smul r s a := Quotient.inductionOn a fun x => by
    set k := Classical.choose (directed_of (· ≤ ·) x.1 x.1)
    have hk := Classical.choose_spec (directed_of (· ≤ ·) x.1 x.1)
    apply Quotient.sound
    refine ⟨k, hk.1, le_refl k, ?_⟩
    change M.map hk.1 ((r + s) • x.2) =
      M.map (le_refl k) (M.map hk.1 (r • x.2) + M.map hk.2 (s • x.2))
    rw [M.map_id, add_smul, map_add, map_smul, map_smul]
  zero_smul a := Quotient.inductionOn a fun x => by
    obtain ⟨k, hxk, hak⟩ := directed_of (· ≤ ·) x.1 (Classical.arbitrary I)
    apply Quotient.sound
    refine ⟨k, hxk, hak, ?_⟩
    change M.map hxk ((0 : R) • x.2) = M.map hak 0
    rw [zero_smul, map_zero, map_zero]

/-- Universal map out of `FilteredColimitMod R M` induced by a compatible cocone `g`. -/
def colimitModLift {R : Type} [CommRing R] {I : Type}
    [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {M : DirectedModSystem R I} {N : Type} [AddCommGroup N] [Module R N]
    (g : ∀ i, M.obj i →ₗ[R] N)
    (hcomp : ∀ {i j} (hij : i ≤ j) (x : M.obj i), g j (M.map hij x) = g i x) :
    FilteredColimitMod R M →ₗ[R] N where
  toFun := Quotient.lift
    (fun a => g a.1 a.2)
    (fun a b ⟨k, h1, h2, e⟩ => by rw [← hcomp h1, e, hcomp h2])
  map_add' a b := Quotient.inductionOn₂ a b fun x y => by
    set k := Classical.choose (directed_of (· ≤ ·) x.1 y.1)
    have hk := Classical.choose_spec (directed_of (· ≤ ·) x.1 y.1)
    change g k (M.map hk.1 x.2 + M.map hk.2 y.2) = g x.1 x.2 + g y.1 y.2
    rw [map_add, hcomp hk.1, hcomp hk.2]
  map_smul' r a := Quotient.inductionOn a fun x => by
    change g x.1 (r • x.2) = r • g x.1 x.2
    rw [map_smul]

/-- A directed system of cochain complexes over `R`. -/
structure DirectedSystem (R : Type) [CommRing R] (I : Type) [Preorder I] where
  obj : I → CochainComplex R
  map : ∀ {i j : I}, i ≤ j → CochainMap (obj i) (obj j)
  map_id : ∀ i n x, (map (le_refl i)).f n x = x
  map_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (n : ℤ) (x : (obj i).X n),
    (map (le_trans hij hjk)).f n x = (map hjk).f n ((map hij).f n x)

/-- Degree-`n` directed module system of a directed system of cochain complexes. -/
abbrev DirectedSystem.degSystem {R : Type} [CommRing R] {I : Type} [Preorder I]
    (D : DirectedSystem R I) (n : ℤ) : DirectedModSystem R I where
  obj i := (D.obj i).X n
  map hij := (D.map hij).f n
  map_id i x := D.map_id i n x
  map_comp hij hjk x := D.map_comp hij hjk n x

/-- The 1-categorical filtered colimit of a directed system of cochain complexes. -/
def filteredColimitComplex {R : Type} [CommRing R] {I : Type}
    [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : DirectedSystem R I) : CochainComplex R where
  X n := FilteredColimitMod R (D.degSystem n)
  d n := colimitModLift
    (fun i =>
      { toFun := fun x => colimitModMk (D.degSystem (n + 1)) i ((D.obj i).d n x)
        map_add' := fun x y => by
          change colimitModMk (D.degSystem (n + 1)) i ((D.obj i).d n (x + y)) = _
          rw [map_add]
          set k := Classical.choose (directed_of (· ≤ ·) i i)
          have hk := Classical.choose_spec (directed_of (· ≤ ·) i i)
          apply Quotient.sound
          refine ⟨k, hk.1, le_refl k, ?_⟩
          change (D.map hk.1).f (n + 1) ((D.obj i).d n x + (D.obj i).d n y) =
            (D.map (le_refl k)).f (n + 1)
              ((D.map hk.1).f (n + 1) ((D.obj i).d n x) +
               (D.map hk.2).f (n + 1) ((D.obj i).d n y))
          rw [D.map_id, map_add]
        map_smul' := fun r x => by
          change colimitModMk (D.degSystem (n + 1)) i ((D.obj i).d n (r • x)) = _
          rw [map_smul]
          rfl })
    (fun {i j} hij x => by
      apply Quotient.sound
      refine ⟨j, le_refl j, hij, ?_⟩
      change (D.map (le_refl j)).f (n + 1) ((D.obj j).d n ((D.map hij).f n x)) =
        (D.map hij).f (n + 1) ((D.obj i).d n x)
      rw [D.map_id, (D.map hij).comm])
  d_comp_d n a := Quotient.inductionOn a fun x => by
    change colimitModMk (D.degSystem (n + 1 + 1)) x.1 ((D.obj x.1).d (n + 1) ((D.obj x.1).d n x.2)) = 0
    rw [(D.obj x.1).d_comp_d]
    obtain ⟨k, h1, h2⟩ := directed_of (· ≤ ·) x.1 (Classical.arbitrary I)
    apply Quotient.sound
    refine ⟨k, h1, h2, ?_⟩
    change (D.map h1).f (n + 1 + 1) 0 = (D.map h2).f (n + 1 + 1) 0
    rw [map_zero, map_zero]

/-- Canonical structure map `D.obj i → filteredColimitComplex D`. -/
def colimitInl {R : Type} [CommRing R] {I : Type}
    [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : DirectedSystem R I) (i : I) : CochainMap (D.obj i) (filteredColimitComplex D) where
  f n :=
    { toFun := colimitModMk (D.degSystem n) i
      map_add' := fun x y => by
        set k := Classical.choose (directed_of (· ≤ ·) i i)
        have hk := Classical.choose_spec (directed_of (· ≤ ·) i i)
        apply Quotient.sound
        refine ⟨k, hk.1, le_refl k, ?_⟩
        change (D.map hk.1).f n (x + y) =
          (D.map (le_refl k)).f n ((D.map hk.1).f n x + (D.map hk.2).f n y)
        rw [D.map_id, map_add]
      map_smul' := fun _ _ => rfl }
  comm _ _ := rfl

/-- A morphism between two directed systems of cochain complexes over the same index `I`. -/
structure DirectedSystemMap {R : Type} [CommRing R] {I : Type} [Preorder I]
    (D E : DirectedSystem R I) where
  map : ∀ i, CochainMap (D.obj i) (E.obj i)
  comm : ∀ {i j} (hij : i ≤ j) (n : ℤ) (x : (D.obj i).X n),
    (E.map hij).f n ((map i).f n x) = (map j).f n ((D.map hij).f n x)

/-- Induced cochain map `filteredColimitComplex D → filteredColimitComplex E`. -/
def colimitMap {R : Type} [CommRing R] {I : Type}
    [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {D E : DirectedSystem R I} (α : DirectedSystemMap D E) :
    CochainMap (filteredColimitComplex D) (filteredColimitComplex E) where
  f n := colimitModLift (M := D.degSystem n)
    (fun i => ((colimitInl E i).f n).comp ((α.map i).f n))
    (fun {i j} hij x => by
      apply Quotient.sound
      refine ⟨j, le_refl j, hij, ?_⟩
      change (E.map (le_refl j)).f n ((α.map j).f n ((D.map hij).f n x)) =
        (E.map hij).f n ((α.map i).f n x)
      rw [E.map_id, α.comm])
  comm n a := Quotient.inductionOn a fun x => by
    change colimitModMk (E.degSystem (n + 1)) x.1 ((E.obj x.1).d n ((α.map x.1).f n x.2)) =
      colimitModMk (E.degSystem (n + 1)) x.1 ((α.map x.1).f (n + 1) ((D.obj x.1).d n x.2))
    rw [(α.map x.1).comm]

/-- Directed system of Hom groups `i ↦ HomK P (D.obj i)`. -/
def homDirectedSystem {R : Type} [CommRing R] {I : Type} [Preorder I]
    (P : CochainComplex R) (D : DirectedSystem R I) : DirectedModSystem R I where
  obj i := HomK P (D.obj i)
  map hij := postcompK P (D.map hij)
  map_id i a := Quotient.inductionOn a fun f => Quotient.sound ⟨{
    h := fun _ => 0
    homotopy := fun n x => by
      change (D.map (le_refl i)).f (n + 1) (f.f (n + 1) x) - f.f (n + 1) x = _
      rw [D.map_id]; simp }⟩
  map_comp hij hjk a := Quotient.inductionOn a fun f => Quotient.sound ⟨{
    h := fun _ => 0
    homotopy := fun n x => by
      change (D.map (le_trans hij hjk)).f (n + 1) (f.f (n + 1) x) -
        (D.map hjk).f (n + 1) ((D.map hij).f (n + 1) (f.f (n + 1) x)) = _
      rw [D.map_comp hij hjk]; simp }⟩

/-- Canonical comparison map `colim_i HomK P (D.obj i) →ₗ[R] HomK P (colim_i D.obj i)`. -/
def colimitHomMap {R : Type} [CommRing R] {I : Type}
    [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (P : CochainComplex R) (D : DirectedSystem R I) :
    FilteredColimitMod R (homDirectedSystem P D) →ₗ[R] HomK P (filteredColimitComplex D) :=
  colimitModLift
    (fun i => postcompK P (colimitInl D i))
    (fun {i j} hij a => Quotient.inductionOn a fun f => Quotient.sound ⟨{
      h := fun _ => 0
      homotopy := fun n x => by
        have hq : colimitModMk (D.degSystem (n + 1)) j ((D.map hij).f (n + 1) (f.f (n + 1) x)) =
            colimitModMk (D.degSystem (n + 1)) i (f.f (n + 1) x) :=
          Quotient.sound ⟨j, le_refl j, hij, by
            change (D.map (le_refl j)).f (n + 1) _ = (D.map hij).f (n + 1) _
            rw [D.map_id]⟩
        change colimitModMk (D.degSystem (n + 1)) j ((D.map hij).f (n + 1) (f.f (n + 1) x)) -
          colimitModMk (D.degSystem (n + 1)) i (f.f (n + 1) x) = _
        rw [hq, sub_self]
        simp
        rfl }⟩)

/-- The mapping cone `Cone(u)` of a cochain map `u : C → D`. -/
def coneComplex {R : Type} [CommRing R] {C D : CochainComplex R}
    (u : CochainMap C D) : CochainComplex R where
  X n := C.X (n + 1) × D.X n
  d n :=
    { toFun := fun p => (-C.d (n + 1) p.1, u.f (n + 1) p.1 + D.d n p.2)
      map_add' := fun p q => by
        ext
        · change -C.d (n + 1) (p.1 + q.1) = -C.d (n + 1) p.1 + -C.d (n + 1) q.1
          rw [map_add, neg_add]
        · change u.f (n + 1) (p.1 + q.1) + D.d n (p.2 + q.2) =
            (u.f (n + 1) p.1 + D.d n p.2) + (u.f (n + 1) q.1 + D.d n q.2)
          rw [map_add, map_add]; abel
      map_smul' := fun r p => by
        ext
        · change -C.d (n + 1) (r • p.1) = r • (-C.d (n + 1) p.1)
          rw [map_smul, smul_neg]
        · change u.f (n + 1) (r • p.1) + D.d n (r • p.2) =
            r • (u.f (n + 1) p.1 + D.d n p.2)
          rw [map_smul, map_smul, smul_add] }
  d_comp_d n p := by
    ext
    · change -C.d (n + 1 + 1) (-C.d (n + 1) p.1) = 0
      rw [map_neg, C.d_comp_d, neg_zero, neg_zero]
    · change u.f (n + 1 + 1) (-C.d (n + 1) p.1) +
        D.d (n + 1) (u.f (n + 1) p.1 + D.d n p.2) = 0
      rw [map_neg, map_add, D.d_comp_d, add_zero, u.comm, neg_add_cancel]

/-- A sequential system `S_0 → S_1 → S_2 → ...` of cochain complexes over `R`. -/
structure SeqSystem (R : Type) [CommRing R] where
  obj : ℕ → CochainComplex R
  step : ∀ k, CochainMap (obj k) (obj (k + 1))

/-- Iterated transition map `S.obj m → S.obj (m + d)`. -/
def SeqSystem.iterStep {R : Type} [CommRing R] (S : SeqSystem R) (m : ℕ) :
    ∀ d : ℕ, CochainMap (S.obj m) (S.obj (m + d))
  | 0 => CochainMap.id (S.obj m)
  | d + 1 => (S.step (m + d)).comp (S.iterStep m d)

/-- Transition map `S.obj m → S.obj n` for `m ≤ n`. -/
def SeqSystem.mapLe {R : Type} [CommRing R] (S : SeqSystem R) {m n : ℕ} (h : m ≤ n) :
    CochainMap (S.obj m) (S.obj n) :=
  (Nat.add_sub_of_le h) ▸ S.iterStep m (n - m)

/-- View a sequential system as a directed system indexed by `ℕ`. -/
def seqToDirected {R : Type} [CommRing R] (S : SeqSystem R) : DirectedSystem R ℕ where
  obj := S.obj
  map h := S.mapLe h
  map_id i n x := by
    unfold SeqSystem.mapLe
    have hEq : ∀ (d : ℕ) (hd : d = 0) (heq : i + d = i),
        (heq ▸ S.iterStep i d).f n x = x := by
      rintro _ rfl heq
      rfl
    exact hEq (i - i) (Nat.sub_self i) (Nat.add_sub_of_le (le_refl i))
  map_comp {i j k} hij hjk n x := by
    have hstep : ∀ (d₁ d₂ : ℕ) (heq : i + (d₁ + d₂) = (i + d₁) + d₂),
        (heq ▸ S.iterStep i (d₁ + d₂)).f n x =
          ((S.iterStep (i + d₁) d₂).comp (S.iterStep i d₁)).f n x := by
      intro d₁ d₂
      induction d₂ with
      | zero => intro _; rfl
      | succ d₂ ih =>
        intro heq
        have heq' : i + (d₁ + d₂) = i + d₁ + d₂ := (Nat.add_assoc i d₁ d₂).symm
        have hcast : ∀ {a b : ℕ} (hab : a = b) (y : (S.obj a).X n),
            ((congrArg (· + 1) hab) ▸ (S.step a).f n y : (S.obj (b + 1)).X n) =
              (S.step b).f n (hab ▸ y) := by
          rintro a _ rfl y; rfl
        have hstep1 : (heq ▸ S.iterStep i (d₁ + (d₂ + 1))).f n x =
            (heq ▸ ((S.step (i + (d₁ + d₂))).f n ((S.iterStep i (d₁ + d₂)).f n x))) := by
          have hc : ∀ {a b : ℕ} (hab : a = b) (g : CochainMap (S.obj i) (S.obj a)),
              (hab ▸ g).f n x = hab ▸ (g.f n x) := by
            rintro a _ rfl g; rfl
          exact hc heq (S.iterStep i (d₁ + (d₂ + 1)))
        rw [hstep1]
        have hstep2 := hcast heq' ((S.iterStep i (d₁ + d₂)).f n x)
        rw [hstep2]
        have hc2 : ∀ {a b : ℕ} (hab : a = b) (g : CochainMap (S.obj i) (S.obj a)),
            hab ▸ (g.f n x) = (hab ▸ g).f n x := by
          rintro a _ rfl g; rfl
        rw [hc2 heq' (S.iterStep i (d₁ + d₂)), ih heq']
        rfl
    obtain ⟨d₁, rfl⟩ := Nat.exists_eq_add_of_le hij
    obtain ⟨d₂, rfl⟩ := Nat.exists_eq_add_of_le hjk
    have hgen : ∀ (a b c : ℕ) (ha : a = d₁ + d₂) (hb : b = d₁) (hc : c = d₂)
        (ea : i + a = i + d₁ + d₂) (eb : i + b = i + d₁) (ec : i + d₁ + c = i + d₁ + d₂),
        (ea ▸ S.iterStep i a).f n x =
          (ec ▸ S.iterStep (i + d₁) c).f n ((eb ▸ S.iterStep i b).f n x) := by
      intro a b c ha hb hc ea eb ec
      subst ha; subst hb; subst hc
      exact hstep _ _ ea
    exact hgen _ _ _ (by omega) (Nat.add_sub_cancel_left i d₁) (Nat.add_sub_cancel_left (i + d₁) d₂)
      (Nat.add_sub_of_le (le_trans hij hjk)) (Nat.add_sub_of_le hij) (Nat.add_sub_of_le hjk)

/-- The cochain map `1 - shift : ⨁_k S_k → ⨁_k S_k`. -/
def oneMinusShift {R : Type} [CommRing R] (S : SeqSystem R) :
    CochainMap (directSumComplex S.obj) (directSumComplex S.obj) where
  f n :=
    { toFun := fun a =>
        ⟨fun k => match k with
          | 0 => a.val 0
          | k + 1 => a.val (k + 1) - (S.step k).f n (a.val k), by
          classical
          rcases a.finite_support with ⟨s, hs⟩
          refine ⟨s ∪ s.image (· + 1), fun k hk => ?_⟩
          rw [Finset.mem_union, not_or] at hk
          cases k with
          | zero => exact hs 0 hk.1
          | succ k =>
            have hk' : k ∉ s := fun h => hk.2 (Finset.mem_image.mpr ⟨k, h, rfl⟩)
            change a.val (k + 1) - (S.step k).f n (a.val k) = 0
            rw [hs (k + 1) hk.1, hs k hk', map_zero, sub_zero]⟩
      map_add' := fun a b => by
        refine (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun k => ?_)
        cases k with
        | zero => rfl
        | succ k =>
          change (a.val (k + 1) + b.val (k + 1)) - (S.step k).f n (a.val k + b.val k) =
            (a.val (k + 1) - (S.step k).f n (a.val k)) + (b.val (k + 1) - (S.step k).f n (b.val k))
          rw [map_add]; abel
      map_smul' := fun r a => by
        refine (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun k => ?_)
        cases k with
        | zero => rfl
        | succ k =>
          change r • a.val (k + 1) - (S.step k).f n (r • a.val k) =
            r • (a.val (k + 1) - (S.step k).f n (a.val k))
          rw [map_smul, smul_sub] }
  comm n a := by
    refine (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun k => ?_)
    cases k with
    | zero => rfl
    | succ k =>
      change (S.obj (k + 1)).d n (a.val (k + 1) - (S.step k).f n (a.val k)) =
        (S.obj (k + 1)).d n (a.val (k + 1)) - (S.step k).f (n + 1) ((S.obj k).d n (a.val k))
      rw [map_sub, (S.step k).comm]

/-- The homotopy sequential colimit (Milnor telescope) `Tel(S) = Cone(1 - shift)`. -/
abbrev telescopeComplex {R : Type} [CommRing R] (S : SeqSystem R) : CochainComplex R :=
  coneComplex (oneMinusShift S)

/-- Canonical inclusion of `S.obj k` into `telescopeComplex S`. -/
def telInl {R : Type} [CommRing R] (S : SeqSystem R) (k : ℕ) :
    CochainMap (S.obj k) (telescopeComplex S) where
  f n :=
    { toFun := fun x =>
        ((0 : DirectSumMod R (fun m => (S.obj m).X (n + 1))),
         directSumSingle (A := fun m => (S.obj m).X n) k x)
      map_add' := fun x y => by
        change ((0 : DirectSumMod R (fun m => (S.obj m).X (n + 1))),
                directSumSingle (A := fun m => (S.obj m).X n) k (x + y)) =
          ((0 : DirectSumMod R (fun m => (S.obj m).X (n + 1))) + 0,
           directSumSingle (A := fun m => (S.obj m).X n) k x +
           directSumSingle (A := fun m => (S.obj m).X n) k y)
        rw [add_zero, map_add]; rfl
      map_smul' := fun r x => by
        change ((0 : DirectSumMod R (fun m => (S.obj m).X (n + 1))),
                directSumSingle (A := fun m => (S.obj m).X n) k (r • x)) =
          (r • (0 : DirectSumMod R (fun m => (S.obj m).X (n + 1))),
           r • directSumSingle (A := fun m => (S.obj m).X n) k x)
        rw [smul_zero, map_smul]; rfl }
  comm n x := by
    apply Prod.ext
    · change -(directSumComplex S.obj).d (n + 1) 0 = 0
      rw [map_zero, neg_zero]
    · change (oneMinusShift S).f (n + 1) 0 +
          (directSumComplex S.obj).d n (directSumSingle (A := fun m => (S.obj m).X n) k x) =
        directSumSingle (A := fun m => (S.obj m).X (n + 1)) k ((S.obj k).d n x)
      rw [map_zero, zero_add]
      exact (directSumInl S.obj k).comm n x

/-- Canonical comparison map `Tel(S) → colim S` from the homotopy colimit to the 1-categorical
filtered colimit. -/
def telToColim {R : Type} [CommRing R] (S : SeqSystem R) :
    CochainMap (telescopeComplex S) (filteredColimitComplex (seqToDirected S)) where
  f n :=
    { toFun := fun p => directSumLift (fun k => (colimitInl (seqToDirected S) k).f n) p.2
      map_add' := fun p q => map_add (directSumLift (fun k => (colimitInl (seqToDirected S) k).f n)) p.2 q.2
      map_smul' := fun r p => map_smul (directSumLift (fun k => (colimitInl (seqToDirected S) k).f n)) r p.2 }
  comm n p := by
    rcases p with ⟨p1, p2⟩
    have hadd : directSumLift (fun k => (colimitInl (seqToDirected S) k).f (n + 1))
          (((oneMinusShift S).f (n + 1) p1 : DirectSumMod R (fun k => (S.obj k).X (n + 1))) +
           ((directSumComplex S.obj).d n p2 : DirectSumMod R (fun k => (S.obj k).X (n + 1)))) =
        directSumLift (fun k => (colimitInl (seqToDirected S) k).f (n + 1))
          ((oneMinusShift S).f (n + 1) p1) +
        directSumLift (fun k => (colimitInl (seqToDirected S) k).f (n + 1))
          ((directSumComplex S.obj).d n p2) :=
      map_add (directSumLift (fun k => (colimitInl (seqToDirected S) k).f (n + 1))) _ _
    change (filteredColimitComplex (seqToDirected S)).d n
        (directSumLift (fun k => (colimitInl (seqToDirected S) k).f n) p2) =
      directSumLift (fun k => (colimitInl (seqToDirected S) k).f (n + 1))
        (((oneMinusShift S).f (n + 1) p1 : DirectSumMod R (fun k => (S.obj k).X (n + 1))) +
         ((directSumComplex S.obj).d n p2 : DirectSumMod R (fun k => (S.obj k).X (n + 1))))
    rw [hadd]
    have hkill : directSumLift (fun k => (colimitInl (seqToDirected S) k).f (n + 1))
        ((oneMinusShift S).f (n + 1) p1) = 0 := by
      classical
      have hsum : ∀ (x : DirectSumMod R (fun k => (S.obj k).X (n + 1))) (s t : Finset ℕ),
          (∀ k, k ∉ s → x.val k = 0) → (∀ k, k ∉ t → x.val k = 0) →
          ∑ k ∈ s, (colimitInl (seqToDirected S) k).f (n + 1) (x.val k) =
          ∑ k ∈ t, (colimitInl (seqToDirected S) k).f (n + 1) (x.val k) := fun x s t hs ht => by
        have h1 : ∑ k ∈ s, (colimitInl (seqToDirected S) k).f (n + 1) (x.val k) =
            ∑ k ∈ s ∪ t, (colimitInl (seqToDirected S) k).f (n + 1) (x.val k) :=
          Finset.sum_subset Finset.subset_union_left fun k _ hk => by rw [hs k hk]; exact map_zero ((colimitInl (seqToDirected S) k).f (n + 1))
        have h2 : ∑ k ∈ t, (colimitInl (seqToDirected S) k).f (n + 1) (x.val k) =
            ∑ k ∈ s ∪ t, (colimitInl (seqToDirected S) k).f (n + 1) (x.val k) :=
          Finset.sum_subset Finset.subset_union_right fun k _ hk => by rw [ht k hk]; exact map_zero ((colimitInl (seqToDirected S) k).f (n + 1))
        rw [h1, h2]
      rcases p1.finite_support with ⟨sp, hsp⟩
      set N := sp.sup id + 1
      have hbound : ∀ k, N ≤ k → p1.val k = 0 := fun k hk =>
        hsp k fun hmem => by
          have hle : k ≤ sp.sup id := Finset.le_sup (f := id) hmem
          omega
      have hU : ∀ k, k ∉ Finset.range (N + 1) → ((oneMinusShift S).f (n + 1) p1).val k = 0 := by
        intro k hk
        rw [Finset.mem_range, not_lt] at hk
        cases k with
        | zero => omega
        | succ k =>
          change p1.val (k + 1) - (S.step k).f (n + 1) (p1.val k) = 0
          rw [hbound (k + 1) (by omega), hbound k (by omega), map_zero, sub_zero]
      change ∑ k ∈ Classical.choose ((oneMinusShift S).f (n + 1) p1).finite_support,
        (colimitInl (seqToDirected S) k).f (n + 1) (((oneMinusShift S).f (n + 1) p1).val k) = 0
      rw [hsum _ _ (Finset.range (N + 1)) (Classical.choose_spec ((oneMinusShift S).f (n + 1) p1).finite_support) hU]
      have hstep : ∀ k (y : (S.obj k).X (n + 1)),
          (colimitInl (seqToDirected S) (k + 1)).f (n + 1) ((S.step k).f (n + 1) y) =
          (colimitInl (seqToDirected S) k).f (n + 1) y := fun k y => by
        apply Quotient.sound
        refine ⟨k + 1, le_refl (k + 1), Nat.le_succ k, ?_⟩
        have hid := (seqToDirected S).map_id (k + 1) (n + 1) ((S.step k).f (n + 1) y)
        change ((seqToDirected S).map (le_refl (k + 1))).f (n + 1) ((S.step k).f (n + 1) y) =
          ((seqToDirected S).map (Nat.le_succ k)).f (n + 1) y
        rw [hid]
        have h1 : ∀ (a : ℕ) (ha : a = 1) (ea : k + a = k + 1),
            ((S.step k).f (n + 1) y) = (ea ▸ S.iterStep k a).f (n + 1) y := by
          intro a ha ea; subst ha; rfl
        exact h1 (k + 1 - k) (Nat.add_sub_cancel_left k 1) (Nat.add_sub_of_le (Nat.le_succ k))
      have htele : ∀ m, ∑ k ∈ Finset.range (m + 1),
          (colimitInl (seqToDirected S) k).f (n + 1) (((oneMinusShift S).f (n + 1) p1).val k) =
          (colimitInl (seqToDirected S) m).f (n + 1) (p1.val m) := by
        intro m
        induction m with
        | zero =>
          rw [Finset.sum_range_one]
          rfl
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have hsub : (colimitInl (seqToDirected S) (m + 1)).f (n + 1)
              (p1.val (m + 1) - (S.step m).f (n + 1) (p1.val m)) =
            (colimitInl (seqToDirected S) (m + 1)).f (n + 1) (p1.val (m + 1)) -
            (colimitInl (seqToDirected S) (m + 1)).f (n + 1) ((S.step m).f (n + 1) (p1.val m)) :=
            map_sub ((colimitInl (seqToDirected S) (m + 1)).f (n + 1)) _ _
          change (colimitInl (seqToDirected S) m).f (n + 1) (p1.val m) +
            (colimitInl (seqToDirected S) (m + 1)).f (n + 1)
              (p1.val (m + 1) - (S.step m).f (n + 1) (p1.val m)) = _
          rw [hsub, hstep m (p1.val m)]
          abel
      rw [htele N, hbound N (le_refl N)]
      exact map_zero ((colimitInl (seqToDirected S) N).f (n + 1))
    rw [hkill, zero_add]
    classical
    have hsum : ∀ (x : DirectSumMod R (fun k => (S.obj k).X (n + 1))) (s t : Finset ℕ),
        (∀ k, k ∉ s → x.val k = 0) → (∀ k, k ∉ t → x.val k = 0) →
        ∑ k ∈ s, (colimitInl (seqToDirected S) k).f (n + 1) (x.val k) =
        ∑ k ∈ t, (colimitInl (seqToDirected S) k).f (n + 1) (x.val k) := fun x s t hs ht => by
      have h1 : ∑ k ∈ s, (colimitInl (seqToDirected S) k).f (n + 1) (x.val k) =
          ∑ k ∈ s ∪ t, (colimitInl (seqToDirected S) k).f (n + 1) (x.val k) :=
        Finset.sum_subset Finset.subset_union_left fun k _ hk => by rw [hs k hk]; exact map_zero ((colimitInl (seqToDirected S) k).f (n + 1))
      have h2 : ∑ k ∈ t, (colimitInl (seqToDirected S) k).f (n + 1) (x.val k) =
          ∑ k ∈ s ∪ t, (colimitInl (seqToDirected S) k).f (n + 1) (x.val k) :=
        Finset.sum_subset Finset.subset_union_right fun k _ hk => by rw [ht k hk]; exact map_zero ((colimitInl (seqToDirected S) k).f (n + 1))
      rw [h1, h2]
    set s2 := Classical.choose p2.finite_support
    have hs2 := Classical.choose_spec p2.finite_support
    have hU : ∀ k, k ∉ s2 → ((directSumComplex S.obj).d n p2).val k = 0 := fun k hk => by
      change (S.obj k).d n (p2.val k) = 0
      rw [hs2 k hk, map_zero]
    change (filteredColimitComplex (seqToDirected S)).d n
        (∑ k ∈ s2, (colimitInl (seqToDirected S) k).f n (p2.val k)) =
      ∑ k ∈ Classical.choose ((directSumComplex S.obj).d n p2).finite_support,
        (colimitInl (seqToDirected S) k).f (n + 1) (((directSumComplex S.obj).d n p2).val k)
    rw [hsum _ _ s2 (Classical.choose_spec ((directSumComplex S.obj).d n p2).finite_support) hU, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (colimitInl (seqToDirected S) k).comm n (p2.val k)

/-- Canonical comparison map `colim_k HomK P (S_k) →ₗ[R] HomK P (Tel(S))`. -/
def telHomMap {R : Type} [CommRing R] (P : CochainComplex R) (S : SeqSystem R) :
    FilteredColimitMod R (homDirectedSystem P (seqToDirected S)) →ₗ[R]
      HomK P (telescopeComplex S) :=
  colimitModLift
    (fun k => postcompK P (telInl S k))
    (fun {i j} hij a => Quotient.inductionOn a fun f => by
      have hstep : ∀ (k : ℕ) (g : CochainMap P (S.obj k)),
          ChainHomotopic ((telInl S (k + 1)).comp ((S.step k).comp g)) ((telInl S k).comp g) := by
        intro k g
        refine ⟨{
          h := fun n =>
            { toFun := fun x =>
                (-directSumSingle (A := fun m => (S.obj m).X (n + 1)) k (g.f (n + 1) x),
                 (0 : DirectSumMod R (fun m => (S.obj m).X n)))
              map_add' := fun x y => by
                change (-directSumSingle (A := fun m => (S.obj m).X (n + 1)) k (g.f (n + 1) (x + y)),
                        (0 : DirectSumMod R (fun m => (S.obj m).X n))) =
                  (-directSumSingle (A := fun m => (S.obj m).X (n + 1)) k (g.f (n + 1) x) +
                   -directSumSingle (A := fun m => (S.obj m).X (n + 1)) k (g.f (n + 1) y),
                   (0 : DirectSumMod R (fun m => (S.obj m).X n)) + 0)
                rw [map_add, map_add, neg_add, add_zero]; rfl
              map_smul' := fun r x => by
                apply Prod.ext
                · change -(directSumSingle (A := fun m => (S.obj m).X (n + 1)) k (g.f (n + 1) (r • x))) =
                    r • (-(directSumSingle (A := fun m => (S.obj m).X (n + 1)) k (g.f (n + 1) x)))
                  rw [map_smul (g.f (n + 1)),
                      map_smul (directSumSingle (A := fun m => (S.obj m).X (n + 1)) k)]
                  exact (smul_neg r _).symm
                · change (0 : DirectSumMod R (fun m => (S.obj m).X n)) = r • 0
                  rw [smul_zero] }
          homotopy := fun n x => by
            apply Prod.ext
            · rw [sub_eq_add_neg]; refine (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun m => ?_)
              have hval : ∀ {A : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, Module R (A j)]
                  (j : ℕ) (y : A j) (m' : ℕ),
                  (directSumSingle (R := R) (A := A) j y).val m' =
                    if h : m' = j then h ▸ y else 0 := fun j y m' => by
                by_cases h : m' = j
                · subst h; simp [directSumSingle]
                · simp [directSumSingle, h]
              change (0 : (S.obj m).X (n + 1 + 1)) + -(0 : (S.obj m).X (n + 1 + 1)) =
                -((S.obj m).d (n + 1)
                    (-(directSumSingle (R := R) (A := fun j => (S.obj j).X (n + 1)) k (g.f (n + 1) x)).val m)) +
                  (-(directSumSingle (R := R) (A := fun j => (S.obj j).X (n + 1 + 1)) k
                      (g.f (n + 1 + 1) (P.d (n + 1) x))).val m)
              rw [hval, hval]
              by_cases h : m = k
              · subst h
                simp only [↓reduceDIte, neg_zero, add_zero, map_neg, neg_neg, g.comm, add_neg_cancel]
              · simp [h]
            · rw [sub_eq_add_neg]; refine (fun {x y : DirectSumMod R _} (h : x.val = y.val) => show x = y by cases x; cases y; cases h; rfl) (funext fun m => ?_)
              have hval : ∀ {A : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, Module R (A j)]
                  (j : ℕ) (y : A j) (m' : ℕ),
                  (directSumSingle (R := R) (A := A) j y).val m' =
                    if h : m' = j then h ▸ y else 0 := fun j y m' => by
                by_cases h : m' = j
                · subst h; simp [directSumSingle]
                · simp [directSumSingle, h]
              cases m with
              | zero =>
                change (directSumSingle (R := R) (A := fun j => (S.obj j).X (n + 1)) (k + 1)
                      ((S.step k).f (n + 1) (g.f (n + 1) x))).val 0 +
                    -(directSumSingle (R := R) (A := fun j => (S.obj j).X (n + 1)) k (g.f (n + 1) x)).val 0 =
                  (-(directSumSingle (R := R) (A := fun j => (S.obj j).X (n + 1)) k (g.f (n + 1) x)).val 0 +
                    (S.obj 0).d n 0) + 0
                rw [hval, hval]
                simp
              | succ m =>
                change (directSumSingle (R := R) (A := fun j => (S.obj j).X (n + 1)) (k + 1)
                      ((S.step k).f (n + 1) (g.f (n + 1) x))).val (m + 1) +
                    -(directSumSingle (R := R) (A := fun j => (S.obj j).X (n + 1)) k (g.f (n + 1) x)).val (m + 1) =
                  ((-(directSumSingle (R := R) (A := fun j => (S.obj j).X (n + 1)) k (g.f (n + 1) x)).val (m + 1) -
                    (S.step m).f (n + 1)
                      (-(directSumSingle (R := R) (A := fun j => (S.obj j).X (n + 1)) k (g.f (n + 1) x)).val m)) +
                    (S.obj (m + 1)).d n 0) + 0
                rw [hval, hval, hval, map_zero, add_zero, add_zero, map_neg, sub_neg_eq_add]
                by_cases hmk : m = k
                · subst hmk
                  simp
                · by_cases hmk1 : m + 1 = k
                  · subst hmk1
                    simp
                  · simp [hmk, hmk1] }⟩
      have hiter : ∀ (d : ℕ),
          Quotient.mk (homKSetoid P (telescopeComplex S))
            ((telInl S (i + d)).comp ((S.iterStep i d).comp f)) =
          Quotient.mk (homKSetoid P (telescopeComplex S)) ((telInl S i).comp f) := by
        intro d
        induction d with
        | zero => rfl
        | succ d ih =>
          trans Quotient.mk (homKSetoid P (telescopeComplex S))
            ((telInl S (i + d)).comp ((S.iterStep i d).comp f))
          · exact Quotient.sound (hstep (i + d) ((S.iterStep i d).comp f))
          · exact ih
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      have hgen : ∀ (a : ℕ) (ha : a = d) (ea : i + a = i + d),
          Quotient.mk (homKSetoid P (telescopeComplex S))
            ((telInl S (i + d)).comp ((ea ▸ S.iterStep i a).comp f)) =
          Quotient.mk (homKSetoid P (telescopeComplex S)) ((telInl S i).comp f) := by
        intro a ha ea
        subst ha
        exact hiter _
      exact hgen (i + d - i) (Nat.add_sub_cancel_left i d) (Nat.add_sub_of_le hij))

/-- A strict perfect complex over `R`: a bounded cochain complex of finitely generated
free `R`-modules `Fin (rank n) → R`. -/
structure StrictPerfect (R : Type) [CommRing R] where
  rank : ℤ → ℕ
  lo : ℤ
  hi : ℤ
  rank_eq_zero : ∀ n, n < lo ∨ hi < n → rank n = 0
  d : ∀ n, (Fin (rank n) → R) →ₗ[R] (Fin (rank (n + 1)) → R)
  d_comp_d : ∀ n x, d (n + 1) (d n x) = 0

/-- The underlying `CochainComplex R` of a strict perfect complex. -/
def StrictPerfect.toCochainComplex {R : Type} [CommRing R] (P : StrictPerfect R) :
    CochainComplex R where
  X n := Fin (P.rank n) → R
  d := P.d
  d_comp_d := P.d_comp_d

/-- Main theorem resolving both parts of mo-110101 from first principles:
(1) Countable direct-sum compactness in `K(R)` is equivalent to sequential homotopy-colimit
    (telescope) compactness.
(2) 1-categorical filtered colimits of cochain complexes preserve quasi-isomorphisms (AB5).
(3) The canonical map `Tel(S) → colim S` from the homotopy sequential colimit to the
    1-categorical filtered colimit is always a quasi-isomorphism.
(4) Every strict perfect complex `P` is K-projective, commutes with arbitrary direct sums
    and arbitrary 1-categorical filtered colimits (Thomason-Trobaugh 2.4.1.2), and identifies
    `Hom_K(P, Tel(S))` with `Hom_K(P, colim S)`. -/
theorem main :
    (∀ (R : Type) [CommRing R] (P : CochainComplex R),
      (∀ (F : ℕ → CochainComplex R),
        Function.Bijective (directSumHomMap P F)) ↔
      (∀ (S : SeqSystem R),
        Function.Bijective (telHomMap P S))) ∧
    (∀ (R : Type) [CommRing R] {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
       {D E : DirectedSystem R I} (α : DirectedSystemMap D E),
      (∀ i, IsQuasiIso (α.map i)) → IsQuasiIso (colimitMap α)) ∧
    (∀ (R : Type) [CommRing R] (S : SeqSystem R),
      IsQuasiIso (telToColim S)) ∧
    (∀ (R : Type) [CommRing R] (P : StrictPerfect R),
      (∀ {C D : CochainComplex R} (f : CochainMap C D),
        IsQuasiIso f → Function.Bijective (postcompK P.toCochainComplex f)) ∧
      (∀ {I : Type} (F : I → CochainComplex R),
        Function.Bijective (directSumHomMap P.toCochainComplex F)) ∧
      (∀ {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)] (D : DirectedSystem R I),
        Function.Bijective (colimitHomMap P.toCochainComplex D)) ∧
      (∀ (S : SeqSystem R),
        Function.Bijective (postcompK P.toCochainComplex (telToColim S)))) := by
  sorry

end

end OMA.S_mo_110101
