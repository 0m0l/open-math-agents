import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# MathOverflow 419193: Do we really need degeneracies for spectral sequence of homotopy simplicial chain complex?

We formalize the classical simplicial chain complex setting of MathOverflow 419193:
- Semisimplicial chain complexes (`Delta_s^{op} -> Ch_{>= 0}`) and simplicial chain complexes
  (`Delta^{op} -> Ch_{>= 0}`) in abelian groups, together with the forgetful restriction
  `toSemisimplicialCh` (`iota^*`) dropping degeneracy maps.
- The categorical universal property `IsLeftKanExtension` characterizing the left Kan extension
  `Lan_iota (iota^* X)` along `iota : Delta_s^{op} -> Delta^{op}` and its counit `eps : Y -> X`.
- First-quadrant bicomplexes, their total complexes, column filtrations `F_p Tot`, and the
  associated spectral sequence `E^r_{p,q}(B) = Z^r_{p,q}(B) / B^r_{p,q}(B)` together with
  functorial maps induced by bicomplex morphisms.
- Both the unnormalized (Moore alternating-face) bicomplex `unnormBicomplex` (`C(X)`) and the
  Moore normalized bicomplex `normBicomplex` (`N(X)`) defined by intersecting face kernels
  `ker d_0 cap ... cap ker d_{p-1}`.

Main Theorem:
1. Existence of `Lan_iota (iota^* X)`: every simplicial chain complex `X` admits a left Kan
   extension `(Y, eta)` satisfying `IsLeftKanExtension X.toSemisimplicialCh Y eta`.
2. Main Question (affirmative for all `r >= 2`): for every simplicial chain complex `X` and
   every left Kan extension `(Y, eta)` of `iota^* X` with counit `eps : Y -> X`, both
   `unnormBicomplex` and `normBicomplex` are valid bicomplexes, the counit `eps` induces a
   bijection `E^r_{p,q}(N(Y)) -> E^r_{p,q}(N(X))` for all `r >= 2` and all `p, q`, and the
   canonical inclusion `N(X) -> C(X)` likewise induces a bijection on `E^r_{p,q}` for all `r >= 2`.
3. Sharpness at `r = 0, 1`: there exists a simplicial chain complex `X` such that for every
   left Kan extension `(Y, eta)` of `iota^* X` with counit `eps : Y -> X`, the counit-induced
   map `E^r_{1,0}(N(Y)) -> E^r_{1,0}(N(X))` is not bijective for `r = 0` and for `r = 1`.
4. Weaker Question (affirmative for all `r >= 0`): if two simplicial chain complexes `X` and
   `X'` have isomorphic semisimplicial restrictions `iota^* X ~= iota^* X'`, then their
   normalized and unnormalized spectral sequences are isomorphic at every page `r >= 0`.
-/

namespace OMA.S_mo_419193

/-! ## 1. Semisimplicial and Simplicial Chain Complexes -/

/-- A semisimplicial non-negatively graded chain complex of abelian groups (`Delta_s^{op} -> Ch_{>= 0}`). -/
structure SemisimplicialCh where
  obj : Nat → Nat → Type
  inst : ∀ p q, AddCommGroup (obj p q)
  dv : ∀ p q, obj p (q + 1) →+ obj p q
  dv_sq : ∀ p q x, dv p q (dv p (q + 1) x) = 0
  d : ∀ p q, Fin (p + 2) → (obj (p + 1) q →+ obj p q)
  d_dv : ∀ p q i x, d p q i (dv (p + 1) q x) = dv p q (d p (q + 1) i x)
  d_d : ∀ p q (i : Fin (p + 2)) (j : Fin (p + 3)) (hij : i.1 < j.1) (x : obj (p + 2) q),
    d p q i (d (p + 1) q j x) =
      d p q ⟨j.1 - 1, by omega⟩ (d (p + 1) q ⟨i.1, by omega⟩ x)

instance instAddCommGroupSemisimplicialObj (X : SemisimplicialCh) (p q : Nat) : AddCommGroup (X.obj p q) := X.inst p q

/-- A morphism of semisimplicial chain complexes. -/
structure SemisimplicialChHom (X Y : SemisimplicialCh) where
  toFun : ∀ p q, X.obj p q →+ Y.obj p q
  comm_dv : ∀ p q x, toFun p q (X.dv p q x) = Y.dv p q (toFun p (q + 1) x)
  comm_d : ∀ p q i x, toFun p q (X.d p q i x) = Y.d p q i (toFun (p + 1) q x)

/-- An isomorphism of semisimplicial chain complexes. -/
structure SemisimplicialChIso (X Y : SemisimplicialCh) where
  hom : SemisimplicialChHom X Y
  inv : SemisimplicialChHom Y X
  left_inv : ∀ p q x, inv.toFun p q (hom.toFun p q x) = x
  right_inv : ∀ p q y, hom.toFun p q (inv.toFun p q y) = y

/-- A simplicial non-negatively graded chain complex of abelian groups (`Delta^{op} -> Ch_{>= 0}`). -/
structure SimplicialCh extends SemisimplicialCh where
  s : ∀ p q, Fin (p + 1) → (obj p q →+ obj (p + 1) q)
  s_dv : ∀ p q j x, s p q j (dv p q x) = dv (p + 1) q (s p (q + 1) j x)
  s_s : ∀ p q (i j : Fin (p + 1)), i.1 ≤ j.1 → ∀ (x : obj p q),
    s (p + 1) q ⟨i.1, by omega⟩ (s p q j x) =
      s (p + 1) q ⟨j.1 + 1, by omega⟩ (s p q i x)
  d_s_lt : ∀ p q (i : Fin (p + 3)) (j : Fin (p + 2)) (hij : i.1 < j.1) (x : obj (p + 1) q),
    d (p + 1) q i (s (p + 1) q j x) =
      s p q ⟨j.1 - 1, by omega⟩ (d p q ⟨i.1, by omega⟩ x)
  d_s_eq : ∀ p q (j : Fin (p + 1)) (x : obj p q),
    d p q ⟨j.1, by omega⟩ (s p q j x) = x
  d_s_succ : ∀ p q (j : Fin (p + 1)) (x : obj p q),
    d p q ⟨j.1 + 1, by omega⟩ (s p q j x) = x
  d_s_gt : ∀ p q (i : Fin (p + 3)) (j : Fin (p + 2)) (hij : j.1 + 1 < i.1) (x : obj (p + 1) q),
    d (p + 1) q i (s (p + 1) q j x) =
      s p q ⟨j.1, by omega⟩ (d p q ⟨i.1 - 1, by omega⟩ x)

/-- A morphism of simplicial chain complexes. -/
structure SimplicialChHom (X Y : SimplicialCh) extends
    SemisimplicialChHom X.toSemisimplicialCh Y.toSemisimplicialCh where
  comm_s : ∀ p q j x, toFun (p + 1) q (X.s p q j x) = Y.s p q j (toFun p q x)

/-- Universal property of the left Kan extension `Y = Lan_iota X` along `iota : Delta_s^{op} -> Delta^{op}`
with unit `eta : X -> iota^* Y`: every semisimplicial morphism `g : X -> iota^* Z` extends
uniquely to a simplicial morphism `f : Y -> Z` satisfying `f o eta = g`. -/
def IsLeftKanExtension (X : SemisimplicialCh) (Y : SimplicialCh)
    (eta : SemisimplicialChHom X Y.toSemisimplicialCh) : Prop :=
  ∀ (Z : SimplicialCh) (g : SemisimplicialChHom X Z.toSemisimplicialCh),
    ∃ (f : SimplicialChHom Y Z),
      (∀ p q x, f.toFun p q (eta.toFun p q x) = g.toFun p q x) ∧
      ∀ (f' : SimplicialChHom Y Z),
        (∀ p q x, f'.toFun p q (eta.toFun p q x) = g.toFun p q x) →
        ∀ p q y, f'.toFun p q y = f.toFun p q y

/-! ## 2. First-Quadrant Bicomplexes, Total Complex, and Spectral Sequence -/

/-- Underlying data of a first-quadrant bicomplex of abelian groups. -/
structure BicomplexData where
  obj : Nat → Nat → Type
  inst : ∀ p q, AddCommGroup (obj p q)
  dv : ∀ p q, obj p (q + 1) →+ obj p q
  dh : ∀ p q, obj (p + 1) q →+ obj p q

instance instAddCommGroupBicomplexObj (B : BicomplexData) (p q : Nat) : AddCommGroup (B.obj p q) := B.inst p q

/-- Bicomplex axioms: `dv^2 = 0`, `dh^2 = 0`, and `dv o dh = dh o dv`. -/
def IsBicomplex (B : BicomplexData) : Prop :=
  (∀ p q x, B.dv p q (B.dv p (q + 1) x) = 0) ∧
  (∀ p q x, B.dh p q (B.dh (p + 1) q x) = 0) ∧
  (∀ p q x, B.dv p q (B.dh p (q + 1) x) = B.dh p q (B.dv (p + 1) q x))

/-- A morphism of first-quadrant bicomplexes. -/
structure BicomplexHom (B B' : BicomplexData) where
  toFun : ∀ p q, B.obj p q →+ B'.obj p q
  comm_dv : ∀ p q x, toFun p q (B.dv p q x) = B'.dv p q (toFun p (q + 1) x)
  comm_dh : ∀ p q x, toFun p q (B.dh p q x) = B'.dh p q (toFun (p + 1) q x)

/-- Total complex degree-`n` group `Tot_n(B) = direct sum_{i=0}^n B_{i, n - i}`. -/
def TotObj (B : BicomplexData) (n : Nat) : Type :=
  (i : Fin (n + 1)) → B.obj i.1 (n - i.1)

instance instAddCommGroupTotObj (B : BicomplexData) (n : Nat) : AddCommGroup (TotObj B n) :=
  Pi.addCommGroup

/-- Alternating sign `(-1)^i : Int`. -/
def altSign (i : Nat) : Int := if i % 2 = 0 then 1 else -1

/-- Total differential `d_Tot : Tot_{n+1}(B) -> Tot_n(B)` given by
`(d_Tot x)_i = dh(x_{i+1}) + (-1)^i dv(x_i)`. -/
def totDiff (B : BicomplexData) (n : Nat) (x : TotObj B (n + 1)) : TotObj B n :=
  fun i =>
    have h1 : n + 1 - (i.1 + 1) = n - i.1 := by omega
    have h2 : n + 1 - i.1 = (n - i.1) + 1 := by omega
    B.dh i.1 (n - i.1) (cast (congrArg (B.obj (i.1 + 1)) h1) (x ⟨i.1 + 1, by omega⟩)) +
      (altSign i.1) • B.dv i.1 (n - i.1) (cast (congrArg (B.obj i.1) h2) (x ⟨i.1, by omega⟩))

/-- Total differential extended to all `n : Nat` (returning `0` on `Tot_0`). -/
def totDiffAll (B : BicomplexData) : (n : Nat) → TotObj B n → TotObj B (n - 1)
  | 0, _ => 0
  | n + 1, x => totDiff B n x

/-- Column filtration `x in F_k Tot_n(B)` (`k : Int`): all components with `i > k` vanish. -/
def InFilt (B : BicomplexData) (n : Nat) (k : Int) (x : TotObj B n) : Prop :=
  ∀ i : Fin (n + 1), k < (i.1 : Int) → x i = 0

/-- Spectral sequence `r`-cycles `Z^r_{p,q}(B) subseteq F_p Tot_{p+q}(B)`. -/
def SpecZ (B : BicomplexData) (r p q : Nat) : Type :=
  { x : TotObj B (p + q) //
      InFilt B (p + q) p x ∧
      (p + q = 0 ∨ InFilt B (p + q - 1) ((p : Int) - (r : Int)) (totDiffAll B (p + q) x)) }

/-- Equivalence relation on `Z^r_{p,q}(B)` modulo `B^r_{p,q}(B) = F_{p-1} + d_Tot(F_{p+r-1})`. -/
def SpecRel (B : BicomplexData) (r p q : Nat) (x y : SpecZ B r p q) : Prop :=
  ∃ (z : TotObj B (p + q)) (w : TotObj B (p + q + 1)),
    InFilt B (p + q) ((p : Int) - 1) z ∧
    InFilt B (p + q + 1) ((p : Int) + (r : Int) - 1) w ∧
    x.1 - y.1 = z + totDiff B (p + q) w

/-- The `(p, q)` term on page `r` of the spectral sequence: `E^r_{p,q}(B) = Z^r_{p,q}(B) / B^r_{p,q}(B)`. -/
def SpecE (B : BicomplexData) (r p q : Nat) : Type :=
  Quot (SpecRel B r p q)

/-- Induced map on total complexes from a bicomplex morphism. -/
def totMap {B B' : BicomplexData} (f : BicomplexHom B B') (n : Nat) (x : TotObj B n) :
    TotObj B' n :=
  fun i => f.toFun i.1 (n - i.1) (x i)

/-- Relation stating that `Phi : E^r_{p,q}(B) -> E^r_{p,q}(B')` is induced by `f : B -> B'`. -/
def IsInducedSpecMap {B B' : BicomplexData} (f : BicomplexHom B B') (r p q : Nat)
    (Phi : SpecE B r p q → SpecE B' r p q) : Prop :=
  ∀ x : SpecZ B r p q, ∃ y : SpecZ B' r p q,
    y.1 = totMap f (p + q) x.1 ∧ Phi (Quot.mk (SpecRel B r p q) x) = Quot.mk (SpecRel B' r p q) y

/-! ## 3. Unnormalized and Moore Normalized Bicomplexes -/

/-- Unnormalized (Moore alternating-face) horizontal differential
`dh_p = sum_{i=0}^{p+1} (-1)^i d_i : X_{p+1}(q) -> X_p(q)`. -/
def unnormDh (X : SemisimplicialCh) (p q : Nat) : X.obj (p + 1) q →+ X.obj p q where
  toFun x := ∑ i : Fin (p + 2), (altSign i.1) • X.d p q i x
  map_zero' := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_zero, zsmul_zero]
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, zsmul_add]

/-- The unnormalized bicomplex `C(X)` of a semisimplicial chain complex `X`. -/
def unnormBicomplex (X : SemisimplicialCh) : BicomplexData where
  obj := X.obj
  inst := X.inst
  dv := X.dv
  dh := unnormDh X

/-- Induced bicomplex morphism `C(f) : C(X) -> C(Y)` from a semisimplicial morphism `f : X -> Y`. -/
def unnormMap {X Y : SemisimplicialCh} (f : SemisimplicialChHom X Y) :
    BicomplexHom (unnormBicomplex X) (unnormBicomplex Y) where
  toFun := f.toFun
  comm_dv := f.comm_dv
  comm_dh p q x := by
    change f.toFun p q (∑ i : Fin (p + 2), (altSign i.1) • X.d p q i x) =
      ∑ i : Fin (p + 2), (altSign i.1) • Y.d p q i (f.toFun (p + 1) q x)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]; exact congrArg (altSign i.1 • ·) (f.comm_d p q i x)

/-- Moore normalized subgroup `N_{p,q}(X) = cap_{i=0}^{p-1} ker(d_i : X_p(q) -> X_{p-1}(q))`. -/
def NormObj (X : SemisimplicialCh) : Nat → Nat → Type
  | 0, q => X.obj 0 q
  | p + 1, q => { x : X.obj (p + 1) q // ∀ i : Fin (p + 1), X.d p q ⟨i.1, by omega⟩ x = 0 }

/-- `AddCommGroup` instance on `NormObj X p q`. -/
instance instAddCommGroupNormObj (X : SemisimplicialCh) : (p q : Nat) → AddCommGroup (NormObj X p q)
  | 0, q => X.inst 0 q
  | p + 1, q =>
    { add := fun a b => ⟨a.1 + b.1, fun i => by rw [map_add, a.2 i, b.2 i, add_zero]⟩
      zero := ⟨0, fun _ => map_zero _⟩
      neg := fun a => ⟨-a.1, fun i => by rw [map_neg, a.2 i, neg_zero]⟩
      sub := fun a b => ⟨a.1 - b.1, fun i => by rw [map_sub, a.2 i, b.2 i, sub_zero]⟩
      nsmul := fun n a => ⟨n • a.1, fun i => by rw [map_nsmul, a.2 i, nsmul_zero]⟩
      zsmul := fun n a => ⟨n • a.1, fun i => by rw [map_zsmul, a.2 i, zsmul_zero]⟩
      add_assoc := fun a b c => Subtype.ext (add_assoc a.1 b.1 c.1)
      zero_add := fun a => Subtype.ext (zero_add a.1)
      add_zero := fun a => Subtype.ext (add_zero a.1)
      add_comm := fun a b => Subtype.ext (add_comm a.1 b.1)
      neg_add_cancel := fun a => Subtype.ext (neg_add_cancel a.1)
      sub_eq_add_neg := fun a b => Subtype.ext (sub_eq_add_neg a.1 b.1)
      nsmul_zero := fun a => Subtype.ext (zero_nsmul a.1)
      nsmul_succ := fun n a => Subtype.ext (succ_nsmul a.1 n)
      zsmul_zero' := fun a => Subtype.ext (zero_zsmul a.1)
      zsmul_succ' := fun n a => Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
      zsmul_neg' := fun n a => Subtype.ext (SubNegMonoid.zsmul_neg' n a.1) }

/-- Vertical differential on `NormObj X`. -/
def normDv (X : SemisimplicialCh) : (p q : Nat) → NormObj X p (q + 1) →+ NormObj X p q
  | 0, q => X.dv 0 q
  | p + 1, q =>
    { toFun := fun a => ⟨X.dv (p + 1) q a.1, fun i => by rw [X.d_dv, a.2 i, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1) }

/-- Horizontal differential on `NormObj X`: `(-1)^{p+1} d_{p+1} : N_{p+1,q}(X) -> N_{p,q}(X)`. -/
def normDh (X : SemisimplicialCh) : (p q : Nat) → NormObj X (p + 1) q →+ NormObj X p q
  | 0, q =>
    { toFun := fun a => (altSign 1) • X.d 0 q ⟨1, by omega⟩ a.1
      map_zero' := by change (altSign 1) • X.d 0 q ⟨1, by omega⟩ 0 = 0; rw [map_zero, zsmul_zero]
      map_add' := fun a b => by
        change (altSign 1) • X.d 0 q ⟨1, by omega⟩ (a.1 + b.1) = _
        rw [map_add, zsmul_add]; rfl }
  | p + 1, q =>
    { toFun := fun a =>
        ⟨(altSign (p + 2)) • X.d (p + 1) q ⟨p + 2, by omega⟩ a.1, fun i => by
          rw [map_zsmul, X.d_d p q ⟨i.1, by omega⟩ ⟨p + 2, by omega⟩ (by dsimp only; omega) a.1,
            a.2 ⟨i.1, by omega⟩, map_zero, zsmul_zero]⟩
      map_zero' := Subtype.ext (by
        change (altSign (p + 2)) • X.d (p + 1) q ⟨p + 2, by omega⟩ 0 = 0
        rw [map_zero, zsmul_zero])
      map_add' := fun a b => Subtype.ext (by
        change (altSign (p + 2)) • X.d (p + 1) q ⟨p + 2, by omega⟩ (a.1 + b.1) = _
        rw [map_add, zsmul_add]; rfl) }

/-- The Moore normalized bicomplex `N(X)` of a semisimplicial chain complex `X`. -/
def normBicomplex (X : SemisimplicialCh) : BicomplexData where
  obj := NormObj X
  inst := instAddCommGroupNormObj X
  dv := normDv X
  dh := normDh X

/-- Component map of `N(f) : N(X) -> N(Y)`. -/
def normMapFun {X Y : SemisimplicialCh} (f : SemisimplicialChHom X Y) :
    (p q : Nat) → NormObj X p q →+ NormObj Y p q
  | 0, q => f.toFun 0 q
  | p + 1, q =>
    { toFun := fun a => ⟨f.toFun (p + 1) q a.1, fun i => by rw [← f.comm_d, a.2 i, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1) }

/-- Induced bicomplex morphism `N(f) : N(X) -> N(Y)` from a semisimplicial morphism `f : X -> Y`. -/
def normMap {X Y : SemisimplicialCh} (f : SemisimplicialChHom X Y) :
    BicomplexHom (normBicomplex X) (normBicomplex Y) where
  toFun := normMapFun f
  comm_dv p q x := by
    cases p with
    | zero => exact f.comm_dv 0 q x
    | succ p => exact Subtype.ext (f.comm_dv (p + 1) q x.1)
  comm_dh p q x := by
    cases p with
    | zero =>
      change f.toFun 0 q ((altSign 1) • X.d 0 q ⟨1, by omega⟩ x.1) =
        (altSign 1) • Y.d 0 q ⟨1, by omega⟩ (f.toFun 1 q x.1)
      rw [map_zsmul, f.comm_d]
    | succ p =>
      exact Subtype.ext (by
        change f.toFun (p + 1) q ((altSign (p + 2)) • X.d (p + 1) q ⟨p + 2, by omega⟩ x.1) =
          (altSign (p + 2)) • Y.d (p + 1) q ⟨p + 2, by omega⟩ (f.toFun (p + 2) q x.1)
        rw [map_zsmul, f.comm_d])

/-- Component inclusion `N_{p,q}(X) -> X_p(q)`. -/
def normInclFun (X : SemisimplicialCh) : (p q : Nat) → NormObj X p q →+ X.obj p q
  | 0, q => AddMonoidHom.id (X.obj 0 q)
  | _ + 1, _ =>
    { toFun := Subtype.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

/-- Canonical bicomplex inclusion `N(X) -> C(X)`. -/
def normIncl (X : SemisimplicialCh) : BicomplexHom (normBicomplex X) (unnormBicomplex X) where
  toFun := normInclFun X
  comm_dv p q x := by
    cases p with
    | zero => rfl
    | succ p => rfl
  comm_dh p q x := by
    cases p with
    | zero =>
      change (altSign 1) • X.d 0 q ⟨1, by omega⟩ x.1 =
        ∑ i : Fin 2, (altSign i.1) • X.d 0 q i x.1
      symm
      refine Finset.sum_eq_single (⟨1, by omega⟩ : Fin 2) ?_ ?_
      · intro i _ hne
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; have hne' : i.1 ≠ 1 := fun h => hne (Fin.ext h); dsimp only; omega)
        rw [hi0, x.2 ⟨0, by omega⟩, zsmul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    | succ p =>
      change (altSign (p + 2)) • X.d (p + 1) q ⟨p + 2, by omega⟩ x.1 =
        ∑ i : Fin (p + 3), (altSign i.1) • X.d (p + 1) q i x.1
      symm
      refine Finset.sum_eq_single (⟨p + 2, by omega⟩ : Fin (p + 3)) ?_ ?_
      · intro i _ hne
        have hilt : i.1 < p + 2 := by
          have := i.2
          have hval : i.1 ≠ p + 2 := fun h => hne (Fin.ext h)
          omega
        have hi_eq : i = ⟨i.1, by omega⟩ := Fin.ext rfl
        rw [hi_eq, x.2 ⟨i.1, hilt⟩, zsmul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))

/-! ## 4. Main Theorem Statement -/

/-- **Main Theorem (MathOverflow 419193)**:
1. Every simplicial chain complex `X` admits a left Kan extension `(Y, eta)` of its
   underlying semisimplicial chain complex `iota^* X` along `iota : Delta_s^{op} -> Delta^{op}`.
2. For every simplicial chain complex `X` and every left Kan extension `(Y, eta)` of `iota^* X`
   with counit `eps : Y -> X` (satisfying `eps o eta = id`):
   - `unnormBicomplex X` and `normBicomplex X` are bicomplexes;
   - for every page `r >= 2` and all `p, q : Nat`, the counit `eps` induces a bijection
     `E^r_{p,q}(N(Y)) -> E^r_{p,q}(N(X))`;
   - for every page `r >= 2` and all `p, q : Nat`, the inclusion `N(X) -> C(X)` induces a
     bijection `E^r_{p,q}(N(X)) -> E^r_{p,q}(C(X))`.
3. Sharpness at `r = 0, 1`: there exists a simplicial chain complex `X` such that for every
   left Kan extension `(Y, eta)` of `iota^* X` with counit `eps : Y -> X`, no map induced by
   `N(eps)` on `E^0_{1,0}` or `E^1_{1,0}` is bijective.
4. Weaker Question (all pages `r >= 0`): if `X` and `X'` have isomorphic semisimplicial
   restrictions `iso : iota^* X ~= iota^* X'`, then for all `r, p, q : Nat`, `N(iso)` and
   `C(iso)` induce bijections `E^r_{p,q}(N(X)) -> E^r_{p,q}(N(X'))` and
   `E^r_{p,q}(C(X)) -> E^r_{p,q}(C(X'))`. -/
theorem main :
    (∀ X : SimplicialCh,
      ∃ (Y : SimplicialCh) (eta : SemisimplicialChHom X.toSemisimplicialCh Y.toSemisimplicialCh),
        IsLeftKanExtension X.toSemisimplicialCh Y eta) ∧
    (∀ (X Y : SimplicialCh) (eta : SemisimplicialChHom X.toSemisimplicialCh Y.toSemisimplicialCh)
       (eps : SimplicialChHom Y X),
       IsLeftKanExtension X.toSemisimplicialCh Y eta →
       (∀ p q x, eps.toFun p q (eta.toFun p q x) = x) →
       IsBicomplex (unnormBicomplex X.toSemisimplicialCh) ∧
       IsBicomplex (normBicomplex X.toSemisimplicialCh) ∧
       (∀ r p q, 2 ≤ r →
         ∃ Phi : SpecE (normBicomplex Y.toSemisimplicialCh) r p q →
                 SpecE (normBicomplex X.toSemisimplicialCh) r p q,
           IsInducedSpecMap (normMap eps.toSemisimplicialChHom) r p q Phi ∧
           Function.Bijective Phi) ∧
       (∀ r p q, 2 ≤ r →
         ∃ Psi : SpecE (normBicomplex X.toSemisimplicialCh) r p q →
                 SpecE (unnormBicomplex X.toSemisimplicialCh) r p q,
           IsInducedSpecMap (normIncl X.toSemisimplicialCh) r p q Psi ∧
           Function.Bijective Psi)) ∧
    (∃ X : SimplicialCh,
      ∀ (Y : SimplicialCh) (eta : SemisimplicialChHom X.toSemisimplicialCh Y.toSemisimplicialCh)
        (eps : SimplicialChHom Y X),
        IsLeftKanExtension X.toSemisimplicialCh Y eta →
        (∀ p q x, eps.toFun p q (eta.toFun p q x) = x) →
        (∀ Phi : SpecE (normBicomplex Y.toSemisimplicialCh) 0 1 0 →
                 SpecE (normBicomplex X.toSemisimplicialCh) 0 1 0,
          IsInducedSpecMap (normMap eps.toSemisimplicialChHom) 0 1 0 Phi →
          ¬ Function.Bijective Phi) ∧
        (∀ Phi : SpecE (normBicomplex Y.toSemisimplicialCh) 1 1 0 →
                 SpecE (normBicomplex X.toSemisimplicialCh) 1 1 0,
          IsInducedSpecMap (normMap eps.toSemisimplicialChHom) 1 1 0 Phi →
          ¬ Function.Bijective Phi)) ∧
    (∀ (X X' : SimplicialCh)
       (iso : SemisimplicialChIso X.toSemisimplicialCh X'.toSemisimplicialCh)
       (r p q : Nat),
      (∃ Phi : SpecE (normBicomplex X.toSemisimplicialCh) r p q →
               SpecE (normBicomplex X'.toSemisimplicialCh) r p q,
        IsInducedSpecMap (normMap iso.hom) r p q Phi ∧ Function.Bijective Phi) ∧
      (∃ Psi : SpecE (unnormBicomplex X.toSemisimplicialCh) r p q →
               SpecE (unnormBicomplex X'.toSemisimplicialCh) r p q,
        IsInducedSpecMap (unnormMap iso.hom) r p q Psi ∧ Function.Bijective Psi)) := by
  sorry

end OMA.S_mo_419193
