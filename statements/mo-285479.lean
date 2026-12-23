import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fintype.Card

/-!
# MathOverflow 285479: Secret Exact Sequence in Path Algebras of Dynkin Type

Given a finite acyclic quiver `Q` and a commutative ring `K` (in particular any field `K`,
without assuming algebraic closure or restricting characteristic), let `A = KQ` be its path
algebra and `D(A) = Hom_K(A, K)` its dual bimodule over `A^e = A^op ⊗_K A`.

Using the canonical 3-term projective `A^e`-bimodule resolution
`0 → K₂ → K₁ → K₀ → D(A) → 0` (the tensor product `P_• ⊗_A D(A) ⊗_A P_•` of the standard
bimodule resolution `0 → P₁ → P₀ → A → 0` of `A` on both sides), we define the exact
cochain complex `C⁰ → C¹ → C²` computing `Ext⁰_{A^e}(D(A), A)`, `Ext¹_{A^e}(D(A), A)`,
and `Ext²_{A^e}(D(A), A)` and relate its cohomology directly to explicit `A`-`A`-bimodule
1-extensions `0 → A → M → D(A) → 0` and 2-extensions `0 → A → M₀ → M₁ → D(A) → 0`.

Main results formalized in `OMA.S_mo_285479.main`:
1. **Faithful 1-extension correspondence**: For any quiver `Q` and 1-cocycle `ω ∈ ker(d¹)`,
   the associated `A`-`A`-bimodule short exact sequence `0 → A → M_ω → D(A) → 0` splits iff
   the class of `ω` vanishes in `Ext¹_{A^e}(D(A), A)`.
2. **Type `A₁`**: If `Q` is a tree quiver with `|Q₀| = 1`, then `Ext⁰ ≃ₗ[K] K` and
   `Ext¹ = Ext² = 0`.
3. **Type `Aₙ` (`n ≥ 2`, arbitrary orientation)**: For every finite tree quiver `Q` with
   `|Q₀| ≥ 2` and `deg(v) ≤ 2` for all `v`, `Ext⁰ = 0`, `Ext¹ ≃ₗ[K] K`, `Ext² = 0`; moreover,
   there is an explicit orientation-signed 1-cocycle `ω` whose associated `A`-`A`-bimodule
   short exact sequence `0 → A → M_ω → D(A) → 0` is non-split (for nontrivial `K`) and
   generates `Ext¹_{A^e}(D(A), A)`.
4. **Branching trees (`Dₙ`, `E₆`, `E₇`, `E₈`, and all trees with a vertex of degree `≥ 3`)**:
   `Ext⁰ = 0` and `Ext¹ = 0` for every finite tree quiver with some vertex of degree `≥ 3`.
5. **Unique trivalent vertex trees (all `Dₙ` (`n ≥ 4`), `E₆`, `E₇`, `E₈`, arbitrary orientation)**:
   For every finite tree quiver `Q` having a unique vertex `v₀` of degree `3` and all other
   vertices of degree `≤ 2`, `Ext⁰ = 0`, `Ext¹ = 0`, `Ext² ≃ₗ[K] K`; moreover, there is an
   explicit canonical 4-term `A`-`A`-bimodule exact sequence `0 → A → M₀ → M₁ → D(A) → 0`
   admitting no left bimodule retraction when `K` is nontrivial.
6. **Kronecker quiver**: For the 2-arrow Kronecker quiver over any commutative ring `K`,
   `Ext⁰ = 0`, `Ext¹ ≃ₗ[K] (Fin 3 → K)`, and `Ext² ≃ₗ[K] (Fin 5 → K)`.
-/

namespace OMA.S_mo_285479

/-- A finite quiver `Q = (V, E, src, tgt)`. -/
structure FinQuiver where
  V : Type
  E : Type
  fintypeV : Fintype V
  decEqV : DecidableEq V
  fintypeE : Fintype E
  decEqE : DecidableEq E
  src : E → V
  tgt : E → V

instance instFintypeV (Q : FinQuiver) : Fintype Q.V := Q.fintypeV
instance instDecidableEqV (Q : FinQuiver) : DecidableEq Q.V := Q.decEqV
instance instFintypeE (Q : FinQuiver) : Fintype Q.E := Q.fintypeE
instance instDecidableEqE (Q : FinQuiver) : DecidableEq Q.E := Q.decEqE

/-- Directed paths in a quiver `Q` from vertex `u` to vertex `v`. -/
inductive QPath (Q : FinQuiver) : Q.V → Q.V → Type where
  | nil (v : Q.V) : QPath Q v v
  | cons {u v w : Q.V} (a : Q.E) (hs : Q.src a = v) (ht : Q.tgt a = w)
      (p : QPath Q u v) : QPath Q u w

/-- Length-1 path consisting of a single arrow `a`. -/
def QPath.arrow {Q : FinQuiver} (a : Q.E) : QPath Q (Q.src a) (Q.tgt a) :=
  QPath.cons a rfl rfl (QPath.nil (Q.src a))

/-- Composition of paths `q ∘ p` (first `p : u → v`, then `q : v → w`). -/
def QPath.comp {Q : FinQuiver} {u v w : Q.V} :
    QPath Q v w → QPath Q u v → QPath Q u w
  | .nil _, p => p
  | .cons a hs ht q, p => .cons a hs ht (q.comp p)

/-- Peel off a leading arrow `a` from the target end of a path. -/
def QPath.stripHead {Q : FinQuiver} {u v : Q.V} (a : Q.E) :
    QPath Q u v → Option (QPath Q u (Q.src a))
  | .nil _ => none
  | .cons a' hs _ p' => if h : a' = a then some ((h ▸ hs) ▸ p') else none

/-- Peel off a trailing arrow `b` from the source end of a path. -/
def QPath.stripTail {Q : FinQuiver} {u v : Q.V} (b : Q.E) :
    QPath Q u v → Option (QPath Q (Q.tgt b) v)
  | .nil _ => none
  | .cons a' _ ht (.nil _) => if h : a' = b then some ((h ▸ ht) ▸ .nil (Q.tgt b)) else none
  | .cons a' hs ht (.cons a'' hs'' ht'' p'') =>
    (QPath.stripTail b (.cons a'' hs'' ht'' p'')).map (fun r => .cons a' hs ht r)

/-- Undirected walks in a quiver `Q`. -/
inductive UWalk (Q : FinQuiver) : Q.V → Q.V → Type where
  | nil (v : Q.V) : UWalk Q v v
  | fwd {u v w : Q.V} (a : Q.E) (hs : Q.src a = v) (ht : Q.tgt a = w)
      (w' : UWalk Q u v) : UWalk Q u w
  | bwd {u v w : Q.V} (a : Q.E) (ht : Q.tgt a = v) (hs : Q.src a = w)
      (w' : UWalk Q u v) : UWalk Q u w

/-- An undirected walk is reduced if it contains no immediate backtracking `a⁻¹ a` or `a a⁻¹`. -/
def UWalk.Reduced {Q : FinQuiver} : ∀ {u v : Q.V}, UWalk Q u v → Prop
  | _, _, .nil _ => True
  | _, _, .fwd _ _ _ (.nil _) => True
  | _, _, .bwd _ _ _ (.nil _) => True
  | _, _, .fwd _ _ _ (.fwd a' hs' ht' w) => (UWalk.fwd a' hs' ht' w).Reduced
  | _, _, .fwd a _ _ (.bwd a' ht' hs' w) => a ≠ a' ∧ (UWalk.bwd a' ht' hs' w).Reduced
  | _, _, .bwd a _ _ (.fwd a' hs' ht' w) => a ≠ a' ∧ (UWalk.fwd a' hs' ht' w).Reduced
  | _, _, .bwd _ _ _ (.bwd a' ht' hs' w) => (UWalk.bwd a' ht' hs' w).Reduced

/-- A quiver is a tree quiver if between any two vertices there is a unique reduced
undirected walk. -/
def IsTreeQuiver (Q : FinQuiver) : Prop :=
  ∀ u v : Q.V, ∃! w : UWalk Q u v, w.Reduced

/-- The undirected degree of a vertex `v` in `Q` (counting each arrow once per incident end). -/
def vertexDeg (Q : FinQuiver) (v : Q.V) : ℕ :=
  (Finset.univ.filter (fun a : Q.E => Q.src a = v)).card +
    (Finset.univ.filter (fun a : Q.E => Q.tgt a = v)).card

/-- An `A`-`A`-bimodule for the path algebra `A = KQ`, given via its universal description as a
`Q.V × Q.V`-graded `K`-module with commuting left and right arrow actions. -/
structure Bimodule (K : Type) [CommRing K] (Q : FinQuiver) where
  obj : Q.V → Q.V → Type
  addCommGroup : ∀ i j, AddCommGroup (obj i j)
  module : ∀ i j, Module K (obj i j)
  L : ∀ (a : Q.E) (j : Q.V), obj (Q.src a) j →ₗ[K] obj (Q.tgt a) j
  R : ∀ (i : Q.V) (b : Q.E), obj i (Q.tgt b) →ₗ[K] obj i (Q.src b)
  comm : ∀ (a b : Q.E) (m : obj (Q.src a) (Q.tgt b)),
    L a (Q.src b) (R (Q.src a) b m) = R (Q.tgt a) b (L a (Q.tgt b) m)

instance instAddCommGroupBimoduleObj {K : Type} [CommRing K] {Q : FinQuiver}
    (M : Bimodule K Q) (i j : Q.V) : AddCommGroup (M.obj i j) :=
  M.addCommGroup i j

instance instModuleBimoduleObj {K : Type} [CommRing K] {Q : FinQuiver}
    (M : Bimodule K Q) (i j : Q.V) : Module K (M.obj i j) :=
  M.module i j

/-- A homomorphism of `A`-`A`-bimodules. -/
structure BimoduleHom {K : Type} [CommRing K] {Q : FinQuiver}
    (M N : Bimodule K Q) where
  f : ∀ i j, M.obj i j →ₗ[K] N.obj i j
  map_L : ∀ (a : Q.E) (j : Q.V) (m : M.obj (Q.src a) j),
    f (Q.tgt a) j (M.L a j m) = N.L a j (f (Q.src a) j m)
  map_R : ∀ (i : Q.V) (b : Q.E) (m : M.obj i (Q.tgt b)),
    f i (Q.src b) (M.R i b m) = N.R i b (f i (Q.tgt b) m)

/-- A short exact sequence `0 → A → M → B → 0` of `A`-`A`-bimodules. -/
structure BimoduleShortExact {K : Type} [CommRing K] {Q : FinQuiver}
    (A B : Bimodule K Q) where
  mid : Bimodule K Q
  i : BimoduleHom A mid
  p : BimoduleHom mid B
  i_inj : ∀ u v, Function.Injective (i.f u v)
  exact : ∀ u v (x : mid.obj u v), p.f u v x = 0 ↔ ∃ a, i.f u v a = x
  p_surj : ∀ u v, Function.Surjective (p.f u v)

/-- A short exact sequence of bimodules splits if `p` admits a bimodule section. -/
def BimoduleShortExact.Splits {K : Type} [CommRing K] {Q : FinQuiver}
    {A B : Bimodule K Q} (E : BimoduleShortExact A B) : Prop :=
  ∃ s : BimoduleHom B E.mid, ∀ u v (b : B.obj u v), E.p.f u v (s.f u v b) = b

/-- A 4-term exact sequence `0 → A → M₀ → M₁ → B → 0` (Yoneda 2-extension) of `A`-`A`-bimodules. -/
structure BimoduleExact4 {K : Type} [CommRing K] {Q : FinQuiver}
    (A B : Bimodule K Q) where
  M0 : Bimodule K Q
  M1 : Bimodule K Q
  i : BimoduleHom A M0
  p : BimoduleHom M0 M1
  q : BimoduleHom M1 B
  i_inj : ∀ u v, Function.Injective (i.f u v)
  exact_M0 : ∀ u v (x : M0.obj u v), p.f u v x = 0 ↔ ∃ a, i.f u v a = x
  exact_M1 : ∀ u v (y : M1.obj u v), q.f u v y = 0 ↔ ∃ x, p.f u v x = y
  q_surj : ∀ u v, Function.Surjective (q.f u v)

/-- A 4-term exact sequence splits at the left if `i : A → M₀` admits a bimodule retraction. -/
def BimoduleExact4.HasLeftRetraction {K : Type} [CommRing K] {Q : FinQuiver}
    {A B : Bimodule K Q} (E : BimoduleExact4 A B) : Prop :=
  ∃ r : BimoduleHom E.M0 A, ∀ u v (a : A.obj u v), r.f u v (E.i.f u v a) = a

/-- Left arrow action on the regular bimodule `A = KQ` at component `(i, j)`. -/
def regL (K : Type) [CommRing K] (Q : FinQuiver) (a : Q.E) (j : Q.V) :
    (QPath Q j (Q.src a) → K) →ₗ[K] (QPath Q j (Q.tgt a) → K) where
  toFun f q := match q.stripHead a with | some p => f p | none => 0
  map_add' f g := by
    funext q
    cases h : q.stripHead a <;> simp [h]
  map_smul' c f := by
    funext q
    cases h : q.stripHead a <;> simp [h]

/-- Right arrow action on the regular bimodule `A = KQ` at component `(i, j)`. -/
def regR (K : Type) [CommRing K] (Q : FinQuiver) (i : Q.V) (b : Q.E) :
    (QPath Q (Q.tgt b) i → K) →ₗ[K] (QPath Q (Q.src b) i → K) where
  toFun f q := match q.stripTail b with | some p => f p | none => 0
  map_add' f g := by
    funext q
    cases h : q.stripTail b <;> simp [h]
  map_smul' c f := by
    funext q
    cases h : q.stripTail b <;> simp [h]

/-- The regular `A`-`A`-bimodule `A = KQ` with `(e_i A e_j) = (QPath Q j i → K)`. -/
def regBimodule (K : Type) [CommRing K] (Q : FinQuiver) : Bimodule K Q where
  obj i j := QPath Q j i → K
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  L := regL K Q
  R := regR K Q
  comm a b f := by
    funext q
    have hcomm : ∀ {u v : Q.V} (q : QPath Q u v),
        (q.stripHead a).bind (QPath.stripTail b) = (q.stripTail b).bind (QPath.stripHead a) := by
      intro u v q
      cases q with
      | nil => rfl
      | cons a' hs' ht' p' =>
        cases p' with
        | nil =>
          simp only [QPath.stripHead, QPath.stripTail]
          by_cases h1 : a' = a <;> by_cases h2 : a' = b
          · subst h1; subst h2; subst hs'; subst ht'; simp [QPath.stripTail, QPath.stripHead]
          · subst h1; subst hs'; simp [h2, QPath.stripTail]
          · subst h2; subst ht'; simp [h1, QPath.stripHead]
          · simp [h1, h2]
        | cons a'' hs'' ht'' p'' =>
          simp only [QPath.stripHead, QPath.stripTail]
          cases hst : QPath.stripTail b (.cons a'' hs'' ht'' p'') with
          | none =>
            by_cases h1 : a' = a
            · subst h1; subst hs'; simpa [Option.bind] using hst
            · simp [h1]
          | some r =>
            by_cases h1 : a' = a
            · subst h1; subst hs'; simpa [QPath.stripHead] using hst
            · simp [QPath.stripHead, h1]
    have h := hcomm q
    simp only [regL, regR, LinearMap.coe_mk, AddHom.coe_mk]
    cases h1 : q.stripHead a with
    | none =>
      cases h2 : q.stripTail b with
      | none => rfl
      | some p2 =>
        simp only [h1, h2, Option.bind] at h
        dsimp only; rw [← h]
    | some p1 =>
      cases h2 : q.stripTail b with
      | none =>
        simp only [h1, h2, Option.bind] at h
        dsimp only; rw [h]
      | some p2 =>
        simp only [h1, h2, Option.bind] at h
        dsimp only; rw [h]
        cases QPath.stripHead a p2 <;> rfl

/-- Left arrow action on the dual bimodule `D(A) = Hom_K(A, K)`. -/
def dualL (K : Type) [CommRing K] (Q : FinQuiver) (a : Q.E) (j : Q.V) :
    (QPath Q (Q.src a) j → K) →ₗ[K] (QPath Q (Q.tgt a) j → K) where
  toFun φ p := φ (p.comp (QPath.arrow a))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Right arrow action on the dual bimodule `D(A) = Hom_K(A, K)`. -/
def dualR (K : Type) [CommRing K] (Q : FinQuiver) (i : Q.V) (b : Q.E) :
    (QPath Q i (Q.tgt b) → K) →ₗ[K] (QPath Q i (Q.src b) → K) where
  toFun φ p := φ (QPath.cons b rfl rfl p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dual `A`-`A`-bimodule `D(A) = Hom_K(A, K)` with `(e_i D(A) e_j) = (QPath Q i j → K)`. -/
def dualBimodule (K : Type) [CommRing K] (Q : FinQuiver) : Bimodule K Q where
  obj i j := QPath Q i j → K
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  L := dualL K Q
  R := dualR K Q
  comm _ _ _ := rfl

/-- Degree-0 cochains `C⁰ = Hom_{A^e}(P₀ ⊗_A D(A) ⊗_A P₀, A)`. -/
abbrev Cochain0 (K : Type) [CommRing K] (Q : FinQuiver) : Type :=
  ∀ i j : Q.V, (QPath Q i j → K) →ₗ[K] (QPath Q j i → K)

/-- Degree-1 cochains `C¹ = Hom_{A^e}((P₁ ⊗_A D(A) ⊗_A P₀) ⊕ (P₀ ⊗_A D(A) ⊗_A P₁), A)`. -/
abbrev Cochain1 (K : Type) [CommRing K] (Q : FinQuiver) : Type :=
  (∀ (a : Q.E) (j : Q.V),
      (QPath Q (Q.src a) j → K) →ₗ[K] (QPath Q j (Q.tgt a) → K)) ×
    (∀ (i : Q.V) (b : Q.E),
      (QPath Q i (Q.tgt b) → K) →ₗ[K] (QPath Q (Q.src b) i → K))

instance instAddCommGroupCochain1 (K : Type) [CommRing K] (Q : FinQuiver) :
    AddCommGroup (Cochain1 K Q) :=
  Prod.instAddCommGroup

/-- Degree-2 cochains `C² = Hom_{A^e}(P₁ ⊗_A D(A) ⊗_A P₁, A)`. -/
abbrev Cochain2 (K : Type) [CommRing K] (Q : FinQuiver) : Type :=
  ∀ (a b : Q.E),
    (QPath Q (Q.src a) (Q.tgt b) → K) →ₗ[K] (QPath Q (Q.src b) (Q.tgt a) → K)

/-- Coboundary differential `d⁰ : C⁰ → C¹`. -/
def diff0 (K : Type) [CommRing K] (Q : FinQuiver) :
    Cochain0 K Q →ₗ[K] Cochain1 K Q where
  toFun f :=
    (fun a j => (regL K Q a j).comp (f (Q.src a) j) - (f (Q.tgt a) j).comp (dualL K Q a j),
     fun i b => (f i (Q.src b)).comp (dualR K Q i b) - (regR K Q i b).comp (f i (Q.tgt b)))
  map_add' _ _ := by
    apply Prod.ext <;> funext _ _ <;> ext _ _ <;> simp [sub_add_sub_comm]
  map_smul' _ _ := by
    apply Prod.ext <;> funext _ _ <;> ext _ _ <;> simp [smul_sub]

/-- Coboundary differential `d¹ : C¹ → C²`. -/
def diff1 (K : Type) [CommRing K] (Q : FinQuiver) :
    Cochain1 K Q →ₗ[K] Cochain2 K Q where
  toFun f a b :=
    ((f.1 a (Q.src b)).comp (dualR K Q (Q.src a) b) -
        (regR K Q (Q.tgt a) b).comp (f.1 a (Q.tgt b))) -
      ((regL K Q a (Q.src b)).comp (f.2 (Q.src a) b) -
        (f.2 (Q.tgt a) b).comp (dualL K Q a (Q.tgt b)))
  map_add' _ _ := by
    funext _ _
    ext _ _
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.add_apply, map_add, sub_add_sub_comm]
  map_smul' _ _ := by
    funext _ _
    ext _ _
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_sub]

/-- `Ext⁰_{A^e}(D(A), A) = ker(d⁰)`. -/
abbrev Ext0 (K : Type) [CommRing K] (Q : FinQuiver) : Type :=
  LinearMap.ker (diff0 K Q)

/-- `Ext¹_{A^e}(D(A), A) = ker(d¹) / im(d⁰)`. -/
abbrev Ext1 (K : Type) [CommRing K] (Q : FinQuiver) : Type :=
  ↥(LinearMap.ker (diff1 K Q)) ⧸
    (LinearMap.range (diff0 K Q)).comap (LinearMap.ker (diff1 K Q)).subtype

/-- `Ext²_{A^e}(D(A), A) = C² / im(d¹)`. -/
abbrev Ext2 (K : Type) [CommRing K] (Q : FinQuiver) : Type :=
  Cochain2 K Q ⧸ LinearMap.range (diff1 K Q)

/-- The `A`-`A`-bimodule extension `M_ω` on `A ⊕ D(A)` determined by a 1-cocycle `ω ∈ ker(d¹)`. -/
def ext1Bimodule (K : Type) [CommRing K] (Q : FinQuiver) (ω : LinearMap.ker (diff1 K Q)) :
    Bimodule K Q where
  obj i j := (regBimodule K Q).obj i j × (dualBimodule K Q).obj i j
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  L a j :=
    { toFun := fun p => (regL K Q a j p.1 + ω.1.1 a j p.2, dualL K Q a j p.2)
      map_add' := fun p q => by
        apply Prod.ext
        · exact (congrArg₂ (· + ·) (map_add _ p.1 q.1) (map_add _ p.2 q.2)).trans
            (add_add_add_comm _ _ _ _)
        · exact map_add _ p.2 q.2
      map_smul' := fun c p => by
        apply Prod.ext
        · exact (congrArg₂ (· + ·) (map_smul _ c p.1) (map_smul _ c p.2)).trans (smul_add _ _ _).symm
        · exact map_smul _ c p.2 }
  R i b :=
    { toFun := fun p => (regR K Q i b p.1 - ω.1.2 i b p.2, dualR K Q i b p.2)
      map_add' := fun p q => by
        apply Prod.ext
        · exact (congrArg₂ (· - ·) (map_add _ p.1 q.1) (map_add _ p.2 q.2)).trans
            (sub_add_sub_comm _ _ _ _).symm
        · exact map_add _ p.2 q.2
      map_smul' := fun c p => by
        apply Prod.ext
        · exact (congrArg₂ (· - ·) (map_smul _ c p.1) (map_smul _ c p.2)).trans (smul_sub _ _ _).symm
        · exact map_smul _ c p.2 }
  comm a b p := by
    apply Prod.ext
    · funext q
      have hreg := congrFun ((regBimodule K Q).comm a b p.1) q
      have hcoc := congrFun (LinearMap.congr_fun (congrFun (congrFun ω.2 a) b) p.2) q
      simp only [diff1, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hcoc
      change regL K Q a (Q.src b) (regR K Q (Q.src a) b p.1 - ω.1.2 (Q.src a) b p.2) q +
          ω.1.1 a (Q.src b) (dualR K Q (Q.src a) b p.2) q =
        regR K Q (Q.tgt a) b (regL K Q a (Q.tgt b) p.1 + ω.1.1 a (Q.tgt b) p.2) q -
          ω.1.2 (Q.tgt a) b (dualL K Q a (Q.tgt b) p.2) q
      rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply]
      have hreg' : regL K Q a (Q.src b) (regR K Q (Q.src a) b p.1) q =
          regR K Q (Q.tgt a) b (regL K Q a (Q.tgt b) p.1) q := hreg
      rw [hreg']
      have hdiff : ∀ x y1 y2 y3 y4 : K, (y1 - y2) - (y3 - y4) = 0 →
          (x - y3) + y1 = (x + y2) - y4 := by
        intro x y1 y2 y3 y4 h
        have h' : y1 - y2 = y3 - y4 := sub_eq_zero.mp h
        have h'' : y1 + y4 = y2 + y3 := by
          have := congrArg (· + (y2 + y4)) h'
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        have h''' := congrArg (fun t => x + t - y3 - y4) h''
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h'''
      exact hdiff _ _ _ _ _ hcoc
    · funext q
      rfl

/-- The canonical short exact sequence `0 → A → M_ω → D(A) → 0` associated to a 1-cocycle `ω`. -/
def ext1ShortExact (K : Type) [CommRing K] (Q : FinQuiver) (ω : LinearMap.ker (diff1 K Q)) :
    BimoduleShortExact (regBimodule K Q) (dualBimodule K Q) where
  mid := ext1Bimodule K Q ω
  i :=
    { f := fun _ _ => LinearMap.inl K _ _
      map_L := fun a j x => by
        let x' : QPath Q j (Q.src a) → K := x
        apply Prod.ext
        · change regL K Q a j x' = regL K Q a j x' + ω.1.1 a j 0; simp
        · change 0 = dualL K Q a j 0; simp
      map_R := fun i b x => by
        let x' : QPath Q (Q.tgt b) i → K := x
        apply Prod.ext
        · change regR K Q i b x' = regR K Q i b x' - ω.1.2 i b 0; simp
        · change 0 = dualR K Q i b 0; simp }
  p :=
    { f := fun _ _ => LinearMap.snd K _ _
      map_L := fun _ _ _ => rfl
      map_R := fun _ _ _ => rfl }
  i_inj := fun _ _ _ _ h => congrArg Prod.fst h
  exact := fun _ _ x =>
    ⟨fun hx => ⟨x.1, Prod.ext rfl hx.symm⟩, fun ⟨a, ha⟩ => by rw [← ha]; rfl⟩
  p_surj := fun _ _ b => ⟨(0, b), rfl⟩

/-- The 2-arrow Kronecker quiver `0 ⇉ 1`. -/
def kroneckerQuiver : FinQuiver where
  V := Fin 2
  E := Fin 2
  fintypeV := inferInstance
  decEqV := inferInstance
  fintypeE := inferInstance
  decEqE := inferInstance
  src _ := 0
  tgt _ := 1

/-- Main theorem for MathOverflow 285479: exact classification of `Ext^i_{A^e}(D(A), A)`
(`i = 0, 1, 2`) and explicit canonical non-split bimodule exact sequences connecting `A` and
`D(A)` for all finite tree quivers (in particular all Dynkin quivers `Aₙ`, `Dₙ`, `E₆`, `E₇`,
`E₈` with arbitrary orientations) and the Kronecker quiver, over an arbitrary commutative
ring `K`. -/
theorem main :
    -- (1) Faithful correspondence: a 1-cocycle's bimodule short exact sequence splits iff its
    --     class vanishes in `Ext¹_{A^e}(D(A), A)`.
    (∀ (K : Type) [CommRing K] (Q : FinQuiver) (ω : LinearMap.ker (diff1 K Q)),
      (ext1ShortExact K Q ω).Splits ↔
        Submodule.Quotient.mk (p := (LinearMap.range (diff0 K Q)).comap
          (LinearMap.ker (diff1 K Q)).subtype) ω = 0) ∧
    -- (2) Type A₁ (`|Q₀| = 1`): `Ext⁰ ≃ₗ[K] K`, `Ext¹ = 0`, `Ext² = 0`.
    (∀ (K : Type) [CommRing K] (Q : FinQuiver),
      IsTreeQuiver Q → Fintype.card Q.V = 1 →
      Nonempty (Ext0 K Q ≃ₗ[K] K) ∧ Subsingleton (Ext1 K Q) ∧ Subsingleton (Ext2 K Q)) ∧
    -- (3) Type Aₙ (`n ≥ 2`, arbitrary orientation): `Ext⁰ = 0`, `Ext¹ ≃ₗ[K] K`, `Ext² = 0`,
    --     and an explicit canonical 1-cocycle `ω` whose bimodule short exact sequence
    --     `0 → A → M_ω → D(A) → 0` generates `Ext¹` and is non-split when `K` is nontrivial.
    (∀ (K : Type) [CommRing K] (Q : FinQuiver),
      IsTreeQuiver Q → 2 ≤ Fintype.card Q.V → (∀ v : Q.V, vertexDeg Q v ≤ 2) →
      Subsingleton (Ext0 K Q) ∧
      Nonempty (Ext1 K Q ≃ₗ[K] K) ∧
      Subsingleton (Ext2 K Q) ∧
      ∃ ω : LinearMap.ker (diff1 K Q),
        (∀ x : Ext1 K Q, ∃ c : K, x = c • Submodule.Quotient.mk ω) ∧
        (Nontrivial K → ¬ (ext1ShortExact K Q ω).Splits)) ∧
    -- (4) General branching trees (all `Dₙ`, `E₆`, `E₇`, `E₈`, and any tree with a vertex of
    --     degree `≥ 3`): `Ext⁰ = 0` and `Ext¹ = 0`.
    (∀ (K : Type) [CommRing K] (Q : FinQuiver),
      IsTreeQuiver Q → (∃ v : Q.V, 3 ≤ vertexDeg Q v) →
      Subsingleton (Ext0 K Q) ∧ Subsingleton (Ext1 K Q)) ∧
    -- (5) Unique trivalent vertex trees (covering all Dynkin types `Dₙ` (`n ≥ 4`), `E₆`, `E₇`,
    --     `E₈` with arbitrary orientations): `Ext⁰ = 0`, `Ext¹ = 0`, `Ext² ≃ₗ[K] K`, and a
    --     canonical 4-term exact sequence `0 → A → M₀ → M₁ → D(A) → 0` of `A`-`A`-bimodules
    --     with no left bimodule retraction when `K` is nontrivial.
    (∀ (K : Type) [CommRing K] (Q : FinQuiver),
      IsTreeQuiver Q →
      (∃ v₀ : Q.V, vertexDeg Q v₀ = 3 ∧ ∀ v : Q.V, v ≠ v₀ → vertexDeg Q v ≤ 2) →
      Subsingleton (Ext0 K Q) ∧
      Subsingleton (Ext1 K Q) ∧
      Nonempty (Ext2 K Q ≃ₗ[K] K) ∧
      ∃ E : BimoduleExact4 (regBimodule K Q) (dualBimodule K Q),
        Nontrivial K → ¬ E.HasLeftRetraction) ∧
    -- (6) Kronecker quiver (`0 ⇉ 1`): `Ext⁰ = 0`, `Ext¹ ≃ₗ[K] K³`, `Ext² ≃ₗ[K] K⁵`.
    (∀ (K : Type) [CommRing K],
      Subsingleton (Ext0 K kroneckerQuiver) ∧
      Nonempty (Ext1 K kroneckerQuiver ≃ₗ[K] (Fin 3 → K)) ∧
      Nonempty (Ext2 K kroneckerQuiver ≃ₗ[K] (Fin 5 → K))) := by
  sorry

end OMA.S_mo_285479
