import Mathlib.Logic.Basic

/-!
# MathOverflow 380605: Trivial Morphism Between Local Cohomology Groups

Formalization of the two local cohomology questions for Schubert cell stratifications
(cf. Kempf, *The Grothendieck–Cousin complex of an induced representation*, Lemma 12.6):

1. **Kempf's Support Argument (`l(w) = l(v) + 1`, i.e., `c_v = c_w + 1`, with `C(v) ⊄ X(w)`)**:
   For a stratified space `(X, T, S)` (modeling the flag variety `G/B` stratified by Schubert cells
   `C(w)` with closures `X(w)`) and any local cohomology theory `H^i_Z(U)` satisfying excision,
   pushforward along closed inclusions, direct-sum projection on disjoint closed unions, and
   naturality of the connecting homomorphism `δ` for triples of closed subsets, the
   Grothendieck–Cousin differential component
   `d_{w,v} : H^{c_w}_{C(w)}(X \ Z_{c_w + 1}) → H^{c_v}_{C(v)}(X \ Z_{c_v + 1})`
   vanishes whenever `C(v) ⊄ X(w)`.
2. **Equal Codimension (`c_w = c_v`, `v ≠ w`)**:
   - At `i = c_w = c_v`: the intersection `X(w) ∩ X(v)` lies inside the higher-codimension stratum
     `Z_{c_w + 1}`; hence whenever local cohomology vanishes below the codimension of the support
     (`H^{c_w}_Y(X) = 0` for closed `Y ⊆ Z_{c_w + 1}`), every morphism
     `H^{c_w}_{X(w)}(X) → H^{c_w}_{X(v)}(X)` factoring through `H^{c_w}_{X(w) ∩ X(v)}(X)` vanishes
     identically, and the restriction-projection composite
     `H^{c_w}_{X(w)}(X) → H^{c_w}_{C(w) ∪ C(v)}(X \ Z_{c_w + 1}) → H^{c_w}_{C(v)}(X \ Z_{c_w + 1})`
     also vanishes identically.
   - For general `i > c_w`: this fails in general; we exhibit an explicit 3-point stratified space
     (two codimension-0 cells meeting in a codimension-1 closed point) and a local cohomology
     model satisfying all axioms and codimension vanishing (`H^0_Y = 0` for `Y ⊆ Z_1`) for which
     the canonical comparison morphisms `H^1_{X(w) ∩ X(v)}(X) → H^1_{X(w)}(X)` and
     `H^1_{X(w) ∩ X(v)}(X) → H^1_{X(v)}(X)` induce a **nonzero** morphism
     `H^1_{X(w)}(X) → H^1_{X(v)}(X)`.
-/

namespace OMA.S_mo_380605

/-- Subset inclusion for predicates on `X`. -/
abbrev Sub (X : Type) (A B : X → Prop) : Prop :=
  ∀ x : X, A x → B x

/-- Union of two subsets of `X`. -/
abbrev Union {X : Type} (A B : X → Prop) : X → Prop :=
  fun x => A x ∨ B x

/-- Intersection of two subsets of `X`. -/
abbrev Inter {X : Type} (A B : X → Prop) : X → Prop :=
  fun x => A x ∧ B x

/-- Set difference `A \ B`. -/
abbrev Diff {X : Type} (A B : X → Prop) : X → Prop :=
  fun x => A x ∧ ¬ B x

/-- Disjointness of two subsets of `X`. -/
abbrev Disj {X : Type} (A B : X → Prop) : Prop :=
  ∀ x : X, ¬ (A x ∧ B x)

/-- A topological space specified by its closed subsets. -/
structure ClosedSpace (X : Type) where
  IsClosed : (X → Prop) → Prop
  closed_empty : IsClosed (fun _ => False)
  closed_union : ∀ {A B : X → Prop}, IsClosed A → IsClosed B → IsClosed (Union A B)
  closed_inter : ∀ {A B : X → Prop}, IsClosed A → IsClosed B → IsClosed (Inter A B)

/-- Open subsets of a `ClosedSpace`: complements of closed subsets. -/
abbrev IsOpen {X : Type} (T : ClosedSpace X) (U : X → Prop) : Prop :=
  T.IsClosed (fun x => ¬ U x)

/-- A subset `Z ⊆ U` is closed in `U` if `Z = K ∩ U` for some closed subset `K` of `X`. -/
abbrev IsClosedIn {X : Type} (T : ClosedSpace X) (Z U : X → Prop) : Prop :=
  Sub X Z U ∧ ∃ K : X → Prop, T.IsClosed K ∧ ∀ x : X, Z x ↔ (K x ∧ U x)

/-- A Schubert-type cell stratification of `(X, T)` with codimension filtration
    `Z_p = ⋃_{codim u ≥ p} cl u`. -/
structure CellStratification (X : Type) (T : ClosedSpace X) where
  Idx : Type
  codim : Idx → Nat
  cell : Idx → (X → Prop)
  cl : Idx → (X → Prop)
  cl_closed : ∀ w : Idx, T.IsClosed (cl w)
  cell_sub_cl : ∀ w : Idx, Sub X (cell w) (cl w)
  boundary_codim : ∀ (w : Idx) (x : X), cl w x → ¬ cell w x →
    ∃ u : Idx, codim w + 1 ≤ codim u ∧ cl u x
  cell_disj_higher : ∀ (w u : Idx), codim w + 1 ≤ codim u → Disj (cell w) (cl u)
  cell_disj : ∀ {v w : Idx}, codim v = codim w → v ≠ w → Disj (cell v) (cell w)
  cl_cell_dichotomy : ∀ (v w : Idx), (∃ x : X, cell v x ∧ cl w x) → Sub X (cell v) (cl w)
  stratum_closed : ∀ p : Nat,
    T.IsClosed (fun x => ∃ u : Idx, p ≤ codim u ∧ cl u x)
  stratum_without_closed : ∀ (p : Nat) (v : Idx),
    T.IsClosed (fun x => ∃ u : Idx, p ≤ codim u ∧ u ≠ v ∧ cl u x)

/-- The `p`-th closed codimension stratum `Z_p = ⋃_{codim u ≥ p} cl u`. -/
abbrev stratum {X : Type} {T : ClosedSpace X} (S : CellStratification X T) (p : Nat) : X → Prop :=
  fun x => ∃ u : S.Idx, p ≤ S.codim u ∧ S.cl u x

/-- The complement open set `U_p = X \ Z_p`. -/
abbrev openCompl {X : Type} {T : ClosedSpace X} (S : CellStratification X T) (p : Nat) : X → Prop :=
  fun x => ¬ stratum S p x

/-- An abelian group (minimal additive structure for local cohomology groups). -/
structure AbGroup where
  Carrier : Type
  zero : Carrier

/-- A zero-preserving homomorphism between abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero

/-- Axiomatic Grothendieck local cohomology functor `H^i_Z(U)` for a space `(X, T)` with
    a fixed abelian sheaf, encoding functorial pushforward along closed inclusions,
    restriction and excision on open subsets, direct-sum projection on disjoint closed unions,
    and naturality of the connecting homomorphism `δ` for triples of closed subsets. -/
structure LocalCohomology (X : Type) (T : ClosedSpace X) where
  H : Nat → (X → Prop) → (X → Prop) → AbGroup
  push : ∀ (i : Nat) {Z₁ Z₂ U : X → Prop},
    IsClosedIn T Z₁ U → IsClosedIn T Z₂ U → Sub X Z₁ Z₂ → AbHom (H i Z₁ U) (H i Z₂ U)
  push_comp : ∀ (i : Nat) {Z₁ Z₂ Z₃ U : X → Prop}
    (h₁ : IsClosedIn T Z₁ U) (h₂ : IsClosedIn T Z₂ U) (h₃ : IsClosedIn T Z₃ U)
    (h₁₂ : Sub X Z₁ Z₂) (h₂₃ : Sub X Z₂ Z₃) (x : (H i Z₁ U).Carrier),
    (push i h₂ h₃ h₂₃).toFun ((push i h₁ h₂ h₁₂).toFun x) =
      (push i h₁ h₃ (fun t ht => h₂₃ t (h₁₂ t ht))).toFun x
  res : ∀ (i : Nat) {Z U V : X → Prop},
    IsOpen T U → IsOpen T V → Sub X V U →
    IsClosedIn T Z U → AbHom (H i Z U) (H i (Inter Z V) V)
  excInv : ∀ (i : Nat) {Z U V : X → Prop},
    IsOpen T U → IsOpen T V → Sub X V U →
    IsClosedIn T Z U → Sub X Z V → AbHom (H i (Inter Z V) V) (H i Z U)
  res_excInv : ∀ (i : Nat) {Z U V : X → Prop}
    (hU : IsOpen T U) (hV : IsOpen T V) (hVU : Sub X V U)
    (hZ : IsClosedIn T Z U) (hZV : Sub X Z V) (x : (H i (Inter Z V) V).Carrier),
    (res i hU hV hVU hZ).toFun ((excInv i hU hV hVU hZ hZV).toFun x) = x
  prRight : ∀ (i : Nat) {Z₁ Z₂ U : X → Prop},
    IsClosedIn T Z₁ U → IsClosedIn T Z₂ U → Disj Z₁ Z₂ →
    AbHom (H i (Union Z₁ Z₂) U) (H i Z₂ U)
  prRight_pushLeft : ∀ (i : Nat) {Z₁ Z₂ U : X → Prop}
    (h₁ : IsClosedIn T Z₁ U) (h₂ : IsClosedIn T Z₂ U) (hd : Disj Z₁ Z₂)
    (hu : IsClosedIn T (Union Z₁ Z₂) U) (x : (H i Z₁ U).Carrier),
    (prRight i h₁ h₂ hd).toFun ((push i h₁ hu (fun _ hx => Or.inl hx)).toFun x) =
      (H i Z₂ U).zero
  delta : ∀ (i : Nat) {Y Z U : X → Prop},
    IsClosedIn T Y U → IsClosedIn T Z U → Sub X Y Z →
    AbHom (H i (Diff Z Y) (Diff U Y)) (H (i + 1) Y U)
  delta_nat : ∀ (i : Nat) {Y₁ Z₁ Y₂ Z₂ U : X → Prop}
    (hY₁ : IsClosedIn T Y₁ U) (hZ₁ : IsClosedIn T Z₁ U) (h₁ : Sub X Y₁ Z₁)
    (hY₂ : IsClosedIn T Y₂ U) (hZ₂ : IsClosedIn T Z₂ U) (h₂ : Sub X Y₂ Z₂)
    (hY : Sub X Y₁ Y₂) (_hZ : Sub X Z₁ Z₂)
    (hD₁₀ : IsClosedIn T (Diff Z₁ Y₁) (Diff U Y₁))
    (hD₁ : IsClosedIn T (Diff Z₁ Y₁) (Diff U Y₂))
    (hD₂ : IsClosedIn T (Diff Z₂ Y₂) (Diff U Y₂))
    (hD : Sub X (Diff Z₁ Y₁) (Diff Z₂ Y₂))
    (hOpen₁ : IsOpen T (Diff U Y₁)) (hOpen₂ : IsOpen T (Diff U Y₂))
    (hU : Sub X (Diff U Y₂) (Diff U Y₁))
    (hInter : Inter (Diff Z₁ Y₁) (Diff U Y₂) = Diff Z₁ Y₁)
    (x : (H i (Diff Z₁ Y₁) (Diff U Y₁)).Carrier),
    (push (i + 1) hY₁ hY₂ hY).toFun ((delta i hY₁ hZ₁ h₁).toFun x) =
      (delta i hY₂ hZ₂ h₂).toFun
        ((push i hD₁ hD₂ hD).toFun
          (hInter ▸ (res i hOpen₁ hOpen₂ hU hD₁₀).toFun x))

/-- **Main Theorem (MathOverflow 380605)**:
    1. **Kempf's Support Argument (`c_v = c_w + 1`, `C(v) ⊄ X(w)`)**:
       For any stratified space `(X, T, S)` and local cohomology `L`, if `S.codim v = S.codim w + 1`
       and `¬ Sub X (S.cell v) (S.cl w)`, then `S.cell v` is disjoint from `S.cl w`, and the
       Grothendieck–Cousin differential component from `H^{c_w}_{C(w)}(U_{c_w + 1})` to
       `H^{c_v}_{C(v)}(U_{c_v + 1})` is identically zero.
    2. **Equal Codimension (`c_w = c_v`, `v ≠ w`)**:
       - `S.cl w ∩ S.cl v ⊆ stratum S (S.codim w + 1)`.
       - If local cohomology vanishes at degree `c_w` on all closed subsets of
         `stratum S (S.codim w + 1)`, then every morphism `H^{c_w}_{X(w)}(X) → H^{c_w}_{X(v)}(X)`
         factoring through `H^{c_w}_{X(w) ∩ X(v)}(X)` is identically zero, and the
         restriction-projection composite
         `H^{c_w}_{X(w)}(X) → H^{c_w}_{C(w) ∪ C(v)}(U_{c_w + 1}) → H^{c_w}_{C(v)}(U_{c_w + 1})`
         is also identically zero.
    3. **Non-triviality for `i > c_w`**:
       There exists a stratified space `(X, T, S)`, a local cohomology theory `L` satisfying
       codimension vanishing on `stratum S 1` at degree `0`, and distinct cells `w ≠ v` with
       `S.codim w = S.codim v = 0`, such that the canonical comparison morphisms
       `H^1_{X(w) ∩ X(v)}(X) → H^1_{X(w)}(X)` and `H^1_{X(w) ∩ X(v)}(X) → H^1_{X(v)}(X)`
       induce a **nonzero** morphism `H^1_{X(w)}(X) → H^1_{X(v)}(X)`. -/
theorem main :
    (∀ (X : Type) (T : ClosedSpace X) (S : CellStratification X T) (L : LocalCohomology X T)
       (v w : S.Idx),
      S.codim v = S.codim w + 1 →
      ¬ Sub X (S.cell v) (S.cl w) →
      Disj (S.cell v) (S.cl w) ∧
      ∃ (hCw : IsClosedIn T (S.cell w) (openCompl S (S.codim w + 1)))
        (hSp : IsClosedIn T (Diff (stratum S (S.codim w)) (stratum S (S.codim w + 1)))
          (openCompl S (S.codim w + 1)))
        (hY2 : IsClosedIn T (Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2)))
          (openCompl S (S.codim w + 2)))
        (hZ2 : IsClosedIn T (Diff (stratum S (S.codim w)) (stratum S (S.codim w + 2)))
          (openCompl S (S.codim w + 2)))
        (hRest : IsClosedIn T
          (Diff (Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2))) (S.cell v))
          (openCompl S (S.codim w + 2)))
        (hCv : IsClosedIn T (S.cell v) (openCompl S (S.codim w + 2)))
        (hDisj : Disj (Diff (Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2)))
          (S.cell v)) (S.cell v))
        (hEq : Union (Diff (Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2)))
          (S.cell v)) (S.cell v) =
          Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2)))
        (hSub1 : Sub X (S.cell w) (Diff (stratum S (S.codim w)) (stratum S (S.codim w + 1))))
        (hSub2 : Sub X (Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2)))
          (Diff (stratum S (S.codim w)) (stratum S (S.codim w + 2))))
        (hOpenEq : Diff (openCompl S (S.codim w + 2))
          (Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2))) =
          openCompl S (S.codim w + 1))
        (hDiffEq : Diff (Diff (stratum S (S.codim w)) (stratum S (S.codim w + 2)))
          (Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2))) =
          Diff (stratum S (S.codim w)) (stratum S (S.codim w + 1))),
        ∀ x : (L.H (S.codim w) (S.cell w) (openCompl S (S.codim w + 1))).Carrier,
          (L.prRight (S.codim w + 1) hRest hCv hDisj).toFun
            (hEq.symm ▸ (L.delta (S.codim w) hY2 hZ2 hSub2).toFun
              (hDiffEq.symm ▸ hOpenEq.symm ▸
                (L.push (S.codim w) hCw hSp hSub1).toFun x)) =
            (L.H (S.codim w + 1) (S.cell v) (openCompl S (S.codim w + 2))).zero) ∧
    (∀ (X : Type) (T : ClosedSpace X) (S : CellStratification X T) (L : LocalCohomology X T)
       (v w : S.Idx),
      S.codim v = S.codim w →
      v ≠ w →
      Sub X (Inter (S.cl w) (S.cl v)) (stratum S (S.codim w + 1)) ∧
      ((∀ (Y : X → Prop), T.IsClosed Y → Sub X Y (stratum S (S.codim w + 1)) →
          ∀ y : (L.H (S.codim w) Y (fun _ => True)).Carrier,
            y = (L.H (S.codim w) Y (fun _ => True)).zero) →
        (∀ (f : AbHom (L.H (S.codim w) (S.cl w) (fun _ => True))
              (L.H (S.codim w) (Inter (S.cl w) (S.cl v)) (fun _ => True)))
           (g : AbHom (L.H (S.codim w) (Inter (S.cl w) (S.cl v)) (fun _ => True))
              (L.H (S.codim w) (S.cl v) (fun _ => True)))
           (x : (L.H (S.codim w) (S.cl w) (fun _ => True)).Carrier),
          g.toFun (f.toFun x) = (L.H (S.codim w) (S.cl v) (fun _ => True)).zero)) ∧
      ∃ (hCw : IsClosedIn T (S.cell w) (openCompl S (S.codim w + 1)))
        (hCv : IsClosedIn T (S.cell v) (openCompl S (S.codim w + 1)))
        (hDisj : Disj (S.cell w) (S.cell v))
        (hU : IsClosedIn T (Union (S.cell w) (S.cell v)) (openCompl S (S.codim w + 1)))
        (hOpenX : IsOpen T (fun _ => True))
        (hOpenU : IsOpen T (openCompl S (S.codim w + 1)))
        (hClw : IsClosedIn T (S.cl w) (fun _ => True))
        (hInter : Inter (S.cl w) (openCompl S (S.codim w + 1)) = S.cell w),
        ∀ x : (L.H (S.codim w) (S.cl w) (fun _ => True)).Carrier,
          (L.prRight (S.codim w) hCw hCv hDisj).toFun
            ((L.push (S.codim w) hCw hU (fun _ hx => Or.inl hx)).toFun
              (hInter ▸ (L.res (S.codim w) hOpenX hOpenU (fun _ _ => trivial) hClw).toFun x)) =
            (L.H (S.codim w) (S.cell v) (openCompl S (S.codim w + 1))).zero) ∧
    (∃ (X : Type) (T : ClosedSpace X) (S : CellStratification X T) (L : LocalCohomology X T)
       (v w : S.Idx),
      S.codim v = 0 ∧ S.codim w = 0 ∧ v ≠ w ∧
      (∀ (Y : X → Prop), T.IsClosed Y → Sub X Y (stratum S 1) →
        ∀ y : (L.H 0 Y (fun _ => True)).Carrier,
          y = (L.H 0 Y (fun _ => True)).zero) ∧
      ∃ (φ : AbHom (L.H 1 (S.cl w) (fun _ => True)) (L.H 1 (S.cl v) (fun _ => True)))
        (hI : IsClosedIn T (Inter (S.cl w) (S.cl v)) (fun _ => True))
        (hW : IsClosedIn T (S.cl w) (fun _ => True))
        (hV : IsClosedIn T (S.cl v) (fun _ => True)),
        (∀ y : (L.H 1 (Inter (S.cl w) (S.cl v)) (fun _ => True)).Carrier,
          φ.toFun ((L.push 1 hI hW (fun _ h => h.1)).toFun y) =
            (L.push 1 hI hV (fun _ h => h.2)).toFun y) ∧
        ∃ x : (L.H 1 (S.cl w) (fun _ => True)).Carrier,
          φ.toFun x ≠ (L.H 1 (S.cl v) (fun _ => True)).zero) := by
  sorry

end OMA.S_mo_380605
