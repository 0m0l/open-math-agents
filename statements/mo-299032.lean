import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Hochschild Homology and Chern Character for Ginzburg DG-Algebras of Quivers with Potential

This file formalizes from first principles:
1. Finite quivers with potential `(Q, W)` and their Ginzburg differential graded algebras `Γ(Q, W)`
   over an arbitrary commutative ring `k` (with degree-0 arrows `a`, degree-1 reverse arrows `a*`,
   degree-2 vertex loops `t_v`, cyclic derivatives `∂_a W`, and graded derivation `d`).
2. Down-to-earth computation of the 0-th Hochschild homology `HH₀(Γ(Q, W))` directly as the
   quotient of `Γ₀ = kQ` by commutators `[Γ₀, Γ₀]` and internal boundaries `im(d₁)`, its canonical
   isomorphism with the cocentre `J(Q, W) / [J(Q, W), J(Q, W)]` of the Jacobian algebra
   `J(Q, W) = H₀(Γ(Q, W))`, vanishing of non-cyclic paths, cyclic-shift invariance, and the
   explicit isomorphism `HH₀(Γ(Q, 0)) ≃ (Fin Q.nV → k)` for acyclic quivers.
3. The Hattori-Stallings / Dennis trace Chern character on finitely generated projective
   `Γ₀`-modules (`ProjRep`) and bounded projective complexes (`PerfComplex`, including the 4-term
   3-Calabi-Yau projective resolution `vertexSimpleRes` of each vertex simple `S_v ∈ D_fd(Γ)`),
   with explicit closed formulas for rank-1 vertex projectives `P_v` and vertex simples `S_v`.
4. Concrete witnesses over `ℤ`: the `A₂` quiver (non-vanishing `ch(S_0) = -[e_1]`, `ch(S_1) = [e_0]`)
   and the 3-loop quiver with cubic superpotential `W = xyz - xzy` (recovering the commuting
   relations `∂_x W = yz - zy`, `∂_y W = zx - xz`, `∂_z W = xy - yx` and `ch(S_0) = 0`).
-/

namespace OMA.S_mo_299032

/-! ### Section 1: Finite Quivers, Extended Graded Quivers, and Paths -/

/-- A finite quiver with `nV` vertices and `nA` arrows. -/
structure Quiver where
  nV : ℕ
  nA : ℕ
  src : Fin nA → Fin nV
  tgt : Fin nA → Fin nV

/-- Generators of the extended graded quiver `Q̃` of a Ginzburg dg-algebra:
    original arrows in homological degree 0, reverse arrows in degree 1, loops in degree 2. -/
inductive ExtArrow (Q : Quiver) where
  | orig (a : Fin Q.nA)
  | rev (a : Fin Q.nA)
  | loop (v : Fin Q.nV)
  deriving DecidableEq

/-- Source vertex of an extended arrow. -/
def ExtArrow.src {Q : Quiver} : ExtArrow Q → Fin Q.nV
  | .orig a => Q.src a
  | .rev a => Q.tgt a
  | .loop v => v

/-- Target vertex of an extended arrow. -/
def ExtArrow.tgt {Q : Quiver} : ExtArrow Q → Fin Q.nV
  | .orig a => Q.tgt a
  | .rev a => Q.src a
  | .loop v => v

/-- Homological degree of an extended arrow (`0`, `1`, or `2`). -/
def ExtArrow.deg {Q : Quiver} : ExtArrow Q → ℕ
  | .orig _ => 0
  | .rev _ => 1
  | .loop _ => 2

/-- Boolean check that a list of extended arrows forms a composable path starting at `u`
    (left-to-right composition: `e₁` followed by `e₂` requires `e₁.tgt = e₂.src`). -/
def validExtArrows (Q : Quiver) : Fin Q.nV → List (ExtArrow Q) → Bool
  | _, [] => true
  | u, e :: es => (e.src == u) && validExtArrows Q e.tgt es

/-- Target vertex of a list of extended arrows starting at `u`. -/
def extArrowsTgt (Q : Quiver) : Fin Q.nV → List (ExtArrow Q) → Fin Q.nV
  | u, [] => u
  | _, e :: es => extArrowsTgt Q e.tgt es

/-- A valid path in the extended graded quiver `Q̃`. -/
structure ExtPath (Q : Quiver) where
  src : Fin Q.nV
  arrows : List (ExtArrow Q)
  valid : validExtArrows Q src arrows = true
  deriving DecidableEq

/-- Target vertex of an extended path. -/
def ExtPath.tgt {Q : Quiver} (p : ExtPath Q) : Fin Q.nV :=
  extArrowsTgt Q p.src p.arrows

/-- Homological degree of an extended path (sum of arrow degrees). -/
def ExtPath.deg {Q : Quiver} (p : ExtPath Q) : ℕ :=
  (p.arrows.map ExtArrow.deg).sum

/-- Trivial (length-0) path at vertex `v`, corresponding to the idempotent `e_v`. -/
def ExtPath.nil {Q : Quiver} (v : Fin Q.nV) : ExtPath Q :=
  ⟨v, [], rfl⟩

/-- Length-1 path consisting of a single extended arrow. -/
def ExtPath.ofArrow {Q : Quiver} (e : ExtArrow Q) : ExtPath Q :=
  ⟨e.src, [e], by simp [validExtArrows]⟩

/-- Concatenation of two valid extended paths if `p.tgt = q.src`. -/
def ExtPath.mul {Q : Quiver} (p q : ExtPath Q) : Option (ExtPath Q) :=
  if h : p.tgt = q.src then
    some ⟨p.src, p.arrows ++ q.arrows, by
      have aux : ∀ (u : Fin Q.nV) (l₁ l₂ : List (ExtArrow Q)),
          validExtArrows Q u l₁ = true →
          validExtArrows Q (extArrowsTgt Q u l₁) l₂ = true →
          validExtArrows Q u (l₁ ++ l₂) = true := by
        intro u l₁ l₂ h₁ h₂
        induction l₁ generalizing u with
        | nil => exact h₂
        | cons e es ih =>
          simp only [validExtArrows, Bool.and_eq_true, beq_iff_eq] at h₁
          simp only [extArrowsTgt] at h₂
          simp only [List.cons_append, validExtArrows, Bool.and_eq_true, beq_iff_eq]
          exact ⟨h₁.1, ih e.tgt h₁.2 h₂⟩
      have h' : extArrowsTgt Q p.src p.arrows = q.src := h
      exact aux p.src p.arrows q.arrows p.valid (h'.symm ▸ q.valid)⟩
  else none

/-- Boolean check that a list of original arrows forms a composable degree-0 path starting at `u`. -/
def validDeg0Arrows (Q : Quiver) : Fin Q.nV → List (Fin Q.nA) → Bool
  | _, [] => true
  | u, a :: as => (Q.src a == u) && validDeg0Arrows Q (Q.tgt a) as

/-- Target vertex of a list of degree-0 arrows starting at `u`. -/
def deg0ArrowsTgt (Q : Quiver) : Fin Q.nV → List (Fin Q.nA) → Fin Q.nV
  | u, [] => u
  | _, a :: as => deg0ArrowsTgt Q (Q.tgt a) as

/-- A valid path in the underlying degree-0 quiver `Q`. -/
structure Deg0Path (Q : Quiver) where
  src : Fin Q.nV
  arrows : List (Fin Q.nA)
  valid : validDeg0Arrows Q src arrows = true
  deriving DecidableEq

/-- Target vertex of a degree-0 path. -/
def Deg0Path.tgt {Q : Quiver} (p : Deg0Path Q) : Fin Q.nV :=
  deg0ArrowsTgt Q p.src p.arrows

/-- Trivial degree-0 path `e_v`. -/
def Deg0Path.nil {Q : Quiver} (v : Fin Q.nV) : Deg0Path Q :=
  ⟨v, [], rfl⟩

/-- Single degree-0 arrow path. -/
def Deg0Path.ofArrow {Q : Quiver} (a : Fin Q.nA) : Deg0Path Q :=
  ⟨Q.src a, [a], by simp [validDeg0Arrows]⟩

/-- Concatenation of two degree-0 paths when `p.tgt = q.src`. -/
def Deg0Path.mul {Q : Quiver} (p q : Deg0Path Q) : Option (Deg0Path Q) :=
  if h : p.tgt = q.src then
    some ⟨p.src, p.arrows ++ q.arrows, by
      have aux : ∀ (u : Fin Q.nV) (l₁ l₂ : List (Fin Q.nA)),
          validDeg0Arrows Q u l₁ = true →
          validDeg0Arrows Q (deg0ArrowsTgt Q u l₁) l₂ = true →
          validDeg0Arrows Q u (l₁ ++ l₂) = true := by
        intro u l₁ l₂ h₁ h₂
        induction l₁ generalizing u with
        | nil => exact h₂
        | cons a as ih =>
          simp only [validDeg0Arrows, Bool.and_eq_true, beq_iff_eq] at h₁
          simp only [deg0ArrowsTgt] at h₂
          simp only [List.cons_append, validDeg0Arrows, Bool.and_eq_true, beq_iff_eq]
          exact ⟨h₁.1, ih (Q.tgt a) h₁.2 h₂⟩
      have h' : deg0ArrowsTgt Q p.src p.arrows = q.src := h
      exact aux p.src p.arrows q.arrows p.valid (h'.symm ▸ q.valid)⟩
  else none

/-- Canonical embedding of a degree-0 path into the extended graded quiver `Q̃`. -/
def Deg0Path.toExt {Q : Quiver} (p : Deg0Path Q) : ExtPath Q :=
  ⟨p.src, p.arrows.map ExtArrow.orig, by
    have aux : ∀ (u : Fin Q.nV) (l : List (Fin Q.nA)),
        validDeg0Arrows Q u l = true →
        validExtArrows Q u (l.map ExtArrow.orig) = true := by
      intro u l h
      induction l generalizing u with
      | nil => rfl
      | cons a as ih =>
        simp only [validDeg0Arrows, Bool.and_eq_true, beq_iff_eq] at h
        simp only [List.map_cons, validExtArrows, ExtArrow.src, ExtArrow.tgt,
          Bool.and_eq_true, beq_iff_eq]
        exact ⟨h.1, ih (Q.tgt a) h.2⟩
    exact aux p.src p.arrows p.valid⟩

/-- A non-empty cyclic path in `Q`, used to build potentials `W`. -/
structure CyclicPath (Q : Quiver) where
  path : Deg0Path Q
  closed : path.tgt = path.src
  nonempty : path.arrows ≠ []

/-- A potential `W` on `Q` over a commutative ring `k` is a finite `k`-linear combination
    of cyclic paths in `Q`. -/
abbrev Potential (Q : Quiver) (k : Type) := List (k × CyclicPath Q)

/-! ### Section 2: Constructive Free Modules over Basis Types -/

/-- Coefficient of a basis element `a` in a formal linear combination list `l`. -/
def listCoeff {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (l : List (k × α)) (a : α) : k :=
  (l.map (fun x => if x.2 = a then x.1 else 0)).sum

/-- Equivalence of formal linear combinations having identical coefficients everywhere. -/
def CoeffEq {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (l₁ l₂ : List (k × α)) : Prop :=
  ∀ a : α, listCoeff l₁ a = listCoeff l₂ a

/-- Constructive free `k`-module on a basis type `α` with decidable equality. -/
def FreeMod (α k : Type) [DecidableEq α] [AddCommMonoid k] : Type :=
  Quot (@CoeffEq α k _ _)

/-- Canonical projection from a formal sum list to `FreeMod`. -/
def FreeMod.ofList {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (l : List (k × α)) : FreeMod α k :=
  Quot.mk (@CoeffEq α k _ _) l

/-- Basis element `c • a` in `FreeMod α k`. -/
def FreeMod.single {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (c : k) (a : α) : FreeMod α k :=
  FreeMod.ofList [(c, a)]

/-- Coefficient extraction on `FreeMod α k`. -/
def FreeMod.coeff {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (x : FreeMod α k) (a : α) : k :=
  Quot.lift (fun l => listCoeff l a) (fun _ _ h => h a) x

/-- Zero element of `FreeMod α k`. -/
def FreeMod.zero {α k : Type} [DecidableEq α] [AddCommMonoid k] : FreeMod α k :=
  FreeMod.ofList []

/-- Addition on `FreeMod α k`. -/
def FreeMod.add {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (x y : FreeMod α k) : FreeMod α k :=
  Quot.liftOn₂ x y (fun l₁ l₂ => FreeMod.ofList (l₁ ++ l₂))
    (fun l₁ l₂ l₂' h₂ => Quot.sound fun a => by
      have h₂a := h₂ a
      simp only [listCoeff, List.map_append, List.sum_append] at h₂a ⊢
      rw [h₂a])
    (fun l₁ l₁' l₂ h₁ => Quot.sound fun a => by
      have h₁a := h₁ a
      simp only [listCoeff, List.map_append, List.sum_append] at h₁a ⊢
      rw [h₁a])

/-- Negation on `FreeMod α k`. -/
def FreeMod.neg {α k : Type} [DecidableEq α] [AddCommGroup k]
    (x : FreeMod α k) : FreeMod α k :=
  Quot.liftOn x (fun l => FreeMod.ofList (l.map fun p => (-p.1, p.2)))
    (fun l₁ l₂ h => Quot.sound fun a => by
      have aux : ∀ l : List (k × α),
          listCoeff (l.map fun p => (-p.1, p.2)) a = -listCoeff l a := by
        intro l; induction l with
        | nil => simp [listCoeff]
        | cons p t ih =>
          simp only [List.map_cons, listCoeff, List.sum_cons] at ih ⊢
          by_cases hp : p.2 = a
          · simp only [hp, ↓reduceIte, neg_add]; rw [ih]
          · simp only [hp, ↓reduceIte, zero_add]; exact ih
      rw [aux l₁, aux l₂, h a])

/-- Subtraction on `FreeMod α k`. -/
def FreeMod.sub {α k : Type} [DecidableEq α] [AddCommGroup k]
    (x y : FreeMod α k) : FreeMod α k :=
  FreeMod.add x (FreeMod.neg y)

/-- Scalar multiplication on `FreeMod α k`. -/
def FreeMod.smul {α k : Type} [DecidableEq α] [CommRing k]
    (r : k) (x : FreeMod α k) : FreeMod α k :=
  Quot.liftOn x (fun l => FreeMod.ofList (l.map fun p => (r * p.1, p.2)))
    (fun l₁ l₂ h => Quot.sound fun a => by
      have aux : ∀ l : List (k × α),
          listCoeff (l.map fun p => (r * p.1, p.2)) a = r * listCoeff l a := by
        intro l; induction l with
        | nil => simp [listCoeff]
        | cons p t ih =>
          simp only [List.map_cons, listCoeff, List.sum_cons] at ih ⊢
          by_cases hp : p.2 = a
          · simp only [hp, ↓reduceIte, mul_add]; rw [ih]
          · simp only [hp, ↓reduceIte, zero_add]; exact ih
      rw [aux l₁, aux l₂, h a])

/-- Finite sum in `FreeMod α k` over a list. -/
def FreeMod.listSum {α k : Type} [DecidableEq α] [AddCommMonoid k] :
    List (FreeMod α k) → FreeMod α k
  | [] => FreeMod.zero
  | x :: xs => FreeMod.add x (FreeMod.listSum xs)

/-- Canonical `k`-linear lifting of a basis map `f : α → List (k × β)` to `FreeMod α k → FreeMod β k`. -/
def listFlatMap {α β k : Type} [CommRing k]
    (f : α → List (k × β)) (l : List (k × α)) : List (k × β) :=
  l.flatMap (fun x => (f x.2).map (fun y => (x.1 * y.1, y.2)))

/-- Lift a basis map `f : α → List (k × β)` to a `k`-linear map `FreeMod α k → FreeMod β k`. -/
def FreeMod.lift {α β k : Type} [DecidableEq α] [DecidableEq β] [CommRing k]
    (f : α → List (k × β)) (x : FreeMod α k) : FreeMod β k :=
  Quot.liftOn x (fun l => FreeMod.ofList (listFlatMap f l))
    (fun l₁ l₂ h => Quot.sound <| by
      intro b
      have hterm : ∀ (l : List (k × α)),
          listCoeff (listFlatMap f l) b =
            (l.map (fun x => x.1 * listCoeff (f x.2) b)).sum := by
        intro l
        induction l with
        | nil => simp [listFlatMap, listCoeff]
        | cons x t ih =>
          simp only [listFlatMap, List.flatMap_cons, listCoeff, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons] at ih ⊢
          rw [ih]
          congr 1
          clear ih t
          induction (f x.2) with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons] at ihy ⊢
            by_cases hy : y.2 = b
            · simp only [hy, ↓reduceIte, mul_add]; rw [ihy]
            · simp only [hy, ↓reduceIte, zero_add]; exact ihy
      have hsum : ∀ (S : List α) (l : List (k × α)),
          S.Nodup → (∀ x ∈ l, x.2 ∈ S) →
          (l.map (fun x => x.1 * listCoeff (f x.2) b)).sum =
            (S.map (fun a => listCoeff l a * listCoeff (f a) b)).sum := by
        intro S l hnd hsub
        induction l with
        | nil => simp [listCoeff]
        | cons x t ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih (fun y hy => hsub y (List.mem_cons_of_mem x hy))]
          have hxS : x.2 ∈ S := hsub x List.mem_cons_self
          clear ih hsub
          induction S with
          | nil => cases hxS
          | cons a ts ihs =>
            simp only [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons]
            by_cases hxa : x.2 = a
            · subst hxa
              have hnot : ∀ u ∈ ts, (if x.2 = u then x.1 else 0) = 0 := fun u hu =>
                if_neg (fun (heq : x.2 = u) => hnd.1 (heq ▸ hu))
              have hrest :
                  (ts.map (fun u => listCoeff (x :: t) u * listCoeff (f u) b)).sum =
                    (ts.map (fun u => listCoeff t u * listCoeff (f u) b)).sum := by
                congr 1
                refine List.map_congr_left fun u hu => ?_
                simp [listCoeff, hnot u hu]
              rw [hrest]
              simp only [listCoeff, List.map_cons, List.sum_cons, ↓reduceIte, add_mul]
              ac_rfl
            · have hxts : x.2 ∈ ts := (List.mem_cons.mp hxS).resolve_left hxa
              have hstep := ihs hnd.2 hxts
              have ha0 : listCoeff (x :: t) a = listCoeff t a := by
                simp [listCoeff, hxa]
              rw [ha0, ← add_assoc, add_comm (x.1 * listCoeff (f x.2) b), add_assoc, hstep]
      let S := (l₁.map Prod.snd ++ l₂.map Prod.snd).dedup
      have hnd : S.Nodup := List.nodup_dedup _
      have hsub₁ : ∀ x ∈ l₁, x.2 ∈ S := fun x hx =>
        List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
      have hsub₂ : ∀ x ∈ l₂, x.2 ∈ S := fun x hx =>
        List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
      rw [hterm l₁, hterm l₂, hsum S l₁ hnd hsub₁, hsum S l₂ hnd hsub₂]
      congr 1
      refine List.map_congr_left fun a _ => ?_
      rw [h a])

/-! ### Section 3: The Ginzburg DG-Algebra `Γ(Q, W)` and Degree-0 Path Algebra `kQ` -/

/-- The Ginzburg dg-algebra `Γ(Q, W)` underlying graded `k`-module. -/
abbrev GinzburgAlg (Q : Quiver) (k : Type) [CommRing k] := FreeMod (ExtPath Q) k

/-- The degree-0 path algebra `kQ = Γ₀(Q, W)`. -/
abbrev Deg0Alg (Q : Quiver) (k : Type) [CommRing k] := FreeMod (Deg0Path Q) k

/-- Multiplication of two extended path lists by path concatenation. -/
def gMulList {Q : Quiver} {k : Type} [CommRing k]
    (l₁ l₂ : List (k × ExtPath Q)) : List (k × ExtPath Q) :=
  listFlatMap (fun p =>
    l₂.filterMap (fun y => (ExtPath.mul p y.2).map (fun r => (y.1, r)))) l₁

/-- Multiplication on the Ginzburg dg-algebra `Γ(Q, W)`. -/
def gMul {Q : Quiver} {k : Type} [CommRing k]
    (x y : GinzburgAlg Q k) : GinzburgAlg Q k :=
  Quot.liftOn y
    (fun l₂ => FreeMod.lift (fun p =>
      l₂.filterMap (fun y' => (ExtPath.mul p y'.2).map (fun r => (y'.1, r)))) x)
    (fun l₂ l₂' h₂ => by
      refine Quot.inductionOn x fun l₁ => Quot.sound fun r => ?_
      have hflip : ∀ (a b : List (k × ExtPath Q)),
          listCoeff (gMulList a b) r =
            listCoeff (listFlatMap (fun q =>
              a.filterMap (fun x' => (ExtPath.mul x'.2 q).map (fun s => (x'.1, s)))) b) r := by
        intro a b
        induction a with
        | nil =>
          simp only [gMulList, listFlatMap, List.flatMap_nil, listCoeff, List.map_nil, List.sum_nil]
          induction b with
          | nil => rfl
          | cons _ bs ihb =>
            simp only [List.flatMap_cons, List.filterMap_nil, List.map_nil, List.nil_append]
            exact ihb
        | cons x xs ih =>
          simp only [gMulList, listFlatMap, List.flatMap_cons, listCoeff,
            List.map_append, List.sum_append] at ih ⊢
          rw [ih]
          clear ih
          induction b with
          | nil => simp
          | cons y bs ihb =>
            simp only [List.filterMap_cons, List.flatMap_cons,
              List.map_append, List.sum_append] at ihb ⊢
            cases hxy : ExtPath.mul x.2 y.2 with
            | none =>
              simp only [Option.map_none]
              rw [← add_assoc, add_comm _ ((List.map _ (List.map _ _)).sum), add_assoc, ihb]
            | some s =>
              simp only [Option.map_some, List.map_cons, List.sum_cons]
              rw [mul_comm y.1 x.1]
              by_cases hsr : s = r
              · subst hsr; simp only [↓reduceIte]
                rw [add_assoc (x.1 * y.1), ← ihb]; ac_rfl
              · simp only [hsr, ↓reduceIte, zero_add]
                rw [← add_assoc, add_comm _ ((List.map _ (List.map _ _)).sum), add_assoc, ihb]
      change listCoeff (gMulList l₁ l₂) r = listCoeff (gMulList l₁ l₂') r
      rw [hflip l₁ l₂, hflip l₁ l₂']
      let f := fun q => l₁.filterMap (fun x' => (ExtPath.mul x'.2 q).map (fun s => (x'.1, s)))
      exact congrArg (fun z => FreeMod.coeff z r)
        (congrArg (FreeMod.lift f) (Quot.sound h₂)))

/-- Vertex idempotent `e_v ∈ Γ(Q, W)`. -/
def gIdem (Q : Quiver) (k : Type) [CommRing k] (v : Fin Q.nV) : GinzburgAlg Q k :=
  FreeMod.single 1 (ExtPath.nil v)

/-- Multiplicative identity `1 = ∑_{v} e_v` of `Γ(Q, W)`. -/
def gOne (Q : Quiver) (k : Type) [CommRing k] : GinzburgAlg Q k :=
  FreeMod.ofList ((List.finRange Q.nV).map fun v => (1, ExtPath.nil v))

/-- Homogeneity predicate: `x ∈ Γ(Q, W)` is homogeneous of homological degree `n`. -/
def IsHomog {Q : Quiver} {k : Type} [CommRing k] (n : ℕ) (x : GinzburgAlg Q k) : Prop :=
  ∀ p : ExtPath Q, p.deg ≠ n → FreeMod.coeff x p = 0

/-- Multiplication on the degree-0 path algebra `kQ`. -/
def d0Mul {Q : Quiver} {k : Type} [CommRing k]
    (x y : Deg0Alg Q k) : Deg0Alg Q k :=
  Quot.liftOn y
    (fun l₂ => FreeMod.lift (fun p =>
      l₂.filterMap (fun y' => (Deg0Path.mul p y'.2).map (fun r => (y'.1, r)))) x)
    (fun l₂ l₂' h₂ => by
      refine Quot.inductionOn x fun l₁ => Quot.sound fun r => ?_
      have hflip : ∀ (a b : List (k × Deg0Path Q)),
          listCoeff (listFlatMap (fun p =>
            b.filterMap (fun y' => (Deg0Path.mul p y'.2).map (fun s => (y'.1, s)))) a) r =
          listCoeff (listFlatMap (fun q =>
            a.filterMap (fun x' => (Deg0Path.mul x'.2 q).map (fun s => (x'.1, s)))) b) r := by
        intro a b
        induction a with
        | nil =>
          simp only [listFlatMap, List.flatMap_nil, listCoeff, List.map_nil, List.sum_nil]
          induction b with
          | nil => rfl
          | cons _ bs ihb =>
            simp only [List.flatMap_cons, List.filterMap_nil, List.map_nil, List.nil_append]
            exact ihb
        | cons x xs ih =>
          simp only [listFlatMap, List.flatMap_cons, listCoeff,
            List.map_append, List.sum_append] at ih ⊢
          rw [ih]
          clear ih
          induction b with
          | nil => simp
          | cons y bs ihb =>
            simp only [List.filterMap_cons, List.flatMap_cons,
              List.map_append, List.sum_append] at ihb ⊢
            cases hxy : Deg0Path.mul x.2 y.2 with
            | none =>
              simp only [Option.map_none]
              rw [← add_assoc, add_comm _ ((List.map _ (List.map _ _)).sum), add_assoc, ihb]
            | some s =>
              simp only [Option.map_some, List.map_cons, List.sum_cons]
              rw [mul_comm y.1 x.1]
              by_cases hsr : s = r
              · subst hsr; simp only [↓reduceIte]
                rw [add_assoc (x.1 * y.1), ← ihb]; ac_rfl
              · simp only [hsr, ↓reduceIte, zero_add]
                rw [← add_assoc, add_comm _ ((List.map _ (List.map _ _)).sum), add_assoc, ihb]
      change listCoeff (listFlatMap _ l₁) r = listCoeff (listFlatMap _ l₁) r
      rw [hflip l₁ l₂, hflip l₁ l₂']
      let f := fun q => l₁.filterMap (fun x' => (Deg0Path.mul x'.2 q).map (fun s => (x'.1, s)))
      exact congrArg (fun z => FreeMod.coeff z r)
        (congrArg (FreeMod.lift f) (Quot.sound h₂)))

/-- Vertex idempotent `e_v` in the degree-0 path algebra `kQ`. -/
def d0Idem (Q : Quiver) (k : Type) [CommRing k] (v : Fin Q.nV) : Deg0Alg Q k :=
  FreeMod.single 1 (Deg0Path.nil v)

/-- Canonical inclusion `kQ ↪ Γ(Q, W)` as the degree-0 subalgebra. -/
def embedDeg0 {Q : Quiver} {k : Type} [CommRing k] : Deg0Alg Q k → GinzburgAlg Q k :=
  FreeMod.lift (fun p => [(1, p.toExt)])

/-- Rotate a cyclic path `c` to the `r`-th position and delete its leading arrow `a_r`
    if `a_r = a`, returning the resulting degree-0 path from `Q.tgt a` to `Q.src a`. -/
def cyclicDerivTermList (Q : Quiver) (c : CyclicPath Q) (a : Fin Q.nA) : List (ExtPath Q) :=
  let n := c.path.arrows.length
  (List.finRange n).filterMap fun r =>
    let arr := c.path.arrows[r.val]'(r.isLt)
    if arr = a then
      let rot := c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val
      if hv : validDeg0Arrows Q (Q.tgt a) rot = true then
        some (Deg0Path.toExt ⟨Q.tgt a, rot, hv⟩)
      else none
    else none

/-- Cyclic derivative `∂_a W ∈ Γ₀(Q, W)` as a formal list of extended paths. -/
def cyclicDerivList {Q : Quiver} {k : Type} [CommRing k]
    (W : Potential Q k) (a : Fin Q.nA) : List (k × ExtPath Q) :=
  W.flatMap fun (coef, c) =>
    (cyclicDerivTermList Q c a).map fun p => (coef, p)

/-- Differential of a single extended arrow in `Γ(Q, W)`:
    `d(a) = 0`, `d(a*) = ∂_a W`, `d(t_v) = ∑_{s(a)=v} a·a* - ∑_{t(a)=v} a*·a`. -/
def dArrowList {Q : Quiver} {k : Type} [CommRing k]
    (W : Potential Q k) : ExtArrow Q → List (k × ExtPath Q)
  | .orig _ => []
  | .rev a => cyclicDerivList W a
  | .loop v =>
    let posTerms : List (k × ExtPath Q) :=
      (List.finRange Q.nA).filterMap fun a =>
        if h : Q.src a = v then
          some (1, ⟨v, [.orig a, .rev a], by
            simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩)
        else none
    let negTerms : List (k × ExtPath Q) :=
      (List.finRange Q.nA).filterMap fun a =>
        if h : Q.tgt a = v then
          some (-1, ⟨v, [.rev a, .orig a], by
            simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩)
        else none
    posTerms ++ negTerms

/-- Graded sign `(-1)^n` in a commutative ring `k`. -/
def kSign (k : Type) [CommRing k] (n : ℕ) : k :=
  if n % 2 = 0 then 1 else -1

/-- Graded Leibniz extension of the Ginzburg differential to lists of composable extended arrows. -/
def dArrowsList {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k) :
    (u : Fin Q.nV) → (es : List (ExtArrow Q)) → validExtArrows Q u es = true → List (k × ExtPath Q)
  | _, [], _ => []
  | u, e :: es, hv =>
    have hsplit : e.src = u ∧ validExtArrows Q e.tgt es = true := by
      simpa [validExtArrows, Bool.and_eq_true, beq_iff_eq] using hv
    let headTerm := gMulList (dArrowList W e) [(1, ⟨e.tgt, es, hsplit.2⟩)]
    let tailTerm := (gMulList [(1, ExtPath.ofArrow e)] (dArrowsList W e.tgt es hsplit.2)).map
      fun p => (kSign k e.deg * p.1, p.2)
    headTerm ++ tailTerm

/-- The Ginzburg differential `d : Γ(Q, W) → Γ(Q, W)` of homological degree `-1`. -/
def gDiff {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k) :
    GinzburgAlg Q k → GinzburgAlg Q k :=
  FreeMod.lift (fun p => dArrowsList W p.src p.arrows p.valid)

/-! ### Section 4: Down-to-Earth `HH₀(Γ(Q, W))` and the Jacobian Algebra `J(Q, W)` -/

/-- Degree-0 internal boundaries `im(d₁) ⊆ kQ = Γ₀(Q, W)`: elements `x ∈ kQ` that are
    boundaries `d(y)` of some homogeneous degree-1 element `y ∈ Γ₁(Q, W)`. -/
def InImD1 {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k) (x : Deg0Alg Q k) : Prop :=
  ∃ y : GinzburgAlg Q k, IsHomog 1 y ∧ embedDeg0 x = gDiff W y

/-- Equivalence relation on `kQ` defining the Jacobian algebra `J(Q, W) = H₀(Γ(Q, W)) = kQ / im(d₁)`. -/
def JacRel {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (x y : Deg0Alg Q k) : Prop :=
  InImD1 W (FreeMod.sub x y)

/-- The Jacobian algebra `J(Q, W) = H₀(Γ(Q, W))`. -/
def JacAlg (Q : Quiver) {k : Type} [CommRing k] (W : Potential Q k) : Type :=
  Quot (JacRel W)

/-- Quotient projection `kQ → J(Q, W)`. -/
def jacMk {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (x : Deg0Alg Q k) : JacAlg Q W :=
  Quot.mk (JacRel W) x

/-- Commutator ideal relation on `kQ` together with `im(d₁)`, generating the degree-0
    Hochschild boundary subspace `B₀^{HH}(Γ) = [Γ₀, Γ₀] + im(d₁)`. -/
inductive HH0Rel {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k) :
    Deg0Alg Q k → Deg0Alg Q k → Prop where
  | refl (x) : HH0Rel W x x
  | symm {x y} : HH0Rel W x y → HH0Rel W y x
  | trans {x y z} : HH0Rel W x y → HH0Rel W y z → HH0Rel W x z
  | add {x₁ y₁ x₂ y₂} : HH0Rel W x₁ y₁ → HH0Rel W x₂ y₂ →
      HH0Rel W (FreeMod.add x₁ x₂) (FreeMod.add y₁ y₂)
  | smul (r : k) {x y} : HH0Rel W x y → HH0Rel W (FreeMod.smul r x) (FreeMod.smul r y)
  | comm (x y : Deg0Alg Q k) : HH0Rel W (d0Mul x y) (d0Mul y x)
  | imD1 {x : Deg0Alg Q k} : InImD1 W x → HH0Rel W x FreeMod.zero

/-- The 0-th Hochschild homology `HH₀(Γ(Q, W)) = Γ₀ / ([Γ₀, Γ₀] + im(d₁))` of the
    connective Ginzburg dg-algebra `Γ(Q, W)`. -/
def HH0 (Q : Quiver) {k : Type} [CommRing k] (W : Potential Q k) : Type :=
  Quot (HH0Rel W)

/-- Canonical projection `Γ₀(Q, W) → HH₀(Γ(Q, W))`. -/
def hh0Mk {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (x : Deg0Alg Q k) : HH0 Q W :=
  Quot.mk (HH0Rel W) x

/-- Zero in `HH₀(Γ(Q, W))`. -/
def hh0Zero {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k} : HH0 Q W :=
  hh0Mk FreeMod.zero

/-- Addition in `HH₀(Γ(Q, W))`. -/
def hh0Add {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (a b : HH0 Q W) : HH0 Q W :=
  Quot.liftOn₂ a b (fun x y => hh0Mk (FreeMod.add x y))
    (fun x _ _ hy => Quot.sound (HH0Rel.add (HH0Rel.refl x) hy))
    (fun _ _ y hx => Quot.sound (HH0Rel.add hx (HH0Rel.refl y)))

/-- Negation in `HH₀(Γ(Q, W))`. -/
def hh0Neg {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (a : HH0 Q W) : HH0 Q W :=
  Quot.liftOn a (fun x => hh0Mk (FreeMod.neg x))
    (fun x y h => Quot.sound (by
      have h1 : ∀ z : Deg0Alg Q k, FreeMod.neg z = FreeMod.smul (-1 : k) z := by
        intro z; refine Quot.inductionOn z fun l => Quot.sound fun p => ?_
        induction l with
        | nil => simp [listCoeff]
        | cons q t ih =>
          simp only [List.map_cons, listCoeff, List.sum_cons] at ih ⊢
          simp only [neg_one_mul]
      rw [h1 x, h1 y]
      exact HH0Rel.smul (-1 : k) h))

/-- Subtraction in `HH₀(Γ(Q, W))`. -/
def hh0Sub {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (a b : HH0 Q W) : HH0 Q W :=
  hh0Add a (hh0Neg b)

/-- Scalar multiplication in `HH₀(Γ(Q, W))`. -/
def hh0Smul {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (r : k) (a : HH0 Q W) : HH0 Q W :=
  Quot.liftOn a (fun x => hh0Mk (FreeMod.smul r x))
    (fun _ _ h => Quot.sound (HH0Rel.smul r h))

/-- Commutator equivalence relation on the Jacobian algebra `J(Q, W)` defining its cocentre
    `HH₀(J(Q, W)) = J(Q, W) / [J(Q, W), J(Q, W)]`. -/
inductive JacCocentreRel {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k) :
    JacAlg Q W → JacAlg Q W → Prop where
  | refl (a) : JacCocentreRel W a a
  | symm {a b} : JacCocentreRel W a b → JacCocentreRel W b a
  | trans {a b c} : JacCocentreRel W a b → JacCocentreRel W b c → JacCocentreRel W a c
  | add {x₁ y₁ x₂ y₂ : Deg0Alg Q k} :
      JacCocentreRel W (jacMk x₁) (jacMk y₁) →
      JacCocentreRel W (jacMk x₂) (jacMk y₂) →
      JacCocentreRel W (jacMk (FreeMod.add x₁ x₂)) (jacMk (FreeMod.add y₁ y₂))
  | smul (r : k) {x y : Deg0Alg Q k} :
      JacCocentreRel W (jacMk x) (jacMk y) →
      JacCocentreRel W (jacMk (FreeMod.smul r x)) (jacMk (FreeMod.smul r y))
  | comm (x y : Deg0Alg Q k) :
      JacCocentreRel W (jacMk (d0Mul x y)) (jacMk (d0Mul y x))

/-- The cocentre `HH₀(J(Q, W)) = J(Q, W) / [J(Q, W), J(Q, W)]` of the Jacobian algebra. -/
def JacCocentre (Q : Quiver) {k : Type} [CommRing k] (W : Potential Q k) : Type :=
  Quot (JacCocentreRel W)

/-- Acyclicity predicate for a finite quiver `Q`: no non-empty closed degree-0 paths exist. -/
def IsAcyclic (Q : Quiver) : Prop :=
  ∀ p : Deg0Path Q, p.tgt = p.src → p.arrows = []

/-! ### Section 5: Chern Character on Projective Modules and Perfect / `D_fd` Complexes -/

/-- Matrix multiplication of rectangular matrices over `Deg0Alg Q k`. -/
def matMul {Q : Quiver} {k : Type} [CommRing k] {r s t : ℕ}
    (A : Fin r → Fin s → Deg0Alg Q k) (B : Fin s → Fin t → Deg0Alg Q k) :
    Fin r → Fin t → Deg0Alg Q k :=
  fun i l => FreeMod.listSum ((List.finRange s).map fun j => d0Mul (A i j) (B j l))

/-- A finitely generated projective module over `Γ₀ = kQ`, presented by a rank `r`
    and an idempotent matrix `E ∈ M_r(kQ)` with `E² = E`. -/
structure ProjRep (Q : Quiver) (k : Type) [CommRing k] where
  r : ℕ
  E : Fin r → Fin r → Deg0Alg Q k
  idem : matMul E E = E

/-- Isomorphism of projective presentations via mutually inverse rectangular matrices
    `U : F → E` and `V : E → F` with `UV = E` and `VU = F`. -/
def ProjIso {Q : Quiver} {k : Type} [CommRing k] (P₁ P₂ : ProjRep Q k) : Prop :=
  ∃ (U : Fin P₁.r → Fin P₂.r → Deg0Alg Q k) (V : Fin P₂.r → Fin P₁.r → Deg0Alg Q k),
    matMul U V = P₁.E ∧ matMul V U = P₂.E

/-- Block-diagonal direct sum of two projective presentations. -/
def ProjRep.directSum {Q : Quiver} {k : Type} [CommRing k]
    (P₁ P₂ : ProjRep Q k) : ProjRep Q k where
  r := P₁.r + P₂.r
  E i j :=
    if hi : i.val < P₁.r then
      if hj : j.val < P₁.r then P₁.E ⟨i.val, hi⟩ ⟨j.val, hj⟩ else FreeMod.zero
    else
      if hj : j.val < P₁.r then FreeMod.zero
      else P₂.E ⟨i.val - P₁.r, by omega⟩ ⟨j.val - P₁.r, by omega⟩
  idem := by
    funext i j
    have hmul0l : ∀ x : Deg0Alg Q k, d0Mul FreeMod.zero x = FreeMod.zero := fun x => by
      refine Quot.inductionOn x fun l => Quot.sound fun p => by simp [listFlatMap, listCoeff]
    have hmul0r : ∀ x : Deg0Alg Q k, d0Mul x FreeMod.zero = FreeMod.zero := fun x => by
      refine Quot.inductionOn x fun l => Quot.sound fun p => by
        induction l with
        | nil => simp [listFlatMap, listCoeff]
        | cons a t ih => simp [listFlatMap, listCoeff] at ih ⊢; exact ih
    have hadd0l : ∀ x : Deg0Alg Q k, FreeMod.add FreeMod.zero x = x := fun x => by
      refine Quot.inductionOn x fun l => Quot.sound fun p => by simp [listCoeff]
    have hadd0r : ∀ x : Deg0Alg Q k, FreeMod.add x FreeMod.zero = x := fun x => by
      refine Quot.inductionOn x fun l => Quot.sound fun p => by simp [listCoeff]
    have hsum_append : ∀ l₁ l₂ : List (Deg0Alg Q k),
        FreeMod.listSum (l₁ ++ l₂) = FreeMod.add (FreeMod.listSum l₁) (FreeMod.listSum l₂) := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp [FreeMod.listSum, hadd0l]
      | cons a t ih =>
        simp only [List.cons_append, FreeMod.listSum, ih]
        refine Quot.inductionOn a fun la => Quot.inductionOn (FreeMod.listSum t) fun lt =>
          Quot.inductionOn (FreeMod.listSum l₂) fun l2 => Quot.sound fun p => by
            simp [listCoeff, List.map_append, List.sum_append]
    have hsum_zero : ∀ l : List (Deg0Alg Q k),
        (∀ x ∈ l, x = FreeMod.zero) → FreeMod.listSum l = FreeMod.zero := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [FreeMod.listSum, hl a List.mem_cons_self,
          ih (fun x hx => hl x (List.mem_cons_of_mem a hx)), hadd0l]
    have hfin_split : List.finRange (P₁.r + P₂.r) =
        (List.finRange P₁.r).map (fun m => ⟨m.val, Nat.lt_add_right P₂.r m.isLt⟩) ++
        (List.finRange P₂.r).map (fun m => ⟨P₁.r + m.val, Nat.add_lt_add_left m.isLt P₁.r⟩) := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp only [List.getElem_finRange]
        by_cases hidx : idx < P₁.r
        · rw [List.getElem_append_left (by simp [hidx])]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
          ext; dsimp; omega
    dsimp only [matMul]
    rw [hfin_split, List.map_append, hsum_append, List.map_map, List.map_map]
    by_cases hi : i.val < P₁.r <;> by_cases hj : j.val < P₁.r
    · simp only [hi, hj, ↓reduceDIte]
      have hz2 : FreeMod.listSum
          (List.map
            ((fun j_1 : Fin (P₁.r + P₂.r) =>
              d0Mul (if hj : j_1.val < P₁.r then P₁.E ⟨i.val, hi⟩ ⟨j_1.val, hj⟩ else FreeMod.zero)
                    (if h : j_1.val < P₁.r then P₁.E ⟨j_1.val, h⟩ ⟨j.val, hj⟩ else FreeMod.zero)) ∘
              fun m : Fin P₂.r => (⟨P₁.r + m.val, Nat.add_lt_add_left m.isLt P₁.r⟩ : Fin (P₁.r + P₂.r)))
            (List.finRange P₂.r)) = FreeMod.zero := by
        apply hsum_zero; intro x hx
        rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
        have hge : ¬ (P₁.r + m.val < P₁.r) := by omega
        simp [hge, hmul0r]
      rw [hz2, hadd0r]
      have h1 : ((List.finRange P₁.r).map (fun m =>
          d0Mul (if h : m.val < P₁.r then P₁.E ⟨i.val, hi⟩ ⟨m.val, h⟩ else FreeMod.zero)
                (if h : m.val < P₁.r then P₁.E ⟨m.val, h⟩ ⟨j.val, hj⟩ else FreeMod.zero))) =
        (List.finRange P₁.r).map (fun m => d0Mul (P₁.E ⟨i.val, hi⟩ m) (P₁.E m ⟨j.val, hj⟩)) := by
        refine List.map_congr_left fun m _ => ?_
        simp [m.isLt]
      simpa [Function.comp_def, h1, matMul] using congrFun (congrFun P₁.idem ⟨i.val, hi⟩) ⟨j.val, hj⟩
    · simp only [hi, hj, ↓reduceDIte]
      trans FreeMod.add FreeMod.zero FreeMod.zero
      · congr 1
        · apply hsum_zero; intro x hx; rcases List.mem_map.mp hx with ⟨m, _, rfl⟩; simp [m.isLt, hmul0r]
        · apply hsum_zero; intro x hx; rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
          have hge : ¬ (P₁.r + m.val < P₁.r) := by omega
          simp [hge, hmul0l]
      · exact hadd0l FreeMod.zero
    · simp only [hi, hj, ↓reduceDIte]
      trans FreeMod.add FreeMod.zero FreeMod.zero
      · congr 1
        · apply hsum_zero; intro x hx; rcases List.mem_map.mp hx with ⟨m, _, rfl⟩; simp [m.isLt, hmul0l]
        · apply hsum_zero; intro x hx; rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
          have hge : ¬ (P₁.r + m.val < P₁.r) := by omega
          simp [hge, hmul0r]
      · exact hadd0l FreeMod.zero
    · simp only [hi, hj, ↓reduceDIte]
      have hz1 : FreeMod.listSum
          (List.map
            ((fun j_1 : Fin (P₁.r + P₂.r) =>
              d0Mul (if hj : j_1.val < P₁.r then FreeMod.zero else P₂.E ⟨i.val - P₁.r, by omega⟩ ⟨j_1.val - P₁.r, by omega⟩)
                    (if h : j_1.val < P₁.r then FreeMod.zero else P₂.E ⟨j_1.val - P₁.r, by omega⟩ ⟨j.val - P₁.r, by omega⟩)) ∘
              fun m : Fin P₁.r => (⟨m.val, Nat.lt_add_right P₂.r m.isLt⟩ : Fin (P₁.r + P₂.r)))
            (List.finRange P₁.r)) = FreeMod.zero := by
        apply hsum_zero; intro x hx
        rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
        simp [m.isLt, hmul0l]
      rw [hz1, hadd0l]
      have h2 : ((List.finRange P₂.r).map (fun m =>
          d0Mul (if h : P₁.r + m.val < P₁.r then FreeMod.zero
                 else P₂.E ⟨i.val - P₁.r, by omega⟩ ⟨P₁.r + m.val - P₁.r, by omega⟩)
                (if h : P₁.r + m.val < P₁.r then FreeMod.zero
                 else P₂.E ⟨P₁.r + m.val - P₁.r, by omega⟩ ⟨j.val - P₁.r, by omega⟩))) =
        (List.finRange P₂.r).map (fun m =>
          d0Mul (P₂.E ⟨i.val - P₁.r, by omega⟩ m) (P₂.E m ⟨j.val - P₁.r, by omega⟩)) := by
        refine List.map_congr_left fun m _ => ?_
        have hge : ¬ (P₁.r + m.val < P₁.r) := by omega
        simp [hge]
      dsimp only [Function.comp_def]
      rw [h2]
      exact congrFun (congrFun P₂.idem ⟨i.val - P₁.r, by omega⟩) ⟨j.val - P₁.r, by omega⟩

/-- The rank-1 indecomposable vertex projective module `P_v = e_v Γ` associated to vertex `v`. -/
def vertexProj (Q : Quiver) (k : Type) [CommRing k] (v : Fin Q.nV) : ProjRep Q k where
  r := 1
  E _ _ := d0Idem Q k v
  idem := by
    funext i j
    dsimp [matMul, List.finRange, FreeMod.listSum, d0Idem, d0Mul, FreeMod.single]
    refine Quot.sound fun p => ?_
    simp only [listFlatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filterMap_cons, List.filterMap_nil, Deg0Path.mul, Deg0Path.nil, Deg0Path.tgt,
      deg0ArrowsTgt, ↓reduceDIte, Option.map_some, List.map_cons, List.map_nil,
      mul_one, listCoeff, List.sum_cons, List.sum_nil, add_zero]

/-- Hattori-Stallings / Dennis trace Chern character `ch : Proj(Γ₀) → HH₀(Γ(Q, W))`. -/
def chernProj {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (P : ProjRep Q k) : HH0 Q W :=
  hh0Mk (FreeMod.listSum ((List.finRange P.r).map fun i => P.E i i))

/-- A bounded complex of finitely generated projective modules (representing an object of
    `Perf(Γ)` and in particular any finite-dimensional dg-module in `D_fd(Γ) ⊆ Perf(Γ)`). -/
abbrev PerfComplex (Q : Quiver) (k : Type) [CommRing k] := List (ℕ × ProjRep Q k)

/-- Homological shift `C[1]` of a bounded projective complex. -/
def PerfComplex.shift {Q : Quiver} {k : Type} [CommRing k]
    (C : PerfComplex Q k) : PerfComplex Q k :=
  C.map fun (n, P) => (n + 1, P)

/-- Euler-Chern character `ch : Perf(Γ) → HH₀(Γ(Q, W))` defined as the alternating sum
    of Hattori-Stallings traces across homological degrees. -/
def chernPerf {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k) :
    PerfComplex Q k → HH0 Q W
  | [] => hh0Zero
  | (n, P) :: rest =>
    hh0Add (hh0Smul (kSign k n) (chernProj W P)) (chernPerf W rest)

/-- The canonical 4-term 3-Calabi-Yau projective resolution of the vertex simple module
    `S_v ∈ D_fd(Γ(Q, W))`:
    `P_v[3] → ⨁_{a : u → v} P_u[2] → ⨁_{a : v → u} P_u[1] → P_v[0] → S_v → 0`. -/
def vertexSimpleRes (Q : Quiver) (k : Type) [CommRing k] (v : Fin Q.nV) : PerfComplex Q k :=
  [(0, vertexProj Q k v)] ++
  ((List.finRange Q.nA).filterMap fun a =>
    if Q.src a = v then some (1, vertexProj Q k (Q.tgt a)) else none) ++
  ((List.finRange Q.nA).filterMap fun a =>
    if Q.tgt a = v then some (2, vertexProj Q k (Q.src a)) else none) ++
  [(3, vertexProj Q k v)]

/-- Finite sum in `HH₀(Γ(Q, W))` over a list. -/
def hh0ListSum {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k} :
    List (HH0 Q W) → HH0 Q W
  | [] => hh0Zero
  | x :: xs => hh0Add x (hh0ListSum xs)

/-! ### Section 6: Concrete Example Quivers (`A₂` and the 3-Loop `ℂ³` Quiver with Superpotential) -/

/-- The `A₂` quiver: two vertices `0, 1` and one arrow `a : 0 → 1`. -/
def quiverA2 : Quiver where
  nV := 2
  nA := 1
  src _ := ⟨0, by decide⟩
  tgt _ := ⟨1, by decide⟩

/-- The 3-loop quiver: one vertex `0` and three loops `x, y, z : 0 → 0`. -/
def quiverThreeLoop : Quiver where
  nV := 1
  nA := 3
  src _ := ⟨0, by decide⟩
  tgt _ := ⟨0, by decide⟩

/-- The cubic superpotential `W = x y z - x z y` on the 3-loop quiver (whose Jacobian algebra
    is the polynomial ring `k[x, y, z]`). -/
def potentialC3 : Potential quiverThreeLoop ℤ :=
  let v0 : Fin quiverThreeLoop.nV := ⟨0, by decide⟩
  let ax : Fin quiverThreeLoop.nA := ⟨0, by decide⟩
  let ay : Fin quiverThreeLoop.nA := ⟨1, by decide⟩
  let az : Fin quiverThreeLoop.nA := ⟨2, by decide⟩
  let cxyz : CyclicPath quiverThreeLoop :=
    ⟨⟨v0, [ax, ay, az], by decide⟩, by decide, by decide⟩
  let cxzy : CyclicPath quiverThreeLoop :=
    ⟨⟨v0, [ax, az, ay], by decide⟩, by decide, by decide⟩
  [(1, cxyz), (-1, cxzy)]

/-! ### Section 7: Main Theorem -/

/-- **Main Theorem (Hochschild homology and Chern character for Ginzburg dg-algebras)**:
1. **Ginzburg DG-algebra structure**: For every finite quiver with potential `(Q, W)` over any
   commutative ring `k`, `Γ(Q, W)` is an associative unital algebra with orthogonal vertex
   idempotents `e_v`, and the Ginzburg differential `d = gDiff W` is a `k`-linear degree-`-1`
   graded derivation satisfying `d² = 0`.
2. **Down-to-earth computation of `HH₀(Γ(Q, W))`**:
   - `HH₀(Γ(Q, W))` is canonically isomorphic to the cocentre `J(Q, W) / [J(Q, W), J(Q, W)]`
     of the Jacobian algebra `J(Q, W) = H₀(Γ(Q, W))`;
   - every non-cyclic path vanishes in `HH₀(Γ(Q, W))`, and cyclic shifts of a path are equal;
   - for any acyclic quiver `Q` with `W = 0`, `HH₀(Γ(Q, 0))` is canonically isomorphic to
     `Fin Q.nV → k` via vertex-idempotent coefficients.
3. **Chern character map and explicit vertex formulas**:
   - `chernProj` is invariant under projective module isomorphism and additive on direct sums;
   - `chernPerf` is additive on direct sums and sign-reversing under homological shift;
   - for every rank-1 vertex projective `P_v`, `ch(P_v) = [e_v] ∈ HH₀(Γ(Q, W))`;
   - for every vertex simple `S_v ∈ D_fd(Γ(Q, W))` via its 4-term 3-CY resolution,
     `ch(S_v) = ∑_{a : u → v} [e_u] - ∑_{a : v → u} [e_u]`, which vanishes whenever `Q` is
     symmetric at `v`.
4. **Concrete witnesses over `ℤ`**:
   - on `A₂` (`W = 0`), `[e_0] ≠ 0`, `[e_1] ≠ 0`, `[e_0] ≠ [e_1]`,
     `ch(S_0) = -[e_1] ≠ 0`, and `ch(S_1) = [e_0] ≠ 0`;
   - on the 3-loop quiver with `W = xyz - xzy`, `d(x*) = yz - zy`, `d(y*) = zx - xz`,
     `d(z*) = xy - yx`, `ch(P_0) = [e_0]`, and `ch(S_0) = 0`. -/
theorem main :
    -- Part 1: Ginzburg dg-algebra structure for all (Q, W) and CommRing k
    (∀ (Q : Quiver) (k : Type) [CommRing k] (W : Potential Q k),
      (∀ x y z : GinzburgAlg Q k, gMul (gMul x y) z = gMul x (gMul y z)) ∧
      (∀ x : GinzburgAlg Q k, gMul (gOne Q k) x = x ∧ gMul x (gOne Q k) = x) ∧
      (∀ u v : Fin Q.nV, gMul (gIdem Q k u) (gIdem Q k v) =
        if u = v then gIdem Q k u else FreeMod.zero) ∧
      (∀ x y : GinzburgAlg Q k, gDiff W (FreeMod.add x y) = FreeMod.add (gDiff W x) (gDiff W y)) ∧
      (∀ (r : k) (x : GinzburgAlg Q k), gDiff W (FreeMod.smul r x) = FreeMod.smul r (gDiff W x)) ∧
      (∀ (n : ℕ) (x y : GinzburgAlg Q k), IsHomog n x →
        gDiff W (gMul x y) =
          FreeMod.add (gMul (gDiff W x) y) (FreeMod.smul (kSign k n) (gMul x (gDiff W y)))) ∧
      (∀ (n : ℕ) (x : GinzburgAlg Q k), IsHomog (n + 1) x → IsHomog n (gDiff W x)) ∧
      (∀ x : GinzburgAlg Q k, IsHomog 0 x → gDiff W x = FreeMod.zero) ∧
      (∀ x : GinzburgAlg Q k, gDiff W (gDiff W x) = FreeMod.zero)) ∧
    -- Part 2: Down-to-earth computation of HH₀(Γ(Q, W))
    (∀ (Q : Quiver) (k : Type) [CommRing k] (W : Potential Q k),
      (∃ (f : HH0 Q W → JacCocentre Q W) (g : JacCocentre Q W → HH0 Q W),
        (∀ x : Deg0Alg Q k, f (hh0Mk x) = Quot.mk (JacCocentreRel W) (jacMk x)) ∧
        (∀ a : HH0 Q W, g (f a) = a) ∧
        (∀ b : JacCocentre Q W, f (g b) = b)) ∧
      (∀ p : Deg0Path Q, p.src ≠ p.tgt → hh0Mk (W := W) (FreeMod.single (1 : k) p) = hh0Zero) ∧
      (∀ p q : Deg0Path Q, p.tgt = q.src → q.tgt = p.src →
        hh0Mk (W := W) (d0Mul (FreeMod.single (1 : k) p) (FreeMod.single (1 : k) q)) =
        hh0Mk (W := W) (d0Mul (FreeMod.single (1 : k) q) (FreeMod.single (1 : k) p))) ∧
      (IsAcyclic Q → W = [] →
        ∃ (Φ : HH0 Q W → (Fin Q.nV → k)) (Ψ : (Fin Q.nV → k) → HH0 Q W),
          (∀ a b : HH0 Q W, Φ (hh0Add a b) = fun v => Φ a v + Φ b v) ∧
          (∀ (r : k) (a : HH0 Q W), Φ (hh0Smul r a) = fun v => r * Φ a v) ∧
          (∀ v w : Fin Q.nV, Φ (hh0Mk (d0Idem Q k v)) w = if v = w then 1 else 0) ∧
          (∀ a : HH0 Q W, Ψ (Φ a) = a) ∧
          (∀ f : Fin Q.nV → k, Φ (Ψ f) = f))) ∧
    -- Part 3: Chern character map and explicit formulas for P_v and S_v
    (∀ (Q : Quiver) (k : Type) [CommRing k] (W : Potential Q k),
      (∀ P₁ P₂ : ProjRep Q k, ProjIso P₁ P₂ → chernProj W P₁ = chernProj W P₂) ∧
      (∀ P₁ P₂ : ProjRep Q k,
        chernProj W (P₁.directSum P₂) = hh0Add (chernProj W P₁) (chernProj W P₂)) ∧
      (∀ C₁ C₂ : PerfComplex Q k,
        chernPerf W (C₁ ++ C₂) = hh0Add (chernPerf W C₁) (chernPerf W C₂)) ∧
      (∀ C : PerfComplex Q k,
        chernPerf W C.shift = hh0Neg (chernPerf W C)) ∧
      (∀ v : Fin Q.nV,
        chernProj W (vertexProj Q k v) = hh0Mk (d0Idem Q k v)) ∧
      (∀ v : Fin Q.nV,
        chernPerf W (vertexSimpleRes Q k v) =
          hh0Sub
            (hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
              if Q.tgt a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.src a))) else none))
            (hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
              if Q.src a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.tgt a))) else none))) ∧
      (∀ v : Fin Q.nV,
        (∀ u : Fin Q.nV,
          ((List.finRange Q.nA).filter fun a => Q.src a == u && Q.tgt a == v).length =
          ((List.finRange Q.nA).filter fun a => Q.src a == v && Q.tgt a == u).length) →
        chernPerf W (vertexSimpleRes Q k v) = hh0Zero)) ∧
    -- Part 4: Concrete witnesses over ℤ (A₂ quiver and 3-loop ℂ³ superpotential)
    (let v0A2 : Fin quiverA2.nV := ⟨0, by decide⟩
     let v1A2 : Fin quiverA2.nV := ⟨1, by decide⟩
     let W0 : Potential quiverA2 ℤ := []
     hh0Mk (W := W0) (d0Idem quiverA2 ℤ v0A2) ≠ hh0Zero ∧
     hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1A2) ≠ hh0Zero ∧
     hh0Mk (W := W0) (d0Idem quiverA2 ℤ v0A2) ≠ hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1A2) ∧
     chernPerf W0 (vertexSimpleRes quiverA2 ℤ v0A2) =
       hh0Neg (hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1A2)) ∧
     chernPerf W0 (vertexSimpleRes quiverA2 ℤ v0A2) ≠ hh0Zero ∧
     chernPerf W0 (vertexSimpleRes quiverA2 ℤ v1A2) =
       hh0Mk (W := W0) (d0Idem quiverA2 ℤ v0A2) ∧
     chernPerf W0 (vertexSimpleRes quiverA2 ℤ v1A2) ≠ hh0Zero) ∧
    (let v0 : Fin quiverThreeLoop.nV := ⟨0, by decide⟩
     let ax : Fin quiverThreeLoop.nA := ⟨0, by decide⟩
     let ay : Fin quiverThreeLoop.nA := ⟨1, by decide⟩
     let az : Fin quiverThreeLoop.nA := ⟨2, by decide⟩
     let p (a : Fin quiverThreeLoop.nA) : GinzburgAlg quiverThreeLoop ℤ :=
       FreeMod.single 1 (ExtPath.ofArrow (.orig a))
     let ps (a : Fin quiverThreeLoop.nA) : GinzburgAlg quiverThreeLoop ℤ :=
       FreeMod.single 1 (ExtPath.ofArrow (.rev a))
     gDiff potentialC3 (ps ax) = FreeMod.sub (gMul (p ay) (p az)) (gMul (p az) (p ay)) ∧
     gDiff potentialC3 (ps ay) = FreeMod.sub (gMul (p az) (p ax)) (gMul (p ax) (p az)) ∧
     gDiff potentialC3 (ps az) = FreeMod.sub (gMul (p ax) (p ay)) (gMul (p ay) (p ax)) ∧
     chernProj potentialC3 (vertexProj quiverThreeLoop ℤ v0) =
       hh0Mk (W := potentialC3) (d0Idem quiverThreeLoop ℤ v0) ∧
     chernPerf potentialC3 (vertexSimpleRes quiverThreeLoop ℤ v0) = hh0Zero) := by
  sorry

end OMA.S_mo_299032
