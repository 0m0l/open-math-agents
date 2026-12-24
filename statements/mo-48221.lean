import Mathlib

/-!
# An inclusion–exclusion spectral sequence with a nonzero, explicit `d₂`

Source: https://mathoverflow.net/questions/48221

Credit: @pankajarm

For `U = X ∖ ⋃ᵢ Xᵢ` with `Xᵢ` closed submanifolds of a compact orientable manifold `X`, the
resolution `0 → ℤ_U → ℤ_X → ⊕ ℤ_{Xᵢ} → ⊕ ℤ_{Xᵢ ∩ Xⱼ} → ⋯` produces a spectral sequence whose
`E₁` page is built from the cohomology of the intersections `X_{i₁} ∩ ⋯ ∩ X_{iₛ}`. The question
asks for an example in which the `E₂` page is known and the `E₂` differential is nonzero.

We give one, together with the general facts it relies on:
(a) the inclusion–exclusion resolution is exact at every point (so it really resolves `ℤ_U`);
(b) for any first-quadrant bicomplex, the zigzag recipe defines a unique additive
    `d₂ : E₂^{0,1} → E₂^{2,0}`;
(c) for the torus `T²` with two circles `X₀, X₁` in the same homology class, meeting
    transversally in four points, every `E₂^{p,q}` with `p, q ≤ 2` is computed
    (`E₂^{0,0} = E₂^{1,0} = 0`, `E₂^{2,0} ≅ ℤ³`, `E₂^{0,1} ≅ ℤ`, `E₂^{1,1} ≅ ℤ`, `E₂^{2,1} = 0`,
    `E₂^{0,2} ≅ ℤ`, `E₂^{1,2} = E₂^{2,2} = 0`), and `d₂ : E₂^{0,1} → E₂^{2,0}` is injective and
    nonzero; in suitable coordinates it is `n ↦ (n, n, 0)`.

Reading choices.
* Exactness in (a) is checked on stalks: at a point `x` the resolution becomes the cochain
  complex over the index sets `I` with `x ∈ ⋂_{i ∈ I} S i`, with the alternating coboundary.
  Here `X` is any type and the `S i` any subsets, which only makes (a) more general.
* Sheaf cohomology of the intersections is computed by cellular cochains of a CW structure
  on `T²` in which both circles are subcomplexes: 4 vertices (the crossing points), 8 edges
  (4 on each circle), 4 faces (2 bigons, 2 hexagons). The bicomplex has the cellular cochains
  of `T²`, of `X₀ ⊔ X₁` and of `X₀ ∩ X₁` as its columns `p = 0, 1, 2`, with the
  inclusion–exclusion restriction maps as horizontal differentials. Orientability shows up
  as the face coboundaries summing to zero.
* `E₁`, `E₂` and `d₂` are defined directly as subquotients (no general spectral sequence
  library is used); `d₂` is characterized by its zigzag graph.
-/

namespace OMA.S_mo_48221

/-- The points of `X` lying on none of the closed pieces `S i`, i.e. the open set `U`. -/
def outsideAll {X : Type*} {m : ℕ} (S : Fin m → Set X) : Set X :=
  {x : X | ∀ i : Fin m, x ∉ S i}

/-- Degree-`p` term of the inclusion–exclusion resolution, taken at the point `x`: one
copy of `A` for every `p`-element index set `I` with `x ∈ ⋂_{i ∈ I} S i`. -/
abbrev GermCochain {X : Type*} {m : ℕ} (S : Fin m → Set X) (A : Type*) (x : X) (p : ℕ) : Type _ :=
  {I : Finset (Fin m) // I.card = p ∧ ∀ i ∈ I, x ∈ S i} → A

/-- The Čech-type alternating coboundary between consecutive germ terms: a `(p+1)`-set `J`
receives `∑_{j ∈ J} (-1)^{#{k ∈ J, k < j}} f(J \ {j})`. -/
def germCoboundary {X : Type*} {m : ℕ} (S : Fin m → Set X) (A : Type*) [AddCommGroup A]
    (x : X) (p : ℕ) : GermCochain S A x p →+ GermCochain S A x (p + 1) where
  toFun f J :=
    ∑ j ∈ J.1.attach,
      ((-1 : ℤ) ^ (J.1.filter (· < j.1)).card) •
        f ⟨J.1.erase j.1,
          by rw [Finset.card_erase_of_mem j.2, J.2.1]; simp,
          fun i hi => J.2.2 i (Finset.mem_of_mem_erase hi)⟩
  map_zero' := by
    ext J
    simp [zsmul_zero]
  map_add' f g := by
    ext J
    simp only [Pi.add_apply, zsmul_add, Finset.sum_add_distrib]

/-- A cochain bicomplex of abelian groups concentrated in the first quadrant, with vertical
differential `vert` (raising `q`) and horizontal differential `horz` (raising `p`) that commute. -/
structure Bicomplex where
  grp : ℕ → ℕ → Type
  [inst : ∀ p q, AddCommGroup (grp p q)]
  vert : ∀ p q, grp p q →+ grp p (q + 1)
  horz : ∀ p q, grp p q →+ grp (p + 1) q
  vert_vert : ∀ p q x, vert p (q + 1) (vert p q x) = 0
  horz_horz : ∀ p q x, horz (p + 1) q (horz p q x) = 0
  vert_horz : ∀ p q x, vert (p + 1) q (horz p q x) = horz p (q + 1) (vert p q x)

instance instBicomplexGrp (K : Bicomplex) (p q : ℕ) : AddCommGroup (K.grp p q) :=
  K.inst p q

/-- `E₁^{p,q}`: the cohomology of the `p`-th column in degree `q`. -/
def FirstPage (K : Bicomplex) (p : ℕ) : ℕ → Type
  | 0 => (K.vert p 0).ker
  | q + 1 =>
    (K.vert p (q + 1)).ker ⧸ ((K.vert p q).range.comap (K.vert p (q + 1)).ker.subtype)

instance instFirstPageGrp (K : Bicomplex) (p : ℕ) : ∀ q, AddCommGroup (FirstPage K p q)
  | 0 => inferInstanceAs (AddCommGroup (K.vert p 0).ker)
  | q + 1 =>
    inferInstanceAs
      (AddCommGroup ((K.vert p (q + 1)).ker ⧸ ((K.vert p q).range.comap (K.vert p (q + 1)).ker.subtype)))

/-- `d₁ : E₁^{p,q} → E₁^{p+1,q}`, induced by the horizontal differential. -/
def firstPageDiff (K : Bicomplex) (p : ℕ) : ∀ q, FirstPage K p q →+ FirstPage K (p + 1) q
  | 0 =>
    { toFun := fun x =>
        (⟨K.horz p 0 x.1, by rw [AddMonoidHom.mem_ker, K.vert_horz, x.2, map_zero]⟩ : (K.vert (p + 1) 0).ker)
      map_zero' := by apply Subtype.ext; exact map_zero (K.horz p 0)
      map_add' := fun x y => by apply Subtype.ext; exact map_add (K.horz p 0) x.1 y.1 }
  | q + 1 =>
    QuotientAddGroup.lift
      ((K.vert p q).range.comap (K.vert p (q + 1)).ker.subtype)
      ((QuotientAddGroup.mk'
          ((K.vert (p + 1) q).range.comap (K.vert (p + 1) (q + 1)).ker.subtype)).comp
        { toFun := fun x =>
            ⟨K.horz p (q + 1) x.1, by rw [AddMonoidHom.mem_ker, K.vert_horz, x.2, map_zero]⟩
          map_zero' := by apply Subtype.ext; simp
          map_add' := fun x y => by apply Subtype.ext; simp })
      (by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        change QuotientAddGroup.mk
            (⟨K.horz p (q + 1) x, _⟩ : (K.vert (p + 1) (q + 1)).ker) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        refine ⟨K.horz p q y, ?_⟩
        change K.vert (p + 1) q (K.horz p q y) = K.horz p (q + 1) x
        rw [K.vert_horz, hy]
        rfl)

/-- `E₂^{p,q}`: the cohomology of `(E₁^{•,q}, d₁)` at `p`. -/
def SecondPage (K : Bicomplex) : ℕ → ℕ → Type
  | 0, q => (firstPageDiff K 0 q).ker
  | p + 1, q =>
    (firstPageDiff K (p + 1) q).ker ⧸ ((firstPageDiff K p q).range.comap (firstPageDiff K (p + 1) q).ker.subtype)

instance instSecondPageGrp (K : Bicomplex) : ∀ p q, AddCommGroup (SecondPage K p q)
  | 0, q => inferInstanceAs (AddCommGroup (firstPageDiff K 0 q).ker)
  | p + 1, q =>
    inferInstanceAs
      (AddCommGroup ((firstPageDiff K (p + 1) q).ker ⧸ ((firstPageDiff K p q).range.comap (firstPageDiff K (p + 1) q).ker.subtype)))

/-- The zigzag description of `d₂ : E₂^{0,1} → E₂^{2,0}`: `β` is obtained from `α` by picking a
vertical cocycle `x` representing `α`, a `y` with `vert y = horz x`, and taking the class of
`horz y`. -/
def TransgressesTo (K : Bicomplex) (α : SecondPage K 0 1) (β : SecondPage K 2 0) : Prop :=
  ∃ (x : (K.vert 0 1).ker) (y : K.grp 1 0) (hy : K.vert 1 0 y = K.horz 0 1 x.1),
    QuotientAddGroup.mk x = α.1 ∧
    β = QuotientAddGroup.mk
      (⟨(⟨K.horz 1 0 y, by rw [AddMonoidHom.mem_ker, K.vert_horz, hy, K.horz_horz]⟩ : FirstPage K 2 0),
        by
          change firstPageDiff K 2 0 ⟨K.horz 1 0 y, _⟩ = 0
          apply Subtype.ext
          exact K.horz_horz 1 0 y⟩ : (firstPageDiff K 2 0).ker)

/-- Cellular cochain groups of the bicomplex for the torus example. Column `0` is the torus
(4 vertices, 8 edges, 4 faces), column `1` is `X₀ ⊔ X₁` (each circle has 4 vertices and
4 edges), column `2` is `X₀ ∩ X₁` (4 points). -/
def torGrp : ℕ → ℕ → Type
  | 0, 0 => Fin 4 → ℤ
  | 0, 1 => (Fin 4 → ℤ) × (Fin 4 → ℤ)
  | 0, 2 => Fin 4 → ℤ
  | 1, 0 => (Fin 4 → ℤ) × (Fin 4 → ℤ)
  | 1, 1 => (Fin 4 → ℤ) × (Fin 4 → ℤ)
  | 2, 0 => Fin 4 → ℤ
  | _, _ => Fin 0 → ℤ

instance instTorGrp : ∀ p q, AddCommGroup (torGrp p q)
  | 0, 0 => inferInstanceAs (AddCommGroup (Fin 4 → ℤ))
  | 0, 1 => inferInstanceAs (AddCommGroup ((Fin 4 → ℤ) × (Fin 4 → ℤ)))
  | 0, 2 => inferInstanceAs (AddCommGroup (Fin 4 → ℤ))
  | 1, 0 => inferInstanceAs (AddCommGroup ((Fin 4 → ℤ) × (Fin 4 → ℤ)))
  | 1, 1 => inferInstanceAs (AddCommGroup ((Fin 4 → ℤ) × (Fin 4 → ℤ)))
  | 2, 0 => inferInstanceAs (AddCommGroup (Fin 4 → ℤ))
  | 0, _ + 3 => inferInstanceAs (AddCommGroup (Fin 0 → ℤ))
  | 1, _ + 2 => inferInstanceAs (AddCommGroup (Fin 0 → ℤ))
  | 2, _ + 1 => inferInstanceAs (AddCommGroup (Fin 0 → ℤ))
  | _ + 3, _ => inferInstanceAs (AddCommGroup (Fin 0 → ℤ))

/-- Vertex-to-edge coboundary of the torus: edge `i` of either circle runs from vertex `i`
to vertex `i + 1`. -/
def torCob00 : (Fin 4 → ℤ) →+ (Fin 4 → ℤ) × (Fin 4 → ℤ) where
  toFun f := (fun i => f (i + 1) - f i, fun i => f (i + 1) - f i)
  map_zero' := Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)
  map_add' f g :=
    Prod.ext (funext fun i => by simp only [Pi.add_apply, Prod.fst_add]; omega)
      (funext fun i => by simp only [Pi.add_apply, Prod.snd_add]; omega)

/-- Edge-to-face coboundary of the torus: two bigons (faces `0`, `1`) and two hexagons
(faces `2`, `3`). -/
def torCob01 : (Fin 4 → ℤ) × (Fin 4 → ℤ) →+ (Fin 4 → ℤ) where
  toFun c k :=
    match k with
    | ⟨0, _⟩ => c.1 1 - c.2 1
    | ⟨1, _⟩ => c.2 3 - c.1 3
    | ⟨2, _⟩ => c.1 0 + c.2 1 + c.1 2 - c.2 2 - c.1 1 - c.2 0
    | ⟨3, _⟩ => c.1 3 + c.2 0 - c.1 0 - c.2 3 - c.1 2 + c.2 2
  map_zero' := by
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp
  map_add' c d := by
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
      omega

/-- Vertex-to-edge coboundary on the disjoint union of the two circles. -/
def torCob10 : (Fin 4 → ℤ) × (Fin 4 → ℤ) →+ (Fin 4 → ℤ) × (Fin 4 → ℤ) where
  toFun f := (fun i => f.1 (i + 1) - f.1 i, fun i => f.2 (i + 1) - f.2 i)
  map_zero' := Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)
  map_add' f g :=
    Prod.ext (funext fun i => by simp only [Pi.add_apply, Prod.fst_add]; omega)
      (funext fun i => by simp only [Pi.add_apply, Prod.snd_add]; omega)

/-- Signed restriction from `X₀ ⊔ X₁` to the four crossing points: `f ↦ f|X₁ - f|X₀`. -/
def torRes10 : (Fin 4 → ℤ) × (Fin 4 → ℤ) →+ (Fin 4 → ℤ) where
  toFun f := f.2 - f.1
  map_zero' := funext fun _ => by simp
  map_add' f g := funext fun i => by
    simp only [Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.snd_add]
    omega

/-- All vertical differentials of the torus bicomplex. -/
def torVert : ∀ p q, torGrp p q →+ torGrp p (q + 1)
  | 0, 0 => torCob00
  | 0, 1 => torCob01
  | 1, 0 => torCob10
  | 0, _ + 2 => 0
  | 1, _ + 1 => 0
  | _ + 2, _ => 0

/-- All horizontal (restriction) differentials of the torus bicomplex. -/
def torHorz : ∀ p q, torGrp p q →+ torGrp (p + 1) q
  | 0, 0 =>
    { toFun := fun f => (f, f)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  | 0, 1 =>
    { toFun := fun c => c
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  | 1, 0 => torRes10
  | 0, _ + 2 => 0
  | 1, _ + 1 => 0
  | _ + 2, _ => 0

/-- The inclusion–exclusion bicomplex of `(T²; X₀, X₁)`. -/
def torusBicomplex : Bicomplex where
  grp := torGrp
  vert := torVert
  horz := torHorz
  vert_vert := by
    intro p q x
    match p, q with
    | 0, 0 =>
      funext ⟨k, hk⟩
      change torCob01 (torCob00 x) ⟨k, hk⟩ = 0
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        dsimp [torCob00, torCob01]
        omega
    | 0, _ + 1 => simp [torVert]
    | 1, _ => simp [torVert]
    | _ + 2, _ => simp [torVert]
  horz_horz := by
    intro p q x
    match p, q with
    | 0, 0 =>
      funext i
      change torRes10 (x, x) i = 0
      dsimp [torRes10]
      omega
    | 0, _ + 1 => simp [torHorz]
    | _ + 1, _ => simp [torHorz]
  vert_horz := by
    intro p q x
    match p, q with
    | 0, 0 => rfl
    | 0, _ + 1 => simp [torVert, torHorz]
    | 1, _ => simp [torVert, torHorz]
    | _ + 2, _ => simp [torVert, torHorz]

/-- Part (a): at every point the inclusion–exclusion resolution is a complex, it is exact
in positive degrees, and in degree `0` its cocycles are everything on `U` and nothing off `U`. -/
def GermResolutionExact : Prop :=
  ∀ {X : Type} {m : ℕ} (S : Fin m → Set X) {A : Type} [AddCommGroup A] (x : X),
    (x ∈ outsideAll S → (germCoboundary S A x 0).ker = ⊤) ∧
    (x ∉ outsideAll S → (germCoboundary S A x 0).ker = ⊥) ∧
    (∀ p : ℕ, (germCoboundary S A x (p + 1)).comp (germCoboundary S A x p) = 0) ∧
    (∀ p : ℕ, (germCoboundary S A x (p + 1)).ker = (germCoboundary S A x p).range)

/-- Part (b): the zigzag recipe is the graph of a unique homomorphism `E₂^{0,1} → E₂^{2,0}`. -/
def TransgressionWellDefined : Prop :=
  ∀ K : Bicomplex, ∃! δ : SecondPage K 0 1 →+ SecondPage K 2 0,
    ∀ α : SecondPage K 0 1, TransgressesTo K α (δ α)

theorem main :
    GermResolutionExact ∧ TransgressionWellDefined ∧
    ((∀ c : (Fin 4 → ℤ) × (Fin 4 → ℤ), ∑ k : Fin 4, torCob01 c k = 0) ∧
      Subsingleton (SecondPage torusBicomplex 0 0) ∧
      Subsingleton (SecondPage torusBicomplex 1 0) ∧
      Nonempty (SecondPage torusBicomplex 2 0 ≃+ (Fin 3 → ℤ)) ∧
      Nonempty (SecondPage torusBicomplex 0 1 ≃+ ℤ) ∧
      Nonempty (SecondPage torusBicomplex 1 1 ≃+ ℤ) ∧
      Subsingleton (SecondPage torusBicomplex 2 1) ∧
      Nonempty (SecondPage torusBicomplex 0 2 ≃+ ℤ) ∧
      Subsingleton (SecondPage torusBicomplex 1 2) ∧
      Subsingleton (SecondPage torusBicomplex 2 2) ∧
      ∃ δ : SecondPage torusBicomplex 0 1 →+ SecondPage torusBicomplex 2 0,
        (∀ α, TransgressesTo torusBicomplex α (δ α)) ∧ Function.Injective δ ∧ δ ≠ 0 ∧
        ∃ (e₂₀ : SecondPage torusBicomplex 2 0 ≃+ (Fin 3 → ℤ))
          (e₀₁ : SecondPage torusBicomplex 0 1 ≃+ ℤ),
          ∀ α, e₂₀ (δ α) = ![e₀₁ α, e₀₁ α, 0]) := by
  sorry

end OMA.S_mo_48221
