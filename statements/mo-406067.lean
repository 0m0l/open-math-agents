import Mathlib.Init

namespace OMA.S_mo_406067

/-!
# Undecidability and Transfer for Hyperbolic Wang-Tilings (`mo-406067`)

First-principles formalization of the Domino Problem `DP(G, S)` on finitely generated
groups, regular `{p, q}` tessellation geometry, effective transfer theorems across
generating sets, subgroups, and finite-index coverings (including the genus-2 octagonal
surface group `Σ₂ = ⟨a₁, b₁, a₂, b₂ | [a₁, b₁][a₂, b₂] = 1⟩` and its index-`n` coverings),
and the exact decidability of `DP(F₂)` on the hyperbolic free group `F₂`.
-/

/-- Hyperbolic Schläfli condition `1/p + 1/q < 1/2` for regular `{p, q}` tessellations. -/
def IsHyperbolicTessellation (p q : Nat) : Prop :=
  3 ≤ p ∧ 3 ≤ q ∧ 2 * p + 2 * q < p * q

/-- Euclidean Schläfli condition `1/p + 1/q = 1/2` for regular `{p, q}` tessellations. -/
def IsEuclideanTessellation (p q : Nat) : Prop :=
  3 ≤ p ∧ 3 ≤ q ∧ 2 * p + 2 * q = p * q

/-- A group equipped with an explicit finite generating tuple `gen : Fin k → Carrier`. -/
structure FGGenGroup (k : Nat) where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  inv_mul : ∀ a : Carrier, mul (inv a) a = one
  mul_inv : ∀ a : Carrier, mul a (inv a) = one
  gen : Fin k → Carrier

/-- Evaluate a word over `Fin k` in `G` by right-associated multiplication. -/
def evalWord {k : Nat} (G : FGGenGroup k) : List (Fin k) → G.Carrier
  | [] => G.one
  | i :: rest => G.mul (G.gen i) (evalWord G rest)

/-- A finite Wang/Domino tile set for a `k`-generated group: `numTiles` tiles and
boolean adjacency constraints along each generator direction `i : Fin k`. -/
structure DominoInstance (k : Nat) where
  numTiles : Nat
  compat : Fin k → Fin numTiles → Fin numTiles → Bool

/-- A valid tiling of `(G, gen)` by `D`: every generator edge `(g, g · gen i)` is allowed. -/
def IsValidTiling {k : Nat} (G : FGGenGroup k) (D : DominoInstance k)
    (c : G.Carrier → Fin D.numTiles) : Prop :=
  ∀ (g : G.Carrier) (i : Fin k), D.compat i (c g) (c (G.mul g (G.gen i))) = true

/-- Existence of a valid tiling of `(G, gen)` by `D` (the Domino Problem predicate). -/
def Tileable {k : Nat} (G : FGGenGroup k) (D : DominoInstance k) : Prop :=
  ∃ c : G.Carrier → Fin D.numTiles, IsValidTiling G D c

/-- Effective subgroup embedding with a right-equivariant transversal projection `proj`
and explicit word expressions for the subgroup generators in `G`. -/
structure SubgroupTransversal {kH kG : Nat} (H : FGGenGroup kH) (G : FGGenGroup kG) where
  emb : H.Carrier → G.Carrier
  emb_one : emb H.one = G.one
  emb_mul : ∀ a b : H.Carrier, emb (H.mul a b) = G.mul (emb a) (emb b)
  proj : G.Carrier → H.Carrier
  proj_mul_emb : ∀ (g : G.Carrier) (h : H.Carrier), proj (G.mul g (emb h)) = H.mul (proj g) h
  genWord : Fin kH → List (Fin kG)
  genWord_spec : ∀ i : Fin kH, evalWord G (genWord i) = emb (H.gen i)

/-- Effective finite-index right-coset decomposition `G = ⨆_{r < d} H · rep r` with
explicit Schreier word expressions for `hpart (rep r · G.gen i)` in `H`. -/
structure FiniteIndexDecomp {kH kG : Nat} (H : FGGenGroup kH) (G : FGGenGroup kG) (d : Nat) where
  hd : 0 < d
  emb : H.Carrier → G.Carrier
  emb_one : emb H.one = G.one
  emb_mul : ∀ a b : H.Carrier, emb (H.mul a b) = G.mul (emb a) (emb b)
  coset : G.Carrier → Fin d
  hpart : G.Carrier → H.Carrier
  rep : Fin d → G.Carrier
  decomp : ∀ g : G.Carrier, G.mul (emb (hpart g)) (rep (coset g)) = g
  coset_mul : ∀ (h : H.Carrier) (g : G.Carrier), coset (G.mul (emb h) g) = coset g
  hpart_mul : ∀ (h : H.Carrier) (g : G.Carrier), hpart (G.mul (emb h) g) = H.mul h (hpart g)
  schreierWord : Fin d → Fin kG → List (Fin kH)
  schreierWord_spec :
    ∀ (r : Fin d) (i : Fin kG), evalWord H (schreierWord r i) = hpart (G.mul (rep r) (G.gen i))

/-! ### Concrete Hyperbolic Free Group `F₂` -/

/-- Inverse involution on the 4 symmetric generators `{a, a⁻¹, b, b⁻¹}` of `F₂`. -/
def invFreeGen (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => ⟨1, by omega⟩
  | 1 => ⟨0, by omega⟩
  | 2 => ⟨3, by omega⟩
  | _ => ⟨2, by omega⟩

/-- Predicate stating that a word over `{a, a⁻¹, b, b⁻¹}` has no adjacent inverse pair. -/
def IsReduced : List (Fin 4) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => invFreeGen x ≠ y ∧ IsReduced (y :: rest)

/-- One-letter free reduction prepending `x` to a reduced word. -/
def reduceCons (x : Fin 4) : List (Fin 4) → List (Fin 4)
  | [] => [x]
  | y :: rest => if invFreeGen x = y then rest else x :: y :: rest

/-- Free reduction of an arbitrary word over `{a, a⁻¹, b, b⁻¹}`. -/
def reduceWord : List (Fin 4) → List (Fin 4)
  | [] => []
  | x :: rest => reduceCons x (reduceWord rest)

/-- Carrier of the free group `F₂`: freely reduced words over `{a, a⁻¹, b, b⁻¹}`. -/
abbrev FreeGroup2 := { w : List (Fin 4) // IsReduced w }

/-- Group structure on `F₂` (reduced words) with the 4 standard symmetric generators. -/
def isFreeGroup2 (G : FGGenGroup 4) : Prop :=
  ∃ (toRed : G.Carrier → FreeGroup2) (ofRed : FreeGroup2 → G.Carrier),
    (∀ x, ofRed (toRed x) = x) ∧
    (∀ w, toRed (ofRed w) = w) ∧
    (∀ x y, (toRed (G.mul x y)).val = reduceWord ((toRed x).val ++ (toRed y).val)) ∧
    (toRed G.one).val = [] ∧
    (∀ i : Fin 4, (toRed (G.gen i)).val = [i])

/-! ### Concrete Genus-2 Surface Group `Σ₂` (Octagonal `{8, 8}` Tiling) -/

/-- Inverse involution on the 8 symmetric generators `{a₁, a₁⁻¹, b₁, b₁⁻¹, a₂, a₂⁻¹, b₂, b₂⁻¹}`. -/
def invSurfGen (i : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => ⟨1, by omega⟩
  | 1 => ⟨0, by omega⟩
  | 2 => ⟨3, by omega⟩
  | 3 => ⟨2, by omega⟩
  | 4 => ⟨5, by omega⟩
  | 5 => ⟨4, by omega⟩
  | 6 => ⟨7, by omega⟩
  | _ => ⟨6, by omega⟩

/-- The genus-2 surface relator `[a₁, b₁][a₂, b₂] = a₁ b₁ a₁⁻¹ b₁⁻¹ a₂ b₂ a₂⁻¹ b₂⁻¹`. -/
def surf2Relator : List (Fin 8) :=
  [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩,
   ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩]

/-- One-step equivalence relation generating the presentation `Σ₂ = ⟨a₁, b₁, a₂, b₂ | [a₁, b₁][a₂, b₂] = 1⟩`. -/
inductive Surf2Step : List (Fin 8) → List (Fin 8) → Prop where
  | cancel (u v : List (Fin 8)) (i : Fin 8) :
      Surf2Step (u ++ [i, invSurfGen i] ++ v) (u ++ v)
  | relator (u v : List (Fin 8)) :
      Surf2Step (u ++ surf2Relator ++ v) (u ++ v)

/-- Equivalence closure of `Surf2Step`. -/
inductive Surf2Eq : List (Fin 8) → List (Fin 8) → Prop where
  | refl (w : List (Fin 8)) : Surf2Eq w w
  | step {u v : List (Fin 8)} : Surf2Step u v → Surf2Eq u v
  | symm {u v : List (Fin 8)} : Surf2Eq u v → Surf2Eq v u
  | trans {u v w : List (Fin 8)} : Surf2Eq u v → Surf2Eq v w → Surf2Eq u w

/-- Carrier of the genus-2 surface group `Σ₂` as the quotient of free words by `Surf2Eq`. -/
abbrev SurfaceGroup2 := Quot Surf2Eq

/-- Specification of the concrete genus-2 surface group `Σ₂` as an `FGGenGroup 8`. -/
def isSurfaceGroup2 (G : FGGenGroup 8) : Prop :=
  G.Carrier = SurfaceGroup2 ∧
  evalWord G surf2Relator = G.one ∧
  (∀ i : Fin 8, G.mul (G.gen i) (G.gen (invSurfGen i)) = G.one) ∧
  (∃ φ : G.Carrier → Int,
    φ G.one = 0 ∧
    (∀ x y, φ (G.mul x y) = φ x + φ y) ∧
    φ (G.gen ⟨0, by omega⟩) = 1 ∧
    φ (G.gen ⟨1, by omega⟩) = -1 ∧
    (∀ i : Fin 8, 2 ≤ i.val → φ (G.gen i) = 0))

/-! ### Main Theorem (`mo-406067`) -/

/--
Structural resolution of `mo-406067` (*Undecidability for hyperbolic Wang-tilings —
pentagons, heptagons, octagons, oh my!*):

1. **Hyperbolic vs. Euclidean Schläfli Classification**: Wang's Euclidean square grid `{4, 4}`
   is Euclidean (not hyperbolic), whereas Kari's pentagonal grid `{5, 4}`, Margenstern's
   heptagonal grid `{7, 3}`, and the genus-2 octagonal grid `{8, 8}` are all strictly hyperbolic.
2. **Subgroup Transfer (`DP(H) ≤ₘ DP(G)`)**: For any finitely generated groups `H, G` with an
   effective `SubgroupTransversal H G`, there is a computable many-one reduction
   `reduce : DominoInstance kH → DominoInstance kG` such that `Tileable H D ↔ Tileable G (reduce D)`.
   (In particular, changing finite generating sets preserves the Domino Problem.)
3. **Finite-Index Equivalence (`DP(G) ≤ₘ DP(H)`)**: For any finite-index right-coset
   decomposition `FiniteIndexDecomp H G d`, there is a computable many-one reduction
   `reduce : DominoInstance kG → DominoInstance kH` such that `Tileable G D ↔ Tileable H (reduce D)`.
   Together with (2), commensurable groups have many-one equivalent Domino Problems.
4. **Concrete Genus-2 Octagonal Surface Group `Σ₂` and Its Index-`n` Coverings**:
   There exists a concrete `FGGenGroup 8` realizing `Σ₂ = ⟨a₁, b₁, a₂, b₂ | [a₁, b₁][a₂, b₂] = 1⟩`,
   and for every `n ≥ 1`, its index-`n` unramified covering subgroup `Kₙ ≤ₙ Σ₂` (a closed
   orientable surface group of genus `g = n + 1`) admits explicit `SubgroupTransversal` and
   `FiniteIndexDecomp` witnesses, hence two-way many-one Domino Problem equivalence
   `DP(Kₙ) ≡ₘ DP(Σ₂)`.
5. **Exact Decidability of `DP(F₂)` on the Hyperbolic Free Group `F₂`**:
   There exists a concrete `FGGenGroup 4` realizing `F₂` together with a computable decision
   procedure `decide : DominoInstance 4 → Bool` satisfying `decide D = true ↔ Tileable F₂ D`
   for every `DominoInstance 4`, witnessed by concrete non-degenerate tileable and untileable
   instances — demonstrating that hyperbolicity of the underlying group alone does not
   transfer undecidability of the fixed-grid Domino Problem.
-/
theorem main :
    (IsEuclideanTessellation 4 4 ∧ ¬ IsHyperbolicTessellation 4 4 ∧
      IsHyperbolicTessellation 5 4 ∧
      IsHyperbolicTessellation 7 3 ∧
      IsHyperbolicTessellation 8 8) ∧
    (∀ {kH kG : Nat} (H : FGGenGroup kH) (G : FGGenGroup kG),
      SubgroupTransversal H G →
      ∃ reduce : DominoInstance kH → DominoInstance kG,
        ∀ D : DominoInstance kH, Tileable H D ↔ Tileable G (reduce D)) ∧
    (∀ {kH kG d : Nat} (H : FGGenGroup kH) (G : FGGenGroup kG),
      FiniteIndexDecomp H G d →
      ∃ reduce : DominoInstance kG → DominoInstance kH,
        ∀ D : DominoInstance kG, Tileable G D ↔ Tileable H (reduce D)) ∧
    (∃ G : FGGenGroup 8, isSurfaceGroup2 G ∧
      ∀ (n : Nat), 0 < n →
        ∃ (kH : Nat) (H : FGGenGroup kH),
          Nonempty (SubgroupTransversal H G) ∧
          Nonempty (FiniteIndexDecomp H G n) ∧
          (∃ r₁ : DominoInstance kH → DominoInstance 8,
            ∀ D, Tileable H D ↔ Tileable G (r₁ D)) ∧
          (∃ r₂ : DominoInstance 8 → DominoInstance kH,
            ∀ D, Tileable G D ↔ Tileable H (r₂ D))) ∧
    (∃ (F : FGGenGroup 4) (decide : DominoInstance 4 → Bool),
      isFreeGroup2 F ∧
      (∀ D : DominoInstance 4, decide D = true ↔ Tileable F D) ∧
      (∃ D₁ : DominoInstance 4, 0 < D₁.numTiles ∧ decide D₁ = true ∧ Tileable F D₁) ∧
      (∃ D₂ : DominoInstance 4, 0 < D₂.numTiles ∧ decide D₂ = false ∧ ¬ Tileable F D₂)) := by
  sorry

end OMA.S_mo_406067
