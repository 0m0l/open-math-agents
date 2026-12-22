import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1
import Mathlib

/-! # Kelly's tree reconstruction theorem
This file assembles the project's proofs for paths, induced-subtree counting,
and the central and bicentral cases. The original contributors are
@green-notes, @jared-jasinski and Marcus Buffett. @Deldor14 supplied the
small-branch, odd straight-arm and even large-branch cases and the assembly.
The attributed building blocks are reproduced from the Left to Solve repository
at 5c1b834, with the new verified cases incorporated below.
-/


/-
Reduction `ReconstructionConjecture.reconstruction_conjecture.variants.tree.R1` of Kelly's theorem
for trees. Proves Kelly's edge-count, degree-sequence, acyclicity, and tree-recognition lemmas
in-file, reducing the conjecture to four modular subgoals: path/degree-le-2 trees, Kelly's
induced-subgraph counting lemma, central (even diameter) non-path trees, and bicentral (odd
diameter) non-path trees.
-/

-- Reduction ReconstructionConjecture.reconstruction_conjecture.variants.tree.R1 of Trees are reconstructible
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.



/-
Reduction `ReconstructionConjecture.reconstruction_conjecture.variants.tree.R1.H3.R1` of the central
(even diameter) non-path tree case of Kelly's theorem (`H3` of `tree.R1`). Proves the radius-1
star case in-file and splits the remainder into four modular subgoals:
1. `H1`: Diameter equality and unique center existence (`G.diam = H.diam = 2 * r`, `r >= 1`).
2. `H2`: Center degree equality and singleton-limb elimination (for `r >= 2`).
3. `H3`: Isomorphism when every center component has cardinality at most `r`.
4. `H4`: Isomorphism when some center component has cardinality strictly greater than `r`.
-/

-- Reduction ReconstructionConjecture.reconstruction_conjecture.variants.tree.R1.H3.R1
-- Credit: @green-notes

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1_H3_R1

open SimpleGraph

def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W],
    3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W),
      G.IsTree → H.IsTree →
      (∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) →
      (∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard) →
      (∃ v : V, 3 ≤ (G.neighborSet v).ncard) →
      Even G.diam →
      (∀ (U : Type) [Fintype U] (Q : SimpleGraph U),
        Fintype.card U < Fintype.card V →
        {S : Finset V | Nonempty (G.induce (S : Set V) ≃g Q)}.ncard =
          {T : Finset W | Nonempty (H.induce (T : Set W) ≃g Q)}.ncard) →
      ∃ (r : ℕ) (cG : V) (cH : W),
        1 ≤ r ∧ G.diam = 2 * r ∧ H.diam = 2 * r ∧
        G.eccent cG = r ∧ H.eccent cH = r ∧
        (∀ v : V, v ≠ cG → (r : ℕ∞) < G.eccent v) ∧
        (∀ w : W, w ≠ cH → (r : ℕ∞) < H.eccent w)

def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W],
    3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W),
      G.IsTree → H.IsTree →
      (∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) →
      (∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard) →
      (∃ v : V, 3 ≤ (G.neighborSet v).ncard) →
      ∀ (r : ℕ) (cG : V) (cH : W),
        2 ≤ r → G.diam = 2 * r → H.diam = 2 * r →
        G.eccent cG = r → H.eccent cH = r →
        (∀ v : V, v ≠ cG → (r : ℕ∞) < G.eccent v) →
        (∀ w : W, w ≠ cH → (r : ℕ∞) < H.eccent w) →
        (∀ (U : Type) [Fintype U] (Q : SimpleGraph U),
          Fintype.card U < Fintype.card V →
          {S : Finset V | Nonempty (G.induce (S : Set V) ≃g Q)}.ncard =
            {T : Finset W | Nonempty (H.induce (T : Set W) ≃g Q)}.ncard) →
        Nonempty (G ≃g H) ∨
          ((G.neighborSet cG).ncard = (H.neighborSet cH).ncard ∧
            (∀ v : V, G.Adj cG v → 2 ≤ (G.neighborSet v).ncard) ∧
            (∀ w : W, H.Adj cH w → 2 ≤ (H.neighborSet w).ncard))

def H3 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W],
    3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W),
      G.IsTree → H.IsTree →
      (∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) →
      (∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard) →
      (∃ v : V, 3 ≤ (G.neighborSet v).ncard) →
      ∀ (r : ℕ) (cG : V) (cH : W),
        2 ≤ r → G.diam = 2 * r → H.diam = 2 * r →
        G.eccent cG = r → H.eccent cH = r →
        (∀ v : V, v ≠ cG → (r : ℕ∞) < G.eccent v) →
        (∀ w : W, w ≠ cH → (r : ℕ∞) < H.eccent w) →
        (∀ (U : Type) [Fintype U] (Q : SimpleGraph U),
          Fintype.card U < Fintype.card V →
          {S : Finset V | Nonempty (G.induce (S : Set V) ≃g Q)}.ncard =
            {T : Finset W | Nonempty (H.induce (T : Set W) ≃g Q)}.ncard) →
        (G.neighborSet cG).ncard = (H.neighborSet cH).ncard →
        (∀ v : V, G.Adj cG v → 2 ≤ (G.neighborSet v).ncard) →
        (∀ w : W, H.Adj cH w → 2 ≤ (H.neighborSet w).ncard) →
        (∀ C : (G.induce {cG}ᶜ).ConnectedComponent, C.supp.ncard ≤ r) →
        (∀ D : (H.induce {cH}ᶜ).ConnectedComponent, D.supp.ncard ≤ r) →
        Nonempty (G ≃g H)

def H4 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W],
    3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W),
      G.IsTree → H.IsTree →
      (∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) →
      (∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard) →
      (∃ v : V, 3 ≤ (G.neighborSet v).ncard) →
      ∀ (r : ℕ) (cG : V) (cH : W),
        2 ≤ r → G.diam = 2 * r → H.diam = 2 * r →
        G.eccent cG = r → H.eccent cH = r →
        (∀ v : V, v ≠ cG → (r : ℕ∞) < G.eccent v) →
        (∀ w : W, w ≠ cH → (r : ℕ∞) < H.eccent w) →
        (∀ (U : Type) [Fintype U] (Q : SimpleGraph U),
          Fintype.card U < Fintype.card V →
          {S : Finset V | Nonempty (G.induce (S : Set V) ≃g Q)}.ncard =
            {T : Finset W | Nonempty (H.induce (T : Set W) ≃g Q)}.ncard) →
        (G.neighborSet cG).ncard = (H.neighborSet cH).ncard →
        (∀ v : V, G.Adj cG v → 2 ≤ (G.neighborSet v).ncard) →
        (∀ w : W, H.Adj cH w → 2 ≤ (H.neighborSet w).ncard) →
        ((∃ C : (G.induce {cG}ᶜ).ConnectedComponent, r < C.supp.ncard) ∨
          (∃ D : (H.induce {cH}ᶜ).ConnectedComponent, r < D.supp.ncard)) →
        Nonempty (G ≃g H)

section StarRadiusOne

open Classical

private lemma adj_iff_center_of_eccent_one {U : Type} (T : SimpleGraph U) (hT : T.IsTree)
    (c : U) (hecc : T.eccent c = 1) (a b : U) :
    T.Adj a b ↔ (a = c ∧ b ≠ c) ∨ (b = c ∧ a ≠ c) := by
  have hadj : ∀ x : U, c ≠ x → T.Adj c x := (T.eccent_le_one_iff c).mp hecc.le
  constructor
  · intro hab
    by_cases hac : a = c
    · exact Or.inl ⟨hac, fun hbc => T.ne_of_adj hab (hac.trans hbc.symm)⟩
    · by_cases hbc : b = c
      · exact Or.inr ⟨hbc, hac⟩
      · have h1 : T.dist c a = 1 := dist_eq_one_iff_adj.mpr (hadj a (Ne.symm hac))
        have h2 : T.dist c b = 1 := dist_eq_one_iff_adj.mpr (hadj b (Ne.symm hbc))
        exact False.elim (hT.dist_ne_of_adj c hab (h1.trans h2.symm))
  · rintro (⟨rfl, hbc⟩ | ⟨rfl, hac⟩)
    · exact hadj b (Ne.symm hbc)
    · exact (hadj a (Ne.symm hac)).symm

private lemma iso_of_eccent_one {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V ≃ W) (hTG : G.IsTree) (hTH : H.IsTree) (cG : V) (cH : W)
    (heccG : G.eccent cG = 1) (heccH : H.eccent cH = 1) :
    Nonempty (G ≃g H) := by
  classical
  let τ : V ≃ W := σ.trans (Equiv.swap (σ cG) cH)
  have hτc : τ cG = cH := by simp [τ]
  refine ⟨⟨τ, ?_⟩⟩
  intro a b
  rw [adj_iff_center_of_eccent_one H hTH cH heccH,
      adj_iff_center_of_eccent_one G hTG cG heccG]
  have ha : τ a = cH ↔ a = cG := by
    rw [← hτc]
    exact τ.apply_eq_iff_eq
  have hb : τ b = cH ↔ b = cG := by
    rw [← hτc]
    exact τ.apply_eq_iff_eq
  simp only [ne_eq, ha, hb]

end StarRadiusOne

theorem main : H1 → H2 → H3 → H4 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1.H3 := by
  intro h1 h2 h3 h4 V W _ _ hV G H σ hTG hTH hσ hdeg hnonpath heven hsub
  obtain ⟨r, cG, cH, hr1, hdiamG, hdiamH, heccG, heccH, huG, huH⟩ :=
    h1 hV G H σ hTG hTH hσ hdeg hnonpath heven hsub
  by_cases hr2 : 2 ≤ r
  · rcases h2 hV G H σ hTG hTH hσ hdeg hnonpath r cG cH hr2 hdiamG hdiamH heccG heccH huG huH hsub with
      hiso | ⟨hdegc, hnoleafG, hnoleafH⟩
    · exact hiso
    · by_cases hG : ∃ C : (G.induce {cG}ᶜ).ConnectedComponent, r < C.supp.ncard
      · exact h4 hV G H σ hTG hTH hσ hdeg hnonpath r cG cH hr2 hdiamG hdiamH heccG heccH huG huH hsub
          hdegc hnoleafG hnoleafH (Or.inl hG)
      · by_cases hH : ∃ D : (H.induce {cH}ᶜ).ConnectedComponent, r < D.supp.ncard
        · exact h4 hV G H σ hTG hTH hσ hdeg hnonpath r cG cH hr2 hdiamG hdiamH heccG heccH huG huH hsub
            hdegc hnoleafG hnoleafH (Or.inr hH)
        · exact h3 hV G H σ hTG hTH hσ hdeg hnonpath r cG cH hr2 hdiamG hdiamH heccG heccH huG huH hsub
            hdegc hnoleafG hnoleafH
            (fun C => Nat.le_of_not_lt fun hlt => hG ⟨C, hlt⟩)
            (fun D => Nat.le_of_not_lt fun hlt => hH ⟨D, hlt⟩)
  · have hr_eq : r = 1 := by omega
    subst hr_eq
    simp only [Nat.cast_one] at heccG heccH
    exact iso_of_eccent_one G H σ hTG hTH cG cH heccG heccH

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1_H3_R1


-- Reduction ReconstructionConjecture.reconstruction_conjecture.variants.tree.R1.H4.R1 of step ReconstructionConjecture.reconstruction_conjecture.variants.tree.R1.H4
-- Credit: @green-notes

/-
Splits the bicentral (odd-diameter) non-path tree reconstruction step `tree.R1.H4` into four
independent mathematical subgoals:
1. `H1`: Diameter preservation (`3 ≤ G.diam` and `G.diam = H.diam`) for non-path hypomorphic trees
   via Kelly's subgraph-counting hypothesis on a diametral path.
2. `H2`: Jordan's bicenter decomposition for any finite tree of odd diameter `2 * r + 1 ≥ 3`:
   existence of the central edge `{c₁, c₂} = T.center`, metric partition into two trees of height
   at most `r`, and distance factorization across `{c₁, c₂}`.
3. `H3`: Kelly's non-path-limb reconstruction when all four central limbs have size `≥ r + 2`
   (counting induced subtrees of diameter `2 * r + 1` with one limb a path of length `r`).
4. `H4`: Kelly's path-limb reconstruction when at least one central limb has size `≤ r + 1`
   (i.e. is a path of length `r`).
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1_H4_R1

open SimpleGraph ReconstructionConjecture

def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W],
    3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W),
      G.IsTree → H.IsTree →
      (∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard) →
      (∃ v : V, 3 ≤ (G.neighborSet v).ncard) →
      Odd G.diam →
      (∀ (U : Type) [Fintype U] (Q : SimpleGraph U),
        Fintype.card U < Fintype.card V →
        {S : Finset V | Nonempty (G.induce (S : Set V) ≃g Q)}.ncard =
          {T : Finset W | Nonempty (H.induce (T : Set W) ≃g Q)}.ncard) →
      3 ≤ G.diam ∧ G.diam = H.diam

def H2 : Prop :=
  ∀ {U : Type} [Fintype U] (T : SimpleGraph U),
    T.IsTree → 3 ≤ T.diam → Odd T.diam →
    ∃ c₁ c₂ : U, T.Adj c₁ c₂ ∧
      T.center = {c₁, c₂} ∧
      (∀ x : U, T.dist x c₁ ≠ T.dist x c₂) ∧
      (∀ x : U, T.dist x c₁ < T.dist x c₂ → T.dist x c₁ ≤ (T.diam - 1) / 2) ∧
      (∀ x : U, T.dist x c₂ < T.dist x c₁ → T.dist x c₂ ≤ (T.diam - 1) / 2) ∧
      (T.induce {x : U | T.dist x c₁ < T.dist x c₂}).IsTree ∧
      (T.induce {x : U | T.dist x c₂ < T.dist x c₁}).IsTree ∧
      (∀ x y : U, T.dist x c₁ < T.dist x c₂ → T.dist y c₂ < T.dist y c₁ →
        T.dist x y = T.dist x c₁ + 1 + T.dist c₂ y)

def H3 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    G.IsTree → H.IsTree → Fintype.card V = Fintype.card W →
    ∀ r : ℕ, 1 ≤ r → G.diam = 2 * r + 1 → H.diam = 2 * r + 1 →
      (∀ (U : Type) [Fintype U] (Q : SimpleGraph U),
        Fintype.card U < Fintype.card V →
        {S : Finset V | Nonempty (G.induce (S : Set V) ≃g Q)}.ncard =
          {T : Finset W | Nonempty (H.induce (T : Set W) ≃g Q)}.ncard) →
      ∀ c₁ c₂ : V, G.Adj c₁ c₂ →
        (∀ x : V, G.dist x c₁ ≠ G.dist x c₂) →
        (∀ x : V, G.dist x c₁ < G.dist x c₂ → G.dist x c₁ ≤ r) →
        (∀ x : V, G.dist x c₂ < G.dist x c₁ → G.dist x c₂ ≤ r) →
        (G.induce {x : V | G.dist x c₁ < G.dist x c₂}).IsTree →
        (G.induce {x : V | G.dist x c₂ < G.dist x c₁}).IsTree →
        (∀ x y : V, G.dist x c₁ < G.dist x c₂ → G.dist y c₂ < G.dist y c₁ →
          G.dist x y = G.dist x c₁ + 1 + G.dist c₂ y) →
        r + 2 ≤ {x : V | G.dist x c₁ < G.dist x c₂}.ncard →
        r + 2 ≤ {x : V | G.dist x c₂ < G.dist x c₁}.ncard →
      ∀ d₁ d₂ : W, H.Adj d₁ d₂ →
        (∀ y : W, H.dist y d₁ ≠ H.dist y d₂) →
        (∀ y : W, H.dist y d₁ < H.dist y d₂ → H.dist y d₁ ≤ r) →
        (∀ y : W, H.dist y d₂ < H.dist y d₁ → H.dist y d₂ ≤ r) →
        (H.induce {y : W | H.dist y d₁ < H.dist y d₂}).IsTree →
        (H.induce {y : W | H.dist y d₂ < H.dist y d₁}).IsTree →
        (∀ x y : W, H.dist x d₁ < H.dist x d₂ → H.dist y d₂ < H.dist y d₁ →
          H.dist x y = H.dist x d₁ + 1 + H.dist d₂ y) →
        r + 2 ≤ {y : W | H.dist y d₁ < H.dist y d₂}.ncard →
        r + 2 ≤ {y : W | H.dist y d₂ < H.dist y d₁}.ncard →
      Nonempty (G ≃g H)

def H4 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W],
    3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W),
      G.IsTree → H.IsTree →
      (∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) →
      (∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard) →
      (∃ v : V, 3 ≤ (G.neighborSet v).ncard) →
      ∀ r : ℕ, 1 ≤ r → G.diam = 2 * r + 1 → H.diam = 2 * r + 1 →
      (∀ (U : Type) [Fintype U] (Q : SimpleGraph U),
        Fintype.card U < Fintype.card V →
        {S : Finset V | Nonempty (G.induce (S : Set V) ≃g Q)}.ncard =
          {T : Finset W | Nonempty (H.induce (T : Set W) ≃g Q)}.ncard) →
      ∀ c₁ c₂ : V, G.Adj c₁ c₂ → G.center = {c₁, c₂} →
        (∀ x : V, G.dist x c₁ ≠ G.dist x c₂) →
        (∀ x : V, G.dist x c₁ < G.dist x c₂ → G.dist x c₁ ≤ r) →
        (∀ x : V, G.dist x c₂ < G.dist x c₁ → G.dist x c₂ ≤ r) →
        (G.induce {x : V | G.dist x c₁ < G.dist x c₂}).IsTree →
        (G.induce {x : V | G.dist x c₂ < G.dist x c₁}).IsTree →
        (∀ x y : V, G.dist x c₁ < G.dist x c₂ → G.dist y c₂ < G.dist y c₁ →
          G.dist x y = G.dist x c₁ + 1 + G.dist c₂ y) →
      ∀ d₁ d₂ : W, H.Adj d₁ d₂ → H.center = {d₁, d₂} →
        (∀ y : W, H.dist y d₁ ≠ H.dist y d₂) →
        (∀ y : W, H.dist y d₁ < H.dist y d₂ → H.dist y d₁ ≤ r) →
        (∀ y : W, H.dist y d₂ < H.dist y d₁ → H.dist y d₂ ≤ r) →
        (H.induce {y : W | H.dist y d₁ < H.dist y d₂}).IsTree →
        (H.induce {y : W | H.dist y d₂ < H.dist y d₁}).IsTree →
        (∀ x y : W, H.dist x d₁ < H.dist x d₂ → H.dist y d₂ < H.dist y d₁ →
          H.dist x y = H.dist x d₁ + 1 + H.dist d₂ y) →
      ({x : V | G.dist x c₁ < G.dist x c₂}.ncard ≤ r + 1 ∨
       {x : V | G.dist x c₂ < G.dist x c₁}.ncard ≤ r + 1 ∨
       {y : W | H.dist y d₁ < H.dist y d₂}.ncard ≤ r + 1 ∨
       {y : W | H.dist y d₂ < H.dist y d₁}.ncard ≤ r + 1) →
      Nonempty (G ≃g H)

theorem main : H1 → H2 → H3 → H4 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1.H4 := by
  intro h1 h2 h3 h4 V W _ _ hV G H σ hTG hTH hσ hdeg hnonpath hodd hkelly
  obtain ⟨hd3, hd_eq⟩ := h1 hV G H σ hTG hTH hdeg hnonpath hodd hkelly
  have hoddH : Odd H.diam := hd_eq ▸ hodd
  have hd3H : 3 ≤ H.diam := hd_eq ▸ hd3
  obtain ⟨c₁, c₂, hc_adj, hc_ctr, hc_ne, hc_le1, hc_le2, hc_t1, hc_t2, hc_dist⟩ :=
    h2 G hTG hd3 hodd
  obtain ⟨d₁, d₂, hd_adj, hd_ctr, hd_ne, hd_le1, hd_le2, hd_t1, hd_t2, hd_dist⟩ :=
    h2 H hTH hd3H hoddH
  set r := (G.diam - 1) / 2
  have hr1 : 1 ≤ r := by omega
  have hGdiam : G.diam = 2 * r + 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hHdiam : H.diam = 2 * r + 1 := by
    rw [← hd_eq]
    exact hGdiam
  have hr_eqH : (H.diam - 1) / 2 = r := by rw [← hd_eq]
  rw [hr_eqH] at hd_le1 hd_le2
  by_cases hsmall :
      {x : V | G.dist x c₁ < G.dist x c₂}.ncard ≤ r + 1 ∨
      {x : V | G.dist x c₂ < G.dist x c₁}.ncard ≤ r + 1 ∨
      {y : W | H.dist y d₁ < H.dist y d₂}.ncard ≤ r + 1 ∨
      {y : W | H.dist y d₂ < H.dist y d₁}.ncard ≤ r + 1
  · exact h4 hV G H σ hTG hTH hσ hdeg hnonpath r hr1 hGdiam hHdiam hkelly
      c₁ c₂ hc_adj hc_ctr hc_ne hc_le1 hc_le2 hc_t1 hc_t2 hc_dist
      d₁ d₂ hd_adj hd_ctr hd_ne hd_le1 hd_le2 hd_t1 hd_t2 hd_dist hsmall
  · push Not at hsmall
    have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr σ
    exact h3 G H hTG hTH hcard r hr1 hGdiam hHdiam hkelly
      c₁ c₂ hc_adj hc_ne hc_le1 hc_le2 hc_t1 hc_t2 hc_dist (by omega) (by omega)
      d₁ d₂ hd_adj hd_ne hd_le1 hd_le2 hd_t1 hd_t2 hd_dist (by omega) (by omega)

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1_H4_R1

namespace OMA
namespace TreeArms
open SimpleGraph
open Classical
variable {V : Type*} {G : SimpleGraph V} {c : V} {n : Nat}

structure Arm (G : SimpleGraph V) (c : V) (n : Nat) where
  vertex : Fin n ↪ V
  away : ∀ i, vertex i ≠ c
  internal : ∀ i j, G.Adj (vertex i) (vertex j) ↔ i.val+1=j.val ∨ j.val+1=i.val
  external : ∀ i x, x ∉ Set.range vertex →
    (G.Adj (vertex i) x ↔ i.val=0 ∧ x=c)

-- Tree deletion and distance lemmas adapted from @green-notes, tree.R1.H3.R1.H2.
private lemma isTree_dist_eq_length_of_isPath {U : Type} (T : SimpleGraph U) (hT : T.IsTree)
    {x y : U} (p : T.Walk x y) (hp : p.IsPath) :
    p.length = T.dist x y := by
  obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist x y
  have hsub : (⟨p, hp⟩ : T.Path x y) = ⟨q, hq⟩ := (hT.isAcyclic.subsingleton_path x y).elim _ _
  have hpq : p = q := congrArg Subtype.val hsub
  rw [hpq, hqlen]

private lemma ncard_neighborSet_eq_degree {U : Type} [Fintype U] (T : SimpleGraph U) (u : U) :
    (T.neighborSet u).ncard = T.degree u := by
  rw [← T.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card' (T.neighborSet u)]
  simp [Set.toFinset_card]

private lemma degree_induce_compl_singleton_of_adj {U : Type} [Fintype U]
    (T : SimpleGraph U) {a v : U} (hav : a ∈ ({v}ᶜ : Set U)) (hadj : T.Adj a v) :
    (T.induce {v}ᶜ).degree ⟨a, hav⟩ + 1 = T.degree a := by
  let f : ({v}ᶜ : Set U) ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap_not : v ∉ ((T.induce {v}ᶜ).neighborFinset ⟨a, hav⟩).map f := by
    intro h
    rw [Finset.mem_map] at h
    obtain ⟨x, _, hxv⟩ := h
    exact x.2 hxv
  have heq : insert v (((T.induce {v}ᶜ).neighborFinset ⟨a, hav⟩).map f) = T.neighborFinset a := by
    ext y
    rw [Finset.mem_insert, Finset.mem_map, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact hadj
      · rw [SimpleGraph.mem_neighborFinset] at hx
        exact hx
    · intro hay
      by_cases hyv : y = v
      · exact Or.inl hyv
      · refine Or.inr ⟨⟨y, hyv⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hay
  have hcard := congrArg Finset.card heq
  rw [Finset.card_insert_of_notMem hmap_not, Finset.card_map,
    (T.induce {v}ᶜ).card_neighborFinset_eq_degree, T.card_neighborFinset_eq_degree] at hcard
  omega

private lemma degree_induce_compl_singleton_of_not_adj {U : Type} [Fintype U]
    (T : SimpleGraph U) {a v : U} (hav : a ∈ ({v}ᶜ : Set U)) (hnadj : ¬ T.Adj a v) :
    (T.induce {v}ᶜ).degree ⟨a, hav⟩ = T.degree a := by
  let f : ({v}ᶜ : Set U) ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
  have heq : ((T.induce {v}ᶜ).neighborFinset ⟨a, hav⟩).map f = T.neighborFinset a := by
    ext y
    rw [Finset.mem_map, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [SimpleGraph.mem_neighborFinset] at hx
      exact hx
    · intro hay
      have hyv : y ≠ v := fun h => hnadj (h ▸ hay)
      refine ⟨⟨y, hyv⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hay
  have hcard := congrArg Finset.card heq
  rw [Finset.card_map, (T.induce {v}ᶜ).card_neighborFinset_eq_degree,
    T.card_neighborFinset_eq_degree] at hcard
  exact hcard

private lemma induce_compl_singleton_isTree_of_deg_one {U : Type} [Fintype U]
    (T : SimpleGraph U) (hT : T.IsTree) {v : U} (hdeg1 : T.degree v = 1) :
    (T.induce {v}ᶜ).IsTree :=
  ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg1, hT.isAcyclic.induce {v}ᶜ⟩

private lemma induce_compl_singleton_dist_eq {U : Type} [Fintype U]
    (T : SimpleGraph U) (hT : T.IsTree) {v : U} (hT' : (T.induce {v}ᶜ).IsTree)
    (a b : ({v}ᶜ : Set U)) :
    (T.induce {v}ᶜ).dist a b = T.dist a.1 b.1 := by
  obtain ⟨p, hp, hplen⟩ := hT'.connected.exists_path_of_dist a b
  let g : T.induce {v}ᶜ →g T := (SimpleGraph.Embedding.induce ({v}ᶜ : Set U)).toHom
  have hmap : (p.map g).IsPath := hp.map Subtype.val_injective
  have hdist := isTree_dist_eq_length_of_isPath T hT (p.map g) hmap
  rw [Walk.length_map, hplen] at hdist
  exact hdist


private lemma shortest_induced {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (short : p.length = G.dist u v) :
    G.isInducedPath p.support := by
  refine ⟨(p.isPath_of_length_eq_dist short).support_nodup,?_⟩
  intro i j
  have bi : i.val ≤ p.length := by have h := i.isLt; have := p.length_support; omega
  have bj : j.val ≤ p.length := by have h := j.isLt; have := p.length_support; omega
  change G.Adj p.support[i.val] p.support[j.val] ↔ _
  rw [p.support_getElem_eq_getVert i.isLt,p.support_getElem_eq_getVert j.isLt]
  have near {a b : ℕ} (ha : a ≤ p.length) (hb : b ≤ p.length)
      (ad : G.Adj (p.getVert a) (p.getVert b)) : b ≤ a+1 := by
    have d := G.dist_le ((p.take a).append ((p.drop b).cons ad))
    rw [← short,Walk.length_append,Walk.length_cons,Walk.take_length,Walk.drop_length] at d
    omega
  constructor
  · intro h
    have ij : i.val ≠ j.val := fun eq => h.ne (congrArg p.getVert eq)
    have := near bi bj h
    have := near bj bi h.symm
    omega
  · rintro (e|e)
    · rw [← e]
      exact p.adj_getVert_succ (by omega)
    · rw [← e]
      exact (p.adj_getVert_succ (by omega)).symm


private theorem swap_arms (a b : Arm G c n)
    (apart : ∀ i j, a.vertex i ≠ b.vertex j) :
    ∃ e : G ≃g G, e c = c ∧ (∀ i, e (a.vertex i) = b.vertex i) := by
  classical
  let swap (x : V) := if h : x ∈ Set.range a.vertex then b.vertex h.choose
    else if k : x ∈ Set.range b.vertex then a.vertex k.choose else x
  have ab (i) : a.vertex i ∉ Set.range b.vertex := fun ⟨j,e⟩ => apart i j e.symm
  have ba (i) : b.vertex i ∉ Set.range a.vertex := fun ⟨j,e⟩ => apart j i e
  have left (i) : swap (a.vertex i) = b.vertex i := by
    let h : a.vertex i ∈ Set.range a.vertex := ⟨i,rfl⟩
    simp only [swap,dif_pos h]
    exact congrArg b.vertex (a.vertex.injective h.choose_spec)
  have right (i) : swap (b.vertex i) = a.vertex i := by
    let k : b.vertex i ∈ Set.range b.vertex := ⟨i,rfl⟩
    simp only [swap,dif_neg (ba i),dif_pos k]
    exact congrArg a.vertex (b.vertex.injective k.choose_spec)
  have fixed {x} (hx : x ∉ Set.range a.vertex) (hy : x ∉ Set.range b.vertex) : swap x = x := by
    simp only [swap,dif_neg hx,dif_neg hy]
  have cases (x : V) : (∃ i, a.vertex i = x) ∨ (∃ i, b.vertex i = x) ∨
      (x ∉ Set.range a.vertex ∧ x ∉ Set.range b.vertex) := by
    by_cases h : x ∈ Set.range a.vertex
    · exact Or.inl h
    · by_cases k : x ∈ Set.range b.vertex
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr ⟨h,k⟩)
  have undo (x : V) : swap (swap x) = x := by
    rcases cases x with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨ha,hb⟩
    · rw [left,right]
    · rw [right,left]
    · rw [fixed ha hb,fixed ha hb]
  have cross (i j) : ¬ G.Adj (a.vertex i) (b.vertex j) := by
    intro h
    exact b.away j ((a.external i _ (ba j)).mp h).2
  have respects (x y) : G.Adj (swap x) (swap y) ↔ G.Adj x y := by
    rcases cases x with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨xa,xb⟩ <;>
      rcases cases y with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨ya,yb⟩
    · rw [left,left,a.internal,b.internal]
    · rw [left,right]; exact iff_of_false (fun h => cross j i h.symm) (cross i j)
    · rw [left,fixed ya yb,a.external i y ya,b.external i y yb]
    · rw [right,left]; exact iff_of_false (cross i j) (fun h => cross j i h.symm)
    · rw [right,right,a.internal,b.internal]
    · rw [right,fixed ya yb,a.external i y ya,b.external i y yb]
    · rw [fixed xa xb,left,G.adj_comm x (b.vertex j),G.adj_comm x (a.vertex j),
        a.external j x xa,b.external j x xb]
    · rw [fixed xa xb,right,G.adj_comm x (a.vertex j),G.adj_comm x (b.vertex j),
        a.external j x xa,b.external j x xb]
    · rw [fixed xa xb,fixed ya yb]
  have ac : c ∉ Set.range a.vertex := fun ⟨i,h⟩ => a.away i h
  have bc : c ∉ Set.range b.vertex := fun ⟨i,h⟩ => b.away i h
  let e : G ≃g G :=
    {toFun := swap
     invFun := swap
     left_inv := undo
     right_inv := undo
     map_rel_iff' := fun {x y} => respects x y}
  exact ⟨e,fixed ac bc,left⟩

private lemma Arm.degree_bound [Fintype V] (a : Arm G c n) (i : Fin n) :
    (G.neighborSet (a.vertex i)).ncard ≤ 2 := by
  classical
  let prev := if hi : 0 < i.val then a.vertex ⟨i.val-1,by omega⟩ else c
  let next := if hi : i.val+1 < n then a.vertex ⟨i.val+1,hi⟩ else c
  have sub : G.neighborSet (a.vertex i) ⊆ ({prev,next} : Set V) := by
    intro x hx
    change G.Adj (a.vertex i) x at hx
    by_cases h : x ∈ Set.range a.vertex
    · obtain ⟨j,rfl⟩ := h
      rcases (a.internal i j).mp hx with ij|ji
      · have hi : i.val+1 < n := by omega
        right
        simp only [Set.mem_singleton_iff,next,dif_pos hi]
        exact congrArg a.vertex (Fin.ext ij.symm)
      · have hi : 0 < i.val := by omega
        left
        simp only [prev,dif_pos hi]
        exact congrArg a.vertex (Fin.ext (by change j.val = i.val-1; omega))
    · obtain ⟨zero,rfl⟩ := (a.external i x h).mp hx
      left
      simp [prev,zero]
  apply (Set.ncard_le_ncard sub).trans
  by_cases h : prev=next
  · simp [h]
  · exact (Set.ncard_pair h).le

private lemma Arm.tip_only (a : Arm G c (n+2)) (x : V) :
    G.Adj (a.vertex (Fin.last (n+1))) x ↔ x = a.vertex (Fin.last n).castSucc := by
  constructor
  · intro ad
    by_cases h : x ∈ Set.range a.vertex
    · obtain ⟨j,rfl⟩ := h
      have := (a.internal _ j).mp ad
      apply congrArg a.vertex
      apply Fin.ext
      simp only [Fin.val_last,Fin.val_castSucc] at *
      omega
    · have := ((a.external _ x h).mp ad).1
      simp at this
  · rintro rfl
    exact (a.internal _ _).mpr (Or.inr rfl)

private def Arm.map {W : Type*} {H : SimpleGraph W} (a : Arm G c n) (f : G ≃g H) :
    Arm H (f c) n where
  vertex := a.vertex.trans f.toEquiv.toEmbedding
  away i := fun h => a.away i (f.injective h)
  internal i j := f.map_adj_iff.trans (a.internal i j)
  external i y hy := by
    have pre : f.symm y ∉ Set.range a.vertex := by
      rintro ⟨j,h⟩
      exact hy ⟨j,by simp [h]⟩
    have eq : G.Adj (a.vertex i) (f.symm y) ↔ H.Adj (f (a.vertex i)) y := by
      rw [← f.map_adj_iff]; simp
    change H.Adj (f (a.vertex i)) y ↔ _
    rw [← eq,a.external i _ pre]
    exact and_congr_right fun _ => f.toEquiv.symm_apply_eq

private def Arm.shorten (a : Arm G c (n+1)) :
    Arm (G.induce {a.vertex (Fin.last n)}ᶜ)
      (⟨c,(a.away (Fin.last n)).symm⟩ : ({a.vertex (Fin.last n)}ᶜ : Set V)) n where
  vertex := ⟨fun i => ⟨a.vertex i.castSucc,fun h => Fin.castSucc_ne_last i (a.vertex.injective h)⟩,
    fun _ _ h => Fin.castSucc_injective _ (a.vertex.injective (congrArg Subtype.val h))⟩
  away i := fun h => a.away i.castSucc (congrArg Subtype.val h)
  internal i j := a.internal i.castSucc j.castSucc
  external i y hy := by
    have pre : y.val ∉ Set.range a.vertex := by
      rintro ⟨j,h⟩
      refine Fin.lastCases (motive := fun j => a.vertex j = y.val → False) ?_ ?_ j h
      · exact fun e => y.property e.symm
      · intro k e
        exact hy ⟨k,Subtype.ext e⟩
    change G.Adj (a.vertex i.castSucc) y.val ↔ _
    rw [a.external _ _ pre]
    simp [Subtype.ext_iff]

private theorem Arm.cross {x z : V} (a : Arm G c n)
    (hx : x ∈ Set.range a.vertex) (hz : z ∉ Set.range a.vertex)
    (p : G.Walk x z) : c ∈ p.support := by
  induction p with
  | nil => exact (hz hx).elim
  | @cons u v w h q ih =>
    by_cases vmem : v ∈ Set.range a.vertex
    · exact List.mem_cons_of_mem _ (ih vmem hz)
    · obtain ⟨i,rfl⟩ := hx
      have e := ((a.external i v vmem).mp h).2
      exact List.mem_cons_of_mem _ (e ▸ q.start_mem_support)

private theorem Arm.dist_outside [Fintype V] (a : Arm G c n) (conn : G.Connected)
    {x y : V} (hx : x ∈ Set.range a.vertex) (hy : y ∉ Set.range a.vertex) :
    G.dist x y = G.dist x c + G.dist c y := by
  classical
  obtain ⟨p,_,len⟩ := conn.exists_path_of_dist x y
  have hc := a.cross hx hy p
  let l := p.takeUntil c hc
  let r := p.dropUntil c hc
  have le := G.dist_le l
  have re := G.dist_le r
  have sz := congrArg Walk.length (p.take_spec hc)
  rw [Walk.length_append] at sz
  change l.length + r.length = p.length at sz
  have tr := (conn x c).dist_triangle_left y
  omega

private lemma Arm.internalNear (a : Arm G c n) (i j : Fin n) :
    G.dist (a.vertex i) (a.vertex j) < n := by
  classical
  let f : pathGraph n →g G :=
    { toFun := a.vertex
      map_rel' := fun {i j} h => (a.internal i j).mpr (pathGraph_adj.mp h) }
  obtain ⟨p,hp,_⟩ := ((pathGraph_preconnected n) i j).exists_path_of_dist
  have l := G.dist_le (p.map f)
  simp only [Walk.length_map] at l
  have q := hp.length_lt
  simp only [Fintype.card_fin] at q
  exact lt_of_le_of_lt l q

private lemma swap_or_same (a b : Arm G c (n+1)) :
    ∃ e : G ≃g G, e c = c ∧ ∀ i, e (a.vertex i) = b.vertex i := by
  by_cases apart : ∀ i j, a.vertex i ≠ b.vertex j
  · exact swap_arms a b apart
  push Not at apart
  obtain ⟨s,t,m⟩ := apart
  have propagate {i j : Fin (n+1)} (w : (pathGraph (n+1)).Walk i j)
      (hi : a.vertex i ∈ Set.range b.vertex) : a.vertex j ∈ Set.range b.vertex := by
    induction w with
    | nil => exact hi
    | @cons i j k ad p ih =>
      apply ih
      by_contra out
      obtain ⟨l,e⟩ := hi
      have h := (a.internal i j).mpr (pathGraph_adj.mp ad)
      rw [←e] at h
      exact a.away j ((b.external l _ out).mp h).2
  have incl (i) : a.vertex i ∈ Set.range b.vertex :=
    propagate ((pathGraph_preconnected _ s i).some) ⟨t,m.symm⟩
  choose f eq using incl
  have inj : Function.Injective f := fun i j h =>
    a.vertex.injective (by rw [←eq i,←eq j,h])
  have edge (a : Arm G c (n+1)) : G.Adj (a.vertex 0) c :=
    (a.external 0 c (fun ⟨j,h⟩ => a.away j h)).mpr ⟨rfl,rfl⟩
  have f0 : f 0 = 0 := by
    apply Fin.ext
    apply ((b.external (f 0) c (fun ⟨j,h⟩ => b.away j h)).mp _).1
    rw [eq]; exact edge a
  have all (i : Fin (n+1)) : f i = i := by
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      by_cases z : i.val=0
      · have : i=0 := Fin.ext z
        simpa [this] using f0
      · let j : Fin (n+1) := ⟨i.val-1,by omega⟩
        have ji : j < i := by change i.val-1 < i.val;omega
        have sj : j.val+1=i.val := by dsimp [j];omega
        have adj := (a.internal j i).mpr (Or.inl sj)
        rw [←eq j,←eq i,ih j ji] at adj
        rcases (b.internal j (f i)).mp adj with h|h
        · exact Fin.ext (h.symm.trans sj)
        · have lt : f i < i := by change (f i).val < i.val;omega
          have rep := ih (f i) lt
          have same := inj rep
          exact (Fin.ne_of_lt lt same).elim
  exact ⟨SimpleGraph.Iso.refl,rfl,fun i => by change a.vertex i=b.vertex i;rw [←eq i,all]⟩

private lemma extend_card {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {w : W} (f : G.induce {v}ᶜ ≃g H.induce {w}ᶜ)
    (ad : ∀ x : ({v}ᶜ : Set V), G.Adj v x.val ↔ H.Adj w (f x).val) :
    Nonempty (G ≃g H) := by
  classical
  let map (x : V) : W := if h : x=v then w else (f ⟨x,h⟩).val
  let inv (y : W) : V := if h : y=w then v else (f.symm ⟨y,h⟩).val
  have mv : map v = w := by simp [map]
  have iw : inv w = v := by simp [inv]
  have mc (x : ({v}ᶜ : Set V)) : map x.val = (f x).val := by simp [map,show x.val ≠ v from x.property]
  have ic (y : ({w}ᶜ : Set W)) : inv y.val = (f.symm y).val := by simp [inv,show y.val ≠ w from y.property]
  refine ⟨{toFun := map, invFun := inv, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_}⟩
  · intro x
    by_cases h : x=v
    · simp [h,mv,iw]
    · change inv (map (⟨x,h⟩ : ({v}ᶜ : Set V)).val) = x
      rw [mc,ic]; simp
  · intro y
    by_cases h : y=w
    · simp [h,mv,iw]
    · change map (inv (⟨y,h⟩ : ({w}ᶜ : Set W)).val) = y
      rw [ic,mc]; simp
  · intro x y
    change H.Adj (map x) (map y) ↔ G.Adj x y
    by_cases hx : x=v <;> by_cases hy : y=v
    · simp [hx,hy]
    · subst x
      rw [mv,show map y = _ from mc ⟨y,hy⟩]
      exact (ad ⟨y,hy⟩).symm
    · subst y
      rw [mv,show map x = _ from mc ⟨x,hx⟩,H.adj_comm _ w,G.adj_comm _ v]
      exact (ad ⟨x,hx⟩).symm
    · rw [show map x = _ from mc ⟨x,hx⟩,show map y = _ from mc ⟨y,hy⟩]
      exact f.map_adj_iff

private lemma Arm.tip_deg [Fintype V] (a : Arm G c (n+2)) :
    G.degree (a.vertex (Fin.last (n+1))) = 1 := by
  apply degree_eq_one_iff_existsUnique_adj.mpr
  exact ⟨_,(a.tip_only _).mpr rfl,fun x h => (a.tip_only x).mp h⟩

end TreeArms
end OMA

namespace KellyStep6

-- Step ReconstructionConjecture.reconstruction_conjecture.variants.tree.R1.H4.R1.H1
-- Credit: @jared-jasinski

namespace ReconTreeH4R1H1

open SimpleGraph

private abbrev pathG (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private lemma pathG_neighborSet_ncard_le_two (m : ℕ) (i : Fin m) :
    ((pathG m).neighborSet i).ncard ≤ 2 := by
  have hsub : (pathG m).neighborSet i ⊆
      ({j : Fin m | j.val = i.val + 1} ∪ {j : Fin m | j.val + 1 = i.val}) := by
    intro j hj
    rcases hj with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  have h1 : ({j : Fin m | j.val = i.val + 1}).ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr fun a ha b hb => by
      change a.val = i.val + 1 at ha
      change b.val = i.val + 1 at hb
      exact Fin.ext (ha.trans hb.symm)
  have h2 : ({j : Fin m | j.val + 1 = i.val}).ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr fun a ha b hb => by
      change a.val + 1 = i.val at ha
      change b.val + 1 = i.val at hb
      exact Fin.ext (by omega)
  calc
    ((pathG m).neighborSet i).ncard
        ≤ ({j : Fin m | j.val = i.val + 1} ∪ {j : Fin m | j.val + 1 = i.val}).ncard :=
          Set.ncard_le_ncard hsub
    _ ≤ ({j : Fin m | j.val = i.val + 1}).ncard + ({j : Fin m | j.val + 1 = i.val}).ncard :=
          Set.ncard_union_le _ _
    _ ≤ 2 := by omega

-- Walk of length k in G along an induced pathG m, for k < m.
private lemma walk_of_pathG_iso {V : Type} {G : SimpleGraph V} {S : Finset V} {m : ℕ}
    (e : G.induce (S : Set V) ≃g pathG m) :
    ∀ (k : ℕ) (hk : k < m),
      ∃ p : G.Walk (e.symm ⟨0, by omega⟩).val (e.symm ⟨k, hk⟩).val,
        p.length = k ∧ p.IsPath ∧
        ∀ x ∈ p.support, ∃ i : Fin m, i.val ≤ k ∧ x = (e.symm i).val := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨Walk.nil, rfl, Walk.IsPath.nil, ?_⟩
    intro x hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact ⟨⟨0, hk⟩, le_rfl, hx⟩
  | succ k ih =>
    intro hk
    obtain ⟨p, hlen, hpath, hsupp⟩ := ih (by omega)
    have hadj_path : (pathG m).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := Or.inl rfl
    have hadj_G : G.Adj (e.symm ⟨k, by omega⟩).val (e.symm ⟨k + 1, hk⟩).val :=
      (e.symm.map_rel_iff).mpr hadj_path
    have hnotmem : (e.symm ⟨k + 1, hk⟩).val ∉ p.support := by
      intro hmem
      obtain ⟨i, hi, heq⟩ := hsupp _ hmem
      have hsub : e.symm ⟨k + 1, hk⟩ = e.symm i := Subtype.ext heq
      have hfin : (⟨k + 1, hk⟩ : Fin m) = i := e.symm.injective hsub
      have : k + 1 = i.val := congrArg Fin.val hfin
      omega
    let q := p.concat hadj_G
    refine ⟨q, by simp [q, hlen], ?_, ?_⟩
    · rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
      refine ⟨hpath.support_nodup, List.nodup_singleton _, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      exact fun heq => hnotmem (heq ▸ hx)
    · intro x hx
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · obtain ⟨i, hi, rfl⟩ := hsupp x hx
        exact ⟨i, by omega, rfl⟩
      · exact ⟨⟨k + 1, hk⟩, le_rfl, rfl⟩

private lemma le_diam_of_induced_pathG {V : Type} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) {S : Finset V} {d : ℕ}
    (e : G.induce (S : Set V) ≃g pathG (d + 1)) :
    d ≤ G.diam := by
  classical
  obtain ⟨p, hlen, hpath, -⟩ := walk_of_pathG_iso e d (Nat.lt_succ_self d)
  let u := (e.symm ⟨0, Nat.zero_lt_succ d⟩).val
  let v := (e.symm ⟨d, Nat.lt_succ_self d⟩).val
  have : Nonempty V := ⟨u⟩
  obtain ⟨q, hqlen⟩ := hT.connected.exists_walk_length_eq_dist u v
  have : Subsingleton (G.Path u v) :=
    (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hT.isAcyclic) u v
  have huniq : (⟨q.bypass, q.bypass_isPath⟩ : G.Path u v) = ⟨p, hpath⟩ :=
    Subsingleton.elim _ _
  have hle : p.length ≤ q.length := by
    have h1 : q.bypass.length ≤ q.length := q.length_bypass_le_length
    have h2 : q.bypass = p := congrArg Subtype.val huniq
    rw [h2] at h1
    exact h1
  have hdist : d ≤ G.dist u v := by omega
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hT.connected
  exact hdist.trans (G.dist_le_diam hediam)

private lemma exists_induced_pathG_diam {V : Type} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hT : G.IsTree) :
    ∃ S : Finset V, S.card = G.diam + 1 ∧ Nonempty (G.induce (S : Set V) ≃g pathG (G.diam + 1)) := by
  classical
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p0, hp0len⟩ := hT.connected.exists_walk_length_eq_dist u v
  let p : G.Walk u v := p0.bypass
  have hp_path : p.IsPath := p0.bypass_isPath
  have hp_dist : p.length = G.dist u v := by
    have hle : p.length ≤ p0.length := p0.length_bypass_le_length
    have hge : G.dist u v ≤ p.length := G.dist_le p
    omega
  have hp_len : p.length = G.diam := hp_dist.trans huv
  let f : Fin (G.diam + 1) → V := fun i => p.getVert i.val
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi : i.val ≤ p.length := by omega
    have hj : j.val ≤ p.length := by omega
    have hi' : i.val < p.support.length := by rw [Walk.length_support]; omega
    have hj' : j.val < p.support.length := by rw [Walk.length_support]; omega
    change p.getVert i.val = p.getVert j.val at hij
    rw [Walk.getVert_eq_support_getElem p hi, Walk.getVert_eq_support_getElem p hj] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp_path.support_nodup).mp hij)
  let S : Finset V := Finset.univ.image f
  have hScard : S.card = G.diam + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hf_mem : ∀ i : Fin (G.diam + 1), f i ∈ (S : Set V) := fun i =>
    Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))
  let toFun : Fin (G.diam + 1) → (S : Set V) := fun i => ⟨f i, hf_mem i⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · intro i j hij
      exact hf_inj (congrArg Subtype.val hij)
    · rintro ⟨x, hx⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact ⟨i, rfl⟩
  let eqv : Fin (G.diam + 1) ≃ (S : Set V) := Equiv.ofBijective toFun hbij
  have hrel : ∀ i j : Fin (G.diam + 1), (pathG (G.diam + 1)).Adj i j ↔ G.Adj (f i) (f j) := by
    intro i j
    constructor
    · intro h
      rcases h with h | h
      · have hi : i.val < p.length := by omega
        have := p.adj_getVert_succ hi
        simpa [f, h] using this
      · have hj : j.val < p.length := by omega
        have := p.adj_getVert_succ hj
        exact (by simpa [f, h] using this : G.Adj (f j) (f i)).symm
    · intro hadj
      by_contra hnot
      have hnot1 : i.val + 1 ≠ j.val := fun h => hnot (Or.inl h)
      have hnot2 : j.val + 1 ≠ i.val := fun h => hnot (Or.inr h)
      have hne : i.val ≠ j.val := fun he => G.ne_of_adj hadj (congrArg f (Fin.ext he))
      have hlt_or : i.val + 1 < j.val ∨ j.val + 1 < i.val := by omega
      have shortcut : ∀ a b : Fin (G.diam + 1), a.val + 1 < b.val → G.Adj (f a) (f b) → False := by
        intro a b hab hAB
        have ha_le : a.val ≤ p.length := by omega
        have hb_le : b.val ≤ p.length := by omega
        have ha_lt : a.val < p.support.length := by rw [Walk.length_support]; omega
        have hb_lt : b.val < p.support.length := by rw [Walk.length_support]; omega
        let p1 := p.takeUntil (p.getVert a.val) (p.getVert_mem_support a.val)
        let p2 := p.dropUntil (p.getVert b.val) (p.getVert_mem_support b.val)
        have hidx_a : p.support.idxOf (p.getVert a.val) = a.val := by
          rw [Walk.getVert_eq_support_getElem p ha_le]
          exact hp_path.support_nodup.idxOf_getElem a.val ha_lt
        have hidx_b : p.support.idxOf (p.getVert b.val) = b.val := by
          rw [Walk.getVert_eq_support_getElem p hb_le]
          exact hp_path.support_nodup.idxOf_getElem b.val hb_lt
        have hp1_len : p1.length = a.val := by
          rw [Walk.length_takeUntil, hidx_a]
        have hp2_len : p2.length = p.length - b.val := by
          have hspec := p.take_spec (p.getVert_mem_support b.val)
          have hsum := congrArg Walk.length hspec
          rw [Walk.length_append, Walk.length_takeUntil, hidx_b] at hsum
          change b.val + p2.length = p.length at hsum
          omega
        let q : G.Walk u v := p1.append (Walk.cons hAB p2)
        have hqlen : q.length < p.length := by
          simp only [q, Walk.length_append, Walk.length_cons]
          omega
        have hdist_le : G.dist u v ≤ q.length := G.dist_le q
        omega
      rcases hlt_or with h | h
      · exact shortcut i j h hadj
      · exact shortcut j i h hadj.symm
  refine ⟨S, hScard, ⟨(RelIso.mk eqv (fun {i j} => (hrel i j).symm)).symm⟩⟩

private lemma diam_add_one_lt_card {V : Type} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (hdeg3 : ∃ v : V, 3 ≤ (G.neighborSet v).ncard) :
    G.diam + 1 < Fintype.card V := by
  classical
  obtain ⟨v₀, hv₀⟩ := hdeg3
  have : Nonempty V := ⟨v₀⟩
  obtain ⟨S, hScard, ⟨e⟩⟩ := exists_induced_pathG_diam hT
  have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  by_contra hnot
  have heq : S.card = Fintype.card V := by omega
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S heq
  have hv₀S : v₀ ∈ (S : Set V) := by simp [hSuniv]
  let i0 : Fin (G.diam + 1) := e ⟨v₀, hv₀S⟩
  have hnb_le : (G.neighborSet v₀).ncard ≤ ((pathG (G.diam + 1)).neighborSet i0).ncard := by
    let g : G.neighborSet v₀ → (pathG (G.diam + 1)).neighborSet i0 := fun ⟨w, hw⟩ =>
      ⟨e ⟨w, by simp [hSuniv]⟩, by
        change (pathG (G.diam + 1)).Adj (e ⟨v₀, hv₀S⟩) (e ⟨w, by simp [hSuniv]⟩)
        exact e.map_rel_iff.mpr hw⟩
    have hginj : Function.Injective g := by
      intro ⟨w1, hw1⟩ ⟨w2, hw2⟩ h
      have h1 : e ⟨w1, by simp [hSuniv]⟩ = e ⟨w2, by simp [hSuniv]⟩ := congrArg Subtype.val h
      have hw : w1 = w2 := congrArg Subtype.val (e.injective h1)
      exact Subtype.ext hw
    have hcard := Fintype.card_le_of_injective g hginj
    simpa [Set.ncard_eq_toFinset_card'] using hcard
  have hle2 := pathG_neighborSet_ncard_le_two (G.diam + 1) i0
  omega

private lemma two_le_diam_of_deg3 {V : Type} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (hdeg3 : ∃ v : V, 3 ≤ (G.neighborSet v).ncard) :
    2 ≤ G.diam := by
  obtain ⟨v₀, hv₀⟩ := hdeg3
  have : Nonempty V := ⟨v₀⟩
  have h1lt : 1 < (G.neighborSet v₀).ncard := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp h1lt
  have hnotadj : ¬ G.Adj a b := by
    intro hAB
    have ha' : G.Adj v₀ a := ha
    have hb' : G.Adj v₀ b := hb
    have ha_ne : a ≠ v₀ := (G.ne_of_adj ha').symm
    have hb_ne : b ≠ v₀ := (G.ne_of_adj hb').symm
    let p1 : G.Walk a b := Walk.cons hAB Walk.nil
    let p2 : G.Walk a b := Walk.cons ha'.symm (Walk.cons hb' Walk.nil)
    have hp1 : p1.IsPath := by
      rw [Walk.isPath_def]
      simp [p1, hab]
    have hp2 : p2.IsPath := by
      dsimp only [p2]
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      simp [ha_ne, hb_ne.symm, hab]
    have hsub : Subsingleton (G.Path a b) :=
      (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hT.isAcyclic) a b
    have heq : (⟨p1, hp1⟩ : G.Path a b) = ⟨p2, hp2⟩ := Subsingleton.elim _ _
    have hlen : p1.length = p2.length := congrArg (fun x : G.Path a b => x.1.length) heq
    simp [p1, p2] at hlen
  have hdist_ne0 : G.dist a b ≠ 0 := by
    intro h0
    exact hab ((hT.connected.dist_eq_zero_iff).mp h0)
  have hdist_ne1 : G.dist a b ≠ 1 := by
    intro h1
    exact hnotadj (G.dist_eq_one_iff_adj.mp h1)
  have hdist_ge2 : 2 ≤ G.dist a b := by omega
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hT.connected
  exact hdist_ge2.trans (G.dist_le_diam hediam)

end ReconTreeH4R1H1

theorem result : OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1_H4_R1.H1 := by
  intro V W _ _ hV G H σ hTG hTH hdeg hnonpath hodd hkelly
  have hcardVW : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  have hnonpathH : ∃ w : W, 3 ≤ (H.neighborSet w).ncard := by
    obtain ⟨v₀, hv₀⟩ := hnonpath
    exact ⟨σ v₀, by rw [← hdeg v₀]; exact hv₀⟩
  have hG2 : 2 ≤ G.diam := ReconTreeH4R1H1.two_le_diam_of_deg3 hTG hnonpath
  have hG3 : 3 ≤ G.diam := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hGlt : G.diam + 1 < Fintype.card V := ReconTreeH4R1H1.diam_add_one_lt_card hTG hnonpath
  have hHlt : H.diam + 1 < Fintype.card V := by
    rw [hcardVW]
    exact ReconTreeH4R1H1.diam_add_one_lt_card hTH hnonpathH
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty W := ⟨σ (Classical.arbitrary V)⟩
  have hGH : G.diam ≤ H.diam := by
    obtain ⟨S, -, hSiso⟩ := ReconTreeH4R1H1.exists_induced_pathG_diam hTG
    have hpos : 0 < {S : Finset V | Nonempty (G.induce (S : Set V) ≃g ReconTreeH4R1H1.pathG (G.diam + 1))}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨S, hSiso⟩
    rw [hkelly (Fin (G.diam + 1)) (ReconTreeH4R1H1.pathG (G.diam + 1)) (by simpa using hGlt)] at hpos
    obtain ⟨T, ⟨eT⟩⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    exact ReconTreeH4R1H1.le_diam_of_induced_pathG hTH eT
  have hHG : H.diam ≤ G.diam := by
    obtain ⟨T, -, hTiso⟩ := ReconTreeH4R1H1.exists_induced_pathG_diam hTH
    have hpos : 0 < {T : Finset W | Nonempty (H.induce (T : Set W) ≃g ReconTreeH4R1H1.pathG (H.diam + 1))}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨T, hTiso⟩
    rw [← hkelly (Fin (H.diam + 1)) (ReconTreeH4R1H1.pathG (H.diam + 1)) (by simpa using hHlt)] at hpos
    obtain ⟨S, ⟨eS⟩⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    exact ReconTreeH4R1H1.le_diam_of_induced_pathG hTG eS
  exact ⟨hG3, le_antisymm hGH hHG⟩

end KellyStep6

namespace KellyStep7
/- The central edge of an odd-diameter tree separates two rooted subtrees. -/
namespace TreeDiam
open SimpleGraph
lemma path_dist {V : Type} {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q, hq⟩ := hG.connected.exists_walk_length_eq_dist u v
  have he := (hG.isAcyclic.subsingleton_path u v).elim (⟨p,hp⟩ : G.Path u v) ⟨q,q.isPath_of_length_eq_dist hq⟩
  exact (congrArg (fun w : G.Path u v => w.1.length) he).trans hq


lemma split_dist {V : Type} {G : SimpleGraph V} (ht : G.IsTree)
    {u v c : V} {p : G.Walk u v} (hp : p.IsPath) (hc : c ∈ p.support) :
    G.dist u v = G.dist u c + G.dist c v := by
  classical
  have h := congrArg Walk.length (p.take_spec hc)
  rw [Walk.length_append, path_dist ht (hp.takeUntil hc), path_dist ht (hp.dropUntil hc), path_dist ht hp] at h
  exact h.symm

lemma split_side {V : Type} {G : SimpleGraph V} (ht : G.IsTree)
    {a b c : V} {p : G.Walk a b} (hp : p.IsPath) (hc : c ∈ p.support) (x : V) :
    G.dist a x = G.dist a c + G.dist c x ∨ G.dist x b = G.dist x c + G.dist c b := by
  classical
  obtain ⟨q,hq,_⟩ := ht.existsUnique_path a x
  obtain ⟨s,hs,_⟩ := ht.existsUnique_path x b
  let w := q.append s
  have he := (ht.isAcyclic.subsingleton_path a b).elim (⟨p,hp⟩ : G.Path a b) w.toPath
  have hw : c ∈ w.support := w.support_toPath_subset_support (he ▸ hc)
  rcases (Walk.mem_support_append_iff q s).mp hw with h | h
  · exact Or.inl (split_dist ht hq h)
  · exact Or.inr (split_dist ht hs h)


lemma cross_edge {V : Type} {G : SimpleGraph V} (ht : G.IsTree) {c d : V}
    (hcd : G.Adj c d) {x y : V} (hx : G.dist x c < G.dist x d)
    (hy : G.dist y d < G.dist y c) :
    G.dist x y = G.dist x c + 1 + G.dist d y := by
  classical
  obtain ⟨p,hp,_⟩ := ht.existsUnique_path x c
  have hd : d ∉ p.support := by
    intro hd
    have := split_dist ht hp hd
    omega
  have hc := p.support_subset_support_concat hcd p.end_mem_support
  have hs := split_side ht (hp.concat hd hcd) hc y
  have step := ht.dist_eq_dist_add_one_of_adj y hcd
  have co := G.dist_comm (u := c) (v := y)
  have do' := G.dist_comm (u := d) (v := y)
  omega

lemma side_tree {V : Type} {G : SimpleGraph V} (ht : G.IsTree) {c d : V} (hcd : G.Adj c d) :
    (G.induce {x | G.dist x c < G.dist x d}).IsTree := by
  classical
  let S := {x | G.dist x c < G.dist x d}
  have hc : c ∈ S := by simp [S, dist_eq_one_iff_adj.2 hcd]
  refine ⟨(?_ : (G.induce S).Connected), ht.isAcyclic.induce _⟩
  apply (G.induce S).connected_iff_exists_forall_reachable.2
  refine ⟨⟨c,hc⟩, ?_⟩
  intro x
  obtain ⟨p,hp,_⟩ := ht.existsUnique_path (x : V) c
  have hsup (y : V) (hy : y ∈ p.support) : y ∈ S := by
    have hsplit := split_dist ht hp hy
    have htr := ht.connected.dist_triangle (u := (x : V)) (v := y) (w := d)
    have hx : G.dist x c < G.dist x d := x.property
    change G.dist y c < G.dist y d
    omega
  exact ⟨(p.induce S hsup).reverse⟩

theorem odd_edge {V : Type} [Fintype V] (G : SimpleGraph V) (ht : G.IsTree)
    (hthree : 3 ≤ G.diam) (ho : Odd G.diam) :
    ∃ c d : V, G.Adj c d ∧ G.center = {c,d} ∧
      (∀ x, G.dist x c ≠ G.dist x d) ∧
      (∀ x, G.dist x c < G.dist x d → G.dist x c ≤ (G.diam-1)/2) ∧
      (∀ x, G.dist x d < G.dist x c → G.dist x d ≤ (G.diam-1)/2) ∧
      (G.induce {x | G.dist x c < G.dist x d}).IsTree ∧
      (G.induce {x | G.dist x d < G.dist x c}).IsTree ∧
      ∀ x y, G.dist x c < G.dist x d → G.dist y d < G.dist y c →
        G.dist x y = G.dist x c + 1 + G.dist d y := by
  have := ht.connected.nonempty
  obtain ⟨r,hr⟩ := ho
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp,_⟩ := ht.existsUnique_path a b
  have hl : p.length = 2*r+1 := (path_dist ht hp).trans (hab.trans hr)
  let c := p.getVert r
  let d := p.getVert (r+1)
  have hcd : G.Adj c d := p.adj_getVert_succ (by omega)
  have left (i : ℕ) (hi : i ≤ p.length) : G.dist a (p.getVert i) = i := by
    rw [← path_dist ht (hp.take i), Walk.take_length, min_eq_left hi]
  have right (i : ℕ) : G.dist (p.getVert i) b = p.length - i := by
    rw [← path_dist ht (hp.drop i), Walk.drop_length]
  have ac : G.dist a c = r := left _ (by omega)
  have ad : G.dist a d = r+1 := left _ (by omega)
  have cb : G.dist c b = r+1 := by change G.dist (p.getVert r) b = _; rw [right]; omega
  have db : G.dist d b = r := by change G.dist (p.getVert (r+1)) b = _; rw [right]; omega
  have bd : G.dist b d = r := G.dist_comm.trans db
  have bc : G.dist b c = r+1 := G.dist_comm.trans cb
  have al : G.dist a c < G.dist a d := by omega
  have br : G.dist b d < G.dist b c := by omega
  have bound (v w : V) : G.dist v w ≤ G.diam := G.dist_le_diam (G.connected_iff_ediam_ne_top.mp ht.connected)
  have lo (x : V) (hx : G.dist x c < G.dist x d) : G.dist x c ≤ r := by
    have := cross_edge ht hcd hx br
    have := bound x b
    omega
  have ro (x : V) (hx : G.dist x d < G.dist x c) : G.dist x d ≤ r := by
    have := cross_edge ht hcd al hx
    have := bound a x
    have := G.dist_comm (u := d) (v := x)
    omega
  have ne (x : V) : G.dist x c ≠ G.dist x d := ht.dist_ne_of_adj x hcd
  have eb (v w : V) : (G.dist v w : ℕ∞) ≤ G.eccent v :=
    (ht.connected v w).coe_dist_eq_edist.trans_le G.edist_le_eccent
  have high (v : V) : (↑(r+1) : ℕ∞) ≤ G.eccent v := by
    rcases (ne v).lt_or_gt with h | h
    · have := cross_edge ht hcd h br
      exact le_trans (by exact_mod_cast (show r+1 ≤ G.dist v b by omega)) (eb v b)
    · have := cross_edge ht hcd al h
      have := G.dist_comm (u := a) (v := v)
      exact le_trans (by exact_mod_cast (show r+1 ≤ G.dist v a by omega)) (eb v a)
  have both (v : V) : G.dist v c ≤ r+1 ∧ G.dist v d ≤ r+1 := by
    have step := ht.dist_eq_dist_add_one_of_adj v hcd
    rcases (ne v).lt_or_gt with h | h
    · have := lo v h
      omega
    · have := ro v h
      omega
  have cen (v : V) (h : ∀ x, G.dist x v ≤ r+1) : G.eccent v = ↑(r+1) := by
    apply le_antisymm _ (high v)
    apply (G.eccent_le_iff _ _).2
    intro x
    rw [G.edist_comm, ← (ht.connected x v).coe_dist_eq_edist]
    exact_mod_cast h x
  have ce := cen c (fun x => (both x).1)
  have de := cen d (fun x => (both x).2)
  have rad : G.radius = ↑(r+1) :=
    le_antisymm (ce ▸ G.radius_le_eccent (u := c)) (le_iInf high)
  have unique (x : V) (hc : x ≠ c) (hd : x ≠ d) : (↑(r+1) : ℕ∞) < G.eccent x := by
    rcases (ne x).lt_or_gt with h | h
    · have := ht.connected.pos_dist_of_ne hc
      have := cross_edge ht hcd h br
      exact lt_of_lt_of_le (by exact_mod_cast (show r+1 < G.dist x b by omega)) (eb x b)
    · have := ht.connected.pos_dist_of_ne hd
      have := cross_edge ht hcd al h
      have := G.dist_comm (u := a) (v := x)
      have := G.dist_comm (u := d) (v := x)
      exact lt_of_lt_of_le (by exact_mod_cast (show r+1 < G.dist x a by omega)) (eb x a)
  have eqcenter : G.center = {c,d} := by
    ext x
    rw [G.mem_center_iff, rad]
    change _ ↔ x = c ∨ x = d
    constructor
    · intro he
      by_contra! h
      exact (unique x h.1 h.2).ne' he
    · rintro (rfl | rfl)
      · exact ce
      · exact de
  have hr' : (G.diam-1)/2 = r := by omega
  exact ⟨c,d,hcd,eqcenter,ne,hr' ▸ lo,hr' ▸ ro,side_tree ht hcd,side_tree ht hcd.symm,
    fun _ _ hx hy => cross_edge ht hcd hx hy⟩
end TreeDiam

theorem result : OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1_H4_R1.H2 := by
  intro V _ G ht hmin ho
  exact TreeDiam.odd_edge G ht hmin ho

end KellyStep7

namespace KellyStep8

section Tree3485H3

open SimpleGraph Classical

private structure BicenterData {V : Type} [Fintype V] (T : SimpleGraph V) (r : ℕ) where
  c₁ : V
  c₂ : V
  hr : 1 ≤ r
  hT : T.IsTree
  hdiam : T.diam = 2 * r + 1
  hadj : T.Adj c₁ c₂
  hne : ∀ x : V, T.dist x c₁ ≠ T.dist x c₂
  hle₁ : ∀ x : V, T.dist x c₁ < T.dist x c₂ → T.dist x c₁ ≤ r
  hle₂ : ∀ x : V, T.dist x c₂ < T.dist x c₁ → T.dist x c₂ ≤ r
  ht₁ : (T.induce {x : V | T.dist x c₁ < T.dist x c₂}).IsTree
  ht₂ : (T.induce {x : V | T.dist x c₂ < T.dist x c₁}).IsTree
  hdist : ∀ x y : V, T.dist x c₁ < T.dist x c₂ → T.dist y c₂ < T.dist y c₁ →
    T.dist x y = T.dist x c₁ + 1 + T.dist c₂ y
  hbig₁ : r + 2 ≤ {x : V | T.dist x c₁ < T.dist x c₂}.ncard
  hbig₂ : r + 2 ≤ {x : V | T.dist x c₂ < T.dist x c₁}.ncard

private def BicenterData.swap {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : BicenterData T r where
  c₁ := D.c₂
  c₂ := D.c₁
  hr := D.hr
  hT := D.hT
  hdiam := D.hdiam
  hadj := D.hadj.symm
  hne := fun x => (D.hne x).symm
  hle₁ := D.hle₂
  hle₂ := D.hle₁
  ht₁ := D.ht₂
  ht₂ := D.ht₁
  hdist := fun x y hx hy => by
    rw [SimpleGraph.dist_comm (u := x) (v := y), D.hdist y x hy hx,
      SimpleGraph.dist_comm (u := D.c₂) (v := x), SimpleGraph.dist_comm (u := y) (v := D.c₁)]
    ring
  hbig₁ := D.hbig₂
  hbig₂ := D.hbig₁

private def BicenterData.side₁ {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : Set V :=
  {x : V | T.dist x D.c₁ < T.dist x D.c₂}

private noncomputable def BicenterData.A₁ {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : Finset V :=
  Finset.univ.filter (fun x => T.dist x D.c₁ < T.dist x D.c₂)

private lemma mem_A₁_iff {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) {x : V} : x ∈ D.A₁ ↔ x ∈ D.side₁ := by
  simp [BicenterData.A₁, BicenterData.side₁]

private lemma A₁_card_eq_ncard {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : D.A₁.card = D.side₁.ncard := by
  have h : D.side₁ = (D.A₁ : Set V) := by
    ext x
    exact (mem_A₁_iff D).symm
  rw [h, Set.ncard_coe_finset]

private lemma card_side₁_eq_A₁_card {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : Fintype.card D.side₁ = D.A₁.card :=
  Fintype.card_of_finset' D.A₁ (fun _ => mem_A₁_iff D)

private lemma mem_side₁_self {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : D.c₁ ∈ D.side₁ := by
  simp only [BicenterData.side₁, Set.mem_ofPred_eq, dist_self, dist_eq_one_iff_adj.mpr D.hadj]
  omega

private lemma mem_A₁_self {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : D.c₁ ∈ D.A₁ :=
  (mem_A₁_iff D).mpr (mem_side₁_self D)

private lemma disjoint_A₁_swap {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : Disjoint D.A₁ D.swap.A₁ := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_A₁_iff] at hx₁ hx₂
  change T.dist x D.c₁ < T.dist x D.c₂ at hx₁
  change T.dist x D.c₂ < T.dist x D.c₁ at hx₂
  omega

private lemma union_A₁_swap {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : D.A₁ ∪ D.swap.A₁ = Finset.univ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  rw [mem_A₁_iff, mem_A₁_iff]
  exact lt_or_gt_of_ne (D.hne x)

private lemma card_A₁_add_swap {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : D.A₁.card + D.swap.A₁.card = Fintype.card V := by
  rw [← Finset.card_union_of_disjoint (disjoint_A₁_swap D), union_A₁_swap, Finset.card_univ]

private noncomputable def BicenterData.T₁ {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : SimpleGraph D.side₁ :=
  T.induce D.side₁

private noncomputable def BicenterData.root₁ {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : D.side₁ :=
  ⟨D.c₁, mem_side₁_self D⟩

private lemma BicenterData.ht_side₁ {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : D.T₁.IsTree :=
  D.ht₁

private lemma mem_swap_side₁_of_not_mem {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) {x : V} (hx : x ∉ D.side₁) : x ∈ D.swap.side₁ :=
  (lt_or_gt_of_ne (D.hne x)).resolve_left (by simpa [BicenterData.side₁] using hx)

private lemma induce_dist_eq {V : Type} {T : SimpleGraph V} (hT : T.IsTree) {S : Set V}
    (hS : (T.induce S).IsTree) (x y : S) : (T.induce S).dist x y = T.dist x.1 y.1 := by
  obtain ⟨p, hp_path, hp_len⟩ := hS.connected.exists_path_of_dist x y
  let f : T.induce S →g T := (SimpleGraph.Embedding.induce S).toHom
  have hf : Function.Injective f := Subtype.val_injective
  have hp'_path : (p.map f).IsPath :=
    (Walk.isPath_def _).mpr (by rw [Walk.support_map]; exact hp_path.support_nodup.map hf)
  obtain ⟨q, hq_path, hq_len⟩ := hT.connected.exists_path_of_dist x.1 y.1
  have huniq := (hT.existsUnique_path x.1 y.1).unique hp'_path hq_path
  rw [← hp_len, ← hq_len]
  exact (Walk.length_map f p).symm.trans (congrArg Walk.length huniq)

private lemma exists_far_vertex {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : ∃ a : D.side₁, D.T₁.dist a D.root₁ = r := by
  have hneV : Nonempty V := D.hT.connected.nonempty
  obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
  have hxy_r : T.dist x y = 2 * r + 1 := hxy.trans D.hdiam
  have htri : ∀ u v : V, u ∈ D.side₁ → v ∈ D.side₁ → T.dist u v ≤ 2 * r := by
    intro u v hu hv
    have h1 := D.hle₁ u hu
    have h2 := D.hle₁ v hv
    have h3 : T.dist u v ≤ T.dist u D.c₁ + T.dist D.c₁ v := D.hT.connected.dist_triangle
    rw [SimpleGraph.dist_comm (u := D.c₁) (v := v)] at h3
    omega
  have htri₂ : ∀ u v : V, u ∈ D.swap.side₁ → v ∈ D.swap.side₁ → T.dist u v ≤ 2 * r := by
    intro u v hu hv
    have h1 := D.hle₂ u hu
    have h2 := D.hle₂ v hv
    have h3 : T.dist u v ≤ T.dist u D.c₂ + T.dist D.c₂ v := D.hT.connected.dist_triangle
    rw [SimpleGraph.dist_comm (u := D.c₂) (v := v)] at h3
    omega
  rcases lt_or_gt_of_ne (D.hne x) with hx | hx <;> rcases lt_or_gt_of_ne (D.hne y) with hy | hy
  · exfalso; have := htri x y hx hy; omega
  · have hdeq := D.hdist x y hx hy
    have h1 := D.hle₁ x hx
    have h2 := D.hle₂ y hy
    rw [SimpleGraph.dist_comm (u := D.c₂) (v := y)] at hdeq
    refine ⟨⟨x, (show x ∈ D.side₁ from hx)⟩, ?_⟩
    dsimp [BicenterData.T₁]
    rw [induce_dist_eq D.hT D.ht_side₁]
    dsimp only [BicenterData.root₁]
    omega
  · have hdeq := D.hdist y x hy hx
    have h1 := D.hle₁ y hy
    have h2 := D.hle₂ x hx
    rw [SimpleGraph.dist_comm (u := x) (v := y)] at hxy_r
    rw [SimpleGraph.dist_comm (u := D.c₂) (v := x)] at hdeq
    refine ⟨⟨y, (show y ∈ D.side₁ from hy)⟩, ?_⟩
    dsimp [BicenterData.T₁]
    rw [induce_dist_eq D.hT D.ht_side₁]
    dsimp only [BicenterData.root₁]
    omega
  · exfalso; have := htri₂ x y hx hy; omega

private lemma eq_center_of_adj_across {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) {x y : V} (hx : x ∈ D.side₁) (hy : y ∈ D.swap.side₁)
    (hadj : T.Adj x y) : x = D.c₁ ∧ y = D.c₂ := by
  have h1 : T.dist x y = 1 := dist_eq_one_iff_adj.mpr hadj
  have h2 := D.hdist x y hx hy
  have hx0 : T.dist x D.c₁ = 0 := by omega
  have hy0 : T.dist D.c₂ y = 0 := by omega
  exact ⟨(D.hT.connected.dist_eq_zero_iff).mp hx0,
    ((D.hT.connected.dist_eq_zero_iff).mp hy0).symm⟩

private def RootedIso {A B : Type} (R₁ : SimpleGraph A) (a : A) (R₂ : SimpleGraph B) (b : B) : Prop :=
  ∃ φ : R₁ ≃g R₂, φ a = b

private lemma RootedIso.refl {A : Type} (R : SimpleGraph A) (a : A) : RootedIso R a R a :=
  ⟨{ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
     map_rel_iff' := fun {_ _} => Iff.rfl }, rfl⟩

private lemma RootedIso.symm {A B : Type} {R₁ : SimpleGraph A} {a : A} {R₂ : SimpleGraph B} {b : B}
    (h : RootedIso R₁ a R₂ b) : RootedIso R₂ b R₁ a := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.symm, by rw [← hφ, φ.symm_apply_apply]⟩

private lemma RootedIso.trans {A B C : Type} {R₁ : SimpleGraph A} {a : A}
    {R₂ : SimpleGraph B} {b : B} {R₃ : SimpleGraph C} {c : C}
    (h1 : RootedIso R₁ a R₂ b) (h2 : RootedIso R₂ b R₃ c) : RootedIso R₁ a R₃ c := by
  obtain ⟨φ₁, hφ₁⟩ := h1
  obtain ⟨φ₂, hφ₂⟩ := h2
  exact ⟨φ₁.trans φ₂, by simp [hφ₁, hφ₂]⟩

private lemma RootedIso.card_eq {A B : Type} [Fintype A] [Fintype B]
    {R₁ : SimpleGraph A} {a : A} {R₂ : SimpleGraph B} {b : B}
    (h : RootedIso R₁ a R₂ b) : Fintype.card A = Fintype.card B := by
  obtain ⟨φ, _⟩ := h
  exact Fintype.card_congr φ.toEquiv

private def attachPath {A : Type} (R : SimpleGraph A) (root : A) (r : ℕ) :
    SimpleGraph (A ⊕ Fin (r + 1)) where
  Adj u v := match u, v with
    | .inl a, .inl b => R.Adj a b
    | .inr i, .inr j => (pathGraph (r + 1)).Adj i j
    | .inl a, .inr i => a = root ∧ i.1 = 0
    | .inr i, .inl a => a = root ∧ i.1 = 0
  symm := ⟨fun u v h => by
    rcases u with a | i <;> rcases v with b | j
    · exact (R.adj_comm a b).mp h
    · exact h
    · exact h
    · exact ((pathGraph (r + 1)).adj_comm i j).mp h⟩
  loopless := ⟨fun u h => by
    rcases u with a | i
    · exact R.ne_of_adj h rfl
    · exact (pathGraph (r + 1)).ne_of_adj h rfl⟩

private lemma exists_path_pathGraph_h3 (d : ℕ) :
    ∀ k (hk : k ≤ d), ∃ q : (pathGraph (d + 1)).Walk 0 ⟨k, Nat.lt_succ_of_le hk⟩,
      q.IsPath ∧ q.length = k ∧ ∀ x ∈ q.support, x.1 ≤ k
  | 0, _ => ⟨Walk.nil, Walk.IsPath.nil, rfl, fun x hx => by
      change x ∈ [(0 : Fin (d + 1))] at hx
      rcases List.mem_singleton.mp hx with rfl
      exact Nat.zero_le 0⟩
  | k + 1, hk => by
    obtain ⟨q, hq_path, hq_len, hq_le⟩ := exists_path_pathGraph_h3 d k (by omega)
    have hadj : (pathGraph (d + 1)).Adj ⟨k, by omega⟩ ⟨k + 1, Nat.lt_succ_of_le hk⟩ := by
      simp [pathGraph_adj]
    have hnot : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (d + 1)) ∉ q.support := by
      intro hmem
      have h := hq_le _ hmem
      dsimp at h
      omega
    refine ⟨q.concat hadj, hq_path.concat hnot hadj, by rw [Walk.length_concat, hq_len], fun x hx => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have := hq_le x hx; omega
    · simp

private lemma attachPath_diam_walk {A : Type} (R : SimpleGraph A) (root a₀ : A) (r : ℕ)
    (hR : R.IsTree) (ha₀ : R.dist a₀ root = r) :
    ∃ q : (attachPath R root r).Walk (Sum.inl a₀) (Sum.inr ⟨r, Nat.lt_succ_self r⟩),
      q.IsPath ∧ q.length = 2 * r + 1 ∧
      q.getVert r = Sum.inl root ∧ q.getVert (r + 1) = Sum.inr 0 := by
  obtain ⟨p₁, hp₁_path, hp₁_len⟩ := hR.connected.exists_path_of_dist a₀ root
  obtain ⟨p₂, hp₂_path, hp₂_len, _⟩ := exists_path_pathGraph_h3 r r le_rfl
  let f₁ : R →g attachPath R root r := ⟨Sum.inl, fun h => by dsimp only [attachPath]; exact h⟩
  let f₂ : pathGraph (r + 1) →g attachPath R root r :=
    ⟨Sum.inr, fun h => by dsimp only [attachPath]; exact h⟩
  have hf₁ : Function.Injective f₁ := Sum.inl_injective
  have hf₂ : Function.Injective f₂ := Sum.inr_injective
  let q₁ := p₁.map f₁
  let q₂ := p₂.map f₂
  have hq₁_path : q₁.IsPath :=
    (Walk.isPath_def _).mpr (by rw [Walk.support_map]; exact hp₁_path.support_nodup.map hf₁)
  have hq₂_path : q₂.IsPath :=
    (Walk.isPath_def _).mpr (by rw [Walk.support_map]; exact hp₂_path.support_nodup.map hf₂)
  have hadj : (attachPath R root r).Adj (Sum.inl root) (Sum.inr (0 : Fin (r + 1))) := by
    simp [attachPath]
  have hdisj : ∀ x ∈ q₁.support, ∀ y ∈ q₂.support, x ≠ y := by
    intro x hx y hy
    rw [Walk.support_map, List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    exact Sum.inl_ne_inr
  let q := q₁.append (Walk.cons hadj q₂)
  have hq_supp : q.support = q₁.support ++ q₂.support := by
    dsimp [q]
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hq_supp]
    exact List.nodup_append.mpr ⟨hq₁_path.support_nodup, hq₂_path.support_nodup, hdisj⟩
  have hq₁_len : q₁.length = r := by dsimp [q₁]; rw [Walk.length_map, hp₁_len, ha₀]
  have hq₂_len : q₂.length = r := by dsimp [q₂]; rw [Walk.length_map, hp₂_len]
  have hq_len : q.length = 2 * r + 1 := by
    dsimp [q]
    rw [Walk.length_append, Walk.length_cons, hq₁_len, hq₂_len]
    omega
  have hgv₁ : q.getVert r = Sum.inl root := by
    dsimp [q]
    rw [Walk.getVert_append]
    split_ifs with h
    · exfalso; omega
    · have h0 : r - q₁.length = 0 := by omega
      rw [h0, Walk.getVert_zero]
      rfl
  have hgv₂ : q.getVert (r + 1) = Sum.inr 0 := by
    dsimp [q]
    rw [Walk.getVert_append]
    split_ifs with h
    · exfalso; omega
    · have hsub : r + 1 - q₁.length = 1 := by omega
      rw [hsub, Walk.getVert_cons_succ, Walk.getVert_zero]
  exact ⟨q, hq_path, hq_len, hgv₁, hgv₂⟩

private lemma bicenter_path_mid_of_len {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) {x₀ y₀ : V} {q : T.Walk x₀ y₀} (hq_path : q.IsPath)
    (hq_len : q.length = 2 * r + 1) :
    (x₀ ∈ D.side₁ ∧ y₀ ∈ D.swap.side₁ ∧ q.getVert r = D.c₁ ∧ q.getVert (r + 1) = D.c₂) ∨
    (x₀ ∈ D.swap.side₁ ∧ y₀ ∈ D.side₁ ∧ q.getVert r = D.c₂ ∧ q.getVert (r + 1) = D.c₁) := by
  obtain ⟨r₀, hr₀_path, hr₀_len⟩ := D.hT.connected.exists_path_of_dist x₀ y₀
  have huniq_q := (D.hT.existsUnique_path x₀ y₀).unique hq_path hr₀_path
  have hdist_xy : T.dist x₀ y₀ = 2 * r + 1 := by rw [← hr₀_len, ← huniq_q, hq_len]
  have htri₁ : ∀ u v : V, u ∈ D.side₁ → v ∈ D.side₁ → T.dist u v ≤ 2 * r := by
    intro u v hu hv
    have h1 := D.hle₁ u hu
    have h2 := D.hle₁ v hv
    have h3 : T.dist u v ≤ T.dist u D.c₁ + T.dist D.c₁ v := D.hT.connected.dist_triangle
    rw [SimpleGraph.dist_comm (u := D.c₁) (v := v)] at h3
    omega
  have htri₂ : ∀ u v : V, u ∈ D.swap.side₁ → v ∈ D.swap.side₁ → T.dist u v ≤ 2 * r := by
    intro u v hu hv
    have h1 := D.hle₂ u hu
    have h2 := D.hle₂ v hv
    have h3 : T.dist u v ≤ T.dist u D.c₂ + T.dist D.c₂ v := D.hT.connected.dist_triangle
    rw [SimpleGraph.dist_comm (u := D.c₂) (v := v)] at h3
    omega
  have side_path : ∀ (Dc : BicenterData T r),
      ∀ u ∈ Dc.side₁, ∀ v ∈ Dc.swap.side₁, T.dist u v = 2 * r + 1 →
      ∀ w : T.Walk u v, w.IsPath → w.length = 2 * r + 1 →
      w.getVert r = Dc.c₁ ∧ w.getVert (r + 1) = Dc.c₂ := by
    intro Dc u hu v hv huv_d w hw_path hw_len
    obtain ⟨w₁, hw₁_path, hw₁_len⟩ := Dc.hT.connected.exists_path_of_dist u Dc.c₁
    obtain ⟨w₂, hw₂_path, hw₂_len⟩ := Dc.hT.connected.exists_path_of_dist Dc.c₂ v
    have hc₁_side : Dc.c₁ ∈ Dc.side₁ := mem_side₁_self Dc
    have hc₂_side : Dc.c₂ ∈ Dc.swap.side₁ := mem_side₁_self Dc.swap
    have h_no_c₂ : ∀ z ∈ w₁.support, z ∈ Dc.side₁ := by
      intro z hz
      obtain ⟨p_uz, p_zc, hp_uz, hp_zc, hw₁_app⟩ := hw₁_path.mem_support_iff_exists_append.mp hz
      by_contra hnot
      have hz₂ : z ∈ Dc.swap.side₁ := (lt_or_gt_of_ne (Dc.hne z)).resolve_left hnot
      have hdz : T.dist z Dc.c₁ = T.dist z Dc.c₂ + 1 := by
        have h_eq := Dc.hT.dist_eq_dist_add_one_of_adj z Dc.hadj
        change T.dist z Dc.c₂ < T.dist z Dc.c₁ at hz₂
        omega
      obtain ⟨p_zu, _⟩ := Dc.hT.connected.exists_path_of_dist z Dc.c₂
      have hlen_zc : T.dist z Dc.c₁ ≤ p_zc.length := dist_le p_zc
      have hlen_uz : T.dist u z ≤ p_uz.length := dist_le p_uz
      have hlen_sum : p_uz.length + p_zc.length = w₁.length := by rw [hw₁_app, Walk.length_append]
      have huc₂ : T.dist u Dc.c₂ = T.dist u Dc.c₁ + 1 := by
        have := Dc.hT.dist_eq_dist_add_one_of_adj u Dc.hadj
        change T.dist u Dc.c₁ < T.dist u Dc.c₂ at hu
        omega
      have htri_u : T.dist u Dc.c₂ ≤ T.dist u z + T.dist z Dc.c₂ := Dc.hT.connected.dist_triangle
      omega
    have h_no_c₁ : ∀ z ∈ w₂.support, z ∈ Dc.swap.side₁ := by
      intro z hz
      obtain ⟨p_cz, p_zv, hp_cz, hp_zv, hw₂_app⟩ := hw₂_path.mem_support_iff_exists_append.mp hz
      by_contra hnot
      have hz₁ : z ∈ Dc.side₁ := (lt_or_gt_of_ne (Dc.hne z)).resolve_right hnot
      have hdz : T.dist z Dc.c₂ = T.dist z Dc.c₁ + 1 := by
        have := Dc.hT.dist_eq_dist_add_one_of_adj z Dc.hadj
        change T.dist z Dc.c₁ < T.dist z Dc.c₂ at hz₁
        omega
      have hlen_cz : T.dist Dc.c₂ z ≤ p_cz.length := dist_le p_cz
      have hlen_zv : T.dist z v ≤ p_zv.length := dist_le p_zv
      have hlen_sum : p_cz.length + p_zv.length = w₂.length := by rw [hw₂_app, Walk.length_append]
      have hvc₁ : T.dist Dc.c₁ v = T.dist Dc.c₂ v + 1 := by
        have := Dc.hT.dist_eq_dist_add_one_of_adj v Dc.hadj
        change T.dist v Dc.c₂ < T.dist v Dc.c₁ at hv
        rw [SimpleGraph.dist_comm (u := Dc.c₁) (v := v), SimpleGraph.dist_comm (u := Dc.c₂) (v := v)]
        omega
      have htri_v : T.dist Dc.c₁ v ≤ T.dist Dc.c₁ z + T.dist z v := Dc.hT.connected.dist_triangle
      rw [SimpleGraph.dist_comm (u := Dc.c₁) (v := z)] at htri_v
      rw [SimpleGraph.dist_comm (u := Dc.c₂) (v := z)] at hlen_cz
      omega
    have hdisj : ∀ a ∈ w₁.support, ∀ b ∈ w₂.support, a ≠ b := by
      intro a ha b hb hab
      subst hab
      have h1 := h_no_c₂ a ha
      have h2 := h_no_c₁ a hb
      change T.dist a Dc.c₁ < T.dist a Dc.c₂ at h1
      change T.dist a Dc.c₂ < T.dist a Dc.c₁ at h2
      omega
    let w' : T.Walk u v := w₁.append (Walk.cons Dc.hadj w₂)
    have hw'_supp : w'.support = w₁.support ++ w₂.support := by
      dsimp [w']
      rw [Walk.support_append, Walk.support_cons, List.tail_cons]
    have hw'_path : w'.IsPath := by
      rw [Walk.isPath_def, hw'_supp]
      exact List.nodup_append.mpr ⟨hw₁_path.support_nodup, hw₂_path.support_nodup, hdisj⟩
    have hw_eq : w = w' := (Dc.hT.existsUnique_path u v).unique hw_path hw'_path
    have h1_le := Dc.hle₁ u hu
    have h2_le := Dc.hle₂ v hv
    have hdeq := Dc.hdist u v hu hv
    rw [SimpleGraph.dist_comm (u := Dc.c₂) (v := v)] at hdeq
    have hw₁_r : w₁.length = r := by omega
    rw [hw_eq]
    dsimp [w']
    constructor
    · rw [Walk.getVert_append]
      split_ifs with h
      · exfalso; omega
      · have h0 : r - w₁.length = 0 := by omega
        rw [h0, Walk.getVert_zero]
    · rw [Walk.getVert_append]
      split_ifs with h
      · exfalso; omega
      · have hsub : r + 1 - w₁.length = 1 := by omega
        rw [hsub, Walk.getVert_cons_succ, Walk.getVert_zero]
  rcases lt_or_gt_of_ne (D.hne x₀) with hx | hx <;> rcases lt_or_gt_of_ne (D.hne y₀) with hy | hy
  · exfalso; have := htri₁ x₀ y₀ hx hy; omega
  · have h := side_path D x₀ hx y₀ hy hdist_xy q hq_path hq_len
    exact Or.inl ⟨hx, hy, h.1, h.2⟩
  · have h := side_path D.swap x₀ hx y₀ hy hdist_xy q hq_path hq_len
    exact Or.inr ⟨hx, hy, h.1, h.2⟩
  · exfalso; have := htri₂ x₀ y₀ hx hy; omega

private lemma walk_mem_side_of_not_mem_other {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) {x : V} (w : T.Walk x D.c₁) (hc₂ : D.c₂ ∉ w.support) :
    x ∈ D.side₁ := by
  by_contra hnot
  have hx₂ : x ∈ D.swap.side₁ := (lt_or_gt_of_ne (D.hne x)).resolve_left hnot
  obtain ⟨p, hp_path, hp_len⟩ := D.hT.connected.exists_path_of_dist x D.c₂
  have hc₁_not : D.c₁ ∉ p.support := by
    intro hc₁
    obtain ⟨q, hq_path, hq_len⟩ := D.hT.connected.exists_path_of_dist x D.c₁
    have heq := D.hT.isAcyclic.path_concat hq_path hp_path D.hadj hc₁
    have hlen_eq : p.length = q.length + 1 := by rw [heq, Walk.length_concat]
    change T.dist x D.c₂ < T.dist x D.c₁ at hx₂
    omega
  have hp_cat : (p.concat D.hadj.symm).IsPath := hp_path.concat hc₁_not D.hadj.symm
  have hw_path : w.toPath.val.IsPath := w.toPath.isPath
  have huniq := (D.hT.existsUnique_path x D.c₁).unique hw_path hp_cat
  apply hc₂
  apply Walk.support_toPath_subset_support
  rw [huniq, Walk.support_concat, List.mem_append, List.mem_singleton]
  left
  exact p.end_mem_support

private noncomputable def rootedCopies {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) {A : Type} [Fintype A] (R : SimpleGraph A) (root : A) :
    Finset (Finset V) :=
  Finset.univ.filter fun S₁ : Finset V =>
    S₁ ⊆ D.A₁ ∧ D.c₁ ∈ S₁ ∧ ∃ φ : R ≃g T.induce (S₁ : Set V), (φ root).1 = D.c₁

private lemma mem_rootedCopies_iff {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) {A : Type} [Fintype A] (R : SimpleGraph A) (root : A) (S₁ : Finset V) :
    S₁ ∈ rootedCopies D R root ↔
      S₁ ⊆ D.A₁ ∧ D.c₁ ∈ S₁ ∧ ∃ φ : R ≃g T.induce (S₁ : Set V), (φ root).1 = D.c₁ := by
  simp [rootedCopies]

private lemma attachPath_decomp {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) {A : Type} [Fintype A] {R : SimpleGraph A} {root : A}
    (hR : R.IsTree) (hR_far : ∃ a₀ : A, R.dist a₀ root = r)
    (_hR_card : r + 2 ≤ Fintype.card A) (S : Finset V) :
    Nonempty (T.induce (S : Set V) ≃g attachPath R root r) ↔
      (S ∩ D.A₁ ∈ rootedCopies D R root ∧ S ∩ D.swap.A₁ ∈ rootedCopies D.swap (pathGraph (r + 1)) 0) ∨
      (S ∩ D.swap.A₁ ∈ rootedCopies D.swap R root ∧ S ∩ D.A₁ ∈ rootedCopies D (pathGraph (r + 1)) 0) := by
  constructor
  · rintro ⟨ψ⟩
    let φ : attachPath R root r ≃g T.induce (S : Set V) := ψ.symm
    obtain ⟨a₀, ha₀⟩ := hR_far
    obtain ⟨q_att, hq_att_path, hq_att_len, hgv₁, hgv₂⟩ := attachPath_diam_walk R root a₀ r hR ha₀
    let hom : attachPath R root r →g T := (SimpleGraph.Embedding.induce (S : Set V)).toHom.comp φ.toHom
    have hinj : Function.Injective hom := Subtype.val_injective.comp φ.injective
    let q := q_att.map hom
    have hq_path : q.IsPath :=
      (Walk.isPath_def _).mpr (by rw [Walk.support_map]; exact hq_att_path.support_nodup.map hinj)
    have hq_len : q.length = 2 * r + 1 := (Walk.length_map hom q_att).trans hq_att_len
    have hq_gv₁ : q.getVert r = (φ (Sum.inl root)).1 := by
      dsimp [q]
      rw [Walk.getVert_map, hgv₁]
      rfl
    have hq_gv₂ : q.getVert (r + 1) = (φ (Sum.inr 0)).1 := by
      dsimp [q]
      rw [Walk.getVert_map, hgv₂]
      rfl
    have hmid := bicenter_path_mid_of_len D hq_path hq_len
    have extract_pair : ∀ (Dc : BicenterData T r)
        (hc₁ : (φ (Sum.inl root)).1 = Dc.c₁) (hc₂ : (φ (Sum.inr 0)).1 = Dc.c₂),
        S ∩ Dc.A₁ ∈ rootedCopies Dc R root ∧
        S ∩ Dc.swap.A₁ ∈ rootedCopies Dc.swap (pathGraph (r + 1)) 0 := by
      intro Dc hc₁ hc₂
      have hin_side₁ : ∀ a : A, (φ (Sum.inl a)).1 ∈ Dc.side₁ := by
        intro a
        obtain ⟨pa, _⟩ := hR.connected.exists_path_of_dist a root
        let fR : R →g attachPath R root r := ⟨Sum.inl, fun h => by dsimp only [attachPath]; exact h⟩
        let w0 := (pa.map fR).map hom
        have hc₁' : hom (fR root) = Dc.c₁ := hc₁
        let w : T.Walk (hom (fR a)) Dc.c₁ := w0.copy rfl hc₁'
        change hom (fR a) ∈ Dc.side₁
        refine walk_mem_side_of_not_mem_other Dc w ?_
        intro hmem
        dsimp only [w, w0] at hmem
        rw [Walk.support_copy, Walk.support_map, Walk.support_map] at hmem
        simp only [List.mem_map] at hmem
        obtain ⟨_, ⟨u, _, rfl⟩, hu⟩ := hmem
        have h_eq : φ (Sum.inl u) = φ (Sum.inr 0) := Subtype.ext (hu.trans hc₂.symm)
        exact Sum.inl_ne_inr (φ.injective h_eq)
      have hin_side₂ : ∀ i : Fin (r + 1), (φ (Sum.inr i)).1 ∈ Dc.swap.side₁ := by
        intro i
        obtain ⟨pi⟩ := pathGraph_preconnected (r + 1) i 0
        let fP : pathGraph (r + 1) →g attachPath R root r :=
          ⟨Sum.inr, fun h => by dsimp only [attachPath]; exact h⟩
        let w0 := (pi.map fP).map hom
        have hc₂' : hom (fP 0) = Dc.swap.c₁ := hc₂
        let w : T.Walk (hom (fP i)) Dc.swap.c₁ := w0.copy rfl hc₂'
        change hom (fP i) ∈ Dc.swap.side₁
        refine walk_mem_side_of_not_mem_other Dc.swap w ?_
        intro hmem
        dsimp only [w, w0] at hmem
        rw [Walk.support_copy, Walk.support_map, Walk.support_map] at hmem
        simp only [List.mem_map] at hmem
        obtain ⟨_, ⟨j, _, rfl⟩, hj⟩ := hmem
        change (φ (Sum.inr j)).1 = Dc.c₁ at hj
        have h_eq : φ (Sum.inr j) = φ (Sum.inl root) := Subtype.ext (hj.trans hc₁.symm)
        exact Sum.inr_ne_inl (φ.injective h_eq)
      have hSA₁ : S ∩ Dc.A₁ = (Finset.univ : Finset A).image (fun a => (φ (Sum.inl a)).1) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxS, hxA⟩
          obtain ⟨u, hu⟩ := φ.surjective ⟨x, hxS⟩
          rcases u with a | i
          · exact ⟨a, congrArg Subtype.val hu⟩
          · exfalso
            have hx_eq : (φ (Sum.inr i)).1 = x := congrArg Subtype.val hu
            have hx2 : x ∈ Dc.swap.side₁ := hx_eq ▸ hin_side₂ i
            have hx1 : x ∈ Dc.side₁ := (mem_A₁_iff Dc).mp hxA
            change T.dist x Dc.c₁ < T.dist x Dc.c₂ at hx1
            change T.dist x Dc.c₂ < T.dist x Dc.c₁ at hx2
            omega
        · rintro ⟨a, rfl⟩
          exact ⟨(φ (Sum.inl a)).2, (mem_A₁_iff Dc).mpr (hin_side₁ a)⟩
      have hSA₂ : S ∩ Dc.swap.A₁ =
          (Finset.univ : Finset (Fin (r + 1))).image (fun i => (φ (Sum.inr i)).1) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxS, hxA⟩
          obtain ⟨u, hu⟩ := φ.surjective ⟨x, hxS⟩
          rcases u with a | i
          · exfalso
            have hx_eq : (φ (Sum.inl a)).1 = x := congrArg Subtype.val hu
            have hx1 : x ∈ Dc.side₁ := hx_eq ▸ hin_side₁ a
            have hx2 : x ∈ Dc.swap.side₁ := (mem_A₁_iff Dc.swap).mp hxA
            change T.dist x Dc.c₁ < T.dist x Dc.c₂ at hx1
            change T.dist x Dc.c₂ < T.dist x Dc.c₁ at hx2
            omega
          · exact ⟨i, congrArg Subtype.val hu⟩
        · rintro ⟨i, rfl⟩
          exact ⟨(φ (Sum.inr i)).2, (mem_A₁_iff Dc.swap).mpr (hin_side₂ i)⟩
      constructor
      · rw [mem_rootedCopies_iff]
        refine ⟨Finset.inter_subset_right, ?_, ?_⟩
        · rw [hSA₁]
          exact Finset.mem_image.mpr ⟨root, Finset.mem_univ _, hc₁⟩
        · let φ₁ : R ≃g T.induce ((S ∩ Dc.A₁ : Finset V) : Set V) :=
            { toFun := fun a => ⟨(φ (Sum.inl a)).1, by
                rw [Finset.mem_coe, hSA₁]
                exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
              invFun := fun x => by
                have hx : x.1 ∈ (Finset.univ : Finset A).image (fun a => (φ (Sum.inl a)).1) := by
                  rw [← hSA₁]; exact Finset.mem_coe.mp x.2
                exact (Finset.mem_image.mp hx).choose
              left_inv := fun a => by
                dsimp only
                have hx : (φ (Sum.inl a)).1 ∈
                    (Finset.univ : Finset A).image (fun a' => (φ (Sum.inl a')).1) :=
                  Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
                have hspec := (Finset.mem_image.mp hx).choose_spec.2
                exact Sum.inl_injective (φ.injective (Subtype.ext hspec))
              right_inv := fun x => by
                ext
                dsimp only
                have hx : x.1 ∈ (Finset.univ : Finset A).image (fun a => (φ (Sum.inl a)).1) := by
                  rw [← hSA₁]; exact Finset.mem_coe.mp x.2
                exact (Finset.mem_image.mp hx).choose_spec.2
              map_rel_iff' := fun {a b} => by
                change T.Adj (φ (Sum.inl a)).1 (φ (Sum.inl b)).1 ↔ R.Adj a b
                simpa [attachPath, SimpleGraph.induce_adj] using
                  (φ.map_rel_iff (a := Sum.inl a) (b := Sum.inl b)) }
          exact ⟨φ₁, hc₁⟩
      · rw [mem_rootedCopies_iff]
        refine ⟨Finset.inter_subset_right, ?_, ?_⟩
        · rw [hSA₂]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hc₂⟩
        · let φ₂ : pathGraph (r + 1) ≃g T.induce ((S ∩ Dc.swap.A₁ : Finset V) : Set V) :=
            { toFun := fun i => ⟨(φ (Sum.inr i)).1, by
                rw [Finset.mem_coe, hSA₂]
                exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
              invFun := fun x => by
                have hx : x.1 ∈ (Finset.univ : Finset (Fin (r + 1))).image
                    (fun i => (φ (Sum.inr i)).1) := by
                  rw [← hSA₂]; exact Finset.mem_coe.mp x.2
                exact (Finset.mem_image.mp hx).choose
              left_inv := fun i => by
                dsimp only
                have hx : (φ (Sum.inr i)).1 ∈ (Finset.univ : Finset (Fin (r + 1))).image
                    (fun i' => (φ (Sum.inr i')).1) :=
                  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
                have hspec := (Finset.mem_image.mp hx).choose_spec.2
                exact Sum.inr_injective (φ.injective (Subtype.ext hspec))
              right_inv := fun x => by
                ext
                dsimp only
                have hx : x.1 ∈ (Finset.univ : Finset (Fin (r + 1))).image
                    (fun i => (φ (Sum.inr i)).1) := by
                  rw [← hSA₂]; exact Finset.mem_coe.mp x.2
                exact (Finset.mem_image.mp hx).choose_spec.2
              map_rel_iff' := fun {i j} => by
                change T.Adj (φ (Sum.inr i)).1 (φ (Sum.inr j)).1 ↔ (pathGraph (r + 1)).Adj i j
                simpa [attachPath, SimpleGraph.induce_adj] using
                  (φ.map_rel_iff (a := Sum.inr i) (b := Sum.inr j)) }
          exact ⟨φ₂, hc₂⟩
    rcases hmid with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
    · exact Or.inl (extract_pair D (hq_gv₁ ▸ h1) (hq_gv₂ ▸ h2))
    · exact Or.inr (extract_pair D.swap (hq_gv₁ ▸ h1) (hq_gv₂ ▸ h2))
  · have build_iso : ∀ (Dc : BicenterData T r),
        S ∩ Dc.A₁ ∈ rootedCopies Dc R root →
        S ∩ Dc.swap.A₁ ∈ rootedCopies Dc.swap (pathGraph (r + 1)) 0 →
        Nonempty (T.induce (S : Set V) ≃g attachPath R root r) := by
      intro Dc h1 h2
      rw [mem_rootedCopies_iff] at h1 h2
      obtain ⟨hsub₁, hc₁_in, ⟨φ₁, hφ₁⟩⟩ := h1
      obtain ⟨hsub₂, hc₂_in, ⟨φ₂, hφ₂⟩⟩ := h2
      have hS_eq : (S ∩ Dc.A₁) ∪ (S ∩ Dc.swap.A₁) = S := by
        rw [← Finset.inter_union_distrib_left, union_A₁_swap Dc, Finset.inter_univ]
      have hdisj_SA : Disjoint (S ∩ Dc.A₁) (S ∩ Dc.swap.A₁) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (disjoint_A₁_swap Dc)
      let φ : attachPath R root r ≃g T.induce (S : Set V) :=
        { toFun := Sum.elim
            (fun a => ⟨(φ₁ a).1, Finset.mem_coe.mpr (Finset.inter_subset_left (Finset.mem_coe.mp (φ₁ a).2))⟩)
            (fun i => ⟨(φ₂ i).1, Finset.mem_coe.mpr (Finset.inter_subset_left (Finset.mem_coe.mp (φ₂ i).2))⟩)
          invFun := fun x =>
            if hx : x.1 ∈ S ∩ Dc.A₁ then
              Sum.inl (φ₁.symm ⟨x.1, Finset.mem_coe.mpr hx⟩)
            else
              Sum.inr (φ₂.symm ⟨x.1, Finset.mem_coe.mpr
                ((Finset.mem_union.mp ((Finset.ext_iff.mp hS_eq x.1).mpr (Finset.mem_coe.mp x.2))).resolve_left hx)⟩)
          left_inv := fun u => by
            rcases u with a | i
            · dsimp only [Sum.elim_inl]
              have ha : (φ₁ a).1 ∈ S ∩ Dc.A₁ := Finset.mem_coe.mp (φ₁ a).2
              rw [dif_pos ha]
              simp
            · dsimp only [Sum.elim_inr]
              have hi : (φ₂ i).1 ∈ S ∩ Dc.swap.A₁ := Finset.mem_coe.mp (φ₂ i).2
              have hnot : (φ₂ i).1 ∉ S ∩ Dc.A₁ := Finset.disjoint_right.mp hdisj_SA hi
              rw [dif_neg hnot]
              simp
          right_inv := fun x => by
            ext
            dsimp only
            by_cases hx : x.1 ∈ S ∩ Dc.A₁
            · rw [dif_pos hx]
              dsimp only [Sum.elim_inl]
              exact congrArg Subtype.val (φ₁.apply_symm_apply ⟨x.1, Finset.mem_coe.mpr hx⟩)
            · rw [dif_neg hx]
              dsimp only [Sum.elim_inr]
              exact congrArg Subtype.val (φ₂.apply_symm_apply _)
          map_rel_iff' := fun {u v} => by
            rcases u with a | i <;> rcases v with b | j <;> dsimp only [attachPath]
            · change T.Adj (φ₁ a).1 (φ₁ b).1 ↔ R.Adj a b
              simpa [SimpleGraph.induce_adj] using (φ₁.map_rel_iff (a := a) (b := b))
            · change T.Adj (φ₁ a).1 (φ₂ j).1 ↔ a = root ∧ j.1 = 0
              have ha_side : (φ₁ a).1 ∈ Dc.side₁ := (mem_A₁_iff Dc).mp (hsub₁ (Finset.mem_coe.mp (φ₁ a).2))
              have hj_side : (φ₂ j).1 ∈ Dc.swap.side₁ := (mem_A₁_iff Dc.swap).mp (hsub₂ (Finset.mem_coe.mp (φ₂ j).2))
              constructor
              · intro hadj
                obtain ⟨hxa, hyj⟩ := eq_center_of_adj_across Dc ha_side hj_side hadj
                have ha_eq : a = root := φ₁.injective (Subtype.ext (hxa.trans hφ₁.symm))
                have hj_eq : j = 0 := φ₂.injective (Subtype.ext (hyj.trans hφ₂.symm))
                exact ⟨ha_eq, by simp [hj_eq]⟩
              · rintro ⟨rfl, hj0⟩
                have hj_eq : j = 0 := Fin.ext hj0
                subst hj_eq
                rw [hφ₁, hφ₂]
                exact Dc.hadj
            · change T.Adj (φ₂ i).1 (φ₁ b).1 ↔ b = root ∧ i.1 = 0
              have hb_side : (φ₁ b).1 ∈ Dc.side₁ := (mem_A₁_iff Dc).mp (hsub₁ (Finset.mem_coe.mp (φ₁ b).2))
              have hi_side : (φ₂ i).1 ∈ Dc.swap.side₁ := (mem_A₁_iff Dc.swap).mp (hsub₂ (Finset.mem_coe.mp (φ₂ i).2))
              rw [adj_comm]
              constructor
              · intro hadj
                obtain ⟨hxb, hyi⟩ := eq_center_of_adj_across Dc hb_side hi_side hadj
                have hb_eq : b = root := φ₁.injective (Subtype.ext (hxb.trans hφ₁.symm))
                have hi_eq : i = 0 := φ₂.injective (Subtype.ext (hyi.trans hφ₂.symm))
                exact ⟨hb_eq, by simp [hi_eq]⟩
              · rintro ⟨rfl, hi0⟩
                have hi_eq : i = 0 := Fin.ext hi0
                subst hi_eq
                rw [hφ₁, hφ₂]
                exact Dc.hadj
            · change T.Adj (φ₂ i).1 (φ₂ j).1 ↔ (pathGraph (r + 1)).Adj i j
              simpa [SimpleGraph.induce_adj] using (φ₂.map_rel_iff (a := i) (b := j)) }
      exact ⟨φ.symm⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact build_iso D h1 h2
    · exact build_iso D.swap h1 h2

private lemma ncard_attachPath_eq {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) {A : Type} [Fintype A] {R : SimpleGraph A} {root : A}
    (hR : R.IsTree) (hR_far : ∃ a₀ : A, R.dist a₀ root = r)
    (hR_card : r + 2 ≤ Fintype.card A) :
    {S : Finset V | Nonempty (T.induce (S : Set V) ≃g attachPath R root r)}.ncard =
      (rootedCopies D R root).card * (rootedCopies D.swap (pathGraph (r + 1)) 0).card +
      (rootedCopies D.swap R root).card * (rootedCopies D (pathGraph (r + 1)) 0).card := by
  let F_all : Finset (Finset V) :=
    Finset.univ.filter fun S => Nonempty (T.induce (S : Set V) ≃g attachPath R root r)
  have hncard : {S : Finset V | Nonempty (T.induce (S : Set V) ≃g attachPath R root r)}.ncard =
      F_all.card := by
    have hset : {S : Finset V | Nonempty (T.induce (S : Set V) ≃g attachPath R root r)} =
        (F_all : Set (Finset V)) := by
      ext S; simp [F_all]
    rw [hset, Set.ncard_coe_finset]
  rw [hncard]
  let F₁ : Finset (Finset V) :=
    (rootedCopies D R root ×ˢ rootedCopies D.swap (pathGraph (r + 1)) 0).image (fun p => p.1 ∪ p.2)
  let F₂ : Finset (Finset V) :=
    (rootedCopies D.swap R root ×ˢ rootedCopies D (pathGraph (r + 1)) 0).image (fun p => p.1 ∪ p.2)
  have hF_eq : F_all = F₁ ∪ F₂ := by
    ext S
    simp only [F_all, F₁, F₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Finset.mem_product, Prod.exists]
    rw [attachPath_decomp D hR hR_far hR_card]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left
        refine ⟨S ∩ D.A₁, S ∩ D.swap.A₁, ⟨h1, h2⟩, ?_⟩
        rw [← Finset.inter_union_distrib_left, union_A₁_swap D, Finset.inter_univ]
      · right
        refine ⟨S ∩ D.swap.A₁, S ∩ D.A₁, ⟨h1, h2⟩, ?_⟩
        rw [← Finset.inter_union_distrib_left, Finset.union_comm D.swap.A₁ D.A₁,
          union_A₁_swap D, Finset.inter_univ]
    · rintro (⟨S₁, S₂, ⟨h1, h2⟩, rfl⟩ | ⟨S₁, S₂, ⟨h1, h2⟩, rfl⟩)
      · left
        have hs₁ : S₁ ⊆ D.A₁ := ((mem_rootedCopies_iff D R root S₁).mp h1).1
        have hs₂ : S₂ ⊆ D.swap.A₁ := ((mem_rootedCopies_iff D.swap (pathGraph (r + 1)) 0 S₂).mp h2).1
        have hdisj₁ : Disjoint S₂ D.A₁ := Disjoint.mono_left hs₂ (disjoint_A₁_swap D).symm
        have hdisj₂ : Disjoint S₁ D.swap.A₁ := Disjoint.mono_left hs₁ (disjoint_A₁_swap D)
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs₁,
          Finset.disjoint_iff_inter_eq_empty.mp hdisj₁, Finset.union_empty]
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj₂,
          Finset.empty_union, Finset.inter_eq_left.mpr hs₂]
        exact ⟨h1, h2⟩
      · right
        have hs₁ : S₁ ⊆ D.swap.A₁ := ((mem_rootedCopies_iff D.swap R root S₁).mp h1).1
        have hs₂ : S₂ ⊆ D.A₁ := ((mem_rootedCopies_iff D (pathGraph (r + 1)) 0 S₂).mp h2).1
        have hdisj₁ : Disjoint S₂ D.swap.A₁ := Disjoint.mono_left hs₂ (disjoint_A₁_swap D)
        have hdisj₂ : Disjoint S₁ D.A₁ := Disjoint.mono_left hs₁ (disjoint_A₁_swap D).symm
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs₁,
          Finset.disjoint_iff_inter_eq_empty.mp hdisj₁, Finset.union_empty]
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj₂,
          Finset.empty_union, Finset.inter_eq_left.mpr hs₂]
        exact ⟨h1, h2⟩
  have hF_disj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [Finset.mem_image] at hS₁ hS₂
    obtain ⟨⟨S₁, S₂⟩, hmem₁, rfl⟩ := hS₁
    obtain ⟨⟨T₁, T₂⟩, hmem₂, heq⟩ := hS₂
    rw [Finset.mem_product, mem_rootedCopies_iff, mem_rootedCopies_iff] at hmem₁ hmem₂
    have hs₁ : S₁ ⊆ D.A₁ := hmem₁.1.1
    have hs₂ : S₂ ⊆ D.swap.A₁ := hmem₁.2.1
    have ht₁ : T₁ ⊆ D.swap.A₁ := hmem₂.1.1
    have ht₂ : T₂ ⊆ D.A₁ := hmem₂.2.1
    have hdisj_s₂ : Disjoint S₂ D.A₁ := Disjoint.mono_left hs₂ (disjoint_A₁_swap D).symm
    have hdisj_t₁ : Disjoint T₁ D.A₁ := Disjoint.mono_left ht₁ (disjoint_A₁_swap D).symm
    have h_inter : S₁ = T₂ := by
      have h := congrArg (· ∩ D.A₁) heq
      simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs₁,
        Finset.inter_eq_left.mpr ht₂, Finset.disjoint_iff_inter_eq_empty.mp hdisj_s₂,
        Finset.disjoint_iff_inter_eq_empty.mp hdisj_t₁] using h.symm
    obtain ⟨φ₁, _⟩ := hmem₁.1.2.2
    obtain ⟨φ₂, _⟩ := hmem₂.2.2.2
    have hc₁ : S₁.card = Fintype.card A := by
      simpa using (Fintype.card_congr φ₁.toEquiv).symm
    have hc₂ : T₂.card = r + 1 := by
      simpa using (Fintype.card_congr φ₂.toEquiv).symm
    have h_card_inter : S₁.card = T₂.card := congrArg Finset.card h_inter
    omega
  have hinj_pair : ∀ (Dc₁ Dc₂ : BicenterData T r), Disjoint Dc₁.A₁ Dc₂.A₁ →
      ∀ {B : Type} [Fintype B] (RB : SimpleGraph B) (rB : B),
      Set.InjOn (fun p : Finset V × Finset V => p.1 ∪ p.2)
        ((rootedCopies Dc₁ R root ×ˢ rootedCopies Dc₂ RB rB : Finset (Finset V × Finset V)) :
          Set (Finset V × Finset V)) := by
    intro Dc₁ Dc₂ hdisj B _ RB rB ⟨S₁, S₂⟩ h1 ⟨T₁, T₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product, mem_rootedCopies_iff, mem_rootedCopies_iff] at h1 h2
    have h_1 : S₁ = T₁ := by
      have h := congrArg (· ∩ Dc₁.A₁) heq
      have hd1 : Disjoint S₂ Dc₁.A₁ := Disjoint.mono_left h1.2.1 hdisj.symm
      have hd2 : Disjoint T₂ Dc₁.A₁ := Disjoint.mono_left h2.2.1 hdisj.symm
      simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1.1.1,
        Finset.inter_eq_left.mpr h2.1.1, Finset.disjoint_iff_inter_eq_empty.mp hd1,
        Finset.disjoint_iff_inter_eq_empty.mp hd2] using h
    have h_2 : S₂ = T₂ := by
      have h := congrArg (· ∩ Dc₂.A₁) heq
      have hd1 : Disjoint S₁ Dc₂.A₁ := Disjoint.mono_left h1.1.1 hdisj
      have hd2 : Disjoint T₁ Dc₂.A₁ := Disjoint.mono_left h2.1.1 hdisj
      simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1.2.1,
        Finset.inter_eq_left.mpr h2.2.1, Finset.disjoint_iff_inter_eq_empty.mp hd1,
        Finset.disjoint_iff_inter_eq_empty.mp hd2] using h
    exact Prod.ext h_1 h_2
  rw [hF_eq, Finset.card_union_of_disjoint hF_disj]
  dsimp only [F₁, F₂]
  rw [Finset.card_image_of_injOn (hinj_pair D D.swap (disjoint_A₁_swap D) (pathGraph (r + 1)) 0),
    Finset.card_product,
    Finset.card_image_of_injOn (hinj_pair D.swap D (disjoint_A₁_swap D).symm (pathGraph (r + 1)) 0),
    Finset.card_product]

private lemma mem_rootedCopies_self {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : D.A₁ ∈ rootedCopies D D.T₁ D.root₁ := by
  rw [mem_rootedCopies_iff]
  refine ⟨Finset.Subset.refl _, mem_A₁_self D, ?_⟩
  let φ : D.T₁ ≃g T.induce (D.A₁ : Set V) :=
    { toFun := fun x => ⟨x.1, Finset.mem_coe.mpr ((mem_A₁_iff D).mpr x.2)⟩
      invFun := fun x => ⟨x.1, (mem_A₁_iff D).mp (Finset.mem_coe.mp x.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {_ _} => Iff.rfl }
  exact ⟨φ, rfl⟩

private lemma rootedCopies_rays_pos {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) : 0 < (rootedCopies D (pathGraph (r + 1)) 0).card := by
  obtain ⟨a₀, ha₀⟩ := exists_far_vertex D
  obtain ⟨p, hp_path, hp_len⟩ := D.ht_side₁.connected.exists_path_of_dist a₀ D.root₁
  let p' := p.reverse
  have hp'_path : p'.IsPath := hp_path.reverse
  have hp'_len : p'.length = r := by dsimp [p']; rw [Walk.length_reverse, hp_len, ha₀]
  let P : Finset V := (p'.support.map Subtype.val).toFinset
  have hP_sub : P ⊆ D.A₁ := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact (mem_A₁_iff D).mpr y.2
  have hc₁_P : D.c₁ ∈ P := by
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨D.root₁, p'.start_mem_support, rfl⟩
  let φ : pathGraph (r + 1) ≃g T.induce (P : Set V) :=
    { toFun := fun i => ⟨(p'.getVert i.1).1, by
        rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
        exact ⟨p'.getVert i.1, p'.getVert_mem_support i.1, rfl⟩⟩
      invFun := fun x => ⟨(p'.support.map Subtype.val).idxOf x.1, by
        have hmem := List.mem_toFinset.mp (Finset.mem_coe.mp x.2)
        have hlt := List.idxOf_lt_length_of_mem hmem
        rw [List.length_map, p'.length_support, hp'_len] at hlt
        exact hlt⟩
      left_inv := fun i => by
        ext
        dsimp
        have hi_lt : i.1 < (p'.support.map Subtype.val).length := by
          rw [List.length_map, p'.length_support, hp'_len]; exact i.isLt
        have hnodup : (p'.support.map Subtype.val).Nodup :=
          hp'_path.support_nodup.map Subtype.val_injective
        rw [p'.getVert_eq_support_getElem (by omega : i.1 ≤ p'.length)]
        have hget : (p'.support[i.1]' (by rw [p'.length_support, hp'_len]; exact i.isLt)).1 =
            (p'.support.map Subtype.val)[i.1]' hi_lt := by simp
        rw [hget]
        exact hnodup.idxOf_getElem i.1 hi_lt
      right_inv := fun x => by
        ext
        dsimp
        have hmem : x.1 ∈ p'.support.map Subtype.val := List.mem_toFinset.mp (Finset.mem_coe.mp x.2)
        have hlt := List.idxOf_lt_length_of_mem hmem
        rw [p'.getVert_eq_support_getElem (by rw [List.length_map, p'.length_support] at hlt; omega)]
        have hget : (p'.support[(p'.support.map Subtype.val).idxOf x.1]'
            (by rw [List.length_map] at hlt; exact hlt)).1 =
            (p'.support.map Subtype.val)[(p'.support.map Subtype.val).idxOf x.1]' hlt :=
          (List.getElem_map (f := Subtype.val)).symm
        rw [hget]
        exact List.getElem_idxOf hlt
      map_rel_iff' := fun {i j} => by
        change T.Adj (p'.getVert i.1).1 (p'.getVert j.1).1 ↔ (pathGraph (r + 1)).Adj i j
        have hadj_iff : ∀ a b : Fin (r + 1), a.1 ≤ b.1 →
            (T.Adj (p'.getVert a.1).1 (p'.getVert b.1).1 ↔ a.1 + 1 = b.1) := by
          intro a b hab
          constructor
          · intro hadj
            have hadj_sub : D.T₁.Adj (p'.getVert a.1) (p'.getVert b.1) := hadj
            let q := (p'.drop a.1).take (b.1 - a.1)
            have hsub : q.IsSubwalk p' := (Walk.isSubwalk_take _ _).trans (Walk.isSubwalk_drop _ _)
            have hp'_dist : p'.length = D.T₁.dist D.root₁ a₀ :=
              hp'_len.trans (SimpleGraph.dist_comm.trans ha₀).symm
            have hdist_eq : q.length = D.T₁.dist (p'.getVert a.1) ((p'.drop a.1).getVert (b.1 - a.1)) :=
              length_eq_dist_of_subwalk hp'_dist hsub
            have hql : q.length = b.1 - a.1 := by
              dsimp [q]
              rw [Walk.take_length, Walk.drop_length]
              have := b.isLt
              omega
            have hdv : D.T₁.dist (p'.getVert a.1) ((p'.drop a.1).getVert (b.1 - a.1)) = 1 := by
              rw [Walk.drop_getVert, Nat.add_sub_of_le hab, dist_eq_one_iff_adj.mpr hadj_sub]
            omega
          · intro hsucc
            rw [← hsucc]
            exact p'.adj_getVert_succ (by omega)
        rw [pathGraph_adj]
        rcases le_total i.1 j.1 with hij | hji
        · rw [hadj_iff i j hij]
          constructor
          · exact Or.inl
          · rintro (h | h) <;> omega
        · rw [adj_comm, hadj_iff j i hji]
          constructor
          · exact Or.inr
          · rintro (h | h) <;> omega }
  refine Finset.card_pos.mpr ⟨P, ?_⟩
  rw [mem_rootedCopies_iff]
  exact ⟨hP_sub, hc₁_P, φ, by
    dsimp [φ]
    rw [Walk.getVert_zero]
    rfl⟩

private lemma rootedCopies_nonempty_implies_le_card {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) {A : Type} [Fintype A] {R : SimpleGraph A} {root : A}
    (hpos : 0 < (rootedCopies D R root).card) : Fintype.card A ≤ D.A₁.card := by
  obtain ⟨S₁, hS₁⟩ := Finset.card_pos.mp hpos
  rw [mem_rootedCopies_iff] at hS₁
  obtain ⟨hsub, _, ⟨φ, _⟩⟩ := hS₁
  have hc : Fintype.card A = S₁.card := by
    simpa using Fintype.card_congr φ.toEquiv
  exact hc ▸ Finset.card_le_card hsub

private lemma rootedCopies_eq_one_of_eq_card {V : Type} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (D : BicenterData T r) {A : Type} [Fintype A] {R : SimpleGraph A} {root : A}
    (hcard : Fintype.card A = D.A₁.card) :
    (0 < (rootedCopies D R root).card ↔ RootedIso D.T₁ D.root₁ R root) ∧
    (RootedIso D.T₁ D.root₁ R root → (rootedCopies D R root).card = 1) := by
  have hsub_eq : ∀ S₁ ∈ rootedCopies D R root, S₁ = D.A₁ := by
    intro S₁ hS₁
    rw [mem_rootedCopies_iff] at hS₁
    obtain ⟨hsub, _, ⟨φ, _⟩⟩ := hS₁
    have hc : S₁.card = Fintype.card A := by simpa using (Fintype.card_congr φ.toEquiv).symm
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  constructor
  · constructor
    · intro hpos
      obtain ⟨S₁, hS₁⟩ := Finset.card_pos.mp hpos
      have heq := hsub_eq S₁ hS₁
      subst heq
      rw [mem_rootedCopies_iff] at hS₁
      obtain ⟨_, _, ⟨φ, hφ⟩⟩ := hS₁
      let ψ : D.T₁ ≃g T.induce (D.A₁ : Set V) :=
        { toFun := fun x => ⟨x.1, Finset.mem_coe.mpr ((mem_A₁_iff D).mpr x.2)⟩
          invFun := fun x => ⟨x.1, (mem_A₁_iff D).mp (Finset.mem_coe.mp x.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {_ _} => Iff.rfl }
      exact ⟨ψ.trans φ.symm, by
        dsimp [ψ, BicenterData.root₁]
        exact φ.symm_apply_eq.mpr (Subtype.ext hφ.symm)⟩
    · rintro ⟨φ, hφ⟩
      refine Finset.card_pos.mpr ⟨D.A₁, ?_⟩
      rw [mem_rootedCopies_iff]
      refine ⟨Finset.Subset.refl _, mem_A₁_self D, ?_⟩
      let ψ : D.T₁ ≃g T.induce (D.A₁ : Set V) :=
        { toFun := fun x => ⟨x.1, Finset.mem_coe.mpr ((mem_A₁_iff D).mpr x.2)⟩
          invFun := fun x => ⟨x.1, (mem_A₁_iff D).mp (Finset.mem_coe.mp x.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {_ _} => Iff.rfl }
      exact ⟨φ.symm.trans ψ, by
        dsimp [ψ]
        have h1 : φ.symm root = D.root₁ := φ.symm_apply_eq.mpr hφ.symm
        rw [h1]
        rfl⟩
  · intro h_iso
    have hpos : 0 < (rootedCopies D R root).card := by
      obtain ⟨φ, hφ⟩ := h_iso
      refine Finset.card_pos.mpr ⟨D.A₁, ?_⟩
      rw [mem_rootedCopies_iff]
      refine ⟨Finset.Subset.refl _, mem_A₁_self D, ?_⟩
      let ψ : D.T₁ ≃g T.induce (D.A₁ : Set V) :=
        { toFun := fun x => ⟨x.1, Finset.mem_coe.mpr ((mem_A₁_iff D).mpr x.2)⟩
          invFun := fun x => ⟨x.1, (mem_A₁_iff D).mp (Finset.mem_coe.mp x.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {_ _} => Iff.rfl }
      exact ⟨φ.symm.trans ψ, by
        dsimp [ψ]
        have h1 : φ.symm root = D.root₁ := φ.symm_apply_eq.mpr hφ.symm
        rw [h1]
        rfl⟩
    have hle1 : (rootedCopies D R root).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [hsub_eq a ha, hsub_eq b hb]
    omega

private lemma rootedCopies_card_le_of_rootedIso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {r : ℕ}
    (DG : BicenterData G r) (DH : BicenterData H r)
    (hiso : RootedIso DG.T₁ DG.root₁ DH.T₁ DH.root₁)
    {A : Type} [Fintype A] (R : SimpleGraph A) (root : A) :
    (rootedCopies DG R root).card ≤ (rootedCopies DH R root).card := by
  obtain ⟨ψ, hψ⟩ := hiso
  let mapS : Finset V → Finset W := fun S₁ =>
    (Finset.univ.filter (fun y : DH.side₁ => (ψ.symm y).1 ∈ S₁)).image Subtype.val
  refine Finset.card_le_card_of_injOn mapS ?_ ?_
  · intro S₁ hS₁
    rw [Finset.mem_coe, mem_rootedCopies_iff] at hS₁ ⊢
    obtain ⟨hsub, hc₁, ⟨φ, hφ⟩⟩ := hS₁
    have hc₁_map : DH.c₁ ∈ mapS S₁ := by
      simp only [mapS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨DH.root₁, ?_, rfl⟩
      have hsym : ψ.symm DH.root₁ = DG.root₁ := ψ.symm_apply_eq.mpr hψ.symm
      rw [hsym]
      exact hc₁
    have hmem_map_side : ∀ {w : W}, w ∈ mapS S₁ → w ∈ DH.side₁ := by
      intro w hw
      simp only [mapS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨y', _, rfl⟩ := hw
      exact y'.2
    have hmem_map_inv : ∀ {w : W} (hw : w ∈ mapS S₁),
        (ψ.symm ⟨w, hmem_map_side hw⟩).1 ∈ S₁ := by
      intro w hw
      have hw0 := hw
      simp only [mapS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw0
      obtain ⟨y', hy'_in, hy'_eq⟩ := hw0
      have : (⟨w, hmem_map_side hw⟩ : DH.side₁) = y' := Subtype.ext hy'_eq.symm
      rw [this]
      exact hy'_in
    have hmem_to_map : ∀ x : (S₁ : Set V),
        (ψ ⟨x.1, (mem_A₁_iff DG).mp (hsub (Finset.mem_coe.mp x.2))⟩).1 ∈ mapS S₁ := by
      intro x
      simp only [mapS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ψ ⟨x.1, (mem_A₁_iff DG).mp (hsub (Finset.mem_coe.mp x.2))⟩,
        by rw [ψ.symm_apply_apply]; exact Finset.mem_coe.mp x.2, rfl⟩
    let ψS : G.induce (S₁ : Set V) ≃g H.induce (mapS S₁ : Set W) :=
      { toFun := fun x =>
          ⟨(ψ ⟨x.1, (mem_A₁_iff DG).mp (hsub (Finset.mem_coe.mp x.2))⟩).1,
            Finset.mem_coe.mpr (hmem_to_map x)⟩
        invFun := fun y =>
          ⟨(ψ.symm ⟨y.1, hmem_map_side (Finset.mem_coe.mp y.2)⟩).1,
            Finset.mem_coe.mpr (hmem_map_inv (Finset.mem_coe.mp y.2))⟩
        left_inv := fun x => by
          ext
          dsimp only
          exact congrArg (Subtype.val : DG.side₁ → V)
            (ψ.symm_apply_apply ⟨x.1, (mem_A₁_iff DG).mp (hsub (Finset.mem_coe.mp x.2))⟩)
        right_inv := fun y => by
          ext
          dsimp only
          exact congrArg (Subtype.val : DH.side₁ → W)
            (ψ.apply_symm_apply ⟨y.1, hmem_map_side (Finset.mem_coe.mp y.2)⟩)
        map_rel_iff' := fun {a b} => ψ.map_rel_iff }
    have hroot : (⟨(φ root).1, (mem_A₁_iff DG).mp (hsub (Finset.mem_coe.mp (φ root).2))⟩ : DG.side₁) =
        DG.root₁ := Subtype.ext hφ
    refine ⟨fun y hy => (mem_A₁_iff DH).mpr (hmem_map_side hy), hc₁_map, φ.trans ψS, ?_⟩
    exact (congrArg (fun z => (ψ z).1) hroot).trans (congrArg Subtype.val hψ)
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe, mem_rootedCopies_iff] at hS₁ hS₂
    ext x
    by_cases hx : x ∈ DG.A₁
    · let x_sub : DG.side₁ := ⟨x, (mem_A₁_iff DG).mp hx⟩
      have hm := Finset.ext_iff.mp heq (ψ x_sub).1
      simp only [mapS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      constructor <;> intro hxS
      · obtain ⟨y', hy', hy'_eq⟩ := hm.mp ⟨ψ x_sub, by simpa using hxS, rfl⟩
        have : y' = ψ x_sub := Subtype.ext hy'_eq
        rw [this, ψ.symm_apply_apply] at hy'
        exact hy'
      · obtain ⟨y', hy', hy'_eq⟩ := hm.mpr ⟨ψ x_sub, by simpa using hxS, rfl⟩
        have : y' = ψ x_sub := Subtype.ext hy'_eq
        rw [this, ψ.symm_apply_apply] at hy'
        exact hy'
    · exact ⟨fun h => False.elim (hx (hS₁.1 h)), fun h => False.elim (hx (hS₂.1 h))⟩

private lemma rootedCopies_card_eq_of_rootedIso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {r : ℕ}
    (DG : BicenterData G r) (DH : BicenterData H r)
    (hiso : RootedIso DG.T₁ DG.root₁ DH.T₁ DH.root₁)
    {A : Type} [Fintype A] (R : SimpleGraph A) (root : A) :
    (rootedCopies DG R root).card = (rootedCopies DH R root).card :=
  le_antisymm (rootedCopies_card_le_of_rootedIso DG DH hiso R root)
    (rootedCopies_card_le_of_rootedIso DH DG hiso.symm R root)

private lemma glue_bicenter_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {r : ℕ}
    (DG : BicenterData G r) (DH : BicenterData H r)
    (h1 : RootedIso DG.T₁ DG.root₁ DH.T₁ DH.root₁)
    (h2 : RootedIso DG.swap.T₁ DG.swap.root₁ DH.swap.T₁ DH.swap.root₁) :
    Nonempty (G ≃g H) := by
  obtain ⟨φ₁, hφ₁⟩ := h1
  obtain ⟨φ₂, hφ₂⟩ := h2
  let toF : V → W := fun x =>
    if hx : x ∈ DG.side₁ then (φ₁ ⟨x, hx⟩).1
    else (φ₂ ⟨x, mem_swap_side₁_of_not_mem DG hx⟩).1
  let invF : W → V := fun y =>
    if hy : y ∈ DH.side₁ then (φ₁.symm ⟨y, hy⟩).1
    else (φ₂.symm ⟨y, mem_swap_side₁_of_not_mem DH hy⟩).1
  have hleft : Function.LeftInverse invF toF := by
    intro x
    dsimp only [toF, invF]
    by_cases hx : x ∈ DG.side₁
    · rw [dif_pos hx, dif_pos (φ₁ ⟨x, hx⟩).2]
      simp
    · have hx2 : x ∈ DG.swap.side₁ := mem_swap_side₁_of_not_mem DG hx
      have hnot : (φ₂ ⟨x, hx2⟩).1 ∉ DH.side₁ := by
        intro hmem
        have hmem2 : (φ₂ ⟨x, hx2⟩).1 ∈ DH.swap.side₁ := (φ₂ ⟨x, hx2⟩).2
        change H.dist _ DH.c₁ < H.dist _ DH.c₂ at hmem
        change H.dist _ DH.c₂ < H.dist _ DH.c₁ at hmem2
        omega
      rw [dif_neg hx, dif_neg hnot]
      simp
  have hright : Function.RightInverse invF toF := by
    intro y
    dsimp only [toF, invF]
    by_cases hy : y ∈ DH.side₁
    · rw [dif_pos hy, dif_pos (φ₁.symm ⟨y, hy⟩).2]
      simp
    · have hy2 : y ∈ DH.swap.side₁ := mem_swap_side₁_of_not_mem DH hy
      have hnot : (φ₂.symm ⟨y, hy2⟩).1 ∉ DG.side₁ := by
        intro hmem
        have hmem2 : (φ₂.symm ⟨y, hy2⟩).1 ∈ DG.swap.side₁ := (φ₂.symm ⟨y, hy2⟩).2
        change G.dist _ DG.c₁ < G.dist _ DG.c₂ at hmem
        change G.dist _ DG.c₂ < G.dist _ DG.c₁ at hmem2
        omega
      rw [dif_neg hy, dif_neg hnot]
      simp
  refine ⟨⟨⟨toF, invF, hleft, hright⟩, ?_⟩⟩
  intro x y
  dsimp only [Equiv.coe_fn_mk, toF]
  by_cases hx : x ∈ DG.side₁ <;> by_cases hy : y ∈ DG.side₁
  · rw [dif_pos hx, dif_pos hy]
    exact φ₁.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
  · have hy2 : y ∈ DG.swap.side₁ := mem_swap_side₁_of_not_mem DG hy
    rw [dif_pos hx, dif_neg hy]
    constructor
    · intro hadj
      obtain ⟨hx_c, hy_c⟩ := eq_center_of_adj_across DH (φ₁ ⟨x, hx⟩).2 (φ₂ ⟨y, hy2⟩).2 hadj
      have hx1 : (⟨x, hx⟩ : DG.side₁) = DG.root₁ :=
        φ₁.injective (Subtype.ext (hx_c.trans (congrArg Subtype.val hφ₁).symm))
      have hy1 : (⟨y, hy2⟩ : DG.swap.side₁) = DG.swap.root₁ :=
        φ₂.injective (Subtype.ext (hy_c.trans (congrArg Subtype.val hφ₂).symm))
      have hx_eq : x = DG.c₁ := congrArg Subtype.val hx1
      have hy_eq : y = DG.c₂ := congrArg Subtype.val hy1
      rw [hx_eq, hy_eq]
      exact DG.hadj
    · intro hadj
      obtain ⟨hx_c, hy_c⟩ := eq_center_of_adj_across DG hx hy2 hadj
      have hx1 : (⟨x, hx⟩ : DG.side₁) = DG.root₁ := Subtype.ext hx_c
      have hy1 : (⟨y, hy2⟩ : DG.swap.side₁) = DG.swap.root₁ := Subtype.ext hy_c
      rw [hx1, hy1, hφ₁, hφ₂]
      exact DH.hadj
  · have hx2 : x ∈ DG.swap.side₁ := mem_swap_side₁_of_not_mem DG hx
    rw [dif_neg hx, dif_pos hy]
    rw [adj_comm, adj_comm (G := G)]
    constructor
    · intro hadj
      obtain ⟨hy_c, hx_c⟩ := eq_center_of_adj_across DH (φ₁ ⟨y, hy⟩).2 (φ₂ ⟨x, hx2⟩).2 hadj
      have hy1 : (⟨y, hy⟩ : DG.side₁) = DG.root₁ :=
        φ₁.injective (Subtype.ext (hy_c.trans (congrArg Subtype.val hφ₁).symm))
      have hx1 : (⟨x, hx2⟩ : DG.swap.side₁) = DG.swap.root₁ :=
        φ₂.injective (Subtype.ext (hx_c.trans (congrArg Subtype.val hφ₂).symm))
      have hy_eq : y = DG.c₁ := congrArg Subtype.val hy1
      have hx_eq : x = DG.c₂ := congrArg Subtype.val hx1
      rw [hy_eq, hx_eq]
      exact DG.hadj
    · intro hadj
      obtain ⟨hy_c, hx_c⟩ := eq_center_of_adj_across DG hy hx2 hadj
      have hy1 : (⟨y, hy⟩ : DG.side₁) = DG.root₁ := Subtype.ext hy_c
      have hx1 : (⟨x, hx2⟩ : DG.swap.side₁) = DG.swap.root₁ := Subtype.ext hx_c
      rw [hy1, hx1, hφ₁, hφ₂]
      exact DH.hadj
  · have hx2 : x ∈ DG.swap.side₁ := mem_swap_side₁_of_not_mem DG hx
    have hy2 : y ∈ DG.swap.side₁ := mem_swap_side₁_of_not_mem DG hy
    rw [dif_neg hx, dif_neg hy]
    exact φ₂.map_rel_iff (a := ⟨x, hx2⟩) (b := ⟨y, hy2⟩)

private lemma h3_max_side {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {r : ℕ}
    (hcard : Fintype.card V = Fintype.card W)
    (hkelly : ∀ (U : Type) [Fintype U] (Q : SimpleGraph U),
      Fintype.card U < Fintype.card V →
      {S : Finset V | Nonempty (G.induce (S : Set V) ≃g Q)}.ncard =
        {T : Finset W | Nonempty (H.induce (T : Set W) ≃g Q)}.ncard)
    (DG : BicenterData G r) (DH : BicenterData H r)
    (hmax1 : DG.swap.A₁.card ≤ DG.A₁.card)
    (hmax2 : DH.A₁.card ≤ DG.A₁.card)
    (hmax3 : DH.swap.A₁.card ≤ DG.A₁.card) :
    Nonempty (G ≃g H) := by
  have hlt₁ : Fintype.card (DG.side₁ ⊕ Fin (r + 1)) < Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_fin, card_side₁_eq_A₁_card]
    have h2 : r + 2 ≤ DG.swap.A₁.card := by rw [A₁_card_eq_ncard]; exact DG.hbig₂
    have hsum := card_A₁_add_swap DG
    omega
  have hG_big : r + 2 ≤ Fintype.card DG.side₁ := by
    rw [card_side₁_eq_A₁_card, A₁_card_eq_ncard]; exact DG.hbig₁
  have hQ₁ := hkelly (DG.side₁ ⊕ Fin (r + 1)) (attachPath DG.T₁ DG.root₁ r) hlt₁
  rw [ncard_attachPath_eq DG DG.ht_side₁ (exists_far_vertex DG) hG_big,
    ncard_attachPath_eq DH DG.ht_side₁ (exists_far_vertex DG) hG_big] at hQ₁
  have h_pos_G : 0 < (rootedCopies DG DG.T₁ DG.root₁).card *
      (rootedCopies DG.swap (pathGraph (r + 1)) 0).card :=
    Nat.mul_pos (Finset.card_pos.mpr ⟨DG.A₁, mem_rootedCopies_self DG⟩)
      (rootedCopies_rays_pos DG.swap)
  have h_pos_H : 0 < (rootedCopies DH DG.T₁ DG.root₁).card *
      (rootedCopies DH.swap (pathGraph (r + 1)) 0).card +
      (rootedCopies DH.swap DG.T₁ DG.root₁).card *
      (rootedCopies DH (pathGraph (r + 1)) 0).card := by omega
  have choose_side : ∀ (DH' : BicenterData H r),
      DH'.A₁.card ≤ DG.A₁.card → DH'.swap.A₁.card ≤ DG.A₁.card →
      0 < (rootedCopies DH' DG.T₁ DG.root₁).card →
      Nonempty (G ≃g H) := by
    intro DH' hleA hleB hpos_copy
    have hc_ge := rootedCopies_nonempty_implies_le_card DH' hpos_copy
    rw [card_side₁_eq_A₁_card] at hc_ge
    have hc_eq : DH'.A₁.card = DG.A₁.card := le_antisymm hleA hc_ge
    have hc_swap_eq : DG.swap.A₁.card = DH'.swap.A₁.card := by
      have s1 := card_A₁_add_swap DG
      have s2 := card_A₁_add_swap DH'
      omega
    have hiso₁ : RootedIso DG.T₁ DG.root₁ DH'.T₁ DH'.root₁ := by
      have heq_f : Fintype.card DG.side₁ = DH'.A₁.card := by
        rw [card_side₁_eq_A₁_card, hc_eq]
      exact ((rootedCopies_eq_one_of_eq_card DH' heq_f).1.mp hpos_copy).symm
    have hlt₂ : Fintype.card (DG.swap.side₁ ⊕ Fin (r + 1)) < Fintype.card V := by
      rw [Fintype.card_sum, Fintype.card_fin, card_side₁_eq_A₁_card]
      have h1 : r + 2 ≤ DG.A₁.card := by rw [A₁_card_eq_ncard]; exact DG.hbig₁
      have hsum := card_A₁_add_swap DG
      omega
    have hG₂_big : r + 2 ≤ Fintype.card DG.swap.side₁ := by
      rw [card_side₁_eq_A₁_card, A₁_card_eq_ncard]; exact DG.hbig₂
    have hH₂_big : r + 2 ≤ Fintype.card DH'.swap.side₁ := by
      rw [card_side₁_eq_A₁_card, A₁_card_eq_ncard]; exact DH'.hbig₂
    have hlt_H2 : Fintype.card (DH'.swap.side₁ ⊕ Fin (r + 1)) < Fintype.card V := by
      rw [Fintype.card_sum, Fintype.card_fin, card_side₁_eq_A₁_card]
      have h1 : r + 2 ≤ DH'.A₁.card := by rw [A₁_card_eq_ncard]; exact DH'.hbig₁
      have hsum := card_A₁_add_swap DH'
      omega
    by_cases hsymG : RootedIso DG.T₁ DG.root₁ DG.swap.T₁ DG.swap.root₁
    · by_cases hsymH : RootedIso DH'.T₁ DH'.root₁ DH'.swap.T₁ DH'.swap.root₁
      · exact glue_bicenter_iso DG DH' hiso₁ (hsymG.symm.trans (hiso₁.trans hsymH))
      · exfalso
        have hQ₂ := hkelly (DH'.swap.side₁ ⊕ Fin (r + 1))
          (attachPath DH'.swap.T₁ DH'.swap.root₁ r) hlt_H2
        rw [ncard_attachPath_eq DG DH'.swap.ht_side₁ (exists_far_vertex DH'.swap) hH₂_big,
          ncard_attachPath_eq DH' DH'.swap.ht_side₁ (exists_far_vertex DH'.swap) hH₂_big] at hQ₂
        have hpos_rhs : 0 < (rootedCopies DH'.swap DH'.swap.T₁ DH'.swap.root₁).card *
            (rootedCopies DH' (pathGraph (r + 1)) 0).card :=
          Nat.mul_pos (Finset.card_pos.mpr ⟨DH'.swap.A₁, mem_rootedCopies_self DH'.swap⟩)
            (rootedCopies_rays_pos DH')
        have hcard_H2_eq : Fintype.card DH'.swap.side₁ = DG.A₁.card := by
          have h1 := hsymG.card_eq
          rw [card_side₁_eq_A₁_card, card_side₁_eq_A₁_card] at h1
          rw [card_side₁_eq_A₁_card]
          exact hc_swap_eq.symm.trans h1.symm
        have h0_a : (rootedCopies DG DH'.swap.T₁ DH'.swap.root₁).card = 0 := by
          by_contra hne
          have hp := Nat.pos_of_ne_zero hne
          have hri := (rootedCopies_eq_one_of_eq_card DG hcard_H2_eq).1.mp hp
          exact hsymH (hiso₁.symm.trans hri)
        have hcard_H2_eq2 : Fintype.card DH'.swap.side₁ = DG.swap.A₁.card := by
          rw [card_side₁_eq_A₁_card]; exact hc_swap_eq.symm
        have h0_b : (rootedCopies DG.swap DH'.swap.T₁ DH'.swap.root₁).card = 0 := by
          by_contra hne
          have hp := Nat.pos_of_ne_zero hne
          have hri := (rootedCopies_eq_one_of_eq_card DG.swap hcard_H2_eq2).1.mp hp
          exact hsymH (hiso₁.symm.trans (hsymG.trans hri))
        rw [h0_a, h0_b] at hQ₂
        omega
    · have hnsymH : ¬ RootedIso DH'.T₁ DH'.root₁ DH'.swap.T₁ DH'.swap.root₁ := by
        intro hsymH
        have hQ₂ := hkelly (DG.swap.side₁ ⊕ Fin (r + 1))
          (attachPath DG.swap.T₁ DG.swap.root₁ r) hlt₂
        rw [ncard_attachPath_eq DG DG.swap.ht_side₁ (exists_far_vertex DG.swap) hG₂_big,
          ncard_attachPath_eq DH' DG.swap.ht_side₁ (exists_far_vertex DG.swap) hG₂_big] at hQ₂
        have hpos_lhs : 0 < (rootedCopies DG.swap DG.swap.T₁ DG.swap.root₁).card *
            (rootedCopies DG (pathGraph (r + 1)) 0).card :=
          Nat.mul_pos (Finset.card_pos.mpr ⟨DG.swap.A₁, mem_rootedCopies_self DG.swap⟩)
            (rootedCopies_rays_pos DG)
        have hcard_G2_eq1 : Fintype.card DG.swap.side₁ = DH'.A₁.card := by
          have h1 := hsymH.card_eq
          rw [card_side₁_eq_A₁_card, card_side₁_eq_A₁_card] at h1
          rw [card_side₁_eq_A₁_card]
          exact hc_swap_eq.trans h1.symm
        have h0_a : (rootedCopies DH' DG.swap.T₁ DG.swap.root₁).card = 0 := by
          by_contra hne
          have hp := Nat.pos_of_ne_zero hne
          have hri := (rootedCopies_eq_one_of_eq_card DH' hcard_G2_eq1).1.mp hp
          exact hsymG (hiso₁.trans hri)
        have hcard_G2_eq2 : Fintype.card DG.swap.side₁ = DH'.swap.A₁.card := by
          rw [card_side₁_eq_A₁_card]; exact hc_swap_eq
        have h0_b : (rootedCopies DH'.swap DG.swap.T₁ DG.swap.root₁).card = 0 := by
          by_contra hne
          have hp := Nat.pos_of_ne_zero hne
          have hri := (rootedCopies_eq_one_of_eq_card DH'.swap hcard_G2_eq2).1.mp hp
          exact hsymG (hiso₁.trans (hsymH.trans hri))
        rw [h0_a, h0_b] at hQ₂
        omega
      have hQ₁' := hkelly (DG.side₁ ⊕ Fin (r + 1)) (attachPath DG.T₁ DG.root₁ r) hlt₁
      rw [ncard_attachPath_eq DG DG.ht_side₁ (exists_far_vertex DG) hG_big,
        ncard_attachPath_eq DH' DG.ht_side₁ (exists_far_vertex DG) hG_big] at hQ₁'
      have hc_G1 : (rootedCopies DG DG.T₁ DG.root₁).card = 1 :=
        (rootedCopies_eq_one_of_eq_card DG (card_side₁_eq_A₁_card DG)).2 (RootedIso.refl _ _)
      have hc_H1 : (rootedCopies DH' DG.T₁ DG.root₁).card = 1 :=
        (rootedCopies_eq_one_of_eq_card DH' (by rw [card_side₁_eq_A₁_card, hc_eq])).2 hiso₁.symm
      have h0_G2 : (rootedCopies DG.swap DG.T₁ DG.root₁).card = 0 := by
        by_contra hne
        have hp := Nat.pos_of_ne_zero hne
        have hle := rootedCopies_nonempty_implies_le_card DG.swap hp
        rw [card_side₁_eq_A₁_card] at hle
        have hsame : DG.swap.A₁.card = DG.A₁.card := le_antisymm hmax1 hle
        have hri := (rootedCopies_eq_one_of_eq_card DG.swap
          (by rw [card_side₁_eq_A₁_card, hsame])).1.mp hp
        exact hsymG hri.symm
      have h0_H2 : (rootedCopies DH'.swap DG.T₁ DG.root₁).card = 0 := by
        by_contra hne
        have hp := Nat.pos_of_ne_zero hne
        have hle := rootedCopies_nonempty_implies_le_card DH'.swap hp
        rw [card_side₁_eq_A₁_card] at hle
        have hsame : DH'.swap.A₁.card = DH'.A₁.card := le_antisymm (hc_eq.symm ▸ hleB) (hc_eq ▸ hle)
        have hri := (rootedCopies_eq_one_of_eq_card DH'.swap
          (by rw [card_side₁_eq_A₁_card, hsame, hc_eq])).1.mp hp
        exact hnsymH (hiso₁.symm.trans hri.symm)
      rw [hc_G1, hc_H1, h0_G2, h0_H2] at hQ₁'
      have hrays₂ : (rootedCopies DG.swap (pathGraph (r + 1)) 0).card =
          (rootedCopies DH'.swap (pathGraph (r + 1)) 0).card := by omega
      have hQ₂ := hkelly (DG.swap.side₁ ⊕ Fin (r + 1))
        (attachPath DG.swap.T₁ DG.swap.root₁ r) hlt₂
      rw [ncard_attachPath_eq DG DG.swap.ht_side₁ (exists_far_vertex DG.swap) hG₂_big,
        ncard_attachPath_eq DH' DG.swap.ht_side₁ (exists_far_vertex DG.swap) hG₂_big] at hQ₂
      have heq_cross : (rootedCopies DG DG.swap.T₁ DG.swap.root₁).card =
          (rootedCopies DH' DG.swap.T₁ DG.swap.root₁).card :=
        rootedCopies_card_eq_of_rootedIso DG DH' hiso₁ DG.swap.T₁ DG.swap.root₁
      have heq_rays₁ : (rootedCopies DG (pathGraph (r + 1)) 0).card =
          (rootedCopies DH' (pathGraph (r + 1)) 0).card :=
        rootedCopies_card_eq_of_rootedIso DG DH' hiso₁ (pathGraph (r + 1)) 0
      have hc_G2 : (rootedCopies DG.swap DG.swap.T₁ DG.swap.root₁).card = 1 :=
        (rootedCopies_eq_one_of_eq_card DG.swap (card_side₁_eq_A₁_card DG.swap)).2 (RootedIso.refl _ _)
      rw [heq_cross, hrays₂, ← heq_rays₁, hc_G2, one_mul] at hQ₂
      have hc_H2 : (rootedCopies DH'.swap DG.swap.T₁ DG.swap.root₁).card = 1 := by
        have hpos_r1 := rootedCopies_rays_pos DG
        have hmul_eq : (rootedCopies DH'.swap DG.swap.T₁ DG.swap.root₁).card *
            (rootedCopies DG (pathGraph (r + 1)) 0).card =
            1 * (rootedCopies DG (pathGraph (r + 1)) 0).card := by omega
        exact Nat.eq_of_mul_eq_mul_right hpos_r1 hmul_eq
      have hiso₂ : RootedIso DG.swap.T₁ DG.swap.root₁ DH'.swap.T₁ DH'.swap.root₁ :=
        ((rootedCopies_eq_one_of_eq_card DH'.swap (by rw [card_side₁_eq_A₁_card, hc_swap_eq])).1.mp
          (hc_H2 ▸ Nat.zero_lt_one)).symm
      exact glue_bicenter_iso DG DH' hiso₁ hiso₂
  rcases Nat.eq_zero_or_pos (rootedCopies DH DG.T₁ DG.root₁).card with h0 | hpos
  · have hpos_swap : 0 < (rootedCopies DH.swap DG.T₁ DG.root₁).card := by
      rw [h0, zero_mul, zero_add] at hQ₁
      by_contra h0s
      have h0s' : (rootedCopies DH.swap DG.T₁ DG.root₁).card = 0 := by omega
      rw [h0s', zero_mul] at hQ₁
      omega
    exact choose_side DH.swap hmax3 hmax2 hpos_swap
  · exact choose_side DH hmax2 hmax3 hpos

end Tree3485H3

theorem result :
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1_H4_R1.H3 := by
  intro V W _ _ G H hTG hTH hcard r hr hGd hHd hkelly
    c₁ c₂ hc_adj hc_ne hc_le1 hc_le2 hc_t1 hc_t2 hc_dist hc_big1 hc_big2
    d₁ d₂ hd_adj hd_ne hd_le1 hd_le2 hd_t1 hd_t2 hd_dist hd_big1 hd_big2
  let DG : BicenterData G r :=
    ⟨c₁, c₂, hr, hTG, hGd, hc_adj, hc_ne, hc_le1, hc_le2, hc_t1, hc_t2, hc_dist, hc_big1, hc_big2⟩
  let DH : BicenterData H r :=
    ⟨d₁, d₂, hr, hTH, hHd, hd_adj, hd_ne, hd_le1, hd_le2, hd_t1, hd_t2, hd_dist, hd_big1, hd_big2⟩
  let DG' : BicenterData G r := if DG.swap.A₁.card ≤ DG.A₁.card then DG else DG.swap
  let DH' : BicenterData H r := if DH.swap.A₁.card ≤ DH.A₁.card then DH else DH.swap
  have hDG' : DG'.swap.A₁.card ≤ DG'.A₁.card := by
    dsimp only [DG']
    split_ifs with h
    · exact h
    · exact Nat.le_of_not_ge h
  have hDH' : DH'.swap.A₁.card ≤ DH'.A₁.card := by
    dsimp only [DH']
    split_ifs with h
    · exact h
    · exact Nat.le_of_not_ge h
  by_cases hGH : DH'.A₁.card ≤ DG'.A₁.card
  · exact h3_max_side hcard hkelly DG' DH' hDG' hGH (hDH'.trans hGH)
  · have hHG : DG'.A₁.card ≤ DH'.A₁.card := Nat.le_of_not_ge hGH
    have hkelly_symm : ∀ (U : Type) [Fintype U] (Q : SimpleGraph U),
        Fintype.card U < Fintype.card W →
        {S : Finset W | Nonempty (H.induce (S : Set W) ≃g Q)}.ncard =
          {T : Finset V | Nonempty (G.induce (T : Set V) ≃g Q)}.ncard :=
      fun U _ Q hU => (hkelly U Q (hcard ▸ hU)).symm
    obtain ⟨φ⟩ := h3_max_side hcard.symm hkelly_symm DH' DG' hDH' hHG (hDG'.trans hHG)
    exact ⟨φ.symm⟩

end KellyStep8

namespace OMA
namespace TreeArms
open SimpleGraph
open Classical
variable {V : Type*} {G : SimpleGraph V} {c : V} {n : Nat}

private lemma isTree_path_eq {U : Type} (T : SimpleGraph U) (hT : T.IsTree)
    {x y : U} {p q : T.Walk x y} (hp : p.IsPath) (hq : q.IsPath) :
    p = q :=
  congrArg Subtype.val ((hT.isAcyclic.subsingleton_path x y).elim ⟨p, hp⟩ ⟨q, hq⟩)

private lemma start_notMem_tail_support_of_isPath {U : Type} {T : SimpleGraph U} {a b : U}
    {w : T.Walk a b} (hw : w.IsPath) : a ∉ w.support.tail := by
  cases w <;> simp_all [Walk.isPath_def]

private lemma existsUnique_root_of_component {U : Type} [Fintype U]
    (T : SimpleGraph U) (hT : T.IsTree) (c : U)
    (C : (T.induce {c}ᶜ).ConnectedComponent) :
    ∃! u : ({c}ᶜ : Set U), u ∈ C.supp ∧ T.Adj c u.1 := by
  obtain ⟨z, hz⟩ := C.nonempty_supp
  have hzc : z.1 ≠ c := z.2
  obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist c z.1
  have hnp : ¬ p.Nil := Walk.not_nil_of_ne hzc.symm
  let uVal : U := p.snd
  have hadj : T.Adj c uVal := p.adj_snd hnp
  have huc : uVal ∈ ({c}ᶜ : Set U) := Set.mem_compl_singleton_iff.mpr hadj.ne.symm
  let u : ({c}ᶜ : Set U) := ⟨uVal, huc⟩
  have hsupp_tail : ∀ x ∈ p.tail.support, x ∈ ({c}ᶜ : Set U) := by
    intro x hx
    rw [Walk.support_tail_of_not_nil p hnp] at hx
    exact Set.mem_compl_singleton_iff.mpr fun hxc =>
      start_notMem_tail_support_of_isPath hp (hxc ▸ hx)
  let p' : (T.induce {c}ᶜ).Walk u z :=
    (p.tail.induce ({c}ᶜ : Set U) hsupp_tail).copy rfl (Subtype.ext rfl)
  have hreach : (T.induce {c}ᶜ).Reachable u z := ⟨p'⟩
  have hu_mem : u ∈ C.supp := by
    rw [ConnectedComponent.mem_supp_iff] at hz ⊢
    exact (ConnectedComponent.sound hreach).trans hz
  refine ⟨u, ⟨hu_mem, hadj⟩, fun u' ⟨hu'_mem, hadj'⟩ => ?_⟩
  by_contra hne
  have hne_val : uVal ≠ u'.1 := fun h => hne (Subtype.ext h).symm
  obtain ⟨q⟩ := C.reachable_of_mem_supp hu_mem hu'_mem
  let q_path := q.toPath
  let g : T.induce {c}ᶜ →g T := (SimpleGraph.Embedding.induce ({c}ᶜ : Set U)).toHom
  have hqG : (q_path.val.map g).IsPath := q_path.isPath.map Subtype.val_injective
  have hc_not_q : c ∉ (q_path.val.map g).support := by
    rw [Walk.support_map, List.mem_map]
    rintro ⟨x, _, hxc⟩
    exact x.2 hxc
  let two_step : T.Walk uVal u'.1 := Walk.cons hadj.symm (Walk.cons hadj' Walk.nil)
  have htwo_path : two_step.IsPath := by
    simp [two_step, Walk.cons_isPath_iff, hne_val, hadj.ne.symm, hadj'.ne]
  have heq := isTree_path_eq T hT hqG htwo_path
  have hc_in : c ∈ two_step.support := by simp [two_step]
  rw [← heq] at hc_in
  exact hc_not_q hc_in


private lemma Arm.first (a : Arm G c (n+1)) (i : Fin (n+1)) :
    G.Adj c (a.vertex i) ↔ i.val=0 := by
  rw [G.adj_comm,(a.external i c (fun ⟨j,e⟩ => a.away j e))]
  simp

private lemma Arm.nextexists {V : Type} [Fintype V] {G : SimpleGraph V} {c : V}
    (conn : G.Connected) (branch : ∃ x,3 ≤ (G.neighborSet x).ncard) (a : Arm G c (n+1))
    (low : (G.neighborSet c).ncard ≤ 2) : ∃ z, z≠a.vertex 0 ∧ G.Adj c z := by
  classical
  by_contra h
  have no {z} (adj : G.Adj c z) : z=a.vertex 0 := Classical.byContradiction (fun neq => h ⟨z,neq,adj⟩)
  let S (x : V) : Prop := x=c ∨ x∈Set.range a.vertex
  have close {x y} (xs : S x) (xy : G.Adj x y) : S y := by
    rcases xs with rfl|⟨i,rfl⟩
    · exact Or.inr ⟨0,(no xy).symm⟩
    · by_cases mem : y∈Set.range a.vertex
      · exact Or.inr mem
      · exact Or.inl ((a.external _ _ mem).mp xy).2
  have extend {u v} (p : G.Walk u v) (hu : S u) : S v := by
    induction p with
    | nil => exact hu
    | cons ad _ ih => exact ih (close hu ad)
  obtain ⟨x,hi⟩ := branch
  rcases extend (conn c x).some (Or.inl rfl) with rfl|⟨i,rfl⟩
  · omega
  · have := a.degree_bound i;omega

private lemma Arm.extend {V : Type} [Fintype V] {G : SimpleGraph V} {c : V} (conn : G.Connected)
    (branch : ∃ x,3 ≤ (G.neighborSet x).ncard) (a : Arm G c (n+1)) (low : (G.neighborSet c).ncard ≤ 2) :
    ∃ z, G.Adj c z ∧ ∃ b : Arm G z (n+2), b.vertex 0=c ∧ ∀ i,b.vertex i.succ=a.vertex i := by
  classical
  obtain ⟨z,ne,adj⟩ := a.nextexists conn branch low
  have one := (a.first 0).mpr rfl
  have all (y) (h : G.Adj c y) : y=a.vertex 0 ∨ y=z := by
    by_contra! bad
    have t := (Set.two_lt_ncard_iff (Set.toFinite (G.neighborSet c))).mpr
      ⟨a.vertex 0,z,y,one,adj,h,ne.symm,bad.1.symm,bad.2.symm⟩
    omega
  have out : z ∉ Set.range a.vertex := by
    rintro ⟨i,e⟩
    have i0 : i=0 := Fin.ext ((a.first i).mp (e ▸ adj))
    exact ne (e.symm.trans (congrArg a.vertex i0))
  let vs : Fin (n+2) → V := Fin.cases c a.vertex
  have inj : Function.Injective vs := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · exact fun e => (a.away j e.symm).elim
    · exact fun e => (a.away i e).elim
    · exact fun e => congrArg Fin.succ (a.vertex.injective e)
  refine ⟨z,adj,⟨⟨vs,inj⟩,?_,?_,?_⟩,rfl,fun _ => rfl⟩
  · exact Fin.cases adj.ne (fun i e => out ⟨i,e⟩)
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [vs]
    · change G.Adj c (a.vertex j) ↔ _
      rw [a.first];simp
    · change G.Adj (a.vertex i) c ↔ _
      rw [G.adj_comm,a.first];simp
    · change G.Adj (a.vertex i) (a.vertex j) ↔ _
      rw [a.internal];simp
  · intro i x outside
    have cx : x≠c := fun e => outside ⟨0,e.symm⟩
    have ax : x∉Set.range a.vertex := fun ⟨j,e⟩ => outside ⟨j.succ,e⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · change G.Adj c x ↔ 0=0 ∧ x=z
      constructor
      · intro h
        exact ⟨rfl,(all x h).resolve_left (fun e => ax ⟨0,e.symm⟩)⟩
      · rintro ⟨_,rfl⟩;exact adj
    · change G.Adj (a.vertex i) x ↔ i.val+1=0 ∧ x=z
      rw [a.external _ _ ax]
      simp [cx]

private lemma line_dist {V : Type} {G : SimpleGraph V} (tree : G.IsTree) (f : Fin (n+1) → V)
    (inj : Function.Injective f) (step : ∀ i : Fin n,G.Adj (f i.castSucc) (f i.succ)) :
    G.dist (f 0) (f (Fin.last n)) = n := by
  let l := List.ofFn f
  have size : l.length=n+1 := List.length_ofFn
  have non : l ≠ [] := by intro emp;rw [emp] at size;simp at size
  have chain : l.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have lt : i < n := by omega
    dsimp only [l]
    simp only [List.getElem_ofFn]
    exact step ⟨i,lt⟩
  let w := Walk.ofSupport l non chain
  have path : w.IsPath := by
    rw [Walk.isPath_def,Walk.support_ofSupport]
    exact List.nodup_ofFn.mpr inj
  have len := isTree_dist_eq_length_of_isPath G tree w path
  have shape := w.length_support
  rw [Walk.support_ofSupport] at shape
  have zero : l.head non = f 0 := by simp [l,List.head_eq_getElem_zero]
  have last : l.getLast non = f (Fin.last n) := List.getLast_ofFn_succ f
  have e : G.dist (l.head non) (l.getLast non) = n := by omega
  rwa [zero,last] at e

private lemma Arm.tip_dist {V : Type} {G : SimpleGraph V} {c : V} (tree : G.IsTree)
    (a : Arm G c (n+1)) : G.dist c (a.vertex (Fin.last n)) = n+1 := by
  let f : Fin (n+2) → V := Fin.cases c a.vertex
  have inj : Function.Injective f := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · exact fun h => (a.away j h.symm).elim
    · exact fun h => (a.away i h).elim
    · exact fun h => congrArg Fin.succ (a.vertex.injective h)
  have adj (i : Fin (n+1)) : G.Adj (f i.castSucc) (f i.succ) := by
    refine Fin.cases ((a.first 0).mpr rfl) (fun j => ?_) i
    exact (a.internal j.castSucc j.succ).mpr (Or.inl rfl)
  exact line_dist tree f inj adj

private def Arm.keep {V : Type} {G : SimpleGraph V} {c x : V} (a : Arm G c n)
    (xc : x≠c) (outside : x∉Set.range a.vertex) : Arm (G.induce {x}ᶜ) (⟨c,xc.symm⟩ : ({x}ᶜ : Set V)) n where
  vertex := ⟨fun i => ⟨a.vertex i,fun e => outside ⟨i,e⟩⟩,
    fun _ _ e => a.vertex.injective (congrArg Subtype.val e)⟩
  away i := fun e => a.away i (congrArg Subtype.val e)
  internal := a.internal
  external i y hy := by
    have yy : y.val∉Set.range a.vertex := fun ⟨j,e⟩ => hy ⟨j,Subtype.ext e⟩
    change G.Adj (a.vertex i) y.val ↔ _
    rw [a.external _ _ yy]
    simp [Subtype.ext_iff]

private lemma Arm.low_tip {V : Type} [Fintype V] {G : SimpleGraph V} {c : V} (a : Arm G c (n+1))
    (i : Fin (n+1)) (leaf : (G.neighborSet (a.vertex i)).ncard = 1) : i = Fin.last n := by
  by_contra ne
  have lt : i.val < n := by contrapose! ne; apply Fin.ext; simp;omega
  let j : Fin (n+1) := ⟨i.val+1,by omega⟩
  have next := (a.internal i j).mpr (Or.inl rfl)
  have unique := (Set.ncard_le_one (Set.toFinite (G.neighborSet (a.vertex i)))).mp leaf.le
  by_cases z : i.val=0
  · have left := ((a.first i).mpr z).symm
    exact a.away j (unique _ next _ left)
  · let k : Fin (n+1) := ⟨i.val-1,by omega⟩
    have prev := (a.internal i k).mpr (Or.inr (by dsimp [k];omega))
    have h := congrArg Fin.val (a.vertex.injective (unique _ next _ prev))
    dsimp [j,k] at h;omega

private lemma Arm.leaf {V : Type} [Fintype V] {G : SimpleGraph V} {c : V} (a : Arm G c (n+1)) :
    G.degree (a.vertex (Fin.last n))=1 := by
  cases n with
  | zero =>
    apply degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨c,((a.first _).mpr rfl).symm,?_⟩
    intro y adj
    by_cases inside : y∈Set.range a.vertex
    · obtain ⟨i,rfl⟩ := inside
      exact (adj.ne (congrArg a.vertex (Fin.ext (by simp)))).elim
    · exact ((a.external _ _ inside).mp adj).2
  | succ n => exact a.tip_deg

private lemma Arm.branch_out {V : Type} [Fintype V] {G : SimpleGraph V} {c u : V} (a : Arm G c n)
    (hi : 3 ≤ G.degree u) : u ∉ Set.range a.vertex := by
  rintro ⟨i,e⟩
  have b := a.degree_bound i;rw [ncard_neighborSet_eq_degree,e] at b;omega

private lemma arm_alternatives {V : Type} [Fintype V] {G : SimpleGraph V} (tr : G.IsTree)
    {c d : V} {k l : Nat} (A : Arm G c (k+1)) (B : Arm G d (l+1))
    (ha : 3≤G.degree c) (hb : 3≤G.degree d) :
    (A.vertex (Fin.last k) = B.vertex (Fin.last l) ∧ k=l) ∨
      G.dist (B.vertex (Fin.last l)) (A.vertex (Fin.last k)) = k+1+(l+1)+G.dist c d := by
  let x := A.vertex (Fin.last k)
  let y := B.vertex (Fin.last l)
  have ar : G.dist x c=k+1 := G.dist_comm.trans (A.tip_dist tr)
  have br : G.dist y d=l+1 := G.dist_comm.trans (B.tip_dist tr)
  have h := A.dist_outside tr.connected (Set.mem_range_self _) (A.branch_out hb) (x:=x)
  have eqcd : G.dist d c = G.dist c d := G.dist_comm
  by_cases eq : x=y
  · have b := B.dist_outside tr.connected (Set.mem_range_self _) (B.branch_out ha) (x:=y)
    rw [← eq] at b br
    exact Or.inl ⟨eq,by omega⟩
  · have outside : x∉Set.range B.vertex := by
      rintro ⟨i,e⟩
      have leaf : G.degree x=1 := A.leaf
      rw [←e,←ncard_neighborSet_eq_degree] at leaf
      exact eq (e.symm.trans (congrArg B.vertex (B.low_tip i leaf)))
    have split := B.dist_outside tr.connected (Set.mem_range_self _) outside (x:=y)
    rw [G.dist_comm (u:=d) (v:=x)] at split
    change _ ∨ G.dist y x = _
    exact Or.inr (by omega)

private theorem large_anchored {V : Type} [Fintype V] {G : SimpleGraph V} (conn : G.Connected)
    (branch : ∃ x,3 ≤ (G.neighborSet x).ncard) {k : Nat} (pos : 1 ≤ k)
    (arm : ∃ c,Nonempty (Arm G c k)) :
    ∃ l, k ≤ l ∧ ∃ c, 3 ≤ G.degree c ∧ Nonempty (Arm G c l) := by
  classical
  let nums := (Finset.range (Fintype.card V+1)).filter (fun t => ∃ c,Nonempty (Arm G c t))
  have mem {t} (ht : ∃ c, Nonempty (Arm G c t)) : t∈nums := by
    obtain ⟨c,⟨a⟩⟩ := ht
    have bd := Fintype.card_le_of_injective a.vertex a.vertex.injective
    simp only [Fintype.card_fin] at bd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),c,⟨a⟩⟩
  let ne : nums.Nonempty := ⟨k,mem arm⟩
  let L := nums.max' ne
  have maximal : ∀ t, (∃ c, Nonempty (Arm G c t)) → t ≤ L := fun _ ht => Finset.le_max' _ _ (mem ht)
  have mk := maximal k arm
  obtain ⟨c,⟨a⟩⟩ := (Finset.mem_filter.mp (nums.max'_mem ne)).2
  refine ⟨L,mk,c,?_,⟨a⟩⟩
  by_contra! low
  have low' : (G.neighborSet c).ncard ≤ 2 := by rw [ncard_neighborSet_eq_degree];omega
  obtain ⟨t,e⟩ : ∃ t,L=t+1 := ⟨L-1,by omega⟩
  have ax : Nonempty (Arm G c (t+1)) := e ▸ ⟨a⟩
  obtain ⟨a'⟩ := ax
  obtain ⟨z,_,b,_,_⟩ := a'.extend conn branch low'
  have := maximal (t+2) ⟨z,⟨b⟩⟩
  omega

private lemma dist_bound {V : Type} [Fintype V] {G : SimpleGraph V} (conn : G.Connected)
    (x y : V) : G.dist x y ≤ G.diam := by
  have : Nonempty V := ⟨x⟩
  exact SimpleGraph.dist_le_diam (connected_iff_ediam_ne_top.mp conn)

private lemma Arm.radius_bound {V : Type} {G : SimpleGraph V} {c : V} (conn : G.Connected)
    (a : Arm G c (n+1)) (i) : G.dist c (a.vertex i) ≤ n+1 := by
  have b := a.internalNear 0 i
  have ad := G.dist_eq_one_iff_adj.mpr ((a.first 0).mpr rfl)
  have t := (conn c (a.vertex 0)).dist_triangle_left (a.vertex i)
  omega

private lemma shorten_diameter {V : Type} [Fintype V] {G : SimpleGraph V} {c : V}
    (tree : G.IsTree) (a : Arm G c (n+2)) (r : Nat) (big : r+1 ≤ n+2) (diam : G.diam = 2*r+1) :
    (G.induce {a.vertex (Fin.last (n+1))}ᶜ).diam ≤ 2*r := by
  classical
  let v := a.vertex (Fin.last (n+1))
  let K := G.induce {v}ᶜ
  let d : ({v}ᶜ : Set V) := ⟨c,(a.away _).symm⟩
  let b := a.shorten
  have kt := induce_compl_singleton_isTree_of_deg_one G tree a.tip_deg
  have dist := induce_compl_singleton_dist_eq G tree kt
  have long : G.dist v c = n+2 := G.dist_comm.trans (a.tip_dist tree)
  have len := dist_bound tree.connected v c
  have out (x : ({v}ᶜ : Set V)) (hx : x∉Set.range b.vertex) : K.dist d x + (n+2) ≤ 2*r+1 := by
    have notA : x.val ∉ Set.range a.vertex := by
      rintro ⟨j,e⟩
      refine Fin.lastCases (motive := fun j => a.vertex j=x.val → False) ?_ ?_ j e
      · intro e;exact x.property e.symm
      · intro i e;exact hx ⟨i,Subtype.ext e⟩
    have bound := dist_bound tree.connected v x.val
    have split := a.dist_outside tree.connected (Set.mem_range_self _) notA (x:=v)
    change (G.induce {v}ᶜ).dist d x + (n+2) ≤ 2*r+1
    rw [dist]
    change G.dist c x.val + (n+2) ≤ 2*r+1
    omega
  have : Nonempty ({v}ᶜ : Set V) := ⟨d⟩
  obtain ⟨x,y,ed⟩ := K.exists_dist_eq_diam
  have tri := (kt.connected x d).dist_triangle_left y
  rw [K.dist_comm (u:=x) (v:=d)] at tri
  change K.dist x y ≤ K.dist d x + K.dist d y at tri
  change K.diam ≤ 2*r
  by_cases hx : x∈Set.range b.vertex <;> by_cases hy : y∈Set.range b.vertex
  · obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    have inside := b.internalNear i j
    change K.dist _ _ < n+1 at inside
    omega
  · obtain ⟨i,rfl⟩ := hx
    have l := b.radius_bound kt.connected i
    change K.dist d _ ≤ n+1 at l
    have := out y hy
    omega
  · obtain ⟨j,rfl⟩ := hy
    have l := b.radius_bound kt.connected j
    change K.dist d _ ≤ n+1 at l
    have := out x hx
    omega
  · have := out x hx;have := out y hy;omega

private lemma root_high_shorten {V : Type} [Fintype V] {G : SimpleGraph V} {c : V}
    (a : Arm G c (n+2)) (high : 3 ≤ G.degree c) :
    3 ≤ (G.induce {a.vertex (Fin.last (n+1))}ᶜ).degree ⟨c,(a.away _).symm⟩ := by
  have no : ¬G.Adj c (a.vertex (Fin.last (n+1))) := by
    rw [a.first];simp
  exact high.trans (degree_induce_compl_singleton_of_not_adj G (a.away _).symm no).ge

private lemma no_longer {V : Type} [Fintype V] {G : SimpleGraph V} (tr : G.IsTree)
    {c d : V} {k l r : Nat} (a : Arm G c (k+1)) (b : Arm G d (l+1))
    (ac : 3≤G.degree c) (bc : 3≤G.degree d) (big : r ≤ k+1) (D : G.diam ≤ 2*r) : l≤k := by
  rcases arm_alternatives tr a b ac bc with ⟨_,h⟩|dist
  · omega
  · have d := dist_bound tr.connected (b.vertex (Fin.last l)) (a.vertex (Fin.last k))
    omega

private theorem can_match {V : Type} [Fintype V] {G : SimpleGraph V} (tr : G.IsTree)
    {c d : V} {k r : Nat} (a : Arm G c (k+1)) (b : Arm G d (k+1))
    (ac : 3≤G.degree c) (bc : 3≤G.degree d) (big : r ≤ k+1) (D : G.diam ≤ 2*r) :
    ∃ f : G ≃g G, f (a.vertex (Fin.last k)) = b.vertex (Fin.last k) := by
  rcases arm_alternatives tr a b ac bc with ⟨e,_⟩|dist
  · exact ⟨SimpleGraph.Iso.refl,e⟩
  · have bound := dist_bound tr.connected (b.vertex (Fin.last k)) (a.vertex (Fin.last k))
    have z : G.dist c d=0 := by omega
    obtain rfl := tr.connected.dist_eq_zero_iff.mp z
    obtain ⟨f,_,eq⟩ := swap_or_same a b
    exact ⟨f,eq _⟩

private noncomputable def highCount {V : Type} [Fintype V] (G : SimpleGraph V) (d : Nat) : Nat :=
  ∑ x : V, if d ≤ G.degree x then 1 else 0

private noncomputable def Ncount {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) (d : Nat) : Nat :=
  ∑ x : V, if G.Adj x v ∧ G.degree x=d then 1 else 0

private lemma threshold_deletion {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) (d : Nat) :
    highCount G d = highCount (G.induce {v}ᶜ) d + Ncount G v d + (if d ≤ G.degree v then 1 else 0) := by
  classical
  let U := ({v}ᶜ : Set V)
  let p (x : V) : Nat := if d ≤ G.degree x then 1 else 0
  let q (x : V) : Nat := if G.Adj x v ∧ G.degree x=d then 1 else 0
  let h (x : U) : Nat := if d ≤ (G.induce {v}ᶜ).degree x then 1 else 0
  have dj (x : U) : p x.val = h x + q x.val := by
    dsimp only [p,h,q]
    by_cases ad : G.Adj x.val v
    · have drop := degree_induce_compl_singleton_of_adj G x.property ad
      change (G.induce {v}ᶜ).degree x + 1 = G.degree x.val at drop
      simp only [ad,true_and]
      split <;> split <;> split <;> omega
    · rw [degree_induce_compl_singleton_of_not_adj G x.property ad]
      simp [ad]
  have split (F : V → Nat) : (∑ x : V, F x) = (∑ x : U, F x.val) + F v := by
    let e : U ≃ {x : V // x ∈ (Finset.univ.erase v)} :=
      Equiv.subtypeEquivRight (fun x => by simp [U])
    have s := e.sum_comp (fun x => F x.val)
    have sub : (∑ x : U, F x.val) = ∑ x ∈ Finset.univ.erase v, F x := by
      rw [←Finset.sum_attach (Finset.univ.erase v) F]
      exact s
    rw [sub,Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  have fs := split p
  have qs := split q
  have eq : (∑ x : U,p x.val) = (∑ x : U,h x) + ∑ x : U, q x.val := by
    simp only [←Finset.sum_add_distrib, dj]
  rw [eq] at fs
  have zv : q v = 0 := by simp [q]
  rw [zv,Nat.add_zero] at qs
  change (∑ x : V,p x) = (∑ x : U,h x) + (∑ x : V,q x) + p v
  omega

private lemma neighbor_histogram {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (σ : V ≃ W) (degrees : ∀ v, G.degree v = H.degree (σ v))
    (v : V) (f : G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ) (d : Nat) :
    Ncount G v d = Ncount H (σ v) d := by
  classical
  have global : highCount G d = highCount H d := by
    unfold highCount
    rw [← σ.sum_comp (fun w => if d ≤ H.degree w then 1 else 0)]
    simp only [degrees]
  have local' : highCount (G.induce {v}ᶜ) d = highCount (H.induce {σ v}ᶜ) d := by
    unfold highCount
    calc
      _ = ∑ x : ({v}ᶜ : Set V), (if d ≤ (H.induce {σ v}ᶜ).degree (f x) then 1 else 0) := by
        apply Finset.sum_congr (Finset.ext (by simp))
        intro x _
        simp only [f.degree_eq]
        congr!
      _ = _ := f.toEquiv.sum_comp (fun w => (if d ≤ (H.induce {σ v}ᶜ).degree w then 1 else 0 : Nat))
  have left := threshold_deletion G v d
  have right := threshold_deletion H (σ v) d
  rw [degrees] at left
  omega

private lemma Npos {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) (d : Nat) :
    0 < Ncount G v d ↔ ∃ x, G.Adj x v ∧ G.degree x=d := by
  classical
  simp [Ncount,Finset.Nonempty]

private structure Island {V : Type*} (G : SimpleGraph V) (n : Nat) where
  v : Fin n ↪ V
  inside : ∀ i j, G.Adj (v i) (v j) ↔ i.val+1=j.val ∨ j.val+1=i.val
  closed : ∀ i x, G.Adj (v i) x → x ∈ Set.range v

private def Island.map {W : Type*} {H : SimpleGraph W} (p : Island G n) (f : G ≃g H) :
    Island H n where
  v := p.v.trans f.toEquiv.toEmbedding
  inside _ _ := f.map_adj_iff.trans (p.inside _ _)
  closed i x h := by
    have hx : G.Adj (p.v i) (f.symm x) := f.map_adj_iff.mp (by simpa using h)
    obtain ⟨j,e⟩ := p.closed i _ hx
    exact ⟨j,by simp [e]⟩

private def Arm.cut (a : Arm G c (n+3)) :
    Island (G.induce {a.vertex (⟨1,by omega⟩ : Fin (n+3))}ᶜ) (n+1) := by
  let step : Fin (n+3) := ⟨1,by omega⟩
  let tail (i : Fin (n+1)) : Fin (n+3) := ⟨i.val+2,by omega⟩
  let em : Fin (n+1) ↪ ({a.vertex step}ᶜ : Set V) :=
    ⟨fun i => ⟨a.vertex (tail i),fun h => by have e := congrArg Fin.val (a.vertex.injective h); dsimp [tail,step] at e; simp only [Nat.mod_eq_of_lt (show 1 < n+3 by omega)] at e;omega⟩,
      fun i j h => Fin.ext (by have e := congrArg Fin.val (a.vertex.injective (congrArg Subtype.val h));dsimp [tail] at e;omega)⟩
  refine ⟨em,?_,?_⟩
  · intro i j
    change G.Adj (a.vertex (tail i)) (a.vertex (tail j)) ↔ _
    rw [a.internal]
    dsimp [tail]
    omega
  · intro i x edge
    change G.Adj (a.vertex (tail i)) x.val at edge
    by_cases inside : x.val∈Set.range a.vertex
    · obtain ⟨j,e⟩ := inside
      rw [←e] at edge
      have h := (a.internal _ _).mp edge
      have ne : j.val≠1 := by
        intro j1
        have eq : j=step := Fin.ext j1
        exact x.property (e.symm.trans (congrArg a.vertex eq))
      dsimp [tail] at h
      let t : Fin (n+1) := ⟨j.val-2,by omega⟩
      refine ⟨t,Subtype.ext ((congrArg a.vertex ?_).trans e)⟩
      apply Fin.ext
      change j.val-2+2=j.val
      omega
    · have h := ((a.external _ _ inside).mp edge).1
      dsimp [tail] at h
      omega

private lemma Island.as_arm {V : Type} [Fintype V] (G : SimpleGraph V) (tree : G.IsTree)
    (w : V) (low : ∀ x, G.Adj x w → (G.neighborSet x).ncard ≤ 2)
    (p : Island (G.induce {w}ᶜ) (n+1)) : Nonempty (Arm G w (n+1)) := by
  classical
  let K := G.induce {w}ᶜ
  let C := K.connectedComponentMk (p.v 0)
  have supports (y) : y∈C.supp ↔ y∈Set.range p.v := by
    constructor
    · intro mem
      have start : p.v 0∈C.supp := ConnectedComponent.connectedComponentMk_mem
      obtain ⟨walk⟩ := C.reachable_of_mem_supp start mem
      have step {u v} (q : K.Walk u v) (um : u∈Set.range p.v) : v∈Set.range p.v := by
        induction q with
        | nil => exact um
        | cons edge _ ih => obtain ⟨i,rfl⟩ := um;exact ih (p.closed _ _ edge)
      exact step walk ⟨0,rfl⟩
    · rintro ⟨i,rfl⟩
      let hom : pathGraph (n+1) →g K :=
        { toFun := p.v
          map_rel' := fun {i j} h => (p.inside i j).mpr (pathGraph_adj.mp h) }
      exact ConnectedComponent.sound (((pathGraph_preconnected _ i 0).map hom))
  obtain ⟨root,⟨rs,ad⟩,unique⟩ := existsUnique_root_of_component G tree w C
  obtain ⟨j,ej⟩ := (supports root).mp rs
  have rootAdj (i) : G.Adj (p.v i).val w ↔ i=j := by
    constructor
    · intro h
      exact p.v.injective ((unique _ ⟨(supports _).mpr ⟨i,rfl⟩,h.symm⟩).trans ej.symm)
    · rintro rfl; simpa [ej] using ad.symm
  have endpt : j.val=0 ∨ j.val=n := by
    by_contra! ne
    let l : Fin (n+1) := ⟨j.val-1,by omega⟩
    let r : Fin (n+1) := ⟨j.val+1,by omega⟩
    have L : K.Adj (p.v j) (p.v l) := (p.inside _ _).mpr (Or.inr (by dsimp [l];omega))
    have R : K.Adj (p.v j) (p.v r) := (p.inside _ _).mpr (Or.inl rfl)
    have B := (rootAdj j).mpr rfl
    have lr : (p.v l).val ≠ (p.v r).val := by
      intro eq
      have t := congrArg Fin.val (p.v.injective (Subtype.ext eq));dsimp [l,r] at t;omega
    have many := (Set.two_lt_ncard_iff (Set.toFinite (G.neighborSet (p.v j).val))).mpr
      ⟨(p.v l).val,(p.v r).val,w,L,R,B,lr,(p.v l).property,(p.v r).property⟩
    have := low _ B
    omega
  let order : Fin (n+1) ≃ Fin (n+1) := if j=0 then Equiv.refl _ else Fin.revPerm
  have start : order 0 = j := by
    by_cases z : j=0
    · simp [order,z]
    · have jl : j.val=n := endpt.resolve_left (fun e => z (Fin.ext e))
      apply Fin.ext; simp [order,z,jl]
  have adj_order (i l) : ((order i).val+1=(order l).val ∨ (order l).val+1=(order i).val) ↔
      (i.val+1=l.val ∨ l.val+1=i.val) := by
    by_cases z : j=0
    · simp [order,z]
    · simp [order,z,Fin.rev];omega
  let em : Fin (n+1) ↪ V := (order.toEmbedding.trans p.v).trans (Function.Embedding.subtype _)
  refine ⟨⟨em,fun i => (p.v (order i)).property,?_,?_⟩⟩
  · intro i l
    exact (p.inside _ _).trans (adj_order _ _)
  · intro i x out
    by_cases eq : x=w
    · subst x
      change G.Adj (p.v (order i)).val w ↔ _
      rw [rootAdj,← start]
      constructor
      · intro h; exact ⟨congrArg Fin.val (order.injective h),rfl⟩
      · intro h; exact congrArg order (Fin.ext h.1)
    · have no : ¬G.Adj (em i) x := by
        intro h
        have hh : K.Adj (p.v (order i)) ⟨x,eq⟩ := h
        obtain ⟨l,el⟩ := p.closed _ _ hh
        exact out ⟨order.symm l,by change (p.v (order (order.symm l))).val=x;rw [order.apply_symm_apply];exact congrArg Subtype.val el⟩
      simp [no,eq]

private lemma transfer_three {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (tr : H.IsTree) (σ : V ≃ W)
    (cards : ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (deg : ∀ v, G.degree v=H.degree (σ v)) (br : ∃ x,3 ≤ (H.neighborSet x).ncard)
    {c : V} (a : Arm G c (n+3)) : ∃ z, Nonempty (Arm H z (n+3)) := by
  classical
  let cut := a.vertex (⟨1,by omega⟩ : Fin (n+3))
  have lowG (x) (h : G.Adj x cut) : G.degree x ≤ 2 := by
    by_cases mem : x∈Set.range a.vertex
    · obtain ⟨i,rfl⟩ := mem
      simpa only [ncard_neighborSet_eq_degree] using a.degree_bound i
    · have no := ((a.external (⟨1,by omega⟩ : Fin (n+3)) x mem).mp h.symm).1
      exact (by contradiction : False).elim
  let f := (cards cut).some
  have lowH (x) (h : H.Adj x (σ cut)) : (H.neighborSet x).ncard ≤ 2 := by
    have sizes := neighbor_histogram G H σ deg cut f (H.degree x)
    have pos := (Npos H (σ cut) (H.degree x)).mpr ⟨x,h,rfl⟩
    rw [←sizes] at pos
    obtain ⟨y,hy,dy⟩ := (Npos G cut (H.degree x)).mp pos
    rw [ncard_neighborSet_eq_degree,←dy]
    exact lowG _ hy
  let island := a.cut.map f
  obtain ⟨b⟩ := island.as_arm H tr (σ cut) lowH
  have cutSmall : (H.neighborSet (σ cut)).ncard ≤ 2 := by
    rw [ncard_neighborSet_eq_degree,←deg]
    simpa only [ncard_neighborSet_eq_degree] using a.degree_bound (⟨1,by omega⟩ : Fin (n+3))
  obtain ⟨y,cy,b',_,_⟩ := b.extend tr.connected br cutSmall
  obtain ⟨z,_,b'',_,_⟩ := b'.extend tr.connected br (lowH _ cy.symm)
  exact ⟨z,⟨b''⟩⟩

private lemma arm_leaf {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V} (ad : G.Adj y x)
    (leaf : G.degree y=1) : Nonempty (Arm G x 1) := by
  obtain ⟨z,hz,unique⟩ := degree_eq_one_iff_existsUnique_adj.mp leaf
  have eq := unique x ad
  subst z
  let em : Fin 1 ↪ V := ⟨fun _ => y,fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨⟨em,fun _ => ad.ne,?_,?_⟩⟩
  · intro i j
    have i0 : i=0 := Subsingleton.elim _ _
    have j0 : j=0 := Subsingleton.elim _ _
    simp [i0,j0,em]
  · intro i w _
    have i0 : i=0 := Subsingleton.elim _ _
    change G.Adj y w ↔ i.val=0 ∧ w=x
    constructor
    · intro h;exact ⟨congrArg Fin.val i0,unique _ h⟩
    · rintro ⟨_,rfl⟩;exact ad

private theorem transfer_any {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (tr : H.IsTree) (σ : V ≃ W)
    (cards : ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (deg : ∀ v, G.degree v=H.degree (σ v)) (br : ∃ x,3 ≤ (H.neighborSet x).ncard)
    {c : V} (a : Arm G c (n+2)) : ∃ z, Nonempty (Arm H z (n+2)) := by
  cases n with
  | succ n => exact transfer_three tr σ cards deg br a
  | zero =>
    let u := a.vertex 0
    let v := a.vertex (Fin.last 1)
    have ad : G.Adj v u := (a.internal _ _).mpr (Or.inr rfl)
    have left : 0<Ncount G u 1 := (Npos G u 1).mpr ⟨v,ad,a.tip_deg⟩
    rw [neighbor_histogram G H σ deg u (cards u).some 1] at left
    obtain ⟨w,edge,hdeg⟩ := (Npos H _ _).mp left
    obtain ⟨b⟩ := arm_leaf edge hdeg
    have tiny : (H.neighborSet (σ u)).ncard ≤ 2 := by
      rw [ncard_neighborSet_eq_degree,←deg]
      simpa only [ncard_neighborSet_eq_degree] using a.degree_bound 0
    obtain ⟨z,_,A,_,_⟩ := b.extend tr.connected br tiny
    exact ⟨z,⟨A⟩⟩

private lemma glue_unrooted {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {c : V} {d : W} {r n : Nat} (a : Arm G c (n+2)) (b : Arm H d (n+2))
    (tg : G.IsTree) (dg : G.diam=2*r+1) (big : r+1 ≤ n+2) (cg : 3 ≤ G.degree c) (dh : 3 ≤ H.degree d)
    (f : G.induce {a.vertex (Fin.last (n+1))}ᶜ ≃g H.induce {b.vertex (Fin.last (n+1))}ᶜ) :
    Nonempty (G ≃g H) := by
  let A := a.shorten
  let B := b.shorten.map f.symm
  have tree := induce_compl_singleton_isTree_of_deg_one G tg a.tip_deg
  have dims := shorten_diameter tg a r big dg
  have highA := root_high_shorten a cg
  have highB : 3 ≤ (G.induce {a.vertex (Fin.last (n+1))}ᶜ).degree (f.symm ⟨d,(b.away _).symm⟩) :=
    (root_high_shorten b dh).trans (f.symm.degree_eq _).ge
  obtain ⟨g,im⟩ := can_match tree A B highA highB (by omega : r ≤ n+1) dims
  let e := g.trans f
  apply extend_card e
  intro x
  rw [a.tip_only,b.tip_only]
  let s := A.vertex (Fin.last n)
  let t := b.shorten.vertex (Fin.last n)
  have ee : e s=t := by
    change f (g s)=t
    change g s = f.symm t at im
    rw [im,f.apply_symm_apply]
  change x.val=s.val ↔ (e x).val=t.val
  rw [←Subtype.ext_iff,←Subtype.ext_iff,←ee]
  exact e.injective.eq_iff.symm

private lemma match_after_cut {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {c : V} {d w : W} {r n m : Nat} (a : Arm G c (n+2)) (b : Arm H d (m+2))
    (tg : G.IsTree) (dg : G.diam=2*r+1) (big : r+1 ≤ n+2) (more : n ≤ m)
    (cg : 3 ≤ G.degree c) (dh : 3 ≤ H.degree d) (leaf : H.degree w=1)
    (f : G.induce {a.vertex (Fin.last (n+1))}ᶜ ≃g H.induce {w}ᶜ) :
    Nonempty (G ≃g H) := by
  let K := G.induce {a.vertex (Fin.last (n+1))}ᶜ
  let h := (⟨c,(a.away _).symm⟩ : ({a.vertex (Fin.last (n+1))}ᶜ : Set V))
  have tree : K.IsTree := induce_compl_singleton_isTree_of_deg_one G tg a.tip_deg
  have D : K.diam ≤ 2*r := shorten_diameter tg a r big dg
  have hhi : 3 ≤ K.degree h := root_high_shorten a cg
  have brK : ∃ x,3 ≤ (K.neighborSet x).ncard := ⟨h,by rwa [ncard_neighborSet_eq_degree]⟩
  have bound {L} {z} (B : Arm K z (L+1)) (high : 3 ≤ K.degree z) : L ≤ n :=
    no_longer tree a.shorten B hhi high (by omega : r ≤ n+1) D
  have same : w=b.vertex (Fin.last (m+1)) := by
    by_contra diff
    have out : w∉Set.range b.vertex := by
      rintro ⟨i,e⟩
      have hl : (H.neighborSet (b.vertex i)).ncard=1 := by rw [ncard_neighborSet_eq_degree,e,leaf]
      exact diff (e.symm.trans (congrArg b.vertex (b.low_tip i hl)))
    have nc : w ≠ d := by intro e;rw [e] at leaf;omega
    let kept := (b.keep nc out).map f.symm
    obtain ⟨L,le,z,high,B⟩ := large_anchored tree.connected brK (by omega : 1 ≤ m+2) ⟨_,⟨kept⟩⟩
    obtain ⟨j,rfl⟩ : ∃ j,L=j+1 := ⟨L-1,by omega⟩
    obtain ⟨B⟩ := B
    have := bound B high
    omega
  subst w
  let B := b.shorten.map f.symm
  have high : 3 ≤ K.degree (f.symm ⟨d,(b.away _).symm⟩) :=
    (root_high_shorten b dh).trans (f.symm.degree_eq _).ge
  have eq : m=n := Nat.le_antisymm (bound B high) more
  subst m
  exact glue_unrooted a b tg dg big cg dh f

private lemma one_sided {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (tg : G.IsTree) (th : H.IsTree) (σ : V ≃ W)
    (cards : ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (deg : ∀ v, G.degree v=H.degree (σ v)) (bg : ∃ x,3 ≤ (G.neighborSet x).ncard)
    (bh : ∃ x,3 ≤ (H.neighborSet x).ncard) {r} (ge : 1 ≤ r) (dg : G.diam=2*r+1)
    (long : ∃ c,Nonempty (Arm G c (r+1))) : Nonempty (G ≃g H) := by
  obtain ⟨L,large,c,cg,As⟩ := large_anchored tg.connected bg (by omega : 1 ≤ r+1) long
  obtain ⟨n,rfl⟩ : ∃ n, L=n+2 := ⟨L-2,by omega⟩
  obtain ⟨A⟩ := As
  have existsH := transfer_any th σ cards deg bh A
  obtain ⟨M,more,d,dh,Bs⟩ := large_anchored th.connected bh (by omega : 1 ≤ n+2) existsH
  obtain ⟨m,rfl⟩ : ∃ m,M=m+2 := ⟨M-2,by omega⟩
  obtain ⟨B⟩ := Bs
  let v := A.vertex (Fin.last (n+1))
  have hl : H.degree (σ v)=1 := (deg v).symm.trans A.tip_deg
  exact match_after_cut A B tg dg large (by omega) cg dh hl (cards v).some

private lemma induced_dist_eq {V : Type} (G : SimpleGraph V) (tr : G.IsTree) (S : Set V)
    (sub : (G.induce S).IsTree) (x y : S) : (G.induce S).dist x y = G.dist x.val y.val := by
  obtain ⟨p,path,len⟩ := sub.connected.exists_path_of_dist x y
  let h : G.induce S →g G := (SimpleGraph.Embedding.induce S).toHom
  have e := isTree_dist_eq_length_of_isPath G tr (p.map h) (path.map Subtype.val_injective)
  rwa [Walk.length_map,len] at e

private lemma full_path {V : Type} [Fintype V] (G : SimpleGraph V) (tr : G.IsTree) (c x : V)
    (r : Nat) (far : G.dist c x=r) (small : Fintype.card V ≤ r+1) :
    ∃ f : Fin (r+1) ≃ V, f 0 = c ∧ ∀ i j, G.Adj (f i) (f j) ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  obtain ⟨p,path,len⟩ := tr.connected.exists_path_of_dist c x
  let f (i : Fin (r+1)) := p.getVert i.val
  have inj : Function.Injective f := fun i j h => Fin.ext <| path.getVert_injOn
    (show i.val ≤ p.length by omega) (show j.val ≤ p.length by omega) h
  have hcard := Fintype.card_le_of_injective f inj
  have onto := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simpa using le_antisymm hcard (by simpa using small)⟩
  refine ⟨Equiv.ofBijective f onto,p.getVert_zero,?_⟩
  intro i j
  let idx (i : Fin (r+1)) : Fin p.support.length := ⟨i.val,by rw [p.length_support];omega⟩
  have eq (i) : p.support.get (idx i) = f i := p.support_getElem_eq_getVert (idx i).isLt
  change G.Adj (f i) (f j) ↔ _
  simpa only [eq,idx] using (shortest_induced p len).2 (idx i) (idx j)

private lemma side_arm {V : Type} [Fintype V] (G : SimpleGraph V) (tr : G.IsTree) (r : Nat)
    (diam : G.diam=2*r+1) (a b : V) (ab : G.Adj a b)
    (split : ∀ x, G.dist x a ≠ G.dist x b)
    (left : ∀ x, G.dist x a < G.dist x b → G.dist x a ≤ r)
    (right : ∀ x, G.dist x b < G.dist x a → G.dist x b ≤ r)
    (sub : (G.induce {x | G.dist x a < G.dist x b}).IsTree)
    (cross : ∀ x y, G.dist x a < G.dist x b → G.dist y b < G.dist y a →
      G.dist x y = G.dist x a + 1 + G.dist b y)
    (small : {x : V | G.dist x a < G.dist x b}.ncard ≤ r+1) :
    Nonempty (Arm G b (r+1)) := by
  classical
  let S := {x : V | G.dist x a < G.dist x b}
  have : Nonempty V := ⟨a⟩
  have opposed (u w : V) (far : G.dist u w=2*r+1) (uS : u∈S) (wS : w∈S) : False := by
    have l := left u uS
    have k := left w wS
    have t := (tr.connected u a).dist_triangle_left w
    rw [G.dist_comm (u:=a) (v:=w)] at t
    omega
  have findLeft : ∃ x∈S, G.dist a x=r := by
    obtain ⟨u,w,d⟩ := G.exists_dist_eq_diam
    have far := d.trans diam
    have solve (u w : V) (e : G.dist u w=2*r+1) (lu : u∈S) (rw' : G.dist w b < G.dist w a) :
        ∃ x∈S,G.dist a x=r := by
      refine ⟨u,lu,?_⟩
      have split' := cross u w lu rw'
      rw [G.dist_comm (u:=b) (v:=w)] at split'
      rw [G.dist_comm (u:=a) (v:=u)]
      have h := left u lu
      have k := right w rw'
      omega
    rcases lt_or_gt_of_ne (split u) with ul|ur <;> rcases lt_or_gt_of_ne (split w) with wl|wr
    · exact (opposed u w far ul wl).elim
    · exact solve u w far ul wr
    · exact solve w u (G.dist_comm.trans far) wl ur
    · have h := right u ur
      have k := right w wr
      have t := (tr.connected u b).dist_triangle_left w
      rw [G.dist_comm (u:=b) (v:=w)] at t
      omega
  have adist : G.dist a b = 1 := G.dist_eq_one_iff_adj.mpr ab
  have memA : a ∈ S := by change G.dist a a < G.dist a b;simp [adist]
  obtain ⟨x,hx,far⟩ := findLeft
  obtain ⟨f,start,internal⟩ := full_path (G.induce S) sub ⟨a,memA⟩ ⟨x,hx⟩ r
    ((induced_dist_eq G tr S sub _ _).trans far) (by rw [Set.fintypeCard_eq_ncard];exact small)
  let vertex : Fin (r+1) ↪ V := f.toEmbedding.trans (Function.Embedding.subtype _)
  have value (i) : vertex i = (f i).val := rfl
  have bs : b ∉ S := by change ¬G.dist b a < G.dist b b;simp
  have Srange : Set.range vertex=S := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩; exact (f i).property
    · intro ys
      obtain ⟨i,e⟩ := f.surjective ⟨y,ys⟩
      exact ⟨i,congrArg Subtype.val e⟩
  have h0 : vertex 0=a := congrArg Subtype.val start
  refine ⟨⟨vertex,fun i h => bs (h ▸ (f i).property),internal,?_⟩⟩
  intro i y out
  rw [Srange] at out
  have ys : G.dist y b < G.dist y a := lt_of_le_of_ne (not_lt.mp out) (split y).symm
  have d := cross (vertex i) y (f i).property ys
  constructor
  · intro edge
    have ed := G.dist_eq_one_iff_adj.mpr edge
    have e₁ : G.dist (vertex i) a=0 := by omega
    have e₂ : G.dist b y=0 := by omega
    have va := tr.connected.dist_eq_zero_iff.mp e₁
    have iy := vertex.injective (va.trans h0.symm)
    exact ⟨congrArg Fin.val iy,(tr.connected.dist_eq_zero_iff.mp e₂).symm⟩
  · rintro ⟨i0,rfl⟩
    have : i=0 := Fin.ext i0
    rwa [this,h0]

private lemma small_either {V : Type} [Fintype V] (G : SimpleGraph V) (tree : G.IsTree) (r : Nat)
    (diam : G.diam=2*r+1) (a b : V) (ad : G.Adj a b) (neq : ∀ x,G.dist x a ≠ G.dist x b)
    (left : ∀ x,G.dist x a < G.dist x b → G.dist x a ≤ r)
    (right : ∀ x,G.dist x b < G.dist x a → G.dist x b ≤ r)
    (ls : (G.induce {x | G.dist x a < G.dist x b}).IsTree)
    (rs : (G.induce {x | G.dist x b < G.dist x a}).IsTree)
    (cross : ∀ x y, G.dist x a < G.dist x b → G.dist y b < G.dist y a →
      G.dist x y = G.dist x a + 1 + G.dist b y)
    (small : {x | G.dist x a < G.dist x b}.ncard ≤ r+1 ∨ {x | G.dist x b < G.dist x a}.ncard ≤ r+1) :
    ∃ z,Nonempty (Arm G z (r+1)) := by
  rcases small with l|h
  · exact ⟨b,side_arm G tree r diam a b ad neq left right ls cross l⟩
  · refine ⟨a,side_arm G tree r diam b a ad.symm (fun x => (neq x).symm) right left rs ?_ h⟩
    intro x y hx hy
    have k := cross y x hy hx
    rw [G.dist_comm (u:=y) (v:=x),G.dist_comm (u:=y) (v:=a),G.dist_comm (u:=b) (v:=x)] at k
    omega


end TreeArms
end OMA
namespace KellyStep9

section Solution
open SimpleGraph OMA.TreeArms Classical

theorem result : OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1_H4_R1.H4 := by
  intro V W _ _ _ G H σ tg th cards degrees bg r pos dg dh _ a b ab _ neqG lG rG lsG rsG crossG
    c d cd _ neqH lH rH lsH rsH crossH small
  have deg (v) : G.degree v = H.degree (σ v) := by
    simpa only [ncard_neighborSet_eq_degree] using degrees v
  have bh : ∃ w,3 ≤ (H.neighborSet w).ncard := by
    obtain ⟨v,hi⟩ := bg
    exact ⟨σ v,by rwa [←degrees]⟩
  by_cases sg : {x | G.dist x a < G.dist x b}.ncard ≤ r+1 ∨ {x | G.dist x b < G.dist x a}.ncard ≤ r+1
  · exact one_sided tg th σ cards deg bg bh pos dg (small_either G tg r dg a b ab neqG lG rG lsG rsG crossG sg)
  · have sh : {x | H.dist x c < H.dist x d}.ncard ≤ r+1 ∨ {x | H.dist x d < H.dist x c}.ncard ≤ r+1 := by
      rcases small with h|h|h|h
      · exact (sg (Or.inl h)).elim
      · exact (sg (Or.inr h)).elim
      · exact Or.inl h
      · exact Or.inr h
    have rcards (w) : Nonempty (H.induce {w}ᶜ ≃g G.induce {σ.symm w}ᶜ) := by
      obtain ⟨v,rfl⟩ := σ.surjective w
      rw [σ.symm_apply_apply]
      exact ⟨(cards v).some.symm⟩
    have rdeg (w) : H.degree w = G.degree (σ.symm w) := by
      obtain ⟨v,rfl⟩ := σ.surjective w
      rw [σ.symm_apply_apply]
      exact (deg v).symm
    obtain ⟨iso⟩ := one_sided th tg σ.symm rcards rdeg bh bg pos dh
      (small_either H th r dh c d cd neqH lH rH lsH rsH crossH sh)
    exact ⟨iso.symm⟩

end Solution

end KellyStep9


/- # Reconstruction at a unique center with a large branch

The proof uses the deck of leaf-deleted trees, reconstructs the multiplicities
of rooted branch types, and handles the exceptional straight-arm configurations.
The geometric deck lemmas of @green-notes come from the project's earlier tree
proofs. The four cases, their assembly, and branch transport are due to @Deldor14.
-/

/-
# Large center components in even-diameter tree reconstruction

Call a leaf usable if deleting it preserves the diameter. Such cards retain
their root at the unique center. Separate the case in which every branch
survives some usable deletion from the case where one branch contains all
usable leaves. In the latter case the remaining branches are straight
peripheral paths. The two geometric conclusions distinguish a center of
degree two with a straight arm from trees whose outermost vertices all lie
on such arms.

Credit: @Deldor14. Parent reduction by @green-notes.
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1_H3_R1_H4_R1
open SimpleGraph

def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W),
    G.IsTree → H.IsTree →
    (∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) →
    (∀ v, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard) →
    (∃ v, 3 ≤ (G.neighborSet v).ncard) →
    ∀ (r : Nat) (c : V) (d : W), 2 ≤ r → G.diam = 2*r → H.diam = 2*r →
    G.eccent c = r → H.eccent d = r →
    (∀ v, v ≠ c → (r : ℕ∞) < G.eccent v) → (∀ w, w ≠ d → (r : ℕ∞) < H.eccent w) →
    (G.neighborSet c).ncard = (H.neighborSet d).ncard →
    (∀ v, G.Adj c v → 2 ≤ (G.neighborSet v).ncard) →
    (∀ w, H.Adj d w → 2 ≤ (H.neighborSet w).ncard) →
    let covers := fun {X : Type} [Fintype X] (T : SimpleGraph X) (a : X) =>
      ∀ C : (T.induce {a}ᶜ).ConnectedComponent, ∃ v : ({a}ᶜ : Set X),
        v ∉ C.supp ∧ (T.neighborSet v.val).ncard=1 ∧ (T.induce {v.val}ᶜ).diam=2*r
    covers G c → covers H d → Nonempty (G ≃g H)

def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W),
    G.IsTree → H.IsTree →
    (∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) →
    (∀ v, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard) →
    (∃ v, 3 ≤ (G.neighborSet v).ncard) →
    ∀ (r : Nat) (c : V) (d : W), 2 ≤ r → G.diam = 2*r → H.diam = 2*r →
    G.eccent c = r → H.eccent d = r →
    (∀ v, v ≠ c → (r : ℕ∞) < G.eccent v) → (∀ w, w ≠ d → (r : ℕ∞) < H.eccent w) →
    (G.neighborSet c).ncard = (H.neighborSet d).ncard →
    (∀ v, G.Adj c v → 2 ≤ (G.neighborSet v).ncard) →
    (∀ w, H.Adj d w → 2 ≤ (H.neighborSet w).ncard) →
    let covers := fun {X : Type} [Fintype X] (T : SimpleGraph X) (a : X) =>
      ∀ C : (T.induce {a}ᶜ).ConnectedComponent, ∃ v : ({a}ᶜ : Set X),
        v ∉ C.supp ∧ (T.neighborSet v.val).ncard=1 ∧ (T.induce {v.val}ᶜ).diam=2*r
    let pure := fun {X : Type} [Fintype X] (T : SimpleGraph X) (a : X) =>
      ∀ C : (T.induce {a}ᶜ).ConnectedComponent, (∃ v : C.supp, T.dist a v.val.val=r) → C.supp.ncard ≤ r
    let long := fun {X : Type} [Fintype X] (T : SimpleGraph X) (a : X) =>
      (T.neighborSet a).ncard=2 ∧ ∃ C : (T.induce {a}ᶜ).ConnectedComponent,
        (∃ v : C.supp, T.dist a v.val.val=r) ∧ C.supp.ncard ≤ r
    (¬ covers G c ∨ ¬ covers H d) → long G c ∨ long H d ∨ (pure G c ∧ pure H d)

def H3 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W),
    G.IsTree → H.IsTree →
    (∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) →
    (∀ v, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard) →
    (∃ v, 3 ≤ (G.neighborSet v).ncard) →
    ∀ (r : Nat) (c : V) (d : W), 2 ≤ r → G.diam = 2*r → H.diam = 2*r →
    G.eccent c = r → H.eccent d = r →
    let long := fun {X : Type} [Fintype X] (T : SimpleGraph X) (a : X) =>
      (T.neighborSet a).ncard=2 ∧ ∃ C : (T.induce {a}ᶜ).ConnectedComponent,
        (∃ v : C.supp, T.dist a v.val.val=r) ∧ C.supp.ncard ≤ r
    (long G c ∨ long H d) → Nonempty (G ≃g H)

def H4 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W),
    G.IsTree → H.IsTree →
    (∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) →
    (∀ v, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard) →
    (∃ v, 3 ≤ (G.neighborSet v).ncard) →
    ∀ (r : Nat) (c : V) (d : W), 2 ≤ r → G.diam = 2*r → H.diam = 2*r →
    G.eccent c = r → H.eccent d = r →
    (∀ v, v ≠ c → (r : ℕ∞) < G.eccent v) → (∀ w, w ≠ d → (r : ℕ∞) < H.eccent w) →
    (G.neighborSet c).ncard = (H.neighborSet d).ncard →
    (∀ v, G.Adj c v → 2 ≤ (G.neighborSet v).ncard) →
    (∀ w, H.Adj d w → 2 ≤ (H.neighborSet w).ncard) →
    let pure := fun {X : Type} [Fintype X] (T : SimpleGraph X) (a : X) =>
      ∀ C : (T.induce {a}ᶜ).ConnectedComponent, (∃ v : C.supp, T.dist a v.val.val=r) → C.supp.ncard ≤ r
    pure G c → pure H d → Nonempty (G ≃g H)

theorem main : H1 → H2 → H3 → H4 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1_H3_R1.H4 := by
  classical
  intro h1 h2 h3 h4 V W _ _ _ G H σ tg th cards deg bg r c d hr dG dH eG eH uG uH _ dEq nG nH _
  have use₁ := h1 G H σ tg th cards deg bg r c d hr dG dH eG eH uG uH dEq nG nH
  have use₂ := h2 G H σ tg th cards deg bg r c d hr dG dH eG eH uG uH dEq nG nH
  have use₃ := h3 G H σ tg th cards deg bg r c d hr dG dH eG eH
  have use₄ := h4 G H σ tg th cards deg bg r c d hr dG dH eG eH uG uH dEq nG nH
  dsimp only at use₁ use₂ use₃ use₄
  by_cases g : ∀ C : (G.induce {c}ᶜ).ConnectedComponent, ∃ v : ({c}ᶜ : Set V),
      v ∉ C.supp ∧ (G.neighborSet v.val).ncard=1 ∧ (G.induce {v.val}ᶜ).diam=2*r
  · by_cases h : ∀ C : (H.induce {d}ᶜ).ConnectedComponent, ∃ v : ({d}ᶜ : Set W),
        v ∉ C.supp ∧ (H.neighborSet v.val).ncard=1 ∧ (H.induce {v.val}ᶜ).diam=2*r
    · exact use₁ g h
    · rcases use₂ (Or.inr h) with l|l|⟨p,q⟩
      · exact use₃ (Or.inl l)
      · exact use₃ (Or.inr l)
      · exact use₄ p q
  · rcases use₂ (Or.inl g) with l|l|⟨p,q⟩
    · exact use₃ (Or.inl l)
    · exact use₃ (Or.inr l)
    · exact use₄ p q

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1_H3_R1_H4_R1

namespace OMA
namespace TreeArms
open SimpleGraph Classical

-- Tree deletion and distance lemmas adapted from @green-notes, tree.R1.H3.R1.H2.
private structure FinGraph where
  V : Type
  finite : Fintype V
  G : SimpleGraph V

private instance (P : FinGraph) : Fintype P.V := P.finite

private structure RootGraph extends FinGraph where
  root : V

private def rootRel (A B : RootGraph) : Prop := ∃ f : A.G ≃g B.G, f A.root=B.root

private instance : Setoid RootGraph where
  r := rootRel
  iseqv := by
    refine ⟨fun _ => ⟨SimpleGraph.Iso.refl,rfl⟩,?_,?_⟩
    · rintro A B ⟨f,e⟩
      exact ⟨f.symm,by rw [←e,f.symm_apply_apply]⟩
    · rintro A B C ⟨f,e⟩ ⟨g,e'⟩
      exact ⟨f.trans g,by change g (f A.root)=C.root;rw [e,e']⟩

-- The endpoint construction follows @green-notes, tree.R1.H3.R1.H2.

private structure TreeData {V : Type} [Fintype V] (G : SimpleGraph V) (c : V) (r : Nat) where
  tree : G.IsTree
  pos : 2 ≤ r
  diam : G.diam=2*r
  upper : ∀ x,G.dist c x≤r
  center : ∀ v,G.degree v=1 → v≠c
  noLeaf : ∀ v,G.Adj c v → 2 ≤ (G.neighborSet v).ncard
  pair : ∃ a b : ({c}ᶜ : Set V),G.dist c a.val=r ∧ G.dist c b.val=r ∧
    (G.induce {c}ᶜ).connectedComponentMk a ≠ (G.induce {c}ᶜ).connectedComponentMk b

end TreeArms
end OMA

theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1.H4 :=
  OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1_H4_R1.main KellyStep6.result KellyStep7.result KellyStep8.result KellyStep9.result
