import OMAReductions.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Set.Card

/-
A graph of maximum degree at most six embeds in a 6-regular graph by taking
two copies and joining each deficient vertex to its counterpart, up to six
times. The new edges form a matching between copies. A triangle that meets
both copies would use two of these edges incident to the same vertex, so
triangle-freeness is preserved. Pull back a coloring along the first copy.
The remaining 6-regular graphs are split by whether they have a four-cycle.

The doubling construction appears in Chartrand, Gould and Kapoor,
"The min-max supergraph", Mathematica Slovaca 30(2), 175–179 (1980),
Theorem 1, https://dml.cz/handle/10338.dmlcz/136238.
-/

namespace OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1_H2_R3

private def doubleGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (Bool × V) where
  Adj x y := (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨
    (x.1 ≠ y.1 ∧ x.2 = y.2 ∧ (G.neighborSet x.2).ncard < 6)
  symm.symm x y h := by
    rcases h with ⟨hb, ha⟩ | ⟨hb, hv, hd⟩
    · exact Or.inl ⟨hb.symm, ha.symm⟩
    · exact Or.inr ⟨Ne.symm hb, hv.symm, by rwa [← hv]⟩
  loopless.irrefl x h := by
    rcases h with ⟨_, ha⟩ | ⟨hb, _⟩
    · exact G.irrefl ha
    · exact hb rfl

private theorem double_degree {V : Type} [Finite V] (G : SimpleGraph V) (b : Bool) (v : V) :
    ((doubleGraph G).neighborSet (b, v)).ncard =
      (G.neighborSet v).ncard + if (G.neighborSet v).ncard < 6 then 1 else 0 := by
  classical
  let N : Set (Bool × V) := (fun w : V => (b, w)) '' G.neighborSet v
  have image_mem (x : Bool × V) : x ∈ N ↔ b = x.1 ∧ G.Adj v x.2 := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨rfl, hw⟩
    · rintro ⟨hb, hv⟩
      exact ⟨x.2, hv, Prod.ext hb rfl⟩
  have image_card : N.ncard = (G.neighborSet v).ncard :=
    Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  by_cases hd : (G.neighborSet v).ncard < 6
  · have hnot : (Bool.not b, v) ∉ N := by
      cases b <;> simp [image_mem]
    have hset : (doubleGraph G).neighborSet (b, v) = insert (Bool.not b, v) N := by
      ext x
      rcases x with ⟨b', w⟩
      rw [Set.mem_insert_iff, image_mem, SimpleGraph.mem_neighborSet]
      cases b <;> cases b' <;> simp [doubleGraph, hd, eq_comm]
    rw [hset, Set.ncard_insert_of_notMem hnot (Set.toFinite N), image_card, if_pos hd]
  · have hset : (doubleGraph G).neighborSet (b, v) = N := by
      ext x
      rw [image_mem, SimpleGraph.mem_neighborSet]
      simp [doubleGraph, hd]
    rw [hset, image_card, if_neg hd, Nat.add_zero]

private theorem double_triangle_free {V : Type} (G : SimpleGraph V) (hfree : G.CliqueFree 3) :
    (doubleGraph G).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  have within {x y : Bool × V} (h : x.1 = y.1) (he : (doubleGraph G).Adj x y) :
      G.Adj x.2 y.2 := by
    simpa [doubleGraph, h] using he
  have across {x y : Bool × V} (h : x.1 ≠ y.1) (he : (doubleGraph G).Adj x y) :
      x.2 = y.2 := by
    have hh : x.2 = y.2 ∧ (G.neighborSet x.2).ncard < 6 := by
      simpa [doubleGraph, h] using he
    exact hh.1
  by_cases h₁ : a.1 = b.1
  · by_cases h₂ : a.1 = c.1
    · exact hfree {a.2, b.2, c.2} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨within h₁ hab, within h₂ hac, within (h₁.symm.trans h₂) hbc⟩)
    · have h₃ : b.1 ≠ c.1 := fun h => h₂ (h₁.trans h)
      exact (within h₁ hab).ne ((across h₂ hac).trans (across h₃ hbc).symm)
  · by_cases h₂ : a.1 = c.1
    · have h₃ : b.1 ≠ c.1 := fun h => h₁ (h₂.trans h.symm)
      exact (within h₂ hac).ne ((across h₁ hab).trans (across h₃ hbc))
    · have h₃ : b.1 = c.1 := by
        cases ha : a.1 <;> cases hb : b.1 <;> cases hc : c.1 <;> simp_all
      exact (within h₃ hbc).ne ((across h₁ hab).symm.trans (across h₂ hac))

private theorem color_of_regular
    (regular : ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      (∀ v, (G.neighborSet v).ncard = 6) → G.CliqueFree 3 → G.Colorable 5) :
    ∀ (k : ℕ) {V : Type} [Finite V] (G : SimpleGraph V),
      (∀ v, 6 - k ≤ (G.neighborSet v).ncard ∧ (G.neighborSet v).ncard ≤ 6) →
      G.CliqueFree 3 → G.Colorable 5 := by
  intro k
  induction k with
  | zero =>
      intro V _ G hdegree hfree
      exact regular G (fun v => by have h := hdegree v; omega) hfree
  | succ k ih =>
      intro V _ G hdegree hfree
      have hnext (x : Bool × V) :
          6 - k ≤ ((doubleGraph G).neighborSet x).ncard ∧
            ((doubleGraph G).neighborSet x).ncard ≤ 6 := by
        obtain ⟨b, v⟩ := x
        rw [double_degree]
        have h := hdegree v
        by_cases hd : (G.neighborSet v).ncard < 6
        · rw [if_pos hd]
          omega
        · rw [if_neg hd]
          omega
      let copy : G →g doubleGraph G := ⟨fun v => (false, v), fun h => Or.inl ⟨rfl, h⟩⟩
      exact SimpleGraph.Colorable.of_hom copy
        (ih (doubleGraph G) hnext (double_triangle_free G hfree))

/-- The 6-regular case with no four-cycle. -/
def H1 : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard = 6) → G.CliqueFree 3 →
    (¬ ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧
      G.Adj c d ∧ G.Adj d a) → G.Colorable 5

/-- The 6-regular case containing a four-cycle. -/
def H2 : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard = 6) → G.CliqueFree 3 →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧
      G.Adj c d ∧ G.Adj d a) → G.Colorable 5

theorem main : H1 → H2 → OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1.H2 := by
  classical
  intro hNoCycle hCycle V _ G hmax hfree
  refine color_of_regular ?_ 6 G ?_ hfree
  · intro W _ K hregular htriangle
    by_cases h : ∃ a b c d : W, a ≠ c ∧ b ≠ d ∧ K.Adj a b ∧ K.Adj b c ∧
        K.Adj c d ∧ K.Adj d a
    · exact hCycle K hregular htriangle h
    · exact hNoCycle K hregular htriangle h
  · intro v
    refine ⟨Nat.zero_le _, ?_⟩
    have he : G.edegree v ≤ 6 := (le_iSup (fun x => G.edegree x) v).trans hmax
    change (G.neighborSet v).encard ≤ 6 at he
    rw [← (Set.toFinite (G.neighborSet v)).cast_ncard_eq] at he
    exact_mod_cast he

end OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1_H2_R3
