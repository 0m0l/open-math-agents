import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2
import Mathlib

/-! # Triangle-free Reed bound via critical graphs

A minimal obstruction to a fixed palette has no low-degree vertex or dominated
vertex. Deleting any closed neighborhood leaves an obstruction to one fewer
color. Iterate this observation to bound the order, and apply the
Andrásfai–Erdős–Sós theorem inside each such remainder.

Reed's conjecture as formalized by the Formal Conjectures authors. Follows
@marcusbuffett (#20612) and @kumagi (#189000), including the latter's
neighborhood injection for the maximum degree bound.
-/
-- Credit: @pankajarm

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R1

open SimpleGraph Finset
open scoped BigOperators ENat

/-- Extend across a vertex with fewer neighbors than colors. -/
def H1 : Prop := ∀ {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ) (v : V),
    G.edegree v < k → (G.induce ({v}ᶜ : Set V)).Colorable k → G.Colorable k

/-- Recover a deleted star using one additional color. -/
def H2 : Prop := ∀ {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ) (v : V),
    G.CliqueFree 3 → 0 < k → (G.induce ((G.neighborSet v ∪ {v})ᶜ : Set V)).Colorable k →
    G.Colorable (k + 1)

/-- A vertex whose neighborhood is dominated by another can be folded away. -/
def H3 : Prop := ∀ {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ) (v u : V),
    v ≠ u → G.neighborSet v ⊆ G.neighborSet u →
    (G.induce ({v}ᶜ : Set V)).Colorable k → G.Colorable k

/-- Remaining coloring problem. Degrees lie in [k, 2k-3], neighborhoods are
incomparable, and every closed neighborhood has a large complement with
a vertex of relative degree at most two fifths within that complement. -/
def H4 : Prop := ∀ {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ),
    3 ≤ k → G.CliqueFree 3 → G.emaxDegree ≤ ↑(2 * k - 3) →
    (∀ v : V, (k : ℕ∞) ≤ G.edegree v) →
    (∀ v u : V, v ≠ u → ¬ G.neighborSet v ⊆ G.neighborSet u) →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Colorable k) →
    (∀ v : V, let S := ((G.neighborSet v ∪ {v})ᶜ : Set V)
              k * (k + 1) ≤ 2 * (Nat.card S + 1) ∧
              ∃ x : S, 5 * ((G.induce S).neighborSet x).ncard ≤ 2 * Nat.card S) →
    G.Colorable k

/-- Repeatedly delete a vertex whose removal still leaves a counterexample.
The process stops at a vertex-critical induced graph. -/
theorem critical {V : Type} [Finite V] (G : SimpleGraph V) (k d : ℕ)
    (ht : G.CliqueFree 3) (hd : G.emaxDegree ≤ d) (hc : ¬ G.Colorable k) :
    ∃ (W : Type) (_ : Finite W) (F : SimpleGraph W),
      F.CliqueFree 3 ∧ F.emaxDegree ≤ d ∧ ¬ F.Colorable k ∧
        ∀ v : W, (F.induce ({v}ᶜ : Set W)).Colorable k := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card V = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases h : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Colorable k
    · exact ⟨V, inferInstance, G, ht, hd, hc, h⟩
    obtain ⟨v, hv⟩ := not_forall.mp h
    let S : Set V := {v}ᶜ
    have hlt : Nat.card S < n := by
      rw [← hn]
      exact Finite.card_subtype_lt (p := fun x => x ∈ S) (x := v) (by simp [S])
    have ht' : (G.induce S).CliqueFree 3 := by
      rw [cliqueFree_induce_iff]
      exact ht.cliqueFreeOn
    have hd' : (G.induce S).emaxDegree ≤ d := by
      apply iSup_le
      intro x
      have sub : Subtype.val '' ((G.induce S).neighborSet x) ⊆ G.neighborSet x.val := by
        rintro _ ⟨y, hy, rfl⟩
        exact hy
      calc
        (G.induce S).edegree x = (Subtype.val '' ((G.induce S).neighborSet x)).encard :=
          (Subtype.val_injective.encard_image _).symm
        _ ≤ G.edegree x.val := Set.encard_le_encard sub
        _ ≤ G.emaxDegree := le_iSup (fun w => G.edegree w) x.val
        _ ≤ d := hd
    exact ih _ hlt (G.induce S) ht' hd' hv rfl

/- A lower bound on the order of a triangle-free graph of high chromatic number. -/

/-- Greedily coloring a finite set suffices to find a large neighborhood
whenever the whole graph does not admit a k-coloring. -/
private theorem largeStar {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ)
    (hk : 1 ≤ k) (hc : ¬ G.Colorable k) :
    ∃ v, k+1 + Nat.card ((G.neighborSet v ∪ {v})ᶜ : Set V) ≤ Nat.card V := by
  classical
  have large : ∃ v, k ≤ (G.neighborSet v).ncard := by
    by_contra! hsmall
    apply hc
    let _ := Fintype.ofFinite V
    have partialColor (s : Finset V) : ∃ f : V → Fin k,
        ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → f x ≠ f y := by
      induction s using Finset.induction_on with
      | empty => exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
      | @insert v s _ ih =>
        obtain ⟨f, hf⟩ := ih
        have fresh : ∃ c : Fin k, ∀ u, G.Adj v u → c ≠ f u := by
          by_contra! hall
          have hs : Function.Surjective (fun u : G.neighborSet v => f u) := by
            intro c
            obtain ⟨u, hu, he⟩ := hall c
            exact ⟨⟨u, hu⟩, he.symm⟩
          have hle := Nat.card_le_card_of_surjective _ hs
          exact (hsmall v).not_ge (by simpa only [Nat.card_fin, Nat.card_coe_set_eq] using hle)
        obtain ⟨c, hfree⟩ := fresh
        refine ⟨fun x => if x = v then c else f x, ?_⟩
        intro x hx y hy hxy
        by_cases h₁ : x = v
        · subst x
          simpa only [if_true, if_neg hxy.ne.symm] using hfree y hxy
        by_cases h₂ : y = v
        · subst y
          simpa only [if_true, if_neg h₁] using (hfree x hxy.symm).symm
        simp only [if_neg h₁, if_neg h₂]
        exact hf x ((mem_insert.mp hx).resolve_left h₁) y
          ((mem_insert.mp hy).resolve_left h₂) hxy
    obtain ⟨f, hf⟩ := partialColor univ
    exact ⟨Coloring.mk f fun {x y} hxy => hf x (mem_univ x) y (mem_univ y) hxy⟩
  obtain ⟨v, hv⟩ := large
  have hn : v ∉ G.neighborSet v := by simp
  have he := Set.ncard_add_ncard_compl (G.neighborSet v ∪ {v})
  rw [Set.union_singleton, Set.ncard_insert_of_notMem hn] at he
  refine ⟨v, ?_⟩
  rw [Set.union_singleton, Nat.card_coe_set_eq]
  omega

/-- Removing a closed neighborhood costs one color and removes at least
k+1 vertices when the graph cannot be colored with k colors. -/
private theorem sizeBound
    (extendStar : ∀ {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ) (v : V),
      G.CliqueFree 3 → 0 < k → (G.induce ((G.neighborSet v ∪ {v})ᶜ : Set V)).Colorable k →
      G.Colorable (k+1))
    {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ) (ht : G.CliqueFree 3)
    (hk : 1 ≤ k) (hc : ¬ G.Colorable k) : (k+1)*(k+2) ≤ 2 * (Nat.card V + 1) := by
  induction k generalizing V with
  | zero => omega
  | succ k ih =>
    obtain ⟨v, hv⟩ := largeStar G (k+1) hk hc
    by_cases hz : k = 0
    · subst k
      omega
    let S := ((G.neighborSet v ∪ {v})ᶜ : Set V)
    have hp : 0 < k := Nat.pos_of_ne_zero hz
    have ht' : (G.induce S).CliqueFree 3 :=
      (G.cliqueFree_induce_iff S 3).2 ht.cliqueFreeOn
    have hc' : ¬ (G.induce S).Colorable k := fun col => hc (extendStar G k v ht hp col)
    have smaller := ih (G.induce S) ht' hp hc'
    change k+1+1 + Nat.card S ≤ Nat.card V at hv
    nlinarith

/-- A triangle-free graph which is not bipartite has a vertex of relative
degree at most two fifths, by Andrásfai–Erdős–Sós. -/
private theorem sparseVertex {V : Type} [Finite V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (hc : ¬ G.Colorable 2) :
    ∃ x, 5 * (G.neighborSet x).ncard ≤ 2 * Nat.card V := by
  classical
  let _ := Fintype.ofFinite V
  have : Nonempty V := by
    by_contra! h
    exact hc ⟨Coloring.mk (fun _ => 0) (fun {x _} _ => isEmptyElim x)⟩
  have hd : G.minDegree ≤ 2 * Fintype.card V / 5 :=
    le_of_not_gt fun h => hc (colorable_of_cliqueFree_lt_minDegree (r := 2) ht h)
  obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
  refine ⟨x, ?_⟩
  rw [hx, ← G.card_neighborSet_eq_degree x] at hd
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

private theorem free_of_bound {V : Type} (G : SimpleGraph V) (n : ℕ)
    (h : G.ecliqueNum < n) : G.CliqueFree n := by
  intro t ht
  apply h.not_ge
  rw [← ht.card_eq]
  unfold SimpleGraph.ecliqueNum
  exact le_iSup_of_le t (le_iSup_of_le ht.isClique le_rfl)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2.H1 := by
  intro low star twin rest V inst G w d hwd hc hw hd
  let k := (w + d + 2) / 2
  by_cases hw' : w < 2
  · have ht := free_of_bound G 2 (hw.trans_lt (by exact_mod_cast hw'))
    exact Colorable.mono (by omega : 1 ≤ (w + d + 2) / 2)
      (colorable_one_iff.mpr (cliqueFree_two.mp ht))
  have hk : 3 ≤ k := by unfold k; omega
  have hdk : d ≤ 2 * k - 3 := by unfold k; omega
  have ht := free_of_bound G 3 (hc.trans_lt (by norm_num))
  change G.Colorable k
  by_contra bad
  obtain ⟨W, fin, F, tri, deg, fail, del⟩ := critical G k d ht hd bad
  let _ : Finite W := fin
  apply fail
  apply rest F k hk tri (deg.trans (by exact_mod_cast hdk)) _ _ del
  · intro v
    let S := ((F.neighborSet v ∪ {v})ᶜ : Set W)
    have tri' : (F.induce S).CliqueFree 3 := (F.cliqueFree_induce_iff S 3).2 tri.cliqueFreeOn
    have rem : ¬ (F.induce S).Colorable (k - 1) := by
      intro paint
      have good := star F (k - 1) v tri (by omega) paint
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at good
      exact fail good
    have bound := sizeBound @star (F.induce S) (k - 1) tri' (by omega) rem
    rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at bound
    exact ⟨bound, sparseVertex (F.induce S) tri' (fun c => rem (c.mono (by omega)))⟩
  · exact fun v => le_of_not_gt fun h => fail (low F k v h (del v))
  · exact fun v u ne sub => fail (twin F k v u ne sub (del v))

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R1
