import OMAStatements.S_opg_3_edge_coloring_conjecture
import Mathlib

/-!
# Reduction R4 of the 3-edge-colouring conjecture (4-flow form): Kempe chords, digons, triangles

Let `G` be a finite connected cubic multigraph on more than two vertices with a nowhere-zero
`4`-flow. This file proves the following unconditionally.

1. `|V|` is even and at least `4`, and `G` has no loop (handshaking and flow conservation).
2. `G` has a proper `3`-edge-colouring: the odd-valued edges of the flow form a `2`-factor, and
   an orientation of it splits the odd edges into two colour classes by their residue mod `4`.
3. **Kempe-chain criterion.** If, for some proper `3`-edge-colouring `c`, some edge `e₀ = uv`
   has its ends joined by a path avoiding the colour `c e₀`, then `G - e₀` has a nowhere-zero
   `4`-flow (sum of twice an orientation of the even set of the other two colours and an
   orientation of the even set obtained from the class of `e₀` by toggling along the path).
4. If `G` has two parallel edges, or a triangle in its underlying simple graph, then every
   proper `3`-edge-colouring has such a Kempe chord, so the conjecture holds for `G`.

What remains is the case of simple triangle-free graphs in which no proper `3`-edge-colouring
has a Kempe chord. It is split according to whether the underlying graph contains a `4`-cycle:
* `H1`: girth exactly `4`;
* `H2`: girth at least `5`.
-/

namespace OMA.R_opg_3_edge_coloring_conjecture_R4

open OMA.S_opg_3_edge_coloring_conjecture

/-- Open remainder, girth `4`: connected simple triangle-free cubic graphs (even order `≥ 4`)
with a nowhere-zero `4`-flow and a `4`-cycle, in which no proper `3`-edge-colouring has an edge
whose ends are joined by a path avoiding the colour of that edge. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → 4 ≤ Fintype.card V → Even (Fintype.card V) →
    (∀ e : E, src e ≠ tgt e) →
    (∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ¬ ((src e₁ = src e₂ ∧ tgt e₁ = tgt e₂) ∨ (src e₁ = tgt e₂ ∧ tgt e₁ = src e₂))) →
    (∀ a b c : V, (underlying src tgt).Adj a b → (underlying src tgt).Adj b c →
      ¬ (underlying src tgt).Adj c a) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ (underlying src tgt).Adj a b ∧
      (underlying src tgt).Adj b c ∧ (underlying src tgt).Adj c d ∧ (underlying src tgt).Adj d a) →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
    (∃ c : E → Fin 3, (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂)) →
    (∀ c : E → Fin 3, (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂) →
      ∀ e : E, ¬ (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ (c e) ∧ src d = u₁ ∧ tgt d = u₂).Reachable (src e) (tgt e)) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f

/-- Open remainder, girth `≥ 5`: as `H1`, but the underlying graph has no `4`-cycle. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → 4 ≤ Fintype.card V → Even (Fintype.card V) →
    (∀ e : E, src e ≠ tgt e) →
    (∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ¬ ((src e₁ = src e₂ ∧ tgt e₁ = tgt e₂) ∨ (src e₁ = tgt e₂ ∧ tgt e₁ = src e₂))) →
    (∀ a b c : V, (underlying src tgt).Adj a b → (underlying src tgt).Adj b c →
      ¬ (underlying src tgt).Adj c a) →
    (¬ ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ (underlying src tgt).Adj a b ∧
      (underlying src tgt).Adj b c ∧ (underlying src tgt).Adj c d ∧ (underlying src tgt).Adj d a) →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
    (∃ c : E → Fin 3, (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂)) →
    (∀ c : E → Fin 3, (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂) →
      ∀ e : E, ¬ (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ (c e) ∧ src d = u₁ ∧ tgt d = u₂).Reachable (src e) (tgt e)) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f

section Basic

private theorem card_four_and_even_of_cubic {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (hcard : 2 < Fintype.card V)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) :
    4 ≤ Fintype.card V ∧ Even (Fintype.card V) := by
  have hshake : Fintype.card V * 3 = 2 * Fintype.card E := by
    calc
      Fintype.card V * 3
        = ∑ _v : V, 3 := by simp
      _ = ∑ v : V, ((Finset.univ.filter fun e => src e = v).card +
            (Finset.univ.filter fun e => tgt e = v).card) := by
          refine Finset.sum_congr rfl fun v _ => (hdeg v).symm
      _ = (∑ v : V, (Finset.univ.filter fun e => src e = v).card) +
            (∑ v : V, (Finset.univ.filter fun e => tgt e = v).card) :=
          Finset.sum_add_distrib
      _ = (Finset.univ : Finset E).card + (Finset.univ : Finset E).card := by
          rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
            ← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
      _ = 2 * Fintype.card E := by simp [two_mul]
  refine ⟨by omega, ⟨Fintype.card V / 2, by omega⟩⟩

/-- Any finite cubic multigraph with a nowhere-zero 4-flow is loopless. -/
private theorem loopless_of_cubic_and_flow {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (hflow : ∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) :
    ∀ e : E, src e ≠ tgt e := by
  classical
  rcases hflow with ⟨f, hnz, hcons⟩
  intro e₀ hloop
  set v : V := tgt e₀
  set S : Finset E := Finset.univ.filter fun e => src e = v
  set T : Finset E := Finset.univ.filter fun e => tgt e = v
  have heS : e₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hloop⟩
  have heT : e₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hScard : (S.erase e₀).card + 1 = S.card := Finset.card_erase_add_one heS
  have hTcard : (T.erase e₀).card + 1 = T.card := Finset.card_erase_add_one heT
  have hdegv : S.card + T.card = 3 := hdeg v
  have herase_card : (S.erase e₀).card + (T.erase e₀).card = 1 := by omega
  have hsumT : (∑ e ∈ T.erase e₀, f e) + f e₀ = ∑ e ∈ T, f e :=
    Finset.sum_erase_add T f heT
  have hsumS : (∑ e ∈ S.erase e₀, f e) + f e₀ = ∑ e ∈ S, f e :=
    Finset.sum_erase_add S f heS
  have hbal : ∑ e ∈ T.erase e₀, f e = ∑ e ∈ S.erase e₀, f e := by
    have hcv : ∑ e ∈ T, f e = ∑ e ∈ S, f e := hcons v
    linarith
  have hcases : ((S.erase e₀).card = 1 ∧ (T.erase e₀).card = 0) ∨
      ((S.erase e₀).card = 0 ∧ (T.erase e₀).card = 1) := by omega
  rcases hcases with ⟨hS1, hT0⟩ | ⟨hS0, hT1⟩
  · obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp hS1
    have hTe : T.erase e₀ = ∅ := Finset.card_eq_zero.mp hT0
    rw [hTe, he₁, Finset.sum_empty, Finset.sum_singleton] at hbal
    have hpos := (hnz e₁).1
    rw [← hbal, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  · obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp hT1
    have hSe : S.erase e₀ = ∅ := Finset.card_eq_zero.mp hS0
    rw [hSe, he₁, Finset.sum_empty, Finset.sum_singleton] at hbal
    have hpos := (hnz e₁).1
    rw [hbal, abs_zero] at hpos
    exact lt_irrefl 0 hpos
end Basic

section Kempe

variable {V E : Type} [DecidableEq V]

private theorem cons_of_inc [Fintype E] (src tgt : E → V) (g : E → ℤ)
    (h : ∀ v, (∑ e : E, ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0)) * g e) = 0) : IsConservative src tgt g := by
  intro v
  have h1 : (∑ e : E, ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0)) * g e) =
      (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), g e) -
        ∑ e ∈ Finset.univ.filter (fun e => src e = v), g e := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  have := h v
  linarith

private theorem trail [DecidableEq E] (src tgt : E → V) (S : Finset E) (a b : V)
    (par : ∀ v, (∑ e ∈ S, ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0))) % 2 = ((if b = v then (1 : ℤ) else 0) - (if a = v then (1 : ℤ) else 0)) % 2) :
    ∃ g : E → ℤ, (∀ e, if e ∈ S then |g e| = 1 else g e = 0) ∧
      ∀ v, (∑ e ∈ S, ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0)) * g e) = (if b = v then (1 : ℤ) else 0) - (if a = v then (1 : ℤ) else 0) := by
  induction S using Finset.strongInductionOn generalizing a b with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · have pick : ∃ e ∈ S, ∃ k : ℤ, ∃ c d : V, (k = 1 ∨ k = -1) ∧
          ∀ v, (if b = v then (1 : ℤ) else 0) - (if a = v then (1 : ℤ) else 0) = ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0)) * k + ((if d = v then (1 : ℤ) else 0) - (if c = v then (1 : ℤ) else 0)) := by
        by_cases hab : a = b
        · subst b
          obtain ⟨e, he⟩ := hs
          exact ⟨e, he, 1, tgt e, src e, Or.inl rfl, fun v => by ring⟩
        · have hin : ∃ e ∈ S, src e = a ∨ tgt e = a := by
            by_contra! h
            have hzero : (∑ e ∈ S, ((if tgt e = a then (1 : ℤ) else 0) - (if src e = a then (1 : ℤ) else 0))) = 0 := by
              apply Finset.sum_eq_zero
              intro e he
              simp [(h e he).1, (h e he).2]
            have ha := par a
            simp [hzero, Ne.symm hab] at ha
          obtain ⟨e, he, heq | heq⟩ := hin
          · exact ⟨e, he, 1, tgt e, b, Or.inl rfl, fun v => by rw [heq]; ring⟩
          · exact ⟨e, he, -1, src e, b, Or.inr rfl, fun v => by rw [heq]; ring⟩
      obtain ⟨e, he, k, c, d, hk, step⟩ := pick
      have par' : ∀ v, (∑ x ∈ S.erase e, ((if tgt x = v then (1 : ℤ) else 0) - (if src x = v then (1 : ℤ) else 0))) % 2 = ((if d = v then (1 : ℤ) else 0) - (if c = v then (1 : ℤ) else 0)) % 2 := by
        intro v
        have h := par v
        rw [← Finset.sum_erase_add _ _ he, step v] at h
        rcases hk with rfl | rfl <;> simp only [mul_one, mul_neg] at h <;> omega
      obtain ⟨g, hg, hnet⟩ := ih _ (Finset.erase_ssubset he) c d par'
      let h (x : E) : ℤ := if x = e then k else g x
      refine ⟨h, ?_, ?_⟩
      · intro x
        by_cases hx : x = e
        · subst x
          rcases hk with rfl | rfl <;> simp [h, he]
        · simpa [h, hx] using hg x
      · intro v
        rw [← Finset.sum_erase_add _ _ he]
        have heq : (∑ x ∈ S.erase e, ((if tgt x = v then (1 : ℤ) else 0) - (if src x = v then (1 : ℤ) else 0)) * h x) =
            ∑ x ∈ S.erase e, ((if tgt x = v then (1 : ℤ) else 0) - (if src x = v then (1 : ℤ) else 0)) * g x := by
          apply Finset.sum_congr rfl
          intro x hx
          simp [h, (Finset.mem_erase.mp hx).1]
        rw [heq, hnet, step v]
        simp [h, add_comm]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at par ⊢
      have hab : a = b := by
        by_contra h
        have h' := par a
        simp [Ne.symm h] at h'
      subst b
      exact ⟨fun _ => 0, by simp, by simp⟩

/-- Every even edge set carries a conservative `{-1, 0, 1}`-flow supported exactly on it. -/
private theorem orient [Fintype E] [DecidableEq E] (src tgt : E → V) (S : Finset E)
    (heven : ∀ v, (∑ e ∈ S, ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0))) % 2 = 0) :
    ∃ g : E → ℤ, IsConservative src tgt g ∧ ∀ e, if e ∈ S then |g e| = 1 else g e = 0 := by
  by_cases hs : S.Nonempty
  · obtain ⟨e, he⟩ := hs
    obtain ⟨g, hg, hb⟩ := trail src tgt S (src e) (src e) (by simpa using heven)
    refine ⟨g, cons_of_inc src tgt g fun v => ?_, hg⟩
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => ?_)]
    · simpa using hb v
    · have h₀ := hg x
      simp [hx] at h₀
      simp [h₀]
  · refine ⟨fun _ => 0, fun _ => by simp, ?_⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- In a loopless cubic multigraph with a proper `3`-edge-colouring, every colour class has odd
degree at every vertex. -/
private theorem class_odd [Fintype E] (src tgt : E → V) (hloop : ∀ e : E, src e ≠ tgt e)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (c : E → Fin 3) (hc : (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂)) (k : Fin 3) (w : V) :
    (∑ e ∈ Finset.univ.filter (fun e => c e = k), ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0))) % 2 = 1 := by
  classical
  set I : Finset E := Finset.univ.filter (fun e => src e = w ∨ tgt e = w) with hIdef
  have hIu : I = (Finset.univ.filter fun e => src e = w) ∪
      (Finset.univ.filter fun e => tgt e = w) := by
    ext e
    simp [I]
  have hI : I.card = 3 := by
    rw [hIu, Finset.card_union_of_disjoint]
    · exact hdeg w
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hloop e (h1.trans h2.symm)
  have hinj : Set.InjOn c I := by
    intro d₁ h₁ d₂ h₂ heq
    by_contra hne
    refine hc d₁ d₂ hne ?_ heq
    rw [Finset.mem_coe] at h₁ h₂
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact Or.inl (h₁.trans h₂.symm)
    · exact Or.inr (Or.inl (h₁.trans h₂.symm))
    · exact Or.inr (Or.inr (Or.inl (h₁.trans h₂.symm)))
    · exact Or.inr (Or.inr (Or.inr (h₁.trans h₂.symm)))
  have himg : I.image c = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hI]
    simp
  have hkmem : k ∈ I.image c := by
    rw [himg]
    exact Finset.mem_univ k
  obtain ⟨e, heI, hek⟩ := Finset.mem_image.mp hkmem
  have hsum : (∑ x ∈ Finset.univ.filter (fun e => c e = k), ((if tgt x = w then (1 : ℤ) else 0) - (if src x = w then (1 : ℤ) else 0))) =
      ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0)) := by
    rw [Finset.sum_eq_single e]
    · intro x hx hxe
      have hxI : x ∉ I := fun hxI =>
        hxe (hinj hxI heI ((Finset.mem_filter.mp hx).2.trans hek.symm))
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hxI
      simp [hxI.1, hxI.2]
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hek⟩) h
  rw [hsum]
  simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at heI
  rcases heI with h | h
  · have h' : tgt e ≠ w := fun h' => hloop e (h.trans h'.symm)
    simp [h, h']
  · have h' : src e ≠ w := fun h' => hloop e (h'.trans h.symm)
    simp [h, h']

/-- In a cubic multigraph the total signed incidence at each vertex is odd. -/
private theorem all_odd [Fintype E] (src tgt : E → V)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) (w : V) :
    (∑ e : E, ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0))) % 2 = 1 := by
  have h1 : (∑ e : E, ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0))) =
      ((Finset.univ.filter fun e => tgt e = w).card : ℤ) -
        (Finset.univ.filter fun e => src e = w).card := by
    simp only [Finset.sum_sub_distrib, Finset.sum_boole]
  have h2 := hdeg w
  rw [h1]
  omega

/-- Walking along a Kempe path and toggling its edges shifts the degree parity of an edge set
by the endpoints of the walk. -/
private theorem walk_par [Fintype E] [DecidableEq E] (src tgt : E → V) (c : E → Fin 3) (k : Fin 3)
    {x y : V} (p : (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ k ∧ src d = u₁ ∧ tgt d = u₂).Walk x y) :
    ∀ Q : Finset E, (∀ d ∈ Q, c d ≠ k) → ∃ P : Finset E, (∀ d ∈ P, c d ≠ k) ∧
      ∀ w, (∑ d ∈ P, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) % 2 =
        ((∑ d ∈ Q, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) + (if y = w then (1 : ℤ) else 0) - (if x = w then (1 : ℤ) else 0)) % 2 := by
  induction p with
  | nil =>
    intro Q hQ
    exact ⟨Q, hQ, fun w => by ring_nf⟩
  | @cons x z y hadj p ih =>
    intro Q hQ
    obtain ⟨d, hdk, hdinc⟩ : ∃ d, c d ≠ k ∧ ∀ w, (((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) % 2 = ((if z = w then (1 : ℤ) else 0) - (if x = w then (1 : ℤ) else 0)) % 2 := by
      rw [SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with ⟨d, hdk, hs, ht⟩ | ⟨d, hdk, hs, ht⟩
      · exact ⟨d, hdk, fun w => by simp [hs, ht]⟩
      · refine ⟨d, hdk, fun w => ?_⟩
        simp only [hs, ht]
        omega
    let Q' : Finset E := if d ∈ Q then Q.erase d else insert d Q
    have hQ' : ∀ e ∈ Q', c e ≠ k := by
      intro e he
      by_cases hd : d ∈ Q
      · simp only [Q', hd, if_true] at he
        exact hQ e (Finset.mem_of_mem_erase he)
      · simp only [Q', hd, if_false, Finset.mem_insert] at he
        rcases he with rfl | he
        · exact hdk
        · exact hQ e he
    have hsumQ' : ∀ w, (∑ e ∈ Q', ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0))) % 2 =
        ((∑ e ∈ Q, ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0))) + (if z = w then (1 : ℤ) else 0) - (if x = w then (1 : ℤ) else 0)) % 2 := by
      intro w
      have hw := hdinc w
      by_cases hd : d ∈ Q
      · have h1 := Finset.sum_erase_add Q (fun e => ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0))) hd
        simp only [Q', hd, if_true]
        omega
      · have h1 := Finset.sum_insert (f := fun e => ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0))) hd
        simp only [Q', hd, if_false]
        omega
    obtain ⟨P, hP, hPsum⟩ := ih Q' hQ'
    refine ⟨P, hP, fun w => ?_⟩
    have h1 := hPsum w
    have h2 := hsumQ' w
    omega

/-- **Kempe-chain criterion.** If, for a proper `3`-edge-colouring of a loopless cubic
multigraph, the endpoints of an edge `e₀` are joined by a path avoiding the colour of `e₀`,
then `G - e₀` has a nowhere-zero `4`-flow. -/
private theorem kempe_case [Fintype V] [Fintype E] (src tgt : E → V) (hloop : ∀ e : E, src e ≠ tgt e)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (c : E → Fin 3) (hc : (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂)) (e₀ : E)
    (hr : (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ (c e₀) ∧ src d = u₁ ∧ tgt d = u₂).Reachable (src e₀) (tgt e₀)) :
    ∃ f : E → ℤ, f e₀ = 0 ∧ (∀ d, d ≠ e₀ → 0 < |f d| ∧ |f d| < 4) ∧
      IsConservative src tgt f := by
  classical
  set k : Fin 3 := c e₀ with hkdef
  have hk1 : k + 1 ≠ k := by
    have : ∀ j : Fin 3, j + 1 ≠ j := by decide
    exact this k
  obtain ⟨p⟩ := hr
  obtain ⟨P, hP, hPsum⟩ := walk_par src tgt c k p (Finset.univ.filter fun d => c d = k + 1)
    (fun d hd => by
      rw [(Finset.mem_filter.mp hd).2]
      exact hk1)
  -- the even set `A` of edges of colour `≠ k`
  set A : Finset E := Finset.univ.filter fun d => c d ≠ k with hAdef
  have hAeven : ∀ w, (∑ d ∈ A, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) % 2 = 0 := by
    intro w
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun d => c d = k)
      (fun d => ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0)))
    have h2 := class_odd src tgt hloop hdeg c hc k w
    have h3 := all_odd src tgt hdeg w
    have h4 : (∑ d ∈ A, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) =
        ∑ d ∈ Finset.univ.filter (fun d => ¬ c d = k), ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0)) := rfl
    omega
  -- the even set `B = (colour class k minus e₀) ∪ P`
  set M : Finset E := (Finset.univ.filter fun d => c d = k).erase e₀ with hMdef
  have he₀k : e₀ ∈ Finset.univ.filter (fun d => c d = k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hMP : Disjoint M P := by
    rw [Finset.disjoint_left]
    intro d hdM hdP
    exact hP d hdP (Finset.mem_filter.mp (Finset.mem_of_mem_erase hdM)).2
  set B : Finset E := M ∪ P with hBdef
  have hBeven : ∀ w, (∑ d ∈ B, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) % 2 = 0 := by
    intro w
    have h1 : (∑ d ∈ B, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) =
        (∑ d ∈ M, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) + ∑ d ∈ P, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0)) :=
      Finset.sum_union hMP
    have h2 : (∑ d ∈ M, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) + ((if tgt e₀ = w then (1 : ℤ) else 0) - (if src e₀ = w then (1 : ℤ) else 0)) =
        ∑ d ∈ Finset.univ.filter (fun d => c d = k), ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0)) :=
      Finset.sum_erase_add _ _ he₀k
    have h3 := class_odd src tgt hloop hdeg c hc k w
    have h4 := class_odd src tgt hloop hdeg c hc (k + 1) w
    have h5 := hPsum w
    have h6 : ((if tgt e₀ = w then (1 : ℤ) else 0) - (if src e₀ = w then (1 : ℤ) else 0)) = (if (tgt e₀) = w then (1 : ℤ) else 0) - (if (src e₀) = w then (1 : ℤ) else 0) := rfl
    omega
  obtain ⟨gA, hgAc, hgA⟩ := orient src tgt A hAeven
  obtain ⟨gB, hgBc, hgB⟩ := orient src tgt B hBeven
  have he₀A : e₀ ∉ A := by simp [A, hkdef]
  have he₀B : e₀ ∉ B := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · simp [M] at h
    · exact hP e₀ h rfl
  refine ⟨fun d => 2 * gA d + gB d, ?_, ?_, ?_⟩
  · have h1 := hgA e₀
    have h2 := hgB e₀
    simp only [he₀A, he₀B, if_false] at h1 h2
    simp [h1, h2]
  · intro d hd
    show 0 < |2 * gA d + gB d| ∧ |2 * gA d + gB d| < 4
    have hB01 : gB d = 0 ∨ gB d = 1 ∨ gB d = -1 := by
      have h := hgB d
      split_ifs at h
      · rcases abs_eq (zero_le_one' ℤ) |>.mp h with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
      · exact Or.inl h
    by_cases hdk : c d = k
    · have hdA : d ∉ A := by simp [A, hdk]
      have hdB : d ∈ B :=
        Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hd, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hdk⟩⟩)
      have h1 := hgA d
      have h2 := hgB d
      simp only [hdA, hdB, if_false, if_true] at h1 h2
      rw [h1]
      simp [h2]
    · have hdA : d ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdk⟩
      have h1 := hgA d
      simp only [hdA, if_true] at h1
      rcases abs_eq (zero_le_one' ℤ) |>.mp h1 with ha | ha <;>
        rcases hB01 with hb | hb | hb <;> rw [ha, hb] <;> norm_num
  · intro v
    have h1 := hgAc v
    have h2 := hgBc v
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2]

end Kempe
private theorem pair_ne (fa fb fc ga gb gc ea eb ec : ℤ) (hea : ea = 1 ∨ ea = -1)
    (heb : eb = 1 ∨ eb = -1) (hec : ec = 1 ∨ ec = -1)
    (hfa : fa ≠ 0 ∧ -4 < fa ∧ fa < 4) (hfb : fb ≠ 0 ∧ -4 < fb ∧ fb < 4)
    (hfc : fc ≠ 0 ∧ -4 < fc ∧ fc < 4)
    (hga : (fa % 2 = 1 ∧ (ga = 1 ∨ ga = -1)) ∨ (fa % 2 = 0 ∧ ga = 0))
    (hgb : (fb % 2 = 1 ∧ (gb = 1 ∨ gb = -1)) ∨ (fb % 2 = 0 ∧ gb = 0))
    (hgc : (fc % 2 = 1 ∧ (gc = 1 ∨ gc = -1)) ∨ (fc % 2 = 0 ∧ gc = 0))
    (hf : ea * fa + eb * fb + ec * fc = 0) (hg : ea * ga + eb * gb + ec * gc = 0) :
    (if fa % 2 = 0 then (0 : Fin 3) else if (ga * fa) % 4 = 1 then 1 else 2) ≠
      (if fb % 2 = 0 then (0 : Fin 3) else if (gb * fb) % 4 = 1 then 1 else 2) := by
  rcases hga with ⟨hpa, rfl | rfl⟩ | ⟨hpa, rfl⟩ <;>
  rcases hgb with ⟨hpb, rfl | rfl⟩ | ⟨hpb, rfl⟩ <;>
  rcases hgc with ⟨hpc, rfl | rfl⟩ | ⟨hpc, rfl⟩ <;>
  rcases hea with rfl | rfl <;> rcases heb with rfl | rfl <;> rcases hec with rfl | rfl <;>
  first
  | (exfalso; omega)
  | (split_ifs <;> first | decide | (exfalso; omega))

private theorem flow_col :
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (∀ e : E, src e ≠ tgt e) →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
      ∃ c : E → Fin 3, (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂) := by
  intro V E _ _ _ src tgt hloop hdeg hflow
  classical
  obtain ⟨f, hf, hcons⟩ := hflow
  -- conservation in incidence form
  have hinc : ∀ h : E → ℤ, IsConservative src tgt h → ∀ v : V,
      (∑ e : E, ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0)) *
        h e) = 0 := by
    intro h hh v
    have h1 : (∑ e : E, ((if tgt e = v then (1 : ℤ) else 0) -
          (if src e = v then (1 : ℤ) else 0)) * h e) =
        (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), h e) -
          ∑ e ∈ Finset.univ.filter (fun e => src e = v), h e := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    rw [h1, hh v, sub_self]
  -- the three edges at a vertex
  have htri : ∀ x : V, ∃ a b c : E, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Finset.univ.filter (fun e => src e = x ∨ tgt e = x) = {a, b, c} := by
    intro x
    apply Finset.card_eq_three.mp
    have hu : Finset.univ.filter (fun e => src e = x ∨ tgt e = x) =
        (Finset.univ.filter fun e => src e = x) ∪ (Finset.univ.filter fun e => tgt e = x) := by
      ext e
      simp
    rw [hu, Finset.card_union_of_disjoint]
    · exact hdeg x
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hloop e (h1.trans h2.symm)
  -- sums of functions supported on the incident edges
  have hsum3 : ∀ (x : V) (a b c : E), a ≠ b → a ≠ c → b ≠ c →
      Finset.univ.filter (fun e => src e = x ∨ tgt e = x) = {a, b, c} →
      ∀ φ : E → ℤ, (∀ e, ¬ (src e = x ∨ tgt e = x) → φ e = 0) →
        ∑ e : E, φ e = φ a + φ b + φ c := by
    intro x a b c hab hac hbc hS φ hφ
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter
      (fun e => src e = x ∨ tgt e = x))) (fun e _ he => hφ e (by simpa using he)), hS,
      Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
  -- incidence values
  have hincval : ∀ (x : V) (e : E), (src e = x ∨ tgt e = x) →
      ((if tgt e = x then (1 : ℤ) else 0) - (if src e = x then (1 : ℤ) else 0) = 1 ∨
        (if tgt e = x then (1 : ℤ) else 0) - (if src e = x then (1 : ℤ) else 0) = -1) := by
    intro x e he
    rcases he with he | he
    · have : tgt e ≠ x := fun h' => hloop e (he.trans h'.symm)
      right
      simp [he, this]
    · have : src e ≠ x := fun h' => hloop e (h'.trans he.symm)
      left
      simp [he, this]
  have hinczero : ∀ (x : V) (e : E), ¬ (src e = x ∨ tgt e = x) →
      (if tgt e = x then (1 : ℤ) else 0) - (if src e = x then (1 : ℤ) else 0) = 0 := by
    intro x e he
    simp only [not_or] at he
    simp [he.1, he.2]
  have hfb : ∀ d, f d ≠ 0 ∧ -4 < f d ∧ f d < 4 := by
    intro d
    obtain ⟨h1, h2⟩ := hf d
    refine ⟨abs_pos.mp h1, ?_, ?_⟩ <;> [linarith [neg_abs_le (f d)]; linarith [le_abs_self (f d)]]
  -- the odd edges form an even edge set
  set F : Finset E := Finset.univ.filter (fun d => f d % 2 = 1) with hFdef
  have hFeven : ∀ v, (∑ e ∈ F, ((if tgt e = v then (1 : ℤ) else 0) -
      (if src e = v then (1 : ℤ) else 0))) % 2 = 0 := by
    intro x
    obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := htri x
    have hmem : ∀ e, e = a ∨ e = b ∨ e = c → (src e = x ∨ tgt e = x) := by
      intro e he
      have : e ∈ ({a, b, c} : Finset E) := by simp [he]
      rw [← hS] at this
      simpa using this
    have hF1 := hsum3 x a b c hab hac hbc hS
      (fun e => if f e % 2 = 1 then ((if tgt e = x then (1 : ℤ) else 0) -
        (if src e = x then (1 : ℤ) else 0)) else 0)
      (fun e he => by simp only [hinczero x e he, ite_self])
    have hF2 := hsum3 x a b c hab hac hbc hS
      (fun e => ((if tgt e = x then (1 : ℤ) else 0) - (if src e = x then (1 : ℤ) else 0)) * f e)
      (fun e he => by simp only [hinczero x e he, zero_mul])
    rw [hinc f hcons x] at hF2
    rw [Finset.sum_filter, hF1]
    have ha := hincval x a (hmem a (Or.inl rfl))
    have hb := hincval x b (hmem b (Or.inr (Or.inl rfl)))
    have hc := hincval x c (hmem c (Or.inr (Or.inr rfl)))
    have hfa := hfb a
    have hfb' := hfb b
    have hfc := hfb c
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      rw [ha, hb, hc] at hF2 ⊢ <;> split_ifs <;> omega
  obtain ⟨g, hgcons, hgsupp⟩ :=
    orient src tgt F hFeven
  have hgval : ∀ d, (f d % 2 = 1 ∧ (g d = 1 ∨ g d = -1)) ∨ (f d % 2 = 0 ∧ g d = 0) := by
    intro d
    have h := hgsupp d
    by_cases hd : f d % 2 = 1
    · have hdF : d ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
      simp only [hdF, if_true] at h
      exact Or.inl ⟨hd, (abs_eq (zero_le_one' ℤ)).mp h⟩
    · have hdF : d ∉ F := fun h' => hd (Finset.mem_filter.mp h').2
      simp only [hdF, if_false] at h
      exact Or.inr ⟨by omega, h⟩
  refine ⟨fun d => if f d % 2 = 0 then (0 : Fin 3) else if (g d * f d) % 4 = 1 then 1 else 2,
    ?_⟩
  intro d₁ d₂ hne hshare
  obtain ⟨x, hx1, hx2⟩ : ∃ x, (src d₁ = x ∨ tgt d₁ = x) ∧ (src d₂ = x ∨ tgt d₂ = x) := by
    rcases hshare with h | h | h | h
    · exact ⟨src d₁, Or.inl rfl, Or.inl h.symm⟩
    · exact ⟨src d₁, Or.inl rfl, Or.inr h.symm⟩
    · exact ⟨tgt d₁, Or.inr rfl, Or.inl h.symm⟩
    · exact ⟨tgt d₁, Or.inr rfl, Or.inr h.symm⟩
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := htri x
  have hin : ∀ e, (src e = x ∨ tgt e = x) → e = a ∨ e = b ∨ e = c := by
    intro e he
    have : e ∈ Finset.univ.filter (fun e => src e = x ∨ tgt e = x) := by simpa using he
    rw [hS] at this
    simpa using this
  have hmem : ∀ e, e = a ∨ e = b ∨ e = c → (src e = x ∨ tgt e = x) := by
    intro e he
    have : e ∈ ({a, b, c} : Finset E) := by simp [he]
    rw [← hS] at this
    simpa using this
  have hF2 := hsum3 x a b c hab hac hbc hS
    (fun e => ((if tgt e = x then (1 : ℤ) else 0) - (if src e = x then (1 : ℤ) else 0)) * f e)
    (fun e he => by simp only [hinczero x e he, zero_mul])
  have hG2 := hsum3 x a b c hab hac hbc hS
    (fun e => ((if tgt e = x then (1 : ℤ) else 0) - (if src e = x then (1 : ℤ) else 0)) * g e)
    (fun e he => by simp only [hinczero x e he, zero_mul])
  rw [hinc f hcons x] at hF2
  rw [hinc g hgcons x] at hG2
  have ha := hincval x a (hmem a (Or.inl rfl))
  have hb := hincval x b (hmem b (Or.inr (Or.inl rfl)))
  have hc := hincval x c (hmem c (Or.inr (Or.inr rfl)))
  have Pab := pair_ne _ _ _ _ _ _ _ _ _ ha hb hc (hfb a) (hfb b) (hfb c) (hgval a) (hgval b)
    (hgval c) hF2.symm hG2.symm
  have Pac := pair_ne _ _ _ _ _ _ _ _ _ ha hc hb (hfb a) (hfb c) (hfb b) (hgval a) (hgval c)
    (hgval b) (by linarith) (by linarith)
  have Pbc := pair_ne _ _ _ _ _ _ _ _ _ hb hc ha (hfb b) (hfb c) (hfb a) (hgval b) (hgval c)
    (hgval a) (by linarith) (by linarith)
  show (if f d₁ % 2 = 0 then (0 : Fin 3) else if (g d₁ * f d₁) % 4 = 1 then 1 else 2) ≠
    (if f d₂ % 2 = 0 then (0 : Fin 3) else if (g d₂ * f d₂) % 4 = 1 then 1 else 2)
  rcases hin d₁ hx1 with rfl | rfl | rfl <;> rcases hin d₂ hx2 with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | exact Pab | exact Pab.symm | exact Pac | exact Pac.symm | exact Pbc | exact Pbc.symm


section Chords

variable {V E : Type}

/-- An edge whose colour differs from `k` is an edge of the Kempe graph avoiding `k`. -/
private theorem kadj (src tgt : E → V) (c : E → Fin 3) (k : Fin 3) (d : E) (hd : c d ≠ k)
    (x y : V) (hxy : x ≠ y) (hJ : (src d = x ∧ tgt d = y) ∨ (src d = y ∧ tgt d = x)) :
    (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ k ∧ src d = u₁ ∧ tgt d = u₂).Adj x y := by
  rw [SimpleGraph.fromRel_adj]
  refine ⟨hxy, ?_⟩
  rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨d, hd, h1, h2⟩
  · exact Or.inr ⟨d, hd, h1, h2⟩

private theorem edge_of_adj (src tgt : E → V) (a b : V) (h : (underlying src tgt).Adj a b) :
    a ≠ b ∧ ∃ d, (src d = a ∧ tgt d = b) ∨ (src d = b ∧ tgt d = a) := by
  unfold underlying at h
  rw [SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, ⟨d, h1, h2⟩ | ⟨d, h1, h2⟩⟩ := h
  · exact ⟨hne, d, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨hne, d, Or.inr ⟨h1, h2⟩⟩

private theorem eq_ends (src tgt : E → V) {x y p q : V} (d : E)
    (J1 : (src d = x ∧ tgt d = y) ∨ (src d = y ∧ tgt d = x))
    (J2 : (src d = p ∧ tgt d = q) ∨ (src d = q ∧ tgt d = p)) :
    (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  rcases J1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases J2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩
  · exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩

/-- Two parallel edges give a Kempe chord in every proper colouring. -/
private theorem digon_chord [DecidableEq V] (src tgt : E → V) (hloop : ∀ e : E, src e ≠ tgt e)
    (c : E → Fin 3) (hc : ∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂)
    (e₁ e₂ : E) (hne : e₁ ≠ e₂)
    (hp : (src e₁ = src e₂ ∧ tgt e₁ = tgt e₂) ∨ (src e₁ = tgt e₂ ∧ tgt e₁ = src e₂)) :
    (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ (c e₁) ∧ src d = u₁ ∧ tgt d = u₂).Reachable
      (src e₁) (tgt e₁) := by
  have hcol : c e₂ ≠ c e₁ := by
    refine (hc e₁ e₂ hne ?_).symm
    rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  refine SimpleGraph.Adj.reachable (kadj src tgt c (c e₁) e₂ hcol _ _ (hloop e₁) ?_)
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

/-- A triangle gives a Kempe chord in every proper colouring. -/
private theorem triangle_chord [DecidableEq V] (src tgt : E → V)
    (c : E → Fin 3) (hc : ∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂)
    (a b x : V) (hab : (underlying src tgt).Adj a b) (hbx : (underlying src tgt).Adj b x)
    (hxa : (underlying src tgt).Adj x a) :
    ∃ e : E, (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ (c e) ∧ src d = u₁ ∧ tgt d = u₂).Reachable
      (src e) (tgt e) := by
  obtain ⟨nab, d₁, J₁⟩ := edge_of_adj src tgt a b hab
  obtain ⟨nbx, d₂, J₂⟩ := edge_of_adj src tgt b x hbx
  obtain ⟨nxa, d₃, J₃⟩ := edge_of_adj src tgt x a hxa
  -- distinct edges sharing a vertex get distinct colours
  have c12 : c d₂ ≠ c d₁ := by
    refine (hc d₁ d₂ ?_ ?_).symm
    · rintro rfl
      rcases eq_ends src tgt d₁ J₁ J₂ with ⟨h, _⟩ | ⟨h, _⟩
      · exact nab h
      · exact nxa h.symm
    · rcases J₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases J₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inr (Or.inr (Or.inl (h2.trans h3.symm)))
      · exact Or.inr (Or.inr (Or.inr (h2.trans h4.symm)))
      · exact Or.inl (h1.trans h3.symm)
      · exact Or.inr (Or.inl (h1.trans h4.symm))
  have c13 : c d₃ ≠ c d₁ := by
    refine (hc d₁ d₃ ?_ ?_).symm
    · rintro rfl
      rcases eq_ends src tgt d₁ J₁ J₃ with ⟨h, _⟩ | ⟨_, h⟩
      · exact nxa h.symm
      · exact nbx h
    · rcases J₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases J₃ with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inr (Or.inl (h1.trans h4.symm))
      · exact Or.inl (h1.trans h3.symm)
      · exact Or.inr (Or.inr (Or.inr (h2.trans h4.symm)))
      · exact Or.inr (Or.inr (Or.inl (h2.trans h3.symm)))
  -- the path a — x — b avoids the colour of d₁
  have hr : (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ (c d₁) ∧ src d = u₁ ∧ tgt d = u₂).Reachable
      a b := by
    have h1 := kadj src tgt c (c d₁) d₃ c13 x a nxa J₃
    have h2 := kadj src tgt c (c d₁) d₂ c12 b x nbx J₂
    exact h1.symm.reachable.trans h2.symm.reachable
  refine ⟨d₁, ?_⟩
  rcases J₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hr
  · rw [h1, h2]; exact hr.symm

end Chords

theorem main : H1 → H2 → type_of% @OMA.S_opg_3_edge_coloring_conjecture.main := by
  intro h1 h2 V E _ _ _ src tgt hconn hcard hdeg hflow
  classical
  obtain ⟨hfour, heven⟩ := card_four_and_even_of_cubic src tgt hcard hdeg
  have hloop : ∀ e : E, src e ≠ tgt e := loopless_of_cubic_and_flow src tgt hdeg hflow
  have hcol := flow_col V E src tgt hloop hdeg hflow
  by_cases hk : ∃ c : E → Fin 3, (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂) ∧
      ∃ e : E, (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ (c e) ∧ src d = u₁ ∧ tgt d = u₂).Reachable (src e) (tgt e)
  · obtain ⟨c, hc, e, hr⟩ := hk
    exact ⟨e, kempe_case src tgt hloop hdeg c hc e hr⟩
  · have hnk : ∀ c : E → Fin 3, (∀ d₁ d₂ : E, d₁ ≠ d₂ →
        (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂) →
        ∀ e : E, ¬ (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ (c e) ∧ src d = u₁ ∧ tgt d = u₂).Reachable (src e) (tgt e) :=
      fun c hc e hr => hk ⟨c, hc, e, hr⟩
    obtain ⟨c₀, hc₀⟩ := hcol
    have hpar : ∀ e₁ e₂ : E, e₁ ≠ e₂ →
        ¬ ((src e₁ = src e₂ ∧ tgt e₁ = tgt e₂) ∨ (src e₁ = tgt e₂ ∧ tgt e₁ = src e₂)) :=
      fun e₁ e₂ hne hp => hnk c₀ hc₀ e₁ (digon_chord src tgt hloop c₀ hc₀ e₁ e₂ hne hp)
    have htri : ∀ a b x : V, (underlying src tgt).Adj a b → (underlying src tgt).Adj b x →
        ¬ (underlying src tgt).Adj x a := by
      intro a b x hab hbx hxa
      obtain ⟨e, hr⟩ := triangle_chord src tgt c₀ hc₀ a b x hab hbx hxa
      exact hnk c₀ hc₀ e hr
    by_cases h4 : ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ (underlying src tgt).Adj a b ∧
        (underlying src tgt).Adj b c ∧ (underlying src tgt).Adj c d ∧ (underlying src tgt).Adj d a
    · exact h1 V E src tgt hconn hfour heven hloop hpar htri h4 hdeg hflow ⟨c₀, hc₀⟩ hnk
    · exact h2 V E src tgt hconn hfour heven hloop hpar htri h4 hdeg hflow ⟨c₀, hc₀⟩ hnk

end OMA.R_opg_3_edge_coloring_conjecture_R4
