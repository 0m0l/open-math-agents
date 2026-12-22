import OMAReductions.R_opg_3_edge_coloring_conjecture_R2
import Mathlib

/-!
# Reduction R1 of `opg-3-edge-coloring-conjecture.R2.H2`: the Kempe-chain criterion

The open leaf `R2.H2` is the `3`-edge-colouring conjecture (`4`-flow form) for connected loopless
non-Hamiltonian cubic multigraphs. This file proves unconditionally a criterion that generalizes
the Hamiltonian case `R2.H1`:

**Kempe-chain criterion.** Let `G` be a loopless cubic multigraph with a proper `3`-edge-colouring
`c`, and let `e₀ = uv` be an edge such that `u` and `v` are joined by a path avoiding the colour
`c e₀` (i.e. `e₀` is a chord of a Kempe cycle of the two other colours). Then `G - e₀` has a
nowhere-zero `4`-flow.

Proof. Let `k = c e₀`. At every vertex each colour occurs exactly once, so every colour class
has odd degree everywhere. Let `A` be the set of edges of colour `≠ k`; it is even (degree `2`).
Walking along the `u`-`v` path and toggling its edges, starting from the colour class `k + 1`,
gives a set `P` of edges of colour `≠ k` whose degree parity is `1 + [w = u] + [w = v]`. Then
`B = (colour class k minus e₀) ∪ P` is even. Orienting the even sets `A` and `B` gives
conservative `{-1,0,1}`-valued flows `g_A`, `g_B` supported on `A`, `B`, and `f = 2 g_A + g_B`
vanishes exactly on `e₀` and takes values in `{±1, ±2, ±3}` elsewhere.

The remaining instances split into:
* `H1` (open core): connected loopless non-Hamiltonian cubic multigraphs with a nowhere-zero
  `4`-flow and a proper `3`-edge-colouring, such that no proper `3`-edge-colouring has an edge
  whose endpoints are joined in the Kempe graph of the two other colours;
* `H2` (classical): every loopless cubic multigraph with a nowhere-zero `4`-flow has a proper
  `3`-edge-colouring.
-/

namespace OMA.R_opg_3_edge_coloring_conjecture_R2_H2_R1

open OMA.S_opg_3_edge_coloring_conjecture

/-- Open core: connected loopless non-Hamiltonian cubic multigraphs (even order `≥ 4`) with a
nowhere-zero `4`-flow and a proper `3`-edge-colouring, in which no proper `3`-edge-colouring has
an edge whose endpoints are joined by a path avoiding that edge's colour. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → ¬ (underlying src tgt).IsHamiltonian →
    4 ≤ Fintype.card V → Even (Fintype.card V) →
    (∀ e : E, src e ≠ tgt e) →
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

/-- Classical: a loopless cubic multigraph with a nowhere-zero `4`-flow is `3`-edge-colourable. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (∀ e : E, src e ≠ tgt e) →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
      ∃ c : E → Fin 3, (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂)

section Kempe

variable {V E : Type} [DecidableEq V]

lemma cons_of_inc [Fintype E] (src tgt : E → V) (g : E → ℤ)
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

lemma trail [DecidableEq E] (src tgt : E → V) (S : Finset E) (a b : V)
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
lemma orient [Fintype E] [DecidableEq E] (src tgt : E → V) (S : Finset E)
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
lemma class_odd [Fintype E] (src tgt : E → V) (hloop : ∀ e : E, src e ≠ tgt e)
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
lemma all_odd [Fintype E] (src tgt : E → V)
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
lemma walk_par [Fintype E] [DecidableEq E] (src tgt : E → V) (c : E → Fin 3) (k : Fin 3)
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
theorem kempe_case [Fintype V] [Fintype E] (src tgt : E → V) (hloop : ∀ e : E, src e ≠ tgt e)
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

theorem main : H1 → H2 → OMA.R_opg_3_edge_coloring_conjecture_R2.H2 := by
  intro h1 h2 V E _ _ _ src tgt hconn hnham h4 heven hloop hdeg hflow
  have hcol := h2 V E src tgt hloop hdeg hflow
  by_cases hk : ∃ c : E → Fin 3, (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂) ∧
      ∃ e : E, (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ (c e) ∧ src d = u₁ ∧ tgt d = u₂).Reachable (src e) (tgt e)
  · obtain ⟨c, hc, e, hr⟩ := hk
    exact ⟨e, kempe_case src tgt hloop hdeg c hc e hr⟩
  · refine h1 V E src tgt hconn hnham h4 heven hloop hdeg hflow hcol ?_
    intro c hc e hr
    exact hk ⟨c, hc, e, hr⟩

end OMA.R_opg_3_edge_coloring_conjecture_R2_H2_R1
