import OMAReductions.R_Erdos917_erdos_917_parts_ii_R1_H2_R1

/-
# Proof of `Erdos917.erdos_917.parts.ii.R1.H2.R1.H2`

Constructs 6-critical graphs on `n` vertices with `≥ n²/4 - O(n)` edges (Dirac 1952 + Hajós join
with `K₆`), proving that for every `m ≥ 1` and all sufficiently large `n`, there exists a
6-critical graph on `Fin n` satisfying `m * n^2 ≤ 2 * m * D + 4 * n^2` where `D` is the number
of ordered adjacent pairs.
-/

namespace OMA.P_Erdos917_erdos_917_parts_ii_R1_H2_R1_H2

open scoped Classical

section Critical

/-- A graph `G` on `V` is 6-critical (matching the exact four properties in `H2`). -/
private def IsSixCritical {V : Type*} (G : SimpleGraph V) : Prop :=
  (∀ v : V, ∃ w : V, G.Adj v w) ∧
  (¬ ∃ f : V → Fin 5, ∀ u v : V, G.Adj u v → f u ≠ f v) ∧
  (∃ f : V → Fin 6, ∀ u v : V, G.Adj u v → f u ≠ f v) ∧
  (∀ u v : V, G.Adj u v →
    ∃ f : V → Fin 5, ∀ x y : V, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y)

private lemma isSixCritical_transport {V W : Type*} (e : V ≃ W) {G : SimpleGraph V}
    (hG : IsSixCritical G) :
    IsSixCritical (G.comap e.symm) := by
  rcases hG with ⟨hdeg, hno5, ⟨f6, hf6⟩, hdel⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨v, hv⟩ := hdeg (e.symm w)
    exact ⟨e v, by simpa using hv⟩
  · rintro ⟨f, hf⟩
    apply hno5
    refine ⟨f ∘ e, fun u v huv => ?_⟩
    exact hf (e u) (e v) (by simpa using huv)
  · refine ⟨f6 ∘ e.symm, fun x y hxy => hf6 _ _ hxy⟩
  · intro u v huv
    obtain ⟨f, hf⟩ := hdel (e.symm u) (e.symm v) huv
    refine ⟨f ∘ e.symm, fun x y hxy hne => ?_⟩
    apply hf _ _ hxy
    intro heq
    apply hne
    have h1 := congrArg (Sym2.map e) heq
    simp only [Sym2.map_mk, Equiv.apply_symm_apply] at h1
    exact h1

private lemma directed_edges_transport {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (G : SimpleGraph V)
    [DecidablePred fun p : W × W => (G.comap e.symm).Adj p.1 p.2]
    [DecidablePred fun p : V × V => G.Adj p.1 p.2] :
    (Finset.univ.filter fun p : W × W => (G.comap e.symm).Adj p.1 p.2).card =
      (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).card := by
  refine Finset.card_bij (fun p _ => (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    have h1 : e.symm p₁.1 = e.symm p₂.1 := congrArg Prod.fst h
    have h2 : e.symm p₁.2 = e.symm p₂.2 := congrArg Prod.snd h
    exact Prod.ext (e.symm.injective h1) (e.symm.injective h2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(e q.1, e q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.comap_adj,
      Equiv.symm_apply_apply]
    exact hq

end Critical

section OddCycle

/-- Odd cycle on `Fin (2 * a + 3)`. -/
private def oddCycle (a : ℕ) : SimpleGraph (Fin (2 * a + 3)) where
  Adj u v := (u.1 + 1) % (2 * a + 3) = v.1 ∨ (v.1 + 1) % (2 * a + 3) = u.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    have hmod : (u.1 + 1) % (2 * a + 3) ≠ u.1 := by
      by_cases hlt : u.1 + 1 < 2 * a + 3
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have heq : u.1 + 1 = 2 * a + 3 := by omega
        rw [heq, Nat.mod_self]; omega
    rcases h with h | h <;> exact hmod h⟩

private lemma oddCycle_adj_next (a : ℕ) (i : ℕ) (hi : i + 1 < 2 * a + 3) :
    (oddCycle a).Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
  left
  exact Nat.mod_eq_of_lt hi

private lemma oddCycle_adj_wrap (a : ℕ) :
    (oddCycle a).Adj ⟨2 * a + 2, by omega⟩ ⟨0, by omega⟩ := by
  left
  change (2 * a + 2 + 1) % (2 * a + 3) = 0
  rw [show 2 * a + 2 + 1 = 2 * a + 3 by omega, Nat.mod_self]

/-- Every proper coloring of an odd cycle uses at least 3 colors. -/
private lemma oddCycle_three_colors (a : ℕ) {α : Type*} [DecidableEq α] (f : Fin (2 * a + 3) → α)
    (hf : ∀ u v, (oddCycle a).Adj u v → f u ≠ f v) :
    3 ≤ (Finset.univ.image f).card := by
  by_contra hlt
  have hle2 : (Finset.univ.image f).card ≤ 2 := by omega
  let c0 := f ⟨0, by omega⟩
  let c1 := f ⟨1, by omega⟩
  have h01 : c0 ≠ c1 := hf _ _ (oddCycle_adj_next a 0 (by omega))
  have hpair_sub : ({c0, c1} : Finset α) ⊆ Finset.univ.image f := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image_of_mem f (Finset.mem_univ _)
    · exact Finset.mem_image_of_mem f (Finset.mem_univ _)
  have hpair_card : ({c0, c1} : Finset α).card = 2 := Finset.card_pair h01
  have himg_eq : Finset.univ.image f = {c0, c1} :=
    (Finset.eq_of_subset_of_card_le hpair_sub (by omega)).symm
  have hvals : ∀ x : Fin (2 * a + 3), f x = c0 ∨ f x = c1 := by
    intro x
    have hx : f x ∈ ({c0, c1} : Finset α) := by
      rw [← himg_eq]
      exact Finset.mem_image_of_mem f (Finset.mem_univ x)
    simpa using hx
  have halt : ∀ i (hi : i < 2 * a + 3), f ⟨i, hi⟩ = if i % 2 = 0 then c0 else c1 := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [c0]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hadj : f ⟨k, by omega⟩ ≠ f ⟨k + 1, hk⟩ := hf _ _ (oddCycle_adj_next a k hk)
      rcases hvals ⟨k + 1, hk⟩ with h0 | h1
      · by_cases hk2 : k % 2 = 0
        · rw [if_pos hk2] at ih'
          exact absurd (ih'.trans h0.symm) hadj
        · have hk1 : (k + 1) % 2 = 0 := by omega
          rw [if_pos hk1, h0]
      · by_cases hk2 : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          rw [if_neg hk1, h1]
        · rw [if_neg hk2] at ih'
          exact absurd (ih'.trans h1.symm) hadj
  have hlast : f ⟨2 * a + 2, by omega⟩ = c0 := by
    have h := halt (2 * a + 2) (by omega)
    have hev : (2 * a + 2) % 2 = 0 := by omega
    rw [if_pos hev] at h
    exact h
  exact hf _ _ (oddCycle_adj_wrap a) hlast

/-- Deleting any edge of `oddCycle a` yields a 2-colorable graph. -/
private lemma oddCycle_del_two_colorable (a : ℕ) (u v : Fin (2 * a + 3))
    (huv : (oddCycle a).Adj u v) :
    ∃ g : Fin (2 * a + 3) → Fin 2,
      ∀ x y, (oddCycle a).Adj x y → s(x, y) ≠ s(u, v) → g x ≠ g y := by
  let L := 2 * a + 3
  have hdir : ∃ u0 v0 : Fin L, s(u0, v0) = s(u, v) ∧ (u0.1 + 1) % L = v0.1 := by
    rcases huv with h | h
    · exact ⟨u, v, rfl, h⟩
    · exact ⟨v, u, Sym2.eq_swap, h⟩
  rcases hdir with ⟨u0, v0, hs, hstep⟩
  let dist : Fin L → ℕ := fun x => if v0.1 ≤ x.1 then x.1 - v0.1 else x.1 + L - v0.1
  refine ⟨fun x => ⟨dist x % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
  have hstep_ne : ∀ x y : Fin L, (x.1 + 1) % L = y.1 → s(x, y) ≠ s(u0, v0) →
      dist x % 2 ≠ dist y % 2 := by
    intro x y hxy hne
    have hxu : x ≠ u0 := by
      intro h
      subst h
      have hyv : y = v0 := Fin.ext (hxy.symm.trans hstep)
      subst hyv
      exact hne rfl
    have hne_val : x.1 ≠ u0.1 := fun h => hxu (Fin.ext h)
    have hstep_cases : (x.1 + 1 < L ∧ y.1 = x.1 + 1) ∨ (x.1 + 1 = L ∧ y.1 = 0) := by
      by_cases hlt : x.1 + 1 < L
      · left; exact ⟨hlt, by rw [Nat.mod_eq_of_lt hlt] at hxy; exact hxy.symm⟩
      · right
        have hxeq : x.1 + 1 = L := by omega
        rw [hxeq, Nat.mod_self] at hxy
        exact ⟨hxeq, hxy.symm⟩
    have hu0_cases : (u0.1 + 1 < L ∧ v0.1 = u0.1 + 1) ∨ (u0.1 + 1 = L ∧ v0.1 = 0) := by
      by_cases hlt : u0.1 + 1 < L
      · left; exact ⟨hlt, by rw [Nat.mod_eq_of_lt hlt] at hstep; exact hstep.symm⟩
      · right
        have hueq : u0.1 + 1 = L := by omega
        rw [hueq, Nat.mod_self] at hstep
        exact ⟨hueq, hstep.symm⟩
    have hdist_y : dist y = dist x + 1 := by
      dsimp only [dist]
      rcases hstep_cases with ⟨hxlt, hy⟩ | ⟨hxeq, hy⟩ <;>
      rcases hu0_cases with ⟨hult, hv⟩ | ⟨hueq, hv⟩ <;>
      split_ifs <;> omega
    rw [hdist_y]
    omega
  intro x y hxy hne
  rw [← hs] at hne
  intro heq
  have hval : dist x % 2 = dist y % 2 := congrArg Fin.val heq
  rcases hxy with h | h
  · exact hstep_ne x y h hne hval
  · exact hstep_ne y x h (by rw [Sym2.eq_swap]; exact hne) hval.symm

/-- `oddCycle a` has a 3-coloring in which a prescribed vertex `u` is the unique vertex of color `2`. -/
private lemma oddCycle_three_color_unique (a : ℕ) (u : Fin (2 * a + 3)) :
    ∃ g : Fin (2 * a + 3) → Fin 3,
      (∀ x y, (oddCycle a).Adj x y → g x ≠ g y) ∧
      (∀ x, g x = 2 ↔ x = u) := by
  let L := 2 * a + 3
  let v : Fin L := ⟨(u.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  have huv : (oddCycle a).Adj u v := Or.inl rfl
  obtain ⟨g2, hg2⟩ := oddCycle_del_two_colorable a u v huv
  let g : Fin L → Fin 3 := fun x =>
    if x = u then 2 else ⟨(g2 x).1, by have := (g2 x).2; omega⟩
  refine ⟨g, ?_, ?_⟩
  · intro x y hxy
    by_cases hxu : x = u
    · subst hxu
      have hyu : y ≠ x := ((oddCycle a).ne_of_adj hxy).symm
      simp only [g, ↓reduceIte, hyu]
      intro h
      have hval := congrArg Fin.val h
      have := (g2 y).2
      change 2 = (g2 y).1 at hval
      omega
    · by_cases hyu : y = u
      · subst hyu
        simp only [g, hxu, ↓reduceIte]
        intro h
        have hval := congrArg Fin.val h
        have := (g2 x).2
        change (g2 x).1 = 2 at hval
        omega
      · simp only [g, hxu, hyu, ↓reduceIte]
        have hne : s(x, y) ≠ s(u, v) := by
          intro hs
          have hmem : u ∈ s(x, y) := by rw [hs]; exact Sym2.mem_mk_left u v
          rw [Sym2.mem_iff] at hmem
          rcases hmem with rfl | rfl
          · exact hxu rfl
          · exact hyu rfl
        have h2 := hg2 x y hxy hne
        intro h
        have hval := congrArg Fin.val h
        dsimp at hval
        exact h2 (Fin.ext hval)
  · intro x
    by_cases hxu : x = u
    · simp [g, hxu]
    · simp only [g, hxu, ↓reduceIte, iff_false]
      intro h
      have hval := congrArg Fin.val h
      have := (g2 x).2
      change (g2 x).1 = 2 at hval
      omega

end OddCycle

section JoinGraph

/-- Complete join of two graphs on `α ⊕ β`. -/
private def joinGraph {α β : Type*} (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) :
    SimpleGraph (α ⊕ β) where
  Adj
    | Sum.inl x, Sum.inl y => G₁.Adj x y
    | Sum.inr x, Sum.inr y => G₂.Adj x y
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact G₁.symm.symm _ _ h
    · trivial
    · trivial
    · exact G₂.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact G₁.loopless.irrefl x h
    · exact G₂.loopless.irrefl x h⟩

/-- Helper for deleting a cross edge `(Sum.inl u, Sum.inr v)` in `joinGraph (oddCycle a) (oddCycle b)`. -/
private lemma joinOddCycles_del_cross (a b : ℕ) (u : Fin (2 * a + 3)) (v : Fin (2 * b + 3)) :
    ∃ col : Fin (2 * a + 3) ⊕ Fin (2 * b + 3) → Fin 5,
      ∀ x y, (joinGraph (oddCycle a) (oddCycle b)).Adj x y →
        s(x, y) ≠ s(Sum.inl u, Sum.inr v) → col x ≠ col y := by
  obtain ⟨f₁, hf₁, hu⟩ := oddCycle_three_color_unique a u
  obtain ⟨f₂, hf₂, hv⟩ := oddCycle_three_color_unique b v
  let col : Fin (2 * a + 3) ⊕ Fin (2 * b + 3) → Fin 5
    | Sum.inl x => if f₁ x = 2 then 4 else ⟨(f₁ x).1, by have := (f₁ x).2; omega⟩
    | Sum.inr y => if f₂ y = 2 then 4 else ⟨(f₂ y).1 + 2, by have := (f₂ y).2; omega⟩
  refine ⟨col, ?_⟩
  rintro (x | x) (y | y) hxy hne
  · have hdiff := hf₁ x y hxy
    dsimp [col]
    split_ifs with hx hy hy
    · exact absurd (hx.trans hy.symm) hdiff
    · intro h
      have hval := congrArg Fin.val h
      have := (f₁ y).2
      change 4 = (f₁ y).1 at hval
      omega
    · intro h
      have hval := congrArg Fin.val h
      have := (f₁ x).2
      change (f₁ x).1 = 4 at hval
      omega
    · intro h
      have hval := congrArg Fin.val h
      dsimp at hval
      exact hdiff (Fin.ext hval)
  · dsimp [col]
    split_ifs with hx hy hy
    · exfalso
      have hxu : x = u := (hu x).mp hx
      have hyv : y = v := (hv y).mp hy
      subst hxu; subst hyv
      exact hne rfl
    · intro h
      have hval := congrArg Fin.val h
      have hy2 : (f₂ y).1 ≠ 2 := fun h2 => hy (Fin.ext h2)
      have := (f₂ y).2
      change 4 = (f₂ y).1 + 2 at hval
      omega
    · intro h
      have hval := congrArg Fin.val h
      have := (f₁ x).2
      change (f₁ x).1 = 4 at hval
      omega
    · intro h
      have hval := congrArg Fin.val h
      have hx2 : (f₁ x).1 ≠ 2 := fun h2 => hx (Fin.ext h2)
      have := (f₁ x).2
      change (f₁ x).1 = (f₂ y).1 + 2 at hval
      omega
  · dsimp [col]
    split_ifs with hx hy hy
    · exfalso
      have hxv : x = v := (hv x).mp hx
      have hyu : y = u := (hu y).mp hy
      subst hxv; subst hyu
      exact hne Sym2.eq_swap
    · intro h
      have hval := congrArg Fin.val h
      have := (f₁ y).2
      change 4 = (f₁ y).1 at hval
      omega
    · intro h
      have hval := congrArg Fin.val h
      have hx2 : (f₂ x).1 ≠ 2 := fun h2 => hx (Fin.ext h2)
      have := (f₂ x).2
      change (f₂ x).1 + 2 = 4 at hval
      omega
    · intro h
      have hval := congrArg Fin.val h
      have hy2 : (f₁ y).1 ≠ 2 := fun h2 => hy (Fin.ext h2)
      have := (f₁ y).2
      change (f₂ x).1 + 2 = (f₁ y).1 at hval
      omega
  · have hdiff := hf₂ x y hxy
    dsimp [col]
    split_ifs with hx hy hy
    · exact absurd (hx.trans hy.symm) hdiff
    · intro h
      have hval := congrArg Fin.val h
      have hy2 : (f₂ y).1 ≠ 2 := fun h2 => hy (Fin.ext h2)
      have := (f₂ y).2
      change 4 = (f₂ y).1 + 2 at hval
      omega
    · intro h
      have hval := congrArg Fin.val h
      have hx2 : (f₂ x).1 ≠ 2 := fun h2 => hx (Fin.ext h2)
      have := (f₂ x).2
      change (f₂ x).1 + 2 = 4 at hval
      omega
    · intro h
      have hval := congrArg Fin.val h
      change (f₂ x).1 + 2 = (f₂ y).1 + 2 at hval
      exact hdiff (Fin.ext (by omega))

/-- The complete join of two odd cycles is 6-critical. -/
private lemma joinOddCycles_isSixCritical (a b : ℕ) :
    IsSixCritical (joinGraph (oddCycle a) (oddCycle b)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (x | y)
    · exact ⟨Sum.inr ⟨0, by omega⟩, trivial⟩
    · exact ⟨Sum.inl ⟨0, by omega⟩, trivial⟩
  · rintro ⟨f, hf⟩
    let S₁ : Finset (Fin 5) := Finset.univ.image (fun x => f (Sum.inl x))
    let S₂ : Finset (Fin 5) := Finset.univ.image (fun y => f (Sum.inr y))
    have hS₁ : 3 ≤ S₁.card :=
      oddCycle_three_colors a (fun x => f (Sum.inl x)) (fun u v huv => hf _ _ huv)
    have hS₂ : 3 ≤ S₂.card :=
      oddCycle_three_colors b (fun y => f (Sum.inr y)) (fun u v huv => hf _ _ huv)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rcases Finset.mem_image.mp hc₁ with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨y, _, hy⟩
      exact hf (Sum.inl x) (Sum.inr y) trivial hy.symm
    have hle : (S₁ ∪ S₂).card ≤ 5 := by
      calc (S₁ ∪ S₂).card ≤ (Finset.univ : Finset (Fin 5)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 5 := by simp
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  · obtain ⟨f₁, hf₁, _⟩ := oddCycle_three_color_unique a ⟨0, by omega⟩
    obtain ⟨f₂, hf₂, _⟩ := oddCycle_three_color_unique b ⟨0, by omega⟩
    refine ⟨fun w => match w with
      | Sum.inl x => ⟨(f₁ x).1, by have := (f₁ x).2; omega⟩
      | Sum.inr y => ⟨(f₂ y).1 + 3, by have := (f₂ y).2; omega⟩, ?_⟩
    rintro (x | x) (y | y) hxy
    · intro h
      have hval := congrArg Fin.val h
      dsimp at hval
      exact hf₁ x y hxy (Fin.ext hval)
    · intro h
      have hval := congrArg Fin.val h
      have := (f₁ x).2
      dsimp at hval
      omega
    · intro h
      have hval := congrArg Fin.val h
      have := (f₁ y).2
      dsimp at hval
      omega
    · intro h
      have hval := congrArg Fin.val h
      dsimp at hval
      exact hf₂ x y hxy (Fin.ext (by omega))
  · rintro (u | u) (v | v) huv
    · obtain ⟨g₁, hg₁⟩ := oddCycle_del_two_colorable a u v huv
      obtain ⟨f₂, hf₂, _⟩ := oddCycle_three_color_unique b ⟨0, by omega⟩
      refine ⟨fun w => match w with
        | Sum.inl x => ⟨(g₁ x).1, by have := (g₁ x).2; omega⟩
        | Sum.inr y => ⟨(f₂ y).1 + 2, by have := (f₂ y).2; omega⟩, ?_⟩
      rintro (x | x) (y | y) hxy hne
      · have hne' : s(x, y) ≠ s(u, v) := by
          intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne rfl
          · exact hne Sym2.eq_swap
        intro h
        have hval := congrArg Fin.val h
        dsimp at hval
        exact hg₁ x y hxy hne' (Fin.ext hval)
      · intro h
        have hval := congrArg Fin.val h
        have := (g₁ x).2
        dsimp at hval
        omega
      · intro h
        have hval := congrArg Fin.val h
        have := (g₁ y).2
        dsimp at hval
        omega
      · intro h
        have hval := congrArg Fin.val h
        dsimp at hval
        exact hf₂ x y hxy (Fin.ext (by omega))
    · exact joinOddCycles_del_cross a b u v
    · obtain ⟨col, hcol⟩ := joinOddCycles_del_cross a b v u
      exact ⟨col, fun x y hxy hne => hcol x y hxy (fun hs => hne (hs.trans Sym2.eq_swap))⟩
    · obtain ⟨f₁, hf₁, _⟩ := oddCycle_three_color_unique a ⟨0, by omega⟩
      obtain ⟨g₂, hg₂⟩ := oddCycle_del_two_colorable b u v huv
      refine ⟨fun w => match w with
        | Sum.inl x => ⟨(f₁ x).1, by have := (f₁ x).2; omega⟩
        | Sum.inr y => ⟨(g₂ y).1 + 3, by have := (g₂ y).2; omega⟩, ?_⟩
      rintro (x | x) (y | y) hxy hne
      · intro h
        have hval := congrArg Fin.val h
        dsimp at hval
        exact hf₁ x y hxy (Fin.ext hval)
      · intro h
        have hval := congrArg Fin.val h
        have := (f₁ x).2
        dsimp at hval
        omega
      · intro h
        have hval := congrArg Fin.val h
        have := (f₁ y).2
        dsimp at hval
        omega
      · have hne' : s(x, y) ≠ s(u, v) := by
          intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne rfl
          · exact hne Sym2.eq_swap
        intro h
        have hval := congrArg Fin.val h
        dsimp at hval
        exact hg₂ x y hxy hne' (Fin.ext (by omega))

/-- Directed cross edges alone give at least `2 * (2a+3) * (2b+3)` ordered adjacent pairs. -/
private lemma joinOddCycles_directed_edges (a b : ℕ) :
    2 * (2 * a + 3) * (2 * b + 3) ≤
      (Finset.univ.filter fun p :
          (Fin (2 * a + 3) ⊕ Fin (2 * b + 3)) × (Fin (2 * a + 3) ⊕ Fin (2 * b + 3)) =>
        (joinGraph (oddCycle a) (oddCycle b)).Adj p.1 p.2).card := by
  let ι₁ : Fin (2 * a + 3) × Fin (2 * b + 3) →
      (Fin (2 * a + 3) ⊕ Fin (2 * b + 3)) × (Fin (2 * a + 3) ⊕ Fin (2 * b + 3)) :=
    fun q => (Sum.inl q.1, Sum.inr q.2)
  let ι₂ : Fin (2 * a + 3) × Fin (2 * b + 3) →
      (Fin (2 * a + 3) ⊕ Fin (2 * b + 3)) × (Fin (2 * a + 3) ⊕ Fin (2 * b + 3)) :=
    fun q => (Sum.inr q.2, Sum.inl q.1)
  let S₁ := (Finset.univ : Finset (Fin (2 * a + 3) × Fin (2 * b + 3))).image ι₁
  let S₂ := (Finset.univ : Finset (Fin (2 * a + 3) × Fin (2 * b + 3))).image ι₂
  have hsub : S₁ ∪ S₂ ⊆ Finset.univ.filter fun p =>
      (joinGraph (oddCycle a) (oddCycle b)).Adj p.1 p.2 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hp with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨q, _, rfl⟩
      trivial
    · rcases Finset.mem_image.mp h2 with ⟨q, _, rfl⟩
      trivial
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨q1, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨q2, _, h⟩
    cases h
  have hcard1 : S₁.card = (2 * a + 3) * (2 * b + 3) := by
    rw [Finset.card_image_of_injective]
    · simp
    · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      cases h
      rfl
  have hcard2 : S₂.card = (2 * a + 3) * (2 * b + 3) := by
    rw [Finset.card_image_of_injective]
    · simp
    · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      cases h
      rfl
  calc 2 * (2 * a + 3) * (2 * b + 3)
      = S₁.card + S₂.card := by rw [hcard1, hcard2]; ring
    _ = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ _ := Finset.card_le_card hsub

end JoinGraph

section HajosK6

/-- Hajós join of `G` (along edge `u₀ v₀`) with `K₆` on `V ⊕ Fin 5`.
`Sum.inl u₀` is the identified vertex, `Sum.inr 0` is the `K₆`-endpoint of the deleted `K₆`-edge
connected to `Sum.inl v₀`, and `Sum.inr 1..4` are the remaining 4 vertices of `K₆`. -/
private def hajosK6 {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V) :
    SimpleGraph (V ⊕ Fin 5) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x y ∧ s(x, y) ≠ s(u₀, v₀)
    | Sum.inr i, Sum.inr j => i ≠ j
    | Sum.inl x, Sum.inr i => (x = u₀ ∧ i ≠ 0) ∨ (x = v₀ ∧ i = 0)
    | Sum.inr i, Sum.inl x => (x = u₀ ∧ i ≠ 0) ∨ (x = v₀ ∧ i = 0)
  symm := ⟨by
    rintro (x | i) (y | j) h
    · exact ⟨G.symm.symm _ _ h.1, by rw [Sym2.eq_swap]; exact h.2⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | i) h
    · exact G.loopless.irrefl x h.1
    · exact h rfl⟩

/-- Helper for deleting cross edge `s(Sum.inl u₀, Sum.inr j)` (`j ≠ 0`) in `hajosK6`. -/
private lemma hajosK6_del_u0_cross {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V)
    (g : V → Fin 5)
    (hg : ∀ x y, G.Adj x y → s(x, y) ≠ s(u₀, v₀) → g x ≠ g y)
    (hguv : g u₀ = g v₀) (j : Fin 5) (hj : j ≠ 0) :
    ∃ f : V ⊕ Fin 5 → Fin 5,
      ∀ w₁ w₂, (hajosK6 G u₀ v₀).Adj w₁ w₂ →
        s(w₁, w₂) ≠ s(Sum.inl u₀, Sum.inr j) → f w₁ ≠ f w₂ := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap j (g u₀)
  have hj0 : σ j = g u₀ := Equiv.swap_apply_left j (g u₀)
  refine ⟨fun w => match w with
    | Sum.inl x => g x
    | Sum.inr k => σ k, ?_⟩
  rintro (x | k) (y | l) hxy hne
  · exact hg x y hxy.1 hxy.2
  · rcases hxy with ⟨hx, _⟩ | ⟨hx, hl⟩
    · subst hx
      dsimp
      intro heq
      have hlj : l ≠ j := fun h => hne (by rw [h])
      exact hlj (σ.injective (heq.symm.trans hj0.symm))
    · subst hx; subst hl
      dsimp
      rw [← hguv]
      intro heq
      exact hj (σ.injective (hj0.trans heq))
  · rcases hxy with ⟨hy, _⟩ | ⟨hy, hk⟩
    · subst hy
      dsimp
      intro heq
      have hkj : k ≠ j := fun h => hne (by rw [h]; exact Sym2.eq_swap)
      exact hkj (σ.injective (heq.trans hj0.symm))
    · subst hy; subst hk
      dsimp
      rw [← hguv]
      intro heq
      exact hj (σ.injective (hj0.trans heq.symm))
  · exact fun heq => hxy (σ.injective heq)

/-- The Hajós join of a 6-critical graph with `K₆` is 6-critical. -/
private lemma hajosK6_isSixCritical {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V)
    (huv : G.Adj u₀ v₀) (hG : IsSixCritical G) :
    IsSixCritical (hajosK6 G u₀ v₀) := by
  rcases hG with ⟨hdeg, hno5, _, hdel⟩
  have hforce : ∀ g : V → Fin 5,
      (∀ x y, G.Adj x y → s(x, y) ≠ s(u₀, v₀) → g x ≠ g y) → g u₀ = g v₀ := by
    intro g hg
    by_contra hne
    apply hno5
    refine ⟨g, fun x y hxy => ?_⟩
    by_cases hs : s(x, y) = s(u₀, v₀)
    · rw [Sym2.eq_iff] at hs
      rcases hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]; exact hne
      · rw [hx, hy]; exact Ne.symm hne
    · exact hg x y hxy hs
  have hdel_bridge : ∃ h : V ⊕ Fin 5 → Fin 5,
      ∀ w₁ w₂, (hajosK6 G u₀ v₀).Adj w₁ w₂ →
        s(w₁, w₂) ≠ s(Sum.inl v₀, Sum.inr 0) → h w₁ ≠ h w₂ := by
    obtain ⟨g, hg⟩ := hdel u₀ v₀ huv
    let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 (g u₀)
    have h0 : σ 0 = g u₀ := Equiv.swap_apply_left 0 (g u₀)
    refine ⟨fun w => match w with
      | Sum.inl x => g x
      | Sum.inr i => σ i, ?_⟩
    rintro (x | i) (y | j) hxy hne
    · exact hg x y hxy.1 hxy.2
    · rcases hxy with ⟨hx, hj⟩ | ⟨hx, hj⟩
      · subst hx
        dsimp
        intro heq
        exact hj (σ.injective (h0.trans heq)).symm
      · subst hx; subst hj
        exact absurd rfl hne
    · rcases hxy with ⟨hy, hi⟩ | ⟨hy, hi⟩
      · subst hy
        dsimp
        intro heq
        exact hi (σ.injective (heq.trans h0.symm))
      · subst hy; subst hi
        exact absurd Sym2.eq_swap hne
    · exact fun heq => hxy (σ.injective heq)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- No isolated vertices
    rintro (x | i)
    · by_cases hxu : x = u₀
      · subst hxu
        exact ⟨Sum.inr 1, Or.inl ⟨rfl, by decide⟩⟩
      · by_cases hxv : x = v₀
        · subst hxv
          exact ⟨Sum.inr 0, Or.inr ⟨rfl, rfl⟩⟩
        · obtain ⟨w, hw⟩ := hdeg x
          refine ⟨Sum.inl w, hw, ?_⟩
          intro hs
          have hmem : x ∈ s(u₀, v₀) := by rw [← hs]; exact Sym2.mem_mk_left x w
          rw [Sym2.mem_iff] at hmem
          rcases hmem with rfl | rfl
          · exact hxu rfl
          · exact hxv rfl
    · by_cases hi : i = 0
      · subst hi
        exact ⟨Sum.inr 1, show (0 : Fin 5) ≠ 1 by decide⟩
      · exact ⟨Sum.inr 0, hi⟩
  · -- Not 5-colorable
    rintro ⟨f, hf⟩
    have hinj : Function.Injective (fun i : Fin 5 => f (Sum.inr i)) := by
      intro i j hij
      by_contra hne
      exact hf (Sum.inr i) (Sum.inr j) hne hij
    have hbij : Function.Bijective (fun i : Fin 5 => f (Sum.inr i)) :=
      Finite.injective_iff_bijective.mp hinj
    obtain ⟨i₀, hi₀⟩ := hbij.2 (f (Sum.inl u₀))
    have hi₀_zero : i₀ = 0 := by
      by_contra hne
      exact hf (Sum.inl u₀) (Sum.inr i₀) (Or.inl ⟨rfl, hne⟩) hi₀.symm
    subst hi₀_zero
    have hne_uv : f (Sum.inl u₀) ≠ f (Sum.inl v₀) := by
      rw [← hi₀]
      exact fun heq => hf (Sum.inl v₀) (Sum.inr 0) (Or.inr ⟨rfl, rfl⟩) heq.symm
    apply hno5
    refine ⟨fun x => f (Sum.inl x), fun x y hxy => ?_⟩
    by_cases hs : s(x, y) = s(u₀, v₀)
    · rw [Sym2.eq_iff] at hs
      rcases hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]; exact hne_uv
      · rw [hx, hy]; exact Ne.symm hne_uv
    · exact hf (Sum.inl x) (Sum.inl y) ⟨hxy, hs⟩
  · -- 6-colorable
    obtain ⟨h, hh⟩ := hdel_bridge
    let col : V ⊕ Fin 5 → Fin 6 := fun w =>
      if w = Sum.inr 0 then 5 else (h w).castSucc
    refine ⟨col, ?_⟩
    intro w₁ w₂ h12
    by_cases h1 : w₁ = Sum.inr 0
    · subst h1
      have h2 : w₂ ≠ Sum.inr 0 := ((hajosK6 G u₀ v₀).ne_of_adj h12).symm
      simp only [col, ↓reduceIte, h2]
      intro heq
      have hval := congrArg Fin.val heq
      have := (h w₂).2
      change 5 = (h w₂).1 at hval
      omega
    · by_cases h2 : w₂ = Sum.inr 0
      · subst h2
        simp only [col, h1, ↓reduceIte]
        intro heq
        have hval := congrArg Fin.val heq
        have := (h w₁).2
        change (h w₁).1 = 5 at hval
        omega
      · simp only [col, h1, h2, ↓reduceIte]
        have hne : s(w₁, w₂) ≠ s(Sum.inl v₀, Sum.inr 0) := by
          intro hs
          have hmem : Sum.inr 0 ∈ s(w₁, w₂) := by rw [hs]; exact Sym2.mem_mk_right _ _
          rw [Sym2.mem_iff] at hmem
          rcases hmem with rfl | rfl
          · exact h1 rfl
          · exact h2 rfl
        intro heq
        exact hh w₁ w₂ h12 hne (Fin.castSucc_injective 5 heq)
  · -- Edge-deletion 5-colorability
    rintro (a | i) (b | j) hab
    · -- Deleted edge inside `G - u₀ v₀`
      obtain ⟨g, hg⟩ := hdel a b hab.1
      have hguv : g u₀ ≠ g v₀ := hg u₀ v₀ huv (Ne.symm hab.2)
      let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 (g u₀)
      have h0 : σ 0 = g u₀ := Equiv.swap_apply_left 0 (g u₀)
      refine ⟨fun w => match w with
        | Sum.inl x => g x
        | Sum.inr k => σ k, ?_⟩
      rintro (x | k) (y | l) hxy hne
      · have hne' : s(x, y) ≠ s(a, b) := by
          intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne rfl
          · exact hne Sym2.eq_swap
        exact hg x y hxy.1 hne'
      · rcases hxy with ⟨hx, hl⟩ | ⟨hx, hl⟩
        · subst hx
          dsimp
          intro heq
          exact hl (σ.injective (h0.trans heq)).symm
        · subst hx; subst hl
          dsimp
          rw [h0]
          exact Ne.symm hguv
      · rcases hxy with ⟨hy, hk⟩ | ⟨hy, hk⟩
        · subst hy
          dsimp
          intro heq
          exact hk (σ.injective (heq.trans h0.symm))
        · subst hy; subst hk
          dsimp
          rw [h0]
          exact hguv
      · exact fun heq => hxy (σ.injective heq)
    · -- Deleted cross edge `s(inl a, inr j)`
      rcases hab with ⟨ha, hj⟩ | ⟨ha, hj⟩
      · rw [ha]
        obtain ⟨g, hg⟩ := hdel u₀ v₀ huv
        exact hajosK6_del_u0_cross G u₀ v₀ g hg (hforce g hg) j hj
      · rw [ha, hj]
        exact hdel_bridge
    · -- Deleted cross edge `s(inr i, inl b)` (symmetric)
      rcases hab with ⟨hb, hi⟩ | ⟨hb, hi⟩
      · rw [hb]
        obtain ⟨g, hg⟩ := hdel u₀ v₀ huv
        obtain ⟨f, hf⟩ := hajosK6_del_u0_cross G u₀ v₀ g hg (hforce g hg) i hi
        exact ⟨f, fun w₁ w₂ h12 hne => hf w₁ w₂ h12 (fun hs => hne (hs.trans Sym2.eq_swap))⟩
      · rw [hb, hi]
        obtain ⟨h, hh⟩ := hdel_bridge
        exact ⟨h, fun w₁ w₂ h12 hne => hh w₁ w₂ h12 (fun hs => hne (hs.trans Sym2.eq_swap))⟩
    · -- Deleted edge `s(inr i, inr j)` inside `K₅`
      obtain ⟨g, hg⟩ := hdel u₀ v₀ huv
      have hguv : g u₀ = g v₀ := hforce g hg
      let σ : Equiv.Perm (Fin 5) := Equiv.swap j (g u₀)
      let c : Fin 5 → Fin 5 := fun k => σ (if k = j then i else k)
      have hc_ne : ∀ k : Fin 5, c k ≠ g u₀ := by
        intro k heq
        have hj0 : σ j = g u₀ := Equiv.swap_apply_left j (g u₀)
        have h1 : (if k = j then i else k) = j := σ.injective (heq.trans hj0.symm)
        split_ifs at h1 with hk
        · exact hab h1
        · exact hk h1
      refine ⟨fun w => match w with
        | Sum.inl x => g x
        | Sum.inr k => c k, ?_⟩
      rintro (x | k) (y | l) hxy hne
      · exact hg x y hxy.1 hxy.2
      · rcases hxy with ⟨hx, _⟩ | ⟨hx, hl⟩
        · subst hx; exact (hc_ne l).symm
        · subst hx; subst hl; dsimp; rw [← hguv]; exact (hc_ne 0).symm
      · rcases hxy with ⟨hy, _⟩ | ⟨hy, hk⟩
        · subst hy; exact hc_ne k
        · subst hy; subst hk; dsimp; rw [← hguv]; exact hc_ne 0
      · intro heq
        have h1 : (if k = j then i else k) = (if l = j then i else l) := σ.injective heq
        by_cases hkj : k = j
        · subst hkj
          have hlj : l ≠ k := Ne.symm hxy
          rw [if_pos rfl, if_neg hlj] at h1
          subst h1
          exact hne Sym2.eq_swap
        · by_cases hlj : l = j
          · subst hlj
            rw [if_neg hkj, if_pos rfl] at h1
            subst h1
            exact hne rfl
          · rw [if_neg hkj, if_neg hlj] at h1
            exact hxy h1

/-- Hajós join preserves all directed edges of `G` except the two orientations of `u₀ v₀`. -/
private lemma hajosK6_directed_edges {V : Type*} [Fintype V] (G : SimpleGraph V) (u₀ v₀ : V) :
    (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).card - 2 ≤
      (Finset.univ.filter fun p : (V ⊕ Fin 5) × (V ⊕ Fin 5) =>
        (hajosK6 G u₀ v₀).Adj p.1 p.2).card := by
  let E := Finset.univ.filter fun p : V × V => G.Adj p.1 p.2
  let E' := E \ {(u₀, v₀), (v₀, u₀)}
  have hsub : E'.image (fun p => (Sum.inl p.1, Sum.inl p.2)) ⊆
      Finset.univ.filter fun p : (V ⊕ Fin 5) × (V ⊕ Fin 5) =>
        (hajosK6 G u₀ v₀).Adj p.1 p.2 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.mem_sdiff] at hp
    have hpE : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp.1).2
    refine ⟨hpE, ?_⟩
    intro hs
    rw [Sym2.eq_iff] at hs
    apply hp.2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact Prod.ext h1 h2
    · right; exact Prod.ext h1 h2
  have hinj : Function.Injective (fun p : V × V =>
      ((Sum.inl p.1, Sum.inl p.2) : (V ⊕ Fin 5) × (V ⊕ Fin 5))) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    cases h
    rfl
  have hcard1 : E.card - 2 ≤ E'.card := by
    have hsdiff := Finset.le_card_sdiff ({(u₀, v₀), (v₀, u₀)} : Finset (V × V)) E
    have h2 : ({(u₀, v₀), (v₀, u₀)} : Finset (V × V)).card ≤ 2 := Finset.card_le_two
    dsimp only [E']
    omega
  calc E.card - 2 ≤ E'.card := hcard1
    _ = (E'.image (fun p => (Sum.inl p.1, Sum.inl p.2))).card :=
        (Finset.card_image_of_injective E' hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

end HajosK6

section Assembly

/-- For every even `M ≥ 6`, there is a 6-critical graph on `Fin M` with
`M^2 ≤ 2 * D + 4`. -/
private lemma exists_sixCritical_even (M : ℕ) (hM6 : 6 ≤ M) (hMeven : M % 2 = 0) :
    ∃ G : SimpleGraph (Fin M),
      IsSixCritical G ∧
      M ^ 2 ≤ 2 * (Finset.univ.filter fun p : Fin M × Fin M => G.Adj p.1 p.2).card + 4 := by
  let a := (M - 6) / 4
  let b := (M - 6) / 2 - a
  have hsum : (2 * a + 3) + (2 * b + 3) = M := by omega
  let e : Fin (2 * a + 3) ⊕ Fin (2 * b + 3) ≃ Fin M :=
    finSumFinEquiv.trans (finCongr hsum)
  let G0 := joinGraph (oddCycle a) (oddCycle b)
  refine ⟨G0.comap e.symm, isSixCritical_transport e (joinOddCycles_isSixCritical a b), ?_⟩
  have hD := joinOddCycles_directed_edges a b
  have hprod : M ^ 2 ≤ 4 * (2 * a + 3) * (2 * b + 3) + 4 := by
    have h1 : (2 * b + 3 : ℤ) - (2 * a + 3 : ℤ) ≤ 2 := by omega
    have h2 : (0 : ℤ) ≤ (2 * b + 3 : ℤ) - (2 * a + 3 : ℤ) := by omega
    have hsq : ((2 * b + 3 : ℤ) - (2 * a + 3 : ℤ)) ^ 2 ≤ 4 := by nlinarith
    have hid : ((2 * a + 3 : ℤ) + (2 * b + 3 : ℤ)) ^ 2 =
        4 * (2 * a + 3 : ℤ) * (2 * b + 3 : ℤ) + ((2 * b + 3 : ℤ) - (2 * a + 3 : ℤ)) ^ 2 := by
      ring
    have hMz : (M : ℤ) = (2 * a + 3 : ℤ) + (2 * b + 3 : ℤ) := by omega
    zify
    nlinarith
  calc M ^ 2
      ≤ 2 * (Finset.univ.filter fun p :
          (Fin (2 * a + 3) ⊕ Fin (2 * b + 3)) × (Fin (2 * a + 3) ⊕ Fin (2 * b + 3)) =>
          G0.Adj p.1 p.2).card + 4 := by
        dsimp only [G0]
        nlinarith
    _ = 2 * (Finset.univ.filter fun p : Fin M × Fin M =>
          (G0.comap e.symm).Adj p.1 p.2).card + 4 := by
        congr 2
        exact (directed_edges_transport e G0).symm

/-- For every odd `n ≥ 11`, there is a 6-critical graph on `Fin n` with
`(n - 5)^2 ≤ 2 * D + 8`. -/
private lemma exists_sixCritical_odd (n : ℕ) (hn11 : 11 ≤ n) (hnodd : n % 2 = 1) :
    ∃ G : SimpleGraph (Fin n),
      IsSixCritical G ∧
      (n - 5) ^ 2 ≤
        2 * (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card + 8 := by
  let M := n - 5
  have hM6 : 6 ≤ M := by omega
  have hMeven : M % 2 = 0 := by omega
  obtain ⟨G0, hG0_crit, hG0_D⟩ := exists_sixCritical_even M hM6 hMeven
  have hMpos : 0 < M := by omega
  obtain ⟨v₀, hv₀⟩ := hG0_crit.1 ⟨0, hMpos⟩
  let u₀ : Fin M := ⟨0, hMpos⟩
  let H := hajosK6 G0 u₀ v₀
  have hH_crit : IsSixCritical H := hajosK6_isSixCritical G0 u₀ v₀ hv₀ hG0_crit
  have hH_D := hajosK6_directed_edges G0 u₀ v₀
  have hsum : M + 5 = n := by omega
  let e : Fin M ⊕ Fin 5 ≃ Fin n := finSumFinEquiv.trans (finCongr hsum)
  refine ⟨H.comap e.symm, isSixCritical_transport e hH_crit, ?_⟩
  calc (n - 5) ^ 2
      ≤ 2 * (Finset.univ.filter fun p : (Fin M ⊕ Fin 5) × (Fin M ⊕ Fin 5) =>
          H.Adj p.1 p.2).card + 8 := by
        dsimp only [H, M] at hG0_D hH_D ⊢
        omega
    _ = 2 * (Finset.univ.filter fun p : Fin n × Fin n =>
          (H.comap e.symm).Adj p.1 p.2).card + 8 := by
        congr 2
        exact (directed_edges_transport e H).symm

end Assembly

theorem main : OMA.R_Erdos917_erdos_917_parts_ii_R1_H2_R1.H2 := by
  intro m hm
  refine ⟨max 12 (3 * m), fun n hn => ?_⟩
  have hn12 : 12 ≤ n := le_trans (le_max_left _ _) hn
  have hn3m : 3 * m ≤ n := le_trans (le_max_right _ _) hn
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨G, ⟨h1, h2, h3, h4⟩, hD⟩ := exists_sixCritical_even (2 * k) (by omega) (by omega)
    refine ⟨G, h1, h2, h3, h4, ?_⟩
    set D := (Finset.univ.filter fun p : Fin (2 * k) × Fin (2 * k) => G.Adj p.1 p.2).card
    have hmul : m * (2 * k) ^ 2 ≤ m * (2 * D + 4) := Nat.mul_le_mul_left m hD
    have h4m : 4 * m ≤ 4 * (2 * k) ^ 2 := by nlinarith
    nlinarith
  · obtain ⟨G, ⟨h1, h2, h3, h4⟩, hD⟩ := exists_sixCritical_odd (2 * k + 1) (by omega) (by omega)
    refine ⟨G, h1, h2, h3, h4, ?_⟩
    set D := (Finset.univ.filter fun p : Fin (2 * k + 1) × Fin (2 * k + 1) => G.Adj p.1 p.2).card
    have hmul : m * (2 * k + 1 - 5) ^ 2 ≤ m * (2 * D + 8) := Nat.mul_le_mul_left m hD
    have hsub : (2 * k + 1 - 5 : ℕ) = 2 * k - 4 := by omega
    rw [hsub] at hmul
    zify at hmul hn12 hn3m hm ⊢
    have hcast : ((2 * k - 4 : ℕ) : ℤ) = (2 * (k : ℤ) + 1) - 5 := by omega
    rw [hcast] at hmul
    nlinarith

end OMA.P_Erdos917_erdos_917_parts_ii_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos917_erdos_917_parts_ii_R1_H2_R1.H2 :=
  OMA.P_Erdos917_erdos_917_parts_ii_R1_H2_R1_H2.main
