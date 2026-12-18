import OMAReductions.R_opg_switching_reconstruction_conjecture_R2

/-!
# Counterexamples have at most two fixed vertices in their two-graph

Switching preserves the parity of the three edges on a triple. If a vertex
is fixed by all automorphisms of this ternary relation, all matched-card
isomorphisms send it to the same vertex. For a pair of such vertices there
is a matched card switching neither of them, since at most four indices
are forbidden. This determines their original adjacency. A third fixed
vertex then identifies the switched vertex of one matched card and lets
us undo the switch.
-/

-- Credit: @pRizz

namespace OMA.R_opg_switching_reconstruction_conjecture_R2_H2_R1

open OMA.S_opg_switching_reconstruction_conjecture
open scoped Classical

private theorem adjacency_switch {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r x y : V) :
    (switch G r).Adj x y ↔ x ≠ y ∧ (if x = r ∨ y = r then ¬ G.Adj x y else G.Adj x y) := by
  unfold switch
  rw [SimpleGraph.fromRel_adj]
  by_cases h : x = r ∨ y = r
  · have hr : y = r ∨ x = r := h.symm
    simp [h, hr, G.adj_comm]
  · have hr : ¬ (y = r ∨ x = r) := fun hh => h hh.symm
    simp [h, hr, G.adj_comm]

private theorem parity_switch {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r x y z : V) :
    (((switch G r).Adj x y ↔ (switch G r).Adj x z) ↔ (switch G r).Adj y z) ↔
      ((G.Adj x y ↔ G.Adj x z) ↔ G.Adj y z) := by
  by_cases hxy : x = y
  · subst y
    simp
  by_cases hxz : x = z
  · subst z
    simp [SimpleGraph.adj_comm]
  by_cases hyz : y = z
  · subst z
    simp
  by_cases hx : x = r <;> by_cases hy : y = r <;> by_cases hz : z = r <;>
    simp_all [adjacency_switch] <;> tauto

private theorem parity_of_card_iso {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {v w : V}
    (e : switch G v ≃g switch H w) (x y z : V) :
    ((G.Adj x y ↔ G.Adj x z) ↔ G.Adj y z) ↔
      ((H.Adj (e.toEquiv x) (e.toEquiv y) ↔ H.Adj (e.toEquiv x) (e.toEquiv z)) ↔
        H.Adj (e.toEquiv y) (e.toEquiv z)) := by
  calc
    _ ↔ (((switch G v).Adj x y ↔ (switch G v).Adj x z) ↔ (switch G v).Adj y z) :=
      (parity_switch G v x y z).symm
    _ ↔ (((switch H w).Adj (e x) (e y) ↔ (switch H w).Adj (e x) (e z)) ↔
        (switch H w).Adj (e y) (e z)) := by simp only [e.map_rel_iff]
    _ ↔ _ := parity_switch H w (e x) (e y) (e z)

private theorem agrees_on_fixed_vertex {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {v w v' w' : V}
    (e₀ : switch G v ≃g switch H w) (e : switch G v' ≃g switch H w') (a : V)
    (hf : ∀ f : V ≃ V, (∀ x y z, ((G.Adj x y ↔ G.Adj x z) ↔ G.Adj y z) ↔
      ((G.Adj (f x) (f y) ↔ G.Adj (f x) (f z)) ↔ G.Adj (f y) (f z))) → f a = a) :
    e a = e₀ a := by
  have he := hf (e.toEquiv.trans e₀.toEquiv.symm) (by
    intro x y z
    have h := parity_of_card_iso e₀
      (e₀.toEquiv.symm (e.toEquiv x)) (e₀.toEquiv.symm (e.toEquiv y))
      (e₀.toEquiv.symm (e.toEquiv z))
    simp only [Equiv.apply_symm_apply] at h
    simpa only [Equiv.trans_apply] using (parity_of_card_iso e x y z).trans h.symm)
  change e₀.toEquiv.symm (e a) = a at he
  exact e₀.toEquiv.symm_apply_eq.mp he

private theorem exists_away_from_pair {V : Type} [Fintype V] [DecidableEq V]
    (hn : 5 ≤ Fintype.card V) (p q r s : V) :
    ∃ x : V, x ≠ p ∧ x ≠ q ∧ x ≠ r ∧ x ≠ s := by
  let forbidden : Finset V := {p, q, r, s}
  have hcard : forbidden.card ≤ 4 := by
    calc
      forbidden.card ≤ ({q, r, s} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({r, s} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({s} : Finset V).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp
  have hex : ∃ x, x ∉ forbidden := by
    by_contra! hf
    have hs : Finset.univ ⊆ forbidden := fun a _ => hf a
    have ht := Finset.card_le_card hs
    rw [Finset.card_univ] at ht
    omega
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, by simpa [forbidden] using hx⟩

private theorem unswitch_iso {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {a b : V}
    (e : switch G a ≃g switch H b) (he : e a = b) : Nonempty (G ≃g H) := by
  refine ⟨⟨e.toEquiv, ?_⟩⟩
  intro x y
  change H.Adj (e x) (e y) ↔ G.Adj x y
  by_cases hxy : x = y
  · subst y
    simp
  have h := e.map_rel_iff (a := x) (b := y)
  by_cases hmark : x = a ∨ y = a <;>
    simp [adjacency_switch, ← he, e.injective.eq_iff, e.injective.ne_iff, hxy, hmark] at h <;>
    tauto

/-- Three fixed vertices of the two-graph suffice for reconstruction from the switching deck. -/
theorem reconstruct_of_three_fixed {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hn : 5 ≤ Fintype.card V) (σ : V ≃ V)
    (hdeck : ∀ v, Nonempty (switch G v ≃g switch H (σ v)))
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfixed : ∀ u, u = a ∨ u = b ∨ u = c → ∀ f : V ≃ V,
      (∀ x y z, ((G.Adj x y ↔ G.Adj x z) ↔ G.Adj y z) ↔
        ((G.Adj (f x) (f y) ↔ G.Adj (f x) (f z)) ↔ G.Adj (f y) (f z))) → f u = u) :
    Nonempty (G ≃g H) := by
  classical
  let e₀ := (hdeck a).some
  have align (v : V) (e : switch G v ≃g switch H (σ v))
      (u : V) (hu : u = a ∨ u = b ∨ u = c) : e u = e₀ u :=
    agrees_on_fixed_vertex e₀ e u (hfixed u hu)
  have edge (u v : V) (hu : u = a ∨ u = b ∨ u = c)
      (hv : v = a ∨ v = b ∨ v = c) (huv : u ≠ v) :
      H.Adj (e₀ u) (e₀ v) ↔ G.Adj u v := by
    obtain ⟨x, hxu, hxv, hxσu, hxσv⟩ :=
      exists_away_from_pair hn u v (σ.symm (e₀ u)) (σ.symm (e₀ v))
    have hsu : e₀ u ≠ σ x := by
      intro heq
      exact hxσu (by simp [heq])
    have hsv : e₀ v ≠ σ x := by
      intro heq
      exact hxσv (by simp [heq])
    let e := (hdeck x).some
    have h := e.map_rel_iff (a := u) (b := v)
    rw [align x e u hu, align x e v hv] at h
    simpa [adjacency_switch, hxu.symm, hxv.symm, hsu, hsv, huv, e₀.injective.ne huv] using h
  have trigger (v : V) (hv : v = a ∨ v = b ∨ v = c) (hav : a ≠ v) :
      σ a = e₀ a ∨ σ a = e₀ v := by
    by_contra! hm
    have h := e₀.map_adj_iff (v := a) (w := v)
    have hout : ¬ (e₀ a = σ a ∨ e₀ v = σ a) := fun he =>
      he.elim hm.1.symm hm.2.symm
    have hin : a = a ∨ v = a := Or.inl rfl
    rw [adjacency_switch, adjacency_switch, if_neg hout, if_pos hin,
      and_iff_right (e₀.injective.ne hav), and_iff_right hav] at h
    have he := edge a v (Or.inl rfl) hv hav
    tauto
  have has : σ a = e₀ a := by
    rcases trigger b (Or.inr (Or.inl rfl)) hab with he | he
    · exact he
    rcases trigger c (Or.inr (Or.inr rfl)) hac with hf | hf
    · exact hf
    exact False.elim (hbc (e₀.injective (he.symm.trans hf)))
  exact unswitch_iso e₀ has.symm

/-- The obstruction when at most one vertex is fixed by the two-graph. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj], 5 ≤ Fintype.card V →
    (∃ σ : V ≃ V, ∀ v, Nonempty (switch G v ≃g switch H (σ v))) →
    (let degree := fun v : V => (Nat.card {w : V // G.Adj v w} : ℤ);
      ∃ lo hi : V, (∀ v, degree lo ≤ degree v ∧ degree v ≤ degree hi) ∧
        degree lo + degree hi = (Fintype.card V : ℤ) - 1) →
    (let degree := fun v : V => (Nat.card {w : V // G.Adj v w} : ℤ);
      ∀ a : V, ∃ b x y : V, a ≠ b ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧
        ¬ G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj y a ∧ G.Adj y b ∧
        degree y = degree x + 2 ∧
        degree a + degree b = (Fintype.card V : ℤ) - 2 + 2 * (if G.Adj a b then 1 else 0) ∧
        Nonempty (switch (switch G a) b ≃g H)) →
    (let fixed := fun a : V => ∀ f : V ≃ V, (∀ x y z,
      ((G.Adj x y ↔ G.Adj x z) ↔ G.Adj y z) ↔
      ((G.Adj (f x) (f y) ↔ G.Adj (f x) (f z)) ↔ G.Adj (f y) (f z))) → f a = a;
      ¬ ∃ a b : V, a ≠ b ∧ fixed a ∧ fixed b) → Nonempty (G ≃g H)

/-- The obstruction when exactly two vertices are fixed by the two-graph. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj], 5 ≤ Fintype.card V →
    (∃ σ : V ≃ V, ∀ v, Nonempty (switch G v ≃g switch H (σ v))) →
    (let degree := fun v : V => (Nat.card {w : V // G.Adj v w} : ℤ);
      ∃ lo hi : V, (∀ v, degree lo ≤ degree v ∧ degree v ≤ degree hi) ∧
        degree lo + degree hi = (Fintype.card V : ℤ) - 1) →
    (let degree := fun v : V => (Nat.card {w : V // G.Adj v w} : ℤ);
      ∀ a : V, ∃ b x y : V, a ≠ b ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧
        ¬ G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj y a ∧ G.Adj y b ∧
        degree y = degree x + 2 ∧
        degree a + degree b = (Fintype.card V : ℤ) - 2 + 2 * (if G.Adj a b then 1 else 0) ∧
        Nonempty (switch (switch G a) b ≃g H)) →
    (let fixed := fun a : V => ∀ f : V ≃ V, (∀ x y z,
      ((G.Adj x y ↔ G.Adj x z) ↔ G.Adj y z) ↔
      ((G.Adj (f x) (f y) ↔ G.Adj (f x) (f z)) ↔ G.Adj (f y) (f z))) → f a = a;
      ∃ a b : V, a ≠ b ∧ fixed a ∧ fixed b ∧ ∀ c, fixed c → c = a ∨ c = b) →
    Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_opg_switching_reconstruction_conjecture_R2.H2 := by
  intro h₁ h₂ V _ _ G H _ _ hn hdeck hb hp
  classical
  let fixed := fun a : V => ∀ f : V ≃ V, (∀ x y z,
    ((G.Adj x y ↔ G.Adj x z) ↔ G.Adj y z) ↔
      ((G.Adj (f x) (f y) ↔ G.Adj (f x) (f z)) ↔ G.Adj (f y) (f z))) → f a = a
  by_cases htwo : ∃ a b : V, a ≠ b ∧ fixed a ∧ fixed b
  · obtain ⟨a, b, hab, ha, hb'⟩ := htwo
    by_cases hthree : ∃ c, c ≠ a ∧ c ≠ b ∧ fixed c
    · obtain ⟨c, hca, hcb, hc⟩ := hthree
      obtain ⟨σ, hσ⟩ := hdeck
      apply reconstruct_of_three_fixed G H hn σ hσ hab hca.symm hcb.symm
      intro u hu
      rcases hu with rfl | rfl | rfl
      · exact ha
      · exact hb'
      · exact hc
    · apply h₂ V G H hn hdeck hb hp
      refine ⟨a, b, hab, ha, hb', ?_⟩
      intro c hc
      by_contra! hn
      exact hthree ⟨c, hn.1, hn.2, hc⟩
  · exact h₁ V G H hn hdeck hb hp htwo

end OMA.R_opg_switching_reconstruction_conjecture_R2_H2_R1
