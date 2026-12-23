import OMAReductions.R_opg_unfriendly_partitions_R2_H2_R1

/-!
# Incorporating finite colour biases without creating an infinite-degree core

We prove `OMA.R_opg_unfriendly_partitions_R2_H2_R1.H2`. Given a countable graph `G` on `V`
with no nonempty infinite-minimum-degree induced subgraph and a finite bias function
`bias : V → Bool → ℕ`, we construct a countable graph `H` on `Vert V bias` consisting of
three root vertices `root 0, root 1, root 2` and three disjoint copies of `(V, G)` (one
for each pair of roots). In copy `p`, each vertex `v` is attached to `bias v true` degree-3
vertices adjacent to the pair of roots `(rootA p, rootB p)` and to `bias v false` two-step
degree-3 gadgets anchored at `(rootA p, rootB p)`.

Every gadget vertex has degree 3 in `H`, so no nonempty subset of `Vert V bias` can have
infinite minimum degree. In any unfriendly colouring `d` of `H`, two of the three roots share
a colour `b₀`, which forces all `pos` gadgets in the corresponding copy `p` to take colour
`!b₀` and all `neg` gadgets to take colour `b₀`. Shifting `d` on copy `p` by `xor b₀` yields
the required biased colouring `c : V → Bool`.
-/

namespace OPGUnfriendlyH2

open OMA.S_opg_unfriendly_partitions

/-- The first root index associated to copy `p : Fin 3`. -/
def rootA : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

/-- The second root index associated to copy `p : Fin 3`. -/
def rootB : Fin 3 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

lemma rootA_ne_rootB (p : Fin 3) : rootA p ≠ rootB p := by
  fin_cases p <;> decide

lemma exists_same_root_color (f : Fin 3 → Bool) :
    ∃ p : Fin 3, f (rootA p) = f (rootB p) := by
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2
  · exact ⟨2, by simp [rootA, rootB, h0, h1]⟩
  · exact ⟨2, by simp [rootA, rootB, h0, h1]⟩
  · exact ⟨1, by simp [rootA, rootB, h0, h2]⟩
  · exact ⟨0, by simp [rootA, rootB, h1, h2]⟩
  · exact ⟨0, by simp [rootA, rootB, h1, h2]⟩
  · exact ⟨1, by simp [rootA, rootB, h0, h2]⟩
  · exact ⟨2, by simp [rootA, rootB, h0, h1]⟩
  · exact ⟨2, by simp [rootA, rootB, h0, h1]⟩

/-- Vertex set of the auxiliary graph `H`. -/
inductive Vert (V : Type) (bias : V → Bool → ℕ) : Type
  | root (i : Fin 3)
  | orig (p : Fin 3) (v : V)
  | pos (p : Fin 3) (vk : Σ v : V, Fin (bias v true))
  | neg (p : Fin 3) (vk : Σ v : V, Fin (bias v false))
  | mid (p : Fin 3) (vk : Σ v : V, Fin (bias v false)) (s : Fin 2)

lemma countable_vert (V : Type) [Countable V] (bias : V → Bool → ℕ) :
    Countable (Vert V bias) := by
  let enc : Vert V bias →
      Fin 3 ⊕ (Fin 3 × V) ⊕ (Fin 3 × Σ v : V, Fin (bias v true)) ⊕
        (Fin 3 × Σ v : V, Fin (bias v false)) ⊕
        (Fin 3 × (Σ v : V, Fin (bias v false)) × Fin 2)
    | .root i => Sum.inl i
    | .orig p v => Sum.inr (Sum.inl (p, v))
    | .pos p vk => Sum.inr (Sum.inr (Sum.inl (p, vk)))
    | .neg p vk => Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, vk))))
    | .mid p vk s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, vk, s))))
  have hinj : Function.Injective enc := by
    intro a b h
    cases a <;> cases b <;> simp [enc] at h
    · exact congrArg Vert.root h
    · rcases h with ⟨rfl, rfl⟩; rfl
    · rcases h with ⟨rfl, rfl⟩; rfl
    · rcases h with ⟨rfl, rfl⟩; rfl
    · rcases h with ⟨rfl, rfl, rfl⟩; rfl
  exact hinj.countable

/-- Directed half-adjacency relation for `H`. -/
def rawAdj {V : Type} (G : SimpleGraph V) (bias : V → Bool → ℕ) :
    Vert V bias → Vert V bias → Prop
  | .orig p v, .orig p' w => p = p' ∧ G.Adj v w
  | .pos p vk, .orig p' w => p = p' ∧ vk.1 = w
  | .pos p _, .root i => i = rootA p ∨ i = rootB p
  | .neg p vk, .orig p' w => p = p' ∧ vk.1 = w
  | .mid p vk _, .neg p' vk' => p = p' ∧ vk = vk'
  | .mid p _ _, .root i => i = rootA p ∨ i = rootB p
  | _, _ => False

/-- The auxiliary simple graph `H`. -/
def auxGraph {V : Type} (G : SimpleGraph V) (bias : V → Bool → ℕ) :
    SimpleGraph (Vert V bias) where
  Adj x y := rawAdj G bias x y ∨ rawAdj G bias y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x h => by
    rcases h with h | h <;> cases x <;> simp [rawAdj] at h⟩

/-- Every `pos` vertex has at most 3 neighbors in `H`. -/
lemma neighborSet_pos_subset {V : Type} (G : SimpleGraph V) (bias : V → Bool → ℕ)
    (p : Fin 3) (vk : Σ v : V, Fin (bias v true)) :
    (auxGraph G bias).neighborSet (.pos p vk) ⊆
      {.root (rootA p), .root (rootB p), .orig p vk.1} := by
  intro u hu
  rcases hu with h | h <;> cases u <;> simp [rawAdj] at h
  · rcases h with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · rcases h with ⟨rfl, rfl⟩
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Every `mid` vertex has at most 3 neighbors in `H`. -/
lemma neighborSet_mid_subset {V : Type} (G : SimpleGraph V) (bias : V → Bool → ℕ)
    (p : Fin 3) (vk : Σ v : V, Fin (bias v false)) (s : Fin 2) :
    (auxGraph G bias).neighborSet (.mid p vk s) ⊆
      {.root (rootA p), .root (rootB p), .neg p vk} := by
  intro u hu
  rcases hu with h | h <;> cases u <;> simp [rawAdj] at h
  · rcases h with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · rcases h with ⟨rfl, rfl⟩
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Every `neg` vertex has at most 3 neighbors in `H`. -/
lemma neighborSet_neg_subset {V : Type} (G : SimpleGraph V) (bias : V → Bool → ℕ)
    (p : Fin 3) (vk : Σ v : V, Fin (bias v false)) :
    (auxGraph G bias).neighborSet (.neg p vk) ⊆
      {.mid p vk 0, .mid p vk 1, .orig p vk.1} := by
  intro u hu
  rcases hu with h | h <;> cases u <;> simp [rawAdj] at h
  · rcases h with ⟨rfl, rfl⟩
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rcases h with ⟨rfl, rfl⟩
    rename_i s
    fin_cases s
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- The auxiliary graph `H` has no nonempty infinite-minimum-degree induced subgraph. -/
lemma no_infinite_core {V : Type} (G : SimpleGraph V)
    (hG : ∀ S : Set V, S.Nonempty → ∃ v ∈ S, (G.neighborSet v ∩ S).Finite)
    (bias : V → Bool → ℕ) :
    ∀ S : Set (Vert V bias), S.Nonempty →
      ∃ w ∈ S, ((auxGraph G bias).neighborSet w ∩ S).Finite := by
  intro S hS
  by_cases hpos : ∃ p vk, Vert.pos p vk ∈ S
  · obtain ⟨p, vk, hmem⟩ := hpos
    refine ⟨.pos p vk, hmem, ?_⟩
    have hfin : ({.root (rootA p), .root (rootB p), .orig p vk.1} : Set (Vert V bias)).Finite := by
      simp
    exact hfin.subset (Set.inter_subset_left.trans (neighborSet_pos_subset G bias p vk))
  by_cases hneg : ∃ p vk, Vert.neg p vk ∈ S
  · obtain ⟨p, vk, hmem⟩ := hneg
    refine ⟨.neg p vk, hmem, ?_⟩
    have hfin : ({.mid p vk 0, .mid p vk 1, .orig p vk.1} : Set (Vert V bias)).Finite := by
      simp
    exact hfin.subset (Set.inter_subset_left.trans (neighborSet_neg_subset G bias p vk))
  by_cases hmid : ∃ p vk s, Vert.mid p vk s ∈ S
  · obtain ⟨p, vk, s, hmem⟩ := hmid
    refine ⟨.mid p vk s, hmem, ?_⟩
    have hfin : ({.root (rootA p), .root (rootB p), .neg p vk} : Set (Vert V bias)).Finite := by
      simp
    exact hfin.subset (Set.inter_subset_left.trans (neighborSet_mid_subset G bias p vk s))
  by_cases horig : ∃ p v, Vert.orig p v ∈ S
  · obtain ⟨p, v₀, hv₀⟩ := horig
    let SV : Set V := {v : V | Vert.orig p v ∈ S}
    obtain ⟨v, hvS, hvFin⟩ := hG SV ⟨v₀, hv₀⟩
    refine ⟨.orig p v, hvS, ?_⟩
    have hsub : (auxGraph G bias).neighborSet (.orig p v) ∩ S ⊆
        Vert.orig p '' (G.neighborSet v ∩ SV) := by
      rintro u ⟨hadj, huS⟩
      cases u with
      | root i =>
        rcases hadj with h | h <;> simp [rawAdj] at h
      | orig p' w =>
        rcases hadj with h | h <;> simp [rawAdj] at h
        · rcases h with ⟨rfl, hvw⟩
          exact ⟨w, ⟨hvw, huS⟩, rfl⟩
        · rcases h with ⟨rfl, hwv⟩
          exact ⟨w, ⟨hwv.symm, huS⟩, rfl⟩
      | pos p' vk => exact (hpos ⟨p', vk, huS⟩).elim
      | neg p' vk => exact (hneg ⟨p', vk, huS⟩).elim
      | mid p' vk s => exact (hmid ⟨p', vk, s, huS⟩).elim
    exact (hvFin.image _).subset hsub
  · obtain ⟨w, hwS⟩ := hS
    refine ⟨w, hwS, ?_⟩
    have hS_sub : S ⊆ Set.range Vert.root := by
      intro u huS
      cases u with
      | root i => exact ⟨i, rfl⟩
      | orig p v => exact (horig ⟨p, v, huS⟩).elim
      | pos p vk => exact (hpos ⟨p, vk, huS⟩).elim
      | neg p vk => exact (hneg ⟨p, vk, huS⟩).elim
      | mid p vk s => exact (hmid ⟨p, vk, s, huS⟩).elim
    exact (Set.finite_range Vert.root).subset (Set.inter_subset_right.trans hS_sub)

/-- If vertex `u` has all its neighbors inside `{a, b, t}` and is adjacent to distinct `a, b`
both coloured `b₀`, then any unfriendly colouring `d` must assign `d u = !b₀`. -/
lemma force_color_of_three_neighbors {W : Type} {H : SimpleGraph W} {d : W → Bool}
    (hd : IsUnfriendly H d) {u a b t : W} {b₀ : Bool}
    (hab : a ≠ b) (hua : H.Adj u a) (hub : H.Adj u b)
    (hda : d a = b₀) (hdb : d b = b₀)
    (hsub : H.neighborSet u ⊆ {a, b, t}) :
    d u = !b₀ := by
  by_contra hne
  have hdu : d u = b₀ := by
    cases h1 : d u <;> cases b₀ <;> simp_all
  have hcard_same : (2 : Cardinal) ≤ Cardinal.mk {w : W // H.Adj u w ∧ d w = d u} := by
    let f : Fin 2 → {w : W // H.Adj u w ∧ d w = d u}
      | ⟨0, _⟩ => ⟨a, hua, hda.trans hdu.symm⟩
      | ⟨1, _⟩ => ⟨b, hub, hdb.trans hdu.symm⟩
    have hinj : Function.Injective f := by
      intro x y hxy
      fin_cases x <;> fin_cases y
      · rfl
      · exact (hab (congrArg Subtype.val hxy)).elim
      · exact (hab (congrArg Subtype.val hxy).symm).elim
      · rfl
    have hle := Cardinal.mk_le_of_injective hinj
    simpa only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_ofNat] using hle
  have hsub_opp : Subsingleton {w : W // H.Adj u w ∧ d w ≠ d u} := by
    constructor
    rintro ⟨w₁, hw₁, hd₁⟩ ⟨w₂, hw₂, hd₂⟩
    have h1 : w₁ = t := by
      have hm := hsub hw₁
      rcases hm with rfl | rfl | rfl
      · exact (hd₁ (hda.trans hdu.symm)).elim
      · exact (hd₁ (hdb.trans hdu.symm)).elim
      · rfl
    have h2 : w₂ = t := by
      have hm := hsub hw₂
      rcases hm with rfl | rfl | rfl
      · exact (hd₂ (hda.trans hdu.symm)).elim
      · exact (hd₂ (hdb.trans hdu.symm)).elim
      · rfl
    exact Subtype.ext (h1.trans h2.symm)
  have hcard_opp : Cardinal.mk {w : W // H.Adj u w ∧ d w ≠ d u} ≤ 1 :=
    Cardinal.le_one_iff_subsingleton.mpr hsub_opp
  have h21 : (2 : Cardinal) ≤ 1 := (hcard_same.trans (hd u)).trans hcard_opp
  norm_num at h21

/-- Main theorem proving `OMA.R_opg_unfriendly_partitions_R2_H2_R1.H2`. -/
theorem proof_H2 : OMA.R_opg_unfriendly_partitions_R2_H2_R1.H2 := by
  intro V _ G hG bias
  refine ⟨Vert V bias, auxGraph G bias, countable_vert V bias, no_infinite_core G hG bias, ?_⟩
  intro d hd
  obtain ⟨p, hp⟩ := exists_same_root_color (fun i => d (.root i))
  set b₀ : Bool := d (.root (rootA p)) with hb₀_def
  have hrootB : d (.root (rootB p)) = b₀ := hp.symm
  have hroot_ne : (Vert.root (rootA p) : Vert V bias) ≠ .root (rootB p) := by
    intro h
    exact rootA_ne_rootB p (Vert.root.inj h)
  -- Force colours of all `pos`, `mid`, and `neg` vertices in copy `p`.
  have hpos_col : ∀ (vk : Σ v : V, Fin (bias v true)), d (.pos p vk) = !b₀ := by
    intro vk
    exact force_color_of_three_neighbors hd hroot_ne
      (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))
      hb₀_def.symm hrootB (neighborSet_pos_subset G bias p vk)
  have hmid_col : ∀ (vk : Σ v : V, Fin (bias v false)) (s : Fin 2), d (.mid p vk s) = !b₀ := by
    intro vk s
    exact force_color_of_three_neighbors hd hroot_ne
      (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))
      hb₀_def.symm hrootB (neighborSet_mid_subset G bias p vk s)
  have hneg_col : ∀ (vk : Σ v : V, Fin (bias v false)), d (.neg p vk) = b₀ := by
    intro vk
    have hmid_ne : (Vert.mid p vk 0 : Vert V bias) ≠ .mid p vk 1 := by
      intro h
      have h01 : (0 : Fin 2) = 1 := by
        injection h
      exact absurd h01 (by decide)
    have h := force_color_of_three_neighbors (u := .neg p vk) hd hmid_ne
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (hmid_col vk 0) (hmid_col vk 1) (neighborSet_neg_subset G bias p vk)
    simpa only [Bool.not_not] using h
  -- Define shifted colouring `c : V → Bool`.
  let c : V → Bool := fun v => xor b₀ (d (.orig p v))
  have hc_iff (w : V) (t : Bool) : c w = t ↔ d (.orig p w) = xor b₀ t := by
    dsimp only [c]
    cases b₀ <;> cases d (.orig p w) <;> cases t <;> decide
  have hcard_color (v : V) (t : Bool) :
      Cardinal.mk {u : Vert V bias // (auxGraph G bias).Adj (.orig p v) u ∧ d u = xor b₀ t} =
        Cardinal.mk {w : V // G.Adj v w ∧ c w = t} + (bias v t : Cardinal) := by
    cases t with
    | true =>
      have hx : xor b₀ true = !b₀ := by cases b₀ <;> rfl
      let e :
          {u : Vert V bias // (auxGraph G bias).Adj (.orig p v) u ∧ d u = xor b₀ true} ≃
            {w : V // G.Adj v w ∧ c w = true} ⊕ Fin (bias v true) :=
        { toFun := fun ⟨u, hadj, hdu⟩ =>
            match u, hadj, hdu with
            | .root i, hadj, _ =>
              False.elim (by rcases hadj with h | h <;> simp [rawAdj] at h)
            | .mid _ _ _, hadj, _ =>
              False.elim (by rcases hadj with h | h <;> simp [rawAdj] at h)
            | .orig p' w, hadj, hdu =>
              have hp' : p' = p ∧ G.Adj v w := by
                rcases hadj with h | h <;> simp [rawAdj] at h
                · exact ⟨h.1.symm, h.2⟩
                · exact ⟨h.1, h.2.symm⟩
              Sum.inl ⟨w, hp'.2, (hc_iff w true).mpr (hp'.1 ▸ hdu)⟩
            | .pos p' ⟨v', k⟩, hadj, _ =>
              have hpv : p' = p ∧ v' = v := by
                rcases hadj with h | h <;> simp [rawAdj] at h
                exact h
              Sum.inr (hpv.2 ▸ k)
            | .neg p' ⟨v', k⟩, hadj, hdu =>
              False.elim (by
                have hpv : p' = p ∧ v' = v := by
                  rcases hadj with h | h <;> simp [rawAdj] at h
                  exact h
                have hcol := hneg_col ⟨v', k⟩
                rw [hpv.1] at hdu
                rw [hcol, hx] at hdu
                exact absurd hdu (by cases b₀ <;> decide))
          invFun := fun
            | Sum.inl ⟨w, hvw, hcw⟩ =>
              ⟨.orig p w, Or.inl ⟨rfl, hvw⟩, (hc_iff w true).mp hcw⟩
            | Sum.inr k =>
              ⟨.pos p ⟨v, k⟩, Or.inr ⟨rfl, rfl⟩, (hpos_col ⟨v, k⟩).trans hx.symm⟩
          left_inv := by
            rintro ⟨u, hadj, hdu⟩
            cases u with
            | root i => exact False.elim (by rcases hadj with h | h <;> simp [rawAdj] at h)
            | mid _ _ _ => exact False.elim (by rcases hadj with h | h <;> simp [rawAdj] at h)
            | orig p' w =>
              have hp' : p' = p := by
                rcases hadj with h | h <;> simp [rawAdj] at h
                · exact h.1.symm
                · exact h.1
              subst hp'; rfl
            | pos p' vk =>
              rcases vk with ⟨v', k⟩
              have hpv : p' = p ∧ v' = v := by
                rcases hadj with h | h <;> simp [rawAdj] at h
                exact h
              rcases hpv with ⟨rfl, rfl⟩
              rfl
            | neg p' vk =>
              rcases vk with ⟨v', k⟩
              have hpv : p' = p ∧ v' = v := by
                rcases hadj with h | h <;> simp [rawAdj] at h
                exact h
              rcases hpv with ⟨rfl, rfl⟩
              rw [hneg_col ⟨v', k⟩, hx] at hdu
              exact False.elim (absurd hdu (by cases b₀ <;> decide))
          right_inv := by
            rintro (⟨w, hvw, hcw⟩ | k) <;> rfl }
      rw [Cardinal.mk_congr e, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_fin]
    | false =>
      have hx : xor b₀ false = b₀ := by cases b₀ <;> rfl
      let e :
          {u : Vert V bias // (auxGraph G bias).Adj (.orig p v) u ∧ d u = xor b₀ false} ≃
            {w : V // G.Adj v w ∧ c w = false} ⊕ Fin (bias v false) :=
        { toFun := fun ⟨u, hadj, hdu⟩ =>
            match u, hadj, hdu with
            | .root i, hadj, _ =>
              False.elim (by rcases hadj with h | h <;> simp [rawAdj] at h)
            | .mid _ _ _, hadj, _ =>
              False.elim (by rcases hadj with h | h <;> simp [rawAdj] at h)
            | .orig p' w, hadj, hdu =>
              have hp' : p' = p ∧ G.Adj v w := by
                rcases hadj with h | h <;> simp [rawAdj] at h
                · exact ⟨h.1.symm, h.2⟩
                · exact ⟨h.1, h.2.symm⟩
              Sum.inl ⟨w, hp'.2, (hc_iff w false).mpr (hp'.1 ▸ hdu)⟩
            | .pos p' ⟨v', k⟩, hadj, hdu =>
              False.elim (by
                have hpv : p' = p ∧ v' = v := by
                  rcases hadj with h | h <;> simp [rawAdj] at h
                  exact h
                have hcol := hpos_col ⟨v', k⟩
                rw [hpv.1] at hdu
                rw [hcol, hx] at hdu
                exact absurd hdu (by cases b₀ <;> decide))
            | .neg p' ⟨v', k⟩, hadj, _ =>
              have hpv : p' = p ∧ v' = v := by
                rcases hadj with h | h <;> simp [rawAdj] at h
                exact h
              Sum.inr (hpv.2 ▸ k)
          invFun := fun
            | Sum.inl ⟨w, hvw, hcw⟩ =>
              ⟨.orig p w, Or.inl ⟨rfl, hvw⟩, (hc_iff w false).mp hcw⟩
            | Sum.inr k =>
              ⟨.neg p ⟨v, k⟩, Or.inr ⟨rfl, rfl⟩, (hneg_col ⟨v, k⟩).trans hx.symm⟩
          left_inv := by
            rintro ⟨u, hadj, hdu⟩
            cases u with
            | root i => exact False.elim (by rcases hadj with h | h <;> simp [rawAdj] at h)
            | mid _ _ _ => exact False.elim (by rcases hadj with h | h <;> simp [rawAdj] at h)
            | orig p' w =>
              have hp' : p' = p := by
                rcases hadj with h | h <;> simp [rawAdj] at h
                · exact h.1.symm
                · exact h.1
              subst hp'; rfl
            | pos p' vk =>
              rcases vk with ⟨v', k⟩
              have hpv : p' = p ∧ v' = v := by
                rcases hadj with h | h <;> simp [rawAdj] at h
                exact h
              rcases hpv with ⟨rfl, rfl⟩
              rw [hpos_col ⟨v', k⟩, hx] at hdu
              exact False.elim (absurd hdu (by cases b₀ <;> decide))
            | neg p' vk =>
              rcases vk with ⟨v', k⟩
              have hpv : p' = p ∧ v' = v := by
                rcases hadj with h | h <;> simp [rawAdj] at h
                exact h
              rcases hpv with ⟨rfl, rfl⟩
              rfl
          right_inv := by
            rintro (⟨w, hvw, hcw⟩ | k) <;> rfl }
      rw [Cardinal.mk_congr e, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_fin]
  refine ⟨c, fun v => ?_⟩
  have h1 :
      Cardinal.mk {u : Vert V bias // (auxGraph G bias).Adj (.orig p v) u ∧ d u = d (.orig p v)} =
        Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} + (bias v (c v) : Cardinal) := by
    have hEq : d (.orig p v) = xor b₀ (c v) := (hc_iff v (c v)).mp rfl
    rw [hEq]
    exact hcard_color v (c v)
  have h2 :
      Cardinal.mk {u : Vert V bias // (auxGraph G bias).Adj (.orig p v) u ∧ d u ≠ d (.orig p v)} =
        Cardinal.mk {w : V // G.Adj v w ∧ c w = !(c v)} + (bias v (!(c v)) : Cardinal) := by
    have hNe (u : Vert V bias) : d u ≠ d (.orig p v) ↔ d u = xor b₀ (!(c v)) := by
      dsimp only [c]
      cases b₀ <;> cases d u <;> cases d (.orig p v) <;> decide
    have eNe :
        {u : Vert V bias // (auxGraph G bias).Adj (.orig p v) u ∧ d u ≠ d (.orig p v)} ≃
          {u : Vert V bias // (auxGraph G bias).Adj (.orig p v) u ∧ d u = xor b₀ (!(c v))} :=
      Equiv.subtypeEquivRight fun u => and_congr_right fun _ => hNe u
    rw [Cardinal.mk_congr eNe]
    exact hcard_color v (!(c v))
  rw [← h1, ← h2]
  exact hd (.orig p v)

end OPGUnfriendlyH2

theorem OMA.solution : OMA.R_opg_unfriendly_partitions_R2_H2_R1.H2 := OPGUnfriendlyH2.proof_H2
