import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1

/-!
# Closed-Form 12-Coloring for Erdős #19 Step R1.H2.R1.H3 (`51 FOR 51`)

Proof of `Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3`:
any linear hypergraph `L` on `Fin 12` containing a 6-point line `b`, with all other lines of
size `2` or `3`, every point of `b` on at most two 3-point lines, at least four points of `b`
on two 3-point lines, and no 3-point line disjoint from `b`, admits a proper 12-coloring of
its intersecting lines.

1. Normalize `Fin 12` so `b = {6,7,8,9,10,11}` and assign color `0` to `b`. Every other line
   is an edge `{u, v}` in `K₆`, a 3-point line `{x, u, v}` with `x ∈ b` and `{u, v} ∈ K₆`, or
   a bipartite 2-point line `{x, u}`.
2. Average collisions across all `6` one-factorizations `F₀..F₅` of `K₆`: each vertex-disjoint
   pair of edges in `K₆` collides in exactly `2` of the `6` factorizations, so
   `∑ i : Fin 6, collisions(i) = 2 * t ≤ 12`, where `4 ≤ t ≤ 6` is the number of `x ∈ b`
   lying on two 3-point lines.
3. **Subcase 1 (`∃ i, collisions(i) ≤ 1`):** Color `K₆` lines with `1 + F i u v ∈ {1..5}`
   and bipartite 2-point lines with a Latin square `6 + (π(x - 6) + u) % 6 ∈ {6..11}`. If
   `collisions(i) = 1` at `x₀`, pick another `y ≠ x₀` on two 3-point lines; by `4 + 4 > 6`
   they share a vertex `v₀` of one of `x₀`'s 3-point lines `{x₀, u₀, v₀}`, and aligning `π`
   so `π(x₀) = 0`, `π(y) = (u₀ - v₀) % 6` frees color `6 + u₀` for `{x₀, u₀, v₀}`.
4. **Subcase 2 (`∀ i, 2 ≤ collisions(i)`):** Then `t = 6` and `collisions(0) = 2`. There are
   `12` three-point lines touching `b` covering `12` of the `15` edges of `K₆`, so every `x ∈ b`
   has degree `≤ 2 ≤ 4` and every `u < 6` has degree `≤ 6 - (5 - 3) = 4` in the bipartite
   2-point graph `G_cross`. By König's 4-edge-coloring theorem (proved directly via alternating
   Kempe-chain augmentation), `G_cross` 4-colors in `{8,9,10,11}`, while `F₀` plus colors
   `6, 7` for the two colliding 3-point lines colors all `K₆` lines.
-/

namespace Erdos19H2H3

open Finset

private def B0 : Finset (Fin 12) := {6, 7, 8, 9, 10, 11}

private def liftX (x : Fin 6) : Fin 12 := ⟨x.val + 6, by omega⟩
private def liftU (u : Fin 6) : Fin 12 := ⟨u.val, by omega⟩

private lemma liftX_injective : Function.Injective liftX := by
  intro a b h
  have := congrArg Fin.val h; dsimp [liftX] at this
  exact Fin.ext (by omega)

private lemma liftU_injective : Function.Injective liftU := by
  intro a b h
  have := congrArg Fin.val h; dsimp [liftU] at this
  exact Fin.ext (by omega)

private lemma liftX_ne_liftU (x u : Fin 6) : liftX x ≠ liftU u := by
  intro h
  have := congrArg Fin.val h; dsimp [liftX, liftU] at this
  omega

private lemma mem_B0_iff (z : Fin 12) : z ∈ B0 ↔ 6 ≤ z.val := by
  fin_cases z <;> decide

/-- The 6 one-factorizations of `K₆` as symmetric tables `Fin 6 → Fin 6 → Fin 5`. -/
private def F : Fin 6 → Fin 6 → Fin 6 → Fin 5
  | 0 => fun u v =>
      match u.val, v.val with
      | 0, 1 | 1, 0 | 2, 3 | 3, 2 | 4, 5 | 5, 4 => 0
      | 0, 2 | 2, 0 | 1, 4 | 4, 1 | 3, 5 | 5, 3 => 1
      | 0, 3 | 3, 0 | 1, 5 | 5, 1 | 2, 4 | 4, 2 => 2
      | 0, 4 | 4, 0 | 1, 3 | 3, 1 | 2, 5 | 5, 2 => 3
      | 0, 5 | 5, 0 | 1, 2 | 2, 1 | 3, 4 | 4, 3 => 4
      | _, _ => 0
  | 1 => fun u v =>
      match u.val, v.val with
      | 0, 1 | 1, 0 | 2, 3 | 3, 2 | 4, 5 | 5, 4 => 0
      | 0, 2 | 2, 0 | 1, 5 | 5, 1 | 3, 4 | 4, 3 => 1
      | 0, 3 | 3, 0 | 1, 4 | 4, 1 | 2, 5 | 5, 2 => 2
      | 0, 4 | 4, 0 | 1, 2 | 2, 1 | 3, 5 | 5, 3 => 3
      | 0, 5 | 5, 0 | 1, 3 | 3, 1 | 2, 4 | 4, 2 => 4
      | _, _ => 0
  | 2 => fun u v =>
      match u.val, v.val with
      | 0, 1 | 1, 0 | 2, 4 | 4, 2 | 3, 5 | 5, 3 => 0
      | 0, 2 | 2, 0 | 1, 3 | 3, 1 | 4, 5 | 5, 4 => 1
      | 0, 3 | 3, 0 | 1, 4 | 4, 1 | 2, 5 | 5, 2 => 2
      | 0, 4 | 4, 0 | 1, 5 | 5, 1 | 2, 3 | 3, 2 => 3
      | 0, 5 | 5, 0 | 1, 2 | 2, 1 | 3, 4 | 4, 3 => 4
      | _, _ => 0
  | 3 => fun u v =>
      match u.val, v.val with
      | 0, 1 | 1, 0 | 2, 4 | 4, 2 | 3, 5 | 5, 3 => 0
      | 0, 2 | 2, 0 | 1, 5 | 5, 1 | 3, 4 | 4, 3 => 1
      | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 4, 5 | 5, 4 => 2
      | 0, 4 | 4, 0 | 1, 3 | 3, 1 | 2, 5 | 5, 2 => 3
      | 0, 5 | 5, 0 | 1, 4 | 4, 1 | 2, 3 | 3, 2 => 4
      | _, _ => 0
  | 4 => fun u v =>
      match u.val, v.val with
      | 0, 1 | 1, 0 | 2, 5 | 5, 2 | 3, 4 | 4, 3 => 0
      | 0, 2 | 2, 0 | 1, 3 | 3, 1 | 4, 5 | 5, 4 => 1
      | 0, 3 | 3, 0 | 1, 5 | 5, 1 | 2, 4 | 4, 2 => 2
      | 0, 4 | 4, 0 | 1, 2 | 2, 1 | 3, 5 | 5, 3 => 3
      | 0, 5 | 5, 0 | 1, 4 | 4, 1 | 2, 3 | 3, 2 => 4
      | _, _ => 0
  | 5 => fun u v =>
      match u.val, v.val with
      | 0, 1 | 1, 0 | 2, 5 | 5, 2 | 3, 4 | 4, 3 => 0
      | 0, 2 | 2, 0 | 1, 4 | 4, 1 | 3, 5 | 5, 3 => 1
      | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 4, 5 | 5, 4 => 2
      | 0, 4 | 4, 0 | 1, 5 | 5, 1 | 2, 3 | 3, 2 => 3
      | 0, 5 | 5, 0 | 1, 3 | 3, 1 | 2, 4 | 4, 2 => 4
      | _, _ => 0

private lemma F_symm (i u v : Fin 6) : F i u v = F i v u := by
  revert i u v; decide

private lemma F_proper (i u v w : Fin 6) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    F i u v ≠ F i u w := by
  revert i u v w huv huw hvw; decide

private lemma F_pair_count (u₁ v₁ u₂ v₂ : Fin 6)
    (h1 : u₁ < v₁) (h2 : u₂ < v₂) (h3 : u₁ < u₂)
    (h12 : u₁ ≠ v₂) (h21 : v₁ ≠ u₂) (h22 : v₁ ≠ v₂) :
    (univ.filter fun i : Fin 6 => F i u₁ v₁ = F i u₂ v₂).card = 2 := by
  revert u₁ v₁ u₂ v₂ h1 h2 h3 h12 h21 h22; decide

private lemma F_pair_count_any (u₁ v₁ u₂ v₂ : Fin 6)
    (huv1 : u₁ ≠ v₁) (huv2 : u₂ ≠ v₂)
    (h11 : u₁ ≠ u₂) (h12 : u₁ ≠ v₂) (h21 : v₁ ≠ u₂) (h22 : v₁ ≠ v₂) :
    (univ.filter fun i : Fin 6 => F i u₁ v₁ = F i u₂ v₂).card = 2 := by
  wlog hlt1 : u₁ < v₁ generalizing u₁ v₁
  · rw [show (univ.filter fun i : Fin 6 => F i u₁ v₁ = F i u₂ v₂) =
        univ.filter fun i : Fin 6 => F i v₁ u₁ = F i u₂ v₂ by
        ext i; simp [F_symm]]
    exact this v₁ u₁ huv1.symm h21 h22 h11 h12 (lt_of_le_of_ne (not_lt.mp hlt1) huv1.symm)
  wlog hlt2 : u₂ < v₂ generalizing u₂ v₂
  · rw [show (univ.filter fun i : Fin 6 => F i u₁ v₁ = F i u₂ v₂) =
        univ.filter fun i : Fin 6 => F i u₁ v₁ = F i v₂ u₂ by
        ext i; simp [F_symm]]
    exact this v₂ u₂ huv2.symm h12 h11 h22 h21 (lt_of_le_of_ne (not_lt.mp hlt2) huv2.symm)
  rcases lt_or_gt_of_ne h11 with hlt | hgt
  · exact F_pair_count u₁ v₁ u₂ v₂ hlt1 hlt2 hlt h12 h21 h22
  · rw [show (univ.filter fun i : Fin 6 => F i u₁ v₁ = F i u₂ v₂) =
        univ.filter fun i : Fin 6 => F i u₂ v₂ = F i u₁ v₁ by
        ext i; simp [eq_comm]]
    exact F_pair_count u₂ v₂ u₁ v₁ hlt2 hlt1 hgt h21.symm h12.symm h22.symm

/-- König's 4-edge-coloring theorem for bipartite graphs on `Fin 6 × Fin 6` of max degree `≤ 4`,
proved directly via alternating `(c₁, c₂)` Kempe-chain augmentation. -/
private lemma konig_four_color (G : Finset (Fin 6 × Fin 6))
    (hdegL : ∀ x : Fin 6, (G.filter fun p => p.1 = x).card ≤ 4)
    (hdegR : ∀ u : Fin 6, (G.filter fun p => p.2 = u).card ≤ 4) :
    ∃ col : Fin 6 × Fin 6 → Fin 4,
      ∀ p ∈ G, ∀ q ∈ G, p ≠ q → (p.1 = q.1 ∨ p.2 = q.2) → col p ≠ col q := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ h => absurd h (notMem_empty _)⟩
  | @insert e S heS ih =>
    obtain ⟨x₀, u₀⟩ := e
    have hdegL_S : ∀ x : Fin 6, (S.filter fun p => p.1 = x).card ≤ 4 := fun x =>
      le_trans (card_le_card (filter_subset_filter _ (subset_insert _ _))) (hdegL x)
    have hdegR_S : ∀ u : Fin 6, (S.filter fun p => p.2 = u).card ≤ 4 := fun u =>
      le_trans (card_le_card (filter_subset_filter _ (subset_insert _ _))) (hdegR u)
    obtain ⟨col, hcol⟩ := ih hdegL_S hdegR_S
    -- In S, x₀ has ≤ 3 incident edges and u₀ has ≤ 3 incident edges
    have hx0_lt : (S.filter fun p => p.1 = x₀).card < 4 := by
      have h1 : (insert (x₀, u₀) S).filter (fun p => p.1 = x₀) =
          insert (x₀, u₀) (S.filter fun p => p.1 = x₀) := by
        ext p; simp only [mem_filter, mem_insert]; aesop
      have hnot : (x₀, u₀) ∉ S.filter (fun p => p.1 = x₀) := fun h => heS (mem_filter.mp h).1
      have hle := hdegL x₀
      rw [h1, card_insert_of_notMem hnot] at hle
      omega
    have hu0_lt : (S.filter fun p => p.2 = u₀).card < 4 := by
      have h1 : (insert (x₀, u₀) S).filter (fun p => p.2 = u₀) =
          insert (x₀, u₀) (S.filter fun p => p.2 = u₀) := by
        ext p; simp only [mem_filter, mem_insert]; aesop
      have hnot : (x₀, u₀) ∉ S.filter (fun p => p.2 = u₀) := fun h => heS (mem_filter.mp h).1
      have hle := hdegR u₀
      rw [h1, card_insert_of_notMem hnot] at hle
      omega
    -- Pick a free color c₁ at x₀ and a free color c₂ at u₀
    have hc1_ex : (univ \ (S.filter fun p => p.1 = x₀).image col).Nonempty := by
      rw [← card_pos, card_sdiff, inter_univ]
      have h1 : ((S.filter fun p => p.1 = x₀).image col).card ≤ (S.filter fun p => p.1 = x₀).card :=
        card_image_le
      have h2 : (univ : Finset (Fin 4)).card = 4 := by decide
      omega
    have hc2_ex : (univ \ (S.filter fun p => p.2 = u₀).image col).Nonempty := by
      rw [← card_pos, card_sdiff, inter_univ]
      have h1 : ((S.filter fun p => p.2 = u₀).image col).card ≤ (S.filter fun p => p.2 = u₀).card :=
        card_image_le
      have h2 : (univ : Finset (Fin 4)).card = 4 := by decide
      omega
    obtain ⟨c₁, hc1_mem⟩ := hc1_ex
    obtain ⟨c₂, hc2_mem⟩ := hc2_ex
    have hc1_free : ∀ u : Fin 6, (x₀, u) ∈ S → col (x₀, u) ≠ c₁ := by
      intro u hu hEq
      exact (mem_sdiff.mp hc1_mem).2 (mem_image.mpr ⟨(x₀, u), mem_filter.mpr ⟨hu, rfl⟩, hEq⟩)
    have hc2_free : ∀ x : Fin 6, (x, u₀) ∈ S → col (x, u₀) ≠ c₂ := by
      intro x hx hEq
      exact (mem_sdiff.mp hc2_mem).2 (mem_image.mpr ⟨(x, u₀), mem_filter.mpr ⟨hx, rfl⟩, hEq⟩)
    by_cases hceq : c₁ = c₂
    · subst hceq
      refine ⟨fun p => if p = (x₀, u₀) then c₁ else col p, ?_⟩
      intro p hp q hq hpq hadj
      rcases mem_insert.mp hp with rfl | hpS <;> rcases mem_insert.mp hq with rfl | hqS
      · exact absurd rfl hpq
      · simp only [↓reduceIte, if_neg hpq.symm]
        rcases hadj with h1 | h2
        · cases q with | mk q1 q2 => dsimp at h1; subst h1; exact (hc1_free q2 hqS).symm
        · cases q with | mk q1 q2 => dsimp at h2; subst h2; exact (hc2_free q1 hqS).symm
      · simp only [if_neg hpq, ↓reduceIte]
        rcases hadj with h1 | h2
        · cases p with | mk p1 p2 => dsimp at h1; subst h1; exact hc1_free p2 hpS
        · cases p with | mk p1 p2 => dsimp at h2; subst h2; exact hc2_free p1 hpS
      · have hpe : p ≠ (x₀, u₀) := fun h => heS (h ▸ hpS)
        have hqe : q ≠ (x₀, u₀) := fun h => heS (h ▸ hqS)
        simp only [if_neg hpe, if_neg hqe]
        exact hcol p hpS q hqS hpq hadj
    · -- Alternating (c₁, c₂) Kempe chain starting at u₀ on the right!
      let reach : ℕ → (Fin 6 → Prop) × (Fin 6 → Prop) :=
        Nat.rec (fun _ => False, fun u => u = u₀)
          (fun _ prev =>
            (fun x => prev.1 x ∨ ∃ u, prev.2 u ∧ (x, u) ∈ S ∧ col (x, u) = c₁,
             fun u => prev.2 u ∨ ∃ x, prev.1 x ∧ (x, u) ∈ S ∧ col (x, u) = c₂))
      let inL : Fin 6 → Prop := fun x => ∃ n, (reach n).1 x
      let inR : Fin 6 → Prop := fun u => ∃ n, (reach n).2 u
      have hinR_u0 : inR u₀ := ⟨0, rfl⟩
      have hinL_step : ∀ n x, (reach n).1 x → ∃ u, (reach n).2 u ∧ (x, u) ∈ S ∧ col (x, u) = c₁ := by
        intro n
        induction n with
        | zero => intro x hx; exact False.elim hx
        | succ n ih_n =>
          intro x hx
          rcases hx with hprev | ⟨u, hu, hS, hc⟩
          · obtain ⟨u, hu, hS, hc⟩ := ih_n x hprev
            exact ⟨u, Or.inl hu, hS, hc⟩
          · exact ⟨u, Or.inl hu, hS, hc⟩
      have hinR_step : ∀ n u, (reach n).2 u →
          u = u₀ ∨ ∃ x, (reach n).1 x ∧ (x, u) ∈ S ∧ col (x, u) = c₂ := by
        intro n
        induction n with
        | zero => intro u hu; exact Or.inl hu
        | succ n ih_n =>
          intro u hu
          rcases hu with hprev | ⟨x, hx, hS, hc⟩
          · rcases ih_n u hprev with rfl | ⟨x, hx, hS, hc⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨x, Or.inl hx, hS, hc⟩
          · exact Or.inr ⟨x, Or.inl hx, hS, hc⟩
      have hnot_inL_x0 : ¬ inL x₀ := by
        rintro ⟨n, hn⟩
        obtain ⟨u, _, hS, hc⟩ := hinL_step n x₀ hn
        exact hc1_free u hS hc
      have hiff_c1 : ∀ x u, (x, u) ∈ S → col (x, u) = c₁ → (inL x ↔ inR u) := by
        intro x u hS hc
        constructor
        · rintro ⟨n, hn⟩
          obtain ⟨u', hu', hS', hc'⟩ := hinL_step n x hn
          have huu' : u = u' := by
            by_contra hne
            exact hcol (x, u) hS (x, u') hS' (fun h => hne (Prod.mk.inj h).2) (Or.inl rfl)
              (hc.trans hc'.symm)
          exact ⟨n, huu'.symm ▸ hu'⟩
        · rintro ⟨n, hn⟩
          exact ⟨n + 1, Or.inr ⟨u, hn, hS, hc⟩⟩
      have hiff_c2 : ∀ x u, (x, u) ∈ S → col (x, u) = c₂ → (inL x ↔ inR u) := by
        intro x u hS hc
        constructor
        · rintro ⟨n, hn⟩
          exact ⟨n + 1, Or.inr ⟨x, hn, hS, hc⟩⟩
        · rintro ⟨n, hn⟩
          rcases hinR_step n u hn with rfl | ⟨x', hx', hS', hc'⟩
          · exact absurd hc (hc2_free x hS)
          · have hxx' : x = x' := by
              by_contra hne
              exact hcol (x, u) hS (x', u) hS' (fun h => hne (Prod.mk.inj h).1) (Or.inr rfl)
                (hc.trans hc'.symm)
            exact ⟨n, hxx'.symm ▸ hx'⟩
      -- Swap c₁ ↔ c₂ on every edge (x, u) ∈ S with inL x, and color (x₀, u₀) with c₁!
      let swapC : Fin 4 → Fin 4 := fun c => if c = c₁ then c₂ else if c = c₂ then c₁ else c
      have hswap_inj : Function.Injective swapC := by
        intro a b h
        dsimp only [swapC] at h
        split_ifs at h <;> subst_vars <;> first | rfl | exact absurd h hceq | exact absurd h.symm hceq | contradiction
      let col' : Fin 6 × Fin 6 → Fin 4 := fun p =>
        if p = (x₀, u₀) then c₁
        else if inL p.1 then swapC (col p) else col p
      refine ⟨col', ?_⟩
      intro p hp q hq hpq hadj
      rcases mem_insert.mp hp with rfl | hpS <;> rcases mem_insert.mp hq with rfl | hqS
      · exact absurd rfl hpq
      · dsimp only [col']
        rw [if_pos rfl, if_neg hpq.symm]
        rcases hadj with h1 | h2
        · cases q with | mk q1 q2 =>
          dsimp at h1; subst h1
          rw [if_neg hnot_inL_x0]
          exact (hc1_free q2 hqS).symm
        · cases q with | mk q1 q2 =>
          dsimp at h2; subst h2
          by_cases hc : col (q1, u₀) = c₁
          · have hqL : inL q1 := (hiff_c1 q1 u₀ hqS hc).mpr hinR_u0
            rw [if_pos hqL]
            dsimp only [swapC]; rw [if_pos hc]; exact hceq
          · have hc2 : col (q1, u₀) ≠ c₂ := hc2_free q1 hqS
            by_cases hqL : inL q1
            · rw [if_pos hqL]; dsimp only [swapC]; rw [if_neg hc, if_neg hc2]; exact Ne.symm hc
            · rw [if_neg hqL]; exact Ne.symm hc
      · dsimp only [col']
        rw [if_neg hpq, if_pos rfl]
        rcases hadj with h1 | h2
        · cases p with | mk p1 p2 =>
          dsimp at h1; subst h1
          rw [if_neg hnot_inL_x0]
          exact hc1_free p2 hpS
        · cases p with | mk p1 p2 =>
          dsimp at h2; subst h2
          by_cases hc : col (p1, p2) = c₁
          · have hpL : inL p1 := (hiff_c1 p1 p2 hpS hc).mpr hinR_u0
            rw [if_pos hpL]
            dsimp only [swapC]; rw [if_pos hc]; exact Ne.symm hceq
          · have hc2 : col (p1, p2) ≠ c₂ := hc2_free p1 hpS
            by_cases hpL : inL p1
            · rw [if_pos hpL]; dsimp only [swapC]; rw [if_neg hc, if_neg hc2]; exact hc
            · rw [if_neg hpL]; exact hc
      · have hpe : p ≠ (x₀, u₀) := fun h => heS (h ▸ hpS)
        have hqe : q ≠ (x₀, u₀) := fun h => heS (h ▸ hqS)
        dsimp only [col']
        rw [if_neg hpe, if_neg hqe]
        have hne_old : col p ≠ col q := hcol p hpS q hqS hpq hadj
        rcases hadj with h1 | h2
        · rw [h1]
          split_ifs
          · exact hswap_inj.ne hne_old
          · exact hne_old
        · cases p with | mk p1 p2 =>
          cases q with | mk q1 q2 =>
          dsimp at h2; subst h2
          by_cases hp12 : col (p1, p2) = c₁ ∨ col (p1, p2) = c₂
          · by_cases hq12 : col (q1, p2) = c₁ ∨ col (q1, p2) = c₂
            · have hp_iff : inL p1 ↔ inR p2 :=
                hp12.elim (hiff_c1 p1 p2 hpS) (hiff_c2 p1 p2 hpS)
              have hq_iff : inL q1 ↔ inR p2 :=
                hq12.elim (hiff_c1 q1 p2 hqS) (hiff_c2 q1 p2 hqS)
              have hsame : inL p1 ↔ inL q1 := hp_iff.trans hq_iff.symm
              by_cases hL : inL p1
              · rw [if_pos hL, if_pos (hsame.mp hL)]; exact hswap_inj.ne hne_old
              · rw [if_neg hL, if_neg (fun h => hL (hsame.mpr h))]; exact hne_old
            · push Not at hq12
              have hq_fix : (if inL q1 then swapC (col (q1, p2)) else col (q1, p2)) = col (q1, p2) := by
                split_ifs
                · dsimp only [swapC]; rw [if_neg hq12.1, if_neg hq12.2]
                · rfl
              rw [hq_fix]
              split_ifs
              · dsimp only [swapC]
                rcases hp12 with h | h
                · rw [if_pos h]; exact Ne.symm hq12.2
                · rw [if_neg (h ▸ Ne.symm hceq), if_pos h]; exact Ne.symm hq12.1
              · exact hne_old
          · push Not at hp12
            have hp_fix : (if inL p1 then swapC (col (p1, p2)) else col (p1, p2)) = col (p1, p2) := by
              split_ifs
              · dsimp only [swapC]; rw [if_neg hp12.1, if_neg hp12.2]
              · rfl
            rw [hp_fix]
            by_cases hq12 : col (q1, p2) = c₁ ∨ col (q1, p2) = c₂
            · split_ifs
              · dsimp only [swapC]
                rcases hq12 with h | h
                · rw [if_pos h]; exact hp12.2
                · rw [if_neg (h ▸ Ne.symm hceq), if_pos h]; exact hp12.1
              · exact hne_old
            · push Not at hq12
              have hq_fix : (if inL q1 then swapC (col (q1, p2)) else col (q1, p2)) = col (q1, p2) := by
                split_ifs
                · dsimp only [swapC]; rw [if_neg hq12.1, if_neg hq12.2]
                · rfl
              rw [hq_fix]; exact hne_old

private structure IsNorm (L : Finset (Finset (Fin 12))) : Prop where
  mem_B0 : B0 ∈ L
  card_le : ∀ a ∈ L, a ≠ B0 → a.card ≤ 3
  card_ge : ∀ a ∈ L, 2 ≤ a.card
  linear : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1
  deg3_le : ∀ x ∈ B0, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2
  no_disj_3 : ∀ a ∈ L, Disjoint a B0 → a.card ≠ 3
  at_least_4 : 4 ≤ (B0.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card

private lemma not_both_of_two_mem {L : Finset (Finset (Fin 12))} (hN : IsNorm L)
    {A B : Finset (Fin 12)} (hA : A ∈ L) (hB : B ∈ L) (hne : A ≠ B)
    (p q : Fin 12) (hpq : p ≠ q) (hpA : p ∈ A) (hqA : q ∈ A) (hpB : p ∈ B) (hqB : q ∈ B) :
    False := by
  have hsub : ({p, q} : Finset (Fin 12)) ⊆ A ∩ B := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨hpA, hpB⟩
    · exact mem_inter.mpr ⟨hqA, hqB⟩
  have hcard : 2 ≤ (A ∩ B).card := le_trans (by rw [card_pair hpq]) (card_le_card hsub)
  have hle := hN.linear A hA B hB hne
  omega

/-- Classification of every line in a normalized `H2.R1.H3` hypergraph. -/
private inductive NormLine
  | baseB
  | edge2 (u v : Fin 6) (huv : u < v)
  | tri (x u v : Fin 6) (huv : u < v)
  | bip (x u : Fin 6)

private def NormLine.toFinset : NormLine → Finset (Fin 12)
  | .baseB => B0
  | .edge2 u v _ => {liftU u, liftU v}
  | .tri x u v _ => {liftX x, liftU u, liftU v}
  | .bip x u => {liftX x, liftU u}

private lemma classify_norm {L : Finset (Finset (Fin 12))} (hN : IsNorm L)
    {A : Finset (Fin 12)} (hA : A ∈ L) :
    ∃ k : NormLine, k.toFinset = A := by
  by_cases hAB : A = B0
  · exact ⟨.baseB, hAB.symm⟩
  have hcard_le : A.card ≤ 3 := hN.card_le A hA hAB
  have hcard_ge : 2 ≤ A.card := hN.card_ge A hA
  have hAB_le : (A ∩ B0).card ≤ 1 := hN.linear A hA B0 hN.mem_B0 hAB
  have hsub_union : (A \ B0) ∪ (A ∩ B0) = A := sdiff_union_inter A B0
  have hcard_split : (A \ B0).card + (A ∩ B0).card = A.card := by
    rw [← card_union_of_disjoint (disjoint_sdiff_inter A B0), hsub_union]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hAB_le with hAB0 | hAB1
  · have hdisj : Disjoint A B0 := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hAB0)
    have hne3 : A.card ≠ 3 := hN.no_disj_3 A hA hdisj
    have hA2 : A.card = 2 := by omega
    obtain ⟨u, v, huv, hAuv⟩ := card_eq_two.mp hA2
    have hu_lt : u.val < 6 := by
      have : u ∉ B0 := disjoint_left.mp hdisj (hAuv.symm ▸ mem_insert_self _ _)
      have := (mem_B0_iff u).not.mp this; omega
    have hv_lt : v.val < 6 := by
      have : v ∉ B0 := disjoint_left.mp hdisj (hAuv.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      have := (mem_B0_iff v).not.mp this; omega
    let u6 : Fin 6 := ⟨u.val, hu_lt⟩
    let v6 : Fin 6 := ⟨v.val, hv_lt⟩
    have hu6 : liftU u6 = u := Fin.ext rfl
    have hv6 : liftU v6 = v := Fin.ext rfl
    have hne6 : u6 ≠ v6 := fun h => huv (by rw [← hu6, ← hv6, h])
    rcases lt_or_gt_of_ne hne6 with hlt | hgt
    · refine ⟨.edge2 u6 v6 hlt, ?_⟩
      simp [NormLine.toFinset, hu6, hv6, hAuv]
    · refine ⟨.edge2 v6 u6 hgt, ?_⟩
      simp [NormLine.toFinset, hu6, hv6, hAuv, pair_comm]
  · obtain ⟨z, hz_eq⟩ := card_eq_one.mp hAB1
    have hz_mem : z ∈ A ∩ B0 := hz_eq.symm ▸ mem_singleton_self z
    have hz_ge6 : 6 ≤ z.val := (mem_B0_iff z).mp (mem_inter.mp hz_mem).2
    let x6 : Fin 6 := ⟨z.val - 6, by omega⟩
    have hx6 : liftX x6 = z := Fin.ext (by dsimp [liftX, x6]; omega)
    by_cases hS1 : (A \ B0).card = 1
    · obtain ⟨u, hu_eq⟩ := card_eq_one.mp hS1
      have hu_mem : u ∈ A \ B0 := hu_eq.symm ▸ mem_singleton_self u
      have hu_lt : u.val < 6 := by
        have := (mem_B0_iff u).not.mp (mem_sdiff.mp hu_mem).2; omega
      let u6 : Fin 6 := ⟨u.val, hu_lt⟩
      have hu6 : liftU u6 = u := Fin.ext rfl
      refine ⟨.bip x6 u6, ?_⟩
      change ({liftX x6, liftU u6} : Finset (Fin 12)) = A
      rw [hx6, hu6, ← hsub_union, hu_eq, hz_eq]
      ext w; simp [or_comm]
    · have hS2 : (A \ B0).card = 2 := by omega
      obtain ⟨u, v, huv, huv_eq⟩ := card_eq_two.mp hS2
      have hu_lt : u.val < 6 := by
        have : u ∈ A \ B0 := huv_eq.symm ▸ mem_insert_self _ _
        have := (mem_B0_iff u).not.mp (mem_sdiff.mp this).2; omega
      have hv_lt : v.val < 6 := by
        have : v ∈ A \ B0 := huv_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        have := (mem_B0_iff v).not.mp (mem_sdiff.mp this).2; omega
      let u6 : Fin 6 := ⟨u.val, hu_lt⟩
      let v6 : Fin 6 := ⟨v.val, hv_lt⟩
      have hu6 : liftU u6 = u := Fin.ext rfl
      have hv6 : liftU v6 = v := Fin.ext rfl
      have hne6 : u6 ≠ v6 := fun h => huv (by rw [← hu6, ← hv6, h])
      rcases lt_or_gt_of_ne hne6 with hlt | hgt
      · refine ⟨.tri x6 u6 v6 hlt, ?_⟩
        change ({liftX x6, liftU u6, liftU v6} : Finset (Fin 12)) = A
        rw [hx6, hu6, hv6, ← hsub_union, huv_eq, hz_eq]
        ext w; simp [or_comm, or_left_comm]
      · refine ⟨.tri x6 v6 u6 hgt, ?_⟩
        change ({liftX x6, liftU v6, liftU u6} : Finset (Fin 12)) = A
        rw [hx6, hu6, hv6, ← hsub_union, huv_eq, hz_eq]
        ext w; simp [or_comm, or_left_comm]

private lemma two_tris_of_x {L : Finset (Finset (Fin 12))} (hN : IsNorm L)
    (x : Fin 6) (hx2 : 2 ≤ (L.filter fun a => liftX x ∈ a ∧ a.card = 3).card) :
    ∃ (u₁ v₁ u₂ v₂ : Fin 6), u₁ < v₁ ∧ u₂ < v₂ ∧
      u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
      ({liftX x, liftU u₁, liftU v₁} : Finset (Fin 12)) ∈ L ∧
      ({liftX x, liftU u₂, liftU v₂} : Finset (Fin 12)) ∈ L ∧
      ∀ a ∈ L, liftX x ∈ a → a.card = 3 →
        a = {liftX x, liftU u₁, liftU v₁} ∨ a = {liftX x, liftU u₂, liftU v₂} := by
  have hx_eq : (L.filter fun a => liftX x ∈ a ∧ a.card = 3).card = 2 := by
    have hle := hN.deg3_le (liftX x) ((mem_B0_iff _).mpr (by dsimp [liftX]; omega))
    omega
  obtain ⟨A, B, hAB, hAB_eq⟩ := card_eq_two.mp hx_eq
  have hA_mem : A ∈ L ∧ liftX x ∈ A ∧ A.card = 3 := by
    have := mem_filter.mp (hAB_eq.symm ▸ mem_insert_self A {B})
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hB_mem : B ∈ L ∧ liftX x ∈ B ∧ B.card = 3 := by
    have := mem_filter.mp (hAB_eq.symm ▸ mem_insert_of_mem (mem_singleton_self B))
    exact ⟨this.1, this.2.1, this.2.2⟩
  have h_as_tri : ∀ C ∈ L, liftX x ∈ C → C.card = 3 →
      ∃ u v : Fin 6, u < v ∧ C = {liftX x, liftU u, liftU v} := by
    intro C hCL hxC hC3
    obtain ⟨k, hk⟩ := classify_norm hN hCL
    cases k with
    | baseB => rw [← hk] at hC3; dsimp [NormLine.toFinset] at hC3; exact absurd hC3 (by decide)
    | edge2 u v _ =>
      rw [← hk] at hxC
      simp only [NormLine.toFinset, mem_insert, mem_singleton] at hxC
      rcases hxC with h | h <;> exact absurd h (liftX_ne_liftU _ _)
    | bip y u =>
      rw [← hk] at hC3; dsimp [NormLine.toFinset] at hC3
      have : ({liftX y, liftU u} : Finset (Fin 12)).card = 2 := card_pair (liftX_ne_liftU y u)
      omega
    | tri y u v huv =>
      rw [← hk] at hxC
      simp only [NormLine.toFinset, mem_insert, mem_singleton] at hxC
      rcases hxC with h | h | h
      · have hy := liftX_injective h; subst hy
        exact ⟨u, v, huv, hk.symm⟩
      · exact absurd h (liftX_ne_liftU _ _)
      · exact absurd h (liftX_ne_liftU _ _)
  obtain ⟨u₁, v₁, huv₁, rfl⟩ := h_as_tri A hA_mem.1 hA_mem.2.1 hA_mem.2.2
  obtain ⟨u₂, v₂, huv₂, rfl⟩ := h_as_tri B hB_mem.1 hB_mem.2.1 hB_mem.2.2
  have hdisj : ∀ w : Fin 6, liftU w ∈ ({liftX x, liftU u₁, liftU v₁} : Finset (Fin 12)) →
      liftU w ∈ ({liftX x, liftU u₂, liftU v₂} : Finset (Fin 12)) → False := by
    intro w hw1 hw2
    exact not_both_of_two_mem hN hA_mem.1 hB_mem.1 hAB (liftX x) (liftU w)
      (liftX_ne_liftU x w) (by simp) hw1 (by simp) hw2
  refine ⟨u₁, v₁, u₂, v₂, huv₁, huv₂, ?_, ?_, ?_, ?_, hA_mem.1, hB_mem.1, ?_⟩
  · intro h; subst h; exact hdisj u₁ (by simp) (by simp)
  · intro h; subst h; exact hdisj u₁ (by simp) (by simp)
  · intro h; subst h; exact hdisj v₁ (by simp) (by simp)
  · intro h; subst h; exact hdisj v₁ (by simp) (by simp)
  · intro a ha hxa ha3
    have hmem : a ∈ L.filter fun c => liftX x ∈ c ∧ c.card = 3 := mem_filter.mpr ⟨ha, hxa, ha3⟩
    rw [hAB_eq] at hmem
    simpa using hmem

private def Collides (L : Finset (Finset (Fin 12))) (i : Fin 6) (x : Fin 6) : Prop :=
  ∃ u₁ v₁ u₂ v₂ : Fin 6, u₁ < v₁ ∧ u₂ < v₂ ∧
    ({liftX x, liftU u₁, liftU v₁} : Finset (Fin 12)) ∈ L ∧
    ({liftX x, liftU u₂, liftU v₂} : Finset (Fin 12)) ∈ L ∧
    ({liftX x, liftU u₁, liftU v₁} : Finset (Fin 12)) ≠ {liftX x, liftU u₂, liftU v₂} ∧
    F i u₁ v₁ = F i u₂ v₂

private lemma not_bip_of_tri' {L : Finset (Finset (Fin 12))} (hN : IsNorm L)
    {x u v w : Fin 6} (huv : u ≠ v)
    (htri : ({liftX x, liftU u, liftU v} : Finset (Fin 12)) ∈ L)
    (hw : w = u ∨ w = v) :
    ({liftX x, liftU w} : Finset (Fin 12)) ∉ L := by
  intro hbip
  have hne : ({liftX x, liftU w} : Finset (Fin 12)) ≠ {liftX x, liftU u, liftU v} := by
    intro h
    have hc1 : ({liftX x, liftU w} : Finset (Fin 12)).card = 2 := card_pair (liftX_ne_liftU x w)
    have hc2 : ({liftX x, liftU u, liftU v} : Finset (Fin 12)).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [liftU_injective.ne huv]
      · simp [liftX_ne_liftU]
    rw [h] at hc1; omega
  rcases hw with rfl | rfl
  · exact not_both_of_two_mem hN hbip htri hne (liftX x) (liftU w) (liftX_ne_liftU x w)
      (by simp) (by simp) (by simp) (by simp)
  · exact not_both_of_two_mem hN hbip htri hne (liftX x) (liftU w) (liftX_ne_liftU x w)
      (by simp) (by simp) (by simp) (by simp)

private lemma color_of_norm {L : Finset (Finset (Fin 12))} (hN : IsNorm L) :
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
  classical
  let P : Finset (Fin 6) :=
    univ.filter fun x : Fin 6 => 2 ≤ (L.filter fun a => liftX x ∈ a ∧ a.card = 3).card
  have hP_ge4 : 4 ≤ P.card := by
    have hbij : P.card = (B0.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card := by
      refine card_bij (fun x _ => liftX x) ?_ ?_ ?_
      · intro x hx
        simp only [P, mem_filter, mem_univ, true_and] at hx ⊢
        exact ⟨(mem_B0_iff _).mpr (by dsimp [liftX]; omega), hx⟩
      · intro x₁ _ x₂ _ h; exact liftX_injective h
      · intro z hz
        simp only [mem_filter] at hz
        have hge : 6 ≤ z.val := (mem_B0_iff z).mp hz.1
        let x6 : Fin 6 := ⟨z.val - 6, by omega⟩
        have hx6 : liftX x6 = z := Fin.ext (by dsimp [liftX, x6]; omega)
        refine ⟨x6, ?_, hx6⟩
        simp only [P, mem_filter, mem_univ, true_and]
        rw [hx6]; exact hz.2
    rw [hbij]
    exact hN.at_least_4
  have hP_le6 : P.card ≤ 6 := by
    calc P.card ≤ (univ : Finset (Fin 6)).card := card_le_univ _
      _ = 6 := by decide
  have hcol_cnt_x : ∀ x ∈ P, (univ.filter fun i : Fin 6 => Collides L i x).card = 2 := by
    intro x hx
    have hx2 : 2 ≤ (L.filter fun a => liftX x ∈ a ∧ a.card = 3).card := (mem_filter.mp hx).2
    obtain ⟨u₁, v₁, u₂, v₂, huv₁, huv₂, h11, h12, h21, h22, hL1, hL2, hall⟩ :=
      two_tris_of_x hN x hx2
    have hiff : ∀ i : Fin 6, Collides L i x ↔ F i u₁ v₁ = F i u₂ v₂ := by
      intro i
      constructor
      · rintro ⟨a₁, b₁, a₂, b₂, hab₁, hab₂, hLa, hLb, hne, hFeq⟩
        have ha3 : ({liftX x, liftU a₁, liftU b₁} : Finset (Fin 12)).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [liftU_injective.ne (ne_of_lt hab₁)]
          · simp [liftX_ne_liftU]
        have hb3 : ({liftX x, liftU a₂, liftU b₂} : Finset (Fin 12)).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [liftU_injective.ne (ne_of_lt hab₂)]
          · simp [liftX_ne_liftU]
        have hEq_pair : ∀ {a b c d : Fin 6}, a < b → c < d →
            ({liftX x, liftU a, liftU b} : Finset (Fin 12)) = {liftX x, liftU c, liftU d} →
            a = c ∧ b = d := by
          intro a b c d hab hcd heq
          have ha : liftU a ∈ ({liftX x, liftU c, liftU d} : Finset (Fin 12)) := heq ▸ by simp
          have hb : liftU b ∈ ({liftX x, liftU c, liftU d} : Finset (Fin 12)) := heq ▸ by simp
          simp only [mem_insert, mem_singleton] at ha hb
          rcases ha with h | h | h
          · exact absurd h.symm (liftX_ne_liftU x a)
          · have hac := liftU_injective h; subst hac
            rcases hb with h' | h' | h'
            · exact absurd h'.symm (liftX_ne_liftU x b)
            · exact absurd (liftU_injective h') (ne_of_gt hab)
            · exact ⟨rfl, liftU_injective h'⟩
          · have had := liftU_injective h; subst had
            rcases hb with h' | h' | h'
            · exact absurd h'.symm (liftX_ne_liftU x b)
            · have hbc := liftU_injective h'; subst hbc; omega
            · exact absurd (liftU_injective h') (ne_of_gt hab)
        rcases hall _ hLa (by simp) ha3 with hA1 | hA2 <;>
        rcases hall _ hLb (by simp) hb3 with hB1 | hB2
        · exact absurd (hA1.trans hB1.symm) hne
        · obtain ⟨rfl, rfl⟩ := hEq_pair hab₁ huv₁ hA1
          obtain ⟨rfl, rfl⟩ := hEq_pair hab₂ huv₂ hB2
          exact hFeq
        · obtain ⟨rfl, rfl⟩ := hEq_pair hab₁ huv₂ hA2
          obtain ⟨rfl, rfl⟩ := hEq_pair hab₂ huv₁ hB1
          exact hFeq.symm
        · exact absurd (hA2.trans hB2.symm) hne
      · intro hFeq
        have hne : ({liftX x, liftU u₁, liftU v₁} : Finset (Fin 12)) ≠ {liftX x, liftU u₂, liftU v₂} := by
          intro heq
          have : liftU u₁ ∈ ({liftX x, liftU u₂, liftU v₂} : Finset (Fin 12)) := heq ▸ by simp
          simp only [mem_insert, mem_singleton] at this
          rcases this with h | h | h
          · exact absurd h.symm (liftX_ne_liftU x u₁)
          · exact h11 (liftU_injective h)
          · exact h12 (liftU_injective h)
        exact ⟨u₁, v₁, u₂, v₂, huv₁, huv₂, hL1, hL2, hne, hFeq⟩
    have hfilt : (univ.filter fun i : Fin 6 => Collides L i x) =
        univ.filter fun i : Fin 6 => F i u₁ v₁ = F i u₂ v₂ := by
      ext i; simp [hiff]
    rw [hfilt]
    exact F_pair_count_any u₁ v₁ u₂ v₂ (ne_of_lt huv₁) (ne_of_lt huv₂) h11 h12 h21 h22
  have hcol_mem_P : ∀ i x, Collides L i x → x ∈ P := by
    rintro i x ⟨u₁, v₁, u₂, v₂, huv₁, huv₂, hL1, hL2, hne, _⟩
    simp only [P, mem_filter, mem_univ, true_and]
    have hsub : ({({liftX x, liftU u₁, liftU v₁} : Finset (Fin 12)),
        {liftX x, liftU u₂, liftU v₂}} : Finset (Finset (Fin 12))) ⊆
        L.filter fun a => liftX x ∈ a ∧ a.card = 3 := by
      intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · refine mem_filter.mpr ⟨hL1, by simp, ?_⟩
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [liftU_injective.ne (ne_of_lt huv₁)]
        · simp [liftX_ne_liftU]
      · refine mem_filter.mpr ⟨hL2, by simp, ?_⟩
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [liftU_injective.ne (ne_of_lt huv₂)]
        · simp [liftX_ne_liftU]
    calc 2 = ({({liftX x, liftU u₁, liftU v₁} : Finset (Fin 12)),
          {liftX x, liftU u₂, liftU v₂}} : Finset (Finset (Fin 12))).card := (card_pair hne).symm
      _ ≤ _ := card_le_card hsub
  have hsum_col : (∑ i : Fin 6, (P.filter fun x => Collides L i x).card) = 2 * P.card := by
    calc (∑ i : Fin 6, (P.filter fun x => Collides L i x).card)
        = ∑ i : Fin 6, ∑ x ∈ P, if Collides L i x then 1 else 0 := by
          refine sum_congr rfl fun i _ => ?_; rw [sum_boole]; simp
      _ = ∑ x ∈ P, ∑ i : Fin 6, if Collides L i x then 1 else 0 := sum_comm
      _ = ∑ x ∈ P, (univ.filter fun i : Fin 6 => Collides L i x).card := by
          refine sum_congr rfl fun x _ => ?_; rw [sum_boole]; simp
      _ = ∑ x ∈ P, 2 := sum_congr rfl fun x hx => hcol_cnt_x x hx
      _ = 2 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hcls : ∀ A : L, ∃ k : NormLine, k.toFinset = A.val := fun A => classify_norm hN A.property
  let kindOf : L → NormLine := fun A => Classical.choose (hcls A)
  have hkind : ∀ A : L, (kindOf A).toFinset = A.val := fun A => Classical.choose_spec (hcls A)
  have hF_disj : ∀ (i : Fin 6) (k₁ k₂ : NormLine),
      k₁.toFinset ∈ L → k₂.toFinset ∈ L → k₁.toFinset ≠ k₂.toFinset →
      (k₁.toFinset ∩ k₂.toFinset).Nonempty →
      ∀ (u₁ v₁ u₂ v₂ : Fin 6) (huv₁ : u₁ < v₁) (huv₂ : u₂ < v₂),
      (k₁ = .edge2 u₁ v₁ huv₁ ∨ ∃ x₁, k₁ = .tri x₁ u₁ v₁ huv₁) →
      (k₂ = .edge2 u₂ v₂ huv₂ ∨ ∃ x₂, k₂ = .tri x₂ u₂ v₂ huv₂) →
      F i u₁ v₁ = F i u₂ v₂ →
      ∃ x : Fin 6, k₁ = .tri x u₁ v₁ huv₁ ∧ k₂ = .tri x u₂ v₂ huv₂ ∧ Collides L i x := by
    intro i k₁ k₂ h1L h2L hne hmeet u₁ v₁ u₂ v₂ huv₁ huv₂ hk₁ hk₂ hFeq
    obtain ⟨z, hz⟩ := hmeet
    have hz1 : z ∈ k₁.toFinset := (mem_inter.mp hz).1
    have hz2 : z ∈ k₂.toFinset := (mem_inter.mp hz).2
    have hno_u : ∀ w : Fin 6, z = liftU w → False := by
      intro w hzw; subst hzw
      have hw1 : w = u₁ ∨ w = v₁ := by
        rcases hk₁ with rfl | ⟨x₁, rfl⟩
        · simp only [NormLine.toFinset, mem_insert, mem_singleton] at hz1
          rcases hz1 with h | h
          · exact Or.inl (liftU_injective h)
          · exact Or.inr (liftU_injective h)
        · simp only [NormLine.toFinset, mem_insert, mem_singleton] at hz1
          rcases hz1 with h | h | h
          · exact absurd h.symm (liftX_ne_liftU x₁ w)
          · exact Or.inl (liftU_injective h)
          · exact Or.inr (liftU_injective h)
      have hw2 : w = u₂ ∨ w = v₂ := by
        rcases hk₂ with rfl | ⟨x₂, rfl⟩
        · simp only [NormLine.toFinset, mem_insert, mem_singleton] at hz2
          rcases hz2 with h | h
          · exact Or.inl (liftU_injective h)
          · exact Or.inr (liftU_injective h)
        · simp only [NormLine.toFinset, mem_insert, mem_singleton] at hz2
          rcases hz2 with h | h | h
          · exact absurd h.symm (liftX_ne_liftU x₂ w)
          · exact Or.inl (liftU_injective h)
          · exact Or.inr (liftU_injective h)
      have hsame : u₁ = u₂ ∧ v₁ = v₂ := by
        rcases hw1 with hw1 | hw1 <;> rcases hw2 with hw2 | hw2
        · have hu : u₁ = u₂ := hw1.symm.trans hw2
          subst hu
          have hv : v₁ = v₂ := by
            by_contra hne_v
            exact F_proper i u₁ v₁ v₂ (ne_of_lt huv₁) (ne_of_lt huv₂) hne_v hFeq
          exact ⟨rfl, hv⟩
        · have huv : u₁ = v₂ := hw1.symm.trans hw2
          subst huv
          have : v₁ = u₂ := by
            by_contra hne'
            have hFeq' : F i u₁ v₁ = F i u₁ u₂ := by rw [F_symm i u₁ u₂]; exact hFeq
            exact F_proper i u₁ v₁ u₂ (ne_of_lt huv₁) (ne_of_gt huv₂) hne' hFeq'
          omega
        · have hvu : v₁ = u₂ := hw1.symm.trans hw2
          subst hvu
          have : u₁ = v₂ := by
            by_contra hne'
            have hFeq' : F i v₁ u₁ = F i v₁ v₂ := by rw [F_symm i v₁ u₁]; exact hFeq
            exact F_proper i v₁ u₁ v₂ (ne_of_gt huv₁) (ne_of_lt huv₂) hne' hFeq'
          omega
        · have hv : v₁ = v₂ := hw1.symm.trans hw2
          subst hv
          have hu : u₁ = u₂ := by
            by_contra hne_u
            have hFeq' : F i v₁ u₁ = F i v₁ u₂ := by rw [F_symm i v₁ u₁, F_symm i v₁ u₂]; exact hFeq
            exact F_proper i v₁ u₁ u₂ (ne_of_gt huv₁) (ne_of_gt huv₂) hne_u hFeq'
          exact ⟨hu, rfl⟩
      obtain ⟨rfl, rfl⟩ := hsame
      have hu1_1 : liftU u₁ ∈ k₁.toFinset := by
        rcases hk₁ with rfl | ⟨_, rfl⟩ <;> simp [NormLine.toFinset]
      have hv1_1 : liftU v₁ ∈ k₁.toFinset := by
        rcases hk₁ with rfl | ⟨_, rfl⟩ <;> simp [NormLine.toFinset]
      have hu1_2 : liftU u₁ ∈ k₂.toFinset := by
        rcases hk₂ with rfl | ⟨_, rfl⟩ <;> simp [NormLine.toFinset]
      have hv1_2 : liftU v₁ ∈ k₂.toFinset := by
        rcases hk₂ with rfl | ⟨_, rfl⟩ <;> simp [NormLine.toFinset]
      exact not_both_of_two_mem hN h1L h2L hne (liftU u₁) (liftU v₁)
        (liftU_injective.ne (ne_of_lt huv₁)) hu1_1 hv1_1 hu1_2 hv1_2
    rcases hk₁ with rfl | ⟨x₁, rfl⟩
    · simp only [NormLine.toFinset, mem_insert, mem_singleton] at hz1
      rcases hz1 with rfl | rfl <;> exact absurd rfl (hno_u _)
    · rcases hk₂ with rfl | ⟨x₂, rfl⟩
      · simp only [NormLine.toFinset, mem_insert, mem_singleton] at hz2
        rcases hz2 with rfl | rfl <;> exact absurd rfl (hno_u _)
      · simp only [NormLine.toFinset, mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl | rfl
        · rcases hz2 with h | h | h
          · have hx := liftX_injective h; subst hx
            exact ⟨x₁, rfl, rfl, ⟨u₁, v₁, u₂, v₂, huv₁, huv₂, h1L, h2L, hne, hFeq⟩⟩
          · exact absurd h (liftX_ne_liftU _ _)
          · exact absurd h (liftX_ne_liftU _ _)
        · exact absurd rfl (hno_u u₁)
        · exact absurd rfl (hno_u v₁)
  by_cases hsub1 : ∃ i : Fin 6, (P.filter fun x => Collides L i x).card ≤ 1
  · obtain ⟨i, hi_le⟩ := hsub1
    by_cases hi0 : (P.filter fun x => Collides L i x).card = 0
    · let colKind : NormLine → Fin 12 := fun k =>
        match k with
        | .baseB => 0
        | .edge2 u v _ => ⟨1 + (F i u v).val, by omega⟩
        | .tri _ u v _ => ⟨1 + (F i u v).val, by omega⟩
        | .bip x u => ⟨6 + (x.val + u.val) % 6, by omega⟩
      refine ⟨fun A => colKind (kindOf A), ?_⟩
      intro A B hAB hmeet hcol
      have hA : (kindOf A).toFinset ∈ L := hkind A ▸ A.property
      have hB : (kindOf B).toFinset ∈ L := hkind B ▸ B.property
      have hne : (kindOf A).toFinset ≠ (kindOf B).toFinset := by
        rw [hkind A, hkind B]; exact fun h => hAB (Subtype.ext h)
      have hmeet' : ((kindOf A).toFinset ∩ (kindOf B).toFinset).Nonempty := by
        rwa [hkind A, hkind B]
      have hval := congrArg Fin.val hcol
      dsimp only at hval
      generalize hkA : kindOf A = kA at hval hA hne hmeet'
      generalize hkB : kindOf B = kB at hval hB hne hmeet'
      cases kA with
      | baseB =>
        cases kB with
        | baseB => exact hne rfl
        | _ => dsimp [colKind] at hval; omega
      | bip x₁ u₁ =>
        cases kB with
        | bip x₂ u₂ =>
          dsimp [colKind] at hval
          obtain ⟨z, hz⟩ := hmeet'
          have hz1 := (mem_inter.mp hz).1; have hz2 := (mem_inter.mp hz).2
          simp only [NormLine.toFinset, mem_insert, mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
          · have hx := liftX_injective h; subst hx
            have hu : u₁ = u₂ := Fin.ext (by omega); subst hu; exact hne rfl
          · exact absurd h (liftX_ne_liftU _ _)
          · exact absurd h.symm (liftX_ne_liftU _ _)
          · have hu := liftU_injective h; subst hu
            have hx : x₁ = x₂ := Fin.ext (by omega); subst hx; exact hne rfl
        | _ => dsimp [colKind] at hval; omega
      | edge2 u₁ v₁ huv₁ =>
        cases kB with
        | edge2 u₂ v₂ huv₂ =>
          dsimp [colKind] at hval
          obtain ⟨x, hx1, _, _⟩ := hF_disj i _ _ hA hB hne hmeet' u₁ v₁ u₂ v₂ huv₁ huv₂
            (Or.inl rfl) (Or.inl rfl) (Fin.ext (by omega))
          exact NormLine.noConfusion hx1
        | tri x₂ u₂ v₂ huv₂ =>
          dsimp [colKind] at hval
          obtain ⟨x, hx1, _, _⟩ := hF_disj i _ _ hA hB hne hmeet' u₁ v₁ u₂ v₂ huv₁ huv₂
            (Or.inl rfl) (Or.inr ⟨x₂, rfl⟩) (Fin.ext (by omega))
          exact NormLine.noConfusion hx1
        | _ => dsimp [colKind] at hval; omega
      | tri x₁ u₁ v₁ huv₁ =>
        cases kB with
        | edge2 u₂ v₂ huv₂ =>
          dsimp [colKind] at hval
          obtain ⟨x, _, hx2, _⟩ := hF_disj i _ _ hA hB hne hmeet' u₁ v₁ u₂ v₂ huv₁ huv₂
            (Or.inr ⟨x₁, rfl⟩) (Or.inl rfl) (Fin.ext (by omega))
          exact NormLine.noConfusion hx2
        | tri x₂ u₂ v₂ huv₂ =>
          dsimp [colKind] at hval
          obtain ⟨x, _, _, hcx⟩ := hF_disj i _ _ hA hB hne hmeet' u₁ v₁ u₂ v₂ huv₁ huv₂
            (Or.inr ⟨x₁, rfl⟩) (Or.inr ⟨x₂, rfl⟩) (Fin.ext (by omega))
          have hmem : x ∈ P.filter fun z => Collides L i z := mem_filter.mpr ⟨hcol_mem_P i x hcx, hcx⟩
          rw [card_eq_zero.mp hi0] at hmem
          exact notMem_empty _ hmem
        | _ => dsimp [colKind] at hval; omega
    · have hi1 : (P.filter fun x => Collides L i x).card = 1 := by omega
      obtain ⟨x₀, hx₀_eq⟩ := card_eq_one.mp hi1
      have hx₀_mem := mem_filter.mp (hx₀_eq.symm ▸ mem_singleton_self x₀)
      have hx₀P : x₀ ∈ P := hx₀_mem.1
      have huniq_x0 : ∀ x, Collides L i x → x = x₀ := by
        intro x hcx
        have hmem : x ∈ P.filter fun z => Collides L i z := mem_filter.mpr ⟨hcol_mem_P i x hcx, hcx⟩
        rw [hx₀_eq] at hmem; exact mem_singleton.mp hmem
      have hy_ex : (P.erase x₀).Nonempty := by
        rw [← card_pos, card_erase_of_mem hx₀P]; omega
      obtain ⟨y, hy_er⟩ := hy_ex
      have hyP : y ∈ P := mem_of_mem_erase hy_er
      have hy_ne : y ≠ x₀ := ne_of_mem_erase hy_er
      obtain ⟨u₁, v₁, u₂, v₂, huv₁, huv₂, h11, h12, h21, h22, hLx1, hLx2, _⟩ :=
        two_tris_of_x hN x₀ (mem_filter.mp hx₀P).2
      obtain ⟨a₁, b₁, a₂, b₂, hab₁, hab₂, ha11, ha12, ha21, ha22, hLy1, hLy2, _⟩ :=
        two_tris_of_x hN y (mem_filter.mp hyP).2
      let Sx : Finset (Fin 6) := {u₁, v₁, u₂, v₂}
      let Sy : Finset (Fin 6) := {a₁, b₁, a₂, b₂}
      have hSx_card : Sx.card = 4 := by
        simp only [Sx]
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [ne_of_lt huv₂]
        · simp [h21, h22]
        · simp [ne_of_lt huv₁, h11, h12]
      have hSy_card : Sy.card = 4 := by
        simp only [Sy]
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [ne_of_lt hab₂]
        · simp [ha21, ha22]
        · simp [ne_of_lt hab₁, ha11, ha12]
      have hSy_inter : (Sx ∩ Sy).Nonempty := by
        rw [← card_pos]
        have hu : (Sx ∪ Sy).card ≤ 6 := by
          calc (Sx ∪ Sy).card ≤ (univ : Finset (Fin 6)).card := card_le_univ _
            _ = 6 := by decide
        have hadd := card_union_add_card_inter Sx Sy
        omega
      obtain ⟨v₀, hv₀⟩ := hSy_inter
      have hv₀x : v₀ ∈ Sx := (mem_inter.mp hv₀).1
      have hv₀y : v₀ ∈ Sy := (mem_inter.mp hv₀).2
      have hy_not_bip : ({liftX y, liftU v₀} : Finset (Fin 12)) ∉ L := by
        simp only [Sy, mem_insert, mem_singleton] at hv₀y
        rcases hv₀y with rfl | rfl | rfl | rfl
        · exact not_bip_of_tri' hN (ne_of_lt hab₁) hLy1 (Or.inl rfl)
        · exact not_bip_of_tri' hN (ne_of_lt hab₁) hLy1 (Or.inr rfl)
        · exact not_bip_of_tri' hN (ne_of_lt hab₂) hLy2 (Or.inl rfl)
        · exact not_bip_of_tri' hN (ne_of_lt hab₂) hLy2 (Or.inr rfl)
      have hM0_ex : ∃ (u₀ : Fin 6), u₀ ≠ v₀ ∧
          ({liftX x₀, liftU u₀, liftU v₀} : Finset (Fin 12)) ∈ L := by
        simp only [Sx, mem_insert, mem_singleton] at hv₀x
        rcases hv₀x with rfl | rfl | rfl | rfl
        · exact ⟨v₁, ne_of_gt huv₁, by convert hLx1 using 1; ext w; simp [or_comm]⟩
        · exact ⟨u₁, ne_of_lt huv₁, hLx1⟩
        · exact ⟨v₂, ne_of_gt huv₂, by convert hLx2 using 1; ext w; simp [or_comm]⟩
        · exact ⟨u₂, ne_of_lt huv₂, hLx2⟩
      obtain ⟨u₀, hu₀_ne, hM0L⟩ := hM0_ex
      let M₀ : Finset (Fin 12) := {liftX x₀, liftU u₀, liftU v₀}
      let d₀ : Fin 6 := ⟨(6 + u₀.val - v₀.val) % 6, by omega⟩
      have hd₀_ne0 : d₀ ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h; dsimp [d₀] at hv
        exact hu₀_ne (Fin.ext (by omega))
      let e1 : Fin 6 ≃ Fin 6 := Equiv.swap x₀ 0
      have he1_y : e1 y ≠ 0 := by
        intro h; exact hy_ne (e1.injective (by rw [h]; simp [e1]))
      let e2 : Fin 6 ≃ Fin 6 := Equiv.swap (e1 y) d₀
      let π : Fin 6 ≃ Fin 6 := e1.trans e2
      have hπ_x0 : π x₀ = 0 := by
        dsimp [π, e1, e2]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne he1_y.symm hd₀_ne0.symm]
      have hπ_y : π y = d₀ := by
        dsimp [π, e1, e2]; exact Equiv.swap_apply_left _ _
      let colLine : L → Fin 12 := fun A =>
        if A.val = M₀ then ⟨6 + u₀.val, by omega⟩
        else match kindOf A with
          | .baseB => 0
          | .edge2 u v _ => ⟨1 + (F i u v).val, by omega⟩
          | .tri _ u v _ => ⟨1 + (F i u v).val, by omega⟩
          | .bip x u => ⟨6 + ((π x).val + u.val) % 6, by omega⟩
      refine ⟨colLine, ?_⟩
      intro A B hAB hmeet hcol
      have hA : (kindOf A).toFinset ∈ L := hkind A ▸ A.property
      have hB : (kindOf B).toFinset ∈ L := hkind B ▸ B.property
      have hne : (kindOf A).toFinset ≠ (kindOf B).toFinset := by
        rw [hkind A, hkind B]; exact fun h => hAB (Subtype.ext h)
      have hmeet' : ((kindOf A).toFinset ∩ (kindOf B).toFinset).Nonempty := by
        rwa [hkind A, hkind B]
      have hM0_bip : ∀ (x u : Fin 6), ({liftX x, liftU u} : Finset (Fin 12)) ∈ L →
          (M₀ ∩ {liftX x, liftU u}).Nonempty →
          ((π x).val + u.val) % 6 = u₀.val → False := by
        intro x u hbipL hm hmod
        obtain ⟨z, hz⟩ := hm
        have hz1 := (mem_inter.mp hz).1; have hz2 := (mem_inter.mp hz).2
        simp only [M₀, mem_insert, mem_singleton] at hz1 hz2
        rcases hz2 with rfl | rfl
        · rcases hz1 with h | h | h
          · have hx := liftX_injective h; subst hx
            rw [hπ_x0] at hmod
            have hu : u = u₀ := Fin.ext (by dsimp at hmod; omega)
            subst hu
            exact not_bip_of_tri' hN hu₀_ne hM0L (Or.inl rfl) hbipL
          · exact absurd h (liftX_ne_liftU _ _)
          · exact absurd h (liftX_ne_liftU _ _)
        · rcases hz1 with h | h | h
          · exact absurd h.symm (liftX_ne_liftU _ _)
          · have hu := liftU_injective h; subst hu
            have hπx : π x = 0 := Fin.ext (by omega)
            have hx : x = x₀ := π.injective (hπx.trans hπ_x0.symm)
            subst hx
            exact not_bip_of_tri' hN hu₀_ne hM0L (Or.inl rfl) hbipL
          · have hu := liftU_injective h; subst hu
            have hπx : π x = d₀ := Fin.ext (by dsimp [d₀]; omega)
            have hx : x = y := π.injective (hπx.trans hπ_y.symm)
            subst hx
            exact hy_not_bip hbipL
      by_cases hAM : A.val = M₀ <;> by_cases hBM : B.val = M₀
      · exact hAB (Subtype.ext (hAM.trans hBM.symm))
      · dsimp only [colLine] at hcol
        rw [if_pos hAM, if_neg hBM] at hcol
        have hval := congrArg Fin.val hcol
        generalize hkB : kindOf B = kB at hval hB hmeet'
        cases kB with
        | bip x u =>
          have hm : (M₀ ∩ {liftX x, liftU u}).Nonempty := by rwa [← hAM, ← hkind A]
          exact hM0_bip x u hB hm (by dsimp at hval; omega)
        | _ => dsimp at hval; omega
      · dsimp only [colLine] at hcol
        rw [if_neg hAM, if_pos hBM] at hcol
        have hval := congrArg Fin.val hcol
        generalize hkA : kindOf A = kA at hval hA hmeet'
        cases kA with
        | bip x u =>
          have hm : (M₀ ∩ {liftX x, liftU u}).Nonempty := by rw [inter_comm]; rwa [← hBM, ← hkind B]
          exact hM0_bip x u hA hm (by dsimp at hval; omega)
        | _ => dsimp at hval; omega
      · dsimp only [colLine] at hcol
        rw [if_neg hAM, if_neg hBM] at hcol
        have hval := congrArg Fin.val hcol
        generalize hkA : kindOf A = kA at hval hA hne hmeet'
        generalize hkB : kindOf B = kB at hval hB hne hmeet'
        cases kA with
        | baseB =>
          cases kB with
          | baseB => exact hne rfl
          | _ => dsimp at hval; omega
        | bip x₁ u₁ =>
          cases kB with
          | bip x₂ u₂ =>
            dsimp at hval
            obtain ⟨z, hz⟩ := hmeet'
            have hz1 := (mem_inter.mp hz).1; have hz2 := (mem_inter.mp hz).2
            simp only [NormLine.toFinset, mem_insert, mem_singleton] at hz1 hz2
            rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
            · have hx := liftX_injective h; subst hx
              have hu : u₁ = u₂ := Fin.ext (by omega); subst hu; exact hne rfl
            · exact absurd h (liftX_ne_liftU _ _)
            · exact absurd h.symm (liftX_ne_liftU _ _)
            · have hu := liftU_injective h; subst hu
              have hπeq : π x₁ = π x₂ := Fin.ext (by omega)
              have hx := π.injective hπeq; subst hx; exact hne rfl
          | _ => dsimp at hval; omega
        | edge2 a₁ b₁ hab₁ =>
          cases kB with
          | edge2 a₂ b₂ hab₂ =>
            dsimp at hval
            obtain ⟨x, hx1, _, _⟩ := hF_disj i _ _ hA hB hne hmeet' a₁ b₁ a₂ b₂ hab₁ hab₂
              (Or.inl rfl) (Or.inl rfl) (Fin.ext (by omega))
            exact NormLine.noConfusion hx1
          | tri x₂ a₂ b₂ hab₂ =>
            dsimp at hval
            obtain ⟨x, hx1, _, _⟩ := hF_disj i _ _ hA hB hne hmeet' a₁ b₁ a₂ b₂ hab₁ hab₂
              (Or.inl rfl) (Or.inr ⟨x₂, rfl⟩) (Fin.ext (by omega))
            exact NormLine.noConfusion hx1
          | _ => dsimp at hval; omega
        | tri x₁ a₁ b₁ hab₁ =>
          cases kB with
          | edge2 a₂ b₂ hab₂ =>
            dsimp at hval
            obtain ⟨x, _, hx2, _⟩ := hF_disj i _ _ hA hB hne hmeet' a₁ b₁ a₂ b₂ hab₁ hab₂
              (Or.inr ⟨x₁, rfl⟩) (Or.inl rfl) (Fin.ext (by omega))
            exact NormLine.noConfusion hx2
          | tri x₂ a₂ b₂ hab₂ =>
            dsimp at hval
            obtain ⟨x, hx1, hx2, hcx⟩ := hF_disj i _ _ hA hB hne hmeet' a₁ b₁ a₂ b₂ hab₁ hab₂
              (Or.inr ⟨x₁, rfl⟩) (Or.inr ⟨x₂, rfl⟩) (Fin.ext (by omega))
            have hxx0 : x = x₀ := huniq_x0 x hcx
            have hx1_eq : x₁ = x₀ := (by injection hx1 : x₁ = x).trans hxx0
            have hx2_eq : x₂ = x₀ := (by injection hx2 : x₂ = x).trans hxx0
            have hM0_card : M₀.card = 3 := by
              simp only [M₀]
              rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
              · simp [liftU_injective.ne hu₀_ne]
              · simp [liftX_ne_liftU]
            have hA_card : A.val.card = 3 := by
              rw [← hkind A, hkA]; dsimp [NormLine.toFinset]
              rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
              · simp [liftU_injective.ne (ne_of_lt hab₁)]
              · simp [liftX_ne_liftU]
            have hB_card : B.val.card = 3 := by
              rw [← hkind B, hkB]; dsimp [NormLine.toFinset]
              rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
              · simp [liftU_injective.ne (ne_of_lt hab₂)]
              · simp [liftX_ne_liftU]
            have hsub3 : ({A.val, B.val, M₀} : Finset (Finset (Fin 12))) ⊆
                L.filter fun a => liftX x₀ ∈ a ∧ a.card = 3 := by
              intro C hC; simp only [mem_insert, mem_singleton] at hC
              rcases hC with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨A.property,
                  by rw [← hkind A, hkA, hx1_eq]; simp [NormLine.toFinset], hA_card⟩
              · exact mem_filter.mpr ⟨B.property,
                  by rw [← hkind B, hkB, hx2_eq]; simp [NormLine.toFinset], hB_card⟩
              · exact mem_filter.mpr ⟨hM0L, by simp [M₀], hM0_card⟩
            have hcard3 : ({A.val, B.val, M₀} : Finset (Finset (Fin 12))).card = 3 := by
              rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
              · simp [hBM]
              · simp [hAB, hAM]
            have hle2 := hN.deg3_le (liftX x₀) ((mem_B0_iff _).mpr (by dsimp [liftX]; omega))
            have := card_le_card hsub3; omega
          | _ => dsimp at hval; omega
  · -- Subcase 2: ∀ i : Fin 6, 2 ≤ collisions(i) -> P.card = 6, collisions(0) = 2, König 4-coloring of Gcross!
    push Not at hsub1
    have hge2 : ∀ i : Fin 6, 2 ≤ (P.filter fun x => Collides L i x).card := fun i => hsub1 i
    have hsum_ge : 12 ≤ ∑ i : Fin 6, (P.filter fun x => Collides L i x).card := by
      calc 12 = ∑ _i : Fin 6, 2 := by decide
        _ ≤ _ := sum_le_sum fun i _ => hge2 i
    have hP_card6 : P.card = 6 := by omega
    have hP_univ : P = univ := eq_univ_of_card P (by rw [hP_card6]; decide)
    have hcol0_eq2 : (P.filter fun x => Collides L 0 x).card = 2 := by
      have hrest : 10 ≤ ∑ i ∈ univ.erase (0 : Fin 6), (P.filter fun x => Collides L i x).card := by
        calc 10 = ∑ _i ∈ univ.erase (0 : Fin 6), 2 := by decide
          _ ≤ _ := sum_le_sum fun i _ => hge2 i
      have hsplit := add_sum_erase univ (fun i : Fin 6 => (P.filter fun x => Collides L i x).card) (mem_univ 0)
      have h0 := hge2 0
      omega
    obtain ⟨x₁, x₂, hx12, hcol0_eq⟩ := card_eq_two.mp hcol0_eq2
    have hx1P : x₁ ∈ P := (mem_filter.mp (hcol0_eq.symm ▸ mem_insert_self x₁ {x₂})).1
    have hx2P : x₂ ∈ P := (mem_filter.mp (hcol0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self x₂))).1
    obtain ⟨u₁, v₁, _, _, huv₁, _, _, _, _, _, hM1L, _, _⟩ := two_tris_of_x hN x₁ (mem_filter.mp hx1P).2
    obtain ⟨u₂, v₂, _, _, huv₂, _, _, _, _, _, hM2L, _, _⟩ := two_tris_of_x hN x₂ (mem_filter.mp hx2P).2
    let M₁ : Finset (Fin 12) := {liftX x₁, liftU u₁, liftU v₁}
    let M₂ : Finset (Fin 12) := {liftX x₂, liftU u₂, liftU v₂}
    let Gcross : Finset (Fin 6 × Fin 6) :=
      univ.filter fun p : Fin 6 × Fin 6 => ({liftX p.1, liftU p.2} : Finset (Fin 12)) ∈ L
    -- Bound 1: every x : Fin 6 has degree ≤ 2 ≤ 4 in Gcross
    have hdegL : ∀ x : Fin 6, (Gcross.filter fun p => p.1 = x).card ≤ 4 := by
      intro x
      have hxP : x ∈ P := hP_univ.symm ▸ mem_univ x
      obtain ⟨a₁, b₁, a₂, b₂, hab₁, hab₂, h11, h12, h21, h22, hL1, hL2, _⟩ :=
        two_tris_of_x hN x (mem_filter.mp hxP).2
      let cov : Finset (Fin 6) := {a₁, b₁, a₂, b₂}
      have hcov_card : cov.card = 4 := by
        simp only [cov]
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [ne_of_lt hab₂]
        · simp [h21, h22]
        · simp [ne_of_lt hab₁, h11, h12]
      have hbij : (Gcross.filter fun p => p.1 = x).card ≤ (univ \ cov).card := by
        have hinj : ((Gcross.filter fun p => p.1 = x).image Prod.snd) ⊆ univ \ cov := by
          intro u hu
          obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := mem_image.mp hu
          obtain ⟨hpG, hp1⟩ := mem_filter.mp hp
          dsimp at hp1; subst hp1
          have hmem := (mem_filter.mp hpG).2
          refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
          intro huc
          simp only [cov, mem_insert, mem_singleton] at huc
          rcases huc with rfl | rfl | rfl | rfl
          · exact not_bip_of_tri' hN (ne_of_lt hab₁) hL1 (Or.inl rfl) hmem
          · exact not_bip_of_tri' hN (ne_of_lt hab₁) hL1 (Or.inr rfl) hmem
          · exact not_bip_of_tri' hN (ne_of_lt hab₂) hL2 (Or.inl rfl) hmem
          · exact not_bip_of_tri' hN (ne_of_lt hab₂) hL2 (Or.inr rfl) hmem
        have hcard_eq : ((Gcross.filter fun p => p.1 = x).image Prod.snd).card =
            (Gcross.filter fun p => p.1 = x).card := by
          apply card_image_of_injOn
          intro p hp q hq hpq
          exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) hpq
        rw [← hcard_eq]
        exact card_le_card hinj
      have hsub : (univ \ cov).card = 2 := by rw [card_sdiff, inter_univ, hcov_card]; rfl
      omega
    -- Bound 2: every u : Fin 6 has degree ≤ 4 in Gcross (since 12 of 15 K₆ edges lie in T3 -> ≥ 2 incident to u!)
    let K6All : Finset (Fin 6 × Fin 6) := univ.filter fun e : Fin 6 × Fin 6 => e.1 < e.2
    have hK6_card : K6All.card = 15 := by decide
    let T3 : Finset (Finset (Fin 12)) := L.filter fun a => a.card = 3 ∧ ¬ Disjoint a B0
    have hT3_card : T3.card = 12 := by
      have hbi : T3 = univ.biUnion (fun x : Fin 6 => L.filter fun a => liftX x ∈ a ∧ a.card = 3) := by
        ext a
        simp only [T3, mem_filter, mem_biUnion, mem_univ, true_and]
        constructor
        · rintro ⟨haL, ha3, hnd⟩
          rw [not_disjoint_iff] at hnd
          obtain ⟨z, hza, hzB⟩ := hnd
          have hge : 6 ≤ z.val := (mem_B0_iff z).mp hzB
          let x6 : Fin 6 := ⟨z.val - 6, by omega⟩
          have hx6 : liftX x6 = z := Fin.ext (by dsimp [liftX, x6]; omega)
          exact ⟨x6, haL, hx6.symm ▸ hza, ha3⟩
        · rintro ⟨x, haL, hxa, ha3⟩
          exact ⟨haL, ha3, not_disjoint_iff.mpr ⟨liftX x, hxa, (mem_B0_iff _).mpr (by dsimp [liftX]; omega)⟩⟩
      rw [hbi, card_biUnion]
      · have h2 : ∀ x : Fin 6, (L.filter fun a => liftX x ∈ a ∧ a.card = 3).card = 2 := by
          intro x
          have hge := (mem_filter.mp (hP_univ.symm ▸ mem_univ x)).2
          have hle := hN.deg3_le (liftX x) ((mem_B0_iff _).mpr (by dsimp [liftX]; omega))
          omega
        simp [h2]
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro a hax hay
        obtain ⟨haL, hxa, ha3⟩ := mem_filter.mp hax
        obtain ⟨_, hya, _⟩ := mem_filter.mp hay
        have hneB : a ≠ B0 := fun h => by rw [h] at ha3; revert ha3; decide
        exact not_both_of_two_mem hN haL hN.mem_B0 hneB (liftX x) (liftX y)
          (liftX_injective.ne hxy) hxa hya
          ((mem_B0_iff _).mpr (by dsimp [liftX]; omega))
          ((mem_B0_iff _).mpr (by dsimp [liftX]; omega))
    have hT3_edge : ∀ a ∈ T3, ∃ x u v : Fin 6, (u, v) ∈ K6All ∧ a = {liftX x, liftU u, liftU v} := by
      intro a ha
      obtain ⟨haL, ha3, _⟩ := mem_filter.mp ha
      obtain ⟨k, hk⟩ := classify_norm hN haL
      cases k with
      | baseB => rw [← hk] at ha3; dsimp [NormLine.toFinset] at ha3; exact absurd ha3 (by decide)
      | edge2 u v huv =>
        rw [← hk] at ha3; dsimp [NormLine.toFinset] at ha3
        have : ({liftU u, liftU v} : Finset (Fin 12)).card = 2 := card_pair (liftU_injective.ne (ne_of_lt huv))
        omega
      | bip x u =>
        rw [← hk] at ha3; dsimp [NormLine.toFinset] at ha3
        have : ({liftX x, liftU u} : Finset (Fin 12)).card = 2 := card_pair (liftX_ne_liftU x u)
        omega
      | tri x u v huv =>
        exact ⟨x, u, v, mem_filter.mpr ⟨mem_univ _, huv⟩, hk.symm⟩
    let edgeOf : Finset (Fin 12) → Fin 6 × Fin 6 := fun a =>
      if h : a ∈ T3 then
        (Classical.choose (Classical.choose_spec (hT3_edge a h)),
         Classical.choose (Classical.choose_spec (Classical.choose_spec (hT3_edge a h))))
      else (0, 0)
    have himg_sub : T3.image edgeOf ⊆ K6All := by
      intro e he
      obtain ⟨a, haT, rfl⟩ := mem_image.mp he
      dsimp only [edgeOf]; rw [dif_pos haT]
      exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hT3_edge a haT)))).1
    have himg_card : (T3.image edgeOf).card = 12 := by
      rw [card_image_of_injOn, hT3_card]
      intro a ha b hb hab
      dsimp only [edgeOf] at hab
      have ha' : a ∈ T3 := ha
      have hb' : b ∈ T3 := hb
      rw [dif_pos ha', dif_pos hb'] at hab
      have ha_sp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hT3_edge a ha')))
      have hb_sp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hT3_edge b hb')))
      have hua : Classical.choose (Classical.choose_spec (hT3_edge a ha')) =
          Classical.choose (Classical.choose_spec (hT3_edge b hb')) := congrArg Prod.fst hab
      have hva : Classical.choose (Classical.choose_spec (Classical.choose_spec (hT3_edge a ha'))) =
          Classical.choose (Classical.choose_spec (Classical.choose_spec (hT3_edge b hb'))) :=
        congrArg Prod.snd hab
      by_contra hne
      have hu_lt := (mem_filter.mp ha_sp.1).2
      exact not_both_of_two_mem hN (mem_filter.mp ha').1 (mem_filter.mp hb').1 hne
        (liftU (Classical.choose (Classical.choose_spec (hT3_edge a ha'))))
        (liftU (Classical.choose (Classical.choose_spec (Classical.choose_spec (hT3_edge a ha')))))
        (liftU_injective.ne (ne_of_lt hu_lt))
        ((Finset.ext_iff.mp ha_sp.2 _).mpr (by simp))
        ((Finset.ext_iff.mp ha_sp.2 _).mpr (by simp))
        ((Finset.ext_iff.mp hb_sp.2 _).mpr (by rw [hua]; simp))
        ((Finset.ext_iff.mp hb_sp.2 _).mpr (by rw [hva]; simp))
    have hdegR : ∀ u : Fin 6, (Gcross.filter fun p => p.2 = u).card ≤ 4 := by
      intro u
      let incAll := K6All.filter fun e => e.1 = u ∨ e.2 = u
      have hincAll_card : incAll.card = 5 := by revert u; decide
      let incCov := incAll ∩ T3.image edgeOf
      have hincCov_ge2 : 2 ≤ incCov.card := by
        have hmiss : (incAll \ T3.image edgeOf).card ≤ 3 := by
          calc (incAll \ T3.image edgeOf).card
              ≤ (K6All \ T3.image edgeOf).card := card_le_card (sdiff_subset_sdiff (filter_subset _ _) Subset.rfl)
            _ = 15 - 12 := by rw [card_sdiff, inter_eq_left.mpr himg_sub, hK6_card, himg_card]
            _ = 3 := rfl
        have hpart := card_sdiff_add_card_inter incAll (T3.image edgeOf)
        dsimp only [incCov]
        omega
      have he_x : ∀ e ∈ incCov, ∃ x : Fin 6, ({liftX x, liftU e.1, liftU e.2} : Finset (Fin 12)) ∈ L ∧
          e.1 < e.2 := by
        intro e he
        have heK : e ∈ K6All := (mem_filter.mp (mem_inter.mp he).1).1
        obtain ⟨a, haT, hae⟩ := mem_image.mp (mem_inter.mp he).2
        dsimp only [edgeOf] at hae; rw [dif_pos haT] at hae
        set xa := Classical.choose (hT3_edge a haT)
        have ha_sp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hT3_edge a haT)))
        refine ⟨xa, ?_, (mem_filter.mp heK).2⟩
        have h1 := congrArg Prod.fst hae; have h2 := congrArg Prod.snd hae
        dsimp at h1 h2
        rw [← h1, ← h2, ← ha_sp.2]
        exact (mem_filter.mp haT).1
      let covX : Finset (Fin 6) := incCov.attach.image fun e => Classical.choose (he_x e.1 e.2)
      have hcovX_ge2 : 2 ≤ covX.card := by
        rw [card_image_of_injOn]
        · simpa using hincCov_ge2
        · intro e₁ _ e₂ _ hx_eq
          have h1 := Classical.choose_spec (he_x e₁.1 e₁.2)
          have h2 := Classical.choose_spec (he_x e₂.1 e₂.2)
          let x := Classical.choose (he_x e₁.1 e₁.2)
          have h2' : ({liftX x, liftU e₂.1.1, liftU e₂.1.2} : Finset (Fin 12)) ∈ L := by
            have hx_eq' : Classical.choose (he_x e₂.1 e₂.2) = x := hx_eq.symm
            rw [← hx_eq']; exact h2.1
          by_contra hne_e
          have hne_val : e₁.1 ≠ e₂.1 := fun h => hne_e (Subtype.ext h)
          have hne_set : ({liftX x, liftU e₁.1.1, liftU e₁.1.2} : Finset (Fin 12)) ≠
              {liftX x, liftU e₂.1.1, liftU e₂.1.2} := by
            intro heq
            have h11 : liftU e₁.1.1 ∈ ({liftX x, liftU e₂.1.1, liftU e₂.1.2} : Finset (Fin 12)) := heq ▸ by simp
            have h12 : liftU e₁.1.2 ∈ ({liftX x, liftU e₂.1.1, liftU e₂.1.2} : Finset (Fin 12)) := heq ▸ by simp
            simp only [mem_insert, mem_singleton] at h11 h12
            rcases h11 with h | h | h
            · exact absurd h.symm (liftX_ne_liftU _ _)
            · have ha := liftU_injective h
              rcases h12 with h' | h' | h'
              · exact absurd h'.symm (liftX_ne_liftU _ _)
              · have hb := liftU_injective h'; omega
              · have hb := liftU_injective h'; exact hne_val (Prod.ext ha hb)
            · have ha := liftU_injective h
              rcases h12 with h' | h' | h'
              · exact absurd h'.symm (liftX_ne_liftU _ _)
              · have hb := liftU_injective h'; omega
              · have hb := liftU_injective h'; omega
          have hu1 : liftU u ∈ ({liftX x, liftU e₁.1.1, liftU e₁.1.2} : Finset (Fin 12)) := by
            rcases (mem_filter.mp (mem_inter.mp e₁.2).1).2 with h | h <;> rw [h] <;> simp
          have hu2 : liftU u ∈ ({liftX x, liftU e₂.1.1, liftU e₂.1.2} : Finset (Fin 12)) := by
            rcases (mem_filter.mp (mem_inter.mp e₂.2).1).2 with h | h <;> rw [h] <;> simp
          exact not_both_of_two_mem hN h1.1 h2' hne_set (liftX x) (liftU u)
            (liftX_ne_liftU x u) (by simp [x]) hu1 (by simp) hu2
      have hbij : (Gcross.filter fun p => p.2 = u).card ≤ (univ \ covX).card := by
        have hinj : ((Gcross.filter fun p => p.2 = u).image Prod.fst) ⊆ univ \ covX := by
          intro x hx
          obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := mem_image.mp hx
          obtain ⟨hpG, hp2⟩ := mem_filter.mp hp
          dsimp at hp2; subst hp2
          have hmem := (mem_filter.mp hpG).2
          refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
          intro hxc
          obtain ⟨e, _, hxe⟩ := mem_image.mp hxc
          have hsp := Classical.choose_spec (he_x e.1 e.2)
          rw [hxe] at hsp
          have hu_in : p2 = e.1.1 ∨ p2 = e.1.2 := by
            rcases (mem_filter.mp (mem_inter.mp e.2).1).2 with h | h
            · exact Or.inl h.symm
            · exact Or.inr h.symm
          exact not_bip_of_tri' hN (ne_of_lt hsp.2) hsp.1 hu_in hmem
        have hcard_eq : ((Gcross.filter fun p => p.2 = u).image Prod.fst).card =
            (Gcross.filter fun p => p.2 = u).card := by
          apply card_image_of_injOn
          intro p hp q hq hpq
          exact Prod.ext hpq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
        rw [← hcard_eq]
        exact card_le_card hinj
      have hsub : (univ \ covX).card = 6 - covX.card := by rw [card_sdiff, inter_univ]; rfl
      omega
    obtain ⟨col4, hcol4⟩ := konig_four_color Gcross hdegL hdegR
    let colLine : L → Fin 12 := fun A =>
      if A.val = M₁ then 6
      else if A.val = M₂ then 7
      else match kindOf A with
        | .baseB => 0
        | .edge2 u v _ => ⟨1 + (F 0 u v).val, by omega⟩
        | .tri _ u v _ => ⟨1 + (F 0 u v).val, by omega⟩
        | .bip x u => ⟨8 + (col4 (x, u)).val, by omega⟩
    refine ⟨colLine, ?_⟩
    intro A B hAB hmeet hcol
    have hA : (kindOf A).toFinset ∈ L := hkind A ▸ A.property
    have hB : (kindOf B).toFinset ∈ L := hkind B ▸ B.property
    have hne : (kindOf A).toFinset ≠ (kindOf B).toFinset := by
      rw [hkind A, hkind B]; exact fun h => hAB (Subtype.ext h)
    have hmeet' : ((kindOf A).toFinset ∩ (kindOf B).toFinset).Nonempty := by
      rwa [hkind A, hkind B]
    have hcol_ne6 : ∀ C : L, C.val ≠ M₁ → C.val ≠ M₂ → (colLine C).val ≠ 6 ∧ (colLine C).val ≠ 7 := by
      intro C h1 h2
      dsimp only [colLine]
      rw [if_neg h1, if_neg h2]
      cases kindOf C <;> dsimp <;> omega
    by_cases hA1 : A.val = M₁
    · by_cases hB1 : B.val = M₁
      · exact hAB (Subtype.ext (hA1.trans hB1.symm))
      · by_cases hB2 : B.val = M₂
        · dsimp only [colLine] at hcol
          rw [if_pos hA1, if_neg hB1, if_pos hB2] at hcol
          exact absurd hcol (by decide)
        · have hA6 : (colLine A).val = 6 := by dsimp only [colLine]; rw [if_pos hA1]; rfl
          exact (hcol_ne6 B hB1 hB2).1 (by rw [← hcol, hA6])
    · by_cases hA2 : A.val = M₂
      · by_cases hB1 : B.val = M₁
        · dsimp only [colLine] at hcol
          rw [if_neg hA1, if_pos hA2, if_pos hB1] at hcol
          exact absurd hcol (by decide)
        · by_cases hB2 : B.val = M₂
          · exact hAB (Subtype.ext (hA2.trans hB2.symm))
          · have hA7 : (colLine A).val = 7 := by dsimp only [colLine]; rw [if_neg hA1, if_pos hA2]; rfl
            exact (hcol_ne6 B hB1 hB2).2 (by rw [← hcol, hA7])
      · by_cases hB1 : B.val = M₁
        · have hB6 : (colLine B).val = 6 := by dsimp only [colLine]; rw [if_pos hB1]; rfl
          exact (hcol_ne6 A hA1 hA2).1 (by rw [hcol, hB6])
        · by_cases hB2 : B.val = M₂
          · have hB7 : (colLine B).val = 7 := by dsimp only [colLine]; rw [if_neg hB1, if_pos hB2]; rfl
            exact (hcol_ne6 A hA1 hA2).2 (by rw [hcol, hB7])
          · dsimp only [colLine] at hcol
            rw [if_neg hA1, if_neg hA2, if_neg hB1, if_neg hB2] at hcol
            have hval := congrArg Fin.val hcol
            generalize hkA : kindOf A = kA at hval hA hne hmeet'
            generalize hkB : kindOf B = kB at hval hB hne hmeet'
            cases kA with
            | baseB =>
              cases kB with
              | baseB => exact hne rfl
              | _ => dsimp at hval; omega
            | bip xa ua =>
              cases kB with
              | bip xb ub =>
                dsimp at hval
                have hpA : (xa, ua) ∈ Gcross := mem_filter.mpr ⟨mem_univ _, hA⟩
                have hpB : (xb, ub) ∈ Gcross := mem_filter.mpr ⟨mem_univ _, hB⟩
                have hne_p : (xa, ua) ≠ (xb, ub) := fun h => by
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hne rfl
                have hadj_p : (xa, ua).1 = (xb, ub).1 ∨ (xa, ua).2 = (xb, ub).2 := by
                  obtain ⟨z, hz⟩ := hmeet'
                  have hz1 := (mem_inter.mp hz).1; have hz2 := (mem_inter.mp hz).2
                  simp only [NormLine.toFinset, mem_insert, mem_singleton] at hz1 hz2
                  rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
                  · exact Or.inl (liftX_injective h)
                  · exact absurd h (liftX_ne_liftU _ _)
                  · exact absurd h.symm (liftX_ne_liftU _ _)
                  · exact Or.inr (liftU_injective h)
                exact hcol4 (xa, ua) hpA (xb, ub) hpB hne_p hadj_p (Fin.ext (by omega))
              | _ => dsimp at hval; omega
            | edge2 a₁ b₁ hab₁ =>
              cases kB with
              | edge2 a₂ b₂ hab₂ =>
                dsimp at hval
                obtain ⟨x, hx1, _, _⟩ := hF_disj 0 _ _ hA hB hne hmeet' a₁ b₁ a₂ b₂ hab₁ hab₂
                  (Or.inl rfl) (Or.inl rfl) (Fin.ext (by omega))
                exact NormLine.noConfusion hx1
              | tri xb a₂ b₂ hab₂ =>
                dsimp at hval
                obtain ⟨x, hx1, _, _⟩ := hF_disj 0 _ _ hA hB hne hmeet' a₁ b₁ a₂ b₂ hab₁ hab₂
                  (Or.inl rfl) (Or.inr ⟨xb, rfl⟩) (Fin.ext (by omega))
                exact NormLine.noConfusion hx1
              | _ => dsimp at hval; omega
            | tri xa a₁ b₁ hab₁ =>
              cases kB with
              | edge2 a₂ b₂ hab₂ =>
                dsimp at hval
                obtain ⟨x, _, hx2, _⟩ := hF_disj 0 _ _ hA hB hne hmeet' a₁ b₁ a₂ b₂ hab₁ hab₂
                  (Or.inr ⟨xa, rfl⟩) (Or.inl rfl) (Fin.ext (by omega))
                exact NormLine.noConfusion hx2
              | tri xb a₂ b₂ hab₂ =>
                dsimp at hval
                obtain ⟨x, hx1, hx2, hcx⟩ := hF_disj 0 _ _ hA hB hne hmeet' a₁ b₁ a₂ b₂ hab₁ hab₂
                  (Or.inr ⟨xa, rfl⟩) (Or.inr ⟨xb, rfl⟩) (Fin.ext (by omega))
                have hx_mem : x ∈ P.filter fun z => Collides L 0 z :=
                  mem_filter.mpr ⟨hcol_mem_P 0 x hcx, hcx⟩
                rw [hcol0_eq] at hx_mem
                have hx1_eq : xa = x := by injection hx1
                have hx2_eq : xb = x := by injection hx2
                have hA_card : A.val.card = 3 := by
                  rw [← hkind A, hkA]; dsimp [NormLine.toFinset]
                  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
                  · simp [liftU_injective.ne (ne_of_lt hab₁)]
                  · simp [liftX_ne_liftU]
                have hB_card : B.val.card = 3 := by
                  rw [← hkind B, hkB]; dsimp [NormLine.toFinset]
                  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
                  · simp [liftU_injective.ne (ne_of_lt hab₂)]
                  · simp [liftX_ne_liftU]
                rcases mem_insert.mp hx_mem with hxx1 | hx_eq2
                · have hM1_card : M₁.card = 3 := by
                    simp only [M₁]
                    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
                    · simp [liftU_injective.ne (ne_of_lt huv₁)]
                    · simp [liftX_ne_liftU]
                  have hsub3 : ({A.val, B.val, M₁} : Finset (Finset (Fin 12))) ⊆
                      L.filter fun a => liftX x₁ ∈ a ∧ a.card = 3 := by
                    intro C hC; simp only [mem_insert, mem_singleton] at hC
                    rcases hC with rfl | rfl | rfl
                    · exact mem_filter.mpr ⟨A.property,
                        by rw [← hkind A, hkA, hx1_eq, hxx1]; simp [NormLine.toFinset], hA_card⟩
                    · exact mem_filter.mpr ⟨B.property,
                        by rw [← hkind B, hkB, hx2_eq, hxx1]; simp [NormLine.toFinset], hB_card⟩
                    · exact mem_filter.mpr ⟨hM1L, by simp [M₁], hM1_card⟩
                  have hcard3 : ({A.val, B.val, M₁} : Finset (Finset (Fin 12))).card = 3 := by
                    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
                    · simp [hB1]
                    · simp [hAB, hA1]
                  have hle2 := hN.deg3_le (liftX x₁) ((mem_B0_iff _).mpr (by dsimp [liftX]; omega))
                  have := card_le_card hsub3; omega
                · have hxx2 : x = x₂ := mem_singleton.mp hx_eq2
                  have hM2_card : M₂.card = 3 := by
                    simp only [M₂]
                    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
                    · simp [liftU_injective.ne (ne_of_lt huv₂)]
                    · simp [liftX_ne_liftU]
                  have hsub3 : ({A.val, B.val, M₂} : Finset (Finset (Fin 12))) ⊆
                      L.filter fun a => liftX x₂ ∈ a ∧ a.card = 3 := by
                    intro C hC; simp only [mem_insert, mem_singleton] at hC
                    rcases hC with rfl | rfl | rfl
                    · exact mem_filter.mpr ⟨A.property,
                        by rw [← hkind A, hkA, hx1_eq, hxx2]; simp [NormLine.toFinset], hA_card⟩
                    · exact mem_filter.mpr ⟨B.property,
                        by rw [← hkind B, hkB, hx2_eq, hxx2]; simp [NormLine.toFinset], hB_card⟩
                    · exact mem_filter.mpr ⟨hM2L, by simp [M₂], hM2_card⟩
                  have hcard3 : ({A.val, B.val, M₂} : Finset (Finset (Fin 12))).card = 3 := by
                    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
                    · simp [hB2]
                    · simp [hAB, hA2]
                  have hle2 := hN.deg3_le (liftX x₂) ((mem_B0_iff _).mpr (by dsimp [liftX]; omega))
                  have := card_le_card hsub3; omega
              | _ => dsimp at hval; omega

private def relabel (e : Fin 12 ≃ Fin 12) (L : Finset (Finset (Fin 12))) :
    Finset (Finset (Fin 12)) :=
  L.image (Finset.map e.toEmbedding)

private lemma color_of_relabel (e : Fin 12 ≃ Fin 12) (L : Finset (Finset (Fin 12)))
    (hcol : ∃ col : relabel e L → Fin 12,
      ∀ A B : relabel e L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B) :
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
  obtain ⟨col, hproper⟩ := hcol
  refine ⟨fun A => col ⟨A.val.map e.toEmbedding, mem_image_of_mem _ A.property⟩, ?_⟩
  intro A B hne hmeet
  apply hproper
  · intro h; exact hne (Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h)))
  · rw [← Finset.map_inter]; exact hmeet.map

private lemma exists_norm_equiv (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12))
    (hbL : b ∈ L) (hb_card : b.card = 6)
    (hcard_le : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (hcard_ge : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdeg3 : ∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2)
    (hno3 : (L.filter fun a => Disjoint a b ∧ a.card = 3).card = 0)
    (h4 : 4 ≤ (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card) :
    ∃ e : Fin 12 ≃ Fin 12, IsNorm (relabel e L) := by
  classical
  have hcomp_card : ((univ : Finset (Fin 12)) \ b).card = 6 := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hb_card]
  let ec : Fin 6 ≃ ↥((univ : Finset (Fin 12)) \ b) := (equivFinOfCardEq hcomp_card).symm
  let eb : Fin 6 ≃ b := (equivFinOfCardEq hb_card).symm
  let f : Fin 12 → Fin 12 := fun i =>
    if h1 : i.val < 6 then (ec ⟨i.val, h1⟩).1
    else (eb ⟨i.val - 6, by omega⟩).1
  have hf_lt6 : ∀ (i : Fin 12) (h : i.val < 6), f i = (ec ⟨i.val, h⟩).1 := fun i h => by
    dsimp only [f]; rw [dif_pos h]
  have hf_ge6 : ∀ (i : Fin 12) (h : 6 ≤ i.val), f i = (eb ⟨i.val - 6, by omega⟩).1 := fun i h => by
    dsimp only [f]; rw [dif_neg (by omega)]
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6
    · rw [hf_lt6 i hi, hf_lt6 j hj] at hij
      have := congrArg Fin.val (ec.injective (Subtype.ext hij)); dsimp at this; exact Fin.ext this
    · have hfi : f i ∈ (univ : Finset (Fin 12)) \ b := by rw [hf_lt6 i hi]; exact (ec _).2
      have hfj : f j ∈ b := by rw [hf_ge6 j (by omega)]; exact (eb _).2
      exact absurd (hij ▸ hfj) (mem_sdiff.mp hfi).2
    · have hfj : f j ∈ (univ : Finset (Fin 12)) \ b := by rw [hf_lt6 j hj]; exact (ec _).2
      have hfi : f i ∈ b := by rw [hf_ge6 i (by omega)]; exact (eb _).2
      exact absurd (hij.symm ▸ hfi) (mem_sdiff.mp hfj).2
    · rw [hf_ge6 i (by omega), hf_ge6 j (by omega)] at hij
      have := congrArg Fin.val (eb.injective (Subtype.ext hij)); dsimp at this; exact Fin.ext (by omega)
  let e_fwd : Fin 12 ≃ Fin 12 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let e : Fin 12 ≃ Fin 12 := e_fwd.symm
  have he_map : ∀ S : Finset (Fin 12), S.map e_fwd.toEmbedding = S.image f := by
    intro S; ext z; simp only [mem_map, mem_image, Equiv.toEmbedding_apply]; rfl
  have hB0_img : b.map e.toEmbedding = B0 := by
    have hfwd : B0.map e_fwd.toEmbedding = b := by
      rw [he_map]
      apply eq_of_subset_of_card_le
      · intro z hz; obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        rw [hf_ge6 i ((mem_B0_iff i).mp hi)]; exact (eb _).2
      · rw [card_image_of_injective _ hf_inj, hb_card]; decide
    rw [← hfwd, Finset.map_map]; ext z; simp [e]
  have hdeg_eq : ∀ x : Fin 12,
      ((relabel e L).filter fun a => e x ∈ a ∧ a.card = 3).card =
      (L.filter fun a => x ∈ a ∧ a.card = 3).card := by
    intro x
    refine card_bij (fun a _ => a.map e.symm.toEmbedding) ?_ ?_ ?_
    · intro a ha
      obtain ⟨haR, hxa, ha3⟩ := mem_filter.mp ha
      obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp haR
      have hinv : (a₀.map e.toEmbedding).map e.symm.toEmbedding = a₀ := by
        rw [Finset.map_map]; ext z; simp
      rw [hinv]
      refine mem_filter.mpr ⟨ha₀, ?_, by simpa using ha3⟩
      simpa using hxa
    · intro a₁ _ a₂ _ h; exact Finset.map_injective _ h
    · intro a ha
      obtain ⟨haL, hxa, ha3⟩ := mem_filter.mp ha
      refine ⟨a.map e.toEmbedding, mem_filter.mpr ⟨mem_image_of_mem _ haL, ?_, by simpa using ha3⟩, ?_⟩
      · simpa using hxa
      · rw [Finset.map_map]; ext z; simp
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hB0_img ▸ mem_image_of_mem _ hbL
  · intro a ha hne
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha
    rw [card_map]; exact hcard_le a₀ ha₀ (fun h => hne (by rw [h, hB0_img]))
  · intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha
    rw [card_map]; exact hcard_ge a₀ ha₀
  · intro a ha c hc hne
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha
    obtain ⟨c₀, hc₀, rfl⟩ := mem_image.mp hc
    rw [← Finset.map_inter, card_map]; exact hlin a₀ ha₀ c₀ hc₀ (fun h => hne (by rw [h]))
  · intro x hx
    have hx' : e.symm x ∈ b := by have := hB0_img.symm ▸ hx; simpa using this
    have h1 := hdeg_eq (e.symm x)
    simp only [Equiv.apply_symm_apply] at h1
    rw [h1]; exact hdeg3 (e.symm x) hx'
  · intro a ha hdisj ha3
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha
    have ha₀3 : a₀.card = 3 := by simpa using ha3
    have hdisj0 : Disjoint a₀ b := by
      rw [disjoint_left]
      intro z hza hzb
      have h1 : e z ∈ a₀.map e.toEmbedding := mem_map.mpr ⟨z, hza, rfl⟩
      have h2 : e z ∈ B0 := hB0_img ▸ mem_map.mpr ⟨z, hzb, rfl⟩
      exact disjoint_left.mp hdisj h1 h2
    have hmem : a₀ ∈ L.filter fun c => Disjoint c b ∧ c.card = 3 := mem_filter.mpr ⟨ha₀, hdisj0, ha₀3⟩
    rw [card_eq_zero.mp hno3] at hmem
    exact notMem_empty _ hmem
  · have hbij : (B0.filter fun x => 2 ≤ ((relabel e L).filter fun a => x ∈ a ∧ a.card = 3).card).card =
        (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card := by
      refine card_bij (fun x _ => e.symm x) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxB, hx2⟩ := mem_filter.mp hx
        have hxb : e.symm x ∈ b := by have := hB0_img.symm ▸ hxB; simpa using this
        have h1 := hdeg_eq (e.symm x); simp only [Equiv.apply_symm_apply] at h1
        exact mem_filter.mpr ⟨hxb, h1 ▸ hx2⟩
      · intro x₁ _ x₂ _ h; exact e.symm.injective h
      · intro x hx
        obtain ⟨hxb, hx2⟩ := mem_filter.mp hx
        refine ⟨e x, mem_filter.mpr ⟨hB0_img ▸ mem_map.mpr ⟨x, hxb, rfl⟩, (hdeg_eq x).symm ▸ hx2⟩,
          e.symm_apply_apply x⟩
    rw [hbij]; exact h4

end Erdos19H2H3

/-- Solution to `Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3`. -/
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro L b hbL hb_card hcard_le hcard_ge hlin _ hdeg3 _ hno3 h4
  obtain ⟨e, hNorm⟩ := Erdos19H2H3.exists_norm_equiv L b hbL hb_card hcard_le hcard_ge hlin hdeg3 hno3 h4
  exact Erdos19H2H3.color_of_relabel e L (Erdos19H2H3.color_of_norm hNorm)
