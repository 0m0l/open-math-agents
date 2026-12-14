import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R2.H2.R1.H2.R1
-- Credit: @josusanmartin
-- Counting the lines of the pencil through q as the sum over W of one over the fiber size, with fibers of size at most 3, forces more than three times as many points in fibers of size 3 as of size 1, and then fibers of size 2 or 3 carry three sevenths of W.

open EuclideanGeometry

lemma oma_mem_lines {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} (h : L ∈ linesWithPointsFor 4 S) :
    (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ affineSpan ℝ {a, b} = L) ∧ ((L : Set ℝ²) ∩ S).ncard = 4 := by
  obtain ⟨⟨a, ha, b, hb, hab, hL⟩, h4⟩ := h
  exact ⟨⟨a, ha, b, hb, hab, hL⟩, h4⟩

lemma oma_line_eq {L : AffineSubspace ℝ ℝ²} {a b p x : ℝ²} (hab : a ≠ b)
    (hL : affineSpan ℝ {a, b} = L) (hp : p ∈ L) (hx : x ∈ L) (hpx : p ≠ x) :
    L = affineSpan ℝ {p, x} := by
  subst hL
  have hcol := collinear_insert_insert_of_mem_affineSpan_pair hp hx
  have h1 := hcol.affineSpan_eq_of_ne (by simp) (by simp) hpx
  have h2 := hcol.affineSpan_eq_of_ne (by simp) (by simp) hab
  exact h2.trans h1.symm

lemma oma_pencil {α β : Type*} [DecidableEq β] (W : Finset α) (f : α → β) (c : α → ℕ)
    (hc : ∀ p ∈ W, c p = (W.filter (fun b => f b = f p)).card) (h3 : ∀ p ∈ W, c p ≤ 3)
    (h : 2 * (W.image f).card < W.card) :
    ∃ j ∈ ({2, 3} : Finset ℕ), 3 * W.card ≤ 7 * (W.filter (fun p => c p = j)).card := by
  have hc1 : ∀ p ∈ W, 1 ≤ c p := by
    intro p hp
    rw [hc p hp]
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hA : ∑ p ∈ W, 6 / c p = 6 * (W.image f).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := W) (t := W.image f) (g := f)
      (fun x hx => Finset.mem_image_of_mem f hx)]
    rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro L hL
    obtain ⟨p0, hp0, hp0L⟩ := Finset.mem_image.mp hL
    have hfib : ∀ x ∈ W.filter (fun x => f x = L), c x = (W.filter (fun x => f x = L)).card := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      rw [hc x hx'.1, hx'.2]
    rw [Finset.sum_congr rfl (fun x hx => by rw [hfib x hx])]
    rw [Finset.sum_const, smul_eq_mul]
    have hm1 : 1 ≤ (W.filter (fun x => f x = L)).card :=
      Finset.card_pos.mpr ⟨p0, Finset.mem_filter.mpr ⟨hp0, hp0L⟩⟩
    have hm3 : (W.filter (fun x => f x = L)).card ≤ 3 := by
      have := h3 p0 hp0
      rw [hc p0 hp0, hp0L] at this
      exact this
    interval_cases (W.filter (fun x => f x = L)).card <;> rfl
  have hB : ∑ p ∈ W, 6 / c p = ∑ p ∈ W, (6 * (if c p = 1 then 1 else 0) +
      3 * (if c p = 2 then 1 else 0) + 2 * (if c p = 3 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro p hp
    have h1 := hc1 p hp
    have h2 := h3 p hp
    interval_cases (c p) <;> rfl
  have hW : W.card = ∑ p ∈ W, ((if c p = 1 then 1 else 0) +
      (if c p = 2 then 1 else 0) + (if c p = 3 then 1 else 0)) := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro p hp
    have h1 := hc1 p hp
    have h2 := h3 p hp
    interval_cases (c p) <;> rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter] at hB
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter,
    ← Finset.card_filter] at hW
  by_contra hne
  have n2 : 7 * (W.filter (fun p => c p = 2)).card < 3 * W.card := by
    by_contra hh
    exact hne ⟨2, by simp, by omega⟩
  have n3 : 7 * (W.filter (fun p => c p = 3)).card < 3 * W.card := by
    by_contra hh
    exact hne ⟨3, by simp, by omega⟩
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H2_R1.H1 := by
  classical
  intro S W hWS q hq hqW hL hlt
  have hne : ∀ p ∈ W, q ≠ p := fun p hp h => hqW (h ▸ hp)
  have key := oma_pencil W (fun p => line[ℝ,q,p])
    (fun p => (W.filter (fun b => b ∈ line[ℝ,q,p])).card) ?_ ?_ (by convert hlt)
  · obtain ⟨j, hj, hle⟩ := key
    exact ⟨j, hj, by convert hle⟩
  · intro p hp
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro b hb
    constructor
    · intro hbL
      exact (oma_line_eq (hne p hp) rfl (left_mem_affineSpan_pair _ _ _) hbL (hne b hb)).symm
    · intro heq
      have : b ∈ line[ℝ,q,b] := right_mem_affineSpan_pair _ _ _
      rw [heq] at this
      exact this
  · intro p hp
    have h4 := (oma_mem_lines (hL p hp)).2
    have hcoe : ((line[ℝ,q,p] : Set ℝ²) ∩ (S : Set ℝ²)) =
        ((S.filter (fun x => x ∈ line[ℝ,q,p]) : Finset ℝ²) : Set ℝ²) := by
      ext x
      simp [and_comm]
    rw [hcoe, Set.ncard_coe_finset] at h4
    have hqm : q ∈ S.filter (fun x => x ∈ line[ℝ,q,p]) :=
      Finset.mem_filter.mpr ⟨hq, left_mem_affineSpan_pair _ _ _⟩
    have hsub : W.filter (fun b => b ∈ line[ℝ,q,p]) ⊆ (S.filter (fun x => x ∈ line[ℝ,q,p])).erase q := by
      intro b hb
      have hb' := Finset.mem_filter.mp hb
      exact Finset.mem_erase.mpr ⟨(hne b hb'.1).symm, Finset.mem_filter.mpr ⟨hWS hb'.1, hb'.2⟩⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hqm, h4] at this
    exact this
