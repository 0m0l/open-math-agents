import OMAStatements.S_mo_487157

-- Credit: @bigdegenenergy

namespace OMA.R_mo_487157_R3

open OMA.S_mo_487157 (Cell SideConnected Congruent Straight)

/-- Small primes: covering the board suffices; disjointness and containment
of the tiles in the board are not needed for this part. -/
def H1 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p → Finset Cell), p.Prime → p ≤ 3 →
    (∀ i, (tiles i).card = p ∧ SideConnected (tiles i)) →
    (∀ i j, Congruent (tiles i) (tiles j)) →
    (∀ z : Cell, 0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ) →
      ∃ i, z ∈ tiles i) →
    ∀ i, Straight (tiles i)

/-- Open remainder: primes at least five, with the original tiling assumptions. -/
def H2 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p → Finset Cell), p.Prime → 5 ≤ p →
    (∀ i, (tiles i).card = p ∧ SideConnected (tiles i)) →
    (∀ i j, Congruent (tiles i) (tiles j)) →
    (∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) →
    (∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) →
    ∀ i, Straight (tiles i)

section SmallPrimes

private lemma neighbor {s : Finset Cell} (hs : SideConnected s)
    {a b : Cell} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∃ c ∈ s, |a.1 - c.1| + |a.2 - c.2| = 1 := by
  rcases (hs.2 a ha b hb).cases_head with he | ⟨c, ⟨_, hc, hd⟩, _⟩
  · exact (hab he).elim
  · exact ⟨c, hc, hd⟩

private lemma step_bounds {a b : Cell} (h : |a.1 - b.1| + |a.2 - b.2| = 1) :
    -1 ≤ a.1 - b.1 ∧ a.1 - b.1 ≤ 1 ∧ -1 ≤ a.2 - b.2 ∧ a.2 - b.2 ≤ 1 ∧
      (a.1 = b.1 ∨ a.2 = b.2) := by
  by_cases hx : 0 ≤ a.1 - b.1
  · rw [abs_of_nonneg hx] at h
    by_cases hy : 0 ≤ a.2 - b.2
    · rw [abs_of_nonneg hy] at h
      omega
    · rw [abs_of_nonpos (by omega : a.2 - b.2 ≤ 0)] at h
      omega
  · rw [abs_of_nonpos (by omega : a.1 - b.1 ≤ 0)] at h
    by_cases hy : 0 ≤ a.2 - b.2
    · rw [abs_of_nonneg hy] at h
      omega
    · rw [abs_of_nonpos (by omega : a.2 - b.2 ≤ 0)] at h
      omega

private lemma straight_domino {s : Finset Cell} (hc : s.card = 2)
    (hs : SideConnected s) : Straight s := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
  obtain ⟨c, hcs, hstep⟩ := neighbor hs (by simp : a ∈ ({a, b} : Finset Cell))
    (by simp : b ∈ ({a, b} : Finset Cell)) hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcs
  rcases hcs with he | he <;> subst c
  · simp at hstep
  · rcases (step_bounds hstep).2.2.2.2 with h | h
    · exact Or.inl ⟨b.1, by simpa using h⟩
    · exact Or.inr ⟨b.2, by simpa using h⟩

private lemma close_corner_coords {x y : ℤ} (hx : x = 0 ∨ x = 2)
    (hy : y = 0 ∨ y = 2) (hl : -1 ≤ x - y) (hu : x - y ≤ 1) : x = y := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega

/-- A connected tromino through two different corners is a bar. Those
corners cannot be neighbors, so the third cell is adjacent to both. -/
private lemma straight_of_two_corners {s : Finset Cell} (hc : s.card = 3)
    (hs : SideConnected s) {a b : Cell} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (ha₁ : a.1 = 0 ∨ a.1 = 2) (ha₂ : a.2 = 0 ∨ a.2 = 2)
    (hb₁ : b.1 = 0 ∨ b.1 = 2) (hb₂ : b.2 = 0 ∨ b.2 = 2) : Straight s := by
  have not_adjacent : ¬ (|a.1 - b.1| + |a.2 - b.2| = 1) := by
    intro h
    obtain ⟨lx, ux, ly, uy, _⟩ := step_bounds h
    exact hab (Prod.ext (close_corner_coords ha₁ hb₁ lx ux)
      (close_corner_coords ha₂ hb₂ ly uy))
  obtain ⟨c, hcs, hac⟩ := neighbor hs ha hb hab
  have hca : c ≠ a := by
    intro h
    simp [h] at hac
  have hcb : c ≠ b := by
    intro h
    exact not_adjacent (h ▸ hac)
  have hset : ({a, b, c} : Finset Cell) = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [hc, Finset.card_eq_three.mpr ⟨a, b, c, hab, hca.symm, hcb.symm, rfl⟩]
  obtain ⟨d, hds, hbd⟩ := neighbor hs hb ha hab.symm
  rw [← hset] at hds
  simp only [Finset.mem_insert, Finset.mem_singleton] at hds
  have hbc : |b.1 - c.1| + |b.2 - c.2| = 1 := by
    rcases hds with he | he | he <;> subst d
    · exact (not_adjacent (by simpa only [abs_sub_comm b.1 a.1, abs_sub_comm b.2 a.2] using hbd)).elim
    · simp at hbd
    · exact hbd
  obtain ⟨lax, uax, lay, uay, hax | hay⟩ := step_bounds hac <;>
    obtain ⟨lbx, ubx, lby, uby, hbx | hby⟩ := step_bounds hbc
  · rw [← hset]
    exact Or.inl ⟨c.1, by simp [hax, hbx]⟩
  · exact (hab (Prod.ext (close_corner_coords ha₁ hb₁ (by omega) (by omega))
      (close_corner_coords ha₂ hb₂ (by omega) (by omega)))).elim
  · exact (hab (Prod.ext (close_corner_coords ha₁ hb₁ (by omega) (by omega))
      (close_corner_coords ha₂ hb₂ (by omega) (by omega)))).elim
  · rw [← hset]
    exact Or.inr ⟨c.2, by simp [hay, hby]⟩

private lemma straight_of_congruent {s t : Finset Cell} (hst : Congruent s t)
    (hs : Straight s) : Straight t := by
  obtain ⟨shift, sx, sy, swap, _, _, hmem⟩ := hst
  cases swap <;> rcases hs with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    refine ⟨shift.1 + sx * k, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (hmem y).mp hy
    simp [hk x hx]
  · right
    refine ⟨shift.2 + sy * k, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (hmem y).mp hy
    simp [hk x hx]
  · right
    refine ⟨shift.2 + sy * k, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (hmem y).mp hy
    simp [hk x hx]
  · left
    refine ⟨shift.1 + sx * k, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (hmem y).mp hy
    simp [hk x hx]

theorem small_primes : H1 := by
  classical
  intro p tiles hp hle htile hcong hcover
  have hmin := hp.two_le
  have hcases : p = 2 ∨ p = 3 := by omega
  rcases hcases with rfl | rfl
  · intro i
    exact straight_domino (htile i).1 (htile i).2
  · -- Assign each of the four corners to a covering tile.
    let corner (u : Bool × Bool) : Cell := (if u.1 then 2 else 0, if u.2 then 2 else 0)
    have hinj : Function.Injective corner := by
      intro u v e
      rcases u with ⟨_ | _, _ | _⟩ <;> rcases v with ⟨_ | _, _ | _⟩ <;>
        norm_num [corner, Prod.mk.injEq] at e <;> rfl
    have hex (u : Bool × Bool) : ∃ i, corner u ∈ tiles i := by
      apply hcover
      rcases u with ⟨_ | _, _ | _⟩ <;> norm_num [corner]
    choose f hf using hex
    obtain ⟨u, v, huv, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
    have hcoords (w : Bool × Bool) :
        ((corner w).1 = 0 ∨ (corner w).1 = 2) ∧
        ((corner w).2 = 0 ∨ (corner w).2 = 2) := by
      rcases w with ⟨_ | _, _ | _⟩ <;> norm_num [corner]
    have hbar : Straight (tiles (f u)) := straight_of_two_corners
      (htile (f u)).1 (htile (f u)).2 (hf u) (he.symm ▸ hf v) (fun e => huv (hinj e))
      (hcoords u).1 (hcoords u).2 (hcoords v).1 (hcoords v).2
    intro i
    exact straight_of_congruent (hcong (f u) i) hbar

end SmallPrimes

theorem main : H1 → H2 → type_of% @OMA.S_mo_487157.main := by
  intro hsmall hlarge p tiles hp htile hcong hdisj hcover
  by_cases hl : 5 ≤ p
  · exact hlarge p tiles hp hl htile hcong hdisj hcover
  · have hn4 : ¬ Nat.Prime 4 := by decide
    have hne : p ≠ 4 := fun h => hn4 (h ▸ hp)
    have hs : p ≤ 3 := by omega
    exact hsmall p tiles hp hs htile hcong (fun z hz => (hcover z).mpr hz)

end OMA.R_mo_487157_R3
