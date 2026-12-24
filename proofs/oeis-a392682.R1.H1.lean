import OMAReductions.R_oeis_a392682_R1

-- Credit: @Cameron-Lyons
/-!
A392682, forward inclusion. The full allowed size gives A293457.
Size two forces a pair adding to p and hence containing 2.
At p = 7 size two is excluded, so use the full sum 31/30 instead.
-/
open OMA.S_oeis_a392682 Finset

private theorem pair_dvd {p a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : (p : ℤ) ∣ (1 / (a : ℚ) + 1 / b).num) : p ∣ a + b := by
  have eq : 1 / (a : ℚ) + 1 / b = Rat.divInt ((a : ℤ) + b) ((a : ℤ) * b) := by
    rw [Rat.divInt_eq_div]
    push_cast
    field_simp
    ring
  rw [eq] at hd
  have h := dvd_trans hd (Rat.num_dvd _ (by positivity : (a : ℤ) * b ≠ 0))
  exact_mod_cast h

theorem OMA.solution : OMA.R_oeis_a392682_R1.H1 := by
  rintro p ⟨hp, hp3, H⟩
  have hk : 3 ≤ Nat.primeCounting p := by
    have h5 : 5 ≤ p := by
      by_contra! hn
      have : p = 4 := by omega
      subst p
      exact (by decide : ¬Nat.Prime 4) hp
    exact le_trans (by decide +kernel : 3 ≤ Nat.primeCounting 5)
      (Nat.monotone_primeCounting h5)
  have hc : ((range p).filter Nat.Prime).card + 1 = Nat.primeCounting p := by
    change _ = Nat.count Nat.Prime (p + 1)
    rw [Nat.count_succ, if_pos hp, Nat.count_eq_card_filter_range]
  obtain ⟨s, hs, hsub, hd⟩ := H (Nat.primeCounting p - 1) (by omega) (by omega) (by omega)
  have es : s = (range p).filter Nat.Prime := by
    apply eq_of_subset_of_card_le _ (by omega)
    intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr (hsub x hx).2, (hsub x hx).1⟩
  rw [es] at hd
  refine ⟨⟨hp, ?_⟩, hp, hd⟩
  have hskip : 5 < p → 2 + 2 ≠ Nat.primeCounting p := by
    intro h5 he
    have hlt : p < 11 := by
      by_contra! hn
      have h := Nat.monotone_primeCounting hn
      have : Nat.primeCounting 11 = 5 := by decide +kernel
      omega
    have h7 : p = 7 := by
      interval_cases p <;> first | rfl | exact False.elim ((by decide : ¬Nat.Prime _) hp)
    subst p
    exact (by decide +kernel :
      ¬ (7 : ℤ) ∣ (∑ q ∈ (range 7).filter Nat.Prime, (1 : ℚ) / q).num) hd
  obtain ⟨u, hu, hpr, he⟩ := H 2 (by decide) (by omega) hskip
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hu
  obtain ⟨ha, hap⟩ := hpr a (by simp)
  obtain ⟨hb, hbp⟩ := hpr b (by simp)
  rw [sum_pair hab] at he
  have heq : a + b = p := by
    have dd := pair_dvd ha.pos hb.pos he
    have lo := Nat.le_of_dvd (by have := ha.pos; omega) dd
    have de : p ∣ (a + b) - p := Nat.dvd_sub dd dvd_rfl
    by_contra ne
    have := Nat.le_of_dvd (by omega) de
    omega
  rcases ha.eq_two_or_odd with h | h
  · rwa [show p - 2 = b by omega]
  rcases hb.eq_two_or_odd with h' | h'
  · rwa [show p - 2 = a by omega]
  have ho := hp.eq_two_or_odd
  omega

