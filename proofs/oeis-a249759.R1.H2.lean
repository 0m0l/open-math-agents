import OMAReductions.R_oeis_a249759_R1

/-! The indexed correspondence between A249759 and A249761. -/

open OMA.S_oeis_a249759 OMA.R_oeis_a249759_R1

theorem OMA.solution : OMA.R_oeis_a249759_R1.H2 := by
  intro n
  let f (p : ℕ) := p + (p - 3)
  have hf : StrictMono f := by
    intro x y hxy
    dsimp [f]
    omega
  have hσ (p : ℕ) (hp : p ∈ S) : 3 ≤ p ∧ ArithmeticFunction.sigma 1 (p - 1) = f p := by
    obtain ⟨e, he, rfl, _⟩ := S_struct p hp
    have hpow : 2 ≤ (2 : ℕ) ^ e := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he
    rw [Nat.add_sub_cancel, sig2, pow_succ]
    dsimp [f]
    omega
  have himage : A249761 = f '' S := by
    ext q
    constructor
    · rintro ⟨hq, p, hp, rfl⟩
      exact ⟨p, ⟨hp, hq⟩, (hσ p ⟨hp, hq⟩).2.symm⟩
    · rintro ⟨p, hp, rfl⟩
      rw [← (hσ p hp).2]
      exact ⟨hp.2, p, hp.1, rfl⟩
  have hmem (p : ℕ) : f p ∈ A249761 ↔ p ∈ S := by
    rw [himage]
    exact hf.injective.mem_set_image
  change Nat.nth (· ∈ A249761) n = 2 * Nat.nth (· ∈ S) n - 3
  by_cases hzero : Nat.nth (· ∈ A249761) n = 0
  · obtain ⟨hfin, hcard⟩ := (Nat.nth_eq_zero.mp hzero).resolve_left
      (fun h => Nat.not_prime_zero h.1.1)
    have hs : S.Finite := (Set.finite_image_iff hf.injective.injOn).mp (himage ▸ hfin)
    have hsize : S.ncard = A249761.ncard := by
      rw [himage, Set.ncard_image_of_injective S hf.injective]
    have hzS : Nat.nth (· ∈ S) n = 0 := Nat.nth_of_card_le (p := (· ∈ S)) hs (by
      rw [← Set.ncard_eq_toFinset_card S hs, hsize, Set.ncard_eq_toFinset_card A249761 hfin]
      exact hcard)
    simp [hzero, hzS]
  · have hcomp := Nat.nth_comp_of_strictMono (p := (· ∈ A249761)) hf
      (fun q hq => by rw [himage] at hq; exact Set.image_subset_range _ _ hq)
      (Nat.lt_card_toFinset_of_nth_ne_zero hzero)
    simp only [hmem] at hcomp
    have hne : Nat.nth (· ∈ S) n ≠ 0 := fun hs => hzero (hcomp.symm.trans (congrArg f hs))
    have ha (p : ℕ) (hp : 3 ≤ p) : f p = 2 * p - 3 := by
      dsimp [f]
      omega
    exact hcomp.symm.trans (ha _ (hσ _ (Nat.nth_mem_of_ne_zero hne)).1)
