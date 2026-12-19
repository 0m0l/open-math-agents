import OMAReductions.R_oeis_a370740_R1

-- Credit: @JohannesDav
open OMA.S_oeis_a370740

private lemma length_terms (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private lemma at_step (n : ℕ) : a (n + 2) = next (terms n) := by
  simp [a, terms, List.getD_eq_getElem?_getD, length_terms]

private lemma prefixes {n m : ℕ} (h : n ≤ m) : terms n ⊆ terms m := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => List.mem_append_left _ (ih h)

private def candidates (L : List ℕ) : Set ℕ :=
  {k | 0 < k ∧ k ∉ L ∧ rad (k * L.getLastD 1) = sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}}

private lemma chosen {L : List ℕ} (h : 0 < next L) : next L ∈ candidates L := by
  have hn : (candidates L).Nonempty := by
    by_contra! he
    change 0 < sInf (candidates L) at h
    simp [he, Nat.sInf_empty] at h
  exact Nat.sInf_mem hn

private lemma same_rad {p e f t : ℕ} (he : 0 < e) (hf : 0 < f) (hp : p.Prime) :
    rad (p ^ e * t) = rad (p ^ f * t) := by
  by_cases ht : t = 0
  · simp [ht]
  · simp [rad, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) ht,
      Nat.primeFactors_pow p he.ne', Nat.primeFactors_pow p hf.ne']

theorem OMA.solution : OMA.R_oeis_a370740_R1.H4 := by
  intro p hp i j e f hi hij he hf hi' hj'
  have pi := pow_pos hp.pos e
  have pj := pow_pos hp.pos f
  obtain _ | _ | i := i
  · omega
  · have h : a 1 = 1 := by rfl
    exact h ▸ hj' ▸ (one_lt_pow₀ hp.one_lt (by omega : f ≠ 0))
  obtain _ | _ | j := j <;> try omega
  rw [at_step] at hi' hj' ⊢
  rw [at_step]
  have first := chosen (L := terms i) (hi' ▸ pi)
  have later := chosen (L := terms j) (hj' ▸ pj)
  have fresh : next (terms j) ∉ terms i := fun h => later.2.1 (prefixes (by omega : i ≤ j) h)
  have valid : next (terms j) ∈ candidates (terms i) := by
    refine ⟨hj' ▸ pj, fresh, ?_⟩
    rw [hj', same_rad hf he hp, ← hi']
    exact first.2.2
  have low : next (terms i) ≤ next (terms j) := Nat.sInf_le valid
  apply lt_of_le_of_ne low
  intro eq
  apply later.2.1
  exact prefixes (by omega : i+1 ≤ j) (show next (terms j) ∈ terms (i+1) by simp [terms, ← eq])
