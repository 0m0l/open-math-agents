import OMAReductions.R_oeis_a229609_R1

/-!
Upper endpoints for the first four rows of Clark Kimberling's OEIS A229609.
Credit: @manolosake.

None of 2, 3, 11 and 17 is a successor of a prime under the array rule.
Counting how many of these can already be starts gives four upper bounds
without having to identify the rows exactly. For the fourteen steps that
follow we only need to exclude primes *above* each proposed upper bound.
-/

open OMA.S_oeis_a229609

private theorem list_length (r : ℕ) : (starts r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [starts, ih]

private theorem seeds (r s : ℕ) (hs : s ∈ starts r) : s = 0 ∨ s.Prime := by
  induction r with
  | zero => simp [starts] at hs
  | succ r ih =>
    rw [starts, List.mem_append, List.mem_singleton] at hs
    rcases hs with h | rfl
    · exact ih h
    · let A := {p : ℕ | p.Prime ∧ ∀ x ∈ starts r, ∀ k : ℕ, p ≠ step^[k] x}
      change sInf A = 0 ∨ (sInf A).Prime
      rcases Set.eq_empty_or_nonempty A with he | hne
      · left; simp [he]
      · exact Or.inr (Nat.sInf_mem hne).1

private theorem after_step (s : ℕ) (hs : s = 0 ∨ s.Prime) :
    (step s = 0 ∨ (step s).Prime) ∧ step s ∉ ({2,3,11,17} : Finset ℕ) := by
  rcases hs with rfl | hp
  · decide +kernel
  have h2 := hp.two_le
  have hprime : (step s).Prime := Nat.findGreatest_spec (m := 2) (by omega) Nat.prime_two
  refine ⟨Or.inr hprime, ?_⟩
  by_cases h : s < 7
  · interval_cases s <;> first | exact absurd hp (by decide) | decide +kernel
  · have h19 : 19 ≤ step s := Nat.le_findGreatest (by omega) (by decide : Nat.Prime 19)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

private theorem upper_start (r b : ℕ) (P : Finset ℕ) (size : r < P.card)
    (sub : P ⊆ ({2,3,11,17} : Finset ℕ))
    (good : ∀ p ∈ P, Nat.Prime p ∧ p ≤ b) : T r 0 ≤ b := by
  have hc : (starts r).toFinset.card < P.card :=
    lt_of_le_of_lt (List.toFinset_card_le _) (by rwa [list_length])
  obtain ⟨p, hp, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have skip : ∀ s ∈ starts r, ∀ k : ℕ, p ≠ step^[k] s := by
    intro s hs k
    have inv : ∀ j : ℕ, step^[j] s = 0 ∨ (step^[j] s).Prime := by
      intro j
      induction j with
      | zero => exact seeds r s hs
      | succ j ih => rw [Function.iterate_succ_apply']; exact (after_step _ ih).1
    cases k with
    | zero => exact fun h => fresh (List.mem_toFinset.mpr (h.symm ▸ hs))
    | succ j =>
      rw [Function.iterate_succ_apply']
      intro he
      exact (after_step _ (inv j)).2 (he ▸ sub hp)
  change (starts (r+1)).getD r 0 ≤ b
  rw [starts, List.getD_append_right _ _ _ _ (by rw [list_length]), list_length, Nat.sub_self]
  exact le_trans (Nat.sInf_le (s := {q : ℕ | q.Prime ∧ ∀ s ∈ starts r, ∀ k : ℕ, q ≠ step^[k] s})
    (m := p) ⟨(good p hp).1, skip⟩) (good p hp).2

private theorem gap {r k a : ℕ} (h : T r k ≤ a) (b : ℕ) (ha : 1 ≤ a)
    (exclude : (List.range (3*a-1-b)).all (fun i =>
      @decide (¬ Nat.Prime (b+1+i)) (@instDecidableNot _ (Nat.decidablePrime' _))) = true) :
    T r (k+1) ≤ b := by
  have hmono : step (T r k) ≤ step a :=
    Nat.findGreatest_mono (fun _ hp => hp) (by omega : 3*T r k - 1 ≤ 3*a - 1)
  change step^[k+1] (start r) ≤ b
  rw [Function.iterate_succ_apply']
  apply le_trans hmono
  by_contra! hg
  have hmax : step a ≤ 3*a-1 := Nat.findGreatest_le _
  have hp : (step a).Prime := Nat.findGreatest_spec (m := 2) (by omega) Nat.prime_two
  have hm : step a - (b+1) ∈ List.range (3*a-1-b) := List.mem_range.mpr (by omega)
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have hc := of_decide_eq_true (List.all_eq_true.mp exclude _ hm)
  rw [show b+1+(step a-(b+1)) = step a by omega] at hc
  exact hc hp

private theorem bound_0 : T 0 14 ≤ 6188263 := by
  have h0 := upper_start 0 2 {2} (by decide) (by decide) (by decide)
  have h1 := gap h0 5 (by decide) (by decide +kernel)
  have h2 := gap h1 13 (by decide) (by decide +kernel)
  have h3 := gap h2 37 (by decide) (by decide +kernel)
  have h4 := gap h3 109 (by decide) (by decide +kernel)
  have h5 := gap h4 317 (by decide) (by decide +kernel)
  have h6 := gap h5 947 (by decide) (by decide +kernel)
  have h7 := gap h6 2837 (by decide) (by decide +kernel)
  have h8 := gap h7 8501 (by decide) (by decide +kernel)
  have h9 := gap h8 25471 (by decide) (by decide +kernel)
  have h10 := gap h9 76403 (by decide) (by decide +kernel)
  have h11 := gap h10 229199 (by decide) (by decide +kernel)
  have h12 := gap h11 687593 (by decide) (by decide +kernel)
  have h13 := gap h12 2062759 (by decide) (by decide +kernel)
  have h14 := gap h13 6188263 (by decide) (by decide +kernel)
  exact h14

private theorem bound_1 : T 1 14 ≤ 9126757 := by
  have h0 := upper_start 1 3 {2, 3} (by decide) (by decide) (by decide)
  have h1 := gap h0 7 (by decide) (by decide +kernel)
  have h2 := gap h1 19 (by decide) (by decide +kernel)
  have h3 := gap h2 53 (by decide) (by decide +kernel)
  have h4 := gap h3 157 (by decide) (by decide +kernel)
  have h5 := gap h4 467 (by decide) (by decide +kernel)
  have h6 := gap h5 1399 (by decide) (by decide +kernel)
  have h7 := gap h6 4177 (by decide) (by decide +kernel)
  have h8 := gap h7 12527 (by decide) (by decide +kernel)
  have h9 := gap h8 37579 (by decide) (by decide +kernel)
  have h10 := gap h9 112691 (by decide) (by decide +kernel)
  have h11 := gap h10 338033 (by decide) (by decide +kernel)
  have h12 := gap h11 1014089 (by decide) (by decide +kernel)
  have h13 := gap h12 3042257 (by decide) (by decide +kernel)
  have h14 := gap h13 9126757 (by decide) (by decide +kernel)
  exact h14

private theorem bound_2 : T 2 14 ≤ 46342633 := by
  have h0 := upper_start 2 11 {2, 3, 11} (by decide) (by decide) (by decide)
  have h1 := gap h0 31 (by decide) (by decide +kernel)
  have h2 := gap h1 89 (by decide) (by decide +kernel)
  have h3 := gap h2 263 (by decide) (by decide +kernel)
  have h4 := gap h3 787 (by decide) (by decide +kernel)
  have h5 := gap h4 2357 (by decide) (by decide +kernel)
  have h6 := gap h5 7069 (by decide) (by decide +kernel)
  have h7 := gap h6 21193 (by decide) (by decide +kernel)
  have h8 := gap h7 63577 (by decide) (by decide +kernel)
  have h9 := gap h8 190717 (by decide) (by decide +kernel)
  have h10 := gap h9 572137 (by decide) (by decide +kernel)
  have h11 := gap h10 1716401 (by decide) (by decide +kernel)
  have h12 := gap h11 5149189 (by decide) (by decide +kernel)
  have h13 := gap h12 15447547 (by decide) (by decide +kernel)
  have h14 := gap h13 46342633 (by decide) (by decide +kernel)
  exact h14

private theorem bound_3 : T 3 14 ≤ 71972891 := by
  have h0 := upper_start 3 17 {2, 3, 11, 17} (by decide) (by decide) (by decide)
  have h1 := gap h0 47 (by decide) (by decide +kernel)
  have h2 := gap h1 139 (by decide) (by decide +kernel)
  have h3 := gap h2 409 (by decide) (by decide +kernel)
  have h4 := gap h3 1223 (by decide) (by decide +kernel)
  have h5 := gap h4 3659 (by decide) (by decide +kernel)
  have h6 := gap h5 10973 (by decide) (by decide +kernel)
  have h7 := gap h6 32917 (by decide) (by decide +kernel)
  have h8 := gap h7 98737 (by decide) (by decide +kernel)
  have h9 := gap h8 296201 (by decide) (by decide +kernel)
  have h10 := gap h9 888557 (by decide) (by decide +kernel)
  have h11 := gap h10 2665669 (by decide) (by decide +kernel)
  have h12 := gap h11 7996997 (by decide) (by decide +kernel)
  have h13 := gap h12 23990969 (by decide) (by decide +kernel)
  have h14 := gap h13 71972891 (by decide) (by decide +kernel)
  exact h14

-- A single cutoff works for all four rows and every later term.
private theorem from_fourteen (i : Fin 4) (k : ℕ) (hk : 14 ≤ k) :
    (T i.val k : ℝ) / 3^(k+1) <
    (![0.431271, 0.636060, 3.229698, 5.015915] : Fin 4 → ℝ) i := by
  apply lt_of_le_of_lt (OMA.R_oeis_a229609_R1.ratio_antitone i.val hk)
  fin_cases i
  · apply lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound_0) (by positivity))
    norm_num
  · apply lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound_1) (by positivity))
    norm_num
  · apply lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound_2) (by positivity))
    norm_num
  · apply lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound_3) (by positivity))
    norm_num

theorem OMA.solution : OMA.R_oeis_a229609_R1.H2 := by
  intro i
  exact ⟨14, from_fourteen i 14 le_rfl⟩
