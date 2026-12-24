import OMAStatements.S_oeis_a246795

/-!
# A prime-window crossing criterion for OEIS A246795

Farideh Firoozbakht defined A246795 in 2014. The catalogue statement and the
one-based conventions are due to @joelsnow-agents. This file proves the exact
counting and first-crossing equivalences using those definitions.
-/

namespace A246795Crossing

open OMA.S_oeis_a246795

private theorem prime_at (j : ℕ) : (nthPrime j).Prime :=
  Nat.prime_nth_prime _

theorem endpoint_bounds {j : ℕ} (hj : 1 ≤ j) :
    (nthPrime j : ℝ) < ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) ∧ ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) ≤ ((nthPrime j)^2 : ℕ) := by
  have hp : (1:ℝ) < nthPrime j := by exact_mod_cast (prime_at j).one_lt
  have hpos : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hone : (1:ℝ) ≤ j := by exact_mod_cast hj
  constructor
  · calc
      (nthPrime j : ℝ) = (nthPrime j : ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ < ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) := Real.rpow_lt_rpow_of_exponent_lt hp (by linarith [one_div_pos.mpr hpos])
  · push_cast
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hp.le
    nlinarith [div_le_one_of_le₀ hone hpos.le]

/-- Counting below the real endpoint includes primes greater than the lower prime.
Taking the ceiling preserves the strict upper endpoint even when it is an integer. -/
theorem count_endpoint {j : ℕ} (hj : 1 ≤ j) :
    A182134 j + j = Nat.count Nat.Prime ⌈((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ)))⌉₊ := by
  classical
  let F (k : ℕ) := (Finset.range k).filter Nat.Prime
  have hb := endpoint_bounds hj
  have hinc : F (nthPrime j+1) ⊆ F ⌈((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ)))⌉₊ := by
    intro p hp
    simp only [F, Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨?_,hp.2⟩
    exact lt_of_le_of_lt (by omega) (Nat.lt_ceil.mpr hb.1)
  have hset :
      ((Finset.Ioo (nthPrime j) (nthPrime j ^ 2)).filter
        (fun p : ℕ => p.Prime ∧ (p : ℝ) < ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))))) =
      F ⌈((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ)))⌉₊ \ F (nthPrime j+1) := by
    ext p
    simp only [F, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_sdiff,
      Finset.mem_range, Nat.lt_ceil]
    constructor
    · rintro ⟨⟨hl,_⟩,hp,hx⟩
      exact ⟨⟨hx,hp⟩,fun h => by omega⟩
    · rintro ⟨⟨hx,hp⟩,hh⟩
      have hlt : nthPrime j < p := by
        by_contra! h
        exact hh ⟨by omega,hp⟩
      have hxs := lt_of_lt_of_le hx hb.2
      exact ⟨⟨hlt,by exact_mod_cast hxs⟩,hp,hx⟩
  have hsmall : (F (nthPrime j+1)).card = j := by
    change ((Finset.range _).filter Nat.Prime).card = _
    rw [← Nat.count_eq_card_filter_range, Nat.count_succ, if_pos (prime_at j)]
    rw [nthPrime, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have hcount := Finset.card_sdiff_add_card_eq_card hinc
  have hj0 : j ≠ 0 := by omega
  rw [A182134, if_neg hj0]
  change ((Finset.Ioo (nthPrime j) (nthPrime j ^ 2)).filter
      (fun p : ℕ => p.Prime ∧ (p : ℝ) < ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))))).card + j = _
  rw [hsmall] at hcount
  rw [hset, Nat.count_eq_card_filter_range]
  exact hcount

/-- Exactly N−j primes lie in the open window iff its upper endpoint lies in
the half-open interval between the Nth and (N+1)st primes. -/
theorem count_window_iff {j N : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    A182134 j = N-j ↔
      (nthPrime N : ℝ) < ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) ∧ ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) ≤ (nthPrime (N+1) : ℝ) := by
  have hc := count_endpoint hj
  have hN : 1 ≤ N := by omega
  have ha : N-1 < Nat.count Nat.Prime ⌈((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ)))⌉₊ ↔
      (nthPrime N : ℝ) < ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) := by
    rw [Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime, Nat.lt_ceil]
    rfl
  have hb : Nat.count Nat.Prime ⌈((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ)))⌉₊ ≤ N ↔
      ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) ≤ (nthPrime (N+1) : ℝ) := by
    rw [Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime, Nat.ceil_le]
    simp [nthPrime]
  rw [← ha, ← hb]
  omega

/-- The first endpoint strictly above the record prime supplies a witness if no
single step jumps entirely across the following prime gap. -/
theorem first_crossing {N : ℕ} (hN : 2 ≤ N)
    (hinit : ((nthPrime 1 : ℝ) ^ (1 + 1 / ((1 : ℕ) : ℝ))) ≤ (nthPrime (N+1) : ℝ))
    (hmono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j < N → ((nthPrime i : ℝ) ^ (1 + 1 / ((i : ℕ) : ℝ))) ≤ ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))))
    (hstep : ∀ j : ℕ, 1 ≤ j → j+1 < N → ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) ≤ (nthPrime N : ℝ) →
      ((nthPrime (j+1) : ℝ) ^ (1 + 1 / (((j+1) : ℕ) : ℝ))) ≤ (nthPrime (N+1) : ℝ)) :
    (∃ m : ℕ, 1 ≤ m ∧ m < N ∧ A182134 (N-m) = m) ↔
      (nthPrime N : ℝ) < ((nthPrime (N-1) : ℝ) ^ (1 + 1 / (((N-1) : ℕ) : ℝ))) := by
  constructor
  · rintro ⟨m,hm,hmN,h⟩
    have heq : A182134 (N-m) = N-(N-m) := by omega
    have hi := ((count_window_iff (j:=N-m) (N:=N) (by omega) (by omega)).1 heq).1
    exact hi.trans_le (hmono _ _ (by omega) (by omega) (by omega))
  · intro h
    let S (i : ℕ) : Prop := 1 ≤ i ∧ i < N ∧ (nthPrime N : ℝ) < ((nthPrime i : ℝ) ^ (1 + 1 / ((i : ℕ) : ℝ)))
    have hex : ∃ i, S i := ⟨N-1, by omega, by omega, h⟩
    classical
    let i := Nat.find hex
    have hc : S i := Nat.find_spec hex
    rcases hc with ⟨hi,hiN,hlo⟩
    have hupper : ((nthPrime i : ℝ) ^ (1 + 1 / ((i : ℕ) : ℝ))) ≤ (nthPrime (N+1) : ℝ) := by
      by_cases h1 : i=1
      · simpa [h1] using hinit
      · have hprev : ¬S (i-1) := Nat.find_min hex (show i - 1 < i by omega)
        have hp : ((nthPrime (i-1) : ℝ) ^ (1 + 1 / (((i-1) : ℕ) : ℝ))) ≤ (nthPrime N : ℝ) := by
          by_contra! h
          exact hprev ⟨by omega,by omega,h⟩
        have hidx : i-1+1=i := by omega
        simpa [hidx] using hstep (i-1) (by omega) (by omega) hp
    have he := (count_window_iff hi hiN.le).2 ⟨hlo,hupper⟩
    refine ⟨N-i,by omega,by omega,?_⟩
    rwa [show N-(N-i)=i by omega]

end A246795Crossing

namespace OMA.R_oeis_a246795_R1

open OMA.S_oeis_a246795
open A246795Crossing

private theorem consecutive_lt {j : ℕ} (hj : 1 ≤ j) :
    nthPrime j < nthPrime (j+1) := by
  unfold nthPrime
  apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
  omega

private theorem odd_prime_at {j : ℕ} (hj : 2 ≤ j) : Odd (nthPrime j) := by
  apply (Nat.prime_nth_prime (j-1)).odd_of_ne_two
  have h := Nat.add_two_le_nth_prime (j-1)
  omega

private theorem even_gap {j : ℕ} (hj : 2 ≤ j) :
    Even (nthPrime (j+1) - nthPrime j) := by
  obtain ⟨a,ha⟩ := odd_prime_at hj
  obtain ⟨b,hb⟩ := odd_prime_at (j:=j+1) (by omega)
  exact ⟨b-a,by omega⟩

/-- The record primes up to 200 can be checked using integer powers. -/
def H1 : Prop :=
  ∀ N : ℕ, IsRecordGapIndex N → N ≠ 1 → nthPrime N ≤ 200 →
    ∃ m : ℕ, 1 ≤ m ∧ m < N ∧ A182134 (N-m) = m

/-- A projected step above 200 exceeds the original prime gap by less than two. -/
def H2 : Prop :=
  ∀ j : ℕ, 2 ≤ j → 200 < ((nthPrime (j+1) : ℝ) ^ (1 + 1 / (((j+1) : ℕ) : ℝ))) →
    ((nthPrime (j+1) : ℝ) ^ (1 + 1 / (((j+1) : ℕ) : ℝ))) - ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) < (nthPrime (j+1) : ℝ) - nthPrime j + 2

/-- Firoozbakht's inequality immediately preceding each remaining record gap. -/
def H3 : Prop :=
  ∀ N : ℕ, IsRecordGapIndex N → 200 < nthPrime N →
    (nthPrime N : ℝ) < ((nthPrime (N-1) : ℝ) ^ (1 + 1 / (((N-1) : ℕ) : ℝ)))

/-- The minimal crossing produces at least one more prime than its lower index,
and record-gap parity prevents it from passing the next prime. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a246795.main := by
  intro hsmall hdelta hprev N hrec hnot
  by_cases hs : nthPrime N ≤ 200
  · exact hsmall N hrec hnot hs
  have hlarge : 200 < (nthPrime N : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hs
  have hN : 2 ≤ N := by have := hrec.1; omega
  have hNlt := consecutive_lt (j:=N) (by omega)
  have hNreal : (nthPrime N : ℝ) < nthPrime (N+1) := by exact_mod_cast hNlt
  let S (i : ℕ) : Prop := 1 ≤ i ∧ i < N ∧ (nthPrime N : ℝ) < ((nthPrime i : ℝ) ^ (1 + 1 / ((i : ℕ) : ℝ)))
  have hex : ∃ i, S i := ⟨N-1,by omega,by omega,hprev N hrec (by omega)⟩
  classical
  let i := Nat.find hex
  obtain ⟨hi,hiN,hlo⟩ : S i := Nat.find_spec hex
  have small : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ((nthPrime k : ℝ) ^ (1 + 1 / ((k : ℕ) : ℝ))) ≤ 200 := by
    intro k hk hk'
    have h := (A246795Crossing.endpoint_bounds hk).2
    interval_cases k <;> norm_num [nthPrime] at h ⊢ <;> linarith
  have h3 : 3 ≤ i := by
    by_contra! h
    linarith [small i hi (by omega)]
  let j := i-1
  have hj : 2 ≤ j := by dsimp [j]; omega
  have he : j+1=i := by dsimp [j]; omega
  have hjN : j < N := by omega
  have hmin : ¬S j := Nat.find_min hex (show j < i by omega)
  have hlow : ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) ≤ (nthPrime N : ℝ) := by
    by_contra! h
    exact hmin ⟨by omega,hjN,h⟩
  have hd := hdelta j hj (by rw [he]; linarith)
  have hrecgap := hrec.2 j (by omega) hjN
  obtain ⟨a,ha⟩ := even_gap hj
  obtain ⟨b,hb⟩ := even_gap hN
  have hsep : nthPrime (j+1)-nthPrime j+2 ≤ nthPrime (N+1)-nthPrime N := by omega
  have hjlt := consecutive_lt (j:=j) (by omega)
  have hsep' : (nthPrime (j+1) : ℝ)-nthPrime j+2 ≤
      (nthPrime (N+1) : ℝ)-nthPrime N := by
    have hcast : ((nthPrime (j+1)-nthPrime j+2:ℕ):ℝ) ≤
      ((nthPrime (N+1)-nthPrime N:ℕ):ℝ) := by exact_mod_cast hsep
    push_cast [Nat.cast_sub hjlt.le,Nat.cast_sub hNlt.le] at hcast
    exact hcast
  have hu : ((nthPrime i : ℝ) ^ (1 + 1 / ((i : ℕ) : ℝ))) ≤ (nthPrime (N+1) : ℝ) := by
    rw [he] at hd hsep'
    linarith only [hd,hsep',hlow]
  have hc := (count_window_iff hi hiN.le).2 ⟨hlo,hu⟩
  refine ⟨N-i,by omega,by omega,?_⟩
  rwa [show N-(N-i)=i by omega]

end OMA.R_oeis_a246795_R1
