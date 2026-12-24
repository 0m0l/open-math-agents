import OMAReductions.R_oeis_a087942_R1_H1_R1_H2_R1_H2_R1

-- Credit: @vavo

private def witnesses : List (ℕ × ℕ) :=
  [ (37,389), (31,397), (41,389), (31,401), (37,397), (47,389), (37,401), (31,409),
    (41,401), (43,401), (37,409), (47,401), (31,419), (31,421), (53,401), (37,419),
    (37,421), (41,419), (31,431), (31,433), (47,419), (37,431), (31,439), (41,431),
    (31,443), (37,439), (47,431), (31,449), (43,439), (41,443), (37,449), (31,457),
    (41,449), (31,461), (31,463), (47,449), (31,467), (37,463), (41,461), (37,467),
    (43,463), (41,467), (31,479), (73,439), (47,467), (37,479), (31,487), (41,479),
    (31,491), (37,487), (47,479), (37,491), (31,499), (41,491), (31,503), (37,499),
    (47,491), (31,509), (43,499), (41,503), (37,509), (61,487), (41,509), (31,521),
    (31,523), (47,509), (37,521), (37,523), (41,521), (41,523), (43,523), (47,521),
    (47,523), (31,541), (53,521), (53,523), (31,547), (59,521), (41,541), (37,547),
    (83,503), (31,557), (43,547), (71,521), (31,563), (73,523), (41,557), (31,569),
    (31,571), (41,563), (37,569), (31,577), (41,569), (41,571), (37,577), (47,569),
    (31,587), (43,577), (53,569), (31,593), (79,547), (41,587), (31,599), (31,601),
    (41,593), (37,599), (31,607), (41,599), (41,601), (31,613), (47,599), (31,617),
    (31,619), (53,599), (37,617), (37,619), (41,617), (41,619), (31,631), (47,617),
    (47,619), (37,631), (53,617), (31,641), (31,643), (59,617), (31,647), (37,643),
    (41,641), (31,653), (43,643), (41,647), (31,659), (31,661), (41,653), (37,659),
    (37,661), (41,659), (41,661), (31,673), (47,659), (31,677), (37,673), (53,659),
    (31,683), (43,673), (41,677), (37,683), (31,691), (41,683) ]

private def primeCheck (v : ℕ) : Bool :=
  decide (2 ≤ v ∧ v < 30^2 ∧ Nat.gcd v (Nat.factorial 30) = 1)

private theorem sound {v : ℕ} (h : primeCheck v = true) : v.Prime := by
  unfold primeCheck at h
  obtain ⟨hl,hu,hg⟩ := of_decide_eq_true h
  by_contra bad
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) bad
  have hb : v.minFac ≤ 30 := by
    by_contra hgt
    have := Nat.pow_le_pow_left (show 30 ≤ v.minFac by omega) 2
    omega
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd v) (Nat.dvd_factorial hp.pos hb)
  rw [hg, Nat.dvd_one] at hd
  exact hp.ne_one hd

private def valid (i : ℕ) : Bool :=
  let (a,b) := witnesses.getD i (0,0)
  primeCheck a && primeCheck b && decide (31 + a + b = 457 + 2*i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 150).all valid = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a087942_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro n lo hi ⟨j,hj⟩
  obtain ⟨i,hi',rfl⟩ : ∃ i : ℕ, i < 150 ∧ n = 457 + 2*i :=
    ⟨j-228, by omega, by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi')
  unfold valid at h
  generalize witnesses.getD i (0,0) = p at h
  obtain ⟨a,b⟩ := p
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨31,a,b,by decide,sound h.1.1,sound h.1.2,h.2⟩
