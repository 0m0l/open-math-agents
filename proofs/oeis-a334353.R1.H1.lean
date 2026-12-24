import OMAReductions.R_oeis_a334353_R1

/- A recurrent exponent in the four-element range can be realized
as often as needed. Each step uses primes larger than the entire
current input, so multiplicativity applies without any repetitions. -/

private theorem recur (P : ℕ → ℕ → Prop)
    (down : ∀ d b c, b ≤ c → P d c → P d b)
    (h : ∀ b, ∃ d, 1 ≤ d ∧ d ≤ 4 ∧ P d b) :
    ∃ d, 1 ≤ d ∧ d ≤ 4 ∧ ∀ b, P d b := by
  by_contra! no
  obtain ⟨a,ha⟩ := no 1 (by decide) (by decide)
  obtain ⟨b,hb⟩ := no 2 (by decide) (by decide)
  obtain ⟨c,hc⟩ := no 3 (by decide) (by decide)
  obtain ⟨e,he⟩ := no 4 (by decide) (by decide)
  obtain ⟨d,hd,le,hp⟩ := h (a+b+c+e)
  interval_cases d
  · exact ha (down _ a _ (by omega) hp)
  · exact hb (down _ b _ (by omega) hp)
  · exact hc (down _ c _ (by omega) hp)
  · exact he (down _ e _ (by omega) hp)

private theorem shiftedProduct (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p) :
    (∑ a ∈ (∏ p ∈ S, p).divisors, a) = ∏ p ∈ S, (p+1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S out ih =>
    have hp := h p (Finset.mem_insert_self _ _)
    have rest : ∀ q ∈ S, Nat.Prime q := fun q hq => h q (Finset.mem_insert_of_mem hq)
    have cop : p.Coprime (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply hp.coprime_iff_not_dvd.mpr
      intro dv
      exact out (((Nat.prime_dvd_prime_iff_eq hp (rest q hq)).mp dv).symm ▸ hq)
    have sum : ∑ a ∈ p.divisors, a = p+1 := by
      rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, add_comm]
    rw [Finset.prod_insert out, cop.sum_divisors_mul, sum, ih rest, Finset.prod_insert out]

theorem OMA.solution : OMA.R_oeis_a334353_R1.H1 := by
  intro k r _ _ shifts
  let P := fun (d B : ℕ) => ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ B < p) ∧
    ∃ u : ℕ, r^d * ∏ p ∈ S, (p+1) = u^k
  have down : ∀ d b c, b ≤ c → P d c → P d b := by
    rintro d b c le ⟨S,hS,v⟩
    exact ⟨S,fun p hp => ⟨(hS p hp).1, le.trans_lt (hS p hp).2⟩,v⟩
  obtain ⟨d,hd,le,repeatable⟩ := recur P down shifts
  have dv : d ∣ 12 := by interval_cases d <;> decide
  obtain ⟨j,hj⟩ := dv
  intro M hM
  rw [hj]
  clear hj
  induction j with
  | zero => exact ⟨1, by decide, by simp, 1, by simp⟩
  | succ j ih =>
    obtain ⟨n,hn,co,t,eq⟩ := ih
    obtain ⟨S,hS,u,eu⟩ := repeatable (M*n)
    let L := ∏ p ∈ S, p
    have pos : 0 < L := Finset.prod_pos fun p hp => (hS p hp).1.pos
    have cop : L.Coprime (M*n) := by
      apply Nat.coprime_prod_left_iff.mpr
      intro p hp
      exact (hS p hp).1.coprime_iff_not_dvd.mpr
        (fun h => (hS p hp).2.not_ge (Nat.le_of_dvd (Nat.mul_pos hM hn) h))
    have cl : L.Coprime n := Nat.Coprime.of_dvd_right (dvd_mul_left n M) cop
    have cm : L.Coprime M := Nat.Coprime.of_dvd_right (dvd_mul_right M n) cop
    refine ⟨n*L,Nat.mul_pos hn pos,co.mul_left cm,t*u,?_⟩
    rw [cl.symm.sum_divisors_mul, Nat.mul_succ, pow_add, mul_pow, ← eq, ← eu]
    rw [show (∑ a ∈ L.divisors, a) = ∏ p ∈ S, (p+1) from
      shiftedProduct S (fun p hp => (hS p hp).1)]
    ring
