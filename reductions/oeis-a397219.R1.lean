import OMAStatements.S_oeis_a397219

-- Credit: @nixhound. Prime-power propagation suggested by @jh005479-sudo.
-- The greedy comparison at a pure prime power uses @7fff-zip's observation.
namespace OMA.R_oeis_a397219_R1

open OMA.S_oeis_a397219

def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ i : ℕ, 1 ≤ i ∧ a i = p

def H2 : Prop := ∀ p e : ℕ, p.Prime → 0 < e →
    (∃ i : ℕ, 1 ≤ i ∧ a i = p ^ e) → ∃ j : ℕ, 1 ≤ j ∧ a j = p ^ (e + 1)

lemma build_length (n : ℕ) : (build n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build, ih]

lemma last_entry (n : ℕ) :
    a (n + 1) = if n = 0 then 2 else OMA.S_oeis_a397219.next (build n) (row n) (col n) := by
  simp [a, build, build_length]

lemma occurred {m n : ℕ} (hm : m ∈ build n) : ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  induction n with
  | zero => simp [build] at hm
  | succ n ih =>
    rw [build, ← last_entry] at hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with h | h
    · exact ih h
    · exact ⟨n+1, by omega, h.symm⟩

lemma share {p e m b : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hd : p ∣ m) (h : 1 < (p^e).gcd b) : 1 < m.gcd b := by
  have hb : p ∣ b := by
    by_contra hn
    have hc := ((hp.coprime_iff_not_dvd).2 hn).pow_left e
    exact h.ne' hc
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hd hb))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397219.main := by
  intro primes step m hm
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have powers (k : ℕ) : ∃ i : ℕ, 1 ≤ i ∧ a i = p^(k+1) := by
    induction k with
    | zero => simpa using primes p hp
    | succ k ih => exact step p (k+1) hp (by omega) ih
  obtain ⟨i, hi, hx⟩ := powers m
  have big : m < p^(m+1) := by
    have := Nat.lt_pow_self hp.one_lt (n := m+1)
    omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [last_entry] at hx
  split at hx
  · omega
  · by_contra missing
    have fresh : m ∉ build n := fun h => missing (occurred h)
    unfold OMA.S_oeis_a397219.next at hx
    have good := Nat.sInf_mem (Nat.nonempty_of_pos_sInf ((Nat.zero_lt_of_lt big).trans_eq hx.symm))
    rw [hx] at good
    obtain ⟨_, _, h₁, h₂⟩ := good
    have lift := fun {b : ℕ} => @share p (m+1) m b hp (by omega) (Nat.minFac_dvd m)
    apply big.not_ge
    rw [← hx]
    apply Nat.sInf_le
    exact ⟨by omega, fresh, fun h => lift (h₁ h),
      fun h => ⟨lift (h₂ h).1, lift (h₂ h).2⟩⟩

end OMA.R_oeis_a397219_R1
