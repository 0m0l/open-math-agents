import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H2_R1
import Mathlib

/- Erdős 891. Sieving three simultaneous primes modulo 5, 7 and 13. -/
-- Credit: @pankajarm

/-- The period of both bases divides 12 at each of the three primes. -/
private theorem period12 {p x : ℕ} (hx : x^12 ≡ 1 [MOD p]) (n : ℕ) :
    x ^ n ≡ x ^ (n % 12) [MOD p] := by
  conv_lhs => rw [← Nat.mod_add_div n 12, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using (hx.pow (n / 12)).mul_left (x ^ (n % 12))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 4096 in
private theorem small_table :
    ∀ c : Bool, ∀ a b : Fin 12,
    a.val % 2 = 1 → b.val % 2 = 1 →
    ¬ (a.val % 3 = 1 ∧ b.val % 3 = 0) → ¬ (a.val % 3 = 0 ∧ b.val % 3 = 1) →
    (let M := 2^a.val * 3^b.val
     let test := fun p => M % p ≠ 2 ∧ M % p ≠ 3 ∧
        (if c then (M + 2) % p ≠ 0 else M % p ≠ 4)
     test 5 ∧ test 7 ∧ test 13) →
    (if c then ((a.val % 6 = 1 ∧ b.val % 6 = 1) ∨ (a.val % 6 = 3 ∧ b.val % 6 = 3))
     else (a.val, b.val) ∈ [(1,1), (3,3), (3,11), (5,1), (7,7),
       (9,5), (9,9), (11,7), (11,11)]) := by
  intro c
  cases c <;> simp only [Bool.false_eq_true, if_false, if_true] <;> decide +kernel

private theorem proper {M d p : ℕ} (hm : d ∣ M) (hp : p.Prime)
    (hd : d < p) (hd0 : 0 < d) (hx : (M/d-1).Prime) (hl : p < M/d-1) :
    M % p ≠ d := by
  intro h
  have hc : M ≡ d [MOD p] := h.trans (Nat.mod_eq_of_lt hd).symm
  have hdiv := hc.symm.dvd'
  rw [show M-d = d * (M/d-1) by rw [Nat.mul_sub, mul_one, Nat.mul_div_cancel' hm]] at hdiv
  exact Nat.not_prime_of_dvd_of_lt ((hp.dvd_mul.mp hdiv).resolve_left
    (Nat.not_dvd_of_pos_of_lt hd0 hd)) hp.two_le hl hx

private theorem good_residue {M m p : ℕ} (hp : p.Prime) (pl : 4 < p) (ph : p ≤ 13)
    (hM : 100 ≤ M) (hd : 12 ∣ M) (he : M ≡ m [MOD p])
    (h2 : (M/2-1).Prime) (h3 : (M/3-1).Prime) (c : Bool)
    (hp2 : c = true → (M/2+1).Prime) (h4 : c = false → (M/4-1).Prime) :
    m % p ≠ 2 ∧ m % p ≠ 3 ∧ (if c then (m + 2) % p ≠ 0 else m % p ≠ 4) := by
  have he' : M % p = m % p := he
  rw [← he']
  refine ⟨proper (by omega) hp (by omega) (by decide) h2 (by omega),
    proper (by omega) hp (by omega) (by decide) h3 (by omega), ?_⟩
  cases c
  · exact proper (by omega) hp pl (by decide) (h4 rfl) (by omega)
  · change (m + 2) % p ≠ 0
    intro h
    have hdiv : p ∣ M+2 := Nat.dvd_of_mod_eq_zero
      (Eq.trans (show (M+2)%p = (m+2)%p from he.add_right 2) h)
    rw [show M+2 = 2*(M/2+1) by omega] at hdiv
    exact Nat.not_prime_of_dvd_of_lt ((hp.dvd_mul.mp hdiv).resolve_left
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))) hp.two_le (by omega) (hp2 rfl)

set_option maxHeartbeats 1800000 in
theorem sieve_windows :
  ∀ M a b i : ℕ, 100 ≤ M → 3 ≤ i → M = 2^a * 3^b → Odd a → Odd b →
    12 ∣ M → (a-1).Coprime b → a.Coprime (b-1) →
    (M/2-1).Prime → (M/3-1).Prime →
    (i = 3 → (M/2+1).Prime) → (4 ≤ i → (M/4-1).Prime) →
    ((i = 3 ∧ ((a % 6 = 1 ∧ b % 6 = 1) ∨ (a % 6 = 3 ∧ b % 6 = 3))) ∨
     (4 ≤ i ∧ (a % 12, b % 12) ∈ [(1,1), (3,3), (3,11), (5,1), (7,7),
       (9,5), (9,9), (11,7), (11,11)]))
    := by
  intro M a b i hM hi hm ha hb hd hc hc' h2 h3 hplus h4
  let m := 2^(a%12) * 3^(b%12)
  have e5 : M ≡ m [MOD 5] := by
    rw [hm]; exact (period12 (by decide) _).mul (period12 (by decide) _)
  have e7 : M ≡ m [MOD 7] := by
    rw [hm]; exact (period12 (by decide) _).mul (period12 (by decide) _)
  have e13 : M ≡ m [MOD 13] := by
    rw [hm]; exact (period12 (by decide) _).mul (period12 (by decide) _)

  have na : ¬ (a%12%3 = 1 ∧ b%12%3 = 0) :=
    by
      intro w
      have : 3 ∣ (a-1).gcd b := Nat.dvd_gcd (by omega) (by omega)
      rw [hc.gcd_eq_one] at this
      omega
  have nb : ¬ (a%12%3 = 0 ∧ b%12%3 = 1) := by
    intro w
    have : 3 ∣ a.gcd (b-1) := Nat.dvd_gcd (by omega) (by omega)
    rw [hc'.gcd_eq_one] at this
    omega
  have e (c : Bool) := small_table c ⟨a%12, by omega⟩ ⟨b%12, by omega⟩
  have ha' := Nat.odd_iff.mp ha
  have hb' := Nat.odd_iff.mp hb
  have ok {p : ℕ} (pr : p.Prime) (lo : 4 < p) (hi : p ≤ 13) (he : M ≡ m [MOD p]) :=
    good_residue pr lo hi hM hd he h2 h3
  have x := ok (by decide) (by decide) (by decide) e5
  have y := ok (by decide) (by decide) (by decide) e7
  have z := ok (by decide) (by decide) (by decide) e13
  by_cases ic : i = 3
  · have f : true = true → (M/2+1).Prime := fun _ => hplus ic
    have g : true = false → (M/4-1).Prime := by simp
    have v := e true (by dsimp; omega) (by dsimp; omega) na nb
      ⟨x true f g, y true f g, z true f g⟩
    left
    refine ⟨ic, ?_⟩
    change a%12%6 = 1 ∧ b%12%6 = 1 ∨ a%12%6 = 3 ∧ b%12%6 = 3 at v
    omega
  · have f : false = true → (M/2+1).Prime := by simp
    have g : false = false → (M/4-1).Prime := fun _ => h4 (by omega)
    right
    exact ⟨by omega, e false (by dsimp; omega) (by dsimp; omega) na nb
      ⟨x false f g, y false f g, z false f g⟩⟩

theorem OMA.solution : OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H2_R1.H3 :=
  sieve_windows
