import OMAReductions.R_oeis_a307792_R1

-- Reduction oeis-a307792.R1.H1.R2 of step oeis-a307792.R1.H1
-- Credit: @sturdy4days

-- Literature: Ctibor O. Zizka, OEIS A307792, https://oeis.org/A307792
-- The entry records the conjecture. Here the least two digits rule out
-- all but two congruence classes for odd indices in the parent reduction.

namespace OMA.R_oeis_a307792_R1_H1_R2

/-- The decimal units and tens digits both divide a nonzero digit product. -/
private theorem two_digits_dvd {t n : ℕ} (ht : 10 ≤ t) (h : (Nat.digits 10 t).prod = n) :
    t % 10 ∣ n ∧ (t / 10) % 10 ∣ n := by
  rw [← h, Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < t),
    Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < t / 10)]
  constructor <;> apply List.dvd_prod <;> simp

private theorem small_index (n : ℕ) (hn : n ≤ 3) :
    (Nat.digits 10 (n*(n+1)/2)).prod = n → n = 1 := by
  interval_cases n <;> decide

private theorem exclude_prime {p : ℕ} (hp : Nat.Prime p) (h3 : ¬p ∣ 3) (h7 : ¬p ∣ 7)
    (v w : ℕ) : ¬p ∣ 3^v * 7^w := by
  intro hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact h3 (hp.dvd_of_dvd_pow h)
  · exact h7 (hp.dvd_of_dvd_pow h)

private theorem power_mod_four {a : ℕ} (ha : a^4 ≡ 1 [MOD 40]) (k : ℕ) :
    a^k ≡ a^(k%4) [MOD 40] := by
  have he := (ha.pow (k/4)).mul_left (a^(k%4))
  simpa only [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] using he

set_option maxRecDepth 4096 in
private theorem residue_sieve : ∀ j : Fin 200,
    j.val % 2 = 1 → j.val % 5 ≠ 0 →
    let t := j.val*(j.val+1)/2
    ¬ 2 ∣ t%10 → ¬ 5 ∣ t%10 → ¬ 2 ∣ t/10%10 → ¬ 5 ∣ t/10%10 →
    j.val % 40 = 13 ∨ j.val % 40 = 21 := by decide

private theorem exponents_sieve : ∀ i j : Fin 4,
    let r := (3^i.val * 7^j.val) % 40
    r = 13 ∨ r = 21 → i.val % 2 = 1 ∧ i.val = j.val := by decide

/-- Except for one, an odd solution requires exponents congruent to one another
modulo four, both odd. In particular both three and seven must divide it. -/
theorem exponent_restriction (v w : ℕ)
    (h : (Nat.digits 10 ((3^v*7^w)*(3^v*7^w+1)/2)).prod = 3^v*7^w) :
    3^v*7^w = 1 ∨ (v%2 = 1 ∧ v%4 = w%4) := by
  let n := 3^v*7^w
  change (Nat.digits 10 (n*(n+1)/2)).prod = n at h
  change n = 1 ∨ _
  by_cases hn : n ≤ 3
  · exact Or.inl (small_index n hn h)
  right
  have h2 : ¬2 ∣ n := exclude_prime (by decide) (by decide) (by decide) v w
  have h5 : ¬5 ∣ n := exclude_prime (by decide) (by decide) (by decide) v w
  have hbig := Nat.mul_le_mul (show 4 ≤ n by omega) (show 5 ≤ n+1 by omega)
  obtain ⟨du,dt⟩ := two_digits_dvd (by omega) h
  let j : Fin 200 := ⟨n%200, Nat.mod_lt _ (by decide)⟩
  have hm : j.val ≡ n [MOD 200] := Nat.mod_modEq _ _
  have hm' := hm.mul (hm.add_right 1)
  change j.val*(j.val+1)%200 = n*(n+1)%200 at hm'
  have hc : j.val % 40 = 13 ∨ j.val % 40 = 21 := by
    apply residue_sieve j
    · dsimp [j]; omega
    · dsimp [j]; omega
    · intro h'; exact h2 (dvd_trans (by omega) du)
    · intro h'; exact h5 (dvd_trans (by omega) du)
    · intro h'; exact h2 (dvd_trans (by omega) dt)
    · intro h'; exact h5 (dvd_trans (by omega) dt)
  have m := (power_mod_four (a := 3) (by decide) v).mul
    (power_mod_four (a := 7) (by decide) w)
  change n%40 = (3^(v%4) * 7^(w%4))%40 at m
  have n40 : n%40=13 ∨ n%40=21 := by dsimp [j] at hc; omega
  have ht := exponents_sieve ⟨v%4, Nat.mod_lt _ (by decide)⟩
    ⟨w%4, Nat.mod_lt _ (by decide)⟩ (m ▸ n40)
  change (v%4)%2 = 1 ∧ v%4 = w%4 at ht
  exact ⟨by omega, ht.2⟩

/-- The positive even indices. -/
def H1 : Prop := ∀ u v w : ℕ, let n := 2^(u+1) * 3^v * 7^w
  (Nat.digits 10 (n*(n+1)/2)).prod ≠ n

/-- Both odd-index exponents are one modulo four. -/
def H2 : Prop := ∀ a b : ℕ, let n := 3^(4*a+1) * 7^(4*b+1)
  (Nat.digits 10 (n*(n+1)/2)).prod ≠ n

/-- Both odd-index exponents are three modulo four. -/
def H3 : Prop := ∀ a b : ℕ, let n := 3^(4*a+3) * 7^(4*b+3)
  (Nat.digits 10 (n*(n+1)/2)).prod ≠ n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a307792_R1.H1 := by
  intro he h₁ h₃ u v w
  dsimp only
  intro hd
  cases u with
  | succ u => exact (he u v w hd).elim
  | zero =>
    simp only [pow_zero, one_mul] at hd ⊢
    rcases exponent_restriction v w hd with done | ⟨odd, same⟩
    · exact done
    · by_cases h : v%4 = 1
      · have hv : 4*(v/4)+1 = v := by omega
        have hw : 4*(w/4)+1 = w := by omega
        exact (h₁ (v/4) (w/4) (by simpa only [hv,hw] using hd)).elim
      · have hv : 4*(v/4)+3 = v := by omega
        have hw : 4*(w/4)+3 = w := by omega
        exact (h₃ (v/4) (w/4) (by simpa only [hv,hw] using hd)).elim

end OMA.R_oeis_a307792_R1_H1_R2
