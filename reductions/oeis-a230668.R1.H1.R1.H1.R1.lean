import OMAReductions.R_oeis_a230668_R1_H1_R1

namespace OMA.R_oeis_a230668_R1_H1_R1_H1_R1

open OMA.S_oeis_a230668

-- A composite divisor of a Fermat probable prime inherits the
-- base-two congruence. Reduce the exponent by a verified period at
-- the divisor to make this a condition on residue classes.
private theorem period_condition {n p o : ℕ} (hg : Good n) (hp : 1 < p)
    (hpn : p < n) (hd : p ∣ n) (hperiod : 2 ^ o ≡ 1 [MOD p]) :
    2 ^ ((n - 1) % o) % p = 1 := by
  rcases hg with hprime | ⟨hn, hfermat⟩
  · rcases (Nat.dvd_prime hprime).mp hd with h | h <;> omega
  have hmod : 2 ^ (n - 1) ≡ 1 [MOD n] := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hn] using hfermat
  have hreduce : 2 ^ (n - 1) ≡ 2 ^ ((n - 1) % o) [MOD p] := calc
    2 ^ (n - 1) = 2 ^ ((n - 1) % o + o * ((n - 1) / o)) :=
      congrArg (fun e : ℕ => 2 ^ e) (Nat.mod_add_div (n - 1) o).symm
    _ = 2 ^ ((n - 1) % o) * (2 ^ o) ^ ((n - 1) / o) := by rw [pow_add, pow_mul]
    _ ≡ 2 ^ ((n - 1) % o) * 1 ^ ((n - 1) / o) [MOD p] :=
      (Nat.ModEq.refl _).mul (hperiod.pow _)
    _ = 2 ^ ((n - 1) % o) := by simp
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hp] using hreduce.symm.trans (hmod.of_dvd hd)

-- In this class the second and fifth terms are divisible by three.
def H1 : Prop :=
  ∀ m : ℕ, 43 ≤ m → m % 20 = 3 → m % 3 = 1 →
    (∀ i < 5, ∀ po ∈ ([(7, 3), (11, 10), (13, 12), (17, 8),
        (19, 18), (23, 11), (25, 20), (31, 5)] : List (ℕ × ℕ)),
      po.1 ∣ m + 2 * i → 2 ^ ((m + 2 * i - 1) % po.2) % po.1 = 1) →
    ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

-- In the other classes the second and fifth terms are coprime to three.
def H2 : Prop :=
  ∀ m : ℕ, 43 ≤ m → m % 20 = 3 → m % 3 ≠ 1 →
    (∀ i < 5, ∀ po ∈ ([(7, 3), (11, 10), (13, 12), (17, 8),
        (19, 18), (23, 11), (25, 20), (31, 5)] : List (ℕ × ℕ)),
      po.1 ∣ m + 2 * i → 2 ^ ((m + 2 * i - 1) % po.2) % po.1 = 1) →
    ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

theorem main : H1 → H2 → OMA.R_oeis_a230668_R1_H1_R1.H1 := by
  intro h1 h2 m hm hres hg hall
  by_cases hbig : 43 ≤ m
  · have hs (i : ℕ) (hi : i < 5)
        (po : ℕ × ℕ) (hpo : po ∈ [(7, 3), (11, 10), (13, 12), (17, 8),
          (19, 18), (23, 11), (25, 20), (31, 5)])
        (hd : po.1 ∣ m + 2 * i) :
        2 ^ ((m + 2 * i - 1) % po.2) % po.1 = 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpo
      rcases hpo with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact period_condition (hall i hi) (by decide) (by omega) hd (by decide)
    by_cases hres3 : m % 3 = 1
    · exact h1 m hbig hres hres3 hs hall
    · exact h2 m hbig hres hres3 hs hall
  · have he : m = 23 := by omega
    subst m
    have hsmall : ¬ Good 25 := by
      unfold Good
      decide
    exact hsmall hg

end OMA.R_oeis_a230668_R1_H1_R1_H1_R1

