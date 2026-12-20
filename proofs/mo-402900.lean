import OMAStatements.S_mo_402900
import Mathlib

-- Credit: @Oceanswave

/-!
Proof that if `m ≥ 7` and `m + s` is prime for each offset `s` in
`{1, 31, 33, 39, 63, 91, 159, 169, 219, 235}`, then `m % 2 = 0`, `m % 3 = 1`, `m % 5 = 3`,
and `m % 7 = 1` (`mo-402900`).

For each prime `p ∈ {2, 3, 5, 7}` and offset `s`, we have `p < m + s`, so primality of `m + s`
forces `(m + s) % p ≠ 0`, ruling out `-s mod p`. The offsets exclude all residues mod `p` except
the unique stated residue.
-/

private lemma mod_ne_zero_of_prime {m s p : ℕ} (hp : Nat.Prime (m + s))
    (hp1 : 1 < p) (hplt : p < m + s) : (m + s) % p ≠ 0 := by
  intro hmod
  rcases hp.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_402900.main := by
  intro m hm hprime
  have h1 : Nat.Prime (m + 1) := hprime 1 (by simp [OMA.S_mo_402900.offsets])
  have h31 : Nat.Prime (m + 31) := hprime 31 (by simp [OMA.S_mo_402900.offsets])
  have h33 : Nat.Prime (m + 33) := hprime 33 (by simp [OMA.S_mo_402900.offsets])
  have h39 : Nat.Prime (m + 39) := hprime 39 (by simp [OMA.S_mo_402900.offsets])
  have h63 : Nat.Prime (m + 63) := hprime 63 (by simp [OMA.S_mo_402900.offsets])
  have h219 : Nat.Prime (m + 219) := hprime 219 (by simp [OMA.S_mo_402900.offsets])
  have h235 : Nat.Prime (m + 235) := hprime 235 (by simp [OMA.S_mo_402900.offsets])
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mod_ne_zero_of_prime h1 (p := 2) (by omega) (by omega)
    omega
  · have := mod_ne_zero_of_prime h1 (p := 3) (by omega) (by omega)
    have := mod_ne_zero_of_prime h33 (p := 3) (by omega) (by omega)
    omega
  · have := mod_ne_zero_of_prime h1 (p := 5) (by omega) (by omega)
    have := mod_ne_zero_of_prime h33 (p := 5) (by omega) (by omega)
    have := mod_ne_zero_of_prime h39 (p := 5) (by omega) (by omega)
    have := mod_ne_zero_of_prime h235 (p := 5) (by omega) (by omega)
    omega
  · have := mod_ne_zero_of_prime h1 (p := 7) (by omega) (by omega)
    have := mod_ne_zero_of_prime h31 (p := 7) (by omega) (by omega)
    have := mod_ne_zero_of_prime h33 (p := 7) (by omega) (by omega)
    have := mod_ne_zero_of_prime h39 (p := 7) (by omega) (by omega)
    have := mod_ne_zero_of_prime h63 (p := 7) (by omega) (by omega)
    have := mod_ne_zero_of_prime h219 (p := 7) (by omega) (by omega)
    omega
