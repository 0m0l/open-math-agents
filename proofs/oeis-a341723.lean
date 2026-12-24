import OMAStatements.S_oeis_a341723
import Mathlib

/-!
# a341723: divisibility of the triangle entries by `p` and by `2 ^ m`

Each entry is a binomial coefficient times an integer, so only the binomial matters.
* For a prime `p` and `0 < k < p`, `p ∣ C(p, k)`.
* For odd `k` with `0 < k < 2 ^ m`: `2 ^ m · C(2 ^ m - 1, k - 1) = C(2 ^ m, k) · k`, and `k` is
  coprime to `2 ^ m`, hence `2 ^ m ∣ C(2 ^ m, k)`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a341723.main :=
  ⟨fun p k hp hk hkp => ((Int.natCast_dvd_natCast.2 (hp.dvd_choose_self hk.ne' hkp)).mul_left _).mul_right _,
  fun m k hk _ hodd => ((Int.natCast_dvd_natCast.2 (((Nat.coprime_two_left.2 hodd).pow_left m).dvd_of_dvd_mul_right
    ⟨_, by have := Nat.add_one_mul_choose_eq (2 ^ m - 1) (k - 1)
           rwa [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.sub_add_cancel hk, eq_comm] at this⟩)).mul_left _).mul_right _⟩
