import OMAStatements.S_oeis_a218981
import Mathlib

namespace H

theorem a {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  ring

theorem b {c p : ℕ} (hp : p.Prime) (hc : 0 < c) (hcp : c < p) :
    ArithmeticFunction.sigma 1 (c * p) = ArithmeticFunction.sigma 1 c * (p + 1) := by
  have h : Nat.Coprime c p :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
      have := Nat.le_of_dvd hc h
      omega))
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, a hp]

theorem c {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    ArithmeticFunction.sigma 1 (5 * p) = ArithmeticFunction.sigma 1 p + ArithmeticFunction.sigma 1 p
      + ArithmeticFunction.sigma 1 p + ArithmeticFunction.sigma 1 (2 * p) := by
  rw [b hp (by norm_num) h5, b hp (by norm_num) (by omega),
    a hp]
  have a : ArithmeticFunction.sigma 1 5 = 6 := by decide
  have b : ArithmeticFunction.sigma 1 2 = 3 := by decide
  rw [a, b]
  ring

theorem d {p : ℕ} (hp : p.Prime) (h5 : 5 < p) : OMA.S_oeis_a218981.IsTerm (5 * p) := by
  have h : 0 < p := hp.pos
  refine ⟨p, p, p, 2 * p, h, h, h, by omega, by ring, ?_⟩
  exact c hp h5

end H

theorem OMA.solution : type_of% @OMA.S_oeis_a218981.main := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 6)
  have h : 5 * p ∈ {n : ℕ | OMA.S_oeis_a218981.IsTerm n} :=
    H.d hp (by omega)
  have := hN h
  omega

