import FormalConjectures.ErdosProblems.«470»

/-!
# Rough-Cofactor Excess Localization for Erdős Problem 470, Part (i)

For any coprime factorization `n = u * v` with positive divisor-sum excess
`E = (∑ d ∈ n.divisors, d) - 2 * n`, complementation inside `n.properDivisors` shows that `n`
is pseudoperfect if and only if `E` is realized as the sum of a subset `T ⊆ n.properDivisors`.
Every element `d ∈ T` satisfies `d ≤ E`. Whenever every prime divisor of the cofactor `v`
exceeds `E`, `H1` localizes every such divisor `d` to `u.divisors`, reducing non-pseudoperfectness
of `u * v` purely to subset sums of `u.divisors`.

This gives an exact (`↔`) characterization unifying single-prime, two-prime
(Benkoski-Erdős-Melfi), and multi-prime rough-cofactor searches for odd weird numbers.
-/

namespace OMA.R_Erdos470_erdos_470_parts_i_R4

/-- Rough-cofactor divisor localization: if `u` and `v` are coprime and every prime factor
of `v` exceeds `B`, then every divisor `d ≤ B` of `u * v` divides `u`. -/
def H1 : Prop :=
  ∀ u v B d : ℕ, 0 < u → 0 < v → u.Coprime v →
    (∀ p : ℕ, p.Prime → p ∣ v → B < p) →
    d ∣ u * v → d ≤ B → d ∣ u

/-- Existence of an odd coprime split `u * v` with abundancy excess `E > 0` below every prime
factor of `v` such that `E` is not a subset sum of `u.divisors` avoiding `u * v`. -/
def H2 : Prop :=
  ∃ u v E : ℕ, Odd (u * v) ∧ 0 < u ∧ 0 < v ∧ u.Coprime v ∧ 0 < E ∧
    2 * (u * v) + E = ∑ d ∈ (u * v).divisors, d ∧
    (∀ p : ℕ, p.Prime → p ∣ v → E < p) ∧
    ∀ T ⊆ u.divisors, u * v ∉ T → ∑ d ∈ T, d ≠ E

theorem main : H1 → H2 → type_of% @Erdos470.erdos_470.parts.i := by
  rintro hloc ⟨u, v, E, hodd, hu, hv, hcop, hE, hsum, hrough, havoid⟩
  let n := u * v
  have hn : 0 < n := Nat.mul_pos hu hv
  have hab : n.Abundant := by
    rw [Nat.abundant_iff_sum_divisors]
    change 2 * n + E = ∑ d ∈ n.divisors, d at hsum
    omega
  refine ⟨n, ⟨hab, ?_⟩, hodd⟩
  rintro ⟨_, S, hS, hSsum⟩
  let T := n.properDivisors \ S
  have hcomp : (∑ d ∈ T, d) + (∑ d ∈ S, d) = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hS
  have hdiv_split : (∑ d ∈ n.properDivisors, d) + n = ∑ d ∈ n.divisors, d :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self.symm
  have hTsum : ∑ d ∈ T, d = E := by
    change 2 * n + E = ∑ d ∈ n.divisors, d at hsum
    omega
  have hTsub : T ⊆ u.divisors := by
    intro d hd
    have hd_prop : d ∈ n.properDivisors := (Finset.sdiff_subset : T ⊆ n.properDivisors) hd
    rw [Nat.mem_properDivisors] at hd_prop
    have hd_le : d ≤ E := by
      rw [← hTsum]
      exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
    exact Nat.mem_divisors.mpr ⟨hloc u v E d hu hv hcop hrough hd_prop.1 hd_le, hu.ne'⟩
  have hn_not_T : n ∉ T := by
    intro hnT
    have hn_prop : n ∈ n.properDivisors := (Finset.sdiff_subset : T ⊆ n.properDivisors) hnT
    rw [Nat.mem_properDivisors] at hn_prop
    exact lt_irrefl n hn_prop.2
  exact havoid T hTsub hn_not_T hTsum

/-- Completeness: every odd weird number satisfies `H2` (via `u = n`, `v = 1`). -/
theorem completeness : (∃ n : ℕ, n.Weird ∧ Odd n) → H2 := by
  rintro ⟨n, ⟨hab, hnpp⟩, hodd⟩
  have hn : 0 < n := hab.pos
  rw [Nat.abundant_iff_sum_divisors] at hab
  refine ⟨n, 1, (∑ d ∈ n.divisors, d) - 2 * n, by simpa using hodd, hn, Nat.one_pos,
    Nat.coprime_one_right n, by omega, ?_, ?_, ?_⟩
  · simp only [mul_one]
    omega
  · intro p hp hp1
    exact absurd (Nat.dvd_one.mp hp1) hp.ne_one
  · intro T hT hn_not_T hTsum
    apply hnpp
    have hTprop : T ⊆ n.properDivisors := by
      intro d hd
      have hd_div := Nat.mem_divisors.mp (hT hd)
      have hne : d ≠ n := by
        rintro rfl
        exact hn_not_T (by simpa using hd)
      exact Nat.mem_properDivisors.mpr ⟨hd_div.1, lt_of_le_of_ne (Nat.le_of_dvd hn hd_div.1) hne⟩
    refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
    have hcomp : (∑ d ∈ n.properDivisors \ T, d) + (∑ d ∈ T, d) = ∑ d ∈ n.properDivisors, d :=
      Finset.sum_sdiff hTprop
    have hdiv_split : (∑ d ∈ n.properDivisors, d) + n = ∑ d ∈ n.divisors, d :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self.symm
    omega

end OMA.R_Erdos470_erdos_470_parts_i_R4
