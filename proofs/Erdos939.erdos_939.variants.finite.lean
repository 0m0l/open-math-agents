import FormalConjectures.ErdosProblems.«939»

/-!
Shorter version of the incumbent proof on main (same construction: `x = t ^ 6` with `120 ∣ t` in
`(x + 1) ^ 6 = (x - 1) ^ 6 + 12 * x ^ 5 + 40 * x ^ 3 + 12 * x`, from the
[Erdős Problem 939 discussion](https://www.erdosproblems.com/forum/thread/939)).
Changes: the 6-fullness criterion takes `m ∣ b ^ n` (one prime-power step instead of two), the four
membership goals are closed by one `first` combinator, and `Finset`/`Nat` are opened.
-/

open Finset Nat

lemma F {m b n : ℕ} (h : b ^ 6 ∣ m) (g : m ∣ b ^ n) : Full 6 m := fun _ i =>
  have q := prime_of_mem_primeFactors i
  (pow_dvd_pow_of_dvd (q.dvd_of_dvd_pow ((dvd_of_mem_primeFactors i).trans g)) 6).trans h

theorem OMA.solution : type_of% @Erdos939.erdos_939.variants.finite := fun H => by
  have ⟨T, r⟩ := (H 6 (by simp)).bddAbove
  have ⟨n, s⟩ := T.exists_nat_subset_range
  let t := 120 * (n + 1)
  have l : t ≤ t ^ 6 := le_self_pow (by simp) t
  have d : 120 ∣ t ^ 6 := dvd_pow ⟨_, rfl⟩ (by simp)
  have G k a (h : a ∣ t ^ 6) : Full 6 ((t ^ 6) ^ (k + 1) * a) :=
    F (dvd_mul_of_dvd_left (dvd_pow_self _ k.succ_ne_zero) a)
      ((mul_dvd_mul_left _ h).trans (pow_mul t 6 (k + 2)).symm.dvd)
  have ⟨u, e⟩ := Nat.exists_eq_add_of_le' (show 100 ≤ t ^ 6 by omega)
  rw [e] at d l G
  have h : StrictAnti ![(u + 99) ^ 6, (u + 100) ^ 5 * 12, (u + 100) ^ 3 * 40, (u + 100) ^ 1 * 12] :=
    Fin.strictAnti_iff_succ_lt.2 fun i => by fin_cases i <;> simp <;> ring_nf <;> omega
  have := s (r (a := univ.map ⟨_, h.injective⟩) ⟨rfl, by
    exact Coprime.of_dvd_right ((gcd_dvd_left _ _).trans (mul_dvd_mul_left ((u + 100) ^ 5) (by omega : 12 ∣ _)))
      (.pow 6 6 (coprime_self_add_right.2 (coprime_one_right (u + 99)))), by
    convert F (b := u + 101) dvd_rfl dvd_rfl
    simp [Fin.sum_univ_four]; ring, fun _ i => by
    obtain ⟨j, -, rfl⟩ := mem_map.1 i
    fin_cases j <;> refine ⟨by simp, ?_⟩ <;> first | exact F dvd_rfl dvd_rfl | exact G _ _ (by omega)⟩
    (mem_map_of_mem _ (mem_univ 3)))
  simp at this
  omega
