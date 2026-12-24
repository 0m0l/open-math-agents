import OMAStatements.S_oeis_a370047
import Mathlib

-- Reduction oeis-a370047.R1 of A370047: a(1) = 1; a(2) = 2; for n > 2, a(n) is smallest unused number such that a(n) shares a factor with a(n-1) and sopfr(a(n)) shares a
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving both of them closes the problem.

/-!
`main` proves everything except surjectivity:
* the greedy step is always defined: if the newest term `p` is at least 2, then `p ^ (l.sum + 1)`
  is an admissible candidate, because `sopfr (p ^ j) = j * sopfr p` and `sopfr p ≥ 2`
  (`adm_nonempty`). So `next` picks a number not used before that shares a factor with `p`, hence
  is at least 2 again (`next_spec`, `inv`);
* `terms (k + 1)` reversed is `terms k` reversed with one more entry, so `a n` can be read off any
  later list (`a_eq`). Every term is positive and, the lists having no repetitions, `a` is
  injective on `n ≥ 1` (`a_pos`, `a_inj`).
Surjectivity is split at 20. `H1`: every `m ≤ 20` occurs; numerically all of them occur among
the first 307 terms, the largest of which is 948. `H2`: every `m > 20` occurs, the open part.
-/

namespace OMA.R_oeis_a370047_R1

open OMA.S_oeis_a370047

/-- The finite range of the permutation claim: every `m` in `[1, 20]` occurs. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 20 → ∃ n : ℕ, a n = m

/-- The open tail of the permutation claim: every `m > 20` occurs. -/
def H2 : Prop := ∀ m : ℕ, 20 < m → ∃ n : ℕ, a n = m

theorem sopfr_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : sopfr (x * y) = sopfr x + sopfr y := by
  unfold sopfr
  rw [(Nat.perm_primeFactorsList_mul hx hy).sum_eq, List.sum_append]

theorem sopfr_pow (p : ℕ) (hp : p ≠ 0) : ∀ j : ℕ, sopfr (p ^ j) = j * sopfr p
  | 0 => by simp [sopfr]
  | j + 1 => by
    rw [pow_succ, sopfr_mul (pow_ne_zero _ hp) hp, sopfr_pow p hp j]
    ring

theorem two_le_sopfr {p : ℕ} (hp : 2 ≤ p) : 2 ≤ sopfr p := by
  unfold sopfr
  have hprime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmem : p.minFac ∈ p.primeFactorsList :=
    Nat.mem_primeFactorsList'.mpr ⟨hprime, Nat.minFac_dvd p, by omega⟩
  have h1 := List.le_sum_of_mem hmem
  have h2 := hprime.two_le
  omega

/-- For a list whose newest entry is at least 2, the candidate set of `next` is nonempty. -/
theorem adm_nonempty (l : List ℕ) (hp : 2 ≤ l.getD 0 0) :
    {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.getD 0 0) ∧
      1 < Nat.gcd (sopfr k) (sopfr (l.getD 0 0))}.Nonempty := by
  set p := l.getD 0 0 with hpdef
  set j := l.sum + 1 with hjdef
  have hpj : j < p ^ j :=
    lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp j)
  refine ⟨p ^ j, by positivity, ?_, ?_, ?_⟩
  · intro hmem
    have := List.le_sum_of_mem hmem
    omega
  · rw [Nat.gcd_eq_right (dvd_pow_self p (by omega))]
    omega
  · rw [sopfr_pow p (by omega) j, Nat.gcd_eq_right (Dvd.intro_left _ rfl)]
    have := two_le_sopfr hp
    omega

theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

theorem next_spec {l : List ℕ} (hp : 2 ≤ l.getD 0 0) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (l.getD 0 0) ∧
      1 < Nat.gcd (sopfr (next l)) (sopfr (l.getD 0 0)) := by
  unfold next
  exact Nat.sInf_mem (adm_nonempty l hp)

/-- The invariant: no repetitions, positive entries, newest entry at least 2, `k + 2` entries. -/
theorem inv (k : ℕ) : (terms k).Nodup ∧ (∀ z ∈ terms k, 0 < z) ∧ 2 ≤ (terms k).getD 0 0 ∧
    (terms k).length = k + 2 := by
  induction k with
  | zero => exact ⟨by decide, by decide, by decide, rfl⟩
  | succ k ih =>
    obtain ⟨hnd, hpos, hhead, hlen⟩ := ih
    obtain ⟨h1, h2, h3, -⟩ := next_spec hhead
    rw [terms_succ]
    refine ⟨List.nodup_cons.mpr ⟨h2, hnd⟩, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h1
      · exact hpos z hz
    · have := Nat.gcd_le_left ((terms k).getD 0 0) h1
      simp only [List.getD_cons_zero]
      omega
    · simp [hlen]

theorem rev_prefix (k d : ℕ) : ∃ s, (terms (k + d)).reverse = (terms k).reverse ++ s := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s ++ [next (terms (k + d))], ?_⟩
    rw [← Nat.add_assoc, terms_succ, List.reverse_cons, hs, List.append_assoc]

theorem len_lt {n N : ℕ} (h1 : 1 ≤ n) (h : n ≤ N) : n - 1 < (terms N).reverse.length := by
  rw [List.length_reverse, (inv N).2.2.2]
  omega

theorem a_eq {n N : ℕ} (h1 : 1 ≤ n) (h : n ≤ N) : a n = (terms N).reverse.getD (n - 1) 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨s, hs⟩ := rev_prefix n d
  unfold a
  rw [if_neg (by omega), hs, List.getD_append _ _ _ _ (len_lt h1 le_rfl)]

theorem a_pos {n : ℕ} (h1 : 1 ≤ n) : 0 < a n := by
  rw [a_eq h1 le_rfl, List.getD_eq_getElem _ _ (len_lt h1 le_rfl)]
  exact (inv n).2.1 _ (List.mem_reverse.mp (List.getElem_mem _))

theorem a_inj {n n' : ℕ} (h1 : 1 ≤ n) (h1' : 1 ≤ n') (he : a n = a n') : n = n' := by
  rw [a_eq h1 (le_max_left n n'), a_eq h1' (le_max_right n n'),
    List.getD_eq_getElem _ _ (len_lt h1 (le_max_left n n')),
    List.getD_eq_getElem _ _ (len_lt h1' (le_max_right n n'))] at he
  have hnd : (terms (max n n')).reverse.Nodup := List.nodup_reverse.mpr (inv _).1
  have := (List.Nodup.getElem_inj_iff hnd).mp he
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370047.main := by
  intro h1 h2
  refine ⟨fun n hn => a_pos hn, fun n hn n' hn' he => a_inj hn hn' he, ?_⟩
  intro m hm
  have hm' : 1 ≤ m := hm
  obtain ⟨n, hn⟩ : ∃ n, a n = m := by
    rcases Nat.lt_or_ge 20 m with h | h
    · exact h2 m h
    · exact h1 m hm' h
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [a] at hn
      omega
    · exact h
  exact ⟨n, hn1, hn⟩

end OMA.R_oeis_a370047_R1
