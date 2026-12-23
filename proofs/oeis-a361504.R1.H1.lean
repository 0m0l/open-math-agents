import OMAReductions.R_oeis_a361504_R1
import Mathlib

-- Step oeis-a361504.R1.H1: hypothesis H1 of reduction oeis-a361504.R1

/-!
A359804 is positive and injective. By induction the list `terms k` has length `k + 2`, has
no duplicates and only positive entries: the two newest terms are positive, so a prime above
their product does not divide it and `leastNonDivPrime` is a prime `q`; then `q * (sum + 1)` is
a positive multiple of `q` not in the list, so the `sInf` defining `next` is attained, positive
and new. Reversed, `terms (k + 1)` extends `terms k`, so `A359804 i` and `A359804 j` are the
entries at positions `i - 1` and `j - 1` of one duplicate-free list.
-/

namespace O10A361504
open OMA.S_oeis_a361504

lemma len (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma next_spec (l : List ℕ) (h2 : 2 ≤ l.length) (hpos : ∀ x ∈ l, 0 < x) :
    0 < next l ∧ next l ∉ l := by
  have hx0 : 0 < l.getD 0 0 := hpos _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  have hx1 : 0 < l.getD 1 0 := hpos _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  set x := l.getD 1 0 * l.getD 0 0 with hx
  have hxpos : 0 < x := Nat.mul_pos hx1 hx0
  obtain ⟨p, hpx, hp⟩ := Nat.exists_infinite_primes (x + 1)
  have hpS : p ∈ {p : ℕ | p.Prime ∧ ¬ p ∣ x} :=
    ⟨hp, fun h => by have := Nat.le_of_dvd hxpos h; omega⟩
  have hq : (leastNonDivPrime x).Prime := (Nat.sInf_mem ⟨p, hpS⟩).1
  set q := leastNonDivPrime x with hqdef
  have hq0 : 0 < q := hq.pos
  set M := l.sum + 1 with hM
  have hmS : q * M ∈ {m : ℕ | 0 < m ∧ leastNonDivPrime (l.getD 1 0 * l.getD 0 0) ∣ m ∧ m ∉ l} := by
    refine ⟨Nat.mul_pos hq0 (by omega), Dvd.intro M rfl, fun hm => ?_⟩
    have h1 := List.le_sum_of_mem hm
    have h2 : M ≤ q * M := Nat.le_mul_of_pos_left M hq0
    omega
  have hmem := Nat.sInf_mem ⟨q * M, hmS⟩
  exact ⟨hmem.1, hmem.2.2⟩

theorem inv (k : ℕ) : (terms k).Nodup ∧ ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    obtain ⟨hnd, hpos⟩ := ih
    have hs := next_spec (terms k) (by rw [len]; omega) hpos
    simp only [terms, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨hs.2, hnd⟩, hs.1, hpos⟩

lemma rev_ext (k i : ℕ) (hi : i < k + 2) :
    (terms (k + 1)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  simp only [terms, List.reverse_cons]
  rw [List.getD_append _ _ _ _ (by rw [List.length_reverse, len]; exact hi)]

lemma rev_stable (k : ℕ) : ∀ m, k ≤ m → ∀ i, i < k + 2 →
    (terms m).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro i _; rfl
  | succ m hkm ih =>
    intro i hi
    rw [rev_ext m i (by omega), ih i hi]

end O10A361504

theorem OMA.solution : OMA.R_oeis_a361504_R1.H1 := by
  unfold OMA.R_oeis_a361504_R1.H1
  have hA : ∀ n, 1 ≤ n → ∀ m, n ≤ m → OMA.S_oeis_a361504.A359804 n =
      (OMA.S_oeis_a361504.terms m).reverse.getD (n - 1) 0 := by
    intro n hn m hm
    unfold OMA.S_oeis_a361504.A359804
    rw [if_neg (by omega), O10A361504.rev_stable n m hm (n - 1) (by omega)]
  have hget : ∀ m i (hi : i < m + 2), (OMA.S_oeis_a361504.terms m).reverse.getD i 0 =
      (OMA.S_oeis_a361504.terms m).reverse[i]'(by rw [List.length_reverse, O10A361504.len]; exact hi) := by
    intro m i hi
    rw [List.getD_eq_getElem]
  refine ⟨fun k hk => ?_, fun i j hi hj hij => ?_⟩
  · rw [hA k hk k le_rfl, hget k (k - 1) (by omega)]
    exact (O10A361504.inv k).2 _ (List.mem_reverse.mp (List.getElem_mem _))
  · rw [hA i hi (max i j) (le_max_left _ _), hA j hj (max i j) (le_max_right _ _),
      hget _ _ (by omega), hget _ _ (by omega)] at hij
    have hnd := (O10A361504.inv (max i j)).1
    rw [← List.nodup_reverse] at hnd
    have := (List.Nodup.getElem_inj_iff hnd).mp hij
    omega
