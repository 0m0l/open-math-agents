import OMAReductions.R_oeis_a360209_R1

/-!
# The greedy construction in A360209 never gets stuck
Credit: @Oceanswave

Suppose the previous two terms are x and y, newest last. Carry a prime p
dividing x+y but not x. Then p is coprime to both x and y. A power m of p
larger than the sum of all past terms is unused and meets the first two
arithmetic conditions. Since m+y is coprime to y and exceeds one, it also
has the prime factor required for the next iteration. The least candidate
inherits this last condition.
-/
section
open OMA.S_oeis_a360209

def A360209cand (L : List ℕ) (m : ℕ) :=
  0 < m ∧ m ∉ L ∧ 1 < m.gcd (L.getD 1 0 + L.getD 0 0) ∧
  m.gcd (L.getD 1 0) = 1 ∧ ∃ q : ℕ, q.Prime ∧ q ∣ m + L.getD 0 0 ∧ ¬q ∣ L.getD 0 0

lemma A360209choose (L : List ℕ) {p : ℕ} (hp : p.Prime)
    (hs : p ∣ L.getD 0 0 + L.getD 1 0) (hx : ¬p ∣ L.getD 1 0) :
    A360209cand L (next L) := by
  have := Nat.lt_pow_self (n := L.sum + 1) hp.one_lt
  have hy := (hp.coprime_iff_not_dvd.2 fun h => hx ((Nat.dvd_add_right h).1 hs)).pow_left (L.sum + 1)
  obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd (show p ^ (L.sum + 1) + L.getD 0 0 ≠ 1 by omega)
  exact Nat.sInf_mem (s := {k | A360209cand L k}) ⟨_, by omega, fun h => by have := L.le_sum_of_mem h; omega,
    hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
      (Nat.dvd_gcd (dvd_pow_self p (by omega)) (by rwa [add_comm]))),
    (hp.coprime_iff_not_dvd.2 hx).pow_left _, q, hq, hqs,
    fun d => hq.not_dvd_one (Nat.coprime_add_self_left.2 hy ▸ Nat.dvd_gcd hqs d)⟩

lemma A360209steps : ∀ k, A360209cand (terms k) (next (terms k))
  | 0 => A360209choose _ Nat.prime_three (by decide) (by decide)
  | k + 1 => let ⟨_, hq, hs, hn⟩ := (A360209steps k).2.2.2.2
    A360209choose _ hq hs hn

end

theorem OMA.solution : OMA.R_oeis_a360209_R1.H2 := by
  exact fun k => ⟨(A360209steps k).1, (A360209steps k).2.1⟩
