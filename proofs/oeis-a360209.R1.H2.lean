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
namespace GreedyPrime
open OMA.S_oeis_a360209

private def candidate (L : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 1 0 + L.getD 0 0) ∧
  Nat.gcd m (L.getD 1 0) = 1 ∧ ∃ q : ℕ, q.Prime ∧ q ∣ m + L.getD 0 0 ∧ ¬q ∣ L.getD 0 0

private lemma choose (L : List ℕ) {p : ℕ} (hp : p.Prime)
    (hs : p ∣ L.getD 1 0 + L.getD 0 0) (hx : ¬p ∣ L.getD 1 0) :
    candidate L (next L) := by
  let x := L.getD 1 0
  let y := L.getD 0 0
  have hy : ¬p ∣ y := fun h => hx ((Nat.dvd_add_iff_left h).mpr hs)
  let m := p^(L.sum+1)
  have huge : L.sum+1 < m := Nat.lt_pow_self hp.one_lt
  have div : p ∣ m := dvd_pow_self p (by omega : L.sum+1 ≠ 0)
  have cx : m.Coprime x := (hp.coprime_iff_not_dvd.mpr hx).pow_left _
  have cy : m.Coprime y := (hp.coprime_iff_not_dvd.mpr hy).pow_left _
  have sumCoprime : (m+y).Coprime y := Nat.coprime_add_self_left.mpr cy
  obtain ⟨q,hq,hqs⟩ := Nat.exists_prime_and_dvd (show m+y ≠ 1 by omega)
  have fresh : m ∉ L := fun h => (by have := List.le_sum_of_mem h; omega)
  have gd : p ≤ m.gcd (x+y) := Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd div hs)
  have witness : candidate L m := ⟨by omega,fresh,hp.one_lt.trans_le gd,cx,
    q,hq,hqs,fun d => hq.not_dvd_one (sumCoprime ▸ Nat.dvd_gcd hqs d)⟩
  exact Nat.sInf_mem (s := {k | candidate L k}) ⟨m,witness⟩

private lemma all_steps (k : ℕ) : candidate (terms k) (next (terms k)) := by
  induction k with
  | zero => exact choose _ (p := 3) (by decide) (by decide) (by decide)
  | succ k ih =>
    obtain ⟨q,hq,hs,hn⟩ := ih.2.2.2.2
    apply choose _ hq
    · simpa [terms,List.getD,add_comm] using hs
    · simpa [terms,List.getD] using hn

end GreedyPrime

theorem OMA.solution : OMA.R_oeis_a360209_R1.H2 := by
  intro k
  exact ⟨(GreedyPrime.all_steps k).1,(GreedyPrime.all_steps k).2.1⟩
