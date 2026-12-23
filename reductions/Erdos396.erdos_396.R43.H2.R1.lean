import OMAReductions.R_Erdos396_erdos_396_R43

namespace OMA.R_Erdos396_erdos_396_R43_H2_R1

open Finset

open scoped Classical in
/-- For a fixed finite set of small primes the exceptional set has density zero.
One can truncate the valuations of the k+1 factors and count digit blocks. -/
def H1 : Prop :=
  ∀ k D : ℕ, ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    D * #{n ∈ Ioc k N | ∃ p : ℕ, p.Prime ∧ p ≤ k + 1 ∧ ¬ ((n.descFactorial (k + 1)).factorization p ≤ #{j ∈ Ico 1 (Nat.log p (2 * n) + 1) | p ^ j ≤ 2 * (n % p ^ j)})} ≤ N

open scoped Classical in
/-- Positive upper density for the large-prime tests alone. Each such prime
can divide at most one member of the block of consecutive integers. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    N < D * #{n ∈ Ioc k N | ∀ p : ℕ, p.Prime → k + 1 < p → ((n.descFactorial (k + 1)).factorization p ≤ #{j ∈ Ico 1 (Nat.log p (2 * n) + 1) | p ^ j ≤ 2 * (n % p ^ j)})}

lemma small (n p L : ℕ)
    (h : ∀ m : ℕ, m < L → 2 * ((n / p ^ m) % p) < p) :
    2 * (n % p ^ L) < p ^ L := by
  induction L with
  | zero => simp [Nat.mod_one]
  | succ L ih =>
    have a := ih fun m hm => h m (by omega)
    have b := Nat.mul_le_mul_left (p ^ L) (h L (by omega))
    rw [pow_succ, Nat.mod_mul]
    nlinarith

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R43.H2 := by
  classical
  let carries (n p : ℕ) : ℕ :=
    #{j ∈ Ico 1 (Nat.log p (2 * n) + 1) | p ^ j ≤ 2 * (n % p ^ j)}
  let enough (k n p : ℕ) : Prop :=
    (n.descFactorial (k + 1)).factorization p ≤ carries n p
  intro hs hl k
  obtain ⟨D, hd⟩ := hl k
  obtain ⟨B, hb⟩ := hs k D
  obtain ⟨N, hn, hlarge⟩ := hd B
  have hsmall := hb N hn
  let A := (Ioc k N).filter fun n => ∀ p : ℕ, p.Prime → k + 1 < p → enough k n p
  let E := (Ioc k N).filter fun n => ∃ p : ℕ, p.Prime ∧ p ≤ k + 1 ∧ ¬ enough k n p
  have hns : ¬ A ⊆ E := fun he =>
    (not_lt_of_ge ((Nat.mul_le_mul_left D (card_le_card he)).trans hsmall)) hlarge
  obtain ⟨n, ha, he⟩ := Set.not_subset.mp (show ¬ (↑A : Set ℕ) ⊆ ↑E from hns)
  obtain ⟨hi, hg⟩ := mem_filter.mp (show n ∈ A from ha)
  have hk := (mem_Ioc.mp hi).1
  have hall : ∀ p : ℕ, p.Prime → enough k n p := by
    intro p hp
    rcases le_or_gt p (k + 1) with h | h
    · by_contra hf
      exact he (show n ∈ E from mem_filter.mpr ⟨hi, p, hp, h, hf⟩)
    · exact hg p hp h
  have hpos := (Nat.descFactorial_pos.mpr (show k + 1 ≤ n from hk)).ne'
  refine ⟨n, hk, ?_, ?_⟩
  · intro p L hp hdvd h
    have hv := hp.factorization_pos_of_dvd hpos hdvd
    have hc : carries n p ≤ Nat.log p (2 * n) - L := by
      unfold carries
      calc
        _ ≤ #(Ico (L + 1) (Nat.log p (2 * n) + 1)) := by
          apply card_le_card
          intro j hj
          obtain ⟨hj, hj'⟩ := mem_filter.mp hj
          refine mem_Ico.mpr ⟨?_, (mem_Ico.mp hj).2⟩
          by_contra! hle
          exact (not_lt_of_ge hj') (small n p j fun m hm => h m (by omega))
        _ = _ := by simp
    have hu := (show (n.descFactorial (k + 1)).factorization p ≤ carries n p
      from hall p hp).trans hc
    exact Nat.pow_le_of_le_log (by omega : 2 * n ≠ 0) (by omega)
  · apply (Nat.factorization_le_iff_dvd hpos (Nat.centralBinom_pos n).ne').mp
    intro p
    by_cases hp : p.Prime
    · have hc : n.centralBinom.factorization p = carries n p := by
        rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
          Nat.factorization_choose' hp (Nat.lt_succ_self _)]
        simp only [carries, two_mul]
      rw [hc]
      exact hall p hp
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R43_H2_R1
