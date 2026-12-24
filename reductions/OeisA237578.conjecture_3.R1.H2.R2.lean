import OMAReductions.R_OeisA237578_conjecture_3_R1

-- Reduction OeisA237578.conjecture_3.R1.H2.R2 of step OeisA237578.conjecture_3.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_OeisA237578_conjecture_3_R1_H2_R2


open Finset

-- Finite prefix with a constant search bound.
def H1 : Prop :=
  ∀ n : ℕ, 20000 < n → n ≤ 10000000 →
    ∃ k : ℕ, 0 < k ∧ k ≤ 261 ∧ (Nat.primeCounting (k*n)).Prime

-- A lower bound for total length of complete gaps with prime index.
def H2 : Prop :=
  ∀ n : ℕ, 10000000 < n →
    let K := 3 * n.sqrt
    let S := (range (Nat.primeCounting (K*n))).filter Nat.Prime
    (∑ q ∈ S, (Nat.nth Nat.Prime (q-1) - 1)) + 2 * n * K.sqrt <
      ∑ q ∈ S, (Nat.nth Nat.Prime q - 1)

-- One-sided cancellation for the residues of the same endpoints.
def H3 : Prop :=
  ∀ n : ℕ, 10000000 < n →
    let K := 3 * n.sqrt
    let S := (range (Nat.primeCounting (K*n))).filter Nat.Prime
    (∑ q ∈ S, (Nat.nth Nat.Prime q - 1) % n) ≤
      (∑ q ∈ S, (Nat.nth Nat.Prime (q-1) - 1) % n) + 2 * n * K.sqrt

lemma crossing {n T : ℕ} {S : Finset ℕ} (a b : ℕ → ℕ)
    (hl : (∑ q ∈ S, a q) + T < ∑ q ∈ S, b q)
    (hr : (∑ q ∈ S, b q % n) ≤ (∑ q ∈ S, a q % n) + T) :
    ∃ q ∈ S, a q / n < b q / n := by
  by_contra! h
  have hh : ∑ q ∈ S, (b q + a q % n) ≤ ∑ q ∈ S, (a q + b q % n) := by
    apply sum_le_sum
    intro q hq
    have := Nat.mul_le_mul_left n (h q hq)
    have ha := Nat.mod_add_div (a q) n
    have hb := Nat.mod_add_div (b q) n
    omega
  rw [sum_add_distrib, sum_add_distrib] at hh
  omega

lemma inside (i : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime i) = i + 1 := by
  have h := Nat.primeCounting'_nth_eq i
  unfold Nat.primeCounting Nat.primeCounting' at *
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime i), h]

lemma hit {q n K : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hlim : q < Nat.primeCounting (K*n))
    (h : (Nat.nth Nat.Prime (q-1) - 1) / n < (Nat.nth Nat.Prime q - 1) / n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ K ∧ (Nat.primeCounting (k*n)).Prime := by
  let k := (Nat.nth Nat.Prime q - 1) / n
  have left := (Nat.div_lt_iff_lt_mul hn).mp h
  have right : k*n ≤ Nat.nth Nat.Prime q - 1 := Nat.div_mul_le_self _ _
  have last : Nat.primeCounting (Nat.nth Nat.Prime q - 1) = q := by
    rw [Nat.primeCounting_sub_one, Nat.primeCounting'_nth_eq]
  have hc : Nat.nth Nat.Prime q - 1 < K*n := by
    by_contra! hh
    exact hlim.not_ge ((Nat.monotone_primeCounting hh).trans_eq last)
  refine ⟨k, Nat.zero_lt_of_lt h, le_of_mul_le_mul_right (right.trans hc.le) hn, ?_⟩
  have l : Nat.nth Nat.Prime (q-1) ≤ k*n := by change _ < k*n at left; omega
  have u := Nat.monotone_primeCounting l
  rw [inside, Nat.sub_add_cancel hq.one_le] at u
  rwa [le_antisymm ((Nat.monotone_primeCounting right).trans_eq last) u]

theorem main : H1 → H2 → H3 → OMA.R_OeisA237578_conjecture_3_R1.H2 := by
  intro hs hl hr n hn
  have bound : ∃ k : ℕ, 0 < k ∧ k ≤ 3*n.sqrt ∧ (Nat.primeCounting (k*n)).Prime := by
    by_cases hn' : n ≤ 10000000
    · obtain ⟨k,hk,hb,hp⟩ := hs n hn hn'
      have he : 87 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
      exact ⟨k,hk,by omega,hp⟩
    · obtain ⟨q,hq,h⟩ := crossing (n := n)
        (fun q => Nat.nth Nat.Prime (q-1) - 1) (fun q => Nat.nth Nat.Prime q - 1)
        (hl n (by omega)) (hr n (by omega))
      obtain ⟨hq',hp⟩ := mem_filter.mp hq
      exact hit (by omega) hp (mem_range.mp hq') h
  obtain ⟨k,hk,hb,hp⟩ := bound
  refine ⟨k,hk,?_,hp⟩
  have he : (k : ℝ) ≤ 3 * (n.sqrt : ℝ) := by exact_mod_cast hb
  linarith [Real.nat_sqrt_le_real_sqrt (a := n)]

end OMA.R_OeisA237578_conjecture_3_R1_H2_R2
