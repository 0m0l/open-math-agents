import OMAReductions.R_Erdos714_erdos_714_R1_H2_R1

namespace OMA.R_Erdos714_erdos_714_R1_H2_R1_H2_R1

open SimpleGraph

/-- Incidence graph lemma. Use disjoint copies of the indices and points,
then pad with isolated vertices. Either orientation of a biclique gives r blocks containing r common points. -/
def H1 : Prop :=
  ∀ (r m n : ℕ), 4 ≤ r → 2 * m ≤ n →
    ∀ B : Fin m → Finset (Fin m), (∀ I J : Finset (Fin m), I.card = r → J.card = r →
        ∃ i ∈ I, ∃ j ∈ J, j ∉ B i) →
      (∑ i, (B i).card) ≤ extremalNumber n (completeBipartiteGraph (Fin r) (Fin r))

/-- Construct dense packings only at field sizes q = 2^k, with q^r points
and blocks. The density loss D is independent of k. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ D K : ℕ, 1 ≤ D ∧ ∀ k : ℕ, K ≤ k →
    let q : ℕ := 2 ^ k
    ∃ B : Fin (q ^ r) → Finset (Fin (q ^ r)), (∀ I J : Finset (Fin (q ^ r)), I.card = r → J.card = r →
        ∃ i ∈ I, ∃ j ∈ J, j ∉ B i) ∧
      q ^ (2 * r - 1) ≤ D * ∑ i, (B i).card

theorem main : H1 → H2 → OMA.R_Erdos714_erdos_714_R1_H2_R1.H2 := by
  intro transfer construct r hr
  obtain ⟨D, K, hD, build⟩ := construct r hr
  let b : ℕ := 2 ^ r
  have hb : 1 < b := Nat.one_lt_pow (by omega) (by decide)
  let a := 2 * r - 1
  refine ⟨(2 * b) ^ a * D ^ r, 2 * b ^ K, Nat.succ_le_of_lt (by have hdpos : 0 < D := hD; positivity), ?_⟩
  intro n hn
  have hK : b ^ K ≤ n / 2 := by omega
  have hn' : n / 2 ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hK)
  let k := Nat.log b (n / 2)
  have hk : K ≤ k := (Nat.le_log_iff_pow_le hb hn').mpr hK
  let q : ℕ := 2 ^ k
  have he : q ^ r = b ^ k := by
    dsimp [q, b]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm k r]
  have hlo : 2 * q ^ r ≤ n := by
    rw [he]
    have : b ^ k ≤ n / 2 := Nat.pow_log_le_self b hn'
    omega
  have hhi : n ≤ 2 * b * q ^ r := by
    rw [he, mul_assoc, mul_comm b]
    have h : n / 2 < b ^ (k + 1) := Nat.lt_pow_succ_log_self hb _
    rw [pow_succ] at h
    omega
  obtain ⟨B, hp, hsize⟩ := build k hk
  let E := extremalNumber n (completeBipartiteGraph (Fin r) (Fin r))
  have hd : q ^ a ≤ D * E :=
    hsize.trans (Nat.mul_le_mul_left D (transfer r _ n hr hlo B hp))
  calc
    n ^ a ≤ (2 * b * q ^ r) ^ a := Nat.pow_le_pow_left hhi a
    _ = (2 * b) ^ a * (q ^ a) ^ r := by
      rw [mul_pow (2 * b), ← pow_mul q r a, ← pow_mul q a r, Nat.mul_comm r a]
    _ ≤ (2 * b) ^ a * (D * E) ^ r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd r)
    _ = (2 * b) ^ a * D ^ r * E ^ r := by rw [mul_pow D, ← mul_assoc]

end OMA.R_Erdos714_erdos_714_R1_H2_R1_H2_R1
