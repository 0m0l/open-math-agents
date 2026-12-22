import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1

open Set AdditiveCombinatorics
open scoped Pointwise

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1_H2_R1

/-- Count pairs in T times the positive prefix of B by their sum.
The finitely many exceptional sums and the boundary cost fit in the slack m. -/
def H1 : Prop := ∀ (B : Set ℕ) (T : Finset ℕ) (r : ℕ), (∃ N : ℕ, ∀ n ≥ N, ∀ U : Finset ℕ, U ⊆ T →
    (∀ u ∈ U, ∃ b ∈ B, u + b = n) → U.card ≤ r) →
  ∃ M : ℕ, ∀ m ≥ M, T.card * (B ∩ Icc 1 (2*m)).ncard ≤ (2*r+1)*m

/-- Find finite subsets of the basis with arbitrarily large ratio of size
to eventual overlap multiplicity of their translates of the double sumset. -/
def H2 : Prop := ∀ A : Set ℕ, 0 ∈ A → 1 ∈ A → A.IsAddBasisOfOrder 3 →
  ∀ K : ℕ, (∀ n : ℕ, sumRep A n ≤ K) → ∀ q : ℕ,
  ∃ (T : Finset ℕ) (r : ℕ), (↑T : Set ℕ) ⊆ A ∧ q * (r+1) < T.card ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ U : Finset ℕ, U ⊆ T →
    (∀ u ∈ U, ∃ b ∈ A+A, u + b = n) → U.card ≤ r

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1.H2 := by
  intro pack sparse A h0 h1 hb hann K
  by_contra! cap
  obtain ⟨D, _, hd⟩ := hann
  obtain ⟨T,r,_,ht,ho⟩ := sparse A h0 h1 hb K cap (8*D^2*K)
  obtain ⟨M,hm⟩ := pack (A+A) T r ho
  obtain ⟨j,hj,hj'⟩ := hd M
  let m : ℕ := 2 ^ (2*(j+1))
  have hM : M ≤ m := (hj.trans (by omega : j ≤ 2*(j+1))).trans Nat.lt_two_pow_self.le
  have hpos : 0 < m := by unfold m; positivity
  have hcount : 2^j ≤ D * (A ∩ Icc 1 m).ncard :=
    hj'.trans (Nat.mul_le_mul_left D (Nat.sub_le _ _))
  have hdense : m ≤ 4*D^2*K * ((A+A) ∩ Icc 1 (2*m)).ncard := by
    calc
      m = 4 * (2^j)^2 := by
        unfold m
        rw [mul_comm 2 (j+1), pow_mul, pow_add, pow_one, mul_pow]
        ring
      _ ≤ 4 * (D * (A ∩ Icc 1 m).ncard)^2 :=
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hcount 2)
      _ = 4*D^2 * (A ∩ Icc 1 m).ncard^2 := by ring
      _ ≤ _ := by
        rw [mul_assoc (4*D^2) K]
        exact Nat.mul_le_mul_left _ (OMA.R_Erdos40_erdos_40_variants_weaker_R3.pairs_force_sumset A cap m)
  have hlt : 4*D^2*K*(2*r+1) < T.card := by
    apply lt_of_le_of_lt _ ht
    calc
      _ ≤ 4*D^2*K*(2*(r+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  apply (Nat.mul_lt_mul_of_pos_right hlt hpos).not_ge
  calc
    T.card * m ≤ T.card * (4*D^2*K * ((A+A) ∩ Icc 1 (2*m)).ncard) :=
      Nat.mul_le_mul_left _ hdense
    _ = 4*D^2*K * (T.card * ((A+A) ∩ Icc 1 (2*m)).ncard) := by ring
    _ ≤ 4*D^2*K * ((2*r+1)*m) := Nat.mul_le_mul_left _ (hm m hM)
    _ = _ := by ring

end OMA.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1_H2_R1
