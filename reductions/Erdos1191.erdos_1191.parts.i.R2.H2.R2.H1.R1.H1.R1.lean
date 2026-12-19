import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1
import Mathlib

-- Reduction Erdos1191.erdos_1191.parts.i.R2.H2.R2.H1.R1.H1.R1 of step Erdos1191.erdos_1191.parts.i.R2.H2.R2.H1.R1.H1
-- Credit: @tharunekam

/-! The finite first step changes the quantifiers. Its cutoff and horizon are
specified in terms of the input d and starting exponent. The second step keeps
ACabrejas’ canonical irregular trigger in the strictly complementary range. The
finite argument uses the earlier translated-window estimate from SidonDoubling
and a discrete weighted Hardy inequality at quadrupling cutoffs. -/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H1_R1

open Set

def H1 : Prop :=
  ∀ d j : ℕ, 0 < d → 64000*d+7 ≤ j/8 → ∀ S : Finset ℕ,
    IsSidon (S : Set ℕ) → 0 ∉ S →
    (1000*d-1)*2^j ≤ 1000*d*((S : Set ℕ) ∩ Icc 1 (2^j)).ncard^2 →
    ∃ i ∈ Finset.Icc j (j+4*(j/8)),
      d*((S : Set ℕ) ∩ Icc 1 (2^i)).ncard^2*i ≤ 2^i

def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℕ, ∀ j₀ : ℕ, 1 ≤ j₀ → ∃ K' ≥ j₀, ∀ S : Finset ℕ,
    (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K') → IsSidon (S : Set ℕ) →
    2 ^ j₀ < 4 * ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 →
    1000*d * ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 < (1000*d-1)*2^j₀ →
    C * 2 ^ j₀ < ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ →
    ∃ j ∈ Finset.Icc j₀ K', d * ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

section

private theorem restricted_inter (S : Finset ℕ) {k K : ℕ} (hk : k ≤ K) :
    ((S.filter (· ≤ 2^K) : Finset ℕ) : Set ℕ) ∩ Icc 1 (2^k) =
    (S : Set ℕ) ∩ Icc 1 (2^k) := by
  have bound : (2:ℕ)^k ≤ 2^K := Nat.pow_le_pow_right (by decide) hk
  ext a
  simp only [Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_Icc]
  constructor
  · rintro ⟨⟨ha,_⟩,hr⟩
    exact ⟨ha,hr⟩
  · rintro ⟨ha,lo,hi⟩
    exact ⟨⟨ha,hi.trans bound⟩,lo,hi⟩

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1.H1 := by
  intro explicit residual d hd
  obtain ⟨C,ordinary⟩ := residual d hd
  let N := 64000*d+7
  let B := (8*N)*2^(8*N)
  refine ⟨max C B, ?_⟩
  intro j hj
  obtain ⟨K,hK,thin⟩ := ordinary j hj
  refine ⟨max K (j+4*(j/8)), hK.trans (le_max_left ..), ?_⟩
  intro S sub sid peak unusual
  have pos : 0 ∉ S := fun hz => by have := (sub hz).1; omega
  let m := ((S : Set ℕ) ∩ Icc 1 (2^j)).ncard
  change max C B * 2^j < m^2*j at unusual
  by_cases high : (1000*d-1)*2^j ≤ 1000*d*m^2
  · have large : N ≤ j/8 := by
      by_contra! small
      have mBound : m ≤ 2^j := by
        have incl : ((S : Set ℕ) ∩ Icc 1 (2^j)) ⊆ Icc 1 (2^j) := inter_subset_right
        simpa [m] using ncard_le_ncard incl (finite_Icc ..)
      have exp : (2:ℕ)^j ≤ 2^(8*N) := Nat.pow_le_pow_right (by decide) (by omega)
      have bound : m^2*j ≤ B*2^j := calc
        _ ≤ ((2^j)*2^(8*N))*(8*N) :=
          Nat.mul_le_mul (by simpa only [pow_two] using Nat.mul_le_mul mBound (mBound.trans exp))
            (by omega)
        _ = _ := by dsimp [B]; ring
      have larger := Nat.mul_le_mul_right (2^j) (le_max_right C B)
      omega
    obtain ⟨i,hi,answer⟩ := explicit d j hd large S sid pos high
    exact ⟨i,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans (le_max_right ..)⟩,answer⟩
  · let T := S.filter (· ≤ 2^K)
    have incl : (T : Set ℕ) ⊆ (S : Set ℕ) := fun _ ht => (Finset.mem_filter.mp ht).1
    have bounded : (T : Set ℕ) ⊆ Icc 1 (2^K) := fun _ ht =>
      ⟨(sub (incl ht)).1,(Finset.mem_filter.mp ht).2⟩
    have eq : (T : Set ℕ) ∩ Icc 1 (2^j) = (S : Set ℕ) ∩ Icc 1 (2^j) :=
      restricted_inter S hK
    have old := Nat.mul_le_mul_right (2^j) (le_max_left C B)
    obtain ⟨i,hi,answer⟩ := thin T bounded (Set.IsSidon.subset sid incl)
      (by rwa [eq]) (by rw [eq]; exact lt_of_not_ge high)
      (by rw [eq]; change C*2^j < m^2*j; omega)
    refine ⟨i,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans (le_max_left ..)⟩, ?_⟩
    have endeq : (T : Set ℕ) ∩ Icc 1 (2^i) = (S : Set ℕ) ∩ Icc 1 (2^i) :=
      restricted_inter S (Finset.mem_Icc.mp hi).2
    rwa [←endeq]

end

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H1_R1
