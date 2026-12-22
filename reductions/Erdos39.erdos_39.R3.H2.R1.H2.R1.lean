import OMAReductions.R_Erdos39_erdos_39_R3_H2_R1

/-!
Mark the larger right endpoint of each repeated positive gap. Whether a point
is marked depends only on earlier points. Thus a prefix estimate on the number
of marked points suffices for simultaneous deletion across all scales.
H1 absorbs both the loss of half the points and the dyadic rounding error.
H2 asks for dense candidates with a local bound on repeated gaps.
-/

namespace OMA.R_Erdos39_erdos_39_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k D N B C : ℕ, 2 < k → 2 ^ (3*k) ≤ D → N ≤ D * 2 →
    D ^ (k-1) ≤ B ^ (2*k) → B ≤ 2*C → N ^ (k-2) ≤ C ^ (2*k)

def H2 : Prop :=
  ∃ L : ℕ → ℕ, ∀ m : ℕ, ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 m ∧
    ∀ k j : ℕ, 2 < k → k ≤ m → L k ≤ 2^j → 2^j ≤ m →
      let badSet : Set ℕ := {a | ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, c < a ∧ d < c ∧ a + d = c + b}
      let P : Set ℕ := Set.Icc 1 (2^j) ∩ (A : Set ℕ)
      (2^j) ^ (k-1) ≤ P.ncard ^ (2*k) ∧ 2 * (P ∩ badSet).ncard ≤ P.ncard

theorem main : H1 → H2 → OMA.R_Erdos39_erdos_39_R3_H2_R1.H2 := by
  classical
  rintro absorb ⟨L, build⟩
  refine ⟨fun k => max (L k) (2^(3*k)) * 2, fun m => ?_⟩
  obtain ⟨A, hA, counts⟩ := build m
  let badSet : Set ℕ := {a | ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, c < a ∧ d < c ∧ a + d = c + b}
  let S := A.filter (fun a => a ∉ badSet)
  have mem (a : ℕ) : a ∈ S ↔ a ∈ A ∧ a ∉ badSet := Finset.mem_filter
  refine ⟨S, (Finset.filter_subset _ _).trans hA, ?_, ?_⟩
  · intro a ha b hb c hc d hd eq
    obtain ⟨ha, na⟩ := (mem a).mp ha
    obtain ⟨hb, nb⟩ := (mem b).mp hb
    obtain ⟨hc, nc⟩ := (mem c).mp hc
    obtain ⟨hd, nd⟩ := (mem d).mp hd
    by_cases h : (a = b ∧ c = d) ∨ (a = d ∧ c = b)
    · exact h
    exfalso
    rcases show (b < a ∧ d < a) ∨ (a < b ∧ c < b) ∨
        (b < c ∧ d < c) ∨ (a < d ∧ c < d) by omega with h'|h'|h'|h'
    · exact na ⟨d, hd, b, hb, c, hc, by omega, by omega, eq⟩
    · exact nb ⟨c, hc, a, ha, d, hd, by omega, by omega, eq.symm⟩
    · exact nc ⟨d, hd, b, hb, a, ha, by omega, by omega, by omega⟩
    · exact nd ⟨c, hc, a, ha, b, hb, by omega, by omega, by omega⟩
  · intro k N hk hkm hn hnm
    change max (L k) (2^(3*k)) * 2 ≤ N at hn
    have hp : 0 < (2:ℕ)^(3*k) := by positivity
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (show 1 ≤ N by omega) (show 1 < (2:ℕ) by decide)
    rw [pow_succ] at hj'
    obtain ⟨dense, few⟩ := counts k j hk hkm (by omega) (hj.trans hnm)
    apply absorb k (2^j) N _ _ hk (by omega) hj'.le dense
    let P : Set ℕ := Set.Icc 1 (2^j) ∩ (A : Set ℕ)
    let Q := Set.Icc 1 N ∩ (S : Set ℕ)
    have sub : P ⊆ (P ∩ badSet) ∪ Q := by
      rintro x ⟨⟨lo, hi⟩, hx⟩
      by_cases bad : x ∈ badSet
      · exact Or.inl ⟨⟨⟨lo, hi⟩, hx⟩, bad⟩
      · exact Or.inr ⟨⟨lo, hi.trans hj⟩, (mem x).mpr ⟨hx, bad⟩⟩
    have fp : P.Finite := A.finite_toSet.subset Set.inter_subset_right
    have fq : Q.Finite := S.finite_toSet.subset Set.inter_subset_right
    have bound : P.ncard ≤ (P ∩ badSet).ncard + Q.ncard :=
      (Set.ncard_le_ncard sub ((fp.inter_of_left _).union fq)).trans (Set.ncard_union_le _ _)
    change 2 * (P ∩ badSet).ncard ≤ P.ncard at few
    change P.ncard ≤ 2 * Q.ncard
    omega

end OMA.R_Erdos39_erdos_39_R3_H2_R1_H2_R1
