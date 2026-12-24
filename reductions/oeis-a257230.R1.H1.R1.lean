import OMAReductions.R_oeis_a257230_R1

/-! Verify the next 49 square boundaries. In the remaining
search use positive offsets whose sum is smaller than k.
Parity fixes both offset residues modulo two, and the
residue of the square modulo three excludes a class on
each side. -/
namespace OMA.R_oeis_a257230_R1_H1_R1

private def Witness (k : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<k^2 ∧ k^2<q ∧ q-p<k

private theorem finiteBlock {k : ℕ} (lo : 12≤k) (hi : k≤60) : Witness k := by
  interval_cases k
  · exact ⟨139,149,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨167,173,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨193,197,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨223,227,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨251,257,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨283,293,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨317,331,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨359,367,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨397,401,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨439,443,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨479,487,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨523,541,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨571,577,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨619,631,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨673,677,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨727,733,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨773,787,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨839,853,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨887,907,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨953,967,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨1021,1031,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨1087,1091,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨1153,1163,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨1223,1229,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨1291,1297,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨1367,1373,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨1439,1447,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨1511,1523,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨1597,1601,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨1669,1693,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨1759,1777,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨1847,1861,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨1933,1949,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨2017,2027,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨2113,2129,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨2207,2213,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨2297,2309,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨2399,2411,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨2477,2503,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨2593,2609,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨2699,2707,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨2803,2819,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨2909,2917,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨3023,3037,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨3121,3137,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨3229,3251,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨3361,3371,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨3469,3491,by norm_num,by norm_num,by decide,by decide,by decide⟩
  · exact ⟨3593,3607,by norm_num,by norm_num,by decide,by decide,by decide⟩

private def Offsets (k a b : ℕ) : Prop :=
  0<a ∧ 0<b ∧ a+b<k ∧ (k^2-a).Prime ∧ (k^2+b).Prime ∧
    a%2≠k%2 ∧ b%2≠k%2

private theorem fromOffsets {k a b : ℕ} (hk : 61≤k) (h : Offsets k a b) : Witness k := by
  obtain ⟨ha,hb,gap,pp,qp,_,_⟩ := h
  have lower : k≤k^2 := by
    simpa [pow_two] using Nat.le_mul_of_pos_right k (by omega : 0<k)
  exact ⟨k^2-a,k^2+b,pp,qp,by omega,by omega,by omega⟩

def H1 : Prop := ∀ k : ℕ, 61≤k → k%3=0 →
  ∃ a b : ℕ, Offsets k a b ∧ a%3≠0 ∧ b%3≠0

def H2 : Prop := ∀ k : ℕ, 61≤k → k%3≠0 →
  ∃ a b : ℕ, Offsets k a b ∧ a%3≠1 ∧ b%3≠2

theorem main : H1 → H2 → OMA.R_oeis_a257230_R1.H1 := by
  intro divisible other k hk
  change Witness k
  by_cases small : k≤60
  · exact finiteBlock hk small
  have large : 61≤k := by omega
  by_cases h : k%3=0
  · obtain ⟨a,b,offsets,_,_⟩ := divisible k large h
    exact fromOffsets large offsets
  · obtain ⟨a,b,offsets,_,_⟩ := other k large h
    exact fromOffsets large offsets

end OMA.R_oeis_a257230_R1_H1_R1
