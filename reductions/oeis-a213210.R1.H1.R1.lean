import OMAReductions.R_oeis_a213210_R1

namespace OMA.R_oeis_a213210_R1_H1_R1

private lemma period {k m q : ℕ} (h : 2^m ≡ 1 [MOD q]) :
    2^k ≡ 2^(k%m) [MOD q] := by
  calc
    2^k = 2^(k%m) * (2^m)^(k/m) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2^(k%m) * 1^(k/m) [MOD q] := (h.pow _).mul_left _
    _ = _ := by simp

/- The finite table certifies a proper divisor for each excluded residue.
Of the 210 possible residues modulo 1260, only 85 pass all tests. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem table : ∀ r : Fin 1260, (r.val % 12 = 5 ∨ r.val % 12 = 9) →
    r.val ∈ ([53, 65, 101, 125, 161, 233, 245, 281, 305, 353, 413, 461, 485, 521, 533, 605, 641, 665, 701, 713, 773, 785, 881, 893, 953, 965, 1001, 1025, 1061, 1073, 1133, 1145, 1205, 1253] : List ℕ) ∨ r.val ∈ ([21, 45, 81, 93, 105, 141, 153, 165, 213, 225, 273, 321, 333, 345, 381, 393, 405, 441, 465, 501, 513, 525, 561, 573, 585, 633, 645, 693, 741, 753, 765, 801, 813, 825, 861, 885, 921, 933, 945, 981, 993, 1005, 1053, 1065, 1113, 1161, 1173, 1185, 1221, 1233, 1245] : List ℕ) ∨
    ∃ q ∈ ([3, 5, 7, 11, 13, 19, 29, 31, 37, 41, 43, 61, 71, 73, 109, 113, 127, 151, 181, 211, 281, 331, 337, 421] : List ℕ), 1 < q ∧ q ≤ 500 ∧ 2^1260 ≡ 1 [MOD q] ∧
      (2^r.val ≡ 3 [MOD q] ∨ 2^r.val+5 ≡ 0 [MOD q]) := by decide +kernel

/-- Exponents in the first surviving group. -/
def H1 : Prop := {k : ℕ | k % 1260 ∈ ([53, 65, 101, 125, 161, 233, 245, 281, 305, 353, 413, 461, 485, 521, 533, 605, 641, 665, 701, 713, 773, 785, 881, 893, 953, 965, 1001, 1025, 1061, 1073, 1133, 1145, 1205, 1253] : List ℕ) ∧ (2^k-3).Prime ∧ (2^k+5).Prime}.Finite

/-- Exponents in the complementary surviving group. -/
def H2 : Prop := {k : ℕ | k % 1260 ∈ ([21, 45, 81, 93, 105, 141, 153, 165, 213, 225, 273, 321, 333, 345, 381, 393, 405, 441, 465, 501, 513, 525, 561, 573, 585, 633, 645, 693, 741, 753, 765, 801, 813, 825, 861, 885, 921, 933, 945, 981, 993, 1005, 1053, 1065, 1113, 1161, 1173, 1185, 1221, 1233, 1245] : List ℕ) ∧ (2^k-3).Prime ∧ (2^k+5).Prime}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a213210_R1.H1 := by
  intro h1 h2
  apply (((Set.finite_Iic (9 : ℕ)).union h1).union h2).subset
  rintro k ⟨cls,hm,hp⟩
  by_cases low : k ≤ 9
  · exact Or.inl (Or.inl low)
  have big : 1024 ≤ 2^k := by
    calc
      1024 = 2^(10:ℕ) := by decide
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  have c := table ⟨k%1260,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd k (by decide : 12 ∣ 1260)] at c
  rcases c cls with l | r | ⟨q,_,one,bound,cyc,hit⟩
  · exact Or.inl (Or.inr ⟨l,hm,hp⟩)
  · exact Or.inr ⟨r,hm,hp⟩
  · have eq := period (k:=k) cyc
    rcases hit with neg | pos
    · have dv := (Nat.modEq_iff_dvd' (show 3 ≤ 2^k by omega)).mp (eq.trans neg).symm
      have := hm.eq_one_or_self_of_dvd q dv
      omega
    · have dv := Nat.modEq_zero_iff_dvd.mp ((eq.add_right 5).trans pos)
      have := hp.eq_one_or_self_of_dvd q dv
      omega

end OMA.R_oeis_a213210_R1_H1_R1

