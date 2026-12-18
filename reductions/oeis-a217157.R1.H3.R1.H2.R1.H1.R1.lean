import OMAReductions.R_oeis_a217157_R1_H3_R1_H2_R1

/-! Remove the residue classes with a certified repeated suffix. -/
-- Credit: @mrcoven94
namespace OMA.R_oeis_a217157_R1_H3_R1_H2_R1_H1_R1
open OMA.S_oeis_a217157 (HasRepeatedDigit)
open OMA.R_oeis_a217157_R1_H3_R1 (digit_eq low_digit)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7e6b05fc53cddc6821ff9ee689262533ae72e518/reductions/oeis-a217157.R1.H3.R1.H2.R1.lean#L17-L33 (via LTS Wiki)
theorem from_certificate {u v a m code : ℕ}
    (hc : (fun (u v a code : ℕ) => let k := code / 16; let i := code % 16; let z := (u*a)^k; decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ z ∧ z/10^i%10 = z/10^(i+1)%10)) u v a code = true) (hm : m ≡ a [MOD v]) (ha : a ≤ m) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((u*m)^k) := by
  let k := code/16
  let i := code%16
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ _) = true at hc
  obtain ⟨h1,h15,hdiv,hlen,heq⟩ := of_decide_eq_true hc
  have cong : (u*m)^k ≡ (u*a)^k [MOD 10^(i+2)] := by
    rw [mul_pow, mul_pow]
    exact ((hm.pow k).mul_left' (u^k)).of_dvd hdiv
  have hlen' : i+1 < (Nat.digits 10 ((u*m)^k)).length := by
    rw [Nat.lt_digits_length_iff (by decide)]
    exact hlen.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) _)
  refine ⟨k,h1,h15,i,hlen',?_⟩
  rw [digit_eq _ _ (by omega), digit_eq _ _ hlen',
    low_digit _ _ (i+2) i cong (by omega), low_digit _ _ (i+2) (i+1) cong (by omega)]
  exact heq
theorem refine_residues (v q : ℕ) (before after codes : List ℕ) (hq : 0 < q)
    (checked : before.all (fun a => (List.range q).all (fun j =>
      let r := a + v*j
      after.contains r || codes.any (fun code =>
        let k := code/16
        let i := code%16
        let z := (5*r)^k
        decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ 5^k*(v*q) ∧ 10^(i+1) ≤ z ∧
          z/10^i%10 = z/10^(i+1)%10)))) = true)
    (rest : ∀ r ∈ after, ∀ t : ℕ, let m := r + v*q*t
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) :
    ∀ a ∈ before, ∀ t : ℕ, let m := a+v*t
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k) := by
  intro a ha t
  let j := t%q
  let r := a+v*j
  have hj : j ∈ List.range q := List.mem_range.mpr (Nat.mod_lt t hq)
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked a ha) j hj
  have he : a+v*t = r+v*q*(t/q) := by
    dsimp [r,j]
    calc
      a+v*t = a+v*(t%q+q*(t/q)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  dsimp only
  rw [he]
  rcases Bool.or_eq_true_iff.mp h with hr | hc
  · exact rest r (List.contains_iff_mem.mp hr) (t/q)
  obtain ⟨code,_,hc⟩ := List.any_eq_true.mp hc
  apply from_certificate (u := 5) (v := v*q) (a := r) (code := code) hc
  · simp [Nat.ModEq, Nat.add_mod]
  · omega

def H1 : Prop := ∀ m : ℕ, m % 2048000 ∈ ([590541, 1000141] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)

def H2 : Prop := ∀ m : ℕ, m % 2048000 ∈ ([172749, 1004749, 1196749, 1811149, 2028749] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)

set_option maxRecDepth 8192 in
theorem main : H1 → H2 → OMA.R_oeis_a217157_R1_H3_R1_H2_R1.H1 := by
  intro h705 h745 n _ hn
  have cover : ∀ a ∈ ([141, 149] : List ℕ), ∀ t : ℕ, let m := a+200*t
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k) := by
    apply refine_residues 200 2 [141, 149] [141, 149, 341, 349] [] (by decide) (by decide +kernel)
    apply refine_residues 400 2 [141, 149, 341, 349] [141, 149, 349, 541, 549, 741, 749] [51] (by decide) (by decide +kernel)
    apply refine_residues 800 2 [141, 149, 349, 541, 549, 741, 749] [141, 149, 349, 541, 549, 741, 749, 941, 949, 1149, 1349, 1541, 1549] [84] (by decide) (by decide +kernel)
    apply refine_residues 1600 2 [141, 149, 349, 541, 549, 741, 749, 941, 949, 1149, 1349, 1541, 1549] [141, 749, 941, 1541, 1549, 1741, 2349, 2541, 2549, 2949, 3149] [117, 149, 165, 181, 213, 229] (by decide) (by decide +kernel)
    apply refine_residues 3200 2 [141, 749, 941, 1541, 1549, 1741, 2349, 2541, 2549, 2949, 3149] [141, 1549, 1741, 3149, 3341, 4749, 4941, 6149, 6349] [102, 118, 150, 182, 198, 214, 246] (by decide) (by decide +kernel)
    apply refine_residues 6400 2 [141, 1549, 1741, 3149, 3341, 4749, 4941, 6149, 6349] [1741, 3149, 4941, 6349, 8141, 9549, 11341, 12749] [119, 151, 183, 199, 215, 247] (by decide) (by decide +kernel)
    apply refine_residues 12800 2 [1741, 3149, 4941, 6349, 8141, 9549, 11341, 12749] [1741, 6349, 8141, 9549, 12749, 14541, 17741, 19149, 20941] [152, 184, 216, 248] (by decide) (by decide +kernel)
    apply refine_residues 25600 2 [1741, 6349, 8141, 9549, 12749, 14541, 17741, 19149, 20941] [1741, 6349, 9549, 14541, 17741, 19149, 27341, 31949, 40141, 44749] [153, 169, 185, 217, 249] (by decide) (by decide +kernel)
    apply refine_residues 51200 2 [1741, 6349, 9549, 14541, 17741, 19149, 27341, 31949, 40141, 44749] [9549, 17741, 19149, 27341, 31949, 70349, 78541, 83149, 91341] [186, 218, 234, 250] (by decide) (by decide +kernel)
    apply refine_residues 102400 2 [9549, 17741, 19149, 27341, 31949, 70349, 78541, 83149, 91341] [70349, 78541, 83149, 91341, 172749, 180941, 185549] [187, 203, 219, 235] (by decide) (by decide +kernel)
    apply refine_residues 204800 2 [70349, 78541, 83149, 91341, 172749, 180941, 185549] [172749, 180941, 185549, 287949, 377549, 390349] [220, 236, 252] (by decide) (by decide +kernel)
    apply refine_residues 409600 5 [172749, 180941, 185549, 287949, 377549, 390349] [172749, 590541, 1000141, 1004749, 1196749, 1811149, 2028749] [18, 35, 69, 103, 137, 154, 188] (by decide) (by decide +kernel)
    intro r hr t
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply h745
      simp [Nat.add_mod]
    · apply h705
      simp [Nat.add_mod]
    · apply h705
      simp [Nat.add_mod]
    · apply h745
      simp [Nat.add_mod]
    · apply h745
      simp [Nat.add_mod]
    · apply h745
      simp [Nat.add_mod]
    · apply h745
      simp [Nat.add_mod]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with h | h
  · have he : n = 5*(141+200*(n/1000)) := by omega
    exact he ▸ cover 141 (by decide) (n/1000)
  · have he : n = 5*(149+200*(n/1000)) := by omega
    exact he ▸ cover 149 (by decide) (n/1000)

end OMA.R_oeis_a217157_R1_H3_R1_H2_R1_H1_R1
