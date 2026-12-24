import OMAReductions.R_oeis_a217157_R1_H1_R1_H2_R1

-- Reduction oeis-a217157.R1.H1.R1.H2.R1.H4.R1 of step oeis-a217157.R1.H1.R1.H2.R1.H4
-- Credit: @k-karthik-pai

namespace OMA.R_oeis_a217157_R1_H1_R1_H2_R1_H4_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)

-- Write n = 2m. Every factor of 2 in 2^k and the extra factor of 5
-- when 5 divides k can be used to certify another decimal place.
-- Refine only the unresolved classes, splitting the quotient modulo 5.
-- This certifies 2154 of the 2275 classes at the final modulus.
-- The lists group survivors by parent index modulo 3.
def H1 : Prop := ∀ m : ℕ, m % 1250000000 ∈ ([34599123, 44619123, 74786623, 79474123, 84139123, 144619123, 158639123, 237286623, 245514123, 271639123, 296036623, 311786623, 347099123, 357119123, 370514123, 393014123, 397099123, 408639123, 411786623, 452286623, 507119123, 544619123, 561786623, 584139123, 607119123, 647099123, 658369123, 784599123, 794619123, 829474123, 857119123, 870514123, 875849123, 889286623, 933536623, 979474123, 993036623, 995514123, 1021639123, 1061786623, 1075849123, 1120514123, 1139286623, 1193036623, 1233536623] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)

def H2 : Prop := ∀ m : ℕ, m % 1250000000 ∈ ([18014123, 99286623, 108036623, 139786623, 159599123, 169619123, 249286623, 264286623, 294599123, 308536623, 358036623, 391974123, 393536623, 464286623, 475514123, 514286623, 543536623, 549264123, 608536623, 659599123, 669619123, 709139123, 720869123, 749286623, 769619123, 791639123, 799264123, 858036623, 862286623, 919619123, 970869123, 1018014123, 1089786623, 1141974123, 1169619123, 1209139123, 1225514123, 1249286623] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)

def H3 : Prop := ∀ m : ℕ, m % 1250000000 ∈ ([58014123, 95869123, 124286623, 174264123, 204474123, 232119123, 345869123, 354474123, 368036623, 396639123, 436786623, 450849123, 464786623, 479139123, 558014123, 568036623, 600514123, 624286623, 704474123, 764786623, 783639123, 808014123, 836786623, 896639123, 919599123, 936786623, 982119123, 1018536623, 1033639123, 1036786623, 1077286623, 1100514123, 1132119123, 1146639123, 1168536623, 1174264123, 1186786623, 1232119123] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)

-- Raising congruent numbers to the fifth power gains one factor of five.
private theorem fifth (a v t : ℕ) (hv : 5 ∣ v) :
    (a+v*t)^5 ≡ a^5 [MOD 5*v] := by
  obtain ⟨w, rfl⟩ := hv
  let z := 5*w*t
  have he : (a+5*w*t)^5 = a^5 + 5*(5*w)*
      (a^4*t + 2*a^3*t*z + 2*a^2*t*z^2 + a*t*z^3 + w*t^2*z^3) := by
    dsimp [z]
    ring
  rw [he]
  simp [Nat.ModEq]

private theorem precision (a v k t : ℕ) (hv : 5 ∣ v) :
    (a+v*t)^k ≡ a^k [MOD (if 5 ∣ k then 5*v else v)] := by
  split
  · rename_i hk
    obtain ⟨j,rfl⟩ := hk
    rw [pow_mul, pow_mul]
    exact (fifth a v t hv).pow j
  · have hm : a+v*t ≡ a [MOD v] := by simp [Nat.ModEq]
    exact hm.pow k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/08baf0a1e04960435839286f8b07c05b913d4b8f/reductions/oeis-a217157.R1.H1.R2.H2.R1.H1.R1.lean
-- Adapted digit and lifting lemmas to even bases and the improved modulus.
theorem digit_reduce (x i d : ℕ) (hi : i < d) :
    x / 10^i % 10 = (x % 10^d) / 10^i % 10 := by
  have power : 10^d = 10^i * 10^(d-i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
  rw [power, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]

private theorem certify (a v k i t : ℕ)
    (hv : 5 ∣ v)
    (hk : 1 ≤ k ∧ k ≤ 15)
    (hd : 10^(i+2) ∣ 2^k*(if 5 ∣ k then 5*v else v))
    (hs : 10^(i+1) ≤ (2*a)^k)
    (he : (2*a)^k / 10^i % 10 = (2*a)^k / 10^(i+1) % 10) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 15 ∧ HasRepeatedDigit ((2*(a+v*t))^j) := by
  have hc := ((precision a v k t hv).mul_left' (2^k)).of_dvd hd
  rw [← mul_pow, ← mul_pow] at hc
  have hl : i+1 < (Nat.digits 10 ((2*(a+v*t))^k)).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact hs.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.le_add_right a _)) k)
  refine ⟨k,hk.1,hk.2,i,hl,?_⟩
  rw [OMA.R_oeis_a217157_R1.digit_eq _ _ (by omega), OMA.R_oeis_a217157_R1.digit_eq _ _ hl,
    digit_reduce _ i (i+2) (by omega), digit_reduce _ (i+1) (i+2) (by omega), (show (2*(a+v*t))^k % 10^(i+2) = (2*a)^k % 10^(i+2) from hc),
    ← digit_reduce _ i (i+2) (by omega), ← digit_reduce _ (i+1) (i+2) (by omega)]
  exact he

private theorem lift_five (P : ℕ → Prop) (a v t : ℕ)
    (cover : ∀ j : Fin 5, ∀ q : ℕ, P ((a+v*j.val)+(5*v)*q)) : P (a+v*t) := by
  have h := cover ⟨t%5, Nat.mod_lt _ (by decide)⟩ (t/5)
  change P (a + v * (t % 5) + 5 * v * (t / 5)) at h
  rw [show a + v * (t % 5) + 5 * v * (t / 5) = a + v * (t % 5 + 5 * (t / 5)) by ring,
    Nat.mod_add_div] at h
  exact h

private theorem cover_250000000_46036623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(46036623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 46036623 250000000 t
  intro u t
  fin_cases u
  · exact certify 46036623 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (296036623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 546036623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 796036623 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1046036623 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_246036623 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(246036623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 246036623 250000000 t
  intro u t
  fin_cases u
  · exact certify 246036623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 496036623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 746036623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 996036623 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1246036623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_46036623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(46036623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 46036623 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_46036623 h1 t
  · exact certify 96036623 250000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 146036623 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 196036623 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_246036623 t

private theorem cover_250000000_193036623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(193036623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 193036623 250000000 t
  intro u t
  fin_cases u
  · exact certify 193036623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 443036623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 693036623 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 943036623 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (1193036623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_250000000_243036623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(243036623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 243036623 250000000 t
  intro u t
  fin_cases u
  · exact certify 243036623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 493036623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 743036623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (993036623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1243036623 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_43036623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(43036623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 43036623 50000000 t
  intro u t
  fin_cases u
  · exact certify 43036623 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 93036623 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 143036623 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_193036623 h1 t
  · exact cover_250000000_243036623 h1 t

private theorem cover_250000000_183536623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(183536623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 183536623 250000000 t
  intro u t
  fin_cases u
  · exact certify 183536623 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 433536623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 683536623 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (933536623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1183536623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_233536623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(233536623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 233536623 250000000 t
  intro u t
  fin_cases u
  · exact certify 233536623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 483536623 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 733536623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 983536623 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (1233536623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_33536623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(33536623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 33536623 50000000 t
  intro u t
  fin_cases u
  · exact certify 33536623 250000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 83536623 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 133536623 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_183536623 h1 t
  · exact cover_250000000_233536623 h1 t

private theorem cover_250000000_61786623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(61786623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 61786623 250000000 t
  intro u t
  fin_cases u
  · exact certify 61786623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (311786623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h1 (561786623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 811786623 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (1061786623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_250000000_161786623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(161786623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 161786623 250000000 t
  intro u t
  fin_cases u
  · exact certify 161786623 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (411786623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 661786623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 911786623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1161786623 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_211786623 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(211786623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 211786623 250000000 t
  intro u t
  fin_cases u
  · exact certify 211786623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 461786623 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 711786623 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 961786623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1211786623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_11786623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(11786623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 11786623 50000000 t
  intro u t
  fin_cases u
  · exact certify 11786623 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_61786623 h1 t
  · exact certify 111786623 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_161786623 h1 t
  · exact cover_250000000_211786623 t

private theorem cover_250000000_152286623 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(152286623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 152286623 250000000 t
  intro u t
  fin_cases u
  · exact certify 152286623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 402286623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 652286623 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 902286623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1152286623 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_202286623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(202286623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 202286623 250000000 t
  intro u t
  fin_cases u
  · exact certify 202286623 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (452286623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 702286623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 952286623 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1202286623 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_2286623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(2286623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 2286623 50000000 t
  intro u t
  fin_cases u
  · exact certify 2286623 250000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 52286623 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 102286623 250000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_152286623 t
  · exact cover_250000000_202286623 h1 t

private theorem cover_250000000_237286623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(237286623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 237286623 250000000 t
  intro u t
  fin_cases u
  · exact h1 (237286623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 487286623 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 737286623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 987286623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1237286623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_37286623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(37286623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 37286623 50000000 t
  intro u t
  fin_cases u
  · exact certify 37286623 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 87286623 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 137286623 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 187286623 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_237286623 h1 t

private theorem cover_250000000_89286623 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(89286623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 89286623 250000000 t
  intro u t
  fin_cases u
  · exact certify 89286623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 339286623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 589286623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 839286623 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1089286623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_139286623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(139286623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 139286623 250000000 t
  intro u t
  fin_cases u
  · exact certify 139286623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 389286623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 639286623 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (889286623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h1 (1139286623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_39286623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(39286623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 39286623 50000000 t
  intro u t
  fin_cases u
  · exact certify 39286623 250000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_89286623 t
  · exact cover_250000000_139286623 h1 t
  · exact certify 189286623 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 239286623 250000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_74786623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(74786623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 74786623 250000000 t
  intro u t
  fin_cases u
  · exact h1 (74786623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 324786623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 574786623 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 824786623 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1074786623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_174786623 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(174786623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 174786623 250000000 t
  intro u t
  fin_cases u
  · exact certify 174786623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 424786623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 674786623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 924786623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1174786623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_24786623 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(24786623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 24786623 50000000 t
  intro u t
  fin_cases u
  · exact certify 24786623 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_74786623 h1 t
  · exact certify 124786623 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_174786623 t
  · exact certify 224786623 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_120514123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(120514123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 120514123 250000000 t
  intro u t
  fin_cases u
  · exact certify 120514123 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (370514123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 620514123 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (870514123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h1 (1120514123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_250000000_220514123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(220514123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 220514123 250000000 t
  intro u t
  fin_cases u
  · exact certify 220514123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 470514123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 720514123 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 970514123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1220514123 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_20514123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(20514123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 20514123 50000000 t
  intro u t
  fin_cases u
  · exact certify 20514123 250000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 70514123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_120514123 h1 t
  · exact certify 170514123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_220514123 t

private theorem cover_250000000_95514123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(95514123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 95514123 250000000 t
  intro u t
  fin_cases u
  · exact certify 95514123 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 345514123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 595514123 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 845514123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1095514123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_245514123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(245514123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 245514123 250000000 t
  intro u t
  fin_cases u
  · exact h1 (245514123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 495514123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 745514123 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (995514123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1245514123 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_45514123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(45514123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 45514123 50000000 t
  intro u t
  fin_cases u
  · exact certify 45514123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_95514123 t
  · exact certify 145514123 250000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 195514123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_245514123 h1 t

private theorem cover_50000000_13014123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(13014123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 13014123 50000000 t
  intro u t
  fin_cases u
  · exact certify 13014123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 63014123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 113014123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 163014123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 213014123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_143014123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(143014123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 143014123 250000000 t
  intro u t
  fin_cases u
  · exact certify 143014123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (393014123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 643014123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 893014123 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1143014123 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_43014123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(43014123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 43014123 50000000 t
  intro u t
  fin_cases u
  · exact certify 43014123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 93014123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_143014123 h1 t
  · exact certify 193014123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 243014123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_11764123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(11764123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 11764123 50000000 t
  intro u t
  fin_cases u
  · exact certify 11764123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 61764123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 111764123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 161764123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 211764123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_37264123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(37264123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 37264123 50000000 t
  intro u t
  fin_cases u
  · exact certify 37264123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 87264123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 137264123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 187264123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 237264123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_189264123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(189264123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 189264123 250000000 t
  intro u t
  fin_cases u
  · exact certify 189264123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 439264123 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 689264123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 939264123 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1189264123 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_39264123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(39264123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 39264123 50000000 t
  intro u t
  fin_cases u
  · exact certify 39264123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 89264123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 139264123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_189264123 t
  · exact certify 239264123 250000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_24764123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(24764123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 24764123 50000000 t
  intro u t
  fin_cases u
  · exact certify 24764123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 74764123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 124764123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 174764123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 224764123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_7119123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(7119123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 7119123 250000000 t
  intro u t
  fin_cases u
  · exact certify 7119123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 257119123 1250000000 15 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (507119123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 757119123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1007119123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_107119123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(107119123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 107119123 250000000 t
  intro u t
  fin_cases u
  · exact certify 107119123 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (357119123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h1 (607119123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h1 (857119123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1107119123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_7119123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(7119123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 7119123 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_7119123 h1 t
  · exact certify 57119123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_107119123 h1 t
  · exact certify 157119123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 207119123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_14619123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(14619123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 14619123 50000000 t
  intro u t
  fin_cases u
  · exact certify 14619123 250000000 15 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 64619123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 114619123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 164619123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 214619123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_44619123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(44619123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 44619123 250000000 t
  intro u t
  fin_cases u
  · exact h1 (44619123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 294619123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (544619123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h1 (794619123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1044619123 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_144619123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(144619123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 144619123 250000000 t
  intro u t
  fin_cases u
  · exact h1 (144619123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 394619123 1250000000 15 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 644619123 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 894619123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1144619123 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_44619123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(44619123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 44619123 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_44619123 h1 t
  · exact certify 94619123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_144619123 h1 t
  · exact certify 194619123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 244619123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_158369123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(158369123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 158369123 250000000 t
  intro u t
  fin_cases u
  · exact certify 158369123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 408369123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (658369123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 908369123 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1158369123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_8369123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(8369123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 8369123 50000000 t
  intro u t
  fin_cases u
  · exact certify 8369123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 58369123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 108369123 250000000 15 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_158369123 h1 t
  · exact certify 208369123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_79474123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(79474123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 79474123 250000000 t
  intro u t
  fin_cases u
  · exact h1 (79474123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 329474123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 579474123 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (829474123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1079474123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_129474123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(129474123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 129474123 250000000 t
  intro u t
  fin_cases u
  · exact certify 129474123 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 379474123 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 629474123 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 879474123 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1129474123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_229474123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(229474123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 229474123 250000000 t
  intro u t
  fin_cases u
  · exact certify 229474123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 479474123 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 729474123 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (979474123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1229474123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_29474123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(29474123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 29474123 50000000 t
  intro u t
  fin_cases u
  · exact certify 29474123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_79474123 h1 t
  · exact cover_250000000_129474123 t
  · exact certify 179474123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_229474123 h1 t

private theorem cover_250000000_21639123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(21639123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 21639123 250000000 t
  intro u t
  fin_cases u
  · exact certify 21639123 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (271639123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 521639123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 771639123 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (1021639123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_21639123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(21639123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 21639123 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_21639123 h1 t
  · exact certify 71639123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 121639123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 171639123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 221639123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_158639123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(158639123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 158639123 250000000 t
  intro u t
  fin_cases u
  · exact h1 (158639123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h1 (408639123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 658639123 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 908639123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1158639123 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_8639123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(8639123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 8639123 50000000 t
  intro u t
  fin_cases u
  · exact certify 8639123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 58639123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 108639123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_158639123 h1 t
  · exact certify 208639123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_104139123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(104139123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 104139123 250000000 t
  intro u t
  fin_cases u
  · exact certify 104139123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 354139123 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 604139123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 854139123 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1104139123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_4139123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(4139123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 4139123 50000000 t
  intro u t
  fin_cases u
  · exact certify 4139123 250000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 54139123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_104139123 t
  · exact certify 154139123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 204139123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_84139123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(84139123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 84139123 250000000 t
  intro u t
  fin_cases u
  · exact h1 (84139123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 334139123 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (584139123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 834139123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1084139123 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_34139123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(34139123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 34139123 50000000 t
  intro u t
  fin_cases u
  · exact certify 34139123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_84139123 h1 t
  · exact certify 134139123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 184139123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 234139123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_97099123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(97099123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 97099123 250000000 t
  intro u t
  fin_cases u
  · exact certify 97099123 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (347099123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 597099123 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 847099123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1097099123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_147099123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(147099123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 147099123 250000000 t
  intro u t
  fin_cases u
  · exact certify 147099123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (397099123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h1 (647099123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 897099123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1147099123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_47099123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(47099123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 47099123 50000000 t
  intro u t
  fin_cases u
  · exact certify 47099123 250000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_97099123 h1 t
  · exact cover_250000000_147099123 h1 t
  · exact certify 197099123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 247099123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_34599123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(34599123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 34599123 250000000 t
  intro u t
  fin_cases u
  · exact h1 (34599123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 284599123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 534599123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (784599123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1034599123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_34599123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(34599123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 34599123 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_34599123 h1 t
  · exact certify 84599123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 134599123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 184599123 250000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 234599123 250000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_75849123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(75849123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 75849123 250000000 t
  intro u t
  fin_cases u
  · exact certify 75849123 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 325849123 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 575849123 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 825849123 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (1075849123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_250000000_125849123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(125849123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 125849123 250000000 t
  intro u t
  fin_cases u
  · exact certify 125849123 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 375849123 1250000000 15 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 625849123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (875849123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1125849123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_25849123 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(25849123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 25849123 50000000 t
  intro u t
  fin_cases u
  · exact certify 25849123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_75849123 h1 t
  · exact cover_250000000_125849123 h1 t
  · exact certify 175849123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 225849123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_58036623 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(58036623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 58036623 250000000 t
  intro u t
  fin_cases u
  · exact certify 58036623 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 308036623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 558036623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 808036623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1058036623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_108036623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(108036623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 108036623 250000000 t
  intro u t
  fin_cases u
  · exact h2 (108036623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (358036623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 608036623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (858036623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1108036623 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_8036623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(8036623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 8036623 50000000 t
  intro u t
  fin_cases u
  · exact certify 8036623 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_58036623 t
  · exact cover_250000000_108036623 h2 t
  · exact certify 158036623 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 208036623 250000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_58536623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(58536623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 58536623 250000000 t
  intro u t
  fin_cases u
  · exact certify 58536623 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (308536623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 558536623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 808536623 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1058536623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_108536623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(108536623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 108536623 250000000 t
  intro u t
  fin_cases u
  · exact certify 108536623 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 358536623 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (608536623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 858536623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1108536623 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_8536623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(8536623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 8536623 50000000 t
  intro u t
  fin_cases u
  · exact certify 8536623 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_58536623 h2 t
  · exact cover_250000000_108536623 h2 t
  · exact certify 158536623 250000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 208536623 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_43536623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(43536623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 43536623 250000000 t
  intro u t
  fin_cases u
  · exact certify 43536623 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 293536623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (543536623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 793536623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1043536623 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_143536623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(143536623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 143536623 250000000 t
  intro u t
  fin_cases u
  · exact certify 143536623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (393536623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 643536623 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 893536623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1143536623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_43536623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(43536623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 43536623 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_43536623 h2 t
  · exact certify 93536623 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_143536623 h2 t
  · exact certify 193536623 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 243536623 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_26786623 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(26786623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 26786623 50000000 t
  intro u t
  fin_cases u
  · exact certify 26786623 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 76786623 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 126786623 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 176786623 250000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 226786623 250000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_112286623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(112286623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 112286623 250000000 t
  intro u t
  fin_cases u
  · exact certify 112286623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 362286623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 612286623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (862286623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1112286623 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_12286623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(12286623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 12286623 50000000 t
  intro u t
  fin_cases u
  · exact certify 12286623 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 62286623 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_112286623 h2 t
  · exact certify 162286623 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 212286623 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_14286623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(14286623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 14286623 250000000 t
  intro u t
  fin_cases u
  · exact certify 14286623 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (264286623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (514286623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 764286623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1014286623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_214286623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(214286623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 214286623 250000000 t
  intro u t
  fin_cases u
  · exact certify 214286623 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (464286623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 714286623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 964286623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1214286623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_14286623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(14286623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 14286623 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_14286623 h2 t
  · exact certify 64286623 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 114286623 250000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 164286623 250000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_214286623 h2 t

private theorem cover_250000000_99286623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(99286623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 99286623 250000000 t
  intro u t
  fin_cases u
  · exact h2 (99286623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 349286623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 599286623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 849286623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1099286623 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_249286623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(249286623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 249286623 250000000 t
  intro u t
  fin_cases u
  · exact h2 (249286623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 499286623 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (749286623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 999286623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (1249286623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_49286623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(49286623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 49286623 50000000 t
  intro u t
  fin_cases u
  · exact certify 49286623 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_99286623 h2 t
  · exact certify 149286623 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 199286623 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_249286623 h2 t

private theorem cover_250000000_89786623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(89786623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 89786623 250000000 t
  intro u t
  fin_cases u
  · exact certify 89786623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 339786623 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 589786623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 839786623 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (1089786623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_250000000_139786623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(139786623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 139786623 250000000 t
  intro u t
  fin_cases u
  · exact h2 (139786623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 389786623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 639786623 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 889786623 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1139786623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_39786623 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(39786623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 39786623 50000000 t
  intro u t
  fin_cases u
  · exact certify 39786623 250000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_89786623 h2 t
  · exact cover_250000000_139786623 h2 t
  · exact certify 189786623 250000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 239786623 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_225514123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(225514123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 225514123 250000000 t
  intro u t
  fin_cases u
  · exact certify 225514123 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (475514123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 725514123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 975514123 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (1225514123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_25514123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(25514123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 25514123 50000000 t
  intro u t
  fin_cases u
  · exact certify 25514123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 75514123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 125514123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 175514123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_225514123 h2 t

private theorem cover_250000000_18014123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(18014123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 18014123 250000000 t
  intro u t
  fin_cases u
  · exact h2 (18014123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 268014123 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 518014123 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 768014123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (1018014123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_18014123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(18014123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 18014123 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_18014123 h2 t
  · exact certify 68014123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 118014123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 168014123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 218014123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_126764123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(126764123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 126764123 250000000 t
  intro u t
  fin_cases u
  · exact certify 126764123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 376764123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 626764123 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 876764123 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1126764123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_26764123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(26764123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 26764123 50000000 t
  intro u t
  fin_cases u
  · exact certify 26764123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 76764123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_126764123 t
  · exact certify 176764123 250000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 226764123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_12264123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(12264123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 12264123 50000000 t
  intro u t
  fin_cases u
  · exact certify 12264123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 62264123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 112264123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 162264123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 212264123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_64264123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(64264123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 64264123 250000000 t
  intro u t
  fin_cases u
  · exact certify 64264123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 314264123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 564264123 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 814264123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1064264123 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_14264123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(14264123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 14264123 50000000 t
  intro u t
  fin_cases u
  · exact certify 14264123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_64264123 t
  · exact certify 114264123 250000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 164264123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 214264123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_49264123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(49264123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 49264123 250000000 t
  intro u t
  fin_cases u
  · exact certify 49264123 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 299264123 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (549264123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (799264123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1049264123 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_49264123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(49264123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 49264123 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_49264123 h2 t
  · exact certify 99264123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 149264123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 199264123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 249264123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_27119123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(27119123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 27119123 50000000 t
  intro u t
  fin_cases u
  · exact certify 27119123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 77119123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 127119123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 177119123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 227119123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_19619123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(19619123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 19619123 250000000 t
  intro u t
  fin_cases u
  · exact certify 19619123 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 269619123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 519619123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (769619123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1019619123 1250000000 15 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_169619123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(169619123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 169619123 250000000 t
  intro u t
  fin_cases u
  · exact h2 (169619123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 419619123 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (669619123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (919619123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (1169619123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_19619123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(19619123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 19619123 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_19619123 h2 t
  · exact certify 69619123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 119619123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_169619123 h2 t
  · exact certify 219619123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_220869123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(220869123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 220869123 250000000 t
  intro u t
  fin_cases u
  · exact certify 220869123 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 470869123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (720869123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (970869123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1220869123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_20869123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(20869123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 20869123 50000000 t
  intro u t
  fin_cases u
  · exact certify 20869123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 70869123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 120869123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 170869123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_220869123 h2 t

private theorem cover_250000000_141974123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(141974123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 141974123 250000000 t
  intro u t
  fin_cases u
  · exact certify 141974123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (391974123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 641974123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 891974123 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (1141974123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_41974123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(41974123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 41974123 50000000 t
  intro u t
  fin_cases u
  · exact certify 41974123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 91974123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_141974123 h2 t
  · exact certify 191974123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 241974123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_41639123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(41639123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 41639123 250000000 t
  intro u t
  fin_cases u
  · exact certify 41639123 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 291639123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 541639123 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (791639123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1041639123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_41639123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(41639123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 41639123 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_41639123 h2 t
  · exact certify 91639123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 141639123 250000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 191639123 250000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 241639123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_209139123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(209139123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 209139123 250000000 t
  intro u t
  fin_cases u
  · exact certify 209139123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 459139123 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (709139123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 959139123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (1209139123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_9139123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(9139123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 9139123 50000000 t
  intro u t
  fin_cases u
  · exact certify 9139123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 59139123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 109139123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 159139123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_209139123 h2 t

private theorem cover_250000000_107099123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(107099123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 107099123 250000000 t
  intro u t
  fin_cases u
  · exact certify 107099123 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 357099123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 607099123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 857099123 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1107099123 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_7099123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(7099123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 7099123 50000000 t
  intro u t
  fin_cases u
  · exact certify 7099123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 57099123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_107099123 t
  · exact certify 157099123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 207099123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_159599123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(159599123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 159599123 250000000 t
  intro u t
  fin_cases u
  · exact h2 (159599123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 409599123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (659599123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 909599123 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1159599123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_9599123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(9599123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 9599123 50000000 t
  intro u t
  fin_cases u
  · exact certify 9599123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 59599123 250000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 109599123 250000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_159599123 h2 t
  · exact certify 209599123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_44599123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(44599123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 44599123 250000000 t
  intro u t
  fin_cases u
  · exact certify 44599123 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (294599123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 544599123 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 794599123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1044599123 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_44599123 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(44599123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 44599123 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_44599123 h2 t
  · exact certify 94599123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 144599123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 194599123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 244599123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_68036623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(68036623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 68036623 250000000 t
  intro u t
  fin_cases u
  · exact certify 68036623 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 318036623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (568036623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 818036623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1068036623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_118036623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(118036623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 118036623 250000000 t
  intro u t
  fin_cases u
  · exact certify 118036623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (368036623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 618036623 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 868036623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1118036623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_18036623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(18036623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 18036623 50000000 t
  intro u t
  fin_cases u
  · exact certify 18036623 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_68036623 h3 t
  · exact cover_250000000_118036623 h3 t
  · exact certify 168036623 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 218036623 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_18536623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(18536623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 18536623 250000000 t
  intro u t
  fin_cases u
  · exact certify 18536623 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 268536623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 518536623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 768536623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1018536623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_250000000_168536623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(168536623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 168536623 250000000 t
  intro u t
  fin_cases u
  · exact certify 168536623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 418536623 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 668536623 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 918536623 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1168536623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_18536623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(18536623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 18536623 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_18536623 h3 t
  · exact certify 68536623 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 118536623 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_168536623 h3 t
  · exact certify 218536623 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_1786623 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(1786623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 1786623 50000000 t
  intro u t
  fin_cases u
  · exact certify 1786623 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 51786623 250000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 101786623 250000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 151786623 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 201786623 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_36786623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(36786623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 36786623 250000000 t
  intro u t
  fin_cases u
  · exact certify 36786623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 286786623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 536786623 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 786786623 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1036786623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_250000000_86786623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(86786623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 86786623 250000000 t
  intro u t
  fin_cases u
  · exact certify 86786623 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 336786623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 586786623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (836786623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1086786623 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_186786623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(186786623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 186786623 250000000 t
  intro u t
  fin_cases u
  · exact certify 186786623 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (436786623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 686786623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (936786623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (1186786623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_36786623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(36786623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 36786623 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_36786623 h3 t
  · exact cover_250000000_86786623 h3 t
  · exact certify 136786623 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_186786623 h3 t
  · exact certify 236786623 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_27286623 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(27286623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 27286623 250000000 t
  intro u t
  fin_cases u
  · exact certify 27286623 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 277286623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 527286623 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 777286623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1027286623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_77286623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(77286623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 77286623 250000000 t
  intro u t
  fin_cases u
  · exact certify 77286623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 327286623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 577286623 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 827286623 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1077286623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_27286623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(27286623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 27286623 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_27286623 t
  · exact cover_250000000_77286623 h3 t
  · exact certify 127286623 250000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 177286623 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 227286623 250000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_124286623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(124286623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 124286623 250000000 t
  intro u t
  fin_cases u
  · exact h3 (124286623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 374286623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (624286623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 874286623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1124286623 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_224286623 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(224286623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 224286623 250000000 t
  intro u t
  fin_cases u
  · exact certify 224286623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 474286623 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 724286623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 974286623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1224286623 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_24286623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(24286623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 24286623 50000000 t
  intro u t
  fin_cases u
  · exact certify 24286623 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 74286623 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_124286623 h3 t
  · exact certify 174286623 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_224286623 t

private theorem cover_250000000_14786623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(14786623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 14786623 250000000 t
  intro u t
  fin_cases u
  · exact certify 14786623 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 264786623 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 514786623 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (764786623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1014786623 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_214786623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(214786623+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 214786623 250000000 t
  intro u t
  fin_cases u
  · exact certify 214786623 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (464786623+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 714786623 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 964786623 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1214786623 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_14786623 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(14786623+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 14786623 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_14786623 h3 t
  · exact certify 64786623 250000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 114786623 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 164786623 250000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_214786623 h3 t

private theorem cover_250000000_100514123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(100514123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 100514123 250000000 t
  intro u t
  fin_cases u
  · exact certify 100514123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 350514123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (600514123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 850514123 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1100514123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_514123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(514123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 514123 50000000 t
  intro u t
  fin_cases u
  · exact certify 514123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 50514123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_100514123 h3 t
  · exact certify 150514123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 200514123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_30514123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(30514123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 30514123 50000000 t
  intro u t
  fin_cases u
  · exact certify 30514123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 80514123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 130514123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 180514123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 230514123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_58014123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(58014123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 58014123 250000000 t
  intro u t
  fin_cases u
  · exact h3 (58014123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 308014123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (558014123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (808014123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1058014123 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_158014123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(158014123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 158014123 250000000 t
  intro u t
  fin_cases u
  · exact certify 158014123 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 408014123 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 658014123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 908014123 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1158014123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_8014123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(8014123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 8014123 50000000 t
  intro u t
  fin_cases u
  · exact certify 8014123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_58014123 h3 t
  · exact certify 108014123 250000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_158014123 t
  · exact certify 208014123 250000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_38014123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(38014123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 38014123 50000000 t
  intro u t
  fin_cases u
  · exact certify 38014123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 88014123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 138014123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 188014123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 238014123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_1764123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(1764123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 1764123 250000000 t
  intro u t
  fin_cases u
  · exact certify 1764123 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 251764123 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 501764123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 751764123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1001764123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_1764123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(1764123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 1764123 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_1764123 t
  · exact certify 51764123 250000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 101764123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 151764123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 201764123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_36764123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(36764123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 36764123 50000000 t
  intro u t
  fin_cases u
  · exact certify 36764123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 86764123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 136764123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 186764123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 236764123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_174264123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(174264123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 174264123 250000000 t
  intro u t
  fin_cases u
  · exact h3 (174264123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 424264123 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 674264123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 924264123 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1174264123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_24264123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(24264123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 24264123 50000000 t
  intro u t
  fin_cases u
  · exact certify 24264123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 74264123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 124264123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_174264123 h3 t
  · exact certify 224264123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_2119123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(2119123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 2119123 50000000 t
  intro u t
  fin_cases u
  · exact certify 2119123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 52119123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 102119123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 152119123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 202119123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_132119123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(132119123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 132119123 250000000 t
  intro u t
  fin_cases u
  · exact certify 132119123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 382119123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 632119123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 882119123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1132119123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_250000000_232119123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(232119123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 232119123 250000000 t
  intro u t
  fin_cases u
  · exact h3 (232119123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 482119123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 732119123 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (982119123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (1232119123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_32119123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(32119123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 32119123 50000000 t
  intro u t
  fin_cases u
  · exact certify 32119123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 82119123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_132119123 h3 t
  · exact certify 182119123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_232119123 h3 t

private theorem cover_50000000_39619123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(39619123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 39619123 50000000 t
  intro u t
  fin_cases u
  · exact certify 39619123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 89619123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 139619123 250000000 15 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 189619123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 239619123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_95869123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(95869123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 95869123 250000000 t
  intro u t
  fin_cases u
  · exact h3 (95869123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (345869123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 595869123 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 845869123 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1095869123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_45869123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(45869123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 45869123 50000000 t
  intro u t
  fin_cases u
  · exact certify 45869123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_95869123 h3 t
  · exact certify 145869123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 195869123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 245869123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_4474123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(4474123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 4474123 250000000 t
  intro u t
  fin_cases u
  · exact certify 4474123 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 254474123 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 504474123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 754474123 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1004474123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_104474123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(104474123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 104474123 250000000 t
  intro u t
  fin_cases u
  · exact certify 104474123 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (354474123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 604474123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 854474123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1104474123 1250000000 8 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_204474123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(204474123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 204474123 250000000 t
  intro u t
  fin_cases u
  · exact h3 (204474123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 454474123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (704474123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 954474123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1204474123 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_4474123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(4474123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 4474123 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_4474123 t
  · exact certify 54474123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_104474123 h3 t
  · exact certify 154474123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_204474123 h3 t

private theorem cover_250000000_146639123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(146639123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 146639123 250000000 t
  intro u t
  fin_cases u
  · exact certify 146639123 1250000000 9 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (396639123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 646639123 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (896639123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (1146639123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_46639123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(46639123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 46639123 50000000 t
  intro u t
  fin_cases u
  · exact certify 46639123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 96639123 250000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_146639123 h3 t
  · exact certify 196639123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 246639123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_33639123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(33639123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 33639123 250000000 t
  intro u t
  fin_cases u
  · exact certify 33639123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 283639123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 533639123 1250000000 10 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (783639123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (1033639123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50000000_33639123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(33639123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 33639123 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_33639123 h3 t
  · exact certify 83639123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 133639123 250000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 183639123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 233639123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_229139123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(229139123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 229139123 250000000 t
  intro u t
  fin_cases u
  · exact certify 229139123 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (479139123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 729139123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 979139123 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1229139123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_29139123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(29139123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 29139123 50000000 t
  intro u t
  fin_cases u
  · exact certify 29139123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 79139123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 129139123 250000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 179139123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_229139123 h3 t

private theorem cover_250000000_232099123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(232099123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 232099123 250000000 t
  intro u t
  fin_cases u
  · exact certify 232099123 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 482099123 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 732099123 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 982099123 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1232099123 1250000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_32099123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(32099123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 32099123 50000000 t
  intro u t
  fin_cases u
  · exact certify 32099123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 82099123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 132099123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 182099123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_232099123 t

private theorem cover_250000000_169599123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(169599123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 169599123 250000000 t
  intro u t
  fin_cases u
  · exact certify 169599123 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 419599123 1250000000 14 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 669599123 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (919599123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1169599123 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_19599123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(19599123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 19599123 50000000 t
  intro u t
  fin_cases u
  · exact certify 19599123 250000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 69599123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 119599123 250000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_169599123 h3 t
  · exact certify 219599123 250000000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_849123 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(849123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 849123 250000000 t
  intro u t
  fin_cases u
  · exact certify 849123 1250000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 250849123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 500849123 1250000000 6 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 750849123 1250000000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1000849123 1250000000 15 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_250000000_200849123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(200849123+250000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 200849123 250000000 t
  intro u t
  fin_cases u
  · exact certify 200849123 1250000000 12 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (450849123+1250000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 700849123 1250000000 11 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 950849123 1250000000 13 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1200849123 1250000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_50000000_849123 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*(849123+50000000*t))^k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((2*m)^k)) 849123 50000000 t
  intro u t
  fin_cases u
  · exact cover_250000000_849123 t
  · exact certify 50849123 250000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 100849123 250000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 150849123 250000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_250000000_200849123 h3 t

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a217157_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 n _ hn
  have eq := Nat.mod_add_div n 100000000
  rw [← eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e]
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_46036623 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_8036623 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_18036623 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_43036623 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_8536623 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_18536623 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_33536623 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_43536623 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_1786623 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_11786623 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_26786623 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_36786623 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_2286623 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_12286623 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_27286623 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_37286623 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_14286623 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_24286623 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_39286623 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_49286623 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_14786623 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_24786623 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_39786623 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_514123 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_20514123 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_25514123 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_30514123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_45514123 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using certify 1014123 50000000 5 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using certify 26014123 50000000 5 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using certify 22514123 50000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using certify 47514123 50000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_8014123 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_13014123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_18014123 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_38014123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_43014123 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using certify 13514123 50000000 5 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_1764123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_11764123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_26764123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_36764123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using certify 7264123 50000000 5 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_12264123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using certify 32264123 50000000 5 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_37264123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_14264123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_24264123 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_39264123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_49264123 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using certify 19764123 50000000 5 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_24764123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using certify 44764123 50000000 5 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_2119123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_7119123 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_27119123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_32119123 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_14619123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_19619123 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_39619123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_44619123 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_20869123 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_45869123 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_8369123 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_41974123 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_4474123 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_29474123 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using certify 639123 50000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using certify 25639123 50000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_21639123 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_41639123 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_46639123 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using certify 13139123 50000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using certify 38139123 50000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using certify 3639123 50000000 5 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_8639123 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using certify 28639123 50000000 5 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_33639123 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_4139123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_9139123 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_29139123 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_34139123 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_7099123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_32099123 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_47099123 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_9599123 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_19599123 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_34599123 h1 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_44599123 h2 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_849123 h3 (n/100000000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_50000000_25849123 h1 (n/100000000)

end OMA.R_oeis_a217157_R1_H1_R1_H2_R1_H4_R1
