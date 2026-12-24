import OMAReductions.R_oeis_a217157_R1_H1_R1_H2_R1

-- Reduction oeis-a217157.R1.H1.R1.H2.R1.H2.R1 of step oeis-a217157.R1.H1.R1.H2.R1.H2
-- Credit: @k-karthik-pai

namespace OMA.R_oeis_a217157_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)

-- Split n modulo 10^9. For k = 10 we can use one further digit
-- since (a + v*t)^10 agrees with a^10 modulo 10*v when 10 divides v.
-- Each of the three hypotheses keeps the surviving residues for
-- one original ending, respectively 126, 203 and 209.
def H1 : Prop := ∀ m : ℕ, m % 1000000000 ∈ ([75403126, 85403126, 97903126, 137903126, 147903126, 160403126, 207278126, 210403126, 247278126, 272903126, 325403126, 347903126, 387903126, 397903126, 410403126, 450403126, 457278126, 460403126, 472903126, 497278126, 575403126, 585403126, 597903126, 637903126, 647903126, 707278126, 710403126, 747278126, 825403126, 835403126, 847903126, 897903126, 910403126, 950403126, 957278126, 960403126, 972903126] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)

def H2 : Prop := ∀ m : ℕ, m % 1000000000 ∈ ([790203, 6464203, 13464203, 13790203, 31916203, 36864203, 41714203, 73416203, 80714203, 103964203, 123964203, 131416203, 141916203, 145916203, 178464203, 186864203, 193464203, 198464203, 203790203, 203964203, 213464203, 213790203, 239416203, 245916203, 259416203, 262616203, 263964203, 273964203, 278464203, 285916203, 286864203, 295230203, 295916203, 303964203, 320790203, 323416203, 323964203, 341714203, 341916203, 359416203, 373964203, 375790203, 379416203, 380714203, 385916203, 398464203, 403790203, 421916203, 453416203, 456464203, 462616203, 486864203, 493464203, 495230203, 503964203, 513464203, 523964203, 536864203, 538464203, 539416203, 541714203, 541916203, 575790203, 580714203, 585916203, 603964203, 606464203, 631416203, 635790203, 645916203, 678464203, 693464203, 706464203, 713790203, 720790203, 721416203, 731416203, 739416203, 745230203, 759416203, 785916203, 823416203, 825790203, 829416203, 831416203, 831916203, 845916203, 851864203, 859416203, 863964203, 878464203, 879416203, 893464203, 895916203, 903790203, 903964203, 923416203, 923964203, 941714203, 945916203, 953964203, 965790203, 986864203] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)

def H3 : Prop := ∀ m : ℕ, m % 1000000000 ∈ ([1831209, 30421209, 68131209, 78131209, 80421209, 80831209, 180421209, 180831209, 210421209, 230831209, 268131209, 280831209, 313261209, 340831209, 368131209, 378421209, 410421209, 456831209, 568131209, 578131209, 578421209, 580831209, 630831209, 680421209, 680831209, 703261209, 710421209, 713261209, 756831209, 780421209, 780831209, 830421209, 860421209, 878421209, 903261209, 910421209, 930421209] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)

private theorem precision (a v k t : ℕ) (hv : 10 ∣ v) :
    (a+v*t)^k ≡ a^k [MOD (if k = 10 then 10*v else v)] := by
  split
  · rename_i hk
    subst k
    obtain ⟨w, rfl⟩ := hv
    let z := 10*w*t
    have he : (a+10*w*t)^10 = a^10 + 10*(10*w)*
        (a^9*t + w*t^2*(45*a^8 + 120*a^7*z + 210*a^6*z^2 + 252*a^5*z^3 +
          210*a^4*z^4 + 120*a^3*z^5 + 45*a^2*z^6 + 10*a*z^7 + z^8)) := by
      dsimp [z]
      ring
    rw [he]
    simp [Nat.ModEq]
  · have hm : a+v*t ≡ a [MOD v] := by simp [Nat.ModEq]
    exact hm.pow k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/08baf0a1e04960435839286f8b07c05b913d4b8f/reductions/oeis-a217157.R1.H1.R2.H2.R1.H1.R1.lean
-- Adapted digit and lifting lemmas for ten lifts and tenth-power precision.
theorem digit_reduce (x i d : ℕ) (hi : i < d) :
    x / 10^i % 10 = (x % 10^d) / 10^i % 10 := by
  have power : 10^d = 10^i * 10^(d-i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
  rw [power, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]

private theorem certify (a v k i t : ℕ)
    (hv : 10 ∣ v)
    (hk : 1 ≤ k ∧ k ≤ 15)
    (hd : 10^(i+2) ∣ (if k = 10 then 10*v else v))
    (hs : 10^(i+1) ≤ a^k)
    (he : a^k / 10^i % 10 = a^k / 10^(i+1) % 10) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 15 ∧ HasRepeatedDigit ((a+v*t)^j) := by
  have hc := (precision a v k t hv).of_dvd hd
  have hl : i+1 < (Nat.digits 10 ((a+v*t)^k)).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact hs.trans (Nat.pow_le_pow_left (Nat.le_add_right a _) k)
  refine ⟨k,hk.1,hk.2,i,hl,?_⟩
  rw [OMA.R_oeis_a217157_R1.digit_eq _ _ (by omega), OMA.R_oeis_a217157_R1.digit_eq _ _ hl,
    digit_reduce _ i (i+2) (by omega), digit_reduce _ (i+1) (i+2) (by omega), (show (a+v*t)^k % 10^(i+2) = a^k % 10^(i+2) from hc),
    ← digit_reduce _ i (i+2) (by omega), ← digit_reduce _ (i+1) (i+2) (by omega)]
  exact he

private theorem lift_ten (P : ℕ → Prop) (a v t : ℕ)
    (cover : ∀ j : Fin 10, ∀ q : ℕ, P ((a+v*j.val)+(10*v)*q)) : P (a+v*t) := by
  have h := cover ⟨t%10, Nat.mod_lt _ (by decide)⟩ (t/10)
  change P (a + v * (t % 10) + 10 * v * (t / 10)) at h
  rw [show a + v * (t % 10) + 10 * v * (t / 10) = a + v * (t % 10 + 10 * (t / 10)) by ring,
    Nat.mod_add_div] at h
  exact h

private theorem cover_403126 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((403126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 403126 100000000 t
  intro u t
  fin_cases u
  · exact certify 403126 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 100403126 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 200403126 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 300403126 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 400403126 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 500403126 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 600403126 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 700403126 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 800403126 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 900403126 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_10403126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((10403126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 10403126 100000000 t
  intro u t
  fin_cases u
  · exact certify 10403126 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 110403126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (210403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 310403126 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (410403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 510403126 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 610403126 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (710403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 810403126 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (910403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_50403126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((50403126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 50403126 100000000 t
  intro u t
  fin_cases u
  · exact certify 50403126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 150403126 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 250403126 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 350403126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (450403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 550403126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 650403126 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 750403126 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 850403126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (950403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_60403126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((60403126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 60403126 100000000 t
  intro u t
  fin_cases u
  · exact certify 60403126 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (160403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 260403126 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 360403126 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (460403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 560403126 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 660403126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 760403126 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 860403126 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (960403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_25403126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((25403126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 25403126 100000000 t
  intro u t
  fin_cases u
  · exact certify 25403126 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 125403126 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 225403126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (325403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 425403126 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 525403126 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 625403126 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 725403126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (825403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 925403126 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_35403126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((35403126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 35403126 100000000 t
  intro u t
  fin_cases u
  · exact certify 35403126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 135403126 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 235403126 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 335403126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 435403126 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 535403126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 635403126 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 735403126 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (835403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 935403126 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_75403126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((75403126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 75403126 100000000 t
  intro u t
  fin_cases u
  · exact h (75403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 175403126 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 275403126 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 375403126 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 475403126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (575403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 675403126 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 775403126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 875403126 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 975403126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_85403126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((85403126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 85403126 100000000 t
  intro u t
  fin_cases u
  · exact h (85403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 185403126 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 285403126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 385403126 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 485403126 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (585403126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 685403126 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 785403126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 885403126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 985403126 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_12903126 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((12903126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 12903126 100000000 t
  intro u t
  fin_cases u
  · exact certify 12903126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 112903126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 212903126 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 312903126 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 412903126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 512903126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 612903126 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 712903126 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 812903126 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 912903126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_62903126 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((62903126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 62903126 100000000 t
  intro u t
  fin_cases u
  · exact certify 62903126 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 162903126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 262903126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 362903126 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 462903126 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 562903126 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 662903126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 762903126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 862903126 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 962903126 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_72903126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((72903126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 72903126 100000000 t
  intro u t
  fin_cases u
  · exact certify 72903126 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 172903126 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (272903126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 372903126 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (472903126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 572903126 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 672903126 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 772903126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 872903126 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (972903126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_37903126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((37903126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 37903126 100000000 t
  intro u t
  fin_cases u
  · exact certify 37903126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (137903126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 237903126 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 337903126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 437903126 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 537903126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (637903126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 737903126 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 837903126 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 937903126 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_47903126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((47903126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 47903126 100000000 t
  intro u t
  fin_cases u
  · exact certify 47903126 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (147903126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 247903126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (347903126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 447903126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 547903126 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (647903126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 747903126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (847903126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 947903126 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_87903126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((87903126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 87903126 100000000 t
  intro u t
  fin_cases u
  · exact certify 87903126 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 187903126 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 287903126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (387903126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 487903126 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 587903126 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 687903126 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 787903126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 887903126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 987903126 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_97903126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((97903126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 97903126 100000000 t
  intro u t
  fin_cases u
  · exact h (97903126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 197903126 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 297903126 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (397903126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 497903126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (597903126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 697903126 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 797903126 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (897903126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 997903126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_7278126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((7278126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 7278126 100000000 t
  intro u t
  fin_cases u
  · exact certify 7278126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 107278126 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (207278126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 307278126 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 407278126 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 507278126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 607278126 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (707278126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 807278126 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 907278126 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_47278126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((47278126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 47278126 100000000 t
  intro u t
  fin_cases u
  · exact certify 47278126 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 147278126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (247278126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 347278126 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 447278126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 547278126 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 647278126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (747278126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 847278126 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 947278126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_57278126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((57278126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 57278126 100000000 t
  intro u t
  fin_cases u
  · exact certify 57278126 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 157278126 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 257278126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 357278126 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (457278126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 557278126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 657278126 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 757278126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 857278126 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (957278126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_97278126 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((97278126+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 97278126 100000000 t
  intro u t
  fin_cases u
  · exact certify 97278126 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 197278126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 297278126 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 397278126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (497278126+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 597278126 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 697278126 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 797278126 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 897278126 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 997278126 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_45230203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((45230203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 45230203 100000000 t
  intro u t
  fin_cases u
  · exact certify 45230203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 145230203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 245230203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 345230203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 445230203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 545230203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 645230203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (745230203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 845230203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 945230203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_95230203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((95230203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 95230203 100000000 t
  intro u t
  fin_cases u
  · exact certify 95230203 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 195230203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (295230203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 395230203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (495230203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 595230203 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 695230203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 795230203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 895230203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 995230203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_790203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((790203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 790203 100000000 t
  intro u t
  fin_cases u
  · exact h (790203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 100790203 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 200790203 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 300790203 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 400790203 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 500790203 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 600790203 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 700790203 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 800790203 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 900790203 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_20790203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((20790203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 20790203 100000000 t
  intro u t
  fin_cases u
  · exact certify 20790203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 120790203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 220790203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (320790203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 420790203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 520790203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 620790203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (720790203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 820790203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 920790203 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_3790203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((3790203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 3790203 100000000 t
  intro u t
  fin_cases u
  · exact certify 3790203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 103790203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (203790203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 303790203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (403790203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 503790203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 603790203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 703790203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 803790203 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (903790203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_13790203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((13790203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 13790203 100000000 t
  intro u t
  fin_cases u
  · exact h (13790203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 113790203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (213790203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 313790203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 413790203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 513790203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 613790203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (713790203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 813790203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 913790203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_63790203 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((63790203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 63790203 100000000 t
  intro u t
  fin_cases u
  · exact certify 63790203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 163790203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 263790203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 363790203 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 463790203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 563790203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 663790203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 763790203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 863790203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 963790203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_25790203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((25790203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 25790203 100000000 t
  intro u t
  fin_cases u
  · exact certify 25790203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 125790203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 225790203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 325790203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 425790203 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 525790203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 625790203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 725790203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (825790203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 925790203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_35790203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((35790203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 35790203 100000000 t
  intro u t
  fin_cases u
  · exact certify 35790203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 135790203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 235790203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 335790203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 435790203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 535790203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (635790203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 735790203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 835790203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 935790203 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_65790203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((65790203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 65790203 100000000 t
  intro u t
  fin_cases u
  · exact certify 65790203 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 165790203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 265790203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 365790203 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 465790203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 565790203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 665790203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 765790203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 865790203 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (965790203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_75790203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((75790203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 75790203 100000000 t
  intro u t
  fin_cases u
  · exact certify 75790203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 175790203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 275790203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (375790203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 475790203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (575790203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 675790203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 775790203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 875790203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 975790203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_80714203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((80714203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 80714203 100000000 t
  intro u t
  fin_cases u
  · exact h (80714203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 180714203 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 280714203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (380714203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 480714203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (580714203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 680714203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 780714203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 880714203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 980714203 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_41714203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((41714203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 41714203 100000000 t
  intro u t
  fin_cases u
  · exact h (41714203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 141714203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 241714203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (341714203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 441714203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (541714203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 641714203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 741714203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 841714203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (941714203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_13464203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((13464203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 13464203 100000000 t
  intro u t
  fin_cases u
  · exact h (13464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 113464203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (213464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 313464203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 413464203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (513464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 613464203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 713464203 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 813464203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 913464203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_93464203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((93464203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 93464203 100000000 t
  intro u t
  fin_cases u
  · exact certify 93464203 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (193464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 293464203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 393464203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (493464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 593464203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (693464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 793464203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (893464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 993464203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_6464203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((6464203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 6464203 100000000 t
  intro u t
  fin_cases u
  · exact h (6464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 106464203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 206464203 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 306464203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 406464203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 506464203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (606464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (706464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 806464203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 906464203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_56464203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((56464203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 56464203 100000000 t
  intro u t
  fin_cases u
  · exact certify 56464203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 156464203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 256464203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 356464203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (456464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 556464203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 656464203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 756464203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 856464203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 956464203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_28464203 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((28464203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 28464203 100000000 t
  intro u t
  fin_cases u
  · exact certify 28464203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 128464203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 228464203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 328464203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 428464203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 528464203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 628464203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 728464203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 828464203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 928464203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_38464203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((38464203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 38464203 100000000 t
  intro u t
  fin_cases u
  · exact certify 38464203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 138464203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 238464203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 338464203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 438464203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (538464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 638464203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 738464203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 838464203 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 938464203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_78464203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((78464203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 78464203 100000000 t
  intro u t
  fin_cases u
  · exact certify 78464203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (178464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (278464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 378464203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 478464203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 578464203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (678464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 778464203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (878464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 978464203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_98464203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((98464203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 98464203 100000000 t
  intro u t
  fin_cases u
  · exact certify 98464203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (198464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 298464203 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (398464203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 498464203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 598464203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 698464203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 798464203 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 898464203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 998464203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51864203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((51864203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 51864203 100000000 t
  intro u t
  fin_cases u
  · exact certify 51864203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 151864203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 251864203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 351864203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 451864203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 551864203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 651864203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 751864203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (851864203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 951864203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_36864203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((36864203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 36864203 100000000 t
  intro u t
  fin_cases u
  · exact h (36864203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 136864203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 236864203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 336864203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 436864203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (536864203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 636864203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 736864203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 836864203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 936864203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_86864203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((86864203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 86864203 100000000 t
  intro u t
  fin_cases u
  · exact certify 86864203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (186864203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (286864203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 386864203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (486864203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 586864203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 686864203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 786864203 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 886864203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (986864203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_3964203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((3964203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 3964203 100000000 t
  intro u t
  fin_cases u
  · exact certify 3964203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (103964203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (203964203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (303964203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 403964203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (503964203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (603964203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 703964203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 803964203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (903964203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_23964203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((23964203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 23964203 100000000 t
  intro u t
  fin_cases u
  · exact certify 23964203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (123964203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 223964203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (323964203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 423964203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (523964203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 623964203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 723964203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 823964203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (923964203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_53964203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((53964203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 53964203 100000000 t
  intro u t
  fin_cases u
  · exact certify 53964203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 153964203 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 253964203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 353964203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 453964203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 553964203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 653964203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 753964203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 853964203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (953964203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_63964203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((63964203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 63964203 100000000 t
  intro u t
  fin_cases u
  · exact certify 63964203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 163964203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (263964203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 363964203 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 463964203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 563964203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 663964203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 763964203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (863964203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 963964203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_73964203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((73964203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 73964203 100000000 t
  intro u t
  fin_cases u
  · exact certify 73964203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 173964203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (273964203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (373964203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 473964203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 573964203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 673964203 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 773964203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 873964203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 973964203 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_21416203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((21416203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 21416203 100000000 t
  intro u t
  fin_cases u
  · exact certify 21416203 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 121416203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 221416203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 321416203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 421416203 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 521416203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 621416203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (721416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 821416203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 921416203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_31416203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((31416203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 31416203 100000000 t
  intro u t
  fin_cases u
  · exact certify 31416203 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (131416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 231416203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 331416203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 431416203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 531416203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (631416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (731416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (831416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 931416203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_23416203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((23416203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 23416203 100000000 t
  intro u t
  fin_cases u
  · exact certify 23416203 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 123416203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 223416203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (323416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 423416203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 523416203 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 623416203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 723416203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (823416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (923416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_53416203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((53416203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 53416203 100000000 t
  intro u t
  fin_cases u
  · exact certify 53416203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 153416203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 253416203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 353416203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (453416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 553416203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 653416203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 753416203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 853416203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 953416203 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_73416203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((73416203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 73416203 100000000 t
  intro u t
  fin_cases u
  · exact h (73416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 173416203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 273416203 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 373416203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 473416203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 573416203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 673416203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 773416203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 873416203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 973416203 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_29416203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((29416203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 29416203 100000000 t
  intro u t
  fin_cases u
  · exact certify 29416203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 129416203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 229416203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 329416203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 429416203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 529416203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 629416203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 729416203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (829416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 929416203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_39416203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((39416203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 39416203 100000000 t
  intro u t
  fin_cases u
  · exact certify 39416203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 139416203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (239416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 339416203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 439416203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (539416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 639416203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (739416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 839416203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 939416203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_59416203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((59416203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 59416203 100000000 t
  intro u t
  fin_cases u
  · exact certify 59416203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 159416203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (259416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (359416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 459416203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 559416203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 659416203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (759416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (859416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 959416203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_79416203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((79416203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 79416203 100000000 t
  intro u t
  fin_cases u
  · exact certify 79416203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 179416203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 279416203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (379416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 479416203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 579416203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 679416203 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 779416203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (879416203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 979416203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_62616203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((62616203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 62616203 100000000 t
  intro u t
  fin_cases u
  · exact certify 62616203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 162616203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (262616203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 362616203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (462616203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 562616203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 662616203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 762616203 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 862616203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 962616203 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_21916203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((21916203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 21916203 100000000 t
  intro u t
  fin_cases u
  · exact certify 21916203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 121916203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 221916203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 321916203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (421916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 521916203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 621916203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 721916203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 821916203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 921916203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_31916203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((31916203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 31916203 100000000 t
  intro u t
  fin_cases u
  · exact h (31916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 131916203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 231916203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 331916203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 431916203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 531916203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 631916203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 731916203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (831916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 931916203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_41916203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((41916203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 41916203 100000000 t
  intro u t
  fin_cases u
  · exact certify 41916203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (141916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 241916203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (341916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 441916203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (541916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 641916203 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 741916203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 841916203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 941916203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_81916203 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((81916203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 81916203 100000000 t
  intro u t
  fin_cases u
  · exact certify 81916203 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 181916203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 281916203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 381916203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 481916203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 581916203 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 681916203 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 781916203 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 881916203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 981916203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_45916203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((45916203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 45916203 100000000 t
  intro u t
  fin_cases u
  · exact certify 45916203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (145916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (245916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 345916203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 445916203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 545916203 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (645916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 745916203 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (845916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (945916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_85916203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((85916203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 85916203 100000000 t
  intro u t
  fin_cases u
  · exact certify 85916203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 185916203 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (285916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (385916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 485916203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (585916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 685916203 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (785916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 885916203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 985916203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_95916203 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((95916203+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 95916203 100000000 t
  intro u t
  fin_cases u
  · exact certify 95916203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 195916203 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (295916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 395916203 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 495916203 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 595916203 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 695916203 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 795916203 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (895916203+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 995916203 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_421209 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((421209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 421209 100000000 t
  intro u t
  fin_cases u
  · exact certify 421209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 100421209 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 200421209 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 300421209 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 400421209 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 500421209 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 600421209 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 700421209 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 800421209 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 900421209 1000000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_10421209 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((10421209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 10421209 100000000 t
  intro u t
  fin_cases u
  · exact certify 10421209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 110421209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (210421209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 310421209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (410421209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 510421209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 610421209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (710421209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 810421209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (910421209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_30421209 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((30421209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 30421209 100000000 t
  intro u t
  fin_cases u
  · exact h (30421209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 130421209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 230421209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 330421209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 430421209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 530421209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 630421209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 730421209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (830421209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (930421209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_60421209 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((60421209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 60421209 100000000 t
  intro u t
  fin_cases u
  · exact certify 60421209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 160421209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 260421209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 360421209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 460421209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 560421209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 660421209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 760421209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (860421209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 960421209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_80421209 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((80421209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 80421209 100000000 t
  intro u t
  fin_cases u
  · exact h (80421209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (180421209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 280421209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 380421209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 480421209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 580421209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (680421209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (780421209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 880421209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 980421209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_15421209 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((15421209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 15421209 100000000 t
  intro u t
  fin_cases u
  · exact certify 15421209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 115421209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 215421209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 315421209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 415421209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 515421209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 615421209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 715421209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 815421209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 915421209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_35421209 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((35421209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 35421209 100000000 t
  intro u t
  fin_cases u
  · exact certify 35421209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 135421209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 235421209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 335421209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 435421209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 535421209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 635421209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 735421209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 835421209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 935421209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_58421209 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((58421209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 58421209 100000000 t
  intro u t
  fin_cases u
  · exact certify 58421209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 158421209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 258421209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 358421209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 458421209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 558421209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 658421209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 758421209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 858421209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 958421209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_78421209 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((78421209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 78421209 100000000 t
  intro u t
  fin_cases u
  · exact certify 78421209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 178421209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 278421209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (378421209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 478421209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (578421209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 678421209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 778421209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (878421209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 978421209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_68131209 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((68131209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 68131209 100000000 t
  intro u t
  fin_cases u
  · exact h (68131209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 168131209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (268131209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (368131209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 468131209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (568131209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 668131209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 768131209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 868131209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 968131209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_78131209 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((78131209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 78131209 100000000 t
  intro u t
  fin_cases u
  · exact h (78131209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 178131209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 278131209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 378131209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 478131209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (578131209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 678131209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 778131209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 878131209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 978131209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_30831209 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((30831209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 30831209 100000000 t
  intro u t
  fin_cases u
  · exact certify 30831209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 130831209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (230831209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 330831209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 430831209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 530831209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (630831209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 730831209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 830831209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 930831209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_40831209 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((40831209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 40831209 100000000 t
  intro u t
  fin_cases u
  · exact certify 40831209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 140831209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 240831209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (340831209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 440831209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 540831209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 640831209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 740831209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 840831209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 940831209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_80831209 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((80831209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 80831209 100000000 t
  intro u t
  fin_cases u
  · exact h (80831209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (180831209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (280831209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 380831209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 480831209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (580831209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (680831209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (780831209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 880831209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 980831209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1831209 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((1831209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 1831209 100000000 t
  intro u t
  fin_cases u
  · exact h (1831209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 101831209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 201831209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 301831209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 401831209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 501831209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 601831209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 701831209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 801831209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 901831209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_56831209 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((56831209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 56831209 100000000 t
  intro u t
  fin_cases u
  · exact certify 56831209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 156831209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 256831209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 356831209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (456831209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 556831209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 656831209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (756831209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 856831209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 956831209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_3261209 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((3261209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 3261209 100000000 t
  intro u t
  fin_cases u
  · exact certify 3261209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 103261209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 203261209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 303261209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 403261209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 503261209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 603261209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (703261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 803261209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (903261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_13261209 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((13261209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 13261209 100000000 t
  intro u t
  fin_cases u
  · exact certify 13261209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 113261209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 213261209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (313261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 413261209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 513261209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 613261209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (713261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 813261209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 913261209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a217157_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 n _ hn
  have eq := Nat.mod_add_div n 100000000
  rw [← eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e]
  · exact cover_403126 (n/100000000)
  · exact cover_10403126 h1 (n/100000000)
  · exact cover_50403126 h1 (n/100000000)
  · exact cover_60403126 h1 (n/100000000)
  · exact cover_25403126 h1 (n/100000000)
  · exact cover_35403126 h1 (n/100000000)
  · exact cover_75403126 h1 (n/100000000)
  · exact cover_85403126 h1 (n/100000000)
  · exact cover_12903126 (n/100000000)
  · exact cover_62903126 (n/100000000)
  · exact cover_72903126 h1 (n/100000000)
  · exact cover_37903126 h1 (n/100000000)
  · exact cover_47903126 h1 (n/100000000)
  · exact cover_87903126 h1 (n/100000000)
  · exact cover_97903126 h1 (n/100000000)
  · exact cover_7278126 h1 (n/100000000)
  · exact cover_47278126 h1 (n/100000000)
  · exact cover_57278126 h1 (n/100000000)
  · exact cover_97278126 h1 (n/100000000)
  · exact cover_45230203 h2 (n/100000000)
  · exact cover_95230203 h2 (n/100000000)
  · exact cover_790203 h2 (n/100000000)
  · exact cover_20790203 h2 (n/100000000)
  · exact certify 70790203 100000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_3790203 h2 (n/100000000)
  · exact cover_13790203 h2 (n/100000000)
  · exact certify 53790203 100000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_63790203 (n/100000000)
  · exact cover_25790203 h2 (n/100000000)
  · exact cover_35790203 h2 (n/100000000)
  · exact cover_65790203 h2 (n/100000000)
  · exact cover_75790203 h2 (n/100000000)
  · exact certify 85790203 100000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 30714203 100000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_80714203 h2 (n/100000000)
  · exact cover_41714203 h2 (n/100000000)
  · exact cover_13464203 h2 (n/100000000)
  · exact cover_93464203 h2 (n/100000000)
  · exact cover_6464203 h2 (n/100000000)
  · exact cover_56464203 h2 (n/100000000)
  · exact cover_28464203 (n/100000000)
  · exact cover_38464203 h2 (n/100000000)
  · exact cover_78464203 h2 (n/100000000)
  · exact cover_98464203 h2 (n/100000000)
  · exact cover_51864203 h2 (n/100000000)
  · exact cover_36864203 h2 (n/100000000)
  · exact cover_86864203 h2 (n/100000000)
  · exact cover_3964203 h2 (n/100000000)
  · exact cover_23964203 h2 (n/100000000)
  · exact cover_53964203 h2 (n/100000000)
  · exact cover_63964203 h2 (n/100000000)
  · exact cover_73964203 h2 (n/100000000)
  · exact cover_21416203 h2 (n/100000000)
  · exact cover_31416203 h2 (n/100000000)
  · exact cover_23416203 h2 (n/100000000)
  · exact cover_53416203 h2 (n/100000000)
  · exact cover_73416203 h2 (n/100000000)
  · exact certify 9416203 100000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_29416203 h2 (n/100000000)
  · exact cover_39416203 h2 (n/100000000)
  · exact cover_59416203 h2 (n/100000000)
  · exact cover_79416203 h2 (n/100000000)
  · exact cover_62616203 h2 (n/100000000)
  · exact cover_21916203 h2 (n/100000000)
  · exact cover_31916203 h2 (n/100000000)
  · exact cover_41916203 h2 (n/100000000)
  · exact cover_81916203 (n/100000000)
  · exact cover_45916203 h2 (n/100000000)
  · exact cover_85916203 h2 (n/100000000)
  · exact cover_95916203 h2 (n/100000000)
  · exact cover_421209 (n/100000000)
  · exact cover_10421209 h3 (n/100000000)
  · exact cover_30421209 h3 (n/100000000)
  · exact certify 50421209 100000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_60421209 h3 (n/100000000)
  · exact cover_80421209 h3 (n/100000000)
  · exact cover_15421209 (n/100000000)
  · exact cover_35421209 (n/100000000)
  · exact cover_58421209 (n/100000000)
  · exact cover_78421209 h3 (n/100000000)
  · exact certify 18131209 100000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_68131209 h3 (n/100000000)
  · exact cover_78131209 h3 (n/100000000)
  · exact cover_30831209 h3 (n/100000000)
  · exact cover_40831209 h3 (n/100000000)
  · exact cover_80831209 h3 (n/100000000)
  · exact cover_1831209 h3 (n/100000000)
  · exact cover_56831209 h3 (n/100000000)
  · exact cover_3261209 h3 (n/100000000)
  · exact cover_13261209 h3 (n/100000000)
  · exact certify 43261209 100000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)

end OMA.R_oeis_a217157_R1_H1_R1_H2_R1_H2_R1
