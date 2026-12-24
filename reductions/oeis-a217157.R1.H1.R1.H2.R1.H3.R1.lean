import OMAReductions.R_oeis_a217157_R1_H1_R1_H2_R1

-- Reduction oeis-a217157.R1.H1.R1.H2.R1.H3.R1 of step oeis-a217157.R1.H1.R1.H2.R1.H3
-- Credit: @k-karthik-pai

namespace OMA.R_oeis_a217157_R1_H1_R1_H2_R1_H3_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)

-- Split n modulo 10^9. For k = 10 we can use one further digit
-- since (a + v*t)^10 agrees with a^10 modulo 10*v when 10 divides v.
-- Each of the three hypotheses keeps the surviving residues for
-- one original ending, respectively 1209, 5209 and 3246.
def H1 : Prop := ∀ m : ℕ, m % 1000000000 ∈ ([6081209, 16981209, 52981209, 54981209, 63261209, 83261209, 86081209, 107081209, 126261209, 131761209, 134961209, 154981209, 163261209, 174981209, 179481209, 183261209, 191081209, 197081209, 207081209, 216981209, 231081209, 259481209, 272981209, 292981209, 306081209, 316981209, 326981209, 352981209, 354981209, 363261209, 374961209, 384961209, 416981209, 431081209, 431761209, 463261209, 464961209, 483261209, 484961209, 486081209, 497081209, 506081209, 507081209, 526261209, 526981209, 531761209, 579481209, 624981209, 654981209, 674981209, 681081209, 704261209, 731081209, 734961209, 752981209, 759481209, 784961209, 791081209, 831081209, 836081209, 852981209, 879481209, 892981209, 897081209, 916981209, 926261209, 931081209, 963261209, 974961209, 983261209, 984961209] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)

def H2 : Prop := ∀ m : ℕ, m % 1000000000 ∈ ([6235209, 9135209, 80135209, 106235209, 135235209, 143735209, 170235209, 180135209, 190235209, 209135209, 254135209, 278945209, 284635209, 306235209, 324135209, 370235209, 390235209, 431635209, 470235209, 474135209, 481635209, 506235209, 526235209, 578945209, 580135209, 643735209, 654135209, 680135209, 681635209, 684135209, 704235209, 706235209, 709135209, 746235209, 754135209, 824135209, 831635209, 835235209, 870235209, 878945209, 904235209, 906235209, 923735209, 931635209, 934135209, 943735209, 970235209, 971735209, 974135209, 984635209] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)

def H3 : Prop := ∀ m : ℕ, m % 1000000000 ∈ ([5823246, 19863246, 42323246, 59823246, 61073246, 68323246, 82363246, 84823246, 91073246, 92323246, 107363246, 130823246, 142323246, 148323246, 162073246, 167323246, 169863246, 180823246, 182363246, 184823246, 185823246, 207363246, 209823246, 210823246, 217323246, 232363246, 241073246, 242073246, 248323246, 269863246, 292323246, 294863246, 305823246, 309823246, 318323246, 341073246, 342073246, 342323246, 357363246, 361073246, 368323246, 369863246, 380823246, 392323246, 394863246, 398323246, 412073246, 417323246, 419863246, 430823246, 432363246, 434823246, 435823246, 457363246, 459823246, 460823246, 467323246, 482363246, 491073246, 494863246, 498323246, 505823246, 519863246, 542323246, 561073246, 568323246, 582363246, 584823246, 591073246, 592323246, 607363246, 618323246, 619863246, 630823246, 642323246, 648323246, 680823246, 682363246, 684823246, 685823246, 707363246, 709823246, 710823246, 717323246, 732363246, 741073246, 742073246, 748323246, 769863246, 792323246, 794863246, 805823246, 809823246, 818323246, 832363246, 834823246, 841073246, 842073246, 842323246, 857363246, 861073246, 868323246, 869863246, 892323246, 894863246, 898323246, 912073246, 917323246, 919863246, 930823246, 932363246, 934823246, 935823246, 957363246, 959823246, 960823246, 967323246, 982363246] : List ℕ) →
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

private theorem cover_63261209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((63261209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 63261209 100000000 t
  intro u t
  fin_cases u
  · exact h (63261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (163261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 263261209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (363261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (463261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 563261209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 663261209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 763261209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 863261209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (963261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_83261209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((83261209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 83261209 100000000 t
  intro u t
  fin_cases u
  · exact h (83261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (183261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 283261209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 383261209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (483261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 583261209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 683261209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 783261209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 883261209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (983261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_4261209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((4261209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 4261209 100000000 t
  intro u t
  fin_cases u
  · exact certify 4261209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 104261209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 204261209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 304261209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 404261209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 504261209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 604261209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (704261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 804261209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 904261209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_26261209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((26261209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 26261209 100000000 t
  intro u t
  fin_cases u
  · exact certify 26261209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (126261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 226261209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 326261209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 426261209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (526261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 626261209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 726261209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 826261209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (926261209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_96261209 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((96261209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 96261209 100000000 t
  intro u t
  fin_cases u
  · exact certify 96261209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 196261209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 296261209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 396261209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 496261209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 596261209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 696261209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 796261209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 896261209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 996261209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_31761209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((31761209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 31761209 100000000 t
  intro u t
  fin_cases u
  · exact certify 31761209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (131761209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 231761209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 331761209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (431761209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (531761209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 631761209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 731761209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 831761209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 931761209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_4961209 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((4961209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 4961209 100000000 t
  intro u t
  fin_cases u
  · exact certify 4961209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 104961209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 204961209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 304961209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 404961209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 504961209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 604961209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 704961209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 804961209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 904961209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_34961209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((34961209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 34961209 100000000 t
  intro u t
  fin_cases u
  · exact certify 34961209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (134961209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 234961209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 334961209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 434961209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 534961209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 634961209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (734961209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 834961209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 934961209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_64961209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((64961209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 64961209 100000000 t
  intro u t
  fin_cases u
  · exact certify 64961209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 164961209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 264961209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 364961209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (464961209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 564961209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 664961209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 764961209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 864961209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 964961209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_74961209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((74961209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 74961209 100000000 t
  intro u t
  fin_cases u
  · exact certify 74961209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 174961209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 274961209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (374961209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 474961209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 574961209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 674961209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 774961209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 874961209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (974961209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_84961209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((84961209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 84961209 100000000 t
  intro u t
  fin_cases u
  · exact certify 84961209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 184961209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 284961209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (384961209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (484961209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 584961209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 684961209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (784961209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 884961209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (984961209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_94961209 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((94961209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 94961209 100000000 t
  intro u t
  fin_cases u
  · exact certify 94961209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 194961209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 294961209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 394961209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 494961209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 594961209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 694961209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 794961209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 894961209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 994961209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_31081209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((31081209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 31081209 100000000 t
  intro u t
  fin_cases u
  · exact certify 31081209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 131081209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (231081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 331081209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (431081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 531081209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 631081209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (731081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (831081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (931081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_81081209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((81081209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 81081209 100000000 t
  intro u t
  fin_cases u
  · exact certify 81081209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 181081209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 281081209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 381081209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 481081209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 581081209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (681081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 781081209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 881081209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 981081209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_91081209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((91081209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 91081209 100000000 t
  intro u t
  fin_cases u
  · exact certify 91081209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (191081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 291081209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 391081209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 491081209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 591081209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 691081209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (791081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 891081209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 991081209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_6081209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((6081209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 6081209 100000000 t
  intro u t
  fin_cases u
  · exact h (6081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 106081209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 206081209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (306081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 406081209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (506081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 606081209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 706081209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 806081209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 906081209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_16081209 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((16081209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 16081209 100000000 t
  intro u t
  fin_cases u
  · exact certify 16081209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 116081209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 216081209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 316081209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 416081209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 516081209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 616081209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 716081209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 816081209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 916081209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_36081209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((36081209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 36081209 100000000 t
  intro u t
  fin_cases u
  · exact certify 36081209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 136081209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 236081209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 336081209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 436081209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 536081209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 636081209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 736081209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (836081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 936081209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_86081209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((86081209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 86081209 100000000 t
  intro u t
  fin_cases u
  · exact h (86081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 186081209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 286081209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 386081209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (486081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 586081209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 686081209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 786081209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 886081209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 986081209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_7081209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((7081209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 7081209 100000000 t
  intro u t
  fin_cases u
  · exact certify 7081209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (107081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (207081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 307081209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 407081209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (507081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 607081209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 707081209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 807081209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 907081209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_97081209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((97081209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 97081209 100000000 t
  intro u t
  fin_cases u
  · exact certify 97081209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (197081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 297081209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 397081209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (497081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 597081209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 697081209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 797081209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (897081209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 997081209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_59481209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((59481209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 59481209 100000000 t
  intro u t
  fin_cases u
  · exact certify 59481209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 159481209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (259481209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 359481209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 459481209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 559481209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 659481209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (759481209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 859481209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 959481209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_79481209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((79481209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 79481209 100000000 t
  intro u t
  fin_cases u
  · exact certify 79481209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (179481209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 279481209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 379481209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 479481209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (579481209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 679481209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 779481209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (879481209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 979481209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_52981209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((52981209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 52981209 100000000 t
  intro u t
  fin_cases u
  · exact h (52981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 152981209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 252981209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (352981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 452981209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 552981209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 652981209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (752981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (852981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 952981209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_72981209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((72981209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 72981209 100000000 t
  intro u t
  fin_cases u
  · exact certify 72981209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 172981209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (272981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 372981209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 472981209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 572981209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 672981209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 772981209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 872981209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 972981209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_92981209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((92981209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 92981209 100000000 t
  intro u t
  fin_cases u
  · exact certify 92981209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 192981209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (292981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 392981209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 492981209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 592981209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 692981209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 792981209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (892981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 992981209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_24981209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((24981209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 24981209 100000000 t
  intro u t
  fin_cases u
  · exact certify 24981209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 124981209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 224981209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 324981209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 424981209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 524981209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (624981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 724981209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 824981209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 924981209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_54981209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((54981209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 54981209 100000000 t
  intro u t
  fin_cases u
  · exact h (54981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (154981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 254981209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (354981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 454981209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 554981209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (654981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 754981209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 854981209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 954981209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_74981209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((74981209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 74981209 100000000 t
  intro u t
  fin_cases u
  · exact certify 74981209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (174981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 274981209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 374981209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 474981209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 574981209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (674981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 774981209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 874981209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 974981209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_16981209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((16981209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 16981209 100000000 t
  intro u t
  fin_cases u
  · exact h (16981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 116981209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (216981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (316981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (416981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 516981209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 616981209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 716981209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 816981209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (916981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_26981209 (h : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((26981209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 26981209 100000000 t
  intro u t
  fin_cases u
  · exact certify 26981209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 126981209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 226981209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (326981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 426981209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (526981209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 626981209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 726981209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 826981209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 926981209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_80135209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((80135209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 80135209 100000000 t
  intro u t
  fin_cases u
  · exact h (80135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (180135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 280135209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 380135209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 480135209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (580135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (680135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 780135209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 880135209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 980135209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_24135209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((24135209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 24135209 100000000 t
  intro u t
  fin_cases u
  · exact certify 24135209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 124135209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 224135209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (324135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 424135209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 524135209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 624135209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 724135209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (824135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 924135209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_34135209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((34135209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 34135209 100000000 t
  intro u t
  fin_cases u
  · exact certify 34135209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 134135209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 234135209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 334135209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 434135209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 534135209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 634135209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 734135209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 834135209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (934135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_54135209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((54135209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 54135209 100000000 t
  intro u t
  fin_cases u
  · exact certify 54135209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 154135209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (254135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 354135209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 454135209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 554135209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (654135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (754135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 854135209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 954135209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_74135209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((74135209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 74135209 100000000 t
  intro u t
  fin_cases u
  · exact certify 74135209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 174135209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 274135209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 374135209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (474135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 574135209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 674135209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 774135209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 874135209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (974135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_84135209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((84135209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 84135209 100000000 t
  intro u t
  fin_cases u
  · exact certify 84135209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 184135209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 284135209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 384135209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 484135209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 584135209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (684135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 784135209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 884135209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 984135209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_9135209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((9135209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 9135209 100000000 t
  intro u t
  fin_cases u
  · exact h (9135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 109135209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (209135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 309135209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 409135209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 509135209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 609135209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (709135209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 809135209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 909135209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_70235209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((70235209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 70235209 100000000 t
  intro u t
  fin_cases u
  · exact certify 70235209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (170235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 270235209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (370235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (470235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 570235209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 670235209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 770235209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (870235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (970235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_90235209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((90235209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 90235209 100000000 t
  intro u t
  fin_cases u
  · exact certify 90235209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (190235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 290235209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (390235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 490235209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 590235209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 690235209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 790235209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 890235209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 990235209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_4235209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((4235209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 4235209 100000000 t
  intro u t
  fin_cases u
  · exact certify 4235209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 104235209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 204235209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 304235209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 404235209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 504235209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 604235209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (704235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 804235209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (904235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_94235209 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((94235209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 94235209 100000000 t
  intro u t
  fin_cases u
  · exact certify 94235209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 194235209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 294235209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 394235209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 494235209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 594235209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 694235209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 794235209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 894235209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 994235209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_35235209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((35235209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 35235209 100000000 t
  intro u t
  fin_cases u
  · exact certify 35235209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (135235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 235235209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 335235209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 435235209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 535235209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 635235209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 735235209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (835235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 935235209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_6235209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((6235209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 6235209 100000000 t
  intro u t
  fin_cases u
  · exact h (6235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (106235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 206235209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (306235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 406235209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (506235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 606235209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (706235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 806235209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (906235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_26235209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((26235209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 26235209 100000000 t
  intro u t
  fin_cases u
  · exact certify 26235209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 126235209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 226235209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 326235209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 426235209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (526235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 626235209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 726235209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 826235209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 926235209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_46235209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((46235209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 46235209 100000000 t
  intro u t
  fin_cases u
  · exact certify 46235209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 146235209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 246235209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 346235209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 446235209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 546235209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 646235209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (746235209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 846235209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 946235209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_31635209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((31635209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 31635209 100000000 t
  intro u t
  fin_cases u
  · exact certify 31635209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 131635209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 231635209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 331635209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (431635209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 531635209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 631635209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 731635209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (831635209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (931635209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_81635209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((81635209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 81635209 100000000 t
  intro u t
  fin_cases u
  · exact certify 81635209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 181635209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 281635209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 381635209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (481635209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 581635209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (681635209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 781635209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 881635209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 981635209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_84635209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((84635209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 84635209 100000000 t
  intro u t
  fin_cases u
  · exact certify 84635209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 184635209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (284635209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 384635209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 484635209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 584635209 1000000000 12 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 684635209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 784635209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 884635209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (984635209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_71735209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((71735209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 71735209 100000000 t
  intro u t
  fin_cases u
  · exact certify 71735209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 171735209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 271735209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 371735209 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 471735209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 571735209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 671735209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 771735209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 871735209 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (971735209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_23735209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((23735209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 23735209 100000000 t
  intro u t
  fin_cases u
  · exact certify 23735209 1000000000 15 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 123735209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 223735209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 323735209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 423735209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 523735209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 623735209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 723735209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 823735209 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (923735209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_43735209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((43735209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 43735209 100000000 t
  intro u t
  fin_cases u
  · exact certify 43735209 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (143735209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 243735209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 343735209 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 443735209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 543735209 1000000000 11 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (643735209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 743735209 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 843735209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (943735209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_78945209 (h : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((78945209+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 78945209 100000000 t
  intro u t
  fin_cases u
  · exact certify 78945209 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 178945209 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (278945209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 378945209 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 478945209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (578945209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 678945209 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 778945209 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (878945209+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 978945209 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_42323246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((42323246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 42323246 100000000 t
  intro u t
  fin_cases u
  · exact h (42323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (142323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 242323246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (342323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 442323246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (542323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (642323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 742323246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (842323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 942323246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_92323246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((92323246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 92323246 100000000 t
  intro u t
  fin_cases u
  · exact h (92323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 192323246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (292323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (392323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 492323246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (592323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 692323246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (792323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (892323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 992323246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_17323246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((17323246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 17323246 100000000 t
  intro u t
  fin_cases u
  · exact certify 17323246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 117323246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (217323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 317323246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (417323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 517323246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 617323246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (717323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 817323246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (917323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_67323246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((67323246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 67323246 100000000 t
  intro u t
  fin_cases u
  · exact certify 67323246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (167323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 267323246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 367323246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (467323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 567323246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 667323246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 767323246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 867323246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (967323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_18323246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((18323246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 18323246 100000000 t
  intro u t
  fin_cases u
  · exact certify 18323246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 118323246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 218323246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (318323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 418323246 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 518323246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (618323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 718323246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (818323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 918323246 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_48323246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((48323246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 48323246 100000000 t
  intro u t
  fin_cases u
  · exact certify 48323246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (148323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (248323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 348323246 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 448323246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 548323246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (648323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (748323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 848323246 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 948323246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_68323246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((68323246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 68323246 100000000 t
  intro u t
  fin_cases u
  · exact h (68323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 168323246 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 268323246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (368323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 468323246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (568323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 668323246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 768323246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (868323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 968323246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_98323246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((98323246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 98323246 100000000 t
  intro u t
  fin_cases u
  · exact certify 98323246 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 198323246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 298323246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (398323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (498323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 598323246 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 698323246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 798323246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (898323246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 998323246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_10823246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((10823246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 10823246 100000000 t
  intro u t
  fin_cases u
  · exact certify 10823246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 110823246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (210823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 310823246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 410823246 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 510823246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 610823246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (710823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 810823246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 910823246 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_30823246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((30823246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 30823246 100000000 t
  intro u t
  fin_cases u
  · exact certify 30823246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (130823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 230823246 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 330823246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (430823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 530823246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (630823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 730823246 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 830823246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (930823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_60823246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((60823246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 60823246 100000000 t
  intro u t
  fin_cases u
  · exact certify 60823246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 160823246 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 260823246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 360823246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (460823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 560823246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 660823246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 760823246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 860823246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (960823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_80823246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((80823246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 80823246 100000000 t
  intro u t
  fin_cases u
  · exact certify 80823246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (180823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 280823246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (380823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 480823246 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 580823246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (680823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 780823246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 880823246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 980823246 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_34823246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((34823246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 34823246 100000000 t
  intro u t
  fin_cases u
  · exact certify 34823246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 134823246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 234823246 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 334823246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (434823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 534823246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 634823246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 734823246 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (834823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (934823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_84823246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((84823246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 84823246 100000000 t
  intro u t
  fin_cases u
  · exact h (84823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (184823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 284823246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 384823246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 484823246 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (584823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (684823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 784823246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 884823246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 984823246 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_5823246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5823246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 5823246 100000000 t
  intro u t
  fin_cases u
  · exact h (5823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 105823246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 205823246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (305823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 405823246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (505823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 605823246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 705823246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (805823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 905823246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_35823246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((35823246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 35823246 100000000 t
  intro u t
  fin_cases u
  · exact certify 35823246 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 135823246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 235823246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 335823246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (435823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 535823246 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 635823246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 735823246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 835823246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (935823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_85823246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((85823246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 85823246 100000000 t
  intro u t
  fin_cases u
  · exact certify 85823246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (185823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 285823246 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 385823246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 485823246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 585823246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (685823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 785823246 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 885823246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 985823246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_9823246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((9823246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 9823246 100000000 t
  intro u t
  fin_cases u
  · exact certify 9823246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 109823246 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (209823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (309823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 409823246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 509823246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 609823246 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (709823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (809823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 909823246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_59823246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((59823246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 59823246 100000000 t
  intro u t
  fin_cases u
  · exact h (59823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 159823246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 259823246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 359823246 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (459823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 559823246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 659823246 1000000000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 759823246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 859823246 1000000000 13 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (959823246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_32363246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((32363246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 32363246 100000000 t
  intro u t
  fin_cases u
  · exact certify 32363246 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 132363246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (232363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 332363246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (432363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 532363246 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 632363246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (732363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (832363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (932363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_82363246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((82363246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 82363246 100000000 t
  intro u t
  fin_cases u
  · exact h (82363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (182363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 282363246 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 382363246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (482363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (582363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (682363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 782363246 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 882363246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (982363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_7363246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((7363246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 7363246 100000000 t
  intro u t
  fin_cases u
  · exact certify 7363246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (107363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (207363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 307363246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 407363246 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 507363246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (607363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (707363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 807363246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 907363246 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_57363246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((57363246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 57363246 100000000 t
  intro u t
  fin_cases u
  · exact certify 57363246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 157363246 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 257363246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (357363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (457363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 557363246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 657363246 1000000000 7 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 757363246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (857363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (957363246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_4863246 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((4863246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 4863246 100000000 t
  intro u t
  fin_cases u
  · exact certify 4863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 104863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 204863246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 304863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 404863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 504863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 604863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 704863246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 804863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 904863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_54863246 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((54863246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 54863246 100000000 t
  intro u t
  fin_cases u
  · exact certify 54863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 154863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 254863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 354863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 454863246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 554863246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 654863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 754863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 854863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 954863246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_94863246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((94863246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 94863246 100000000 t
  intro u t
  fin_cases u
  · exact certify 94863246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 194863246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (294863246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (394863246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (494863246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 594863246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 694863246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (794863246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (894863246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 994863246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_19863246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((19863246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 19863246 100000000 t
  intro u t
  fin_cases u
  · exact h (19863246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 119863246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 219863246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 319863246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (419863246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (519863246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (619863246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 719863246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 819863246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (919863246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_29863246 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((29863246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 29863246 100000000 t
  intro u t
  fin_cases u
  · exact certify 29863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 129863246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 229863246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 329863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 429863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 529863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 629863246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 729863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 829863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 929863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_69863246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((69863246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 69863246 100000000 t
  intro u t
  fin_cases u
  · exact certify 69863246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (169863246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (269863246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (369863246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 469863246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 569863246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 669863246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (769863246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (869863246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 969863246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_79863246 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((79863246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 79863246 100000000 t
  intro u t
  fin_cases u
  · exact certify 79863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 179863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 279863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 379863246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 479863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 579863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 679863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 779863246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 879863246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 979863246 1000000000 5 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_41073246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((41073246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 41073246 100000000 t
  intro u t
  fin_cases u
  · exact certify 41073246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 141073246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (241073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (341073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 441073246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 541073246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 641073246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (741073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (841073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 941073246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_61073246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((61073246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 61073246 100000000 t
  intro u t
  fin_cases u
  · exact h (61073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 161073246 1000000000 9 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 261073246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (361073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 461073246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (561073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 661073246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 761073246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (861073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 961073246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_91073246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((91073246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 91073246 100000000 t
  intro u t
  fin_cases u
  · exact h (91073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 191073246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 291073246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 391073246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (491073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (591073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 691073246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 791073246 1000000000 10 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 891073246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 991073246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_12073246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((12073246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 12073246 100000000 t
  intro u t
  fin_cases u
  · exact certify 12073246 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 112073246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 212073246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 312073246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (412073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 512073246 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 612073246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 712073246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 812073246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (912073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_42073246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((42073246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 42073246 100000000 t
  intro u t
  fin_cases u
  · exact certify 42073246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 142073246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (242073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (342073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 442073246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 542073246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 642073246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (742073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h (842073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 942073246 1000000000 14 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_62073246 (h : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((62073246+100000000*t)^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (m^k)) 62073246 100000000 t
  intro u t
  fin_cases u
  · exact certify 62073246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h (162073246+1000000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 262073246 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 362073246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 462073246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 562073246 1000000000 6 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 662073246 1000000000 1 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 762073246 1000000000 8 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 862073246 1000000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 962073246 1000000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a217157_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 n _ hn
  have eq := Nat.mod_add_div n 100000000
  rw [← eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e]
  · exact cover_63261209 h1 (n/100000000)
  · exact cover_83261209 h1 (n/100000000)
  · exact cover_4261209 h1 (n/100000000)
  · exact cover_26261209 h1 (n/100000000)
  · exact cover_96261209 (n/100000000)
  · exact cover_31761209 h1 (n/100000000)
  · exact cover_4961209 (n/100000000)
  · exact cover_34961209 h1 (n/100000000)
  · exact cover_64961209 h1 (n/100000000)
  · exact cover_74961209 h1 (n/100000000)
  · exact cover_84961209 h1 (n/100000000)
  · exact cover_94961209 (n/100000000)
  · exact cover_31081209 h1 (n/100000000)
  · exact cover_81081209 h1 (n/100000000)
  · exact cover_91081209 h1 (n/100000000)
  · exact cover_6081209 h1 (n/100000000)
  · exact cover_16081209 (n/100000000)
  · exact cover_36081209 h1 (n/100000000)
  · exact cover_86081209 h1 (n/100000000)
  · exact cover_7081209 h1 (n/100000000)
  · exact certify 47081209 100000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_97081209 h1 (n/100000000)
  · exact cover_59481209 h1 (n/100000000)
  · exact cover_79481209 h1 (n/100000000)
  · exact cover_52981209 h1 (n/100000000)
  · exact cover_72981209 h1 (n/100000000)
  · exact cover_92981209 h1 (n/100000000)
  · exact certify 4981209 100000000 10 7 (n/100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_24981209 h1 (n/100000000)
  · exact cover_54981209 h1 (n/100000000)
  · exact cover_74981209 h1 (n/100000000)
  · exact cover_16981209 h1 (n/100000000)
  · exact cover_26981209 h1 (n/100000000)
  · exact cover_80135209 h2 (n/100000000)
  · exact cover_24135209 h2 (n/100000000)
  · exact cover_34135209 h2 (n/100000000)
  · exact cover_54135209 h2 (n/100000000)
  · exact cover_74135209 h2 (n/100000000)
  · exact cover_84135209 h2 (n/100000000)
  · exact cover_9135209 h2 (n/100000000)
  · exact cover_70235209 h2 (n/100000000)
  · exact cover_90235209 h2 (n/100000000)
  · exact cover_4235209 h2 (n/100000000)
  · exact cover_94235209 (n/100000000)
  · exact cover_35235209 h2 (n/100000000)
  · exact cover_6235209 h2 (n/100000000)
  · exact cover_26235209 h2 (n/100000000)
  · exact cover_46235209 h2 (n/100000000)
  · exact cover_31635209 h2 (n/100000000)
  · exact cover_81635209 h2 (n/100000000)
  · exact cover_84635209 h2 (n/100000000)
  · exact cover_71735209 h2 (n/100000000)
  · exact cover_23735209 h2 (n/100000000)
  · exact cover_43735209 h2 (n/100000000)
  · exact cover_78945209 h2 (n/100000000)
  · exact cover_42323246 h3 (n/100000000)
  · exact cover_92323246 h3 (n/100000000)
  · exact cover_17323246 h3 (n/100000000)
  · exact cover_67323246 h3 (n/100000000)
  · exact cover_18323246 h3 (n/100000000)
  · exact cover_48323246 h3 (n/100000000)
  · exact cover_68323246 h3 (n/100000000)
  · exact cover_98323246 h3 (n/100000000)
  · exact cover_10823246 h3 (n/100000000)
  · exact cover_30823246 h3 (n/100000000)
  · exact cover_60823246 h3 (n/100000000)
  · exact cover_80823246 h3 (n/100000000)
  · exact cover_34823246 h3 (n/100000000)
  · exact cover_84823246 h3 (n/100000000)
  · exact cover_5823246 h3 (n/100000000)
  · exact cover_35823246 h3 (n/100000000)
  · exact cover_85823246 h3 (n/100000000)
  · exact cover_9823246 h3 (n/100000000)
  · exact cover_59823246 h3 (n/100000000)
  · exact cover_32363246 h3 (n/100000000)
  · exact cover_82363246 h3 (n/100000000)
  · exact cover_7363246 h3 (n/100000000)
  · exact cover_57363246 h3 (n/100000000)
  · exact cover_4863246 (n/100000000)
  · exact cover_54863246 (n/100000000)
  · exact cover_94863246 h3 (n/100000000)
  · exact cover_19863246 h3 (n/100000000)
  · exact cover_29863246 (n/100000000)
  · exact cover_69863246 h3 (n/100000000)
  · exact cover_79863246 (n/100000000)
  · exact cover_41073246 h3 (n/100000000)
  · exact cover_61073246 h3 (n/100000000)
  · exact cover_91073246 h3 (n/100000000)
  · exact cover_12073246 h3 (n/100000000)
  · exact cover_42073246 h3 (n/100000000)
  · exact cover_62073246 h3 (n/100000000)

end OMA.R_oeis_a217157_R1_H1_R1_H2_R1_H3_R1
