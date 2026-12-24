import OMAReductions.R_oeis_a217157_R1_H1_R1_H2_R1

-- Reduction oeis-a217157.R1.H1.R1.H2.R1.H1.R1 of step oeis-a217157.R1.H1.R1.H2.R1.H1
-- Credit: @k-karthik-pai

namespace OMA.R_oeis_a217157_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)

-- Write n = 5m, so a class for m modulo v fixes the kth power
-- modulo 5^k*v, or 5^k*10*v for tenth powers. Refine m only where
-- necessary, using successive radices 5, 5, 5, 2, 5, 2, 5.
-- One remaining list for each of the three parent residues.
-- This certifies 37360 of the 37500 classes at the final modulus.
def H1 : Prop := ∀ m : ℕ, m % 5120000000 ∈ ([186983629, 258254029, 770254029, 872654029, 913614029, 924263629, 1210983629, 2306254029, 2818254029, 2961614029, 3330254029, 3780814029, 3944654029, 3985614029, 3996263629, 4078183629, 4866254029] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)

def H2 : Prop := ∀ m : ℕ, m % 5120000000 ∈ ([35930829, 201818829, 224756429, 394330829, 681050829, 732250829, 803930829, 937050829, 988250829, 1084916429, 1193050829, 1225818829, 1289716429, 1315930829, 1418330829, 1533018829, 1674330829, 1827930829, 1961050829, 2012250829, 2083930829, 2217050829, 2249818829, 2272756429, 2313716429, 2557018829, 2698330829, 2761818829, 2954330829, 3107930829, 3132916429, 3241050829, 3296756429, 3363930829, 3542516429, 3548250829, 3581018829, 3753050829, 3785818829, 3875930829, 3952116429, 3978330829, 4320756429, 4387930829, 4566516429, 4572250829, 4828250829, 4976116429, 5076058829] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)

def H3 : Prop := ∀ m : ℕ, m % 5120000000 ∈ ([2138829, 83649229, 84058829, 92250829, 135258829, 381018829, 462938829, 604250829, 841818829, 893018829, 903258829, 1026138829, 1107649229, 1159258829, 1230938829, 1363649229, 1364058829, 1415258829, 1538138829, 1609818829, 1628250829, 1632756429, 1661018829, 1742938829, 1833050829, 1876058829, 1884250829, 2121818829, 2152538829, 2173018829, 2183258829, 2254938829, 2387649229, 2439258829, 2541249229, 2541658829, 2562138829, 2644058829, 2652250829, 2656756429, 2695258829, 2797249229, 2889818829, 2941018829, 3113050829, 3156058829, 3401818829, 3463258829, 3534938829, 3565249229, 3586138829, 3680756429, 3790938829, 3821249229, 3821658829, 3881050829, 3924058829, 3932250829, 4098138829, 4169818829, 4188250829, 4200538829, 4221018829, 4302938829, 4436058829, 4681818829, 4704756429, 4712538829, 4733018829, 4743258829, 4814938829, 4845249229, 4999258829, 5101658829] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)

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
-- Adapted digit and lifting lemmas to mixed radices and the improved modulus.
theorem digit_reduce (x i d : ℕ) (hi : i < d) :
    x / 10^i % 10 = (x % 10^d) / 10^i % 10 := by
  have power : 10^d = 10^i * 10^(d-i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
  rw [power, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]

private theorem certify (a v k i t : ℕ)
    (hv : 10 ∣ v)
    (hk : 1 ≤ k ∧ k ≤ 15)
    (hd : 10^(i+2) ∣ 5^k*(if k = 10 then 10*v else v))
    (hs : 10^(i+1) ≤ (5*a)^k)
    (he : (5*a)^k / 10^i % 10 = (5*a)^k / 10^(i+1) % 10) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 15 ∧ HasRepeatedDigit ((5*(a+v*t))^j) := by
  have hc := ((precision a v k t hv).mul_left' (5^k)).of_dvd hd
  rw [← mul_pow, ← mul_pow] at hc
  have hl : i+1 < (Nat.digits 10 ((5*(a+v*t))^k)).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact hs.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 (Nat.le_add_right a _)) k)
  refine ⟨k,hk.1,hk.2,i,hl,?_⟩
  rw [OMA.R_oeis_a217157_R1.digit_eq _ _ (by omega), OMA.R_oeis_a217157_R1.digit_eq _ _ hl,
    digit_reduce _ i (i+2) (by omega), digit_reduce _ (i+1) (i+2) (by omega), (show (5*(a+v*t))^k % 10^(i+2) = (5*a)^k % 10^(i+2) from hc),
    ← digit_reduce _ i (i+2) (by omega), ← digit_reduce _ (i+1) (i+2) (by omega)]
  exact he

private theorem lift_5 (P : ℕ → Prop) (a v t : ℕ)
    (cover : ∀ j : Fin 5, ∀ q : ℕ, P ((a+v*j.val)+(5*v)*q)) : P (a+v*t) := by
  have h := cover ⟨t%5, Nat.mod_lt _ (by decide)⟩ (t/5)
  change P (a + v * (t % 5) + 5 * v * (t / 5)) at h
  rw [show a + v * (t % 5) + 5 * v * (t / 5) = a + v * (t % 5 + 5 * (t / 5)) by ring,
    Nat.mod_add_div] at h
  exact h

private theorem lift_2 (P : ℕ → Prop) (a v t : ℕ)
    (cover : ∀ j : Fin 2, ∀ q : ℕ, P ((a+v*j.val)+(2*v)*q)) : P (a+v*t) := by
  have h := cover ⟨t%2, Nat.mod_lt _ (by decide)⟩ (t/2)
  change P (a + v * (t % 2) + 2 * v * (t / 2)) at h
  rw [show a + v * (t % 2) + 2 * v * (t / 2) = a + v * (t % 2 + 2 * (t / 2)) by ring,
    Nat.mod_add_div] at h
  exact h

private theorem cover_1024000000_258254029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(258254029+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 258254029 1024000000 t
  intro u t
  fin_cases u
  · exact h1 (258254029+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1282254029 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (2306254029+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h1 (3330254029+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4354254029 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_770254029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(770254029+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 770254029 1024000000 t
  intro u t
  fin_cases u
  · exact h1 (770254029+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1794254029 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (2818254029+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3842254029 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (4866254029+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_512000000_258254029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(258254029+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 258254029 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_258254029 h1 t
  · exact cover_1024000000_770254029 h1 t

private theorem cover_1024000000_872654029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(872654029+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 872654029 1024000000 t
  intro u t
  fin_cases u
  · exact h1 (872654029+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1896654029 5120000000 8 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2920654029 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (3944654029+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4968654029 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_360654029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(360654029+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 360654029 512000000 t
  intro u t
  fin_cases u
  · exact certify 360654029 1024000000 10 15 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_1024000000_872654029 h1 t

private theorem cover_1024000000_463054029 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(463054029+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 463054029 1024000000 t
  intro u t
  fin_cases u
  · exact certify 463054029 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1487054029 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2511054029 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3535054029 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4559054029 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_975054029 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(975054029+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 975054029 1024000000 t
  intro u t
  fin_cases u
  · exact certify 975054029 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1999054029 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3023054029 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4047054029 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 5071054029 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_463054029 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(463054029+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 463054029 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_463054029 t
  · exact cover_1024000000_975054029 t

private theorem cover_102400000_53454029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(53454029+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 53454029 102400000 t
  intro u t
  fin_cases u
  · exact certify 53454029 512000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 155854029 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_258254029 h1 t
  · exact cover_512000000_360654029 h1 t
  · exact cover_512000000_463054029 t

private theorem cover_51200000_2254029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(2254029+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 2254029 51200000 t
  intro u t
  fin_cases u
  · exact certify 2254029 102400000 13 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_102400000_53454029 h1 t

private theorem cover_1024000000_708814029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(708814029+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 708814029 1024000000 t
  intro u t
  fin_cases u
  · exact certify 708814029 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1732814029 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2756814029 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (3780814029+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4804814029 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_196814029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(196814029+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 196814029 512000000 t
  intro u t
  fin_cases u
  · exact certify 196814029 1024000000 11 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_1024000000_708814029 h1 t

private theorem cover_1024000000_913614029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(913614029+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 913614029 1024000000 t
  intro u t
  fin_cases u
  · exact h1 (913614029+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1937614029 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (2961614029+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h1 (3985614029+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 5009614029 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_401614029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(401614029+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 401614029 512000000 t
  intro u t
  fin_cases u
  · exact certify 401614029 1024000000 11 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_1024000000_913614029 h1 t

private theorem cover_102400000_94414029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(94414029+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 94414029 102400000 t
  intro u t
  fin_cases u
  · exact certify 94414029 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_196814029 h1 t
  · exact certify 299214029 512000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_401614029 h1 t
  · exact certify 504014029 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_43214029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(43214029+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 43214029 51200000 t
  intro u t
  fin_cases u
  · exact certify 43214029 102400000 13 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_102400000_94414029 h1 t

private theorem cover_10240000_2254029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(2254029+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 2254029 10240000 t
  intro u t
  fin_cases u
  · exact cover_51200000_2254029 h1 t
  · exact certify 12494029 51200000 6 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 22734029 51200000 8 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 32974029 51200000 9 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_51200000_43214029 h1 t

private theorem cover_2048000_206029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(206029+2048000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 206029 2048000 t
  intro u t
  fin_cases u
  · exact certify 206029 10240000 4 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_10240000_2254029 h1 t
  · exact certify 4302029 10240000 7 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 6350029 10240000 8 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 8398029 10240000 3 5 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_72295629 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(72295629+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 72295629 102400000 t
  intro u t
  fin_cases u
  · exact certify 72295629 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 174695629 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 277095629 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 379495629 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 481895629 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_21095629 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(21095629+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 21095629 51200000 t
  intro u t
  fin_cases u
  · exact certify 21095629 102400000 10 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_102400000_72295629 t

private theorem cover_512000000_236135629 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(236135629+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 236135629 512000000 t
  intro u t
  fin_cases u
  · exact certify 236135629 1024000000 10 15 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 748135629 1024000000 12 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_338535629 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(338535629+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 338535629 512000000 t
  intro u t
  fin_cases u
  · exact certify 338535629 1024000000 12 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 850535629 1024000000 12 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_440935629 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(440935629+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 440935629 512000000 t
  intro u t
  fin_cases u
  · exact certify 440935629 1024000000 12 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 952935629 1024000000 12 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_31335629 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(31335629+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 31335629 102400000 t
  intro u t
  fin_cases u
  · exact certify 31335629 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 133735629 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_236135629 t
  · exact cover_512000000_338535629 t
  · exact cover_512000000_440935629 t

private theorem cover_51200000_31335629 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(31335629+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 31335629 51200000 t
  intro u t
  fin_cases u
  · exact cover_102400000_31335629 t
  · exact certify 82535629 102400000 13 13 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_92775629 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92775629+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 92775629 512000000 t
  intro u t
  fin_cases u
  · exact certify 92775629 1024000000 12 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 604775629 1024000000 12 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_92775629 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92775629+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 92775629 102400000 t
  intro u t
  fin_cases u
  · exact cover_512000000_92775629 t
  · exact certify 195175629 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 297575629 512000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 399975629 512000000 8 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 502375629 512000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_41575629 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(41575629+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 41575629 51200000 t
  intro u t
  fin_cases u
  · exact certify 41575629 102400000 13 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_102400000_92775629 t

private theorem cover_10240000_615629 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(615629+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 615629 10240000 t
  intro u t
  fin_cases u
  · exact certify 615629 51200000 2 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 10855629 51200000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_51200000_21095629 t
  · exact cover_51200000_31335629 t
  · exact cover_51200000_41575629 t

private theorem cover_1024000000_924263629 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(924263629+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 924263629 1024000000 t
  intro u t
  fin_cases u
  · exact h1 (924263629+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1948263629 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2972263629 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (3996263629+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 5020263629 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_412263629 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(412263629+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 412263629 512000000 t
  intro u t
  fin_cases u
  · exact certify 412263629 1024000000 13 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_1024000000_924263629 h1 t

private theorem cover_102400000_2663629 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(2663629+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 2663629 102400000 t
  intro u t
  fin_cases u
  · exact certify 2663629 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 105063629 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 207463629 512000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 309863629 512000000 8 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_412263629 h1 t

private theorem cover_51200000_2663629 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(2663629+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 2663629 51200000 t
  intro u t
  fin_cases u
  · exact cover_102400000_2663629 h1 t
  · exact certify 53863629 102400000 13 13 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_186983629 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(186983629+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 186983629 1024000000 t
  intro u t
  fin_cases u
  · exact h1 (186983629+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h1 (1210983629+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 2234983629 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3258983629 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4282983629 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_186983629 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(186983629+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 186983629 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_186983629 h1 t
  · exact certify 698983629 1024000000 13 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_391783629 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(391783629+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 391783629 512000000 t
  intro u t
  fin_cases u
  · exact certify 391783629 1024000000 10 15 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 903783629 1024000000 13 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_1006183629 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(1006183629+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 1006183629 1024000000 t
  intro u t
  fin_cases u
  · exact certify 1006183629 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2030183629 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3054183629 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h1 (4078183629+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 5102183629 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_494183629 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(494183629+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 494183629 512000000 t
  intro u t
  fin_cases u
  · exact certify 494183629 1024000000 13 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_1024000000_1006183629 h1 t

private theorem cover_102400000_84583629 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(84583629+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 84583629 102400000 t
  intro u t
  fin_cases u
  · exact certify 84583629 512000000 6 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_186983629 h1 t
  · exact certify 289383629 512000000 9 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_391783629 t
  · exact cover_512000000_494183629 h1 t

private theorem cover_51200000_33383629 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(33383629+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 33383629 51200000 t
  intro u t
  fin_cases u
  · exact certify 33383629 102400000 13 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_102400000_84583629 h1 t

private theorem cover_10240000_2663629 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(2663629+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 2663629 10240000 t
  intro u t
  fin_cases u
  · exact cover_51200000_2663629 h1 t
  · exact certify 12903629 51200000 6 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 23143629 51200000 2 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_51200000_33383629 h1 t
  · exact certify 43623629 51200000 1 4 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_2048000_615629 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(615629+2048000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 615629 2048000 t
  intro u t
  fin_cases u
  · exact cover_10240000_615629 t
  · exact cover_10240000_2663629 h1 t
  · exact certify 4711629 10240000 9 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 6759629 10240000 2 4 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 8807629 10240000 4 6 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_10240000_1025229 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(1025229+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 1025229 10240000 t
  intro u t
  fin_cases u
  · exact certify 1025229 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 11265229 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 21505229 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 31745229 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 41985229 51200000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_78849229 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(78849229+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 78849229 102400000 t
  intro u t
  fin_cases u
  · exact certify 78849229 512000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 181249229 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 283649229 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 386049229 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 488449229 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_27649229 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(27649229+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 27649229 51200000 t
  intro u t
  fin_cases u
  · exact certify 27649229 102400000 13 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_102400000_78849229 t

private theorem cover_10240000_7169229 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(7169229+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 7169229 10240000 t
  intro u t
  fin_cases u
  · exact certify 7169229 51200000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 17409229 51200000 7 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_51200000_27649229 t
  · exact certify 37889229 51200000 1 4 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 48129229 51200000 2 5 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_2048000_1025229 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(1025229+2048000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 1025229 2048000 t
  intro u t
  fin_cases u
  · exact cover_10240000_1025229 t
  · exact certify 3073229 10240000 1 3 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 5121229 10240000 8 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_10240000_7169229 t
  · exact certify 9217229 10240000 9 11 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_7988429 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(7988429+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 7988429 51200000 t
  intro u t
  fin_cases u
  · exact certify 7988429 102400000 10 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 59188429 102400000 12 13 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_18228429 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(18228429+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 18228429 51200000 t
  intro u t
  fin_cases u
  · exact certify 18228429 102400000 12 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 69428429 102400000 12 13 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_28468429 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(28468429+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 28468429 51200000 t
  intro u t
  fin_cases u
  · exact certify 28468429 102400000 12 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 79668429 102400000 12 13 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_10240000_7988429 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(7988429+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 7988429 10240000 t
  intro u t
  fin_cases u
  · exact cover_51200000_7988429 t
  · exact cover_51200000_18228429 t
  · exact cover_51200000_28468429 t
  · exact certify 38708429 51200000 8 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 48948429 51200000 3 6 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_2048000_1844429 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(1844429+2048000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 1844429 2048000 t
  intro u t
  fin_cases u
  · exact certify 1844429 10240000 1 3 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3892429 10240000 2 4 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 5940429 10240000 3 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_10240000_7988429 t
  · exact certify 10036429 10240000 7 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_409600_206029 (h1 : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(206029+409600*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 206029 409600 t
  intro u t
  fin_cases u
  · exact cover_2048000_206029 h1 t
  · exact cover_2048000_615629 h1 t
  · exact cover_2048000_1025229 t
  · exact certify 1434829 2048000 9 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_2048000_1844429 t

private theorem cover_10240000_1114829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(1114829+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 1114829 10240000 t
  intro u t
  fin_cases u
  · exact certify 1114829 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 11354829 51200000 1 4 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 21594829 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 31834829 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 42074829 51200000 2 5 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_10240000_3162829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(3162829+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 3162829 10240000 t
  intro u t
  fin_cases u
  · exact certify 3162829 51200000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 13402829 51200000 2 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 23642829 51200000 3 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 33882829 51200000 7 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 44122829 51200000 8 11 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_732250829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(732250829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 732250829 1024000000 t
  intro u t
  fin_cases u
  · exact h2 (732250829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1756250829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2780250829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3804250829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (4828250829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_512000000_220250829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(220250829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 220250829 512000000 t
  intro u t
  fin_cases u
  · exact certify 220250829 1024000000 15 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_1024000000_732250829 h2 t

private theorem cover_1024000000_322650829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(322650829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 322650829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 322650829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1346650829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2370650829 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3394650829 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4418650829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_322650829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(322650829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 322650829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_322650829 t
  · exact certify 834650829 1024000000 10 15 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_937050829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(937050829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 937050829 1024000000 t
  intro u t
  fin_cases u
  · exact h2 (937050829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (1961050829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 2985050829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4009050829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 5033050829 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_425050829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(425050829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 425050829 512000000 t
  intro u t
  fin_cases u
  · exact certify 425050829 1024000000 15 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_1024000000_937050829 h2 t

private theorem cover_102400000_15450829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(15450829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 15450829 102400000 t
  intro u t
  fin_cases u
  · exact certify 15450829 512000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 117850829 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_220250829 h2 t
  · exact cover_512000000_322650829 t
  · exact cover_512000000_425050829 h2 t

private theorem cover_1024000000_66650829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(66650829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 66650829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 66650829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1090650829 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2114650829 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3138650829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4162650829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_578650829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(578650829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 578650829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 578650829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1602650829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2626650829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3650650829 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4674650829 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_66650829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(66650829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 66650829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_66650829 t
  · exact cover_1024000000_578650829 t

private theorem cover_1024000000_169050829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(169050829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 169050829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 169050829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (1193050829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (2217050829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (3241050829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4265050829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_681050829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(681050829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 681050829 1024000000 t
  intro u t
  fin_cases u
  · exact h2 (681050829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1705050829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2729050829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (3753050829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4777050829 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_169050829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(169050829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 169050829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_169050829 h2 t
  · exact cover_1024000000_681050829 h2 t

private theorem cover_1024000000_476250829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(476250829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 476250829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 476250829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1500250829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2524250829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (3548250829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (4572250829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_1024000000_988250829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(988250829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 988250829 1024000000 t
  intro u t
  fin_cases u
  · exact h2 (988250829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (2012250829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3036250829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4060250829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 5084250829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_476250829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(476250829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 476250829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_476250829 h2 t
  · exact cover_1024000000_988250829 h2 t

private theorem cover_102400000_66650829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(66650829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 66650829 102400000 t
  intro u t
  fin_cases u
  · exact cover_512000000_66650829 t
  · exact cover_512000000_169050829 h2 t
  · exact certify 271450829 512000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 373850829 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_476250829 h2 t

private theorem cover_51200000_15450829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(15450829+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 15450829 51200000 t
  intro u t
  fin_cases u
  · exact cover_102400000_15450829 h2 t
  · exact cover_102400000_66650829 h2 t

private theorem cover_1024000000_35930829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(35930829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 35930829 1024000000 t
  intro u t
  fin_cases u
  · exact h2 (35930829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1059930829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (2083930829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (3107930829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4131930829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_35930829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(35930829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 35930829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_35930829 h2 t
  · exact certify 547930829 1024000000 15 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_650330829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(650330829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 650330829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 650330829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (1674330829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (2698330829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3722330829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4746330829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_138330829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(138330829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 138330829 512000000 t
  intro u t
  fin_cases u
  · exact certify 138330829 1024000000 15 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_1024000000_650330829 h2 t

private theorem cover_512000000_445530829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(445530829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 445530829 512000000 t
  intro u t
  fin_cases u
  · exact certify 445530829 1024000000 10 15 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 957530829 1024000000 15 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_35930829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(35930829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 35930829 102400000 t
  intro u t
  fin_cases u
  · exact cover_512000000_35930829 h2 t
  · exact cover_512000000_138330829 h2 t
  · exact certify 240730829 512000000 6 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 343130829 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_445530829 t

private theorem cover_1024000000_291930829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(291930829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 291930829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 291930829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (1315930829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 2339930829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (3363930829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (4387930829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_1024000000_803930829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(803930829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 803930829 1024000000 t
  intro u t
  fin_cases u
  · exact h2 (803930829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (1827930829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 2851930829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (3875930829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4899930829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_291930829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(291930829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 291930829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_291930829 h2 t
  · exact cover_1024000000_803930829 h2 t

private theorem cover_1024000000_394330829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(394330829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 394330829 1024000000 t
  intro u t
  fin_cases u
  · exact h2 (394330829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (1418330829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 2442330829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3466330829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4490330829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_906330829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(906330829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 906330829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 906330829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1930330829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (2954330829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (3978330829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 5002330829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_394330829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(394330829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 394330829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_394330829 h2 t
  · exact cover_1024000000_906330829 h2 t

private theorem cover_102400000_87130829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(87130829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 87130829 102400000 t
  intro u t
  fin_cases u
  · exact certify 87130829 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 189530829 512000000 9 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_291930829 h2 t
  · exact cover_512000000_394330829 h2 t
  · exact certify 496730829 512000000 6 10 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_35930829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(35930829+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 35930829 51200000 t
  intro u t
  fin_cases u
  · exact cover_102400000_35930829 h2 t
  · exact cover_102400000_87130829 h2 t

private theorem cover_102400000_46170829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(46170829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 46170829 102400000 t
  intro u t
  fin_cases u
  · exact certify 46170829 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 148570829 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 250970829 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 353370829 512000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 455770829 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_97370829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(97370829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 97370829 102400000 t
  intro u t
  fin_cases u
  · exact certify 97370829 512000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 199770829 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 302170829 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 404570829 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 506970829 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_46170829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(46170829+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 46170829 51200000 t
  intro u t
  fin_cases u
  · exact cover_102400000_46170829 t
  · exact cover_102400000_97370829 t

private theorem cover_10240000_5210829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(5210829+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 5210829 10240000 t
  intro u t
  fin_cases u
  · exact certify 5210829 51200000 8 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_51200000_15450829 h2 t
  · exact certify 25690829 51200000 3 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_51200000_35930829 h2 t
  · exact cover_51200000_46170829 t

private theorem cover_512000000_263258829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(263258829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 263258829 512000000 t
  intro u t
  fin_cases u
  · exact certify 263258829 1024000000 11 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 775258829 1024000000 10 15 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_365658829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(365658829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 365658829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 365658829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1389658829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2413658829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3437658829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4461658829 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_365658829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(365658829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 365658829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_365658829 t
  · exact certify 877658829 1024000000 11 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_980058829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(980058829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 980058829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 980058829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2004058829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3028058829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4052058829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (5076058829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_512000000_468058829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(468058829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 468058829 512000000 t
  intro u t
  fin_cases u
  · exact certify 468058829 1024000000 11 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_1024000000_980058829 h2 t

private theorem cover_102400000_58458829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(58458829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 58458829 102400000 t
  intro u t
  fin_cases u
  · exact certify 58458829 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 160858829 512000000 7 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_263258829 t
  · exact cover_512000000_365658829 t
  · exact cover_512000000_468058829 h2 t

private theorem cover_51200000_7258829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(7258829+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 7258829 51200000 t
  intro u t
  fin_cases u
  · exact certify 7258829 102400000 11 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_102400000_58458829 h2 t

private theorem cover_1024000000_201818829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(201818829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 201818829 1024000000 t
  intro u t
  fin_cases u
  · exact h2 (201818829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (1225818829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (2249818829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3273818829 5120000000 8 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4297818829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_713818829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(713818829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 713818829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 713818829 5120000000 8 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1737818829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (2761818829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (3785818829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4809818829 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_201818829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(201818829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 201818829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_201818829 h2 t
  · exact cover_1024000000_713818829 h2 t

private theorem cover_1024000000_509018829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(509018829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 509018829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 509018829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (1533018829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (2557018829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (3581018829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4605018829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_509018829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(509018829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 509018829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_509018829 h2 t
  · exact certify 1021018829 1024000000 10 15 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_99418829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(99418829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 99418829 102400000 t
  intro u t
  fin_cases u
  · exact certify 99418829 512000000 7 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_201818829 h2 t
  · exact certify 304218829 512000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 406618829 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_509018829 h2 t

private theorem cover_51200000_48218829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(48218829+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 48218829 51200000 t
  intro u t
  fin_cases u
  · exact certify 48218829 102400000 11 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_102400000_99418829 h2 t

private theorem cover_10240000_7258829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(7258829+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 7258829 10240000 t
  intro u t
  fin_cases u
  · exact cover_51200000_7258829 h2 t
  · exact certify 17498829 51200000 6 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 27738829 51200000 9 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 37978829 51200000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_51200000_48218829 h2 t

private theorem cover_2048000_1114829 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(1114829+2048000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 1114829 2048000 t
  intro u t
  fin_cases u
  · exact cover_10240000_1114829 t
  · exact cover_10240000_3162829 t
  · exact cover_10240000_5210829 h2 t
  · exact cover_10240000_7258829 h2 t
  · exact certify 9306829 10240000 2 4 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_10240000_7668429 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(7668429+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 7668429 10240000 t
  intro u t
  fin_cases u
  · exact certify 7668429 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 17908429 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 28148429 51200000 3 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 38388429 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 48628429 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_9716429 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(9716429+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 9716429 512000000 t
  intro u t
  fin_cases u
  · exact certify 9716429 1024000000 11 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 521716429 1024000000 15 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_112116429 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(112116429+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 112116429 512000000 t
  intro u t
  fin_cases u
  · exact certify 112116429 1024000000 10 15 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 624116429 1024000000 11 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_316916429 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(316916429+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 316916429 512000000 t
  intro u t
  fin_cases u
  · exact certify 316916429 1024000000 15 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 828916429 1024000000 11 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_9716429 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(9716429+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 9716429 102400000 t
  intro u t
  fin_cases u
  · exact cover_512000000_9716429 t
  · exact cover_512000000_112116429 t
  · exact certify 214516429 512000000 9 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_316916429 t
  · exact certify 419316429 512000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_60916429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(60916429+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 60916429 1024000000 t
  intro u t
  fin_cases u
  · exact certify 60916429 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (1084916429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 2108916429 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (3132916429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4156916429 5120000000 8 13 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_60916429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(60916429+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 60916429 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_60916429 h2 t
  · exact certify 572916429 1024000000 13 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_265716429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(265716429+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 265716429 1024000000 t
  intro u t
  fin_cases u
  · exact certify 265716429 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (1289716429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (2313716429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3337716429 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4361716429 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_265716429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(265716429+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 265716429 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_265716429 h2 t
  · exact certify 777716429 1024000000 13 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_880116429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(880116429+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 880116429 1024000000 t
  intro u t
  fin_cases u
  · exact certify 880116429 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1904116429 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2928116429 5120000000 8 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (3952116429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (4976116429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_512000000_368116429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(368116429+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 368116429 512000000 t
  intro u t
  fin_cases u
  · exact certify 368116429 1024000000 13 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_1024000000_880116429 h2 t

private theorem cover_1024000000_470516429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(470516429+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 470516429 1024000000 t
  intro u t
  fin_cases u
  · exact certify 470516429 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1494516429 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2518516429 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (3542516429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (4566516429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_512000000_470516429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(470516429+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 470516429 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_470516429 h2 t
  · exact certify 982516429 1024000000 13 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_60916429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(60916429+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 60916429 102400000 t
  intro u t
  fin_cases u
  · exact cover_512000000_60916429 h2 t
  · exact certify 163316429 512000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_265716429 h2 t
  · exact cover_512000000_368116429 h2 t
  · exact cover_512000000_470516429 h2 t

private theorem cover_51200000_9716429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(9716429+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 9716429 51200000 t
  intro u t
  fin_cases u
  · exact cover_102400000_9716429 t
  · exact cover_102400000_60916429 h2 t

private theorem cover_1024000000_224756429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(224756429+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 224756429 1024000000 t
  intro u t
  fin_cases u
  · exact h2 (224756429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1248756429 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h2 (2272756429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (3296756429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h2 (4320756429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_512000000_224756429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(224756429+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 224756429 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_224756429 h2 t
  · exact certify 736756429 1024000000 13 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_19956429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(19956429+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 19956429 102400000 t
  intro u t
  fin_cases u
  · exact certify 19956429 512000000 6 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 122356429 512000000 7 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_224756429 h2 t
  · exact certify 327156429 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 429556429 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_480756429 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(480756429+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 480756429 512000000 t
  intro u t
  fin_cases u
  · exact certify 480756429 1024000000 15 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 992756429 1024000000 10 15 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_71156429 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(71156429+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 71156429 102400000 t
  intro u t
  fin_cases u
  · exact certify 71156429 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 173556429 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 275956429 512000000 6 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 378356429 512000000 7 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_480756429 t

private theorem cover_51200000_19956429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(19956429+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 19956429 51200000 t
  intro u t
  fin_cases u
  · exact cover_102400000_19956429 h2 t
  · exact cover_102400000_71156429 t

private theorem cover_10240000_9716429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(9716429+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 9716429 10240000 t
  intro u t
  fin_cases u
  · exact cover_51200000_9716429 h2 t
  · exact cover_51200000_19956429 h2 t
  · exact certify 30196429 51200000 2 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 40436429 51200000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 50676429 51200000 8 11 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_2048000_1524429 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(1524429+2048000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 1524429 2048000 t
  intro u t
  fin_cases u
  · exact certify 1524429 10240000 1 3 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3572429 10240000 2 4 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 5620429 10240000 3 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_10240000_7668429 t
  · exact cover_10240000_9716429 h2 t

private theorem cover_10240000_3982029 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(3982029+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 3982029 10240000 t
  intro u t
  fin_cases u
  · exact certify 3982029 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 14222029 51200000 1 4 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 24462029 51200000 2 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 34702029 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 44942029 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_2048000_1934029 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(1934029+2048000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 1934029 2048000 t
  intro u t
  fin_cases u
  · exact certify 1934029 10240000 10 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_10240000_3982029 t
  · exact certify 6030029 10240000 7 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 8078029 10240000 3 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 10126029 10240000 4 6 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_409600_295629 (h2 : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(295629+409600*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 295629 409600 t
  intro u t
  fin_cases u
  · exact certify 295629 2048000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 705229 2048000 11 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_2048000_1114829 h2 t
  · exact cover_2048000_1524429 h2 t
  · exact cover_2048000_1934029 t

private theorem cover_102400000_20570829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(20570829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 20570829 102400000 t
  intro u t
  fin_cases u
  · exact certify 20570829 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 122970829 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 225370829 512000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 327770829 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 430170829 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_71770829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(71770829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 71770829 102400000 t
  intro u t
  fin_cases u
  · exact certify 71770829 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 174170829 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 276570829 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 378970829 512000000 5 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 481370829 512000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_20570829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(20570829+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 20570829 51200000 t
  intro u t
  fin_cases u
  · exact cover_102400000_20570829 t
  · exact cover_102400000_71770829 t

private theorem cover_1024000000_41050829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(41050829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 41050829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 41050829 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1065050829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2089050829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (3113050829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4137050829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_41050829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(41050829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 41050829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_41050829 h3 t
  · exact certify 553050829 1024000000 11 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_860250829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(860250829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 860250829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 860250829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1884250829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 2908250829 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (3932250829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4956250829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_348250829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(348250829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 348250829 512000000 t
  intro u t
  fin_cases u
  · exact certify 348250829 1024000000 10 15 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_1024000000_860250829 h3 t

private theorem cover_1024000000_450650829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(450650829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 450650829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 450650829 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1474650829 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2498650829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3522650829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4546650829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_450650829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(450650829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 450650829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_450650829 t
  · exact certify 962650829 1024000000 11 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_41050829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(41050829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 41050829 102400000 t
  intro u t
  fin_cases u
  · exact cover_512000000_41050829 h3 t
  · exact certify 143450829 512000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 245850829 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_348250829 h3 t
  · exact cover_512000000_450650829 t

private theorem cover_1024000000_92250829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92250829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 92250829 1024000000 t
  intro u t
  fin_cases u
  · exact h3 (92250829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1116250829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2140250829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3164250829 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (4188250829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_1024000000_604250829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(604250829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 604250829 1024000000 t
  intro u t
  fin_cases u
  · exact h3 (604250829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (1628250829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (2652250829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3676250829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4700250829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_92250829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92250829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 92250829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_92250829 h3 t
  · exact cover_1024000000_604250829 h3 t

private theorem cover_1024000000_194650829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(194650829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 194650829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 194650829 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1218650829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2242650829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3266650829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4290650829 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_706650829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(706650829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 706650829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 706650829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1730650829 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2754650829 5120000000 5 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3778650829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4802650829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_194650829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(194650829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 194650829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_194650829 t
  · exact cover_1024000000_706650829 t

private theorem cover_1024000000_809050829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(809050829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 809050829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 809050829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1833050829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 2857050829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (3881050829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4905050829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_297050829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(297050829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 297050829 512000000 t
  intro u t
  fin_cases u
  · exact certify 297050829 1024000000 10 15 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_1024000000_809050829 h3 t

private theorem cover_102400000_92250829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(92250829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 92250829 102400000 t
  intro u t
  fin_cases u
  · exact cover_512000000_92250829 h3 t
  · exact cover_512000000_194650829 t
  · exact cover_512000000_297050829 h3 t
  · exact certify 399450829 512000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 501850829 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_41050829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(41050829+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 41050829 51200000 t
  intro u t
  fin_cases u
  · exact cover_102400000_41050829 h3 t
  · exact cover_102400000_92250829 h3 t

private theorem cover_10240000_90829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(90829+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 90829 10240000 t
  intro u t
  fin_cases u
  · exact certify 90829 51200000 3 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 10330829 51200000 9 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_51200000_20570829 t
  · exact certify 30810829 51200000 8 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_51200000_41050829 h3 t

private theorem cover_1024000000_2138829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(2138829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 2138829 1024000000 t
  intro u t
  fin_cases u
  · exact h3 (2138829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (1026138829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 2050138829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3074138829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (4098138829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_1024000000_514138829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(514138829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 514138829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 514138829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1538138829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (2562138829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (3586138829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4610138829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_2138829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(2138829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 2138829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_2138829 h3 t
  · exact cover_1024000000_514138829 h3 t

private theorem cover_1024000000_104538829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(104538829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 104538829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 104538829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1128538829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (2152538829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3176538829 5120000000 8 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (4200538829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_1024000000_616538829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(616538829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 616538829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 616538829 5120000000 8 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1640538829 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2664538829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3688538829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (4712538829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_512000000_104538829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(104538829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 104538829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_104538829 h3 t
  · exact cover_1024000000_616538829 h3 t

private theorem cover_1024000000_206938829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(206938829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 206938829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 206938829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1230938829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (2254938829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3278938829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (4302938829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_1024000000_718938829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(718938829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 718938829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 718938829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1742938829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 2766938829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (3790938829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (4814938829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_512000000_206938829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(206938829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 206938829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_206938829 h3 t
  · exact cover_1024000000_718938829 h3 t

private theorem cover_102400000_2138829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(2138829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 2138829 102400000 t
  intro u t
  fin_cases u
  · exact cover_512000000_2138829 h3 t
  · exact cover_512000000_104538829 h3 t
  · exact cover_512000000_206938829 h3 t
  · exact certify 309338829 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 411738829 512000000 6 10 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_360538829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(360538829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 360538829 512000000 t
  intro u t
  fin_cases u
  · exact certify 360538829 1024000000 11 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 872538829 1024000000 10 15 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_462938829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(462938829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 462938829 1024000000 t
  intro u t
  fin_cases u
  · exact h3 (462938829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1486938829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2510938829 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (3534938829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4558938829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_462938829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(462938829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 462938829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_462938829 h3 t
  · exact certify 974938829 1024000000 11 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_53338829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(53338829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 53338829 102400000 t
  intro u t
  fin_cases u
  · exact certify 53338829 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 155738829 512000000 6 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 258138829 512000000 9 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_360538829 t
  · exact cover_512000000_462938829 h3 t

private theorem cover_51200000_2138829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(2138829+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 2138829 51200000 t
  intro u t
  fin_cases u
  · exact cover_102400000_2138829 h3 t
  · exact cover_102400000_53338829 h3 t

private theorem cover_1024000000_125018829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(125018829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 125018829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 125018829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1149018829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (2173018829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3197018829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (4221018829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_1024000000_637018829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(637018829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 637018829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 637018829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1661018829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 2685018829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3709018829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (4733018829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_512000000_125018829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(125018829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 125018829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_125018829 h3 t
  · exact cover_1024000000_637018829 h3 t

private theorem cover_1024000000_329818829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(329818829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 329818829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 329818829 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1353818829 5120000000 8 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2377818829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (3401818829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4425818829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_841818829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(841818829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 841818829 1024000000 t
  intro u t
  fin_cases u
  · exact h3 (841818829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1865818829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (2889818829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3913818829 5120000000 8 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4937818829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_329818829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(329818829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 329818829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_329818829 h3 t
  · exact cover_1024000000_841818829 h3 t

private theorem cover_102400000_22618829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(22618829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 22618829 102400000 t
  intro u t
  fin_cases u
  · exact certify 22618829 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_125018829 h3 t
  · exact certify 227418829 512000000 7 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_329818829 h3 t
  · exact certify 432218829 512000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_73818829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(73818829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 73818829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 73818829 5120000000 8 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1097818829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (2121818829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3145818829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (4169818829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_1024000000_585818829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(585818829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 585818829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 585818829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1609818829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 2633818829 5120000000 8 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3657818829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (4681818829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_512000000_73818829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(73818829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 73818829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_73818829 h3 t
  · exact cover_1024000000_585818829 h3 t

private theorem cover_1024000000_381018829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(381018829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 381018829 1024000000 t
  intro u t
  fin_cases u
  · exact h3 (381018829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1405018829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2429018829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3453018829 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4477018829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_893018829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(893018829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 893018829 1024000000 t
  intro u t
  fin_cases u
  · exact h3 (893018829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1917018829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (2941018829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3965018829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4989018829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_381018829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(381018829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 381018829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_381018829 h3 t
  · exact cover_1024000000_893018829 h3 t

private theorem cover_102400000_73818829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(73818829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 73818829 102400000 t
  intro u t
  fin_cases u
  · exact cover_512000000_73818829 h3 t
  · exact certify 176218829 512000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 278618829 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_381018829 h3 t
  · exact certify 483418829 512000000 7 11 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_22618829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(22618829+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 22618829 51200000 t
  intro u t
  fin_cases u
  · exact cover_102400000_22618829 h3 t
  · exact cover_102400000_73818829 h3 t

private theorem cover_1024000000_135258829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(135258829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 135258829 1024000000 t
  intro u t
  fin_cases u
  · exact h3 (135258829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (1159258829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (2183258829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3207258829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4231258829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_647258829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(647258829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 647258829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 647258829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1671258829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (2695258829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3719258829 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (4743258829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_512000000_135258829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(135258829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 135258829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_135258829 h3 t
  · exact cover_1024000000_647258829 h3 t

private theorem cover_1024000000_749658829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(749658829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 749658829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 749658829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1773658829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2797658829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (3821658829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4845658829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_237658829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(237658829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 237658829 512000000 t
  intro u t
  fin_cases u
  · exact certify 237658829 1024000000 10 15 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_1024000000_749658829 h3 t

private theorem cover_1024000000_340058829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(340058829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 340058829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 340058829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1364058829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 2388058829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3412058829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (4436058829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_1024000000_852058829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(852058829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 852058829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 852058829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1876058829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 2900058829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (3924058829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4948058829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_340058829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(340058829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 340058829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_340058829 h3 t
  · exact cover_1024000000_852058829 h3 t

private theorem cover_102400000_32858829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(32858829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 32858829 102400000 t
  intro u t
  fin_cases u
  · exact certify 32858829 512000000 7 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_135258829 h3 t
  · exact cover_512000000_237658829 h3 t
  · exact cover_512000000_340058829 h3 t
  · exact certify 442458829 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_84058829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(84058829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 84058829 1024000000 t
  intro u t
  fin_cases u
  · exact h3 (84058829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1108058829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2132058829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (3156058829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4180058829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_596058829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(596058829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 596058829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 596058829 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1620058829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (2644058829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3668058829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4692058829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_84058829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(84058829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 84058829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_84058829 h3 t
  · exact cover_1024000000_596058829 h3 t

private theorem cover_1024000000_391258829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(391258829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 391258829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 391258829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1415258829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (2439258829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (3463258829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4487258829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_903258829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(903258829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 903258829 1024000000 t
  intro u t
  fin_cases u
  · exact h3 (903258829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1927258829 5120000000 6 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2951258829 5120000000 7 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3975258829 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (4999258829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_512000000_391258829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(391258829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 391258829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_391258829 h3 t
  · exact cover_1024000000_903258829 h3 t

private theorem cover_1024000000_493658829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(493658829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 493658829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 493658829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1517658829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (2541658829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3565658829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4589658829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_1005658829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(1005658829+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 1005658829 1024000000 t
  intro u t
  fin_cases u
  · exact certify 1005658829 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2029658829 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3053658829 5120000000 4 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4077658829 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (5101658829+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_512000000_493658829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(493658829+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 493658829 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_493658829 h3 t
  · exact cover_1024000000_1005658829 h3 t

private theorem cover_102400000_84058829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(84058829+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 84058829 102400000 t
  intro u t
  fin_cases u
  · exact cover_512000000_84058829 h3 t
  · exact certify 186458829 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 288858829 512000000 7 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_391258829 h3 t
  · exact cover_512000000_493658829 h3 t

private theorem cover_51200000_32858829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(32858829+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 32858829 51200000 t
  intro u t
  fin_cases u
  · exact cover_102400000_32858829 h3 t
  · exact cover_102400000_84058829 h3 t

private theorem cover_10240000_2138829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(2138829+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 2138829 10240000 t
  intro u t
  fin_cases u
  · exact cover_51200000_2138829 h3 t
  · exact certify 12378829 51200000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_51200000_22618829 h3 t
  · exact cover_51200000_32858829 h3 t
  · exact certify 43098829 51200000 6 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_10240000_6234829 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(6234829+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 6234829 10240000 t
  intro u t
  fin_cases u
  · exact certify 6234829 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 16474829 51200000 2 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 26714829 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 36954829 51200000 1 4 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 47194829 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_2048000_90829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(90829+2048000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 90829 2048000 t
  intro u t
  fin_cases u
  · exact cover_10240000_90829 h3 t
  · exact cover_10240000_2138829 h3 t
  · exact certify 4186829 10240000 2 4 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_10240000_6234829 t
  · exact certify 8282829 10240000 10 13 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_10240000_2548429 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(2548429+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 2548429 10240000 t
  intro u t
  fin_cases u
  · exact certify 2548429 51200000 3 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 12788429 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 23028429 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 33268429 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 43508429 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_45556429 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(45556429+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 45556429 102400000 t
  intro u t
  fin_cases u
  · exact certify 45556429 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 147956429 512000000 6 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 250356429 512000000 7 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 352756429 512000000 9 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 455156429 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_608756429 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(608756429+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 608756429 1024000000 t
  intro u t
  fin_cases u
  · exact certify 608756429 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1632756429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (2656756429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (3680756429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (4704756429+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_512000000_96756429 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(96756429+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 96756429 512000000 t
  intro u t
  fin_cases u
  · exact certify 96756429 1024000000 11 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_1024000000_608756429 h3 t

private theorem cover_102400000_96756429 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(96756429+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 96756429 102400000 t
  intro u t
  fin_cases u
  · exact cover_512000000_96756429 h3 t
  · exact certify 199156429 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 301556429 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 403956429 512000000 6 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 506356429 512000000 7 11 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_45556429 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(45556429+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 45556429 51200000 t
  intro u t
  fin_cases u
  · exact cover_102400000_45556429 t
  · exact cover_102400000_96756429 h3 t

private theorem cover_10240000_4596429 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(4596429+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 4596429 10240000 t
  intro u t
  fin_cases u
  · exact certify 4596429 51200000 2 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 14836429 51200000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 25076429 51200000 8 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 35316429 51200000 9 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_51200000_45556429 h3 t

private theorem cover_2048000_500429 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(500429+2048000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 500429 2048000 t
  intro u t
  fin_cases u
  · exact certify 500429 10240000 3 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_10240000_2548429 t
  · exact cover_10240000_4596429 h3 t
  · exact certify 6644429 10240000 1 3 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 8692429 10240000 2 4 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_7054029 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(7054029+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 7054029 51200000 t
  intro u t
  fin_cases u
  · exact certify 7054029 102400000 11 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 58254029 102400000 12 13 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_17294029 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(17294029+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 17294029 51200000 t
  intro u t
  fin_cases u
  · exact certify 17294029 102400000 12 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 68494029 102400000 11 13 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_27534029 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(27534029+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 27534029 51200000 t
  intro u t
  fin_cases u
  · exact certify 27534029 102400000 11 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 78734029 102400000 12 13 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_48014029 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(48014029+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 48014029 51200000 t
  intro u t
  fin_cases u
  · exact certify 48014029 102400000 11 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 99214029 102400000 12 13 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_10240000_7054029 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(7054029+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 7054029 10240000 t
  intro u t
  fin_cases u
  · exact cover_51200000_7054029 t
  · exact cover_51200000_17294029 t
  · exact cover_51200000_27534029 t
  · exact certify 37774029 51200000 7 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_51200000_48014029 t

private theorem cover_10240000_9102029 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(9102029+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 9102029 10240000 t
  intro u t
  fin_cases u
  · exact certify 9102029 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 19342029 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 29582029 51200000 5 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 39822029 51200000 1 4 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 50062029 51200000 2 5 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_2048000_910029 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(910029+2048000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 910029 2048000 t
  intro u t
  fin_cases u
  · exact certify 910029 10240000 7 9 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 2958029 10240000 3 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 5006029 10240000 4 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_10240000_7054029 t
  · exact cover_10240000_9102029 t

private theorem cover_512000000_175809229 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(175809229+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 175809229 512000000 t
  intro u t
  fin_cases u
  · exact certify 175809229 1024000000 10 15 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 687809229 1024000000 13 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_73409229 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(73409229+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 73409229 102400000 t
  intro u t
  fin_cases u
  · exact certify 73409229 512000000 3 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_175809229 t
  · exact certify 278209229 512000000 8 12 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 380609229 512000000 2 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 483009229 512000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_51200000_22209229 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(22209229+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 22209229 51200000 t
  intro u t
  fin_cases u
  · exact certify 22209229 102400000 10 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_102400000_73409229 t

private theorem cover_1024000000_749249229 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(749249229+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 749249229 1024000000 t
  intro u t
  fin_cases u
  · exact certify 749249229 5120000000 8 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1773249229 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (2797249229+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (3821249229+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (4845249229+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)

private theorem cover_512000000_237249229 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(237249229+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 237249229 512000000 t
  intro u t
  fin_cases u
  · exact certify 237249229 1024000000 13 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_1024000000_749249229 h3 t

private theorem cover_1024000000_339649229 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(339649229+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 339649229 1024000000 t
  intro u t
  fin_cases u
  · exact certify 339649229 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (1363649229+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (2387649229+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 3411649229 5120000000 8 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4435649229 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_339649229 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(339649229+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 339649229 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_339649229 h3 t
  · exact certify 851649229 1024000000 13 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_32449229 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(32449229+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 32449229 102400000 t
  intro u t
  fin_cases u
  · exact certify 32449229 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 134849229 512000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_237249229 h3 t
  · exact cover_512000000_339649229 h3 t
  · exact certify 442049229 512000000 6 10 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_83649229 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(83649229+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 83649229 1024000000 t
  intro u t
  fin_cases u
  · exact h3 (83649229+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (1107649229+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 2131649229 5120000000 8 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 3155649229 5120000000 3 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 4179649229 5120000000 2 7 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_83649229 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(83649229+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 83649229 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_83649229 h3 t
  · exact certify 595649229 1024000000 11 14 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_1024000000_493249229 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(493249229+1024000000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 493249229 1024000000 t
  intro u t
  fin_cases u
  · exact certify 493249229 5120000000 1 6 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 1517249229 5120000000 9 14 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h3 (2541249229+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact h3 (3565249229+5120000000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 4589249229 5120000000 8 13 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_512000000_493249229 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(493249229+512000000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 493249229 512000000 t
  intro u t
  fin_cases u
  · exact cover_1024000000_493249229 h3 t
  · exact certify 1005249229 1024000000 10 15 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_102400000_83649229 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(83649229+102400000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 83649229 102400000 t
  intro u t
  fin_cases u
  · exact cover_512000000_83649229 h3 t
  · exact certify 186049229 512000000 6 10 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 288449229 512000000 1 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 390849229 512000000 4 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_512000000_493249229 h3 t

private theorem cover_51200000_32449229 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(32449229+51200000*t))^k) := by
  apply lift_2 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 32449229 51200000 t
  intro u t
  fin_cases u
  · exact cover_102400000_32449229 h3 t
  · exact cover_102400000_83649229 h3 t

private theorem cover_10240000_1729229 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(1729229+10240000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 1729229 10240000 t
  intro u t
  fin_cases u
  · exact certify 1729229 51200000 2 5 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 11969229 51200000 4 7 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_51200000_22209229 t
  · exact cover_51200000_32449229 h3 t
  · exact certify 42689229 51200000 1 4 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_2048000_1729229 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(1729229+2048000*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 1729229 2048000 t
  intro u t
  fin_cases u
  · exact cover_10240000_1729229 h3 t
  · exact certify 3777229 10240000 9 11 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 5825229 10240000 10 13 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 7873229 10240000 1 3 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact certify 9921229 10240000 7 9 t (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cover_409600_90829 (h3 : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(90829+409600*t))^k) := by
  apply lift_5 (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 90829 409600 t
  intro u t
  fin_cases u
  · exact cover_2048000_90829 h3 t
  · exact cover_2048000_500429 h3 t
  · exact cover_2048000_910029 t
  · exact certify 1319629 2048000 7 8 t (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cover_2048000_1729229 h3 t

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a217157_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 n _ hn
  have eq := Nat.mod_add_div n 2048000
  rw [← eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with e | e | e <;> rw [e]
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_409600_206029 h1 (n/2048000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_409600_295629 h2 (n/2048000)
  · simpa only [Nat.mul_add, ← Nat.mul_assoc] using cover_409600_90829 h3 (n/2048000)

end OMA.R_oeis_a217157_R1_H1_R1_H2_R1_H1_R1
