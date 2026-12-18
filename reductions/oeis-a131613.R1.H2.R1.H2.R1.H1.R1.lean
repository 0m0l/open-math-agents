import OMAReductions.R_oeis_a131613_R1_H2_R1_H2_R1
import Mathlib

/-! An exact first-order period lift lets the residual problem discard
all exponent classes with a 9 among their last 63 decimal digits. -/


namespace ThreeDigitLifts

private theorem linear_term (x n : ℕ) : ∃ r : ℕ, (1+x)^n=1+n*x+x^2*r := by
  induction n with
  | zero => exact ⟨0,by ring⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨n+r*(1+x),?_⟩
    rw [pow_succ,hr]
    ring

/-- At each level j the first new decimal digit of the period power is 1. -/
theorem first_order_period (j : ℕ) :
    ∃ t : ℕ, 3^(500*10^j)=1+(10000*10^j)*(1+10*t) := by
  induction j with
  | zero =>
    have hb : 3^500 % 100000 = 10001 := by decide +kernel
    refine ⟨3^500/100000,?_⟩
    simp only [pow_zero,mul_one]
    have h := Nat.mod_add_div (3^500) 100000
    rw [hb] at h
    omega
  | succ j ih =>
    obtain ⟨t,ht⟩ := ih
    let M : ℕ := 10000*10^j
    have hM : M=100*(100*10^j) := by dsimp [M]; ring
    obtain ⟨r,hr⟩ := linear_term (M*(1+10*t)) 10
    refine ⟨t+(100*10^j)*(1+10*t)^2*r,?_⟩
    rw [pow_succ, ← mul_assoc, pow_mul, ht]
    rw [show 10000*(10^j*10)=M*10 by dsimp [M]; ring]
    change (1+M*(1+10*t))^10=1+(M*10)*(1+10*(t+(100*10^j)*(1+10*t)^2*r))
    rw [hr]
    have hquad : (M*(1+10*t))^2*r=100*M*((100*10^j)*(1+10*t)^2*r) := by
      calc
        _ = M*(M*(1+10*t)^2*r) := by ring
        _ = _ := by
          rw [show M*(1+10*t)^2*r=(100*(100*10^j))*(1+10*t)^2*r by rw [← hM]]
          ring
    rw [hquad]
    ring

/-- Lifting by r periods adds a prescribed multiple of the old decimal
modulus, up to the following decimal modulus. -/
theorem shift_expansion (j k r : ℕ) : ∃ s : ℕ,
    3^(k+r*(500*10^j))=3^k+(10000*10^j)*(r*3^k+10*s) := by
  obtain ⟨t,ht⟩ := first_order_period j
  let M : ℕ := 10000*10^j
  have hM : M=10*(1000*10^j) := by dsimp [M]; ring
  obtain ⟨u,hu⟩ := linear_term (M*(1+10*t)) r
  refine ⟨3^k*(r*t+(1000*10^j)*(1+10*t)^2*u),?_⟩
  rw [pow_add, mul_comm r (500*10^j), pow_mul, ht]
  change 3^k*(1+M*(1+10*t))^r=3^k+M*(r*3^k+10*(3^k*(r*t+(1000*10^j)*(1+10*t)^2*u)))
  rw [hu]
  calc
    _ = 3^k+M*(r*3^k+10*(3^k*(r*t+(1000*10^j)*(1+10*t)^2*u))) := by
      conv_lhs =>
        rw [show 1 + r * (M * (1 + 10 * t)) + (M * (1 + 10 * t))^2*u =
          1 + r * (M * (1 + 10 * t)) + M*(M*(1+10*t)^2*u) by ring]
        rw [show M*(M*(1+10*t)^2*u)=M*((10*(1000*10^j))*(1+10*t)^2*u) by rw [← hM]]
      ring

/-- Lower digits are unchanged and the next digit advances by the units
residue of the original power. -/
theorem next_digit_lift (j k r : ℕ) :
    (3^(k+r*(500*10^j)) / 10^(j+4))%10 = ((3^k / 10^(j+4)) + r*(3^k%10))%10 := by
  obtain ⟨s,hs⟩ := shift_expansion j k r
  rw [hs, show 10^(j+4)=10000*10^j by rw [pow_add]; norm_num; ring]
  let M : ℕ := 10000*10^j
  change ((3^k+M*(r*3^k+10*s))/M)%10 = (3^k/M+r*(3^k%10))%10
  rw [Nat.add_mul_div_left _ _ (by positivity : 0 < M), ← Nat.add_assoc]
  rw [Nat.add_mod, Nat.mul_mod]
  simp [Nat.add_mod, Nat.mul_mod]

private theorem unit_of_three (k : ℕ) :
    3^k%10=1 ∨ 3^k%10=3 ∨ 3^k%10=7 ∨ 3^k%10=9 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h|h|h|h <;> norm_num [h]

/-- Each exponent class has exactly one next-digit lift containing 9. -/
theorem unique_nine_lift (j k : ℕ) :
    ∃! r : Fin 10, (3^(k+r.val*(500*10^j)) / 10^(j+4))%10 = 9 := by
  have table : ∀ a b : Fin 10, (b.val=1 ∨ b.val=3 ∨ b.val=7 ∨ b.val=9) →
      ∃! r : Fin 10, (a.val+r.val*b.val)%10=9 := by
    simp only [ExistsUnique]
    decide +kernel
  let a : Fin 10 := ⟨3^k/10^(j+4)%10, Nat.mod_lt _ (by decide)⟩
  let b : Fin 10 := ⟨3^k%10, Nat.mod_lt _ (by decide)⟩
  obtain ⟨r,hr,hu⟩ := table a b (unit_of_three k)
  have shape (t : Fin 10) : (3^(k+t.val*(500*10^j))/10^(j+4))%10 = (a.val+t.val*b.val)%10 := by
    rw [next_digit_lift]
    dsimp only [a,b]
    simp [Nat.add_mod]
  exact ⟨r,(shape r).trans hr,fun t ht => hu t ((shape t).symm.trans ht)⟩

/-- A power's last d digits depend on its exponent modulo the period. -/
theorem trailing_period (j k : ℕ) :
    3^k% (10000*10^j) = 3^(k % (500*10^j)) % (10000*10^j) := by
  let P := 500*10^j
  have he : k = k%P+(k/P)*P := by simpa only [Nat.mul_comm (k/P) P] using (Nat.mod_add_div k P).symm
  obtain ⟨s,hs⟩ := shift_expansion j (k%P) (k/P)
  change 3^k%(10000*10^j) = 3^(k%P)%(10000*10^j)
  conv_lhs => rw [he,hs]
  simp

/-- The digit at any position below d can be read from the d-digit suffix. -/
theorem digit_from_suffix (x i d : ℕ) (hi : i < d) :
    x / 10^i % 10 = (x % 10^d) / 10^i % 10 := by
  have hd : 10^i * 10 ∣ 10^d := by rw [← pow_succ]; exact Nat.pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10^d), Nat.mod_mod_of_dvd x hd]

/-- A period lift keeps the old suffix and changes only its new digit. -/
theorem old_digit_lift (j k r i : ℕ) (hi : i<j+4) :
    (3^(k+r*(500*10^j))/10^i)%10 = (3^k/10^i)%10 := by
  rw [digit_from_suffix _ _ _ hi, digit_from_suffix (3^k) _ _ hi]
  obtain ⟨s,hs⟩ := shift_expansion j k r
  rw [show 10^(j+4)=10000*10^j by rw [pow_add]; norm_num; ring, hs]
  simp

end ThreeDigitLifts

namespace OMA.R_oeis_a131613_R1_H2_R1_H2_R1_H1_R1


/-- Residual classes with even exponent and no 9 in the 63-digit suffix. -/
def H1 : Prop := ∀ k : ℕ, 10^9 < k →
  k%5000 ∈ ([124,624,1124,1624,2124,2624,3124,3624,4624,125,625,1125,1625,2125,2625,3125,3625,4625,629,1129,1629,2129,2629,3129,3629,4129,4629,132,632,1132,
    1632,2632,3132,3632,4132,4632,133,1133,1633,2133,2633,3133,3633,4133,4633,135,635,1635,2135,2635,3135,3635,4135,4635,136,636,1136,2136,2636,3136,
    3636,4136,4636,137,637,1137,1637,2137,2637,3137,4137,4637,139,639,1639,2139,2639,3139,3639,4139,4639,140,640,1140,1640,2640,3140,3640,4140,4640,
    141,641,1141,1641,2141,2641,3141,3641,4641,143,643,1143,1643,2143,2643,3643,4143,4643,144,644,1144,1644,2144,2644,3144,3644,4644,145,645,1145,
    1645,2145,3145,3645,4145,4645,147,647,1147,1647,2147,2647,3147,4147,4647,148,648,1148,1648,2148,2648,3148,3648,4148,149,649,1149,1649,2149,2649,
    3649,4149,4649,151,651,1151,1651,2151,3151,3651,4151,4651,152,652,1152,1652,2152,2652,3652,4152,4652,153,653,1153,2153,2653,3153,3653,4153,4653,
    155,1155,1655,2155,2655,3155,3655,4155,4655,156,656,1656,2156,2656,3156,3656,4156,4656,157,657,1157,1657,2157,2657,3157,3657,4157,159,659,1159,
    2159,2659,3159,3659,4159,4659,160,660,1160,1660,2660,3160,3660,4160,4660,161,1161,1661,2161,2661,3161,3661,4161,4661,663,1163,1663,2163,2663,3163,
    3663,4163,4663,164,664,1664,2164,2664,3164,3664,4164,4664,165,665,1165,1665,2165,2665,3665,4165,4665,167,1167,1667,2167,2667,3167,3667,4167,4667,
    168,668,1668,2168,2668,3168,3668,4168,4668,169,669,1169,1669,2169,2669,3169,3669,4169,671,1171,1671,2171,2671,3171,3671,4171,4671,172,672,1672,
    2172,2672,3172,3672,4172,4672,175,675,1175,1675,2675,3175,3675,4175,4675,177,677,1677,2177,2677,3177,3677,4177,4677,181,681,1181,1681,2181,2681,
    3181,3681,4681,184,1184,1684,2184,2684,3184,3684,4184,4684,185,1185,1685,2185,2685] : List ℕ) →
  Even k → (∀ i < 63, (3^(k%(500*10^59))%10^63)/10^i%10 ≠ 9) →
  9 ∈ Nat.digits 10 (3^k)


/-- Residual classes with odd exponent and no 9 in the 63-digit suffix. -/
def H2 : Prop := ∀ k : ℕ, 10^9 < k →
  k%5000 ∈ ([124,624,1124,1624,2124,2624,3124,3624,4624,125,625,1125,1625,2125,2625,3125,3625,4625,629,1129,1629,2129,2629,3129,3629,4129,4629,132,632,1132,
    1632,2632,3132,3632,4132,4632,133,1133,1633,2133,2633,3133,3633,4133,4633,135,635,1635,2135,2635,3135,3635,4135,4635,136,636,1136,2136,2636,3136,
    3636,4136,4636,137,637,1137,1637,2137,2637,3137,4137,4637,139,639,1639,2139,2639,3139,3639,4139,4639,140,640,1140,1640,2640,3140,3640,4140,4640,
    141,641,1141,1641,2141,2641,3141,3641,4641,143,643,1143,1643,2143,2643,3643,4143,4643,144,644,1144,1644,2144,2644,3144,3644,4644,145,645,1145,
    1645,2145,3145,3645,4145,4645,147,647,1147,1647,2147,2647,3147,4147,4647,148,648,1148,1648,2148,2648,3148,3648,4148,149,649,1149,1649,2149,2649,
    3649,4149,4649,151,651,1151,1651,2151,3151,3651,4151,4651,152,652,1152,1652,2152,2652,3652,4152,4652,153,653,1153,2153,2653,3153,3653,4153,4653,
    155,1155,1655,2155,2655,3155,3655,4155,4655,156,656,1656,2156,2656,3156,3656,4156,4656,157,657,1157,1657,2157,2657,3157,3657,4157,159,659,1159,
    2159,2659,3159,3659,4159,4659,160,660,1160,1660,2660,3160,3660,4160,4660,161,1161,1661,2161,2661,3161,3661,4161,4661,663,1163,1663,2163,2663,3163,
    3663,4163,4663,164,664,1664,2164,2664,3164,3664,4164,4664,165,665,1165,1665,2165,2665,3665,4165,4665,167,1167,1667,2167,2667,3167,3667,4167,4667,
    168,668,1668,2168,2668,3168,3668,4168,4668,169,669,1169,1669,2169,2669,3169,3669,4169,671,1171,1671,2171,2671,3171,3671,4171,4671,172,672,1672,
    2172,2672,3172,3672,4172,4672,175,675,1175,1675,2675,3175,3675,4175,4675,177,677,1677,2177,2677,3177,3677,4177,4677,181,681,1181,1681,2181,2681,
    3181,3681,4681,184,1184,1684,2184,2684,3184,3684,4184,4684,185,1185,1685,2185,2685] : List ℕ) →
  Odd k → (∀ i < 63, (3^(k%(500*10^59))%10^63)/10^i%10 ≠ 9) →
  9 ∈ Nat.digits 10 (3^k)


theorem main : H1 → H2 → OMA.R_oeis_a131613_R1_H2_R1_H2_R1.H1 := by
  intro evenCase oddCase k hk hr
  have hdigit (i : ℕ) (hi : i<63) : (3^k/10^i)%10 =
      (3^(k%(500*10^59))%10^63)/10^i%10 := by
    rw [ThreeDigitLifts.digit_from_suffix _ _ _ hi]
    have he : (10 : ℕ)^63=10000*10^59 := by
      rw [show (63 : ℕ)=4+59 by decide, pow_add]
      rfl
    rw [he, ThreeDigitLifts.trailing_period]
  by_cases h : ∃ i<63, (3^(k%(500*10^59))%10^63)/10^i%10=9
  · obtain ⟨i,hi,hv⟩ := h
    exact OMA.R_oeis_a131613_R1_H2_R1_H2_R1.digit_eq i _ ((hdigit i hi).trans hv)
  · have hnone (i : ℕ) (hi : i<63) : (3^(k%(500*10^59))%10^63)/10^i%10≠9 :=
      fun he => h ⟨i,hi,he⟩
    rcases Nat.even_or_odd k with he|he
    · exact evenCase k hk hr he hnone
    · exact oddCase k hk hr he hnone

end OMA.R_oeis_a131613_R1_H2_R1_H2_R1_H1_R1
