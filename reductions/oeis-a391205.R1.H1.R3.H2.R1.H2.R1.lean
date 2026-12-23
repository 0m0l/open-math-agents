import OMAReductions.R_oeis_a391205_R1_H1_R3_H2_R1

-- Credit: @William7743
/-
A391205. Mixed precision for the branch ending in five of @Deldor14.
For a multiple of 5^a, knowing the base modulo 2^d * 5^(a+e) gives
min d (a*k+e) decimal digits of its kth power. We keep the two
prime-power moduli separate until after exponentiation. The extraction
of a digit from a natural number uses the parent lemma by @ellisjr.
-/
namespace OMA.R_oeis_a391205_R1_H1_R3_H2_R1_H2_R1

theorem precision {m x a e d i k : ℕ} (hm : 5^a ∣ m)
    (he : m ≡ x [MOD 2^d * 5^(a+e)]) (hi : i < min d (a*k+e)) :
    m^k / 10^i % 10 = x^k / 10^i % 10 := by
  obtain ⟨hd, hk⟩ := lt_min_iff.mp hi
  have h₂ := (he.of_dvd (dvd_mul_right _ _)).pow k
  have h₅ := he.of_dvd (dvd_mul_left _ _)
  rw [pow_add] at h₅
  have hx : 5^a ∣ x := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact (h₅.of_dvd (dvd_mul_right _ _)).symm.trans hm.modEq_zero_nat
  have pow₅ : m^k ≡ x^k [MOD 5^(a*k+e)] := by
    obtain ⟨u, rfl⟩ := hm
    obtain ⟨v, rfl⟩ := hx
    have h : u ≡ v [MOD 5^e] := by
      have ht := h₅.cancel_left_div_gcd (by positivity)
      simpa [Nat.gcd_mul_left, Nat.mul_div_cancel_left, show 0 < 5^a by positivity] using ht
    rw [mul_pow, mul_pow, pow_add, pow_mul]
    exact (h.pow k).mul_left' _
  have hcop : (2^(i+1)).Coprime (5^(i+1)) :=
    ((show Nat.Coprime 2 5 by decide).pow_left _).pow_right _
  have hg := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    ⟨h₂.of_dvd (pow_dvd_pow 2 hd), pow₅.of_dvd (pow_dvd_pow 5 hk)⟩
  rw [← mul_pow, show 2*5=10 by decide, pow_succ] at hg
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x^k)]
  exact congrArg (· / 10^i) hg

/-- Test lifts of one residue. A nonzero skip excludes a separately handled divisor.
Each base-512 digit of code is 16*i+k for a witness at position i of power k.
Zero means that this class must pass the skip or keep test instead.
The kernel checks both the digit and its precision bound. -/
theorem screen (m a e d b stride count skip : ℕ) (code : ℕ) (keep : List ℕ)
    (hm : 5^a ∣ m) (hb : m % stride = b)
    (hc : 0 < count) (he : stride * count = 2^d * 5^(a+e))
    (hs : skip ≠ 0 → m % (stride*count) % skip ≠ 0)
    (miss : ¬ ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k))
    (test : (List.range count).all (fun t =>
      let x := b + stride*t
      let w := code / 512^t % 512
      let i := w / 16
      let k := w % 16
      decide ((skip ≠ 0 ∧ x % skip = 0) ∨
        (k ≤ 14 ∧ i < min d (a*k+e) ∧ x^k / 10^i % 10 = 7) ∨ x ∈ keep)) = true) :
    m % (stride*count) ∈ keep := by
  have h := of_decide_eq_true (List.all_eq_true.mp test (m / stride % count)
    (List.mem_range.mpr (Nat.mod_lt _ hc)))
  have eq : b + stride * (m / stride % count) = m % (stride * count) := by
    rw [Nat.mod_mul, hb]
  rw [eq] at h
  rcases h with skipCase | ⟨hk, hi, hit⟩ | ok
  · exact (hs skipCase.1 skipCase.2).elim
  · have hmod : m ≡ m % (stride*count) [MOD 2^d * 5^(a+e)] := by
      rw [he]
      simp [Nat.ModEq]
    exact (miss ⟨_, hk, OMA.R_oeis_a391205_R1.mem7 _ _ ((precision hm hmod hi).trans hit)⟩).elim
  · exact ok

set_option maxHeartbeats 4000000 in
theorem firstLift (m : ℕ) (hb : m % 12800 = 1025)
    (miss : ¬ ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)) :
    m % 819200 = 589825 := by
  have h := screen m 2 0 15 1025 12800 64 0
      0x5bba972ca6cba1b8d75bbb172e95db1daece5b80172ca5db5db8e95bbb172d95db1dd2db5bba972ca6cba1b8d75bbb172ca5db1daeeb5bba572ca5db5db8da5bbb172d95db1db8db
      [589825] (by norm_num; omega)
    hb (by decide) (by decide) (by simp) miss (by decide +kernel)
  simpa using h

theorem secondLift (m : ℕ) (hb : m % 819200 = 589825)
    (miss : ¬ ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)) :
    m % 13107200 = 12058625 := by
  have h := screen m 2 0 19 589825 819200 16 0
      0x8e002391a8e466391a8e4ae571a8e466391a
      [12058625] (by norm_num; omega)
    hb (by decide) (by decide) (by simp) miss (by decide +kernel)
  simpa using h

theorem thirdLift (m : ℕ) (hb : m % 13107200 = 12058625)
    (miss : ¬ ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)) :
    m % 26214400 = 12058625 := by
  have h := screen m 2 0 22 12058625 13107200 8 0
      0xae002b800ae002b600
      [12058625, 38273025, 64487425, 90701825] (by norm_num; omega)
    hb (by decide) (by decide) (by simp) miss (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

theorem combine {m c p q z : ℕ} (hc : m % z = c) (h : p ∣ z)
    (hq : q ∣ m) (hcq : q ∣ c) (co : p.Coprime q) (lt : c < p*q) :
    m % (p*q) = c := by
  have h₁ : m ≡ c [MOD p] := by
    change m % p = c % p
    rw [← Nat.mod_mod_of_dvd m h, hc]
  have h₂ : m ≡ c [MOD q] := hq.modEq_zero_nat.trans hcq.zero_modEq_nat
  have he : m % (p*q) = c % (p*q) := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨h₁, h₂⟩
  exact he.trans (Nat.mod_eq_of_lt lt)

theorem start {m : ℕ} (base : m % 2560 = 1025) (h : 25 ∣ m) :
    m % 12800 = 1025 :=
  combine (p := 512) base (by decide) h (by decide) (by decide) (by decide)

/-- Every odd multiple of 125 has a seven in one of its first fourteen powers. -/
theorem odd125 (m : ℕ) (ho : m % 2 = 1) (hm : 125 ∣ m) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k) := by
  by_contra miss
  have base := OMA.R_oeis_a391205_R1_H1_R3_H2_R1.binary m (by omega) miss
  have lift := thirdLift m (secondLift m (firstLift m (start base (dvd_trans (by decide : 25 ∣ 125) hm)) miss) miss) miss
  have h := screen m 3 0 22 12058625 131072000 4 0
      0xac562b158
      [] hm
    (combine (p := 1048576) lift (by decide) hm (by decide) (by decide) (by decide))
    (by decide) (by decide) (by simp) miss (by decide +kernel)
  exact List.not_mem_nil h

/-- The surviving residues for exactly one factor of five. -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m →
    m % 1280000 ∈ ([34305, 146945, 162305, 210945, 226305, 290305, 315905,
      338945, 354305, 443905, 466945, 482305, 594945, 610305, 658945, 674305,
      802305, 850945, 866305, 914945, 930305, 955905, 978945, 994305, 1083905,
      1106945, 1122305, 1170945, 1234945, 1250305, 1275905] : List ℕ) →
    (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m^k/10^i%10 ≠ 7) →
    (∀ j : ℕ, 2 ≤ j → (10:ℤ)^j ≤ |(m:ℤ)-10^j|^3) →
    (∀ j : ℕ, 2 ≤ j → (10:ℤ)^j ≤ 196*((m:ℤ)-10^j)^2) →
    (∀ j : ℕ, 2 ≤ j → (10:ℤ)^j ≤ 802816*((m:ℤ)-2*10^j)^2) →
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)

/-- The surviving residues for exactly two factors of five. -/
def H2 : Prop := ∀ m : ℕ, 3 ≤ m →
    m % 13107200000 ∈ ([195559425, 4625793025, 5595725825, 5936513025,
      6749159425, 11179393025, 12149325825, 12490113025] : List ℕ) →
    (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m^k/10^i%10 ≠ 7) →
    (∀ j : ℕ, 2 ≤ j → (10:ℤ)^j ≤ |(m:ℤ)-10^j|^3) →
    (∀ j : ℕ, 2 ≤ j → (10:ℤ)^j ≤ 196*((m:ℤ)-10^j)^2) →
    (∀ j : ℕ, 2 ≤ j → (10:ℤ)^j ≤ 802816*((m:ℤ)-2*10^j)^2) →
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)

theorem main : H1 → H2 → OMA.R_oeis_a391205_R1_H1_R3_H2_R1.H2 := by
  intro one two m hm base low cube sq near
  by_contra miss
  apply miss
  by_cases hd : 25 ∣ m
  · by_cases ht : 125 ∣ m
    · exact odd125 m (by omega) ht
    have lift := thirdLift m (secondLift m (firstLift m (start base hd) miss) miss) miss
    refine two m hm ?_ low cube sq near
    refine screen m 2 3 22 12058625 26214400 500 125
      0x52250c473001046252310014ae6208c400a59ca9128004a3dc620000295295a398014a312935800a50025062004198a0e83002510631ad0014a94731cc00621894906005298928310029148414a00128f71880000a531290c400520c4a4d6002969283188014a839425000417b8c60e003120c827300294625252000c4a4310c400a520d6928004a3dc62410029128623980082312918800a573104620052ce5489400251ee31ad0014a94a49cc00a518949ac0052d6928310020cc50741801288318d2400a54a398e600310c4a48300294c4941880148a420a5000947b8c6b4005298948620029062526b0014b5a418c400a541ca1280020bdc6307001890641398014a3129290006252188620052904009400251ee31208014894311cc004118948c40052b9882310029672a44a00128f71880000a54a568e600528c4a4d600294009418801066283a0c0094418c6b40052a51cc73001886252418014a624a0c400a45210528004a3dc620000294c4a43100148312935800a5a4a0c620052a0e509400105ee3183800c483209cc00a518949480031290c43100294835a4a00128f71890400a44a188e600208c4a46200295cc41188014b395225000947b8c6b40052a5292730029462526b0014b5a4a0c400833141d06004a20c63490029528e639800c4312920c00a531250620052290829400251ee31ad0014a625218800a418949ac0052d6906310029507284a00082f718c1c006241904e600528c4a4a4001894862188014a410025000947b8c48200
      _ hd lift (by decide)
      (by decide) (by intro _; rw [Nat.mod_mod_of_dvd _ (by decide)]; exact mt Nat.dvd_of_mod_eq_zero ht) miss ?_
    decide +kernel
  · refine one m hm ?_ low cube sq near
    refine screen m 1 3 11 1025 2560 500 25
      0x4c000ea21002a0ec3218800ea001094c004318800ee0018884ec4200260c853108008476191dc00754b884c8002194c00770019042763b800a6313a88400313b0c8a6003a80042310010d2e003b80132213b1dc0098001d442004c99064770014c84213b8008698211dc0097109906200212186221002a862323b800ea00109dc00434c0010c004c884ec64002600075108012e76190c4007500084a600218c40077000c442762100130642988400423b0c8ee003a80042640010ca6003b800c8213b1dc0053189d44200189d86453001d40021188008698549dc00aa109d8ee004c25cea21002a8c8323b800a642109dc00434c108ee004c884c831001090c31108013231191dc007500084ee0021a600086002a842763200130a93a88400a83b0c862003a80042530010c62003b80062213b10800983214c4200211d86477001d52e21320008653549dc0064109d8ee00298c4ea21000c4ec3229800ea00108c400434b800ee004c884ec77002600075108013264191dc005321084ee0021a6084770025c42641880084861888400aa188c8ee003a80042770010d30004300132213b1900098001d442004b9d86431001d40021298008631549dc0031109d884004c190a62100108ec323b800ea0010990004329800ee0032084ec770014c62751080062761914c007500084620021a600077002a842763b80130973a88400aa320c8ee002990842770010d30423b8013221320c40042430c442004c8c46477001d400213b800869854a1800aa109d8c800
      _ (by norm_num; omega) base (by decide)
      (by decide) (by intro _; rw [Nat.mod_mod_of_dvd _ (by decide)]; exact mt Nat.dvd_of_mod_eq_zero hd) miss ?_
    decide +kernel

end OMA.R_oeis_a391205_R1_H1_R3_H2_R1_H2_R1
