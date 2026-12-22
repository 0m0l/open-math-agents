import OMAReductions.R_oeis_a008839_R1_H3_R1

/-!
# A008839, third branch, fourth group of residues
Credit: @Deldor14

For any k >= d >= 16, split k-d into quotient and remainder modulo
16384. Shifting first removes the requirement on the original residue
in my disjoint #299962. The formula now covers even k divisible by
16384 and k=d, with no supplied step constant or truncation hypothesis.
The last d digits use ceil(d/16) binomial terms and the low d-16 bits
of the quotient. Use 1024 digits and 64 terms here. See A008839.R2
for the related period argument.

A separate calculation using 152 places covers all 417792 exponents
in the group below 2^25 in eight finite kernel certificates.
The parent reduction is by @mushfique-dgist and zero_digit in R1
is by @loopstudioapp. See also @detochenko's alternative #272084.
Source: https://oeis.org/A008839 (the numerical search is not assumed).
-/

namespace OMA.R_oeis_a008839_R1_H3_R1_H4_R1

private lemma digit (x i m : ℕ) (h : i < m) :
    x / 10^i % 10 = x % 10^m / 10^i % 10 := by
  have hd : 10^i * 10 ∣ 10^m := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 10 h
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10^m),
    Nat.mod_mod_of_dvd x hd]


private lemma extract (r t d a : ℕ) (hr : d ≤ r)
    (h : (5:ℕ)^(16384*t) ≡ a [MOD 2^d]) :
    5^(r+16384*t) % 10^d = 5^d * ((5^(r-d) * a) % 2^d) := by
  calc
    _ = (5^d * (5^(r-d) * 5^(16384*t))) % (5^d * 2^d) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hr, ← pow_add, ← mul_pow]
      rfl
    _ = _ := by
      rw [Nat.mul_mod_mul_left]
      exact congrArg (fun z : ℕ => 5^d * z) (h.mul_left (5^(r-d)))

private lemma stride (r t : ℕ) (hr : 152 ≤ r) :
    5^(r + 16384*t) % 10^152 =
      5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152) := by
  have h : (5 : ℕ)^16384 ≡ 560037586747467627586948668329037892669079553 [MOD 2^152] := by decide +kernel
  have h32 : (560037586747467627586948668329037892669079553 : ℕ)^32 ≡ 1015782997435266884789897073948719786684841985 [MOD 2^152] := by decide +kernel
  apply extract r t 152 _ hr
  rw [pow_mul]
  apply (h.pow t).trans
  conv_lhs => rw [← Nat.mod_add_div t 32, pow_add, pow_mul]
  exact (Nat.ModEq.refl _).mul (h32.pow _)

/-- Each squaring gains at least one binary digit of agreement with 1. -/
private lemma double (D n : ℕ) (hd : 2^16 ∣ D) :
    ∃ a : ℕ, (D+1)^(2^n) = 1 + 2^(16+n)*a := by
  induction n with
  | zero =>
    obtain ⟨a, ha⟩ := hd
    exact ⟨a, by simp [ha, Nat.add_comm]⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a + 2^(15+n)*a^2, ?_⟩
    rw [pow_succ 2 n, pow_mul, ha, ← Nat.add_assoc, pow_succ 2 (16+n),
        show 16+n = (15+n)+1 by omega, pow_succ 2 (15+n)]
    ring

private lemma expansion (t D d m : ℕ) (hd : 2^16 ∣ D) (hm : d ≤ 16*m) :
    (D+1)^t ≡ ∑ i ∈ Finset.range m,
       D^i * (t.descFactorial i / i.factorial) [MOD 2^d] := by
  have vanish : 2^d ∣ D^m := by
    apply dvd_trans (Nat.pow_dvd_pow 2 hm)
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hd m
  let f := fun i : ℕ => D^i * t.choose i
  have tail : (∑ i ∈ Finset.range (t+1), f (m+i)) ≡ 0 [MOD 2^d] := by
    apply Nat.ModEq.sum_zero
    intro i _
    apply Nat.modEq_zero_iff_dvd.mpr
    dsimp only [f]
    rw [pow_add]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left vanish _) _
  have pad : (∑ i ∈ Finset.range m, f (t+1+i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [f, Nat.choose_eq_zero_of_lt (show t < t+1+i by omega), mul_zero]
  have cut : (∑ i ∈ Finset.range (t+1), f i) ≡
      ∑ i ∈ Finset.range m, f i [MOD 2^d] := by
    have eq := Finset.sum_range_add f (t+1) m
    rw [pad, add_zero, Nat.add_comm (t+1) m, Finset.sum_range_add] at eq
    rw [← eq]
    simpa only [add_zero] using tail.add_left (∑ i ∈ Finset.range m, f i)
  rw [add_pow D 1 t]
  simp only [one_pow, mul_one, ← Nat.choose_eq_descFactorial_div_factorial]
  exact cut


/-- The digit precision and the truncation length may be chosen separately. -/
lemma variableSuffix (r t d m D : ℕ) (lo : 16 ≤ d) (hr : d ≤ r) (hm : d ≤ 16*m)
    (step : (5:ℕ)^16384 ≡ D + 1 [MOD 2^d]) (hd : 2^16 ∣ D) :
    5^(r + 16384*t) % 10^d =
    5^d * ((5^(r-d) * (∑ i ∈ Finset.range m,
       D^i * ((t % 2^(d-16)).descFactorial i / i.factorial))) % 2^d) := by
  have period : (D+1)^((2:ℕ)^(d-16)) ≡ 1 [MOD 2^d] := by
    obtain ⟨a, ha⟩ := double D (d-16) hd
    rw [Nat.add_sub_of_le lo] at ha
    rw [ha]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  apply extract r t d _ hr
  rw [pow_mul 5 16384 t]
  refine (step.pow t).trans ?_
  have reduce : (D+1)^t ≡ (D+1)^(t % 2^(d-16)) [MOD 2^d] := by
    conv_lhs => rw [← Nat.mod_add_div t (2^(d-16)), pow_add, pow_mul]
    simpa only [one_pow, mul_one] using
      (period.pow (t / 2^(d-16))).mul_left ((D+1)^(t % 2^(d-16)))
  exact reduce.trans (expansion _ D d m hd hm)

/-- An arbitrary suffix, without any condition on k modulo 16384. -/
lemma shiftedSuffix (k d : ℕ) (lo : 16 ≤ d) (hk : d ≤ k) :
    5^k % 10^d =
    5^d * ((5^((k-d) % 16384) * (∑ i ∈ Finset.range ((d+15)/16),
       ((5^16384-1) % 2^d)^i *
       (((k-d)/16384 % 2^(d-16)).descFactorial i / i.factorial))) % 2^d) := by
  let a : ℕ := 5^16384-1
  have ha : a + 1 = 5^16384 := by decide +kernel
  have step : (5:ℕ)^16384 ≡ a % 2^d + 1 [MOD 2^d] := by
    rw [← ha]
    exact (Nat.mod_modEq a (2^d)).symm.add_right 1
  have hd : 2^16 ∣ a % 2^d := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 lo)]
    decide +kernel
  have h := variableSuffix (d + (k-d)%16384) ((k-d)/16384) d ((d+15)/16)
    (a % 2^d) lo (Nat.le_add_right _ _) (by omega) step hd
  rw [Nat.add_sub_cancel_left, add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hk] at h
  exact h

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block1 : (([12843, 12846, 12858, 12863, 12865, 12866, 12867, 12875, 12882, 12889, 12891, 12897, 12898, 12915, 12921, 12923, 12926, 12927, 12931, 12946, 12955, 12959, 12963, 12970, 12971] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block2 : (([12974, 12977, 12979, 12985, 12986, 12995, 13003, 13010, 13011, 13017, 13018, 13019, 13023, 13025, 13026, 13033, 13034, 13810, 13811, 13822, 13823, 13841, 13843, 13849, 13850, 13854] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block3 : (([13855, 13857, 13865, 13866, 13870, 13871, 13875, 13886, 13889, 13890, 13891, 13899, 13906, 13918, 13919, 13921, 13930, 13934, 13935, 13937, 13939, 13946, 13955, 13969, 13970] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block4 : (([13978, 13979, 13983, 13994, 13995, 13999, 14001, 14003, 14010, 14017, 14027, 14033, 14034, 14035, 14041, 14042, 14043, 14047, 14050, 14051, 14057, 14058, 14846, 14847, 14850, 14851] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block5 : (([14865, 14866, 14874, 14881, 14890, 14891, 14894, 14910, 14911, 14913, 14915, 14923, 14930, 14939, 14946, 14969, 14970, 14971, 14974, 14975, 14979, 14993, 14994, 15007, 15018] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block6 : (([15019, 15023, 15025, 15027, 15033, 15034, 15041, 15042, 15043, 15051, 15057, 15058, 15065, 15066, 15070, 15071, 15073, 15075, 15081, 15082, 15858, 15859, 15871, 15875, 15889, 15890] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block7 : (([15897, 15898, 15902, 15903, 15905, 15913, 15914, 15915, 15918, 15919, 15923, 15937, 15947, 15966, 15967, 15969, 15978, 15982, 15983, 15985, 15987, 15993, 15994, 15995, 15998] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block8 : (([15999, 16003, 16017, 16018, 16019, 16027, 16031, 16042, 16043, 16046, 16047, 16051, 16065, 16067, 16081, 16082, 16083, 16089, 16090, 16091, 16094, 16095, 16098, 16099, 16105, 16106] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

/-- Rows 1 to 51 after the 64-term sieve. -/
def H1 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([12843, 12846, 12858, 12863, 12865, 12866, 12867, 12875, 12882, 12889, 12891, 12897, 12898, 12915, 12921, 12923, 12926, 12927, 12931, 12946, 12955, 12959, 12963, 12970, 12971, 12974, 12977, 12979, 12985, 12986, 12995, 13003, 13010, 13011, 13017, 13018, 13019, 13023, 13025, 13026, 13033, 13034, 13810, 13811, 13822, 13823, 13841, 13843, 13849, 13850, 13854] : List ℕ) →
    (∀ j : ℕ, j < 1008 →
      5^1024 * ((5^((k-1024) % 16384) * (∑ i ∈ Finset.range ((1024+15)/16), ((5^16384-1) % 2^1024)^i * (((k-1024)/16384 % 2^(1024-16)).descFactorial i / i.factorial))) % 2^1024) /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 52 to 102 after the 64-term sieve. -/
def H2 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([13855, 13857, 13865, 13866, 13870, 13871, 13875, 13886, 13889, 13890, 13891, 13899, 13906, 13918, 13919, 13921, 13930, 13934, 13935, 13937, 13939, 13946, 13955, 13969, 13970, 13978, 13979, 13983, 13994, 13995, 13999, 14001, 14003, 14010, 14017, 14027, 14033, 14034, 14035, 14041, 14042, 14043, 14047, 14050, 14051, 14057, 14058, 14846, 14847, 14850, 14851] : List ℕ) →
    (∀ j : ℕ, j < 1008 →
      5^1024 * ((5^((k-1024) % 16384) * (∑ i ∈ Finset.range ((1024+15)/16), ((5^16384-1) % 2^1024)^i * (((k-1024)/16384 % 2^(1024-16)).descFactorial i / i.factorial))) % 2^1024) /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 103 to 153 after the 64-term sieve. -/
def H3 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([14865, 14866, 14874, 14881, 14890, 14891, 14894, 14910, 14911, 14913, 14915, 14923, 14930, 14939, 14946, 14969, 14970, 14971, 14974, 14975, 14979, 14993, 14994, 15007, 15018, 15019, 15023, 15025, 15027, 15033, 15034, 15041, 15042, 15043, 15051, 15057, 15058, 15065, 15066, 15070, 15071, 15073, 15075, 15081, 15082, 15858, 15859, 15871, 15875, 15889, 15890] : List ℕ) →
    (∀ j : ℕ, j < 1008 →
      5^1024 * ((5^((k-1024) % 16384) * (∑ i ∈ Finset.range ((1024+15)/16), ((5^16384-1) % 2^1024)^i * (((k-1024)/16384 % 2^(1024-16)).descFactorial i / i.factorial))) % 2^1024) /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 154 to 204 after the 64-term sieve. -/
def H4 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([15897, 15898, 15902, 15903, 15905, 15913, 15914, 15915, 15918, 15919, 15923, 15937, 15947, 15966, 15967, 15969, 15978, 15982, 15983, 15985, 15987, 15993, 15994, 15995, 15998, 15999, 16003, 16017, 16018, 16019, 16027, 16031, 16042, 16043, 16046, 16047, 16051, 16065, 16067, 16081, 16082, 16083, 16089, 16090, 16091, 16094, 16095, 16098, 16099, 16105, 16106] : List ℕ) →
    (∀ j : ℕ, j < 1008 →
      5^1024 * ((5^((k-1024) % 16384) * (∑ i ∈ Finset.range ((1024+15)/16), ((5^16384-1) % 2^1024)^i * (((k-1024)/16384 % 2^(1024-16)).descFactorial i / i.factorial))) % 2^1024) /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)


set_option maxHeartbeats 44000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a008839_R1_H3_R1.H4 := by
  intro p1 p2 p3 p4 k _ hk
  let rows : List ℕ := (([12843, 12846, 12858, 12863, 12865, 12866, 12867, 12875, 12882, 12889, 12891, 12897, 12898, 12915, 12921, 12923, 12926, 12927, 12931, 12946, 12955, 12959, 12963, 12970, 12971, 12974, 12977, 12979, 12985, 12986, 12995, 13003, 13010, 13011, 13017, 13018, 13019, 13023, 13025, 13026, 13033, 13034, 13810, 13811, 13822, 13823, 13841, 13843, 13849, 13850, 13854] ++ [13855, 13857, 13865, 13866, 13870, 13871, 13875, 13886, 13889, 13890, 13891, 13899, 13906, 13918, 13919, 13921, 13930, 13934, 13935, 13937, 13939, 13946, 13955, 13969, 13970, 13978, 13979, 13983, 13994, 13995, 13999, 14001, 14003, 14010, 14017, 14027, 14033, 14034, 14035, 14041, 14042, 14043, 14047, 14050, 14051, 14057, 14058, 14846, 14847, 14850, 14851]) ++ ([14865, 14866, 14874, 14881, 14890, 14891, 14894, 14910, 14911, 14913, 14915, 14923, 14930, 14939, 14946, 14969, 14970, 14971, 14974, 14975, 14979, 14993, 14994, 15007, 15018, 15019, 15023, 15025, 15027, 15033, 15034, 15041, 15042, 15043, 15051, 15057, 15058, 15065, 15066, 15070, 15071, 15073, 15075, 15081, 15082, 15858, 15859, 15871, 15875, 15889, 15890] ++ [15897, 15898, 15902, 15903, 15905, 15913, 15914, 15915, 15918, 15919, 15923, 15937, 15947, 15966, 15967, 15969, 15978, 15982, 15983, 15985, 15987, 15993, 15994, 15995, 15998, 15999, 16003, 16017, 16018, 16019, 16027, 16031, 16042, 16043, 16046, 16047, 16051, 16065, 16067, 16081, 16082, 16083, 16089, 16090, 16091, 16094, 16095, 16098, 16099, 16105, 16106]))
  have proj : ([12843, 12846, 12858, 12863, 12865, 12866, 12867, 12875, 12882, 12889, 12891, 12897, 12898, 12915, 12921, 12923, 12926, 12927, 12931, 12946, 12955, 12959, 12963, 12970, 12971, 12974, 12977, 12979, 12985, 12986, 12995, 13003, 13010, 13011, 13017, 13018, 13019, 13023, 13025, 13026, 13033, 13034, 13810, 13811, 13822, 13823, 13841, 13843, 13849, 13850, 13854, 13855, 13857, 13865, 13866, 13870, 13871, 13875, 13886, 13889, 13890, 13891, 13899, 13906, 13918, 13919, 13921, 13930, 13934, 13935, 13937, 13939, 13946, 13955, 13969, 13970, 13978, 13979, 13983, 13994, 13995, 13999, 14001, 14003, 14010, 14017, 14027, 14033, 14034, 14035, 14041, 14042, 14043, 14047, 14050, 14051, 14057, 14058, 14846, 14847, 14850, 14851, 14865, 14866, 14874, 14881, 14890, 14891, 14894, 14910, 14911, 14913, 14915, 14923, 14930, 14939, 14946, 14969, 14970, 14971, 14974, 14975, 14979, 14993, 14994, 15007, 15018, 15019, 15023, 15025, 15027, 15033, 15034, 15041, 15042, 15043, 15051, 15057, 15058, 15065, 15066, 15070, 15071, 15073, 15075, 15081, 15082, 15858, 15859, 15871, 15875, 15889, 15890, 15897, 15898, 15902, 15903, 15905, 15913, 15914, 15915, 15918, 15919, 15923, 15937, 15947, 15966, 15967, 15969, 15978, 15982, 15983, 15985, 15987, 15993, 15994, 15995, 15998, 15999, 16003, 16017, 16018, 16019, 16027, 16031, 16042, 16043, 16046, 16047, 16051, 16065, 16067, 16081, 16082, 16083, 16089, 16090, 16091, 16094, 16095, 16098, 16099, 16105, 16106] : List ℕ) = rows := by decide +kernel
  rw [proj] at hk
  have low : 12843 ≤ k % 16384 := by
    have chk : (rows.all fun r => decide (12843 ≤ r)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp chk _ hk)
  have size (i : ℕ) (hi : i < 1024) : 10^(i+1) ≤ 5^k := by
    calc
      _ ≤ (5^2)^(i+1) := Nat.pow_le_pow_left (by decide) _
      _ = 5^(2*(i+1)) := (pow_mul _ _ _).symm
      _ ≤ 5^k := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hl : 33554432 ≤ k
  · by_cases zero : 0 ∈ Nat.digits 10 (5^k)
    · exact zero
    have sieve : ∀ j : ℕ, j < 1008 →
        5^1024 * ((5^((k-1024) % 16384) * (∑ i ∈ Finset.range ((1024+15)/16), ((5^16384-1) % 2^1024)^i * (((k-1024)/16384 % 2^(1024-16)).descFactorial i / i.factorial))) % 2^1024) /
          10^(16+j) % 10 ≠ 0 := by
      intro j hj bad
      apply zero
      apply OMA.R_oeis_a008839_R1.zero_digit (16+j) _ (size _ (by omega))
      have ha := shiftedSuffix k 1024 (by decide) (by omega)
      rw [digit _ _ 1024 (by omega), ha]
      exact bad
    dsimp only [rows] at hk
    simp only [List.mem_append] at hk
    rcases hk with (h|h)|(h|h)
    · exact p1 k hl h sieve
    · exact p2 k hl h sieve
    · exact p3 k hl h sieve
    · exact p4 k hl h sieve
  · have cert : (rows.all fun r => (List.range 2048).all fun t =>
        let x := 5^152 * ((5^(r-152) * (560037586747467627586948668329037892669079553^(t%32) * 1015782997435266884789897073948719786684841985^(t/32))) % 2^152)
        (List.range 136).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
      rw [show rows = (((([12843, 12846, 12858, 12863, 12865, 12866, 12867, 12875, 12882, 12889, 12891, 12897, 12898, 12915, 12921, 12923, 12926, 12927, 12931, 12946, 12955, 12959, 12963, 12970, 12971] : List ℕ) ++ [12974, 12977, 12979, 12985, 12986, 12995, 13003, 13010, 13011, 13017, 13018, 13019, 13023, 13025, 13026, 13033, 13034, 13810, 13811, 13822, 13823, 13841, 13843, 13849, 13850, 13854]) ++ ([13855, 13857, 13865, 13866, 13870, 13871, 13875, 13886, 13889, 13890, 13891, 13899, 13906, 13918, 13919, 13921, 13930, 13934, 13935, 13937, 13939, 13946, 13955, 13969, 13970] ++ [13978, 13979, 13983, 13994, 13995, 13999, 14001, 14003, 14010, 14017, 14027, 14033, 14034, 14035, 14041, 14042, 14043, 14047, 14050, 14051, 14057, 14058, 14846, 14847, 14850, 14851])) ++ (([14865, 14866, 14874, 14881, 14890, 14891, 14894, 14910, 14911, 14913, 14915, 14923, 14930, 14939, 14946, 14969, 14970, 14971, 14974, 14975, 14979, 14993, 14994, 15007, 15018] ++ [15019, 15023, 15025, 15027, 15033, 15034, 15041, 15042, 15043, 15051, 15057, 15058, 15065, 15066, 15070, 15071, 15073, 15075, 15081, 15082, 15858, 15859, 15871, 15875, 15889, 15890]) ++ ([15897, 15898, 15902, 15903, 15905, 15913, 15914, 15915, 15918, 15919, 15923, 15937, 15947, 15966, 15967, 15969, 15978, 15982, 15983, 15985, 15987, 15993, 15994, 15995, 15998] ++ [15999, 16003, 16017, 16018, 16019, 16027, 16031, 16042, 16043, 16046, 16047, 16051, 16065, 16067, 16081, 16082, 16083, 16089, 16090, 16091, 16094, 16095, 16098, 16099, 16105, 16106]))) by decide +kernel]
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨⟨⟨block1,block2⟩,⟨block3,block4⟩⟩,⟨⟨block5,block6⟩,⟨block7,block8⟩⟩⟩
    have checks := List.all_eq_true.mp cert _ hk
    have hc := List.all_eq_true.mp checks (k / 16384)
      (List.mem_range.mpr (by omega))
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hc
    obtain ⟨j,hj,hz⟩ := hc
    apply OMA.R_oeis_a008839_R1.zero_digit (16+j) _ (size _ (by omega))
    have he := stride (k % 16384) (k / 16384) (by omega)
    rw [Nat.mod_add_div] at he
    rw [digit _ _ 152 (by omega), he]
    exact hz

end OMA.R_oeis_a008839_R1_H3_R1_H4_R1
