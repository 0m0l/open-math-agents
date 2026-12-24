import OMAReductions.R_oeis_a008839_R1_H1_R1

/-!
# A008839, first branch, first group of residues
Credit: @Deldor14

Two equal decimal substrings of length m starting at positions i
and i+p with p positive must satisfy 5^m < 2^(i+p). Overlap is
allowed. Scale the first binary residue by 2^p so that equal digits
cancel, then separate the representatives by parity. This generalizes
the constant-block method in my #300630. The high quotient bound
follows my #300524.

The 203 rows here include residues below 59. Check the first period
directly with actual digit sizes (see #272084 for a wider first-period
test), then shift the other 2047 periods by one and use 128 places.
The eight shifted certificates and the initial test cover 415734
exponents between 59 and 2^25-1 inclusive.
The parent reduction is by @mushfique-dgist and zero_digit in R1
is by @loopstudioapp. See also @detochenko's alternative #272084.
Source: https://oeis.org/A008839 (the numerical search is not assumed).
-/

namespace OMA.R_oeis_a008839_R1_H1_R1_H1_R1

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

private lemma stride (r t : ℕ) :
    5^(r + 16384 + 16384*t) % 10^128 =
      5^128 * (((5^r * 206650431798324190304081313660450750977) * (186704253262541999812668618906718371841^(t%32) * 319139335821551498655935822158607941633^(t/32))) % 2^128) := by
  have h : (5 : ℕ)^16384 ≡ 186704253262541999812668618906718371841 [MOD 2^128] := by decide +kernel
  have h32 : (186704253262541999812668618906718371841 : ℕ)^32 ≡ 319139335821551498655935822158607941633 [MOD 2^128] := by decide +kernel
  have hh : (5:ℕ)^16256 ≡ 206650431798324190304081313660450750977 [MOD 2^128] := by decide +kernel
  have he := extract (r+16384) t 128 (186704253262541999812668618906718371841^(t%32) * 319139335821551498655935822158607941633^(t/32)) (by omega)
  rw [show r+16384-128 = r+16256 by omega, pow_add 5 r 16256] at he
  have e : 5^(r+16384+16384*t) % 10^128 =
      5^128 * ((5^r * 5^16256 * (186704253262541999812668618906718371841^(t%32) * 319139335821551498655935822158607941633^(t/32))) % 2^128) := by
    apply he
    rw [pow_mul]
    apply (h.pow t).trans
    conv_lhs => rw [← Nat.mod_add_div t 32, pow_add, pow_mul]
    exact (Nat.ModEq.refl _).mul (h32.pow _)
  rw [e]
  exact congrArg (fun z : ℕ => 5^128 * z)
    ((hh.mul_left (5^r)).mul_right (186704253262541999812668618906718371841^(t%32) * 319139335821551498655935822158607941633^(t/32)))

/-- The state before extracting digit i is the residue at precision i+1. -/
lemma digitAndCarry (k i : ℕ) (hi : i < k) :
    5^k / 10^i % 10 = 5 * (5^(k-(i+1)) % 2^(i+1)) / 2^i ∧
    5^(k-i) % 2^i = 5 * (5^(k-(i+1)) % 2^(i+1)) % 2^i := by
  constructor
  · have h := extract k 0 (i+1) 1 hi (by simp [Nat.ModEq])
    simp only [mul_zero, add_zero, mul_one] at h
    rw [← Nat.mod_mul_right_div_self, ← pow_succ, h, pow_succ 5 i,
        show (10:ℕ)^i = 5^i * 2^i by rw [← mul_pow]; rfl,
        mul_assoc, Nat.mul_div_mul_left _ _ (by positivity)]
  · have h := (Nat.mod_modEq (5^(k-(i+1))) (2^(i+1))).of_dvd
      (show 2^i ∣ 2^(i+1) from Nat.pow_dvd_pow 2 (by omega))
    rw [show k-i = k-(i+1)+1 by omega, pow_succ' 5 (k-(i+1))]
    exact h.symm.mul_left 5

/-- Align the digit weights at two different starting positions. -/
lemma matchingResidues (u f : ℕ → ℕ) (d : ℕ)
    (step : ∀ i : ℕ, i < d → 5*u (i+1) = u i + f i * 2^i)
    (i p m : ℕ) (bound : i+p+m ≤ d)
    (same : ∀ j : ℕ, j < m → f (i+j) = f (i+p+j)) :
    2^p * u i ≡ u (i+p) [MOD 5^m] := by
  induction m generalizing i with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ m ih =>
    have tail : 2^p * u (i+1) ≡ u (i+p+1) [MOD 5^m] := by
      rw [show i+p+1 = i+1+p by omega]
      apply ih (i+1) (by omega)
      intro j hj
      rw [show i+1+j = i+(j+1) by omega, show i+1+p+j = i+p+(j+1) by omega]
      exact same (j+1) (by omega)
    have h := tail.mul_left' 5
    have first : f i = f (i+p) := by simpa using same 0 (by omega)
    have eq : 5*(2^p * u (i+1)) = 2^p*u i + f (i+p)*2^(i+p) := by
      rw [show 5*(2^p * u (i+1)) = 2^p*(5*u (i+1)) by ring,
          step i (by omega), first, pow_add]
      ring
    rw [eq, step (i+p) (by omega)] at h
    rw [pow_succ' 5 m]
    exact Nat.ModEq.add_right_cancel' _ h

/-- Two identical substrings cannot be too long, even if they overlap. -/
lemma separation (u f : ℕ → ℕ) (d : ℕ)
    (step : ∀ i : ℕ, i < d → 5*u (i+1) = u i + f i * 2^i)
    (small : ∀ i : ℕ, u i < 2^i)
    (odd : ∀ i : ℕ, 0 < i → u i % 2 = 1)
    (i p m : ℕ) (hp : 0 < p) (bound : i+p+m ≤ d)
    (same : ∀ j : ℕ, j < m → f (i+j) = f (i+p+j)) :
    5^m < 2^(i+p) := by
  by_contra! h
  have left : 2^p * u i < 2^(i+p) := by
    rw [Nat.add_comm i p, pow_add]
    exact Nat.mul_lt_mul_of_pos_left (small i) (by positivity)
  have he := (matchingResidues u f d step i p m bound same).eq_of_lt_of_lt
    (left.trans_le h) ((small (i+p)).trans_le h)
  have even : 2 ∣ 2^p * u i :=
    dvd_mul_of_dvd_left (by rw [← pow_one 2]; exact Nat.pow_dvd_pow 2 hp) _
  rw [he, Nat.dvd_iff_mod_eq_zero, odd (i+p) (by omega)] at even
  contradiction

/-- Bounds for the entire power, avoiding transcendental estimates. -/
lemma sharpSplit (k d : ℕ) (hd : d = 29384*k/42039) :
    10^d ≤ 5^k ∧ 5^k < 10^(k/2975394303+2+d) := by
  constructor
  · apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (42039:ℕ) ≠ 0)).mp
    calc
      _ = 10^(d*42039) := (pow_mul _ _ _).symm
      _ ≤ 10^(29384*k) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (10^29384)^k := pow_mul _ _ _
      _ ≤ (5^42039)^k := Nat.pow_le_pow_left (by decide +kernel) _
      _ = (5^k)^42039 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  · have step : 49471*k < (k/2975394303+2+d)*70777 := by omega
    apply (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (70777:ℕ) ≠ 0)).mp
    calc
      _ = (5^70777)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ (10^49471)^k := Nat.pow_le_pow_left (by decide +kernel) _
      _ = 10^(49471*k) := (pow_mul _ _ _).symm
      _ < 10^((k/2975394303+2+d)*70777) := Nat.pow_lt_pow_right (by decide) step
      _ = _ := pow_mul _ _ _

-- High-part transfer as in @detochenko #272084, which cites
-- proofs/oeis-a300000.lean (mem_digits_of_div_pow).
private lemma liftZero {n d : ℕ} (h : 0 ∈ Nat.digits 10 (n / 10^d)) :
    0 ∈ Nat.digits 10 n := by
  induction d generalizing n with
  | zero => simpa using h
  | succ d ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at h
    have hh := ih h
    by_cases hn : n = 0
    · simp [hn] at hh
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    exact List.mem_cons_of_mem _ hh

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block1 : (([2, 3, 30, 33, 41, 46, 47, 51, 57, 58, 62, 63, 65, 66, 67, 90, 91, 95, 105, 110, 111, 113, 115, 122, 126] : List ℕ).all fun r => (List.range 2047).all fun t =>
        let x := 5^128 * (((5^r * 206650431798324190304081313660450750977) * (186704253262541999812668618906718371841^(t%32) * 319139335821551498655935822158607941633^(t/32))) % 2^128)
        (List.range 112).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block2 : (([127, 147, 153, 154, 155, 159, 175, 177, 185, 186, 187, 191, 193, 194, 209, 217, 218, 219, 226, 227, 1027, 1041, 1042, 1049, 1050] : List ℕ).all fun r => (List.range 2047).all fun t =>
        let x := 5^128 * (((5^r * 206650431798324190304081313660450750977) * (186704253262541999812668618906718371841^(t%32) * 319139335821551498655935822158607941633^(t/32))) % 2^128)
        (List.range 112).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block3 : (([1051, 1054, 1065, 1066, 1067, 1070, 1071, 1074, 1075, 1086, 1087, 1089, 1090, 1091, 1106, 1121, 1122, 1123, 1131, 1134, 1139, 1147, 1150, 1151, 1169, 1170] : List ℕ).all fun r => (List.range 2047).all fun t =>
        let x := 5^128 * (((5^r * 206650431798324190304081313660450750977) * (186704253262541999812668618906718371841^(t%32) * 319139335821551498655935822158607941633^(t/32))) % 2^128)
        (List.range 112).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block4 : (([1171, 1178, 1179, 1183, 1187, 1194, 1201, 1211, 1217, 1218, 1227, 1234, 1235, 1241, 1246, 1247, 1249, 1250, 1251, 2050, 2051, 2066, 2073, 2074, 2078] : List ℕ).all fun r => (List.range 2047).all fun t =>
        let x := 5^128 * (((5^r * 206650431798324190304081313660450750977) * (186704253262541999812668618906718371841^(t%32) * 319139335821551498655935822158607941633^(t/32))) % 2^128)
        (List.range 112).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block5 : (([2081, 2094, 2095, 2105, 2106, 2110, 2123, 2139, 2143, 2145, 2153, 2154, 2155, 2159, 2161, 2163, 2174, 2175, 2179, 2201, 2202, 2203, 2211, 2218, 2219] : List ℕ).all fun r => (List.range 2047).all fun t =>
        let x := 5^128 * (((5^r * 206650431798324190304081313660450750977) * (186704253262541999812668618906718371841^(t%32) * 319139335821551498655935822158607941633^(t/32))) % 2^128)
        (List.range 112).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block6 : (([2225, 2233, 2234, 2235, 2239, 2241, 2242, 2243, 2257, 2258, 2265, 2266, 2267, 2270, 2271, 2281, 3074, 3075, 3090, 3097, 3098, 3102, 3105, 3114, 3115, 3119] : List ℕ).all fun r => (List.range 2047).all fun t =>
        let x := 5^128 * (((5^r * 206650431798324190304081313660450750977) * (186704253262541999812668618906718371841^(t%32) * 319139335821551498655935822158607941633^(t/32))) % 2^128)
        (List.range 112).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block7 : (([3130, 3135, 3137, 3138, 3139, 3162, 3163, 3171, 3177, 3182, 3183, 3185, 3187, 3193, 3194, 3195, 3198, 3199, 3203, 3217, 3218, 3219, 3225, 3226, 3227] : List ℕ).all fun r => (List.range 2047).all fun t =>
        let x := 5^128 * (((5^r * 206650431798324190304081313660450750977) * (186704253262541999812668618906718371841^(t%32) * 319139335821551498655935822158607941633^(t/32))) % 2^128)
        (List.range 112).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block8 : (([3231, 3242, 3243, 3249, 3257, 3258, 3259, 3265, 3266, 3267, 3275, 3281, 3282, 3283, 3289, 3290, 3294, 3297, 3299, 4098, 4099, 4121, 4122, 4129, 4137, 4138] : List ℕ).all fun r => (List.range 2047).all fun t =>
        let x := 5^128 * (((5^r * 206650431798324190304081313660450750977) * (186704253262541999812668618906718371841^(t%32) * 319139335821551498655935822158607941633^(t/32))) % 2^128)
        (List.range 112).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

/-- Rows 1 to 50 after the binary sieve. -/
def H1 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([2, 3, 30, 33, 41, 46, 47, 51, 57, 58, 62, 63, 65, 66, 67, 90, 91, 95, 105, 110, 111, 113, 115, 122, 126, 127, 147, 153, 154, 155, 159, 175, 177, 185, 186, 187, 191, 193, 194, 209, 217, 218, 219, 226, 227, 1027, 1041, 1042, 1049, 1050] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u f : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      (∀ i : ℕ, i < d → u i < 2^i ∧ 1 ≤ f i ∧ f i ≤ 9 ∧
        5*u (i+1) = u i + f i * 2^i) ∧
      ∀ i p m : ℕ, 0 < p → i+p+m ≤ d →
        (∀ j : ℕ, j < m → f (i+j) = f (i+p+j)) → 5^m < 2^(i+p)) → 0 ∈ Nat.digits 10 q

/-- Rows 51 to 101 after the binary sieve. -/
def H2 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([1051, 1054, 1065, 1066, 1067, 1070, 1071, 1074, 1075, 1086, 1087, 1089, 1090, 1091, 1106, 1121, 1122, 1123, 1131, 1134, 1139, 1147, 1150, 1151, 1169, 1170, 1171, 1178, 1179, 1183, 1187, 1194, 1201, 1211, 1217, 1218, 1227, 1234, 1235, 1241, 1246, 1247, 1249, 1250, 1251, 2050, 2051, 2066, 2073, 2074, 2078] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u f : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      (∀ i : ℕ, i < d → u i < 2^i ∧ 1 ≤ f i ∧ f i ≤ 9 ∧
        5*u (i+1) = u i + f i * 2^i) ∧
      ∀ i p m : ℕ, 0 < p → i+p+m ≤ d →
        (∀ j : ℕ, j < m → f (i+j) = f (i+p+j)) → 5^m < 2^(i+p)) → 0 ∈ Nat.digits 10 q

/-- Rows 102 to 152 after the binary sieve. -/
def H3 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([2081, 2094, 2095, 2105, 2106, 2110, 2123, 2139, 2143, 2145, 2153, 2154, 2155, 2159, 2161, 2163, 2174, 2175, 2179, 2201, 2202, 2203, 2211, 2218, 2219, 2225, 2233, 2234, 2235, 2239, 2241, 2242, 2243, 2257, 2258, 2265, 2266, 2267, 2270, 2271, 2281, 3074, 3075, 3090, 3097, 3098, 3102, 3105, 3114, 3115, 3119] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u f : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      (∀ i : ℕ, i < d → u i < 2^i ∧ 1 ≤ f i ∧ f i ≤ 9 ∧
        5*u (i+1) = u i + f i * 2^i) ∧
      ∀ i p m : ℕ, 0 < p → i+p+m ≤ d →
        (∀ j : ℕ, j < m → f (i+j) = f (i+p+j)) → 5^m < 2^(i+p)) → 0 ∈ Nat.digits 10 q

/-- Rows 153 to 203 after the binary sieve. -/
def H4 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([3130, 3135, 3137, 3138, 3139, 3162, 3163, 3171, 3177, 3182, 3183, 3185, 3187, 3193, 3194, 3195, 3198, 3199, 3203, 3217, 3218, 3219, 3225, 3226, 3227, 3231, 3242, 3243, 3249, 3257, 3258, 3259, 3265, 3266, 3267, 3275, 3281, 3282, 3283, 3289, 3290, 3294, 3297, 3299, 4098, 4099, 4121, 4122, 4129, 4137, 4138] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u f : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      (∀ i : ℕ, i < d → u i < 2^i ∧ 1 ≤ f i ∧ f i ≤ 9 ∧
        5*u (i+1) = u i + f i * 2^i) ∧
      ∀ i p m : ℕ, 0 < p → i+p+m ≤ d →
        (∀ j : ℕ, j < m → f (i+j) = f (i+p+j)) → 5^m < 2^(i+p)) → 0 ∈ Nat.digits 10 q


set_option maxHeartbeats 44000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a008839_R1_H1_R1.H1 := by
  intro p1 p2 p3 p4 k hk58 hk
  let rows : List ℕ := (([2, 3, 30, 33, 41, 46, 47, 51, 57, 58, 62, 63, 65, 66, 67, 90, 91, 95, 105, 110, 111, 113, 115, 122, 126, 127, 147, 153, 154, 155, 159, 175, 177, 185, 186, 187, 191, 193, 194, 209, 217, 218, 219, 226, 227, 1027, 1041, 1042, 1049, 1050] ++ [1051, 1054, 1065, 1066, 1067, 1070, 1071, 1074, 1075, 1086, 1087, 1089, 1090, 1091, 1106, 1121, 1122, 1123, 1131, 1134, 1139, 1147, 1150, 1151, 1169, 1170, 1171, 1178, 1179, 1183, 1187, 1194, 1201, 1211, 1217, 1218, 1227, 1234, 1235, 1241, 1246, 1247, 1249, 1250, 1251, 2050, 2051, 2066, 2073, 2074, 2078]) ++ ([2081, 2094, 2095, 2105, 2106, 2110, 2123, 2139, 2143, 2145, 2153, 2154, 2155, 2159, 2161, 2163, 2174, 2175, 2179, 2201, 2202, 2203, 2211, 2218, 2219, 2225, 2233, 2234, 2235, 2239, 2241, 2242, 2243, 2257, 2258, 2265, 2266, 2267, 2270, 2271, 2281, 3074, 3075, 3090, 3097, 3098, 3102, 3105, 3114, 3115, 3119] ++ [3130, 3135, 3137, 3138, 3139, 3162, 3163, 3171, 3177, 3182, 3183, 3185, 3187, 3193, 3194, 3195, 3198, 3199, 3203, 3217, 3218, 3219, 3225, 3226, 3227, 3231, 3242, 3243, 3249, 3257, 3258, 3259, 3265, 3266, 3267, 3275, 3281, 3282, 3283, 3289, 3290, 3294, 3297, 3299, 4098, 4099, 4121, 4122, 4129, 4137, 4138]))
  have proj : ([2, 3, 30, 33, 41, 46, 47, 51, 57, 58, 62, 63, 65, 66, 67, 90, 91, 95, 105, 110, 111, 113, 115, 122, 126, 127, 147, 153, 154, 155, 159, 175, 177, 185, 186, 187, 191, 193, 194, 209, 217, 218, 219, 226, 227, 1027, 1041, 1042, 1049, 1050, 1051, 1054, 1065, 1066, 1067, 1070, 1071, 1074, 1075, 1086, 1087, 1089, 1090, 1091, 1106, 1121, 1122, 1123, 1131, 1134, 1139, 1147, 1150, 1151, 1169, 1170, 1171, 1178, 1179, 1183, 1187, 1194, 1201, 1211, 1217, 1218, 1227, 1234, 1235, 1241, 1246, 1247, 1249, 1250, 1251, 2050, 2051, 2066, 2073, 2074, 2078, 2081, 2094, 2095, 2105, 2106, 2110, 2123, 2139, 2143, 2145, 2153, 2154, 2155, 2159, 2161, 2163, 2174, 2175, 2179, 2201, 2202, 2203, 2211, 2218, 2219, 2225, 2233, 2234, 2235, 2239, 2241, 2242, 2243, 2257, 2258, 2265, 2266, 2267, 2270, 2271, 2281, 3074, 3075, 3090, 3097, 3098, 3102, 3105, 3114, 3115, 3119, 3130, 3135, 3137, 3138, 3139, 3162, 3163, 3171, 3177, 3182, 3183, 3185, 3187, 3193, 3194, 3195, 3198, 3199, 3203, 3217, 3218, 3219, 3225, 3226, 3227, 3231, 3242, 3243, 3249, 3257, 3258, 3259, 3265, 3266, 3267, 3275, 3281, 3282, 3283, 3289, 3290, 3294, 3297, 3299, 4098, 4099, 4121, 4122, 4129, 4137, 4138] : List ℕ) = rows := by decide +kernel
  rw [proj] at hk
  let d := 29384*k/42039
  have hd : d ≤ k := by unfold d; omega
  obtain ⟨hlow,hhigh⟩ := sharpSplit k d rfl
  have size (i : ℕ) (hi : i < d) : 10^(i+1) ≤ 5^k :=
    le_trans (Nat.pow_le_pow_right (by decide) hi) hlow
  by_cases hl : 33554432 ≤ k
  · by_cases zero : 0 ∈ Nat.digits 10 (5^k)
    · exact zero
    have sieve : ∃ u f : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      (∀ i : ℕ, i < d → u i < 2^i ∧ 1 ≤ f i ∧ f i ≤ 9 ∧
        5*u (i+1) = u i + f i * 2^i) ∧
      ∀ i p m : ℕ, 0 < p → i+p+m ≤ d →
        (∀ j : ℕ, j < m → f (i+j) = f (i+p+j)) → 5^m < 2^(i+p) := by
      let u := fun i : ℕ => 5^(k-i) % 2^i
      let f := fun i : ℕ => 5^k / 10^i % 10
      have small (i : ℕ) : u i < 2^i := Nat.mod_lt _ (by positivity)
      have step (i : ℕ) (hi : i < d) : 5*u (i+1) = u i + f i * 2^i := by
        obtain ⟨ha,hr⟩ := digitAndCarry k i (hi.trans_le hd)
        change f i = 5 * u (i+1) / 2^i at ha
        change u i = 5 * u (i+1) % 2^i at hr
        rw [hr, ha, mul_comm _ (2^i), Nat.mod_add_div]
      refine ⟨u, f, rfl, ?_, ?_⟩
      · intro i hi
        have nz : f i ≠ 0 :=
          fun hz => zero (OMA.R_oeis_a008839_R1.zero_digit i _ (size i hi) hz)
        have lt : f i < 10 := Nat.mod_lt _ (by decide)
        exact ⟨small i, by omega, by omega, step i hi⟩
      · apply separation u f d step small
        intro i hi
        have h : (5:ℕ)^(k-i) ≡ 1 [MOD 2] := by
          simpa only [one_pow] using (show (5:ℕ) ≡ 1 [MOD 2] by decide).pow (k-i)
        unfold u
        rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 2^i by
          exact (pow_one (2:ℕ)) ▸ Nat.pow_dvd_pow 2 hi)]
        exact h
    let q := 5^k / 10^d
    have eq : q = 5^(k-d) / 2^d := by
      unfold q
      rw [show (5:ℕ)^k = 5^d * 5^(k-d) by rw [← pow_add, Nat.add_sub_of_le hd],
          show (10:ℕ)^d = 5^d * 2^d by rw [← mul_pow]; rfl,
          Nat.mul_div_mul_left _ _ (by positivity)]
    have lowQ : 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hlow)
    have highQ : q < 10^(k/2975394303+2) := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [← pow_add]
      exact hhigh
    apply liftZero (d := d)
    dsimp only [rows] at hk
    simp only [List.mem_append] at hk
    rcases hk with (h|h)|(h|h)
    · exact p1 k hl h d rfl q eq lowQ highQ sieve
    · exact p2 k hl h d rfl q eq lowQ highQ sieve
    · exact p3 k hl h d rfl q eq lowQ highQ sieve
    · exact p4 k hl h d rfl q eq lowQ highQ sieve
  · by_cases first : k < 16384
    · have start : (rows.all fun r => decide (r ≤ 58) ||
          (List.range 96).any fun j =>
            decide (5^r / 10^j % 10 = 0) && decide (10^(j+1) ≤ 5^r)) = true := by
        decide +kernel
      rw [Nat.mod_eq_of_lt first] at hk
      have test := List.all_eq_true.mp start _ hk
      simp only [Bool.or_eq_true, decide_eq_true_eq, hk58.not_ge, false_or,
        List.any_eq_true, Bool.and_eq_true] at test
      obtain ⟨j,_,hz,hs⟩ := test
      exact OMA.R_oeis_a008839_R1.zero_digit j _ hs hz
    have cert : (rows.all fun r => (List.range 2047).all fun t =>
        let x := 5^128 * (((5^r * 206650431798324190304081313660450750977) * (186704253262541999812668618906718371841^(t%32) * 319139335821551498655935822158607941633^(t/32))) % 2^128)
        (List.range 112).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
      rw [show rows = (((([2, 3, 30, 33, 41, 46, 47, 51, 57, 58, 62, 63, 65, 66, 67, 90, 91, 95, 105, 110, 111, 113, 115, 122, 126] : List ℕ) ++ [127, 147, 153, 154, 155, 159, 175, 177, 185, 186, 187, 191, 193, 194, 209, 217, 218, 219, 226, 227, 1027, 1041, 1042, 1049, 1050]) ++ ([1051, 1054, 1065, 1066, 1067, 1070, 1071, 1074, 1075, 1086, 1087, 1089, 1090, 1091, 1106, 1121, 1122, 1123, 1131, 1134, 1139, 1147, 1150, 1151, 1169, 1170] ++ [1171, 1178, 1179, 1183, 1187, 1194, 1201, 1211, 1217, 1218, 1227, 1234, 1235, 1241, 1246, 1247, 1249, 1250, 1251, 2050, 2051, 2066, 2073, 2074, 2078])) ++ (([2081, 2094, 2095, 2105, 2106, 2110, 2123, 2139, 2143, 2145, 2153, 2154, 2155, 2159, 2161, 2163, 2174, 2175, 2179, 2201, 2202, 2203, 2211, 2218, 2219] ++ [2225, 2233, 2234, 2235, 2239, 2241, 2242, 2243, 2257, 2258, 2265, 2266, 2267, 2270, 2271, 2281, 3074, 3075, 3090, 3097, 3098, 3102, 3105, 3114, 3115, 3119]) ++ ([3130, 3135, 3137, 3138, 3139, 3162, 3163, 3171, 3177, 3182, 3183, 3185, 3187, 3193, 3194, 3195, 3198, 3199, 3203, 3217, 3218, 3219, 3225, 3226, 3227] ++ [3231, 3242, 3243, 3249, 3257, 3258, 3259, 3265, 3266, 3267, 3275, 3281, 3282, 3283, 3289, 3290, 3294, 3297, 3299, 4098, 4099, 4121, 4122, 4129, 4137, 4138]))) by decide +kernel]
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨⟨⟨block1,block2⟩,⟨block3,block4⟩⟩,⟨⟨block5,block6⟩,⟨block7,block8⟩⟩⟩
    have checks := List.all_eq_true.mp cert _ hk
    have hc := List.all_eq_true.mp checks (k / 16384 - 1)
      (List.mem_range.mpr (by omega))
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hc
    obtain ⟨j,hj,hz⟩ := hc
    have minD : 128 ≤ d := (Nat.le_div_iff_mul_le (by decide : 0 < 42039)).mpr (by omega)
    apply OMA.R_oeis_a008839_R1.zero_digit (16+j) _ (size _ (by omega))
    have he := stride (k % 16384) (k / 16384 - 1)
    rw [show k % 16384 + 16384 + 16384*(k / 16384 - 1) = k by omega] at he
    rw [digit _ _ 128 (by omega), he]
    exact hz

end OMA.R_oeis_a008839_R1_H1_R1_H1_R1
