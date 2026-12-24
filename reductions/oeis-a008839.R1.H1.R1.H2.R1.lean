import OMAReductions.R_oeis_a008839_R1_H1_R1

/-!
# A008839, first branch, second group of residues
Credit: @Deldor14

Read the binary residues upwards. If the residue at precision i
is divisible by five, its next lift is forced for any zero-free
power. In fact digit i must equal five and the lift must be the
old residue divided by five plus 2^i. This removes one branch
at every such residue without needing a digit inequality.
The scan length and the high quotient bound are from my disjoint
#300524. Use integer powers only.

A separate calculation using 144 places covers all 413696 exponents
in the group below 2^25 in eight finite kernel certificates.
The parent reduction is by @mushfique-dgist and zero_digit in R1
is by @loopstudioapp. See also @detochenko's alternative #272084.
Source: https://oeis.org/A008839 (the numerical search is not assumed).
-/

namespace OMA.R_oeis_a008839_R1_H1_R1_H2_R1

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

private lemma stride (r t : ℕ) (hr : 144 ≤ r) :
    5^(r + 16384*t) % 10^144 =
      5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144) := by
  have h : (5 : ℕ)^16384 ≡ 2518956784202049048555711512828855019569153 [MOD 2^144] := by decide +kernel
  have h32 : (2518956784202049048555711512828855019569153 : ℕ)^32 ≡ 12249463501388843420789751679543518915723265 [MOD 2^144] := by decide +kernel
  apply extract r t 144 _ hr
  rw [pow_mul]
  apply (h.pow t).trans
  conv_lhs => rw [← Nat.mod_add_div t 32, pow_add, pow_mul]
  exact (Nat.ModEq.refl _).mul (h32.pow _)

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

/-- Among the two lifts at multiples of five, only the upper lift
gives a nonzero digit. The proof uses coprimality with the modulus. -/
lemma forcedLift (i a b : ℕ) (hb : b < 2^(i+1))
    (hr : a = 5*b % 2^i) (nz : 5*b / 2^i ≠ 0) (ha : 5 ∣ a) :
    5*b / 2^i = 5 ∧ b = a/5 + 2^i := by
  have eq : a + 2^i * (5*b / 2^i) = 5*b := by
    rw [hr, Nat.mod_add_div]
  have dvd : 5 ∣ 2^i * (5*b / 2^i) := by
    apply (Nat.dvd_add_right ha).mp
    rw [eq]
    exact Nat.dvd_mul_right _ _
  have cop : Nat.Coprime 5 (2^i) := (by decide : Nat.Coprime 5 2).pow_right i
  have hdiv := cop.dvd_of_dvd_mul_left dvd
  have hlt : 5*b / 2^i < 10 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [pow_succ] at hb
    omega
  have five : 5*b / 2^i = 5 := by
    obtain ⟨t, ht⟩ := hdiv
    rw [ht] at nz hlt ⊢
    omega
  rw [five] at eq
  exact ⟨five, by omega⟩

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
private theorem block1 : (([4139, 4142, 4143, 4147, 4153, 4154, 4158, 4159, 4161, 4162, 4163, 4178, 4185, 4186, 4187, 4191, 4193, 4201, 4202, 4203, 4206, 4207, 4209, 4211, 4218] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block2 : (([4219, 4227, 4251, 4255, 4271, 4273, 4287, 4289, 4290, 4291, 4305, 4306, 4313, 4314, 4318, 4319, 4322, 4323, 4329, 5122, 5123, 5137, 5138, 5145, 5146] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block3 : (([5147, 5150, 5162, 5163, 5167, 5170, 5171, 5182, 5183, 5185, 5186, 5202, 5210, 5211, 5217, 5218, 5219, 5225, 5226, 5227, 5230, 5231, 5235, 5246, 5247] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block4 : (([5251, 5265, 5266, 5267, 5275, 5279, 5283, 5290, 5297, 5306, 5307, 5311, 5313, 5314, 5315, 5323, 5329, 5330, 5331, 5337, 5338, 5343, 5345, 5346, 5347, 6146] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block5 : (([6147, 6162, 6169, 6170, 6174, 6185, 6187, 6190, 6191, 6201, 6202, 6206, 6207, 6219, 6226, 6233, 6234, 6235, 6239, 6241, 6242, 6249, 6250, 6251, 6271] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block6 : (([6275, 6297, 6298, 6307, 6314, 6315, 6329, 6330, 6331, 6335, 6337, 6353, 6361, 6363, 6366, 6367, 6371, 7170, 7171, 7185, 7193, 7198, 7201, 7209, 7210] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block7 : (([7211, 7214, 7215, 7218, 7219, 7233, 7234, 7235, 7257, 7258, 7259, 7266, 7267, 7273, 7275, 7278, 7279, 7281, 7283, 7289, 7290, 7291, 7294, 7295, 7299] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block8 : (([7314, 7315, 7322, 7323, 7327, 7331, 7339, 7354, 7355, 7363, 7371, 7377, 7378, 7379, 7386, 7387, 7390, 7391, 7393, 8194, 8195, 8218, 8222, 8225, 8233, 8235] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

/-- Rows 1 to 50 after the binary sieve. -/
def H1 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([4139, 4142, 4143, 4147, 4153, 4154, 4158, 4159, 4161, 4162, 4163, 4178, 4185, 4186, 4187, 4191, 4193, 4201, 4202, 4203, 4206, 4207, 4209, 4211, 4218, 4219, 4227, 4251, 4255, 4271, 4273, 4287, 4289, 4290, 4291, 4305, 4306, 4313, 4314, 4318, 4319, 4322, 4323, 4329, 5122, 5123, 5137, 5138, 5145, 5146] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      ∀ i : ℕ, i < d → u i = 5 * u (i+1) % 2^i ∧
        (5 ∣ u i → u (i+1) = u i / 5 + 2^i)) → 0 ∈ Nat.digits 10 q

/-- Rows 51 to 101 after the binary sieve. -/
def H2 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([5147, 5150, 5162, 5163, 5167, 5170, 5171, 5182, 5183, 5185, 5186, 5202, 5210, 5211, 5217, 5218, 5219, 5225, 5226, 5227, 5230, 5231, 5235, 5246, 5247, 5251, 5265, 5266, 5267, 5275, 5279, 5283, 5290, 5297, 5306, 5307, 5311, 5313, 5314, 5315, 5323, 5329, 5330, 5331, 5337, 5338, 5343, 5345, 5346, 5347, 6146] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      ∀ i : ℕ, i < d → u i = 5 * u (i+1) % 2^i ∧
        (5 ∣ u i → u (i+1) = u i / 5 + 2^i)) → 0 ∈ Nat.digits 10 q

/-- Rows 102 to 151 after the binary sieve. -/
def H3 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([6147, 6162, 6169, 6170, 6174, 6185, 6187, 6190, 6191, 6201, 6202, 6206, 6207, 6219, 6226, 6233, 6234, 6235, 6239, 6241, 6242, 6249, 6250, 6251, 6271, 6275, 6297, 6298, 6307, 6314, 6315, 6329, 6330, 6331, 6335, 6337, 6353, 6361, 6363, 6366, 6367, 6371, 7170, 7171, 7185, 7193, 7198, 7201, 7209, 7210] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      ∀ i : ℕ, i < d → u i = 5 * u (i+1) % 2^i ∧
        (5 ∣ u i → u (i+1) = u i / 5 + 2^i)) → 0 ∈ Nat.digits 10 q

/-- Rows 152 to 202 after the binary sieve. -/
def H4 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([7211, 7214, 7215, 7218, 7219, 7233, 7234, 7235, 7257, 7258, 7259, 7266, 7267, 7273, 7275, 7278, 7279, 7281, 7283, 7289, 7290, 7291, 7294, 7295, 7299, 7314, 7315, 7322, 7323, 7327, 7331, 7339, 7354, 7355, 7363, 7371, 7377, 7378, 7379, 7386, 7387, 7390, 7391, 7393, 8194, 8195, 8218, 8222, 8225, 8233, 8235] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      ∀ i : ℕ, i < d → u i = 5 * u (i+1) % 2^i ∧
        (5 ∣ u i → u (i+1) = u i / 5 + 2^i)) → 0 ∈ Nat.digits 10 q


set_option maxHeartbeats 44000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a008839_R1_H1_R1.H2 := by
  intro p1 p2 p3 p4 k _ hk
  let rows : List ℕ := (([4139, 4142, 4143, 4147, 4153, 4154, 4158, 4159, 4161, 4162, 4163, 4178, 4185, 4186, 4187, 4191, 4193, 4201, 4202, 4203, 4206, 4207, 4209, 4211, 4218, 4219, 4227, 4251, 4255, 4271, 4273, 4287, 4289, 4290, 4291, 4305, 4306, 4313, 4314, 4318, 4319, 4322, 4323, 4329, 5122, 5123, 5137, 5138, 5145, 5146] ++ [5147, 5150, 5162, 5163, 5167, 5170, 5171, 5182, 5183, 5185, 5186, 5202, 5210, 5211, 5217, 5218, 5219, 5225, 5226, 5227, 5230, 5231, 5235, 5246, 5247, 5251, 5265, 5266, 5267, 5275, 5279, 5283, 5290, 5297, 5306, 5307, 5311, 5313, 5314, 5315, 5323, 5329, 5330, 5331, 5337, 5338, 5343, 5345, 5346, 5347, 6146]) ++ ([6147, 6162, 6169, 6170, 6174, 6185, 6187, 6190, 6191, 6201, 6202, 6206, 6207, 6219, 6226, 6233, 6234, 6235, 6239, 6241, 6242, 6249, 6250, 6251, 6271, 6275, 6297, 6298, 6307, 6314, 6315, 6329, 6330, 6331, 6335, 6337, 6353, 6361, 6363, 6366, 6367, 6371, 7170, 7171, 7185, 7193, 7198, 7201, 7209, 7210] ++ [7211, 7214, 7215, 7218, 7219, 7233, 7234, 7235, 7257, 7258, 7259, 7266, 7267, 7273, 7275, 7278, 7279, 7281, 7283, 7289, 7290, 7291, 7294, 7295, 7299, 7314, 7315, 7322, 7323, 7327, 7331, 7339, 7354, 7355, 7363, 7371, 7377, 7378, 7379, 7386, 7387, 7390, 7391, 7393, 8194, 8195, 8218, 8222, 8225, 8233, 8235]))
  have proj : ([4139, 4142, 4143, 4147, 4153, 4154, 4158, 4159, 4161, 4162, 4163, 4178, 4185, 4186, 4187, 4191, 4193, 4201, 4202, 4203, 4206, 4207, 4209, 4211, 4218, 4219, 4227, 4251, 4255, 4271, 4273, 4287, 4289, 4290, 4291, 4305, 4306, 4313, 4314, 4318, 4319, 4322, 4323, 4329, 5122, 5123, 5137, 5138, 5145, 5146, 5147, 5150, 5162, 5163, 5167, 5170, 5171, 5182, 5183, 5185, 5186, 5202, 5210, 5211, 5217, 5218, 5219, 5225, 5226, 5227, 5230, 5231, 5235, 5246, 5247, 5251, 5265, 5266, 5267, 5275, 5279, 5283, 5290, 5297, 5306, 5307, 5311, 5313, 5314, 5315, 5323, 5329, 5330, 5331, 5337, 5338, 5343, 5345, 5346, 5347, 6146, 6147, 6162, 6169, 6170, 6174, 6185, 6187, 6190, 6191, 6201, 6202, 6206, 6207, 6219, 6226, 6233, 6234, 6235, 6239, 6241, 6242, 6249, 6250, 6251, 6271, 6275, 6297, 6298, 6307, 6314, 6315, 6329, 6330, 6331, 6335, 6337, 6353, 6361, 6363, 6366, 6367, 6371, 7170, 7171, 7185, 7193, 7198, 7201, 7209, 7210, 7211, 7214, 7215, 7218, 7219, 7233, 7234, 7235, 7257, 7258, 7259, 7266, 7267, 7273, 7275, 7278, 7279, 7281, 7283, 7289, 7290, 7291, 7294, 7295, 7299, 7314, 7315, 7322, 7323, 7327, 7331, 7339, 7354, 7355, 7363, 7371, 7377, 7378, 7379, 7386, 7387, 7390, 7391, 7393, 8194, 8195, 8218, 8222, 8225, 8233, 8235] : List ℕ) = rows := by decide +kernel
  rw [proj] at hk
  have low : 4139 ≤ k % 16384 := by
    have chk : (rows.all fun r => decide (4139 ≤ r)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp chk _ hk)
  let d := 29384*k/42039
  have hd : d ≤ k := by unfold d; omega
  obtain ⟨hlow,hhigh⟩ := sharpSplit k d rfl
  have size (i : ℕ) (hi : i < d) : 10^(i+1) ≤ 5^k :=
    le_trans (Nat.pow_le_pow_right (by decide) hi) hlow
  by_cases hl : 33554432 ≤ k
  · by_cases zero : 0 ∈ Nat.digits 10 (5^k)
    · exact zero
    have sieve : ∃ u : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      ∀ i : ℕ, i < d → u i = 5 * u (i+1) % 2^i ∧
        (5 ∣ u i → u (i+1) = u i / 5 + 2^i) := by
      refine ⟨fun i => 5^(k-i) % 2^i, rfl, ?_⟩
      intro i hi
      obtain ⟨ha,hr⟩ := digitAndCarry k i (hi.trans_le hd)
      refine ⟨hr, ?_⟩
      intro hm
      have nz : 5^k / 10^i % 10 ≠ 0 :=
        fun hz => zero (OMA.R_oeis_a008839_R1.zero_digit i _ (size i hi) hz)
      rw [ha] at nz
      exact (forcedLift i _ _ (Nat.mod_lt _ (by positivity)) hr nz hm).2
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
  · have cert : (rows.all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
      rw [show rows = (((([4139, 4142, 4143, 4147, 4153, 4154, 4158, 4159, 4161, 4162, 4163, 4178, 4185, 4186, 4187, 4191, 4193, 4201, 4202, 4203, 4206, 4207, 4209, 4211, 4218] : List ℕ) ++ [4219, 4227, 4251, 4255, 4271, 4273, 4287, 4289, 4290, 4291, 4305, 4306, 4313, 4314, 4318, 4319, 4322, 4323, 4329, 5122, 5123, 5137, 5138, 5145, 5146]) ++ ([5147, 5150, 5162, 5163, 5167, 5170, 5171, 5182, 5183, 5185, 5186, 5202, 5210, 5211, 5217, 5218, 5219, 5225, 5226, 5227, 5230, 5231, 5235, 5246, 5247] ++ [5251, 5265, 5266, 5267, 5275, 5279, 5283, 5290, 5297, 5306, 5307, 5311, 5313, 5314, 5315, 5323, 5329, 5330, 5331, 5337, 5338, 5343, 5345, 5346, 5347, 6146])) ++ (([6147, 6162, 6169, 6170, 6174, 6185, 6187, 6190, 6191, 6201, 6202, 6206, 6207, 6219, 6226, 6233, 6234, 6235, 6239, 6241, 6242, 6249, 6250, 6251, 6271] ++ [6275, 6297, 6298, 6307, 6314, 6315, 6329, 6330, 6331, 6335, 6337, 6353, 6361, 6363, 6366, 6367, 6371, 7170, 7171, 7185, 7193, 7198, 7201, 7209, 7210]) ++ ([7211, 7214, 7215, 7218, 7219, 7233, 7234, 7235, 7257, 7258, 7259, 7266, 7267, 7273, 7275, 7278, 7279, 7281, 7283, 7289, 7290, 7291, 7294, 7295, 7299] ++ [7314, 7315, 7322, 7323, 7327, 7331, 7339, 7354, 7355, 7363, 7371, 7377, 7378, 7379, 7386, 7387, 7390, 7391, 7393, 8194, 8195, 8218, 8222, 8225, 8233, 8235]))) by decide +kernel]
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨⟨⟨block1,block2⟩,⟨block3,block4⟩⟩,⟨⟨block5,block6⟩,⟨block7,block8⟩⟩⟩
    have checks := List.all_eq_true.mp cert _ hk
    have hc := List.all_eq_true.mp checks (k / 16384)
      (List.mem_range.mpr (by omega))
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hc
    obtain ⟨j,hj,hz⟩ := hc
    have minK : 4139 ≤ k := low.trans (Nat.mod_le k 16384)
    have minD : 144 ≤ d := (Nat.le_div_iff_mul_le (by decide : 0 < 42039)).mpr (by omega)
    apply OMA.R_oeis_a008839_R1.zero_digit (16+j) _ (size _ (by omega))
    have he := stride (k % 16384) (k / 16384) (by omega)
    rw [Nat.mod_add_div] at he
    rw [digit _ _ 144 (by omega), he]
    exact hz

end OMA.R_oeis_a008839_R1_H1_R1_H2_R1
