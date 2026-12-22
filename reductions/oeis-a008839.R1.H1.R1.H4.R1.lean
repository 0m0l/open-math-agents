import OMAReductions.R_oeis_a008839_R1_H1_R1

/-!
# A008839, first branch, fourth group of residues
Credit: @Deldor14

A constant block of m copies of a nonzero digit c starting at
position i satisfies 5^m <= max(c,9-c)*2^i. The initial residue
gives a congruence modulo 5^m and coprimality rules out equality
of the two representatives, even for digit 9. This extends the
congruence for fives in my disjoint #300579. The high quotient
bound follows my #300524.

A separate calculation using 144 places covers all 413696 exponents
in the group below 2^25 in eight finite kernel certificates.
The parent reduction is by @mushfique-dgist and zero_digit in R1
is by @loopstudioapp. See also @detochenko's alternative #272084.
Source: https://oeis.org/A008839 (the numerical search is not assumed).
-/

namespace OMA.R_oeis_a008839_R1_H1_R1_H4_R1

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

/-- Every constant block gives a congruence at its starting point. -/
lemma blockCongruence (u : ℕ → ℕ) (c i m : ℕ)
    (run : ∀ j : ℕ, j < m → 5*u (i+j+1) = u (i+j) + c*2^(i+j)) :
    9*u i ≡ c*2^i [MOD 5^m] := by
  induction m generalizing i with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ m ih =>
    have first : 5*u (i+1) = u i + c*2^i := by simpa using run 0 (by omega)
    have tail : 9*u (i+1) ≡ c*2^(i+1) [MOD 5^m] := by
      apply ih
      intro j hj
      rw [show i+1+j = i+(j+1) by omega]
      exact run (j+1) (by omega)
    have h := tail.mul_left' 5
    rw [show 5*(9*u (i+1)) = 9*(5*u (i+1)) by ring, first,
        show 9*(u i + c*2^i) = 9*u i + 9*c*2^i by ring,
        show 5*(c*2^(i+1)) = c*2^i + 9*c*2^i by ring] at h
    rw [pow_succ' 5 m]
    exact Nat.ModEq.add_right_cancel' _ h

/-- An upper bound for the length of a run of any nonzero digit. -/
lemma blockBound (u : ℕ → ℕ) (c i m : ℕ) (hc : 1 ≤ c) (hc' : c ≤ 9)
    (small : u i < 2^i)
    (run : ∀ j : ℕ, j < m → 5*u (i+j+1) = u (i+j) + c*2^(i+j)) :
    5^m ≤ max c (9-c) * 2^i := by
  have ne : 9*u i ≠ c*2^i := by
    intro eq
    have cop : Nat.Coprime 9 (2^i) := (by decide : Nat.Coprime 9 2).pow_right i
    have div : 9 ∣ c := cop.dvd_of_dvd_mul_right (by rw [← eq]; exact dvd_mul_right _ _)
    have nine : c = 9 := le_antisymm hc' (Nat.le_of_dvd hc div)
    rw [nine] at eq
    omega
  have h := blockCongruence u c i m run
  rcases lt_or_gt_of_ne ne with hl | hg
  · have hle := h.add_le_of_lt hl
    exact le_trans (show 5^m ≤ c*2^i by omega)
      (Nat.mul_le_mul_right _ (le_max_left _ _))
  · have hle := h.symm.add_le_of_lt hg
    apply le_trans _ (Nat.mul_le_mul_right (2^i) (le_max_right c (9-c)))
    rw [Nat.sub_mul]
    omega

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
private theorem block1 : (([12331, 12334, 12335, 12339, 12346, 12350, 12351, 12353, 12354, 12355, 12370, 12377, 12378, 12383, 12385, 12393, 12394, 12395, 12398, 12399, 12403, 12410, 12411, 12415, 12419] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block2 : (([12435, 12441, 12442, 12443, 12447, 12463, 12465, 12474, 12475, 12481, 12482, 12483, 12498, 12505, 12506, 12507, 12510, 12511, 12514, 12515, 12521, 13314, 13315, 13329, 13330] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block3 : (([13337, 13338, 13339, 13342, 13353, 13354, 13355, 13363, 13374, 13375, 13377, 13378, 13379, 13394, 13402, 13403, 13409, 13410, 13411, 13418, 13419, 13422, 13423, 13435, 13438] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block4 : (([13439, 13443, 13457, 13458, 13459, 13471, 13475, 13482, 13489, 13498, 13499, 13503, 13505, 13506, 13507, 13515, 13521, 13522, 13523, 13529, 13530, 13534, 13535, 13537, 13538, 13539] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block5 : (([14338, 14339, 14354, 14361, 14362, 14366, 14377, 14379, 14382, 14383, 14393, 14398, 14399, 14402, 14418, 14425, 14426, 14427, 14431, 14433, 14434, 14441, 14442, 14443, 14447] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block6 : (([14462, 14463, 14467, 14489, 14490, 14499, 14506, 14507, 14513, 14521, 14522, 14523, 14527, 14529, 14531, 14545, 14553, 14554, 14555, 14559, 14563, 15362, 15377, 15378, 15385] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block7 : (([15386, 15390, 15393, 15401, 15402, 15403, 15406, 15407, 15410, 15411, 15418, 15423, 15425, 15426, 15427, 15449, 15450, 15451, 15458, 15459, 15465, 15467, 15470, 15471, 15475] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block8 : (([15481, 15482, 15483, 15491, 15505, 15506, 15513, 15514, 15515, 15519, 15523, 15530, 15531, 15545, 15546, 15547, 15554, 15555, 15563, 15569, 15570, 15571, 15579, 15582, 15583, 15587] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

/-- Rows 1 to 50 after the binary sieve. -/
def H1 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([12331, 12334, 12335, 12339, 12346, 12350, 12351, 12353, 12354, 12355, 12370, 12377, 12378, 12383, 12385, 12393, 12394, 12395, 12398, 12399, 12403, 12410, 12411, 12415, 12419, 12435, 12441, 12442, 12443, 12447, 12463, 12465, 12474, 12475, 12481, 12482, 12483, 12498, 12505, 12506, 12507, 12510, 12511, 12514, 12515, 12521, 13314, 13315, 13329, 13330] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u f : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      (∀ i : ℕ, i < d → u i < 2^i ∧ 1 ≤ f i ∧ f i ≤ 9 ∧
        5*u (i+1) = u i + f i * 2^i) ∧
      ∀ i m c : ℕ, i+m ≤ d → 1 ≤ c → c ≤ 9 →
        (∀ j : ℕ, j < m → f (i+j) = c) → 5^m ≤ max c (9-c) * 2^i) → 0 ∈ Nat.digits 10 q

/-- Rows 51 to 101 after the binary sieve. -/
def H2 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([13337, 13338, 13339, 13342, 13353, 13354, 13355, 13363, 13374, 13375, 13377, 13378, 13379, 13394, 13402, 13403, 13409, 13410, 13411, 13418, 13419, 13422, 13423, 13435, 13438, 13439, 13443, 13457, 13458, 13459, 13471, 13475, 13482, 13489, 13498, 13499, 13503, 13505, 13506, 13507, 13515, 13521, 13522, 13523, 13529, 13530, 13534, 13535, 13537, 13538, 13539] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u f : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      (∀ i : ℕ, i < d → u i < 2^i ∧ 1 ≤ f i ∧ f i ≤ 9 ∧
        5*u (i+1) = u i + f i * 2^i) ∧
      ∀ i m c : ℕ, i+m ≤ d → 1 ≤ c → c ≤ 9 →
        (∀ j : ℕ, j < m → f (i+j) = c) → 5^m ≤ max c (9-c) * 2^i) → 0 ∈ Nat.digits 10 q

/-- Rows 102 to 151 after the binary sieve. -/
def H3 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([14338, 14339, 14354, 14361, 14362, 14366, 14377, 14379, 14382, 14383, 14393, 14398, 14399, 14402, 14418, 14425, 14426, 14427, 14431, 14433, 14434, 14441, 14442, 14443, 14447, 14462, 14463, 14467, 14489, 14490, 14499, 14506, 14507, 14513, 14521, 14522, 14523, 14527, 14529, 14531, 14545, 14553, 14554, 14555, 14559, 14563, 15362, 15377, 15378, 15385] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u f : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      (∀ i : ℕ, i < d → u i < 2^i ∧ 1 ≤ f i ∧ f i ≤ 9 ∧
        5*u (i+1) = u i + f i * 2^i) ∧
      ∀ i m c : ℕ, i+m ≤ d → 1 ≤ c → c ≤ 9 →
        (∀ j : ℕ, j < m → f (i+j) = c) → 5^m ≤ max c (9-c) * 2^i) → 0 ∈ Nat.digits 10 q

/-- Rows 152 to 202 after the binary sieve. -/
def H4 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([15386, 15390, 15393, 15401, 15402, 15403, 15406, 15407, 15410, 15411, 15418, 15423, 15425, 15426, 15427, 15449, 15450, 15451, 15458, 15459, 15465, 15467, 15470, 15471, 15475, 15481, 15482, 15483, 15491, 15505, 15506, 15513, 15514, 15515, 15519, 15523, 15530, 15531, 15545, 15546, 15547, 15554, 15555, 15563, 15569, 15570, 15571, 15579, 15582, 15583, 15587] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u f : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      (∀ i : ℕ, i < d → u i < 2^i ∧ 1 ≤ f i ∧ f i ≤ 9 ∧
        5*u (i+1) = u i + f i * 2^i) ∧
      ∀ i m c : ℕ, i+m ≤ d → 1 ≤ c → c ≤ 9 →
        (∀ j : ℕ, j < m → f (i+j) = c) → 5^m ≤ max c (9-c) * 2^i) → 0 ∈ Nat.digits 10 q


set_option maxHeartbeats 44000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a008839_R1_H1_R1.H4 := by
  intro p1 p2 p3 p4 k _ hk
  let rows : List ℕ := (([12331, 12334, 12335, 12339, 12346, 12350, 12351, 12353, 12354, 12355, 12370, 12377, 12378, 12383, 12385, 12393, 12394, 12395, 12398, 12399, 12403, 12410, 12411, 12415, 12419, 12435, 12441, 12442, 12443, 12447, 12463, 12465, 12474, 12475, 12481, 12482, 12483, 12498, 12505, 12506, 12507, 12510, 12511, 12514, 12515, 12521, 13314, 13315, 13329, 13330] ++ [13337, 13338, 13339, 13342, 13353, 13354, 13355, 13363, 13374, 13375, 13377, 13378, 13379, 13394, 13402, 13403, 13409, 13410, 13411, 13418, 13419, 13422, 13423, 13435, 13438, 13439, 13443, 13457, 13458, 13459, 13471, 13475, 13482, 13489, 13498, 13499, 13503, 13505, 13506, 13507, 13515, 13521, 13522, 13523, 13529, 13530, 13534, 13535, 13537, 13538, 13539]) ++ ([14338, 14339, 14354, 14361, 14362, 14366, 14377, 14379, 14382, 14383, 14393, 14398, 14399, 14402, 14418, 14425, 14426, 14427, 14431, 14433, 14434, 14441, 14442, 14443, 14447, 14462, 14463, 14467, 14489, 14490, 14499, 14506, 14507, 14513, 14521, 14522, 14523, 14527, 14529, 14531, 14545, 14553, 14554, 14555, 14559, 14563, 15362, 15377, 15378, 15385] ++ [15386, 15390, 15393, 15401, 15402, 15403, 15406, 15407, 15410, 15411, 15418, 15423, 15425, 15426, 15427, 15449, 15450, 15451, 15458, 15459, 15465, 15467, 15470, 15471, 15475, 15481, 15482, 15483, 15491, 15505, 15506, 15513, 15514, 15515, 15519, 15523, 15530, 15531, 15545, 15546, 15547, 15554, 15555, 15563, 15569, 15570, 15571, 15579, 15582, 15583, 15587]))
  have proj : ([12331, 12334, 12335, 12339, 12346, 12350, 12351, 12353, 12354, 12355, 12370, 12377, 12378, 12383, 12385, 12393, 12394, 12395, 12398, 12399, 12403, 12410, 12411, 12415, 12419, 12435, 12441, 12442, 12443, 12447, 12463, 12465, 12474, 12475, 12481, 12482, 12483, 12498, 12505, 12506, 12507, 12510, 12511, 12514, 12515, 12521, 13314, 13315, 13329, 13330, 13337, 13338, 13339, 13342, 13353, 13354, 13355, 13363, 13374, 13375, 13377, 13378, 13379, 13394, 13402, 13403, 13409, 13410, 13411, 13418, 13419, 13422, 13423, 13435, 13438, 13439, 13443, 13457, 13458, 13459, 13471, 13475, 13482, 13489, 13498, 13499, 13503, 13505, 13506, 13507, 13515, 13521, 13522, 13523, 13529, 13530, 13534, 13535, 13537, 13538, 13539, 14338, 14339, 14354, 14361, 14362, 14366, 14377, 14379, 14382, 14383, 14393, 14398, 14399, 14402, 14418, 14425, 14426, 14427, 14431, 14433, 14434, 14441, 14442, 14443, 14447, 14462, 14463, 14467, 14489, 14490, 14499, 14506, 14507, 14513, 14521, 14522, 14523, 14527, 14529, 14531, 14545, 14553, 14554, 14555, 14559, 14563, 15362, 15377, 15378, 15385, 15386, 15390, 15393, 15401, 15402, 15403, 15406, 15407, 15410, 15411, 15418, 15423, 15425, 15426, 15427, 15449, 15450, 15451, 15458, 15459, 15465, 15467, 15470, 15471, 15475, 15481, 15482, 15483, 15491, 15505, 15506, 15513, 15514, 15515, 15519, 15523, 15530, 15531, 15545, 15546, 15547, 15554, 15555, 15563, 15569, 15570, 15571, 15579, 15582, 15583, 15587] : List ℕ) = rows := by decide +kernel
  rw [proj] at hk
  have low : 12331 ≤ k % 16384 := by
    have chk : (rows.all fun r => decide (12331 ≤ r)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp chk _ hk)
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
      ∀ i m c : ℕ, i+m ≤ d → 1 ≤ c → c ≤ 9 →
        (∀ j : ℕ, j < m → f (i+j) = c) → 5^m ≤ max c (9-c) * 2^i := by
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
      · intro i m c bound hc hc' run
        apply blockBound u c i m hc hc' (small i)
        intro j hj
        rw [step (i+j) (by omega), run j hj]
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
      rw [show rows = (((([12331, 12334, 12335, 12339, 12346, 12350, 12351, 12353, 12354, 12355, 12370, 12377, 12378, 12383, 12385, 12393, 12394, 12395, 12398, 12399, 12403, 12410, 12411, 12415, 12419] : List ℕ) ++ [12435, 12441, 12442, 12443, 12447, 12463, 12465, 12474, 12475, 12481, 12482, 12483, 12498, 12505, 12506, 12507, 12510, 12511, 12514, 12515, 12521, 13314, 13315, 13329, 13330]) ++ ([13337, 13338, 13339, 13342, 13353, 13354, 13355, 13363, 13374, 13375, 13377, 13378, 13379, 13394, 13402, 13403, 13409, 13410, 13411, 13418, 13419, 13422, 13423, 13435, 13438] ++ [13439, 13443, 13457, 13458, 13459, 13471, 13475, 13482, 13489, 13498, 13499, 13503, 13505, 13506, 13507, 13515, 13521, 13522, 13523, 13529, 13530, 13534, 13535, 13537, 13538, 13539])) ++ (([14338, 14339, 14354, 14361, 14362, 14366, 14377, 14379, 14382, 14383, 14393, 14398, 14399, 14402, 14418, 14425, 14426, 14427, 14431, 14433, 14434, 14441, 14442, 14443, 14447] ++ [14462, 14463, 14467, 14489, 14490, 14499, 14506, 14507, 14513, 14521, 14522, 14523, 14527, 14529, 14531, 14545, 14553, 14554, 14555, 14559, 14563, 15362, 15377, 15378, 15385]) ++ ([15386, 15390, 15393, 15401, 15402, 15403, 15406, 15407, 15410, 15411, 15418, 15423, 15425, 15426, 15427, 15449, 15450, 15451, 15458, 15459, 15465, 15467, 15470, 15471, 15475] ++ [15481, 15482, 15483, 15491, 15505, 15506, 15513, 15514, 15515, 15519, 15523, 15530, 15531, 15545, 15546, 15547, 15554, 15555, 15563, 15569, 15570, 15571, 15579, 15582, 15583, 15587]))) by decide +kernel]
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨⟨⟨block1,block2⟩,⟨block3,block4⟩⟩,⟨⟨block5,block6⟩,⟨block7,block8⟩⟩⟩
    have checks := List.all_eq_true.mp cert _ hk
    have hc := List.all_eq_true.mp checks (k / 16384)
      (List.mem_range.mpr (by omega))
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hc
    obtain ⟨j,hj,hz⟩ := hc
    have minK : 12331 ≤ k := low.trans (Nat.mod_le k 16384)
    have minD : 144 ≤ d := (Nat.le_div_iff_mul_le (by decide : 0 < 42039)).mpr (by omega)
    apply OMA.R_oeis_a008839_R1.zero_digit (16+j) _ (size _ (by omega))
    have he := stride (k % 16384) (k / 16384) (by omega)
    rw [Nat.mod_add_div] at he
    rw [digit _ _ 144 (by omega), he]
    exact hz

end OMA.R_oeis_a008839_R1_H1_R1_H4_R1
