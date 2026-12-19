import OMAStatements.S_oeis_a076438

-- Credit: @thehalvo

namespace OMA.R_oeis_a076438_R1

/-- Squares and cubes. -/
def H1 : Prop :=
  ∀ k ∈ ({1, 2, 10, 29, 30, 38, 43, 46, 52, 59, 122, 126, 138, 142,
      146, 150, 154, 166, 170, 173} : Finset ℕ),
    ∀ a b : ℕ, 0 < a → 0 < b →
      (a ^ 2 = b ^ 3 + k ∨ b ^ 3 = a ^ 2 + k) →
      max (a ^ 2) (b ^ 3) ≤ 8000000

/-- Squares and prime powers of exponent at least five. -/
def H2 : Prop :=
  ∀ k ∈ ({1, 2, 10, 29, 30, 38, 43, 46, 52, 59, 122, 126, 138, 142,
      146, 150, 154, 166, 170, 173} : Finset ℕ),
    ∀ a b q : ℕ, 0 < a → 0 < b → q.Prime → 5 ≤ q →
      (a ^ 2 = b ^ q + k ∨ b ^ q = a ^ 2 + k) →
      max (a ^ 2) (b ^ q) ≤ 8000000

/-- Cubes and prime powers of exponent at least five. -/
def H3 : Prop :=
  ∀ k ∈ ({1, 2, 10, 29, 30, 38, 43, 46, 52, 59, 122, 126, 138, 142,
      146, 150, 154, 166, 170, 173} : Finset ℕ),
    ∀ a b q : ℕ, 0 < a → 0 < b → q.Prime → 5 ≤ q →
      (a ^ 3 = b ^ q + k ∨ b ^ q = a ^ 3 + k) →
      max (a ^ 3) (b ^ q) ≤ 8000000

/-- Powers of two distinct prime exponents at least five. -/
def H4 : Prop :=
  ∀ k ∈ ({1, 2, 10, 29, 30, 38, 43, 46, 52, 59, 122, 126, 138, 142,
      146, 150, 154, 166, 170, 173} : Finset ℕ),
    ∀ a b p q : ℕ, 0 < a → 0 < b → p.Prime → q.Prime → 5 ≤ p → p < q →
      (a ^ p = b ^ q + k ∨ b ^ q = a ^ p + k) →
      max (a ^ p) (b ^ q) ≤ 8000000
open OMA.S_oeis_a076438 (IsPerfectPower)

private theorem primeRepresentation {n : ℕ} (hn : IsPerfectPower n) :
    ∃ a p : ℕ, 0 < a ∧ p.Prime ∧ a ^ p = n := by
  obtain ⟨a, e, ha, he, rfl⟩ := hn
  obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd (n := e) (by omega)
  exact ⟨a ^ t, p, Nat.pow_pos ha, hp, by rw [ht, Nat.mul_comm p t, pow_mul]⟩

private theorem commonExponent {a b e k : ℕ} (he : 2 ≤ e) (hk : 0 < k)
    (h : a ^ e = b ^ e + k) : a ^ e ≤ k ^ 2 := by
  have hba : b < a := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle e
    omega
  obtain ⟨t, rfl⟩ : ∃ t, e = t + 2 := ⟨e - 2, by omega⟩
  have hmul := Nat.mul_le_mul_right b (Nat.pow_le_pow_left hba.le (t + 1))
  have hstep := Nat.mul_le_mul_left (a ^ (t + 1)) (show b + 1 ≤ a by omega)
  rw [Nat.mul_add, Nat.mul_one] at hstep
  rw [show t + 2 = (t + 1) + 1 by omega, pow_succ a, pow_succ b] at h
  have hpow : a ^ (t + 1) ≤ k := by omega
  have ha : a ≤ k := (Nat.le_self_pow (by omega : t + 1 ≠ 0) a).trans hpow
  calc
    a ^ (t + 2) = a ^ (t + 1) * a := pow_succ _ _
    _ ≤ k * k := Nat.mul_le_mul hpow ha
    _ = k ^ 2 := (pow_two _).symm

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem finiteClassification (k : ℕ) (hk : k ∈ ({1, 2, 10, 29, 30, 38, 43, 46, 52, 59, 122, 126, 138, 142,
      146, 150, 154, 166, 170, 173} : Finset ℕ)) :
    ∃ lo : ℕ, IsPerfectPower lo ∧ IsPerfectPower (lo + k) ∧
      ∀ y : ℕ, IsPerfectPower y → IsPerfectPower (y + k) → y + k ≤ 8000000 → y = lo := by
  let rows : List (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) :=
    [(1, (2, 3), (3, 2)), (2, (5, 2), (3, 3)),
     (10, (3, 7), (13, 3)), (29, (14, 2), (15, 2)),
     (30, (19, 3), (83, 2)), (38, (11, 3), (37, 2)),
     (43, (21, 2), (22, 2)), (46, (3, 5), (17, 2)),
     (52, (12, 2), (14, 2)), (59, (29, 2), (30, 2)),
     (122, (11, 2), (3, 5)), (126, (57, 2), (15, 3)),
     (138, (31, 3), (173, 2)), (142, (3, 3), (13, 2)),
     (146, (2723, 2), (195, 3)), (150, (2315, 2), (175, 3)),
     (154, (23, 3), (111, 2)), (166, (129, 2), (7, 5)),
     (170, (453, 2), (59, 3)), (173, (86, 2), (87, 2))]
  let value (r : ℕ × ℕ) := r.1 ^ r.2
  have gapSet : (rows.map Prod.fst).toFinset = ({1, 2, 10, 29, 30, 38, 43, 46, 52, 59, 122, 126, 138, 142,
      146, 150, 154, 166, 170, 173} : Finset ℕ) := by
    dsimp only [rows]
    decide +kernel
  rw [← gapSet] at hk
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  have rowData : ∀ r ∈ rows,
      0 < r.1 ∧ r.1 ≤ 173 ∧
      0 < r.2.1.1 ∧ 1 < r.2.1.2 ∧ 0 < r.2.2.1 ∧ 1 < r.2.2.2 ∧
      value r.2.2 = value r.2.1 + r.1 := by
    dsimp only [rows, value]
    decide +kernel
  obtain ⟨hkpos, hkmax, hlbase, hlexp, hubase, huexp, heq⟩ := rowData row hr
  refine ⟨value row.2.1, ⟨_, _, hlbase, hlexp, rfl⟩,
    ⟨_, _, hubase, huexp, heq⟩, ?_⟩
  -- Every power in the interval is a square or belongs to this list of higher powers.
  let higher : List ℕ :=
    [1, 8, 16, 27, 32, 64, 81, 125, 128, 216, 243, 256, 343, 512, 625, 729, 1000, 1024,
    1296, 1331, 1728, 2048, 2187, 2197, 2401, 2744, 3125, 3375, 4096, 4913, 5832, 6561,
    6859, 7776, 8000, 8192, 9261, 10000, 10648, 12167, 13824, 14641, 15625, 16384, 16807,
    17576, 19683, 20736, 21952, 24389, 27000, 28561, 29791, 32768, 35937, 38416, 39304,
    42875, 46656, 50625, 50653, 54872, 59049, 59319, 64000, 65536, 68921, 74088, 78125,
    79507, 83521, 85184, 91125, 97336, 100000, 103823, 104976, 110592, 117649, 125000,
    130321, 131072, 132651, 140608, 148877, 157464, 160000, 161051, 166375, 175616, 177147,
    185193, 194481, 195112, 205379, 216000, 226981, 234256, 238328, 248832, 250047, 262144,
    274625, 279841, 279936, 287496, 300763, 314432, 328509, 331776, 343000, 357911, 371293,
    373248, 389017, 390625, 405224, 421875, 438976, 456533, 456976, 474552, 493039, 512000,
    524288, 531441, 537824, 551368, 571787, 592704, 614125, 614656, 636056, 658503, 681472,
    704969, 707281, 729000, 753571, 759375, 778688, 804357, 810000, 823543, 830584, 857375,
    884736, 912673, 923521, 941192, 970299, 1000000, 1030301, 1048576, 1061208, 1092727,
    1124864, 1157625, 1185921, 1191016, 1225043, 1259712, 1295029, 1331000, 1336336,
    1367631, 1404928, 1419857, 1442897, 1481544, 1500625, 1520875, 1560896, 1594323,
    1601613, 1643032, 1679616, 1685159, 1728000, 1771561, 1815848, 1860867, 1874161,
    1889568, 1906624, 1953125, 2000376, 2048383, 2085136, 2097152, 2146689, 2197000,
    2248091, 2299968, 2313441, 2352637, 2406104, 2460375, 2476099, 2515456, 2560000,
    2571353, 2628072, 2685619, 2744000, 2803221, 2825761, 2863288, 2924207, 2985984,
    3048625, 3111696, 3112136, 3176523, 3200000, 3241792, 3307949, 3375000, 3418801,
    3442951, 3511808, 3581577, 3652264, 3723875, 3748096, 3796416, 3869893, 3944312,
    4019679, 4084101, 4096000, 4100625, 4173281, 4194304, 4251528, 4330747, 4410944,
    4477456, 4492125, 4574296, 4657463, 4741632, 4782969, 4826809, 4879681, 4913000,
    5000211, 5088448, 5153632, 5177717, 5268024, 5308416, 5359375, 5451776, 5545233,
    5639752, 5735339, 5764801, 5832000, 5929741, 6028568, 6128487, 6229504, 6250000,
    6331625, 6434856, 6436343, 6539203, 6644672, 6751269, 6765201, 6859000, 6967871,
    7077888, 7189057, 7301384, 7311616, 7414875, 7529536, 7645373, 7762392, 7880599,
    7890481, 7962624, 8000000]
  have covers : ∀ a ∈ List.range 201, ∀ e ∈ List.range 23,
      0 < a → 3 ≤ e → a ^ e ≤ 8000000 → a ^ e ∈ higher := by
    dsimp only [higher]
    decide +kernel
  have shape {n : ℕ} (hn : IsPerfectPower n) (hlim : n ≤ 8000000) :
      (∃ a : ℕ, a ^ 2 = n) ∨ n ∈ higher := by
    obtain ⟨a, e, ha, he, rfl⟩ := hn
    by_cases hone : a = 1
    · subst a
      exact Or.inl ⟨1, by simp⟩
    by_cases htwo : e = 2
    · exact Or.inl ⟨a, htwo ▸ rfl⟩
    have he3 : 3 ≤ e := by omega
    have hbase : a < 201 := by
      by_contra! hbig
      have h := (Nat.pow_le_pow_left hbig 3).trans (Nat.pow_le_pow_right ha he3)
      omega
    have hexp : e < 23 := by
      by_contra! hbig
      have h := (Nat.pow_le_pow_right (by decide : 0 < 2) hbig).trans
        (Nat.pow_le_pow_left (show 2 ≤ a by omega) e)
      omega
    exact Or.inr (covers a (List.mem_range.mpr hbase) e (List.mem_range.mpr hexp) ha he3 hlim)
  let possible (n : ℕ) : Bool :=
    (n.sqrt ^ 2 == n) || higher.toArray.binSearchContains n (fun x y => x < y)
  have marked : ∀ x ∈ higher, possible x = true := by
    dsimp only [higher, possible]
    decide +kernel
  have detects {n : ℕ} (hn : (∃ a : ℕ, a ^ 2 = n) ∨ n ∈ higher) : possible n = true := by
    rcases hn with ⟨a, rfl⟩ | h
    · simp [possible, Nat.sqrt_eq']
    · exact marked n h
  have mixed : ∀ r ∈ rows, ∀ x ∈ higher,
      (possible (x + r.1) = true → x = value r.2.1) ∧
      (0 < x - r.1 → possible (x - r.1) = true → x - r.1 = value r.2.1) := by
    dsimp only [rows, higher, possible, value]
    decide +kernel
  have squares : ∀ r ∈ rows, ∀ a ∈ List.range 174,
      0 < a ^ 2 - r.1 → (a ^ 2 - r.1).sqrt ^ 2 = a ^ 2 - r.1 →
      a ^ 2 - r.1 = value r.2.1 := by
    dsimp only [rows, value]
    decide +kernel
  intro y hy hu hlim
  have ypos : 0 < y := by
    obtain ⟨b, e, hb, _, rfl⟩ := hy
    exact Nat.pow_pos hb
  have yl := shape hy (by omega)
  have yu := shape hu hlim
  rcases yl with ⟨b, hb⟩ | hlow
  · rcases yu with ⟨a, ha⟩ | hhigh
    · have hgap : a ^ 2 = b ^ 2 + row.1 := by omega
      have hbound := commonExponent (by decide : 2 ≤ 2) hkpos hgap
      have ha173 : a ≤ 173 := by
        by_contra! hh
        have h1 : 30276 ≤ a ^ 2 := Nat.pow_le_pow_left (show 174 ≤ a by omega) 2
        have h2 := Nat.pow_le_pow_left hkmax 2
        omega
      have hsub : a ^ 2 - row.1 = b ^ 2 := by omega
      have hsqrt : (a ^ 2 - row.1).sqrt ^ 2 = a ^ 2 - row.1 := by
        rw [hsub, Nat.sqrt_eq']
      have h := squares row hr a (List.mem_range.mpr (by omega)) (by omega) hsqrt
      omega
    · have h := (mixed row hr (y + row.1) hhigh).2
      simpa using h (by omega) (by simpa using detects (Or.inl ⟨b, hb⟩))
  · exact (mixed row hr y hlow).1 (detects yu)

private theorem orderedHeight (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {k : ℕ} (hk : k ∈ ({1, 2, 10, 29, 30, 38, 43, 46, 52, 59, 122, 126, 138, 142,
      146, 150, 154, 166, 170, 173} : Finset ℕ))
    {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (gap : a ^ p = b ^ q + k ∨ b ^ q = a ^ p + k) :
    max (a ^ p) (b ^ q) ≤ 8000000 := by
  by_cases heq : p = q
  · subst q
    have limits : ∀ j ∈ ({1, 2, 10, 29, 30, 38, 43, 46, 52, 59, 122, 126, 138, 142,
      146, 150, 154, 166, 170, 173} : Finset ℕ), 0 < j ∧ j ≤ 173 := by decide
    obtain ⟨hkpos, hkle⟩ := limits k hk
    have hsmall : k ^ 2 ≤ 8000000 :=
      (Nat.pow_le_pow_left hkle 2).trans (by decide : 173 ^ 2 ≤ 8000000)
    rcases gap with h | h
    · have hbound := (commonExponent hp.two_le hkpos h).trans hsmall
      exact max_le hbound (by omega)
    · have hbound := (commonExponent hp.two_le hkpos h).trans hsmall
      exact max_le (by omega) hbound
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hp4 : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  have hq4 : q ≠ 4 := by
    rintro rfl
    norm_num at hq
  by_cases htwo : p = 2
  · subst p
    by_cases hthree : q = 3
    · subst q
      exact h1 k hk a b ha hb gap
    · exact h2 k hk a b q ha hb hq (by omega) gap
  by_cases hthree : p = 3
  · subst p
    exact h3 k hk a b q ha hb hq (by omega) gap
  exact h4 k hk a b p q ha hb hp hq (by omega) (by omega) gap

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a076438.main := by
  intro h1 h2 h3 h4 k hk
  obtain ⟨lo, hlo, hhi, uniqueLo⟩ := finiteClassification k hk
  refine ⟨(lo + k, lo), ⟨hhi, hlo, rfl⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  change x = y + k at hxy
  subst x
  obtain ⟨a, p, ha, hp, hap⟩ := primeRepresentation hx
  obtain ⟨b, q, hb, hq, hbq⟩ := primeRepresentation hy
  change a ^ p = y + k at hap
  change b ^ q = y at hbq
  have gap : a ^ p = b ^ q + k := by omega
  have bound : y + k ≤ 8000000 := by
    rw [← hap]
    rcases le_total p q with hpq | hqp
    · have h := orderedHeight h1 h2 h3 h4 hk ha hb hp hq hpq (Or.inl gap)
      exact (le_max_left _ _).trans h
    · have h := orderedHeight h1 h2 h3 h4 hk hb ha hq hp hqp (Or.inr gap)
      exact (le_max_right _ _).trans h
  exact congrArg (fun z : ℕ => (z + k, z)) (uniqueLo y hy hx bound)

end OMA.R_oeis_a076438_R1
