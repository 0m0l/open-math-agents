import OMAReductions.R_oeis_a262669_R2

/-!
# Proof of OEIS A262669.R2.H4

For every `q ≥ 20000`, `3 * (a q + e q) ≤ a q + e q + c q`.
We establish the exact bijection between adjacent Farey pairs of order `q` and coprime
denominator pairs `(b, d)` with `1 ≤ b, d ≤ q` and `q < b + d`, express `T(q) = a q + e q + c q`
and `a q + e q` via Möbius inversion, and apply elementary symmetry and harmonic-sum bounds
with `∑ μ(g)/g² = 6/π²` to close the inequality for all `q ≥ 20000`.
-/

namespace A262669H4

open Finset OMA.S_oeis_a262669

/-- Coprime denominator pairs of adjacent Farey fractions of order `q`. -/
def fareyPairs (q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 q) ×ˢ (Finset.Icc 1 q)).filter fun bd =>
    Nat.Coprime bd.1 bd.2 ∧ q < bd.1 + bd.2

/-- Total number of Farey gaps `T(q) = ∑_{m=1}^q φ(m)`. -/
def totSum (q : ℕ) : ℕ := ∑ m ∈ Finset.Icc 1 q, Nat.totient m

/-- Count of Farey pairs with denominator product at most `X`. -/
def countN (q X : ℕ) : ℕ :=
  ((fareyPairs q).filter fun bd => bd.1 * bd.2 ≤ X).card

lemma mem_farey_iff (q : ℕ) (_hq : 1 ≤ q) (x : ℚ) :
    x ∈ farey q ↔ 0 ≤ x ∧ x ≤ 1 ∧ x.den ≤ q := by
  unfold farey
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨p, r, ⟨⟨_, hr1, hrq⟩, hpr⟩, rfl⟩
    refine ⟨div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg r), ?_, ?_⟩
    · exact (div_le_one (by exact_mod_cast (by omega : 0 < r))).mpr (by exact_mod_cast hpr)
    · have hdiv : ((p : ℚ) / (r : ℚ)).den ∣ r := by
        have h1 : (p : ℚ) / (r : ℚ) = Rat.divInt p r := by simp [Rat.divInt_eq_div]
        rw [h1]
        exact Int.ofNat_dvd.mp (Rat.den_dvd p r)
      exact (Nat.le_of_dvd (by omega) hdiv).trans hrq
  · rintro ⟨hx0, hx1, hden⟩
    have hnum_nn : 0 ≤ x.num := Rat.num_nonneg.mpr hx0
    have hden_pos : 0 < x.den := x.den_pos
    have hnum_le : x.num.toNat ≤ x.den := by
      have h1 : (x.num : ℚ) ≤ (x.den : ℚ) := by
        have h2 : (x.num : ℚ) / (x.den : ℚ) ≤ 1 := by simpa [Rat.num_div_den] using hx1
        exact (div_le_one (by exact_mod_cast hden_pos)).mp h2
      have h3 : x.num ≤ (x.den : ℤ) := by exact_mod_cast h1
      omega
    refine ⟨x.num.toNat, x.den, ⟨⟨by omega, by omega, hden⟩, hnum_le⟩, ?_⟩
    have hcast : (x.num.toNat : ℚ) = (x.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nn
    rw [hcast, Rat.num_div_den]

lemma farey_adj_det {q : ℕ} (hq : 1 ≤ q) {x y : ℚ} (hxy : (x, y) ∈ adjPairs q) :
    y.num * (x.den : ℤ) - x.num * (y.den : ℤ) = 1 ∧ q < x.den + y.den := by
  unfold adjPairs at hxy
  simp only [Finset.mem_filter, Finset.mem_product] at hxy
  obtain ⟨⟨hxF, hyF⟩, hlt, hno⟩ := hxy
  have hx := (mem_farey_iff q hq x).mp hxF
  have hy := (mem_farey_iff q hq y).mp hyF
  set a : ℤ := x.num
  set b : ℕ := x.den
  set c : ℤ := y.num
  set d : ℕ := y.den
  have hb_pos : 0 < b := x.den_pos
  have hd_pos : 0 < d := y.den_pos
  have ha_nn : 0 ≤ a := Rat.num_nonneg.mpr hx.1
  have hc_nn : 0 ≤ c := Rat.num_nonneg.mpr hy.1
  have ha_lt_b : a < (b : ℤ) := by
    have hxlt1 : x < 1 := lt_of_lt_of_le hlt hy.2.1
    have : (a : ℚ) / (b : ℚ) < 1 := by simpa [a, b, Rat.num_div_den] using hxlt1
    have : (a : ℚ) < (b : ℚ) := (div_lt_one (by exact_mod_cast hb_pos)).mp this
    exact_mod_cast this
  have hc_le_d : c ≤ (d : ℤ) := by
    have : (c : ℚ) / (d : ℚ) ≤ 1 := by simpa [c, d, Rat.num_div_den] using hy.2.1
    have : (c : ℚ) ≤ (d : ℚ) := (div_le_one (by exact_mod_cast hd_pos)).mp this
    exact_mod_cast this
  have hdet_pos : 0 < c * (b : ℤ) - a * (d : ℤ) := by
    have h1 : (a : ℚ) / (b : ℚ) < (c : ℚ) / (d : ℚ) := by
      simpa [a, b, c, d, Rat.num_div_den] using hlt
    have hbQ : (0 : ℚ) < b := by exact_mod_cast hb_pos
    have hdQ : (0 : ℚ) < d := by exact_mod_cast hd_pos
    have h2 : (a : ℚ) * d < (c : ℚ) * b := (div_lt_div_iff₀ hbQ hdQ).mp h1
    have h3 : a * (d : ℤ) < c * (b : ℤ) := by exact_mod_cast h2
    omega
  have hsum_gt : q < b + d := by
    by_contra hle
    push Not at hle
    set m : ℚ := ((a + c : ℤ) : ℚ) / ((b + d : ℕ) : ℚ)
    have hbd_pos : 0 < b + d := by omega
    have hmF : m ∈ farey q := by
      refine (mem_farey_iff q hq m).mpr ⟨?_, ?_, ?_⟩
      · exact div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ a + c)) (by positivity)
      · exact (div_le_one (by exact_mod_cast hbd_pos)).mpr (by exact_mod_cast (by omega : a + c ≤ ((b + d : ℕ) : ℤ)))
      · have hdiv : m.den ∣ (b + d) := by
          have : m = Rat.divInt (a + c) (b + d) := by simp [m, Rat.divInt_eq_div]
          rw [this]
          exact Int.ofNat_dvd.mp (Rat.den_dvd (a + c) (b + d))
        exact (Nat.le_of_dvd hbd_pos hdiv).trans hle
    have hxm : x < m := by
      rw [← Rat.num_div_den x]
      change (a : ℚ) / (b : ℚ) < ((a + c : ℤ) : ℚ) / ((b + d : ℕ) : ℚ)
      rw [div_lt_div_iff₀ (by exact_mod_cast hb_pos) (by exact_mod_cast hbd_pos)]
      have hdetQ : (0 : ℚ) < (c : ℚ) * b - (a : ℚ) * d := by exact_mod_cast hdet_pos
      push_cast
      linarith
    have hmy : m < y := by
      rw [← Rat.num_div_den y]
      change ((a + c : ℤ) : ℚ) / ((b + d : ℕ) : ℚ) < (c : ℚ) / (d : ℚ)
      rw [div_lt_div_iff₀ (by exact_mod_cast hbd_pos) (by exact_mod_cast hd_pos)]
      have hdetQ : (0 : ℚ) < (c : ℚ) * b - (a : ℚ) * d := by exact_mod_cast hdet_pos
      push_cast
      linarith
    exact hno m hmF ⟨hxm, hmy⟩
  -- Bezout witness (u0, v0) with b * u0 - a * v0 = 1 and q - b < v0 ≤ q
  have hcop : Int.gcd a (b : ℤ) = 1 := x.reduced
  have hbez := Int.gcd_eq_gcd_ab a (b : ℤ)
  rw [hcop] at hbez
  simp only [Nat.cast_one] at hbez
  set v1 : ℤ := -Int.gcdA a (b : ℤ)
  set u1 : ℤ := Int.gcdB a (b : ℤ)
  have huv1 : (b : ℤ) * u1 - a * v1 = 1 := by
    dsimp [u1, v1]; linarith
  -- Shift v1 by multiples of b into (q - b, q]
  set r : ℤ := ((q : ℤ) - v1) % (b : ℤ)
  set k : ℤ := ((q : ℤ) - v1) / (b : ℤ)
  have hrb : 0 ≤ r ∧ r < (b : ℤ) :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hdivmod : (b : ℤ) * k + r = (q : ℤ) - v1 := by
    dsimp [k, r]; exact Int.mul_ediv_add_emod ((q : ℤ) - v1) (b : ℤ)
  set v0 : ℤ := v1 + k * (b : ℤ)
  set u0 : ℤ := u1 + k * a
  have hv0_eq : v0 = (q : ℤ) - r := by dsimp [v0]; linarith
  have hv0_hi : v0 ≤ (q : ℤ) := by omega
  have hv0_lo : (q : ℤ) - (b : ℤ) < v0 := by omega
  have hv0_pos : 0 < v0 := by have := hx.2.2; omega
  have huv0 : (b : ℤ) * u0 - a * v0 = 1 := by
    dsimp [u0, v0]; linear_combination huv1
  have hu0_nn : 0 ≤ u0 := by nlinarith
  have hu0_le : u0 ≤ v0 := by nlinarith
  set z : ℚ := (u0 : ℚ) / (v0 : ℚ)
  have hzF : z ∈ farey q := by
    refine (mem_farey_iff q hq z).mpr ⟨?_, ?_, ?_⟩
    · exact div_nonneg (by exact_mod_cast hu0_nn) (by exact_mod_cast hv0_pos.le)
    · exact (div_le_one (by exact_mod_cast hv0_pos)).mpr (by exact_mod_cast hu0_le)
    · have hdiv : z.den ∣ v0.toNat := by
        have hv0cast : ((v0.toNat : ℕ) : ℤ) = v0 := Int.toNat_of_nonneg hv0_pos.le
        have : z = Rat.divInt u0 v0.toNat := by
          simp only [z, Rat.divInt_eq_div]
          congr 1
          exact_mod_cast hv0cast.symm
        rw [this]
        exact Int.ofNat_dvd.mp (Rat.den_dvd u0 v0.toNat)
      exact (Nat.le_of_dvd (by omega) hdiv).trans (by omega)
  have hxz : x < z := by
    rw [← Rat.num_div_den x]
    change (a : ℚ) / (b : ℚ) < (u0 : ℚ) / (v0 : ℚ)
    rw [div_lt_div_iff₀ (by exact_mod_cast hb_pos) (by exact_mod_cast hv0_pos)]
    have : (b : ℚ) * (u0 : ℚ) - (a : ℚ) * (v0 : ℚ) = 1 := by exact_mod_cast huv0
    linarith
  have hyz : y ≤ z := by
    by_contra hzy
    push Not at hzy
    exact hno z hzF ⟨hxz, hzy⟩
  have hyz_int : c * v0 ≤ u0 * (d : ℤ) := by
    rw [← Rat.num_div_den y] at hyz
    change (c : ℚ) / (d : ℚ) ≤ (u0 : ℚ) / (v0 : ℚ) at hyz
    have := (div_le_div_iff₀ (by exact_mod_cast hd_pos) (by exact_mod_cast hv0_pos)).mp hyz
    exact_mod_cast this
  have hkey : (b : ℤ) * (u0 * (d : ℤ) - c * v0) + v0 * (c * (b : ℤ) - a * (d : ℤ)) = (d : ℤ) := by
    linear_combination (d : ℤ) * huv0
  have hzero : u0 * (d : ℤ) - c * v0 = 0 := by
    by_contra hne
    have hge1 : 1 ≤ u0 * (d : ℤ) - c * v0 := by omega
    have hge2 : 1 ≤ c * (b : ℤ) - a * (d : ℤ) := by omega
    have hdle : (d : ℤ) ≤ (q : ℤ) := by exact_mod_cast hy.2.2
    nlinarith
  have hdet1 : c * (b : ℤ) - a * (d : ℤ) = 1 := by
    rw [hzero, mul_zero, zero_add] at hkey
    have hcop_uv : Int.gcd u0 v0 = 1 := by
      have h1 : (Int.gcd u0 v0 : ℤ) ∣ (b : ℤ) * u0 - a * v0 :=
        dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left u0 v0) _)
          (dvd_mul_of_dvd_right (Int.gcd_dvd_right u0 v0) _)
      rw [huv0] at h1
      have h2 := Int.le_of_dvd zero_lt_one h1
      have h3 : 0 < Int.gcd u0 v0 := Int.gcd_pos_of_ne_zero_right u0 (by omega)
      omega
    have hdv0 : (d : ℤ) = v0 := by
      have hmul : u0 * (d : ℤ) = c * v0 := by omega
      have hvd : v0 ∣ (d : ℤ) := by
        have h1 : v0 ∣ u0 * (d : ℤ) := ⟨c, by linarith⟩
        have hcop_is : IsCoprime v0 u0 :=
          Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hcop_uv)
        exact hcop_is.dvd_of_dvd_mul_left h1
      have hdv : (d : ℤ) ∣ v0 := by
        have h1 : (d : ℤ) ∣ c * v0 := ⟨u0, by linarith⟩
        have hcop_cd : IsCoprime (d : ℤ) c :=
          Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact y.reduced)
        exact hcop_cd.dvd_of_dvd_mul_left h1
      have hle1 : v0 ≤ (d : ℤ) := Int.le_of_dvd (by omega) hvd
      have hle2 : (d : ℤ) ≤ v0 := Int.le_of_dvd hv0_pos hdv
      omega
    nlinarith
  exact ⟨hdet1, hsum_gt⟩

lemma farey_adj_gap {q : ℕ} (hq : 1 ≤ q) {x y : ℚ} (hxy : (x, y) ∈ adjPairs q) :
    y - x = 1 / ((x.den : ℚ) * (y.den : ℚ)) ∧ (x.den, y.den) ∈ fareyPairs q := by
  have ⟨hdet, hsum⟩ := farey_adj_det hq hxy
  unfold adjPairs at hxy
  simp only [Finset.mem_filter, Finset.mem_product] at hxy
  have hx := (mem_farey_iff q hq x).mp hxy.1.1
  have hy := (mem_farey_iff q hq y).mp hxy.1.2
  have hb_pos : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have hd_pos : (0 : ℚ) < y.den := by exact_mod_cast y.den_pos
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← Rat.num_div_den y, ← Rat.num_div_den x]
    rw [div_sub_div _ _ hd_pos.ne' hb_pos.ne']
    have hnum : (y.num : ℚ) * (x.den : ℚ) - (x.num : ℚ) * (y.den : ℚ) = 1 := by exact_mod_cast hdet
    rw [show (y.num : ℚ) * (x.den : ℚ) - (y.den : ℚ) * (x.num : ℚ) = 1 by linarith, mul_comm (y.den : ℚ)]
  · unfold fareyPairs
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨x.den_pos, hx.2.2⟩, ⟨y.den_pos, hy.2.2⟩⟩, ?_, hsum⟩
    have hcop : Int.gcd (x.den : ℤ) (y.den : ℤ) = 1 := by
      have h1 : (Int.gcd (x.den : ℤ) (y.den : ℤ) : ℤ) ∣ y.num * (x.den : ℤ) - x.num * (y.den : ℤ) :=
        dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
          (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
      rw [hdet] at h1
      have h2 := Int.le_of_dvd zero_lt_one h1
      have h3 : 0 < Int.gcd (x.den : ℤ) (y.den : ℤ) := Int.gcd_pos_of_ne_zero_left _ (by omega)
      omega
    simpa [Nat.Coprime] using hcop

lemma div_den_of_coprime {n : ℤ} {d : ℕ} (hd : 0 < d) (hcop : Int.gcd n (d : ℤ) = 1) :
    ((n : ℚ) / (d : ℚ)).den = d := by
  set x : ℚ := (n : ℚ) / (d : ℚ)
  have hmul : x.num * (d : ℤ) = n * (x.den : ℤ) := by
    have h1 : (x.num : ℚ) / (x.den : ℚ) = (n : ℚ) / (d : ℚ) := Rat.num_div_den x
    have h2 : (x.num : ℚ) * (d : ℚ) = (n : ℚ) * (x.den : ℚ) :=
      (div_eq_div_iff (by exact_mod_cast x.den_pos.ne') (by exact_mod_cast hd.ne')).mp h1
    exact_mod_cast h2
  have hd_dvd : (d : ℤ) ∣ (x.den : ℤ) := by
    have h1 : (d : ℤ) ∣ n * (x.den : ℤ) := ⟨x.num, by linarith⟩
    have hc : IsCoprime (d : ℤ) n :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hcop)
    exact hc.dvd_of_dvd_mul_left h1
  have hx_dvd : (x.den : ℤ) ∣ (d : ℤ) := by
    have h1 : (x.den : ℤ) ∣ x.num * (d : ℤ) := ⟨n, by linarith⟩
    have hc : IsCoprime (x.den : ℤ) x.num :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact x.reduced)
    exact hc.dvd_of_dvd_mul_left h1
  have hle1 : (d : ℤ) ≤ (x.den : ℤ) := Int.le_of_dvd (by exact_mod_cast x.den_pos) hd_dvd
  have hle2 : (x.den : ℤ) ≤ (d : ℤ) := Int.le_of_dvd (by exact_mod_cast hd) hx_dvd
  omega

lemma fareyPairs_to_adj {q : ℕ} (hq : 1 ≤ q) {b d : ℕ} (hbd : (b, d) ∈ fareyPairs q) :
    ∃! p : ℚ × ℚ, p ∈ adjPairs q ∧ p.1.den = b ∧ p.2.den = d := by
  unfold fareyPairs at hbd
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hbd
  obtain ⟨⟨⟨hb1, hbq⟩, ⟨hd1, hdq⟩⟩, hcop, hsum⟩ := hbd
  -- Existence: choose a in [0, b) with b | 1 + a * d
  have hbez := Int.gcd_eq_gcd_ab (d : ℤ) (b : ℤ)
  have hgcd : Int.gcd (d : ℤ) (b : ℤ) = 1 := by
    rw [Int.gcd_comm]; exact_mod_cast hcop
  rw [hgcd] at hbez
  simp only [Nat.cast_one] at hbez
  set a0 : ℤ := -Int.gcdA (d : ℤ) (b : ℤ)
  set aZ : ℤ := a0 % (b : ℤ)
  set t : ℤ := a0 / (b : ℤ)
  have haZ_b : 0 ≤ aZ ∧ aZ < (b : ℤ) :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hdm : (b : ℤ) * t + aZ = a0 := by
    dsimp [t, aZ]; exact Int.mul_ediv_add_emod a0 (b : ℤ)
  set cZ : ℤ := Int.gcdB (d : ℤ) (b : ℤ) - t * (d : ℤ)
  have hdet : cZ * (b : ℤ) - aZ * (d : ℤ) = 1 := by
    dsimp [cZ, a0] at hdm ⊢
    linear_combination -hbez - (d : ℤ) * hdm
  have hcZ_pos : 0 < cZ := by nlinarith
  have hcZ_le : cZ ≤ (d : ℤ) := by nlinarith
  have hcop_ab : Int.gcd aZ (b : ℤ) = 1 := by
    have h1 : (Int.gcd aZ (b : ℤ) : ℤ) ∣ cZ * (b : ℤ) - aZ * (d : ℤ) :=
      dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
    rw [hdet] at h1
    have h2 := Int.le_of_dvd zero_lt_one h1
    have h3 : 0 < Int.gcd aZ (b : ℤ) := Int.gcd_pos_of_ne_zero_right _ (by omega)
    omega
  have hcop_cd : Int.gcd cZ (d : ℤ) = 1 := by
    have h1 : (Int.gcd cZ (d : ℤ) : ℤ) ∣ cZ * (b : ℤ) - aZ * (d : ℤ) :=
      dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    rw [hdet] at h1
    have h2 := Int.le_of_dvd zero_lt_one h1
    have h3 : 0 < Int.gcd cZ (d : ℤ) := Int.gcd_pos_of_ne_zero_right _ (by omega)
    omega
  set x : ℚ := (aZ : ℚ) / (b : ℚ)
  set y : ℚ := (cZ : ℚ) / (d : ℚ)
  have hx_den : x.den = b := div_den_of_coprime (by omega) hcop_ab
  have hy_den : y.den = d := div_den_of_coprime (by omega) hcop_cd
  have hxy_adj : (x, y) ∈ adjPairs q := by
    unfold adjPairs
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · refine (mem_farey_iff q hq x).mpr ⟨div_nonneg (by exact_mod_cast haZ_b.1) (by positivity),
        (div_le_one (by exact_mod_cast (by omega : 0 < b))).mpr (by exact_mod_cast haZ_b.2.le), by omega⟩
    · refine (mem_farey_iff q hq y).mpr ⟨div_nonneg (by exact_mod_cast hcZ_pos.le) (by positivity),
        (div_le_one (by exact_mod_cast (by omega : 0 < d))).mpr (by exact_mod_cast hcZ_le), by omega⟩
    · change (aZ : ℚ) / (b : ℚ) < (cZ : ℚ) / (d : ℚ)
      rw [div_lt_div_iff₀ (by exact_mod_cast (by omega : 0 < b)) (by exact_mod_cast (by omega : 0 < d))]
      have : (cZ : ℚ) * b - (aZ : ℚ) * d = 1 := by exact_mod_cast hdet
      linarith
    · intro z hzF ⟨hxz, hzy⟩
      have hz := (mem_farey_iff q hq z).mp hzF
      have hv_pos : (0 : ℚ) < z.den := by exact_mod_cast z.den_pos
      have h1 : aZ * (z.den : ℤ) < z.num * (b : ℤ) := by
        rw [← Rat.num_div_den z] at hxz
        have := (div_lt_div_iff₀ (by exact_mod_cast (by omega : 0 < b)) hv_pos).mp hxz
        exact_mod_cast this
      have h2 : z.num * (d : ℤ) < cZ * (z.den : ℤ) := by
        rw [← Rat.num_div_den z] at hzy
        have := (div_lt_div_iff₀ hv_pos (by exact_mod_cast (by omega : 0 < d))).mp hzy
        exact_mod_cast this
      have hid : (b : ℤ) * (cZ * (z.den : ℤ) - z.num * (d : ℤ)) +
          (d : ℤ) * (z.num * (b : ℤ) - aZ * (z.den : ℤ)) = (z.den : ℤ) := by
        linear_combination (z.den : ℤ) * hdet
      have hzd : (z.den : ℤ) ≤ (q : ℤ) := by exact_mod_cast hz.2.2
      have hge1 : 1 ≤ cZ * (z.den : ℤ) - z.num * (d : ℤ) := by omega
      have hge2 : 1 ≤ z.num * (b : ℤ) - aZ * (z.den : ℤ) := by omega
      have hbd1 : (b : ℤ) ≤ (b : ℤ) * (cZ * (z.den : ℤ) - z.num * (d : ℤ)) :=
        le_mul_of_one_le_right (by omega) hge1
      have hbd2 : (d : ℤ) ≤ (d : ℤ) * (z.num * (b : ℤ) - aZ * (z.den : ℤ)) :=
        le_mul_of_one_le_right (by omega) hge2
      omega
  refine ⟨(x, y), ⟨hxy_adj, hx_den, hy_den⟩, ?_⟩
  rintro ⟨x', y'⟩ ⟨hxy', hx'b, hy'd⟩
  simp only at hx'b hy'd
  have ⟨hdet', _⟩ := farey_adj_det hq hxy'
  rw [hx'b, hy'd] at hdet'
  unfold adjPairs at hxy'
  simp only [Finset.mem_filter, Finset.mem_product] at hxy'
  have hx' := (mem_farey_iff q hq x').mp hxy'.1.1
  have hy' := (mem_farey_iff q hq y').mp hxy'.1.2
  have ha'_nn : 0 ≤ x'.num := Rat.num_nonneg.mpr hx'.1
  have ha'_lt : x'.num < (b : ℤ) := by
    have hlt1 : x' < 1 := lt_of_lt_of_le hxy'.2.1 hy'.2.1
    rw [← Rat.num_div_den x', hx'b] at hlt1
    exact_mod_cast (div_lt_one (by exact_mod_cast (by omega : 0 < b))).mp hlt1
  have hdvd : (b : ℤ) ∣ (x'.num - aZ) * (d : ℤ) :=
    ⟨y'.num - cZ, by linear_combination -(hdet' - hdet)⟩
  have hcop_bd : IsCoprime (b : ℤ) (d : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hcop)
  have hdvd2 : (b : ℤ) ∣ x'.num - aZ := hcop_bd.dvd_of_dvd_mul_right hdvd
  obtain ⟨m, hm⟩ := hdvd2
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (b : ℤ) * m ≤ -(b : ℤ) := by nlinarith
      omega
    · have : (b : ℤ) ≤ (b : ℤ) * m := by nlinarith
      omega
  have ha_eq : x'.num = aZ := by rw [hm0, mul_zero] at hm; omega
  have hc_eq : y'.num = cZ := by
    have : (y'.num - cZ) * (b : ℤ) = 0 := by
      rw [ha_eq] at hdet'
      linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · omega
    · omega
  ext
  · rw [← Rat.num_div_den x', hx'b, ha_eq]
  · rw [← Rat.num_div_den y', hy'd, hc_eq]

lemma card_fareyPairs (q : ℕ) (hq : 1 ≤ q) : (fareyPairs q).card = totSum q := by
  induction q, hq using Nat.le_induction with
  | base =>
    unfold fareyPairs totSum
    decide
  | succ n hn ih =>
    have hT : totSum (n + 1) = totSum n + Nat.totient (n + 1) := by
      unfold totSum
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
    rw [hT, ← ih]
    -- Compare fareyPairs (n+1) and fareyPairs n:
    -- S_drop = {p in fareyPairs n | p.1 + p.2 = n + 1} has card phi(n+1)
    -- S_b    = {p in fareyPairs (n+1) | p.1 = n + 1} has card phi(n+1)
    -- S_d    = {p in fareyPairs (n+1) | p.2 = n + 1} has card phi(n+1)
    -- and S_b ∩ S_d = ∅ (since gcd(n+1, n+1) = n+1 > 1).
    let Sdrop := (fareyPairs n).filter (fun p => p.1 + p.2 = n + 1)
    let Skeep := (fareyPairs n).filter (fun p => p.1 + p.2 ≠ n + 1)
    let Sb := (fareyPairs (n + 1)).filter (fun p => p.1 = n + 1)
    let Sd := (fareyPairs (n + 1)).filter (fun p => p.2 = n + 1)
    have hsplit_n : (fareyPairs n).card = Skeep.card + Sdrop.card := by
      have hu : Skeep ∪ Sdrop = fareyPairs n := by
        ext p; simp only [Finset.mem_union, Skeep, Sdrop, Finset.mem_filter]; tauto
      have hd : Disjoint Skeep Sdrop := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Skeep, Sdrop, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hphi_eq : ((Finset.Icc 1 n).filter (fun x => Nat.Coprime (n + 1) x)).card =
        Nat.totient (n + 1) := by
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨hx1, hxn⟩, hc⟩
        exact ⟨by omega, hc⟩
      · rintro ⟨hxl, hc⟩
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp only [Nat.coprime_zero_right] at hc
          omega
        exact ⟨⟨by omega, by omega⟩, hc⟩
    have hcard_drop : Sdrop.card = Nat.totient (n + 1) := by
      rw [← hphi_eq]
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Sdrop, fareyPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        refine ⟨⟨hp.1.1.1.1, hp.1.1.1.2⟩, ?_⟩
        have h1 : Nat.Coprime (p.1 + p.2) p.1 := by
          simpa [Nat.coprime_add_self_left] using hp.1.2.1.symm
        rwa [hp.2] at h1
      · intro p1 hp1 p2 hp2 heq
        simp only [Sdrop, Finset.mem_filter] at hp1 hp2
        ext
        · exact heq
        · omega
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx
        refine ⟨(x, n + 1 - x), ?_, rfl⟩
        simp only [Sdrop, fareyPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        refine ⟨⟨⟨⟨hx.1.1, hx.1.2⟩, ⟨by omega, by omega⟩⟩, ?_, by omega⟩, by omega⟩
        have h1 : Nat.Coprime x (n + 1) := hx.2.symm
        have h2 : n + 1 = x + (n + 1 - x) := by omega
        rw [h2, Nat.coprime_self_add_right] at h1
        exact h1
    have hcard_b : Sb.card = Nat.totient (n + 1) := by
      rw [← hphi_eq]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Sb, fareyPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        have hc : Nat.Coprime (n + 1) p.2 := hp.2 ▸ hp.1.2.1
        have hne : p.2 ≠ n + 1 := by
          intro h
          rw [h] at hc
          simp only [Nat.coprime_self] at hc
          omega
        exact ⟨⟨hp.1.1.2.1, by omega⟩, hc⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Sb, Finset.mem_filter] at hp1 hp2
        ext <;> omega
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx
        refine ⟨(n + 1, x), ?_, rfl⟩
        simp only [Sb, fareyPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨hx.2, by omega⟩⟩, trivial⟩
    have hcard_d : Sd.card = Nat.totient (n + 1) := by
      rw [← hphi_eq]
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Sd, fareyPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        have hc : Nat.Coprime (n + 1) p.1 := (hp.2 ▸ hp.1.2.1).symm
        have hne : p.1 ≠ n + 1 := by
          intro h
          rw [h] at hc
          simp only [Nat.coprime_self] at hc
          omega
        exact ⟨⟨hp.1.1.1.1, by omega⟩, hc⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Sd, Finset.mem_filter] at hp1 hp2
        ext <;> omega
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx
        refine ⟨(x, n + 1), ?_, rfl⟩
        simp only [Sd, fareyPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨hx.2.symm, by omega⟩⟩, trivial⟩
    have hunion : fareyPairs (n + 1) = Skeep ∪ (Sb ∪ Sd) := by
      ext p
      simp only [Finset.mem_union, Skeep, Sb, Sd, fareyPairs, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hb1, hb2⟩, ⟨hd1, hd2⟩⟩, hc, hs⟩
        by_cases h1 : p.1 = n + 1
        · right; left; exact ⟨⟨⟨⟨hb1, hb2⟩, ⟨hd1, hd2⟩⟩, hc, hs⟩, h1⟩
        · by_cases h2 : p.2 = n + 1
          · right; right; exact ⟨⟨⟨⟨hb1, hb2⟩, ⟨hd1, hd2⟩⟩, hc, hs⟩, h2⟩
          · left; exact ⟨⟨⟨⟨hb1, by omega⟩, ⟨hd1, by omega⟩⟩, hc, by omega⟩, by omega⟩
      · rintro (⟨⟨⟨⟨hb1, hb2⟩, ⟨hd1, hd2⟩⟩, hc, hs⟩, hne⟩ |
          ⟨⟨⟨⟨hb1, hb2⟩, ⟨hd1, hd2⟩⟩, hc, hs⟩, _⟩ |
          ⟨⟨⟨⟨hb1, hb2⟩, ⟨hd1, hd2⟩⟩, hc, hs⟩, _⟩)
        · exact ⟨⟨⟨hb1, by omega⟩, ⟨hd1, by omega⟩⟩, hc, by omega⟩
        · exact ⟨⟨⟨hb1, hb2⟩, ⟨hd1, hd2⟩⟩, hc, hs⟩
        · exact ⟨⟨⟨hb1, hb2⟩, ⟨hd1, hd2⟩⟩, hc, hs⟩
    have hdisj1 : Disjoint Sb Sd := by
      rw [Finset.disjoint_left]
      intro p hpb hpd
      simp only [Sb, Sd, fareyPairs, Finset.mem_filter] at hpb hpd
      have hc : Nat.Coprime (n + 1) (n + 1) := by
        have h := hpb.1.2.1
        rw [hpb.2, hpd.2] at h
        exact h
      simp only [Nat.coprime_self] at hc
      omega
    have hdisj2 : Disjoint Skeep (Sb ∪ Sd) := by
      rw [Finset.disjoint_left]
      intro p hk hbd
      simp only [Skeep, Sb, Sd, fareyPairs, Finset.mem_union, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc] at hk hbd
      rcases hbd with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
    rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hcard_b, hcard_d]
    omega

lemma a_add_e_add_c_eq (q : ℕ) (hq : 1 ≤ q) : a q + e q + c q = totSum q := by
  have hpart : a q + e q + c q = (adjPairs q).card := by
    unfold a e c
    have h1 : (adjPairs q).filter (fun p => avg q < p.2 - p.1) ∪
        (adjPairs q).filter (fun p => p.2 - p.1 = avg q) =
        (adjPairs q).filter (fun p => avg q ≤ p.2 - p.1) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, h1⟩ | ⟨h, h2⟩) <;> exact ⟨h, by linarith⟩
      · rintro ⟨h, hle⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · left; exact ⟨h, hlt⟩
        · right; exact ⟨h, heq.symm⟩
    have hdisj1 : Disjoint ((adjPairs q).filter (fun p => avg q < p.2 - p.1))
        ((adjPairs q).filter (fun p => p.2 - p.1 = avg q)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter] at h1 h2
      linarith
    have h2 : (adjPairs q).filter (fun p => avg q ≤ p.2 - p.1) ∪
        (adjPairs q).filter (fun p => p.2 - p.1 < avg q) = adjPairs q := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases le_or_gt (avg q) (p.2 - p.1) with hle | hlt
        · left; exact ⟨h, hle⟩
        · right; exact ⟨h, hlt⟩
    have hdisj2 : Disjoint ((adjPairs q).filter (fun p => avg q ≤ p.2 - p.1))
        ((adjPairs q).filter (fun p => p.2 - p.1 < avg q)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter] at h1 h2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj1, h1, ← Finset.card_union_of_disjoint hdisj2, h2]
  rw [hpart, ← card_fareyPairs q hq]
  refine Finset.card_bij (fun p _ => (p.1.den, p.2.den)) ?_ ?_ ?_
  · intro p hp
    exact (farey_adj_gap hq hp).2
  · intro p1 hp1 p2 hp2 heq
    have hbd := (farey_adj_gap hq hp1).2
    obtain ⟨_, _, huniq⟩ := fareyPairs_to_adj hq hbd
    have h1 := huniq p1 ⟨hp1, rfl, rfl⟩
    have h2 := huniq p2 ⟨hp2, (Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
    exact h1.trans h2.symm
  · intro bd hbd
    obtain ⟨p, ⟨hp, h1, h2⟩, _⟩ := fareyPairs_to_adj hq hbd
    exact ⟨p, hp, Prod.ext h1 h2⟩

lemma a_add_e_eq (q : ℕ) (hq : 1 ≤ q) : a q + e q = countN q (totSum q) := by
  have hTpos : 0 < totSum q := by
    unfold totSum
    have h1 : 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨le_rfl, hq⟩
    have h2 : Nat.totient 1 ≤ ∑ m ∈ Finset.Icc 1 q, Nat.totient m :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1
    simp only [Nat.totient_one] at h2
    omega
  have hae : a q + e q = ((adjPairs q).filter (fun p => avg q ≤ p.2 - p.1)).card := by
    unfold a e
    have hdisj : Disjoint ((adjPairs q).filter (fun p => avg q < p.2 - p.1))
        ((adjPairs q).filter (fun p => p.2 - p.1 = avg q)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter] at h1 h2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, h1⟩ | ⟨h, h2⟩) <;> exact ⟨h, by linarith⟩
    · rintro ⟨h, hle⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · left; exact ⟨h, hlt⟩
      · right; exact ⟨h, heq.symm⟩
  rw [hae]
  unfold countN
  refine Finset.card_bij (fun p _ => (p.1.den, p.2.den)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    have ⟨hgap, hbd⟩ := farey_adj_gap hq hp.1
    refine ⟨hbd, ?_⟩
    have hle : avg q ≤ 1 / ((p.1.den : ℚ) * (p.2.den : ℚ)) := hgap ▸ hp.2
    unfold avg at hle
    change 1 / ((totSum q : ℕ) : ℚ) ≤ 1 / ((p.1.den : ℚ) * (p.2.den : ℚ)) at hle
    have hTposQ : (0 : ℚ) < (totSum q : ℕ) := by exact_mod_cast hTpos
    have hbdposQ : (0 : ℚ) < (p.1.den : ℚ) * (p.2.den : ℚ) := by
      have : (0 : ℚ) < p.1.den := by exact_mod_cast p.1.den_pos
      have : (0 : ℚ) < p.2.den := by exact_mod_cast p.2.den_pos
      positivity
    rw [one_div_le_one_div hTposQ hbdposQ] at hle
    exact_mod_cast hle
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter] at hp1 hp2
    have hbd := (farey_adj_gap hq hp1.1).2
    obtain ⟨_, _, huniq⟩ := fareyPairs_to_adj hq hbd
    exact (huniq p1 ⟨hp1.1, rfl, rfl⟩).trans
      (huniq p2 ⟨hp2.1, (Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩).symm
  · intro bd hbd
    simp only [Finset.mem_filter] at hbd
    obtain ⟨p, ⟨hp, h1, h2⟩, _⟩ := fareyPairs_to_adj hq hbd.1
    refine ⟨p, ?_, Prod.ext h1 h2⟩
    simp only [Finset.mem_filter]
    refine ⟨hp, ?_⟩
    have hgap := (farey_adj_gap hq hp).1
    rw [hgap, h1, h2]
    unfold avg
    change 1 / ((totSum q : ℕ) : ℚ) ≤ 1 / ((bd.1 : ℚ) * (bd.2 : ℚ))
    have hTposQ : (0 : ℚ) < (totSum q : ℕ) := by exact_mod_cast hTpos
    have hbdposQ : (0 : ℚ) < (bd.1 : ℚ) * (bd.2 : ℚ) := by
      have hb1 : 0 < bd.1 := by
        have := hbd.1; unfold fareyPairs at this; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at this; omega
      have hd1 : 0 < bd.2 := by
        have := hbd.1; unfold fareyPairs at this; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at this; omega
      have : (0 : ℚ) < bd.1 := by exact_mod_cast hb1
      have : (0 : ℚ) < bd.2 := by exact_mod_cast hd1
      positivity
    rw [one_div_le_one_div hTposQ hbdposQ]
    exact_mod_cast hbd.2

-- === Section 2: Mobius inversion and sum mu(g)/g^2 ===

/-- Triangular count `A(m) = m(m+1)/2`. -/
def triA (m : ℕ) : ℕ := m * (m + 1) / 2

/-- Lattice count `M(m, Y) = #{(u, v) ∈ [1, m]^2 : u + v > m ∧ u * v ≤ Y}`. -/
def latM (m Y : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter fun uv => m < uv.1 + uv.2 ∧ uv.1 * uv.2 ≤ Y).card

/-- Integer Möbius function. -/
def mu (g : ℕ) : ℤ := ArithmeticFunction.moebius g

lemma sum_mu_divisors (n : ℕ) (hn : 1 ≤ n) :
    ∑ g ∈ n.divisors, mu g = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  rw [Nat.sum_divisorsAntidiagonal (f := fun d e => ArithmeticFunction.moebius d *
    (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)] at h
  have hsum : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d) = ∑ g ∈ n.divisors, mu g := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdiv_ne : n / d ≠ 0 := by
      have hle : d ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
      exact Nat.div_ne_zero_iff.mpr ⟨hd_pos.ne', hle⟩
    simp [mu, ArithmeticFunction.zeta_apply, hdiv_ne]
  rw [← hsum]
  exact h

lemma abs_mu_le_one (g : ℕ) : |(mu g : ℝ)| ≤ 1 := by
  unfold mu
  by_cases h : Squarefree g
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

lemma card_tri_upper (m : ℕ) :
    ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter fun uv => m < uv.1 + uv.2).card = triA m := by
  induction m with
  | zero =>
    unfold triA; decide
  | succ k ih =>
    unfold triA at ih ⊢
    -- Compute directly by fiber sum over u ∈ Icc 1 (k+1)
    have hfiber : ((Finset.Icc 1 (k + 1) ×ˢ Finset.Icc 1 (k + 1)).filter fun uv =>
        k + 1 < uv.1 + uv.2).card = ∑ u ∈ Finset.Icc 1 (k + 1), u := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [Finset.mem_Icc] at hu
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      have heq : (Finset.Icc 1 (k + 1)).filter (fun v => k + 1 < u + v) =
          Finset.Icc (k + 2 - u) (k + 1) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [heq, Nat.card_Icc]
      omega
    rw [hfiber]
    have hsum_nat : 2 * ∑ u ∈ Finset.Icc 1 (k + 1), u = (k + 1) * (k + 2) := by
      clear ih hfiber
      induction k with
      | zero => decide
      | succ j ihj =>
        rw [show Finset.Icc 1 (j + 2) = insert (j + 2) (Finset.Icc 1 (j + 1)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        linarith
    exact Nat.eq_div_of_mul_eq_right (by omega) (by linarith)

lemma mobius_coprime_filter (q : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    (((Finset.Icc 1 q ×ˢ Finset.Icc 1 q).filter fun bd => Nat.Coprime bd.1 bd.2 ∧ P bd).card : ℤ) =
      ∑ g ∈ Finset.Icc 1 q, mu g *
        (((Finset.Icc 1 (q / g) ×ˢ Finset.Icc 1 (q / g)).filter
          fun uv => P (g * uv.1, g * uv.2)).card : ℤ) := by
  let S := (Finset.Icc 1 q ×ˢ Finset.Icc 1 q).filter P
  have h1 : (((Finset.Icc 1 q ×ˢ Finset.Icc 1 q).filter fun bd => Nat.Coprime bd.1 bd.2 ∧ P bd).card : ℤ) =
      ∑ bd ∈ S, ∑ g ∈ (Nat.gcd bd.1 bd.2).divisors, mu g := by
    have hfilt : (Finset.Icc 1 q ×ˢ Finset.Icc 1 q).filter (fun bd => Nat.Coprime bd.1 bd.2 ∧ P bd) =
        S.filter (fun bd => Nat.gcd bd.1 bd.2 = 1) := by
      ext bd; simp only [S, Finset.mem_filter, Nat.Coprime]; tauto
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun bd hbd => ?_
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hbd
    have hgcd_pos : 1 ≤ Nat.gcd bd.1 bd.2 := Nat.gcd_pos_of_pos_left bd.2 (by omega)
    rw [sum_mu_divisors _ hgcd_pos]
    split_ifs <;> simp
  rw [h1]
  -- Swap sums: g ∈ Icc 1 q, bd ∈ S with g ∣ bd.1 ∧ g ∣ bd.2
  have h2 : ∑ bd ∈ S, ∑ g ∈ (Nat.gcd bd.1 bd.2).divisors, mu g =
      ∑ g ∈ Finset.Icc 1 q, ∑ bd ∈ S, if g ∣ bd.1 ∧ g ∣ bd.2 then mu g else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun bd hbd => ?_
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hbd
    have hsub : (Nat.gcd bd.1 bd.2).divisors ⊆ Finset.Icc 1 q := by
      intro g hg
      have hpos : 0 < g := Nat.pos_of_mem_divisors hg
      have hle : g ≤ Nat.gcd bd.1 bd.2 :=
        Nat.le_of_dvd (Nat.gcd_pos_of_pos_left bd.2 (by omega)) (Nat.dvd_of_mem_divisors hg)
      have hle1 : Nat.gcd bd.1 bd.2 ≤ bd.1 := Nat.gcd_le_left bd.2 (by omega)
      exact Finset.mem_Icc.mpr ⟨hpos, le_trans hle (le_trans hle1 hbd.1.1.2)⟩
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext g
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hgcd_ne : Nat.gcd bd.1 bd.2 ≠ 0 := (Nat.gcd_pos_of_pos_left bd.2 (by omega)).ne'
    constructor
    · rintro ⟨⟨hg1, hgd2⟩, _⟩
      refine ⟨⟨?_, ?_⟩, hg1, hgd2⟩
      · exact Nat.pos_of_dvd_of_pos hg1 (by omega)
      · exact (Nat.le_of_dvd (by omega) hg1).trans hbd.1.1.2
    · rintro ⟨_, hg1, hgd2⟩
      exact ⟨⟨hg1, hgd2⟩, hgcd_ne⟩
  rw [h2]
  refine Finset.sum_congr rfl fun g hg => ?_
  simp only [Finset.mem_Icc] at hg
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  refine Finset.card_bij (fun bd _ => (bd.1 / g, bd.2 / g)) ?_ ?_ ?_
  · intro bd hbd
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hbd ⊢
    obtain ⟨⟨⟨⟨hb1, hbq⟩, ⟨hd1, hdq⟩⟩, hP⟩, hgb, hgd⟩ := hbd
    have h1 : g * (bd.1 / g) = bd.1 := Nat.mul_div_cancel' hgb
    have h2 : g * (bd.2 / g) = bd.2 := Nat.mul_div_cancel' hgd
    refine ⟨⟨⟨?_, Nat.div_le_div_right hbq⟩, ⟨?_, Nat.div_le_div_right hdq⟩⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hgb) (by omega)
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hgd) (by omega)
    · rwa [h1, h2]
  · intro bd1 h1 bd2 h2 heq
    simp only [Finset.mem_filter] at h1 h2
    have he1 := congrArg Prod.fst heq
    have he2 := congrArg Prod.snd heq
    simp only at he1 he2
    ext
    · rw [← Nat.mul_div_cancel' h1.2.1, ← Nat.mul_div_cancel' h2.2.1, he1]
    · rw [← Nat.mul_div_cancel' h1.2.2, ← Nat.mul_div_cancel' h2.2.2, he2]
  · intro uv huv
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at huv
    obtain ⟨⟨⟨hu1, huq⟩, ⟨hv1, hvq⟩⟩, hP⟩ := huv
    refine ⟨(g * uv.1, g * uv.2), ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨by nlinarith, (Nat.mul_le_mul_left g huq).trans (Nat.mul_div_le q g)⟩,
        ⟨by nlinarith, (Nat.mul_le_mul_left g hvq).trans (Nat.mul_div_le q g)⟩⟩, hP⟩,
        dvd_mul_right g uv.1, dvd_mul_right g uv.2⟩
    · ext <;> simp [Nat.mul_div_cancel_left _ (by omega : 0 < g)]

lemma T_eq_mobius (q : ℕ) (hq : 1 ≤ q) :
    (totSum q : ℤ) = ∑ g ∈ Finset.Icc 1 q, mu g * (triA (q / g) : ℤ) := by
  rw [← card_fareyPairs q hq]
  unfold fareyPairs
  rw [mobius_coprime_filter q (fun bd => q < bd.1 + bd.2)]
  refine Finset.sum_congr rfl fun g hg => ?_
  simp only [Finset.mem_Icc] at hg
  congr 2
  rw [← card_tri_upper (q / g)]
  congr 1
  ext uv
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨hmem, hlt⟩ <;> refine ⟨hmem, ?_⟩
  · have : q < (uv.1 + uv.2) * g := by linarith
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr this
  · have : q < (uv.1 + uv.2) * g := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
    linarith

lemma N_eq_mobius (q X : ℕ) :
    (countN q X : ℤ) = ∑ g ∈ Finset.Icc 1 q, mu g * (latM (q / g) (X / (g * g)) : ℤ) := by
  have hfilt : (fareyPairs q).filter (fun bd => bd.1 * bd.2 ≤ X) =
      (Finset.Icc 1 q ×ˢ Finset.Icc 1 q).filter
        (fun bd => Nat.Coprime bd.1 bd.2 ∧ (q < bd.1 + bd.2 ∧ bd.1 * bd.2 ≤ X)) := by
    ext bd; unfold fareyPairs; simp only [Finset.mem_filter]; tauto
  unfold countN
  rw [hfilt, mobius_coprime_filter]
  refine Finset.sum_congr rfl fun g hg => ?_
  simp only [Finset.mem_Icc] at hg
  congr 2
  unfold latM
  congr 1
  ext uv
  simp only [Finset.mem_filter]
  have hg_pos : 0 < g := by omega
  have hgg_pos : 0 < g * g := by positivity
  constructor <;> rintro ⟨hmem, h1, h2⟩ <;> refine ⟨hmem, ?_, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hg_pos).mpr (by linarith)
  · exact (Nat.le_div_iff_mul_le hgg_pos).mpr (by nlinarith)
  · have := (Nat.div_lt_iff_lt_mul hg_pos).mp h1; linarith
  · have := (Nat.le_div_iff_mul_le hgg_pos).mp h2; nlinarith

lemma mobius_sum_one (q : ℕ) (hq : 1 ≤ q) :
    ∑ g ∈ Finset.Icc 1 q, mu g * ((q / g : ℕ) : ℤ) = 1 := by
  have h1 : (1 : ℤ) = ∑ n ∈ Finset.Icc 1 q, ∑ g ∈ n.divisors, mu g := by
    rw [Finset.sum_congr rfl fun n hn => sum_mu_divisors n (Finset.mem_Icc.mp hn).1]
    simp [hq]
  rw [h1]
  have h2 : ∑ n ∈ Finset.Icc 1 q, ∑ g ∈ n.divisors, mu g =
      ∑ g ∈ Finset.Icc 1 q, ∑ n ∈ Finset.Icc 1 q, if g ∣ n then mu g else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Icc] at hn
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext g
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hn.2⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [h2]
  refine Finset.sum_congr rfl fun g hg => ?_
  simp only [Finset.mem_Icc] at hg
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : ((Finset.Icc 1 q).filter (fun n => g ∣ n)).card = (Finset.Icc 1 (q / g)).card := by
    refine Finset.card_bij (fun n _ => n / g) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) (by omega), Nat.div_le_div_right hn.1.2⟩
    · intro n1 h1 n2 h2 heq
      simp only [Finset.mem_filter] at h1 h2
      rw [← Nat.mul_div_cancel' h1.2, ← Nat.mul_div_cancel' h2.2, heq]
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨g * k, ?_, Nat.mul_div_cancel_left k (by omega)⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith, (Nat.mul_le_mul_left g hk.2).trans (Nat.mul_div_le q g)⟩,
        dvd_mul_right g k⟩
  rw [hcard, Nat.card_Icc]
  congr 1

lemma mobius_sum_sq (q : ℕ) (hq : 1 ≤ q) :
    ∑ g ∈ Finset.Icc 1 q, mu g * ((q / g : ℕ) : ℤ) ^ 2 = 2 * (totSum q : ℤ) - 1 := by
  have hT := T_eq_mobius q hq
  have h1 := mobius_sum_one q hq
  have h2A : ∀ m : ℕ, 2 * (triA m : ℤ) = ((m : ℤ) ^ 2 + (m : ℤ)) := by
    intro m
    unfold triA
    have heven : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
    have hnat : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' heven
    have hint : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
      exact_mod_cast hnat
    linarith
  have hsum : 2 * (totSum q : ℤ) =
      ∑ g ∈ Finset.Icc 1 q, mu g * (((q / g : ℕ) : ℤ) ^ 2 + ((q / g : ℕ) : ℤ)) := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← mul_assoc, mul_comm (2 : ℤ) (mu g), mul_assoc, h2A (q / g)]
  have hsplit : ∑ g ∈ Finset.Icc 1 q, mu g * (((q / g : ℕ) : ℤ) ^ 2 + ((q / g : ℕ) : ℤ)) =
      (∑ g ∈ Finset.Icc 1 q, mu g * ((q / g : ℕ) : ℤ) ^ 2) +
      (∑ g ∈ Finset.Icc 1 q, mu g * ((q / g : ℕ) : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => by ring
  rw [hsplit, h1] at hsum
  linarith

lemma sum_inv_sq_tail (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (a : ℝ) - 1 / (b : ℝ) := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
    intro k hk
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    rw [hk1]
    have hkp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hkm : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    rw [div_sub_div _ _ hkm.ne' hkp.ne']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h1 : ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (k : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Icc (a + 1) b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
    Finset.sum_le_sum fun k hk => hstep k (by have := (Finset.mem_Icc.mp hk).1; omega)
  refine h1.trans_eq ?_
  clear h1 hstep
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

lemma hasSum_mu_div_sq :
    HasSum (fun g : ℕ => (mu g : ℝ) / (g : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  have hzeta : HasSum (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    simpa [one_div] using hasSum_zeta_two
  have hnorm_le : ∀ g : ℕ, ‖(mu g : ℝ) / (g : ℝ) ^ 2‖ ≤ (1 : ℝ) / (g : ℝ) ^ 2 := by
    intro g
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    have hg_abs : |(g : ℝ)| = (g : ℝ) := abs_of_nonneg (Nat.cast_nonneg g)
    rw [hg_abs]
    exact div_le_div_of_nonneg_right (abs_mu_le_one g) (by positivity)
  have hsumm_norm : Summable (fun g : ℕ => ‖(mu g : ℝ) / (g : ℝ) ^ 2‖) :=
    hzeta.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le
  have hsumm : Summable (fun g : ℕ => (mu g : ℝ) / (g : ℝ) ^ 2) := hsumm_norm.of_norm
  set S : ℝ := ∑' g : ℕ, (mu g : ℝ) / (g : ℝ) ^ 2
  have hS : HasSum (fun g : ℕ => (mu g : ℝ) / (g : ℝ) ^ 2) S := hsumm.hasSum
  have hten_S : Filter.Tendsto (fun N : ℕ => ∑ g ∈ Finset.Icc 1 N, (mu g : ℝ) / (g : ℝ) ^ 2)
      Filter.atTop (nhds S) := by
    have h0 := hS.tendsto_sum_nat
    have heq : ∀ N : ℕ, ∑ g ∈ Finset.range (N + 1), (mu g : ℝ) / (g : ℝ) ^ 2 =
        ∑ g ∈ Finset.Icc 1 N, (mu g : ℝ) / (g : ℝ) ^ 2 := by
      intro N
      rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp)]
      simp
    have hshift : Filter.Tendsto (fun N : ℕ => ∑ g ∈ Finset.range (N + 1), (mu g : ℝ) / (g : ℝ) ^ 2)
        Filter.atTop (nhds S) := h0.comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [heq] using hshift
  have hten_Z : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2)
      Filter.atTop (nhds (Real.pi ^ 2 / 6)) := by
    have h0 := hzeta.tendsto_sum_nat
    have heq : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (k : ℝ) ^ 2 =
        ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
      intro N
      rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp)]
      simp
    have hshift : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (k : ℝ) ^ 2)
        Filter.atTop (nhds (Real.pi ^ 2 / 6)) := h0.comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [heq] using hshift
  have hten_prod := hten_S.mul hten_Z
  -- Show (∑_{g=1}^N mu g / g^2) * (∑_{k=1}^N 1/k^2) -> 1
  have hten_one : Filter.Tendsto
      (fun N : ℕ => (∑ g ∈ Finset.Icc 1 N, (mu g : ℝ) / (g : ℝ) ^ 2) *
        (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2))
      Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (8 / ε)
    refine ⟨(M + 1) * (M + 1), fun N hN => ?_⟩
    have hN1 : 1 ≤ N := by nlinarith
    have hprod_eq : (∑ g ∈ Finset.Icc 1 N, (mu g : ℝ) / (g : ℝ) ^ 2) *
        (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) =
        ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (mu p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; ring
    have hlow : ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N),
        (mu p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 = 1 := by
      have hgroup : ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N),
          (mu p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 =
          ∑ n ∈ Finset.Icc 1 N, ∑ g ∈ n.divisors, (mu g : ℝ) / (n : ℝ) ^ 2 := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
          exact ⟨⟨by nlinarith, hp.2⟩, dvd_mul_right p.1 p.2, by nlinarith⟩
        · intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1 hp2
          have h1 : p1.1 * p1.2 = p2.1 * p2.2 := congrArg Sigma.fst heq
          have h2 : p1.1 = p2.1 := by
            have := Sigma.mk.inj_iff.mp heq
            exact eq_of_heq this.2
          ext
          · exact h2
          · rw [h2] at h1
            exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p2.1) h1
        · intro ⟨n, g⟩ hng
          simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hng
          refine ⟨(g, n / g), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            have hmul : g * (n / g) = n := Nat.mul_div_cancel' hng.2.1
            have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hng.2.1 (by omega)
            have hk_pos : 0 < n / g := Nat.div_pos (Nat.le_of_dvd (by omega) hng.2.1) hg_pos
            exact ⟨⟨⟨hg_pos, (Nat.le_of_dvd (by omega) hng.2.1).trans hng.1.2⟩,
              ⟨hk_pos, (Nat.div_le_self n g).trans hng.1.2⟩⟩, hmul.le.trans hng.1.2⟩
          · ext
            · exact Nat.mul_div_cancel' hng.2.1
            · rfl
        · intro p _
          rfl
      rw [hgroup]
      have hstep : ∀ n ∈ Finset.Icc 1 N,
          ∑ g ∈ n.divisors, (mu g : ℝ) / (n : ℝ) ^ 2 = if n = 1 then 1 else 0 := by
        intro n hn
        rw [← Finset.sum_div]
        have hsum : ∑ g ∈ n.divisors, (mu g : ℝ) = ((∑ g ∈ n.divisors, mu g : ℤ) : ℝ) := by
          push_cast; rfl
        rw [hsum, sum_mu_divisors n (Finset.mem_Icc.mp hn).1]
        split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl hstep]
      simp [hN1]
    rw [Real.dist_eq, hprod_eq, ← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ × ℕ => p.1 * p.2 ≤ N),
      hlow, add_sub_cancel_left]
    have htri : |∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => ¬ p.1 * p.2 ≤ N),
        (mu p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2| ≤
        ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => ¬ p.1 * p.2 ≤ N),
          (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      have hden_abs : |((p.1 * p.2 : ℕ) : ℝ) ^ 2| = ((p.1 * p.2 : ℕ) : ℝ) ^ 2 :=
        abs_of_nonneg (sq_nonneg _)
      rw [abs_div, hden_abs]
      have hcast : ((p.1 * p.2 : ℕ) : ℝ) ^ 2 = (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 := by push_cast; ring
      rw [hcast]
      exact div_le_div_of_nonneg_right (abs_mu_le_one p.1) (by positivity)
    set s : ℕ := M + 1
    have hs1 : 1 ≤ s := by omega
    have hsN : s ≤ N := by nlinarith
    have hsub : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => ¬ p.1 * p.2 ≤ N) ⊆
        (Finset.Icc (s + 1) N ×ˢ Finset.Icc 1 N) ∪ (Finset.Icc 1 N ×ˢ Finset.Icc (s + 1) N) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union] at hp ⊢
      by_cases h1 : p.1 ≤ s
      · right
        have h2 : s < p.2 := by nlinarith
        exact ⟨hp.1.1, ⟨by omega, hp.1.2.2⟩⟩
      · left
        exact ⟨⟨by omega, hp.1.1.2⟩, hp.1.2⟩
    have hsum_all : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
      rw [show Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      have htail := sum_inv_sq_tail 1 N le_rfl hN1
      have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
      have h1' : (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
      have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      rw [h1]
      rw [h1'] at htail
      linarith
    have htail_s : ∑ k ∈ Finset.Icc (s + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (s : ℝ) := by
      have ht := sum_inv_sq_tail s N hs1 hsN
      have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
    have hbound : ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => ¬ p.1 * p.2 ≤ N),
        (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) ≤ 4 / (s : ℝ) := by
      let f2 : ℕ × ℕ → ℝ := fun p => (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
      have hunion_le : ∑ p ∈ (Finset.Icc (s + 1) N ×ˢ Finset.Icc 1 N) ∪
          (Finset.Icc 1 N ×ˢ Finset.Icc (s + 1) N), f2 p ≤
          (∑ p ∈ Finset.Icc (s + 1) N ×ˢ Finset.Icc 1 N, f2 p) +
          (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc (s + 1) N, f2 p) := by
        have h := Finset.sum_union_inter (s₁ := Finset.Icc (s + 1) N ×ˢ Finset.Icc 1 N)
          (s₂ := Finset.Icc 1 N ×ˢ Finset.Icc (s + 1) N) (f := f2)
        have hnn : 0 ≤ ∑ p ∈ (Finset.Icc (s + 1) N ×ˢ Finset.Icc 1 N) ∩
            (Finset.Icc 1 N ×ˢ Finset.Icc (s + 1) N), f2 p :=
          Finset.sum_nonneg fun _ _ => by dsimp [f2]; positivity
        linarith
      refine hunion_le.trans ?_
      have hfac : ∀ A B : Finset ℕ, ∑ p ∈ A ×ˢ B, f2 p =
          (∑ g ∈ A, (1 : ℝ) / (g : ℝ) ^ 2) * (∑ k ∈ B, (1 : ℝ) / (k : ℝ) ^ 2) := by
        intro A B
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ => by dsimp [f2]; ring
      rw [hfac, hfac]
      have hnn1 : 0 ≤ ∑ g ∈ Finset.Icc (s + 1) N, (1 : ℝ) / (g : ℝ) ^ 2 :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hnn2 : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hmul1 : (∑ g ∈ Finset.Icc (s + 1) N, (1 : ℝ) / (g : ℝ) ^ 2) *
          (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) ≤ (1 / (s : ℝ)) * 2 :=
        mul_le_mul htail_s hsum_all hnn2 (by positivity)
      have hmul2 : (∑ g ∈ Finset.Icc 1 N, (1 : ℝ) / (g : ℝ) ^ 2) *
          (∑ k ∈ Finset.Icc (s + 1) N, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 * (1 / (s : ℝ)) :=
        mul_le_mul hsum_all htail_s hnn1 (by positivity)
      have h4s : (1 / (s : ℝ)) * 2 + 2 * (1 / (s : ℝ)) = 4 / (s : ℝ) := by ring
      linarith
    have hlt_eps : 4 / (s : ℝ) < ε := by
      have hspos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
      have hMs : (M : ℝ) < s := by exact_mod_cast (by omega : M < s)
      have h1 : 8 / ε < s := hM.trans hMs
      have h2 : 8 < (s : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      rw [div_lt_iff₀ hspos]
      linarith
    exact (htri.trans hbound).trans_lt hlt_eps
  have heq_one : S * (Real.pi ^ 2 / 6) = 1 := tendsto_nhds_unique hten_prod hten_one
  have hpi_ne : Real.pi ^ 2 ≠ 0 := by positivity
  have hS_eq : S = 6 / Real.pi ^ 2 := by
    field_simp at heq_one ⊢
    linarith
  rwa [hS_eq] at hS

lemma S_mu_approx (q : ℕ) (hq : 1 ≤ q) :
    |(∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) / (g : ℝ) ^ 2) - 6 / Real.pi ^ 2| ≤ 1 / (q : ℝ) := by
  have hS := hasSum_mu_div_sq
  have hten : Filter.Tendsto
      (fun N : ℕ => |(∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) / (g : ℝ) ^ 2) -
        ∑ g ∈ Finset.Icc 1 N, (mu g : ℝ) / (g : ℝ) ^ 2|)
      Filter.atTop (nhds |(∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) / (g : ℝ) ^ 2) - 6 / Real.pi ^ 2|) := by
    have h0 : Filter.Tendsto (fun N : ℕ => ∑ g ∈ Finset.range (N + 1), (mu g : ℝ) / (g : ℝ) ^ 2)
        Filter.atTop (nhds (6 / Real.pi ^ 2)) := hS.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have heq : ∀ N : ℕ, ∑ g ∈ Finset.range (N + 1), (mu g : ℝ) / (g : ℝ) ^ 2 =
        ∑ g ∈ Finset.Icc 1 N, (mu g : ℝ) / (g : ℝ) ^ 2 := by
      intro N
      rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp)]
      simp
    simp only [heq] at h0
    exact (tendsto_const_nhds.sub h0).abs
  refine le_of_tendsto hten ?_
  filter_upwards [Filter.eventually_ge_atTop q] with N hNq
  have hsplit : ∑ g ∈ Finset.Icc 1 N, (mu g : ℝ) / (g : ℝ) ^ 2 =
      (∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) / (g : ℝ) ^ 2) +
      (∑ g ∈ Finset.Icc (q + 1) N, (mu g : ℝ) / (g : ℝ) ^ 2) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [Finset.mem_Icc] at h1 h2; omega)]
    congr 1
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [hsplit, sub_add_cancel_left, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∑ g ∈ Finset.Icc (q + 1) N, |(mu g : ℝ) / (g : ℝ) ^ 2| ≤
      ∑ g ∈ Finset.Icc (q + 1) N, (1 : ℝ) / (g : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun g _ => ?_
    have hden_abs : |(g : ℝ) ^ 2| = (g : ℝ) ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [abs_div, hden_abs]
    exact div_le_div_of_nonneg_right (abs_mu_le_one g) (by positivity)
  have htail := sum_inv_sq_tail q N hq hNq
  have hnn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  linarith

-- === Section 3: Symmetry identity for latM and elementary harmonic/log bounds ===

lemma sum_Icc_nat (a b : ℕ) (hab : a ≤ b) :
    2 * ∑ u ∈ Finset.Icc a b, u = (b + 1 - a) * (a + b) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp; ring
  | succ k hk ih =>
    rw [show Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), mul_add, ih]
    have h1 : k + 1 + 1 - a = (k + 1 - a) + 1 := by omega
    rw [h1]
    have h2 : a + (k + 1 - a) = k + 1 := by omega
    zify [hk] at h2 ⊢
    linarith [show ((k + 1 - a : ℕ) : ℤ) = (k : ℤ) + 1 - (a : ℤ) by omega]

lemma four_mul_sub_le_sq {m u : ℕ} (hu : u ≤ m) : 4 * (u * (m - u)) ≤ m * m := by
  rcases le_or_gt (2 * u) m with h | h
  · have h1 : (m - 2 * u) * (m - 2 * u) + 4 * (u * (m - u)) = m * m := by
      zify [h, hu]; ring
    omega
  · have h1 : (2 * u - m) * (2 * u - m) + 4 * (u * (m - u)) = m * m := by
      zify [show m ≤ 2 * u by omega, hu]; ring
    omega

set_option maxHeartbeats 600000 in
lemma latM_sym_eq {m Y : ℕ} (hm : 1 ≤ m) (hL1 : 1 ≤ Y / m)
    (hLmK : Y / m ≤ m - Nat.sqrt Y) (hKm : Nat.sqrt Y ≤ m) (hm2K : m ≤ 2 * Nat.sqrt Y) :
    (2 : ℤ) * (latM m Y : ℤ) =
      (m : ℤ) - (m : ℤ) ^ 2 + 4 * (m : ℤ) * ((Y / m : ℕ) : ℤ) - 2 * ((Nat.sqrt Y : ℕ) : ℤ) ^ 2 +
      4 * ∑ u ∈ Finset.Icc (Y / m + 1) (Nat.sqrt Y), ((Y / u : ℕ) : ℤ) := by
  set K : ℕ := Nat.sqrt Y
  set L : ℕ := Y / m
  have hKK : K * K ≤ Y := Nat.sqrt_le Y
  have hYlt : Y < (K + 1) * (K + 1) := Nat.lt_succ_sqrt Y
  have hLK : L ≤ K := by omega
  let S := (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter fun uv => m < uv.1 + uv.2 ∧ uv.1 * uv.2 ≤ Y
  let S0 := S.filter fun uv => uv.1 ≤ K ∧ uv.2 ≤ K
  let S1 := S.filter fun uv => uv.1 ≤ K ∧ K < uv.2
  let S2 := S.filter fun uv => K < uv.1 ∧ uv.2 ≤ K
  have hpart : S = S0 ∪ (S1 ∪ S2) := by
    ext uv
    simp only [Finset.mem_union, S0, S1, S2, Finset.mem_filter]
    constructor
    · intro huv
      by_cases h1 : uv.1 ≤ K
      · by_cases h2 : uv.2 ≤ K
        · left; exact ⟨huv, h1, h2⟩
        · right; left; exact ⟨huv, h1, by omega⟩
      · by_cases h2 : uv.2 ≤ K
        · right; right; exact ⟨huv, by omega, h2⟩
        · exfalso
          simp only [S, Finset.mem_filter] at huv
          have hge1 : K + 1 ≤ uv.1 := by omega
          have hge2 : K + 1 ≤ uv.2 := by omega
          have hmul : (K + 1) * (K + 1) ≤ uv.1 * uv.2 := Nat.mul_le_mul hge1 hge2
          omega
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro uv h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
  have hd0 : Disjoint S0 (S1 ∪ S2) := by
    rw [Finset.disjoint_left]; intro uv h0 h12
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h0 h12
    rcases h12 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  have hS12 : S1.card = S2.card := by
    refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
    · intro uv huv
      simp only [S1, S2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at huv ⊢
      exact ⟨⟨⟨huv.1.1.2, huv.1.1.1⟩, by omega, by linarith⟩, huv.2.2, huv.2.1⟩
    · intro p1 _ p2 _ heq
      ext
      · exact congrArg Prod.snd heq
      · exact congrArg Prod.fst heq
    · intro uv huv
      refine ⟨(uv.2, uv.1), ?_, rfl⟩
      simp only [S1, S2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at huv ⊢
      exact ⟨⟨⟨huv.1.1.2, huv.1.1.1⟩, by omega, by linarith⟩, huv.2.2, huv.2.1⟩
  have hcard_S : latM m Y = S0.card + 2 * S1.card := by
    change S.card = _
    rw [hpart, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12, ← hS12]
    omega
  -- Compute 2 * S0.card = (2 * K - m) * (2 * K - m + 1)
  have hS0 : 2 * S0.card = (2 * K - m) * (2 * K - m + 1) := by
    have hS0_eq : S0 = (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun uv => m < uv.1 + uv.2) := by
      ext uv
      simp only [S0, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hsum, _⟩, huK, hvK⟩
        exact ⟨⟨⟨hu1, huK⟩, ⟨hv1, hvK⟩⟩, hsum⟩
      · rintro ⟨⟨⟨hu1, huK⟩, ⟨hv1, hvK⟩⟩, hsum⟩
        exact ⟨⟨⟨⟨hu1, huK.trans hKm⟩, ⟨hv1, hvK.trans hKm⟩⟩, hsum,
          (Nat.mul_le_mul huK hvK).trans hKK⟩, huK, hvK⟩
    rw [hS0_eq, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    have hfib : ∀ u ∈ Finset.Icc 1 K,
        (∑ v ∈ Finset.Icc 1 K, if m < u + v then 1 else 0) = if m - K < u then u + K - m else 0 := by
      intro u hu
      simp only [Finset.mem_Icc] at hu
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      split_ifs with h
      · have heq : (Finset.Icc 1 K).filter (fun v => m < u + v) = Finset.Icc (m + 1 - u) K := by
          ext v; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [heq, Nat.card_Icc]; omega
      · have hemp : (Finset.Icc 1 K).filter (fun v => m < u + v) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.card_empty]
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_filter]
    have hdom : (Finset.Icc 1 K).filter (fun u => m - K < u) = Finset.Icc (m + 1 - K) K := by
      ext u; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hdom]
    have hbij : ∑ u ∈ Finset.Icc (m + 1 - K) K, (u + K - m) = ∑ j ∈ Finset.Icc 1 (2 * K - m), j := by
      refine Finset.sum_bij (fun u _ => u + K - m) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
      · intro u1 h1 u2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        refine ⟨j + m - K, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    by_cases h0 : 2 * K - m = 0
    · simp [h0]
    · have hsum := sum_Icc_nat 1 (2 * K - m) (by omega)
      rw [hsum]
      have : 2 * K - m + 1 - 1 = 2 * K - m := by omega
      rw [this]
      ring
  -- Compute S1.card by fiber sum over u ∈ Icc 1 K split at L and m - K
  have hS1_fib : S1.card =
      (∑ u ∈ Finset.Icc 1 L, u) +
      (∑ u ∈ Finset.Icc (L + 1) (m - K), (Y / u + u - m)) +
      (∑ u ∈ Finset.Icc (m - K + 1) K, (Y / u - K)) := by
    have hS1_eq : S1 = (Finset.Icc 1 K ×ˢ Finset.Icc (K + 1) m).filter
        (fun uv => m < uv.1 + uv.2 ∧ uv.1 * uv.2 ≤ Y) := by
      ext uv
      simp only [S1, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨⟨hu1, _⟩, ⟨_, hvm⟩⟩, hsum, hmul⟩, huK, hKv⟩
        exact ⟨⟨⟨hu1, huK⟩, ⟨by omega, hvm⟩⟩, hsum, hmul⟩
      · rintro ⟨⟨⟨hu1, huK⟩, ⟨hKv, hvm⟩⟩, hsum, hmul⟩
        exact ⟨⟨⟨⟨hu1, huK.trans hKm⟩, ⟨by omega, hvm⟩⟩, hsum, hmul⟩, huK, by omega⟩
    rw [hS1_eq, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    have hsplit1 : Finset.Icc 1 K = Finset.Icc 1 (m - K) ∪ Finset.Icc (m - K + 1) K := by
      ext u; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj1 : Disjoint (Finset.Icc 1 (m - K)) (Finset.Icc (m - K + 1) K) :=
      Finset.disjoint_left.mpr fun u h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    have hsplit2 : Finset.Icc 1 (m - K) = Finset.Icc 1 L ∪ Finset.Icc (L + 1) (m - K) := by
      ext u; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj2 : Disjoint (Finset.Icc 1 L) (Finset.Icc (L + 1) (m - K)) :=
      Finset.disjoint_left.mpr fun u h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun u hu => ?_
        simp only [Finset.mem_Icc] at hu
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        have heq : (Finset.Icc (K + 1) m).filter (fun v => m < u + v ∧ u * v ≤ Y) =
            Finset.Icc (m + 1 - u) m := by
          ext v; simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨_, hvm⟩, hsum, _⟩; omega
          · rintro ⟨hlo, hvm⟩
            have huv : u * v ≤ Y := by
              have h1 : u * m ≤ Y := (Nat.mul_le_mul_right m hu.2).trans (Nat.div_mul_le_self Y m)
              exact (Nat.mul_le_mul_left u hvm).trans h1
            exact ⟨⟨by omega, hvm⟩, by omega, huv⟩
        rw [heq, Nat.card_Icc]; omega
      · refine Finset.sum_congr rfl fun u hu => ?_
        simp only [Finset.mem_Icc] at hu
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        have hu_pos : 0 < u := by omega
        have hYdiv_lt : Y / u < m := by
          by_contra hge
          push Not at hge
          have h1 : m * u ≤ Y := (Nat.mul_le_mul_right u hge).trans (Nat.div_mul_le_self Y u)
          have h2 : u ≤ Y / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          omega
        have hmu_le : m - u ≤ Y / u := by
          refine (Nat.le_div_iff_mul_le hu_pos).mpr ?_
          have h4 := four_mul_sub_le_sq (show u ≤ m by omega)
          have hm2 : m * m ≤ 4 * Y := by nlinarith
          have hcomm : (m - u) * u = u * (m - u) := Nat.mul_comm _ _
          omega
        have heq : (Finset.Icc (K + 1) m).filter (fun v => m < u + v ∧ u * v ≤ Y) =
            Finset.Icc (m + 1 - u) (Y / u) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨_, hsum, hmul⟩
            exact ⟨by omega, (Nat.le_div_iff_mul_le hu_pos).mpr (by linarith)⟩
          · rintro ⟨hlo, hhi⟩
            exact ⟨⟨by omega, by omega⟩, by omega, by
              have := (Nat.le_div_iff_mul_le hu_pos).mp hhi; linarith⟩
        rw [heq, Nat.card_Icc]; omega
    · refine Finset.sum_congr rfl fun u hu => ?_
      simp only [Finset.mem_Icc] at hu
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      have hu_pos : 0 < u := by omega
      have hYdiv_lt : Y / u < m := by
        by_contra hge
        push Not at hge
        have h1 : m * u ≤ Y := (Nat.mul_le_mul_right u hge).trans (Nat.div_mul_le_self Y u)
        have h2 : u ≤ Y / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        omega
      have hK_le : K ≤ Y / u := (Nat.le_div_iff_mul_le hu_pos).mpr
        ((Nat.mul_le_mul_left K hu.2).trans hKK)
      have heq : (Finset.Icc (K + 1) m).filter (fun v => m < u + v ∧ u * v ≤ Y) =
          Finset.Icc (K + 1) (Y / u) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hKv, _⟩, _, hmul⟩
          exact ⟨hKv, (Nat.le_div_iff_mul_le hu_pos).mpr (by linarith)⟩
        · rintro ⟨hKv, hhi⟩
          exact ⟨⟨hKv, by omega⟩, by omega, by
            have := (Nat.le_div_iff_mul_le hu_pos).mp hhi; linarith⟩
      rw [heq, Nat.card_Icc]; omega
  -- Cast S1.card and S0.card to ℤ and simplify the polynomial part
  have hS1_Z : (S1.card : ℤ) =
      (∑ u ∈ Finset.Icc 1 (m - K), (u : ℤ)) -
      (m : ℤ) * ((m - K - L : ℕ) : ℤ) -
      (K : ℤ) * ((2 * K - m : ℕ) : ℤ) +
      ∑ u ∈ Finset.Icc (L + 1) K, ((Y / u : ℕ) : ℤ) := by
    have hsplit_Y : ∑ u ∈ Finset.Icc (L + 1) K, ((Y / u : ℕ) : ℤ) =
        (∑ u ∈ Finset.Icc (L + 1) (m - K), ((Y / u : ℕ) : ℤ)) +
        (∑ u ∈ Finset.Icc (m - K + 1) K, ((Y / u : ℕ) : ℤ)) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun u h1 h2 => by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
      congr 1; ext u; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hsplit_u : ∑ u ∈ Finset.Icc 1 (m - K), (u : ℤ) =
        (∑ u ∈ Finset.Icc 1 L, (u : ℤ)) + (∑ u ∈ Finset.Icc (L + 1) (m - K), (u : ℤ)) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun u h1 h2 => by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
      congr 1; ext u; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hmid : (∑ u ∈ Finset.Icc (L + 1) (m - K), ((Y / u + u - m : ℕ) : ℤ)) =
        (∑ u ∈ Finset.Icc (L + 1) (m - K), ((Y / u : ℕ) : ℤ)) +
        (∑ u ∈ Finset.Icc (L + 1) (m - K), (u : ℤ)) -
        (m : ℤ) * ((m - K - L : ℕ) : ℤ) := by
      have hterm : ∀ u ∈ Finset.Icc (L + 1) (m - K),
          ((Y / u + u - m : ℕ) : ℤ) = ((Y / u : ℕ) : ℤ) + (u : ℤ) - (m : ℤ) := by
        intro u hu
        simp only [Finset.mem_Icc] at hu
        have hmu : m ≤ Y / u + u := by
          have hu_pos : 0 < u := by omega
          have h4 := four_mul_sub_le_sq (show u ≤ m by omega)
          have hm2 : m * m ≤ 4 * Y := by nlinarith
          have hcomm : (m - u) * u = u * (m - u) := Nat.mul_comm _ _
          have hle : m - u ≤ Y / u := (Nat.le_div_iff_mul_le hu_pos).mpr (by omega)
          omega
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      have hc : (m - K + 1 - (L + 1) : ℕ) = m - K - L := by omega
      rw [hc]; ring
    have hhi : (∑ u ∈ Finset.Icc (m - K + 1) K, ((Y / u - K : ℕ) : ℤ)) =
        (∑ u ∈ Finset.Icc (m - K + 1) K, ((Y / u : ℕ) : ℤ)) -
        (K : ℤ) * ((2 * K - m : ℕ) : ℤ) := by
      have hterm : ∀ u ∈ Finset.Icc (m - K + 1) K,
          ((Y / u - K : ℕ) : ℤ) = ((Y / u : ℕ) : ℤ) - (K : ℤ) := by
        intro u hu
        simp only [Finset.mem_Icc] at hu
        have hK_le : K ≤ Y / u := (Nat.le_div_iff_mul_le (by omega)).mpr
          ((Nat.mul_le_mul_left K hu.2).trans hKK)
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Nat.card_Icc]
      have hc : (K + 1 - (m - K + 1) : ℕ) = 2 * K - m := by omega
      rw [hc]; ring
    rw [hS1_fib, Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum,
      hmid, hhi, hsplit_Y, hsplit_u]
    ring
  have hsum_mK : (2 : ℤ) * ∑ u ∈ Finset.Icc 1 (m - K), (u : ℤ) =
      ((m - K : ℕ) : ℤ) * (((m - K : ℕ) : ℤ) + 1) := by
    have hnat := sum_Icc_nat 1 (m - K) (by omega)
    have hsimp : m - K + 1 - 1 = m - K := by omega
    rw [hsimp] at hnat
    have hcast : (2 : ℤ) * ((∑ u ∈ Finset.Icc 1 (m - K), u : ℕ) : ℤ) =
        (((m - K) * (1 + (m - K)) : ℕ) : ℤ) := by exact_mod_cast hnat
    rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
    linarith
  have hS0_Z : (2 : ℤ) * (S0.card : ℤ) =
      ((2 * K - m : ℕ) : ℤ) * (((2 * K - m : ℕ) : ℤ) + 1) := by
    exact_mod_cast hS0
  have hcast1 : ((m - K : ℕ) : ℤ) = (m : ℤ) - (K : ℤ) := by omega
  have hcast2 : ((m - K - L : ℕ) : ℤ) = (m : ℤ) - (K : ℤ) - (L : ℤ) := by omega
  have hcast3 : ((2 * K - m : ℕ) : ℤ) = 2 * (K : ℤ) - (m : ℤ) := by omega
  have hcard_Z : (2 : ℤ) * (latM m Y : ℤ) = (2 : ℤ) * (S0.card : ℤ) + 4 * (S1.card : ℤ) := by
    exact_mod_cast (by omega : 2 * latM m Y = 2 * S0.card + 4 * S1.card)
  rw [hcard_Z, hS0_Z, hS1_Z]
  rw [hcast1] at hsum_mK
  rw [hcast2, hcast3]
  linarith

lemma harmonic_sum_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ Real.log (n : ℝ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      push_cast
      have h1 : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp; ring
      linarith
    linarith

lemma log_ratio_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun s => Real.log (1 + s) - Real.log (1 - s) - 2 * s
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro s hs
      have hs1 : (1 + s) ≠ 0 := by linarith [hs.1, hs.2]
      have hs2 : (1 - s) ≠ 0 := by linarith [hs.1, hs.2]
      exact (((continuousAt_const.add continuousAt_id).log hs1).sub
        ((continuousAt_const.sub continuousAt_id).log hs2)).sub
        (continuousAt_const.mul continuousAt_id) |>.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs1 : (1 + s) ≠ 0 := by linarith [hs.1, hs.2]
      have hs2 : (1 - s) ≠ 0 := by linarith [hs.1, hs.2]
      exact (((differentiableAt_const 1 |>.add differentiableAt_id).log hs1).sub
        ((differentiableAt_const 1 |>.sub differentiableAt_id).log hs2)).sub
        (differentiableAt_const 2 |>.mul differentiableAt_id) |>.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have h1 : 0 < 1 + s := by linarith [hs.1, hs.2]
      have h2 : 0 < 1 - s := by linarith [hs.1, hs.2]
      have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s := by
        simpa using ((hasDerivAt_id s).const_add 1).log h1.ne'
      have hd2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - s)) s := by
        simpa using ((hasDerivAt_id s).const_sub 1).log h2.ne'
      have hd3 : HasDerivAt (fun x => 2 * x) 2 s := by
        simpa using (hasDerivAt_id s).const_mul 2
      have hdg : HasDerivAt g (1 / (1 + s) - -1 / (1 - s) - 2) s := (hd1.sub hd2).sub hd3
      rw [hdg.deriv]
      have hcalc : 1 / (1 + s) - -1 / (1 - s) - 2 = 2 * s ^ 2 / ((1 + s) * (1 - s)) := by
        field_simp; ring
      rw [hcalc]
      positivity
  have hge := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hge
  rw [Real.log_div (by linarith) (by linarith)]
  dsimp [g] at hge
  linarith

lemma log_ratio_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t / (1 - t ^ 2) := by
  let g : ℝ → ℝ := fun s => 2 * s / (1 - s ^ 2) - (Real.log (1 + s) - Real.log (1 - s))
  have hderiv : ∀ s ∈ interior (Set.Icc 0 t),
      HasDerivAt g ((2 * (1 - s ^ 2) - 2 * s * (-2 * s)) / (1 - s ^ 2) ^ 2 -
        (1 / (1 + s) - -1 / (1 - s))) s := by
    intro s hs
    rw [interior_Icc] at hs
    have h1 : 0 < 1 + s := by linarith [hs.1, hs.2]
    have h2 : 0 < 1 - s := by linarith [hs.1, hs.2]
    have h3 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hd_rat : HasDerivAt (fun x => 2 * x / (1 - x ^ 2))
        ((2 * (1 - s ^ 2) - 2 * s * (-2 * s)) / (1 - s ^ 2) ^ 2) s := by
      have hnum : HasDerivAt (fun x => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      have hden : HasDerivAt (fun x => 1 - x ^ 2) (-2 * s) s := by
        have := ((hasDerivAt_pow 2 s).const_sub 1)
        simpa [pow_one] using this
      exact hnum.div hden h3.ne'
    have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s := by
      simpa using ((hasDerivAt_id s).const_add 1).log h1.ne'
    have hd2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - s)) s := by
      simpa using ((hasDerivAt_id s).const_sub 1).log h2.ne'
    exact hd_rat.sub (hd1.sub hd2)
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro s hs
      have hs1 : (1 + s) ≠ 0 := by linarith [hs.1, hs.2]
      have hs2 : (1 - s) ≠ 0 := by linarith [hs.1, hs.2]
      have hs3 : (1 - s ^ 2) ≠ 0 := by nlinarith [hs.1, hs.2]
      exact ((continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.sub (continuousAt_id.pow 2)) hs3).sub
        (((continuousAt_const.add continuousAt_id).log hs1).sub
          ((continuousAt_const.sub continuousAt_id).log hs2)) |>.continuousWithinAt
    · intro s hs
      exact (hderiv s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have h1 : 0 < 1 + s := by linarith [hs.1, hs.2]
      have h2 : 0 < 1 - s := by linarith [hs.1, hs.2]
      have h3 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      rw [(hderiv s (by rw [interior_Icc]; exact hs)).deriv]
      have hcalc : (2 * (1 - s ^ 2) - 2 * s * (-2 * s)) / (1 - s ^ 2) ^ 2 -
          (1 / (1 + s) - -1 / (1 - s)) = 4 * s ^ 2 / (1 - s ^ 2) ^ 2 := by
        have : 1 - s ^ 2 = (1 + s) * (1 - s) := by ring
        field_simp [this]; ring
      rw [hcalc]
      positivity
  have hge := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hge
  rw [Real.log_div (by linarith) (by linarith)]
  dsimp [g] at hge
  linarith

lemma harmonic_upper (L K : ℕ) (hL : 1 ≤ L) (hLK : L ≤ K) :
    ∑ u ∈ Finset.Icc (L + 1) K, (1 : ℝ) / (u : ℝ) ≤
      Real.log (((K : ℝ) + 1 / 2) / ((L : ℝ) + 1 / 2)) := by
  induction K, hLK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show Finset.Icc (L + 1) (k + 1) = insert (k + 1) (Finset.Icc (L + 1) k) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    set t : ℝ := 1 / (2 * ((k : ℝ) + 1))
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t < 1 := by
      dsimp [t]; rw [div_lt_one (by positivity)]; linarith
    have hstep := log_ratio_ge ht0 ht1
    have hrat : (1 + t) / (1 - t) = (((k + 1 : ℕ) : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2) := by
      have hne1 : 1 - t ≠ 0 := by linarith
      have hne2 : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
      have hne3 : 2 * ((k : ℝ) + 1) ≠ 0 := by positivity
      have hne4 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      dsimp [t] at hne1 ⊢
      push_cast
      rw [div_eq_div_iff hne1 hne2]
      field_simp
      ring
    have h2t : 2 * t = 1 / ((k + 1 : ℕ) : ℝ) := by
      dsimp [t]; push_cast; field_simp
    rw [hrat, h2t] at hstep
    have hLpos : (0 : ℝ) < (L : ℝ) + 1 / 2 := by positivity
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
    have hk1h : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 / 2 := by positivity
    have hlog_add : Real.log ((((k + 1 : ℕ) : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2)) +
        Real.log (((k : ℝ) + 1 / 2) / ((L : ℝ) + 1 / 2)) =
        Real.log ((((k + 1 : ℕ) : ℝ) + 1 / 2) / ((L : ℝ) + 1 / 2)) := by
      rw [← Real.log_mul (div_pos hk1h hkpos).ne' (div_pos hkpos hLpos).ne']
      congr 1; field_simp
    linarith

lemma harmonic_lower (L K : ℕ) (hL : 1 ≤ L) (hLK : L ≤ K) :
    Real.log ((K : ℝ) / (L : ℝ)) - 1 / (2 * (L : ℝ)) + 1 / (2 * (K : ℝ)) ≤
      ∑ u ∈ Finset.Icc (L + 1) K, (1 : ℝ) / (u : ℝ) := by
  induction K, hLK using Nat.le_induction with
  | base =>
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    simp [div_self hLpos.ne']
  | succ k hk ih =>
    rw [show Finset.Icc (L + 1) (k + 1) = insert (k + 1) (Finset.Icc (L + 1) k) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    set t : ℝ := 1 / (2 * (k : ℝ) + 1)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t < 1 := by
      dsimp [t]; rw [div_lt_one (by positivity)]; linarith
    have hstep := log_ratio_le ht0 ht1
    have hrat : (1 + t) / (1 - t) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
      dsimp [t]; push_cast; field_simp; ring
    have hrhs : 2 * t / (1 - t ^ 2) = 1 / (2 * (k : ℝ)) + 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
      have hne1 : 1 - t ^ 2 ≠ 0 := by nlinarith
      have hne2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      have hne3 : 2 * (k : ℝ) ≠ 0 := by positivity
      have hne4 : 2 * ((k : ℝ) + 1) ≠ 0 := by positivity
      dsimp [t] at hne1 ⊢
      push_cast
      rw [div_add_div _ _ hne3 hne4, div_eq_div_iff hne1 (mul_ne_zero hne3 hne4)]
      field_simp
      ring
    rw [hrat, hrhs] at hstep
    have hlog_add : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) + Real.log ((k : ℝ) / (L : ℝ)) =
        Real.log (((k + 1 : ℕ) : ℝ) / (L : ℝ)) := by
      rw [← Real.log_mul (div_pos hk1_pos hk_pos).ne' (div_pos hk_pos hL_pos).ne']
      congr 1; field_simp
    have hhalf : 1 / ((k + 1 : ℕ) : ℝ) - 1 / (2 * ((k + 1 : ℕ) : ℝ)) =
        1 / (2 * ((k + 1 : ℕ) : ℝ)) := by field_simp; ring
    linarith

lemma log_ge_one_sub_inv {u : ℝ} (hu : 0 < u) : 1 - 1 / u ≤ Real.log u := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at h
  have : u⁻¹ = 1 / u := inv_eq_one_div u
  linarith

lemma exp_119_bounds : (3287 / 1000 : ℝ) < Real.exp (119 / 100) ∧
    Real.exp (119 / 100) < (3288 / 1000 : ℝ) := by
  have hx : |(119 / 200 : ℝ)| ≤ 1 := by norm_num
  have hb := Real.exp_bound hx (n := 8) (by omega)
  have hsum : ∑ m ∈ Finset.range 8, (119 / 200 : ℝ) ^ m / (m.factorial : ℝ) =
      1 + 119 / 200 + (119 / 200) ^ 2 / 2 + (119 / 200) ^ 3 / 6 + (119 / 200) ^ 4 / 24 +
      (119 / 200) ^ 5 / 120 + (119 / 200) ^ 6 / 720 + (119 / 200) ^ 7 / 5040 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  have hlo_half : (181302 / 100000 : ℝ) < Real.exp (119 / 200) := by
    have := (abs_le.mp hb).1; norm_num at this; linarith
  have hhi_half : Real.exp (119 / 200) < (181310 / 100000 : ℝ) := by
    have := (abs_le.mp hb).2; norm_num at this; linarith
  have hsq : Real.exp (119 / 100) = Real.exp (119 / 200) * Real.exp (119 / 200) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hsq]
  constructor <;> nlinarith

lemma log_inv_alpha_bounds {α : ℝ} (ha1 : 303 / 1000 ≤ α) (ha2 : α ≤ 305 / 1000) :
    1187 / 1000 ≤ Real.log (1 / α) ∧ Real.log (1 / α) ≤ 1195 / 1000 ∧
    Real.log (1 / α) ≤ 119 / 100 + ((1 / α) / (3287 / 1000) - 1) := by
  have ha_pos : 0 < α := by linarith
  have ⟨he_lo, he_hi⟩ := exp_119_bounds
  have he_pos : 0 < Real.exp (119 / 100) := Real.exp_pos _
  have hsplit : Real.log (1 / α) = 119 / 100 + Real.log ((1 / α) / Real.exp (119 / 100)) := by
    rw [Real.log_div (by positivity) he_pos.ne', Real.log_exp]; ring
  have hup1 : Real.log ((1 / α) / Real.exp (119 / 100)) ≤ (1 / α) / Real.exp (119 / 100) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hdiv_le : (1 / α) / Real.exp (119 / 100) ≤ (1 / α) / (3287 / 1000) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) he_lo.le
  have hup_tight : Real.log (1 / α) ≤ 119 / 100 + ((1 / α) / (3287 / 1000) - 1) := by linarith
  have hinv_le : 1 / α ≤ 1000 / 303 := by
    rw [div_le_div_iff₀ ha_pos (by norm_num)]; linarith
  have hup_crude : Real.log (1 / α) ≤ 1195 / 1000 := by linarith
  have hlo1 : 1 - Real.exp (119 / 100) * α ≤ Real.log ((1 / α) / Real.exp (119 / 100)) := by
    have := log_ge_one_sub_inv (div_pos (div_pos zero_lt_one ha_pos) he_pos)
    have hrw : 1 / ((1 / α) / Real.exp (119 / 100)) = Real.exp (119 / 100) * α := by field_simp
    rwa [hrw] at this
  have hlo_crude : 1187 / 1000 ≤ Real.log (1 / α) := by nlinarith
  exact ⟨hlo_crude, hup_crude, hup_tight⟩

lemma latM_mono {m Y₁ Y₂ : ℕ} (h : Y₁ ≤ Y₂) : latM m Y₁ ≤ latM m Y₂ := by
  unfold latM
  refine Finset.card_le_card fun uv huv => ?_
  simp only [Finset.mem_filter] at huv ⊢
  exact ⟨huv.1, huv.2.1, huv.2.2.trans h⟩

set_option maxHeartbeats 600000 in
lemma latM_bounds_large {x α : ℝ} {m Y : ℕ} (hm : 10 ≤ m)
    (hxm1 : (m : ℝ) ≤ x) (hxm2 : x < (m : ℝ) + 1)
    (ha1 : 303 / 1000 ≤ α) (ha2 : α ≤ 305 / 1000)
    (hY1 : α * x ^ 2 - 1 < (Y : ℝ)) (hY2 : (Y : ℝ) ≤ α * x ^ 2) :
    let G : ℝ := (Y : ℝ) * (1 + Real.log ((m : ℝ) ^ 2 / (Y : ℝ))) - (m : ℝ) ^ 2 / 2
    G + 2 * (Y : ℝ) / (m : ℝ) - Real.sqrt (Y : ℝ) - (m : ℝ) / 2 - 9 ≤ (latM m Y : ℝ) ∧
    (latM m Y : ℝ) ≤ G + Real.sqrt (Y : ℝ) - (m : ℝ) / 2 + 3 := by
  have hmR : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hY_lo : (29 / 100 : ℝ) * (m : ℝ) ^ 2 ≤ (Y : ℝ) := by nlinarith
  have hY_hi : (Y : ℝ) ≤ (37 / 100 : ℝ) * (m : ℝ) ^ 2 := by nlinarith
  have hY_pos : (0 : ℝ) < Y := by nlinarith
  set K : ℕ := Nat.sqrt Y
  set L : ℕ := Y / m
  have hKK : K * K ≤ Y := Nat.sqrt_le Y
  have hYlt : Y < (K + 1) * (K + 1) := Nat.lt_succ_sqrt Y
  have hK_le_sq : (K : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg K) (Nat.cast_nonneg Y), sq]
    exact_mod_cast hKK
  have hsq_lt_K1 : Real.sqrt (Y : ℝ) < (K : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have h1 : (Y : ℝ) < ((K + 1 : ℕ) : ℝ) ^ 2 := by
      have : Y < (K + 1) ^ 2 := by simpa [sq] using hYlt
      exact_mod_cast this
    push_cast at h1; linarith
  have hsq_pos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr hY_pos
  have hsq_lo : (53 / 100 : ℝ) * (m : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg Y)]; nlinarith
  have hsq_hi : Real.sqrt (Y : ℝ) ≤ (61 / 100 : ℝ) * (m : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hL_le : (L : ℝ) ≤ (Y : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    exact_mod_cast Nat.div_mul_le_self Y m
  have hL_gt : (Y : ℝ) / (m : ℝ) - 1 < (L : ℝ) := by
    have h1 : Y < (L + 1) * m := by
      have hdiv := Nat.lt_div_mul_add (a := Y) (b := m) (by omega)
      dsimp [L]; linarith
    have h2 : (Y : ℝ) < ((L : ℝ) + 1) * (m : ℝ) := by exact_mod_cast h1
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hm_pos]; linarith
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) < (L : ℝ) := by nlinarith [div_mul_cancel₀ (Y : ℝ) hm_pos.ne']
    exact_mod_cast this.le
  have hKm : K ≤ m := by
    have : (K : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hm2K : m ≤ 2 * K := by
    have hhalf : (m + 1) / 2 ≤ K := by
      refine Nat.le_sqrt.mpr ?_
      by_cases hm10 : m = 10
      · subst hm10
        have : (29 : ℝ) < (Y : ℝ) := by nlinarith
        have : 30 ≤ Y := Nat.succ_le_of_lt (by exact_mod_cast this)
        omega
      · by_cases hm11 : m = 11
        · subst hm11
          have : (35 : ℝ) < (Y : ℝ) := by nlinarith
          have : 36 ≤ Y := Nat.succ_le_of_lt (by exact_mod_cast this)
          omega
        · have hm12 : (12 : ℝ) ≤ m := by exact_mod_cast (by omega : 12 ≤ m)
          have hsub : (((m + 1) / 2 : ℕ) : ℝ) ≤ ((m : ℝ) + 1) / 2 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
            have : (m + 1) / 2 * 2 ≤ m + 1 := Nat.div_mul_le_self (m + 1) 2
            exact_mod_cast this
          have hsqR : (((m + 1) / 2 * ((m + 1) / 2) : ℕ) : ℝ) ≤ (Y : ℝ) := by
            push_cast
            nlinarith
          exact_mod_cast hsqR
    omega
  have hLmK : L ≤ m - K := by
    have h1 : (L : ℝ) + (K : ℝ) ≤ (m : ℝ) := by
      have hYm : (Y : ℝ) / (m : ℝ) ≤ (37 / 100 : ℝ) * (m : ℝ) := by
        rw [div_le_iff₀ hm_pos]; nlinarith
      linarith
    have h2 : L + K ≤ m := by exact_mod_cast h1
    omega
  have hLK : L ≤ K := by omega
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hsym := latM_sym_eq (by omega : 1 ≤ m) hL1 hLmK hKm hm2K
  have hsymR : (latM m Y : ℝ) =
      ((m : ℝ) - (m : ℝ) ^ 2) / 2 + 2 * (m : ℝ) * (L : ℝ) - (K : ℝ) ^ 2 +
      2 * ∑ u ∈ Finset.Icc (L + 1) K, ((Y / u : ℕ) : ℝ) := by
    have hZ := congrArg (Int.cast (R := ℝ)) hsym
    simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_sum] at hZ
    change (2 : ℝ) * (latM m Y : ℝ) =
      (m : ℝ) - (m : ℝ) ^ 2 + 4 * (m : ℝ) * (L : ℝ) - 2 * (K : ℝ) ^ 2 +
      4 * ∑ u ∈ Finset.Icc (L + 1) K, ((Y / u : ℕ) : ℝ) at hZ
    linarith
  have hsum_hi : ∑ u ∈ Finset.Icc (L + 1) K, ((Y / u : ℕ) : ℝ) ≤
      (Y : ℝ) * Real.log (((K : ℝ) + 1 / 2) / ((L : ℝ) + 1 / 2)) := by
    have h1 : ∑ u ∈ Finset.Icc (L + 1) K, ((Y / u : ℕ) : ℝ) ≤
        ∑ u ∈ Finset.Icc (L + 1) K, (Y : ℝ) * ((1 : ℝ) / (u : ℝ)) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hu_pos : (0 : ℝ) < u := by exact_mod_cast (by have := (Finset.mem_Icc.mp hu).1; omega : 0 < u)
      rw [mul_one_div, le_div_iff₀ hu_pos]
      exact_mod_cast Nat.div_mul_le_self Y u
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (harmonic_upper L K hL1 hLK) (Nat.cast_nonneg Y))
  have hsum_lo : (Y : ℝ) * (Real.log ((K : ℝ) / (L : ℝ)) - 1 / (2 * (L : ℝ)) + 1 / (2 * (K : ℝ))) -
      ((K : ℝ) - (L : ℝ)) ≤ ∑ u ∈ Finset.Icc (L + 1) K, ((Y / u : ℕ) : ℝ) := by
    have h1 : ∑ u ∈ Finset.Icc (L + 1) K, ((Y : ℝ) * ((1 : ℝ) / (u : ℝ)) - 1) ≤
        ∑ u ∈ Finset.Icc (L + 1) K, ((Y / u : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hu_nat : 0 < u := by have := (Finset.mem_Icc.mp hu).1; omega
      have hu_pos : (0 : ℝ) < u := by exact_mod_cast hu_nat
      have hlt : Y < (Y / u + 1) * u := by
        have := Nat.lt_div_mul_add (a := Y) (b := u) hu_nat; linarith
      have hltR : (Y : ℝ) < (((Y / u : ℕ) : ℝ) + 1) * (u : ℝ) := by exact_mod_cast hlt
      rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hu_pos]
      linarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.card_Icc] at h1
    have hcard : ((K + 1 - (L + 1) : ℕ) : ℝ) = (K : ℝ) - (L : ℝ) := by
      have : K + 1 - (L + 1) = K - L := by omega
      rw [this, Nat.cast_sub hLK]
    rw [hcard] at h1
    have h2 := mul_le_mul_of_nonneg_left (harmonic_lower L K hL1 hLK) (Nat.cast_nonneg Y)
    linarith
  have hlog_m2Y : Real.log ((m : ℝ) ^ 2 / (Y : ℝ)) =
      2 * Real.log (Real.sqrt (Y : ℝ) / ((Y : ℝ) / (m : ℝ))) := by
    have hsq2 : Real.sqrt (Y : ℝ) ^ 2 = (Y : ℝ) := Real.sq_sqrt (Nat.cast_nonneg Y)
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, ← Real.log_pow]
    congr 1
    rw [div_pow, hsq2]
    field_simp
  constructor
  · -- LOWER BOUND
    set s : ℝ := Real.sqrt (Y : ℝ)
    set rK : ℝ := s - (K : ℝ)
    have hrK0 : 0 ≤ rK := by dsimp [rK, s]; linarith
    have hrK1 : rK < 1 := by dsimp [rK, s]; linarith
    have hlogK : 2 * (Y : ℝ) * (1 - s / (K : ℝ)) ≤
        2 * (Y : ℝ) * Real.log ((K : ℝ) / s) := by
      have h := log_ge_one_sub_inv (div_pos hK_pos hsq_pos)
      rw [one_div_div] at h
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have hK_part : -(Y : ℝ) - s - 1 ≤
        -(K : ℝ) ^ 2 + 2 * (Y : ℝ) * Real.log ((K : ℝ) / s) +
        (Y : ℝ) / (K : ℝ) - 2 * (K : ℝ) := by
      have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by linarith
      have hY_eq_s2 : (Y : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg Y)).symm
      have hnum : -1 * (K : ℝ) ≤ (-(K : ℝ) ^ 2 + 2 * (Y : ℝ) - 2 * (K : ℝ) + (Y : ℝ) +
          s) * (K : ℝ) - 2 * (Y : ℝ) * s + (Y : ℝ) := by
        have hid : (-(K : ℝ) ^ 2 + 2 * (Y : ℝ) - 2 * (K : ℝ) + (Y : ℝ) + s) * (K : ℝ) -
            2 * (Y : ℝ) * s + (Y : ℝ) =
            3 * rK * (1 - rK) * s - 2 * rK ^ 2 + rK ^ 3 := by
          have hKeq : (K : ℝ) = s - rK := by dsimp [rK]; ring
          rw [hKeq, hY_eq_s2]; ring
        rw [hid]
        have h1 : 0 ≤ 3 * rK * (1 - rK) * s := by
          have : 0 ≤ 1 - rK := by linarith
          have hs0 : 0 ≤ s := hsq_pos.le
          positivity
        nlinarith only [h1, hrK0, hrK1, hK_ge2, sq_nonneg rK]
      have hdiv_ge : -(Y : ℝ) - s - 1 ≤
          -(K : ℝ) ^ 2 + 2 * (Y : ℝ) * (1 - s / (K : ℝ)) +
          (Y : ℝ) / (K : ℝ) - 2 * (K : ℝ) := by
        have hdiff : (-(K : ℝ) ^ 2 + 2 * (Y : ℝ) * (1 - s / (K : ℝ)) +
            (Y : ℝ) / (K : ℝ) - 2 * (K : ℝ)) - (-(Y : ℝ) - s - 1) =
            ((-(K : ℝ) ^ 2 + 2 * (Y : ℝ) - 2 * (K : ℝ) + (Y : ℝ) + s) * (K : ℝ) -
              2 * (Y : ℝ) * s + (Y : ℝ) + (K : ℝ)) / (K : ℝ) := by
          field_simp; ring
        have : 0 ≤ ((-(K : ℝ) ^ 2 + 2 * (Y : ℝ) - 2 * (K : ℝ) + (Y : ℝ) + s) * (K : ℝ) -
            2 * (Y : ℝ) * s + (Y : ℝ) + (K : ℝ)) / (K : ℝ) :=
          div_nonneg (by linarith only [hnum]) hK_pos.le
        linarith only [hdiff, this]
      linarith only [hlogK, hdiv_ge]
    set rL : ℝ := (Y : ℝ) / (m : ℝ) - (L : ℝ)
    have hrL0 : 0 ≤ rL := by dsimp [rL]; linarith
    have hrL1 : rL < 1 := by dsimp [rL]; linarith
    have hlogL : 2 * (m : ℝ) * rL ≤ 2 * (Y : ℝ) * Real.log (((Y : ℝ) / (m : ℝ)) / (L : ℝ)) := by
      have h := log_ge_one_sub_inv (div_pos (div_pos hY_pos hm_pos) hL_pos)
      have hinv : 1 / (((Y : ℝ) / (m : ℝ)) / (L : ℝ)) = (L : ℝ) * (m : ℝ) / (Y : ℝ) := by field_simp
      rw [hinv] at h
      have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * (Y : ℝ))
      have hsimp : 2 * (Y : ℝ) * (1 - (L : ℝ) * (m : ℝ) / (Y : ℝ)) = 2 * (m : ℝ) * rL := by
        dsimp [rL]; field_simp
      linarith
    have hL_ge : (19 / 100 : ℝ) * (m : ℝ) ≤ (L : ℝ) := by
      have hYm : (29 / 100 : ℝ) * (m : ℝ) ≤ (Y : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]; nlinarith
      linarith
    have hYL_bound : (Y : ℝ) / (L : ℝ) ≤ (m : ℝ) + 6 := by
      rw [div_le_iff₀ hL_pos]
      have hYeq : (Y : ℝ) = (m : ℝ) * ((L : ℝ) + rL) := by dsimp [rL]; field_simp; ring
      nlinarith
    have hlog_split : Real.log ((K : ℝ) / (L : ℝ)) =
        Real.log (Real.sqrt (Y : ℝ) / ((Y : ℝ) / (m : ℝ))) +
        Real.log ((K : ℝ) / Real.sqrt (Y : ℝ)) +
        Real.log (((Y : ℝ) / (m : ℝ)) / (L : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity),
        ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have h2Y_eq : 2 * (m : ℝ) * (L : ℝ) + 2 * (m : ℝ) * rL = 2 * (Y : ℝ) := by
      dsimp [rL]; field_simp; ring
    have h12 : 2 * (Y : ℝ) * (1 / (2 * (L : ℝ))) = (Y : ℝ) / (L : ℝ) := by field_simp
    have h13 : 2 * (Y : ℝ) * (1 / (2 * (K : ℝ))) = (Y : ℝ) / (K : ℝ) := by field_simp
    have hL_part : 2 * (Y : ℝ) + 2 * (Y : ℝ) / (m : ℝ) - (m : ℝ) - 8 ≤
        2 * (m : ℝ) * (L : ℝ) + 2 * (Y : ℝ) * Real.log (((Y : ℝ) / (m : ℝ)) / (L : ℝ)) -
        (Y : ℝ) / (L : ℝ) + 2 * (L : ℝ) := by
      have : 2 * (L : ℝ) = 2 * (Y : ℝ) / (m : ℝ) - 2 * rL := by dsimp [rL]; ring
      linarith only [hlogL, hYL_bound, h2Y_eq, this, hrL1]
    have hmul_log : 2 * (Y : ℝ) * (Real.log ((K : ℝ) / (L : ℝ)) - 1 / (2 * (L : ℝ)) + 1 / (2 * (K : ℝ))) =
        (Y : ℝ) * Real.log ((m : ℝ) ^ 2 / (Y : ℝ)) +
        2 * (Y : ℝ) * Real.log ((K : ℝ) / s) +
        2 * (Y : ℝ) * Real.log (((Y : ℝ) / (m : ℝ)) / (L : ℝ)) -
        (Y : ℝ) / (L : ℝ) + (Y : ℝ) / (K : ℝ) := by
      have hsp : Real.log ((K : ℝ) / (L : ℝ)) =
          Real.log (s / ((Y : ℝ) / (m : ℝ))) + Real.log ((K : ℝ) / s) +
          Real.log (((Y : ℝ) / (m : ℝ)) / (L : ℝ)) := by simpa [s] using hlog_split
      have hm2 : Real.log ((m : ℝ) ^ 2 / (Y : ℝ)) = 2 * Real.log (s / ((Y : ℝ) / (m : ℝ))) := by
        simpa [s] using hlog_m2Y
      rw [hsp, hm2]
      linear_combination -h12 + h13
    linarith only [hsymR, hsum_lo, hmul_log, hK_part, hL_part]
  · -- UPPER BOUND
    set s : ℝ := Real.sqrt (Y : ℝ)
    set rK : ℝ := s - (K : ℝ)
    have hrK0 : 0 ≤ rK := by dsimp [rK, s]; linarith only [hK_le_sq]
    have hrK1 : rK < 1 := by dsimp [rK, s]; linarith only [hsq_lt_K1]
    have hK_up : -(K : ℝ) ^ 2 + 2 * (Y : ℝ) * Real.log (((K : ℝ) + 1 / 2) / s) ≤
        -(Y : ℝ) + s := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (K : ℝ) + 1 / 2) hsq_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * (Y : ℝ))
      have hsq2 : s ^ 2 = (Y : ℝ) := Real.sq_sqrt (Nat.cast_nonneg Y)
      have h1 : 2 * (Y : ℝ) * (((K : ℝ) + 1 / 2) / s - 1) = (1 - 2 * rK) * s := by
        have hKeq : (K : ℝ) = s - rK := by dsimp [rK]; ring
        rw [hKeq]; field_simp [hsq_pos.ne']; rw [hsq2]; ring
      have h2 : -(K : ℝ) ^ 2 = -(Y : ℝ) + 2 * rK * s - rK ^ 2 := by
        have hKeq : (K : ℝ) = s - rK := by dsimp [rK]; ring
        rw [hKeq, ← hsq2]; ring
      nlinarith only [hmul, h1, h2, sq_nonneg rK]
    set rL : ℝ := (Y : ℝ) / (m : ℝ) - (L : ℝ)
    have hrL0 : 0 ≤ rL := by dsimp [rL]; linarith only [hL_le]
    have hrL1 : rL < 1 := by dsimp [rL]; linarith only [hL_gt]
    have hL_half_ge : (24 / 100 : ℝ) * (m : ℝ) ≤ (L : ℝ) + 1 / 2 := by
      have hYm : (29 / 100 : ℝ) * (m : ℝ) ≤ (Y : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]; nlinarith only [hY_lo]
      linarith only [hYm, hL_gt, hmR]
    have hL_up : 2 * (m : ℝ) * (L : ℝ) + 2 * (Y : ℝ) * Real.log (((Y : ℝ) / (m : ℝ)) / ((L : ℝ) + 1 / 2)) ≤
        2 * (Y : ℝ) - (m : ℝ) + 3 := by
      have hLh_pos : (0 : ℝ) < (L : ℝ) + 1 / 2 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hY_pos hm_pos) hLh_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * (Y : ℝ))
      have hYeq : (Y : ℝ) = (m : ℝ) * ((L : ℝ) + rL) := by dsimp [rL]; field_simp; ring
      have hdiff : (2 * (m : ℝ) * (L : ℝ) + 2 * (Y : ℝ) * (((Y : ℝ) / (m : ℝ)) / ((L : ℝ) + 1 / 2) - 1)) -
          (2 * (Y : ℝ) - (m : ℝ)) =
          2 * (m : ℝ) * (rL - 1 / 2) ^ 2 / ((L : ℝ) + 1 / 2) := by
        rw [hYeq]; field_simp; ring
      have hquad : 2 * (rL - 1 / 2) ^ 2 ≤ 1 / 2 := by nlinarith only [hrL0, hrL1]
      have hfrac : 2 * (m : ℝ) * (rL - 1 / 2) ^ 2 / ((L : ℝ) + 1 / 2) ≤ 3 := by
        rw [div_le_iff₀ hLh_pos]; nlinarith only [hquad, hL_half_ge, hm_pos]
      linarith only [hmul, hdiff, hfrac]
    have hlog_split : Real.log (((K : ℝ) + 1 / 2) / ((L : ℝ) + 1 / 2)) =
        Real.log (s / ((Y : ℝ) / (m : ℝ))) +
        Real.log (((K : ℝ) + 1 / 2) / s) +
        Real.log (((Y : ℝ) / (m : ℝ)) / ((L : ℝ) + 1 / 2)) := by
      rw [← Real.log_mul (by positivity) (by positivity),
        ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have hmul_log : 2 * (Y : ℝ) * Real.log (((K : ℝ) + 1 / 2) / ((L : ℝ) + 1 / 2)) =
        (Y : ℝ) * Real.log ((m : ℝ) ^ 2 / (Y : ℝ)) +
        2 * (Y : ℝ) * Real.log (((K : ℝ) + 1 / 2) / s) +
        2 * (Y : ℝ) * Real.log (((Y : ℝ) / (m : ℝ)) / ((L : ℝ) + 1 / 2)) := by
      have hm2 : Real.log ((m : ℝ) ^ 2 / (Y : ℝ)) = 2 * Real.log (s / ((Y : ℝ) / (m : ℝ))) := by
        simpa [s] using hlog_m2Y
      rw [hlog_split, hm2]; ring
    linarith only [hsymR, hsum_hi, hmul_log, hK_up, hL_up]

lemma D_err_large {x α : ℝ} {m Y : ℕ} (hm : 10 ≤ m)
    (hxm1 : (m : ℝ) ≤ x) (hxm2 : x < (m : ℝ) + 1)
    (ha1 : 303 / 1000 ≤ α) (ha2 : α ≤ 305 / 1000)
    (hY1 : α * x ^ 2 - 1 < (Y : ℝ)) (hY2 : (Y : ℝ) ≤ α * x ^ 2) :
    |3 * (latM m Y : ℝ) - (triA m : ℝ) + (11 / 10 : ℝ) * (m : ℝ) -
      (3 * α * Real.log (1 / α) * x ^ 2 + (3 * α - 2) * (m : ℝ) ^ 2)| ≤
      (8 / 10 : ℝ) * x + 46 := by
  have hmR : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hx_pos : (0 : ℝ) < x := by linarith
  have ha_pos : (0 : ℝ) < α := by linarith
  set Y0 : ℝ := α * x ^ 2
  have hY0_pos : 0 < Y0 := by positivity
  have hY_pos : (0 : ℝ) < Y := by dsimp [Y0] at hY1; nlinarith
  have hm2_ge_Y0 : Y0 ≤ (m : ℝ) ^ 2 := by dsimp [Y0]; nlinarith
  have hm2_le_4Y0 : (m : ℝ) ^ 2 ≤ 4 * Y0 := by dsimp [Y0]; nlinarith
  -- Step 1: compare G(m, Y) with G(m, Y0)
  set G_Y : ℝ := (Y : ℝ) * (1 + Real.log ((m : ℝ) ^ 2 / (Y : ℝ))) - (m : ℝ) ^ 2 / 2
  set G_Y0 : ℝ := Y0 * (1 + Real.log ((m : ℝ) ^ 2 / Y0)) - (m : ℝ) ^ 2 / 2
  have hlog_Y0_nn : 0 ≤ Real.log ((m : ℝ) ^ 2 / Y0) :=
    Real.log_nonneg ((one_le_div hY0_pos).mpr hm2_ge_Y0)
  have hlog_Y0_le : Real.log ((m : ℝ) ^ 2 / Y0) ≤ 3 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hm_pos) hY0_pos)
    have h2 : (m : ℝ) ^ 2 / Y0 ≤ 4 := (div_le_iff₀ hY0_pos).mpr hm2_le_4Y0
    linarith
  have hlog_ratio_split : Real.log ((m : ℝ) ^ 2 / (Y : ℝ)) =
      Real.log ((m : ℝ) ^ 2 / Y0) + Real.log (Y0 / (Y : ℝ)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have hlog_YY0_nn : 0 ≤ Real.log (Y0 / (Y : ℝ)) :=
    Real.log_nonneg ((one_le_div hY_pos).mpr hY2)
  have hlog_YY0_le : (Y : ℝ) * Real.log (Y0 / (Y : ℝ)) ≤ Y0 - (Y : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hY0_pos hY_pos)
    have h2 := mul_le_mul_of_nonneg_left h1 hY_pos.le
    have h3 : (Y : ℝ) * (Y0 / (Y : ℝ) - 1) = Y0 - (Y : ℝ) := by field_simp
    linarith
  have hG_diff_le : G_Y ≤ G_Y0 := by
    have hdiff : G_Y - G_Y0 =
        ((Y : ℝ) - Y0) * (1 + Real.log ((m : ℝ) ^ 2 / Y0)) + (Y : ℝ) * Real.log (Y0 / (Y : ℝ)) := by
      dsimp [G_Y, G_Y0]; rw [hlog_ratio_split]; ring
    have hneg : ((Y : ℝ) - Y0) * (1 + Real.log ((m : ℝ) ^ 2 / Y0)) ≤ (Y : ℝ) - Y0 := by nlinarith
    linarith
  have hG_diff_ge : G_Y0 - 4 ≤ G_Y := by
    have hdiff : G_Y - G_Y0 =
        ((Y : ℝ) - Y0) * (1 + Real.log ((m : ℝ) ^ 2 / Y0)) + (Y : ℝ) * Real.log (Y0 / (Y : ℝ)) := by
      dsimp [G_Y, G_Y0]; rw [hlog_ratio_split]; ring
    have h1 : -4 ≤ ((Y : ℝ) - Y0) * (1 + Real.log ((m : ℝ) ^ 2 / Y0)) := by nlinarith
    have h2 : 0 ≤ (Y : ℝ) * Real.log (Y0 / (Y : ℝ)) := mul_nonneg hY_pos.le hlog_YY0_nn
    linarith
  -- Step 2: compare G_Y0 with main_M = α * log(1/α) * x^2 + (α - 1/2) * m^2
  set mainM : ℝ := α * Real.log (1 / α) * x ^ 2 + (α - 1 / 2) * (m : ℝ) ^ 2
  set u : ℝ := (m : ℝ) ^ 2 / x ^ 2
  have hu_pos : 0 < u := by positivity
  have hu_le1 : u ≤ 1 := (div_le_one (sq_pos_of_pos hx_pos)).mpr (by nlinarith)
  have hu_ge : (100 / 121 : ℝ) ≤ u := by
    dsimp [u]; rw [le_div_iff₀ (sq_pos_of_pos hx_pos)]; nlinarith
  have hG0_eq : G_Y0 - mainM = Y0 * (Real.log u - (u - 1)) := by
    have hlog_u : Real.log ((m : ℝ) ^ 2 / Y0) = Real.log (1 / α) + Real.log u := by
      rw [← Real.log_mul (by positivity) hu_pos.ne']
      congr 1; dsimp [Y0, u]; field_simp
    dsimp [G_Y0, mainM, Y0, u]
    rw [hlog_u]
    field_simp
    ring
  have hG0_le : G_Y0 ≤ mainM := by
    have := Real.log_le_sub_one_of_pos hu_pos
    nlinarith
  have hG0_ge : mainM - 2 ≤ G_Y0 := by
    have h1 := log_ge_one_sub_inv hu_pos
    have hdiff : (1 - 1 / u) - (u - 1) = -((1 - u) ^ 2 / u) := by field_simp; ring
    have h1mu : 1 - u ≤ 2 / x := by
      have hdiff_u : 1 - u = (x ^ 2 - (m : ℝ) ^ 2) / x ^ 2 := by dsimp [u]; field_simp
      rw [hdiff_u, div_le_div_iff₀ (sq_pos_of_pos hx_pos) hx_pos]
      have hsqdiff : x ^ 2 - (m : ℝ) ^ 2 ≤ 2 * x := by nlinarith only [hxm1, hxm2, hx_pos, hm_pos]
      nlinarith only [hsqdiff, hx_pos]
    have h1mu_nn : 0 ≤ 1 - u := by linarith
    have hsq_le : (1 - u) ^ 2 ≤ 4 / x ^ 2 := by
      have h := mul_self_le_mul_self h1mu_nn h1mu
      have : (2 / x) * (2 / x) = 4 / x ^ 2 := by field_simp; ring
      nlinarith only [h, this]
    have hbound : Y0 * ((1 - u) ^ 2 / u) ≤ 2 := by
      have hmul : Y0 * (1 - u) ^ 2 ≤ 4 * α := by
        have := mul_le_mul_of_nonneg_left hsq_le hY0_pos.le
        have hcalc : Y0 * (4 / x ^ 2) = 4 * α := by dsimp [Y0]; field_simp
        linarith only [this, hcalc]
      rw [← mul_div_assoc, div_le_iff₀ hu_pos]
      nlinarith only [hmul, hu_ge, ha2]
    have hmul2 : -2 ≤ Y0 * (Real.log u - (u - 1)) := by
      have hge1 : -((1 - u) ^ 2 / u) ≤ Real.log u - (u - 1) := by linarith only [h1, hdiff]
      have hge2 := mul_le_mul_of_nonneg_left hge1 hY0_pos.le
      linarith only [hge2, hbound]
    linarith only [hG0_eq, hmul2]
  -- Step 3: combine with latM_bounds_large and triA m = (m^2 + m) / 2
  have ⟨hM_lo, hM_hi⟩ := latM_bounds_large hm hxm1 hxm2 ha1 ha2 hY1 hY2
  have htriA : (triA m : ℝ) = ((m : ℝ) ^ 2 + (m : ℝ)) / 2 := by
    unfold triA
    have heven : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
    have hnat : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' heven
    have hR : (2 : ℝ) * ((m * (m + 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  have hsqrt_le : Real.sqrt (Y : ℝ) ≤ (553 / 1000 : ℝ) * x := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [hY2, ha2, hx_pos]
  have hYm_ge : (303 / 1000 : ℝ) * x - 1 / 10 ≤ (Y : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have hmx : (m : ℝ) * x ≤ x ^ 2 := by nlinarith only [hxm1, hm_pos]
    have hax : (303 / 1000 : ℝ) * x ^ 2 ≤ α * x ^ 2 := by nlinarith only [ha1, sq_nonneg x]
    nlinarith only [hY1, hax, hmx, hmR]
  have h3main : 3 * mainM - (m : ℝ) ^ 2 / 2 =
      3 * α * Real.log (1 / α) * x ^ 2 + (3 * α - 2) * (m : ℝ) ^ 2 := by
    dsimp [mainM]; ring
  dsimp only [G_Y] at hG_diff_ge hG_diff_le
  rw [mul_div_assoc] at hM_lo
  rw [abs_le]
  constructor
  · linarith only [hM_lo, hG_diff_ge, hG0_ge, h3main, htriA, hsqrt_le, hYm_ge, hxm1, hx_pos]
  · linarith only [hM_hi, hG_diff_le, hG0_le, h3main, htriA, hsqrt_le, hxm2, hx_pos]

lemma D_err_small {x α : ℝ} {m Y : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≤ 9)
    (hxm1 : (m : ℝ) ≤ x) (hxm2 : x < (m : ℝ) + 1)
    (ha1 : 303 / 1000 ≤ α) (ha2 : α ≤ 305 / 1000)
    (hY1 : α * x ^ 2 - 1 < (Y : ℝ)) (hY2 : (Y : ℝ) ≤ α * x ^ 2) :
    |3 * (latM m Y : ℝ) - (triA m : ℝ) + (11 / 10 : ℝ) * (m : ℝ) -
      (3 * α * Real.log (1 / α) * x ^ 2 + (3 * α - 2) * (m : ℝ) ^ 2)| ≤
      (7 / 2 : ℝ) * x := by
  have ⟨hlog_lo, hlog_hi, _⟩ := log_inv_alpha_bounds ha1 ha2
  have hcoeff_lo : (1078 / 1000 : ℝ) ≤ 3 * α * Real.log (1 / α) := by nlinarith
  have hcoeff_hi : 3 * α * Real.log (1 / α) ≤ (1094 / 1000 : ℝ) := by nlinarith
  have hmain_lo : (1078 / 1000 : ℝ) * (m : ℝ) ^ 2 + (3 * (303 / 1000) - 2) * (m : ℝ) ^ 2 ≤
      3 * α * Real.log (1 / α) * x ^ 2 + (3 * α - 2) * (m : ℝ) ^ 2 := by nlinarith
  have hmain_hi : 3 * α * Real.log (1 / α) * x ^ 2 + (3 * α - 2) * (m : ℝ) ^ 2 ≤
      (1094 / 1000 : ℝ) * ((m : ℝ) + 1) ^ 2 + (3 * (305 / 1000) - 2) * (m : ℝ) ^ 2 := by nlinarith
  interval_cases m <;> norm_num at hxm1 hxm2 hmain_lo hmain_hi ⊢
  · have hY_hi : Y ≤ 1 := by
      have : (Y : ℝ) < 2 := by nlinarith only [hY2, ha2, hxm1, hxm2]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hM_hiR : (latM 1 Y : ℝ) ≤ 1 := by
      exact_mod_cast (latM_mono hY_hi).trans (by decide : latM 1 1 ≤ 1)
    have hM_loR : (0 : ℝ) ≤ (latM 1 Y : ℝ) := Nat.cast_nonneg _
    have hA : (triA 1 : ℝ) = 1 := by unfold triA; norm_num
    rw [abs_le]; constructor <;> linarith only [hmain_lo, hmain_hi, hM_loR, hM_hiR, hA, hxm1]
  · have hY_hi : Y ≤ 2 := by
      have : (Y : ℝ) < 3 := by nlinarith only [hY2, ha2, hxm1, hxm2]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hM_loR : (0 : ℝ) ≤ (latM 2 Y : ℝ) := Nat.cast_nonneg _
    have hM_hiR : (latM 2 Y : ℝ) ≤ 2 := by
      exact_mod_cast (latM_mono hY_hi).trans (by decide : latM 2 2 ≤ 2)
    have hA : (triA 2 : ℝ) = 3 := by unfold triA; norm_num
    rw [abs_le]; constructor <;> linarith only [hmain_lo, hmain_hi, hM_loR, hM_hiR, hA, hxm1]
  · have hY_hi : Y ≤ 4 := by
      have : (Y : ℝ) < 5 := by nlinarith only [hY2, ha2, hxm1, hxm2]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hM_loR : (0 : ℝ) ≤ (latM 3 Y : ℝ) := Nat.cast_nonneg _
    have hM_hiR : (latM 3 Y : ℝ) ≤ 3 := by
      exact_mod_cast (latM_mono hY_hi).trans (by decide : latM 3 4 ≤ 3)
    have hA : (triA 3 : ℝ) = 6 := by unfold triA; norm_num
    rw [abs_le]; constructor <;> linarith only [hmain_lo, hmain_hi, hM_loR, hM_hiR, hA, hxm1]
  · have hY_lo : 4 ≤ Y := by
      have : (3 : ℝ) < (Y : ℝ) := by nlinarith only [hY1, ha1, hxm1, hxm2]
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    have hY_hi : Y ≤ 7 := by
      have : (Y : ℝ) < 8 := by nlinarith only [hY2, ha2, hxm1, hxm2]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hM_loR : (2 : ℝ) ≤ (latM 4 Y : ℝ) := by
      exact_mod_cast (by decide : 2 ≤ latM 4 4).trans (latM_mono hY_lo)
    have hM_hiR : (latM 4 Y : ℝ) ≤ 4 := by
      exact_mod_cast (latM_mono hY_hi).trans (by decide : latM 4 7 ≤ 4)
    have hA : (triA 4 : ℝ) = 10 := by unfold triA; norm_num
    rw [abs_le]; constructor <;> linarith only [hmain_lo, hmain_hi, hM_loR, hM_hiR, hA, hxm1]
  · have hY_lo : 7 ≤ Y := by
      have : (6 : ℝ) < (Y : ℝ) := by nlinarith only [hY1, ha1, hxm1, hxm2]
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    have hY_hi : Y ≤ 10 := by
      have : (Y : ℝ) < 11 := by nlinarith only [hY2, ha2, hxm1, hxm2]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hM_loR : (2 : ℝ) ≤ (latM 5 Y : ℝ) := by
      exact_mod_cast (by decide : 2 ≤ latM 5 7).trans (latM_mono hY_lo)
    have hM_hiR : (latM 5 Y : ℝ) ≤ 7 := by
      exact_mod_cast (latM_mono hY_hi).trans (by decide : latM 5 10 ≤ 7)
    have hA : (triA 5 : ℝ) = 15 := by unfold triA; norm_num
    rw [abs_le]; constructor <;> linarith only [hmain_lo, hmain_hi, hM_loR, hM_hiR, hA, hxm1]
  · have hY_lo : 10 ≤ Y := by
      have : (9 : ℝ) < (Y : ℝ) := by nlinarith only [hY1, ha1, hxm1, hxm2]
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    have hY_hi : Y ≤ 14 := by
      have : (Y : ℝ) < 15 := by nlinarith only [hY2, ha2, hxm1, hxm2]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hM_loR : (4 : ℝ) ≤ (latM 6 Y : ℝ) := by
      exact_mod_cast (by decide : 4 ≤ latM 6 10).trans (latM_mono hY_lo)
    have hM_hiR : (latM 6 Y : ℝ) ≤ 8 := by
      exact_mod_cast (latM_mono hY_hi).trans (by decide : latM 6 14 ≤ 8)
    have hA : (triA 6 : ℝ) = 21 := by unfold triA; norm_num
    rw [abs_le]; constructor <;> linarith only [hmain_lo, hmain_hi, hM_loR, hM_hiR, hA, hxm1]
  · have hY_lo : 14 ≤ Y := by
      have : (13 : ℝ) < (Y : ℝ) := by nlinarith only [hY1, ha1, hxm1, hxm2]
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    have hY_hi : Y ≤ 19 := by
      have : (Y : ℝ) < 20 := by nlinarith only [hY2, ha2, hxm1, hxm2]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hM_loR : (6 : ℝ) ≤ (latM 7 Y : ℝ) := by
      exact_mod_cast (by decide : 6 ≤ latM 7 14).trans (latM_mono hY_lo)
    have hM_hiR : (latM 7 Y : ℝ) ≤ 11 := by
      exact_mod_cast (latM_mono hY_hi).trans (by decide : latM 7 19 ≤ 11)
    have hA : (triA 7 : ℝ) = 28 := by unfold triA; norm_num
    rw [abs_le]; constructor <;> linarith only [hmain_lo, hmain_hi, hM_loR, hM_hiR, hA, hxm1]
  · have hY_lo : 19 ≤ Y := by
      have : (18 : ℝ) < (Y : ℝ) := by nlinarith only [hY1, ha1, hxm1, hxm2]
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    have hY_hi : Y ≤ 24 := by
      have : (Y : ℝ) < 25 := by nlinarith only [hY2, ha2, hxm1, hxm2]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hM_loR : (8 : ℝ) ≤ (latM 8 Y : ℝ) := by
      exact_mod_cast (by decide : 8 ≤ latM 8 19).trans (latM_mono hY_lo)
    have hM_hiR : (latM 8 Y : ℝ) ≤ 16 := by
      exact_mod_cast (latM_mono hY_hi).trans (by decide : latM 8 24 ≤ 16)
    have hA : (triA 8 : ℝ) = 36 := by unfold triA; norm_num
    rw [abs_le]; constructor <;> linarith only [hmain_lo, hmain_hi, hM_loR, hM_hiR, hA, hxm1]
  · have hY_lo : 24 ≤ Y := by
      have : (23 : ℝ) < (Y : ℝ) := by nlinarith only [hY1, ha1, hxm1, hxm2]
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    have hY_hi : Y ≤ 30 := by
      have : (Y : ℝ) < 31 := by nlinarith only [hY2, ha2, hxm1, hxm2]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hM_loR : (12 : ℝ) ≤ (latM 9 Y : ℝ) := by
      exact_mod_cast (by decide : 12 ≤ latM 9 24).trans (latM_mono hY_lo)
    have hM_hiR : (latM 9 Y : ℝ) ≤ 19 := by
      exact_mod_cast (latM_mono hY_hi).trans (by decide : latM 9 30 ≤ 19)
    have hA : (triA 9 : ℝ) = 45 := by unfold triA; norm_num
    rw [abs_le]; constructor <;> linarith only [hmain_lo, hmain_hi, hM_loR, hM_hiR, hA, hxm1]

-- === Section 4: Global bounds and assembly of the main inequality ===

lemma harmonic_tail_le (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ g ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (g : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    simp [div_self ha_pos.ne']
  | succ k hk ih =>
    rw [show Finset.Icc (a + 1) (k + 1) = insert (k + 1) (Finset.Icc (a + 1) k) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    have hadd : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) + Real.log ((k : ℝ) / (a : ℝ)) =
        Real.log (((k + 1 : ℕ) : ℝ) / (a : ℝ)) := by
      rw [Real.log_div hk_pos.ne' ha_pos.ne', Real.log_div hk1_pos.ne' ha_pos.ne']; ring
    linarith

lemma log_constants :
    Real.log (20000 : ℝ) < 10 ∧ Real.log (11 : ℝ) < 5 / 2 ∧ (2 : ℝ) < Real.log (10 : ℝ) := by
  have he_lo : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 < (28 / 10 : ℝ) := by linarith [Real.exp_one_lt_d9]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hpow : Real.exp (10 : ℝ) = (Real.exp 1) ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h1 : ((27 / 10 : ℝ) ^ 10) < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ he_lo (by norm_num) (by omega)
    norm_num at h1 ⊢
    linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hsq : Real.exp (5 / 2 : ℝ) ^ 2 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have h1 : (121 : ℝ) < (Real.exp 1) ^ 5 := by
      have h121 : (121 : ℝ) < (27 / 10 : ℝ) ^ 5 := by norm_num
      exact h121.trans (pow_lt_pow_left₀ he_lo (by norm_num) (by omega))
    have hexp_pos : 0 < Real.exp (5 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hsq : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]

lemma S_mu_bounds {q : ℕ} (hq : 20000 ≤ q) :
    60785 / 100000 ≤ ∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) / (g : ℝ) ^ 2 ∧
    ∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) / (g : ℝ) ^ 2 ≤ 60805 / 100000 := by
  have happrox := S_mu_approx q (by omega)
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hpi2_lo : (31415 / 10000 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 := by nlinarith
  have h6_lo : (6079 / 10000 : ℝ) ≤ 6 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h6_hi : 6 / Real.pi ^ 2 ≤ (6080 / 10000 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hqR : (20000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1q : (1 : ℝ) / (q : ℝ) ≤ 5 / 100000 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  rw [abs_le] at happrox
  constructor <;> linarith

lemma T_alpha_bounds {q : ℕ} (hq : 20000 ≤ q) :
    303 / 1000 ≤ (totSum q : ℝ) / (q : ℝ) ^ 2 ∧ (totSum q : ℝ) / (q : ℝ) ^ 2 ≤ 305 / 1000 := by
  have hq1 : 1 ≤ q := by omega
  have hqR : (20000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  set Smu : ℝ := ∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) / (g : ℝ) ^ 2
  have ⟨hS_lo, hS_hi⟩ := S_mu_bounds hq
  have hT_eq : (totSum q : ℝ) = ∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) * (triA (q / g) : ℝ) := by
    have hZ := T_eq_mobius q hq1
    have hR : ((totSum q : ℤ) : ℝ) = ((∑ g ∈ Finset.Icc 1 q, mu g * (triA (q / g) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hZ
    push_cast at hR
    exact hR
  have hmain : (1 / 2 : ℝ) * (q : ℝ) ^ 2 * Smu =
      ∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) * (((q : ℝ) / (g : ℝ)) ^ 2 / 2) := by
    dsimp [Smu]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by ring
  have hdiff : |(totSum q : ℝ) - (1 / 2 : ℝ) * (q : ℝ) ^ 2 * Smu| ≤
      (1 / 2 : ℝ) * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    rw [hT_eq, hmain, ← Finset.sum_sub_distrib]
    have h1 : |∑ g ∈ Finset.Icc 1 q, ((mu g : ℝ) * (triA (q / g) : ℝ) -
        (mu g : ℝ) * (((q : ℝ) / (g : ℝ)) ^ 2 / 2))| ≤
        ∑ g ∈ Finset.Icc 1 q, (1 / 2 : ℝ) * (q : ℝ) * ((1 : ℝ) / (g : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg => ?_)
      simp only [Finset.mem_Icc] at hg
      have hg_pos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
      set x : ℝ := (q : ℝ) / (g : ℝ)
      set m : ℕ := q / g
      have hx_ge1 : 1 ≤ x := (one_le_div hg_pos).mpr (by exact_mod_cast hg.2)
      have hm_le : (m : ℝ) ≤ x := (le_div_iff₀ hg_pos).mpr (by exact_mod_cast Nat.div_mul_le_self q g)
      have hm_gt : x - 1 < (m : ℝ) := by
        have hlt : q < (m + 1) * g := by
          have hdiv := Nat.lt_div_mul_add (a := q) (b := g) (by omega)
          dsimp [m]; linarith
        have hltR : (q : ℝ) < ((m : ℝ) + 1) * (g : ℝ) := by exact_mod_cast hlt
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hg_pos]; linarith
      have htriA : (triA m : ℝ) = ((m : ℝ) ^ 2 + (m : ℝ)) / 2 := by
        unfold triA
        have heven : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
        have hnat : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' heven
        have hR : (2 : ℝ) * ((m * (m + 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hnat
        linarith
      have hterm : |(triA m : ℝ) - x ^ 2 / 2| ≤ x / 2 := by
        rw [htriA, abs_le]; constructor <;> nlinarith
      rw [← mul_sub, abs_mul]
      have hmul : |(mu g : ℝ)| * |(triA m : ℝ) - x ^ 2 / 2| ≤ 1 * (x / 2) :=
        mul_le_mul (abs_mu_le_one g) hterm (abs_nonneg _) zero_le_one
      have hcalc : (1 / 2 : ℝ) * (q : ℝ) * (1 / (g : ℝ)) = 1 * (x / 2) := by dsimp [x]; ring
      linarith
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (harmonic_sum_le q hq1) (by positivity))
  have hlog_q : Real.log (q : ℝ) ≤ 9 + (q : ℝ) / 20000 := by
    have hlog20 := log_constants.1
    have hsp : Real.log (q : ℝ) = Real.log (20000 : ℝ) + Real.log ((q : ℝ) / 20000) := by
      rw [Real.log_div hq_pos.ne' (by norm_num)]; ring
    have hup := Real.log_le_sub_one_of_pos (div_pos hq_pos (by norm_num : (0 : ℝ) < 20000))
    linarith
  have hdiff2 : |(totSum q : ℝ) - (1 / 2 : ℝ) * (q : ℝ) ^ 2 * Smu| ≤
      (1 / 2 : ℝ) * (q : ℝ) * (10 + (q : ℝ) / 20000) := by
    have : (1 / 2 : ℝ) * (q : ℝ) * (Real.log (q : ℝ) + 1) ≤
        (1 / 2 : ℝ) * (q : ℝ) * (10 + (q : ℝ) / 20000) := by nlinarith
    linarith
  rw [abs_le] at hdiff2
  constructor
  · rw [le_div_iff₀ (sq_pos_of_pos hq_pos)]; nlinarith
  · rw [div_le_iff₀ (sq_pos_of_pos hq_pos)]; nlinarith

lemma F_neg_bound {α Smu : ℝ} (ha1 : 303 / 1000 ≤ α) (ha2 : α ≤ 305 / 1000)
    (hS1 : 60785 / 100000 ≤ Smu) (hS2 : Smu ≤ 60805 / 100000) :
    3 * α * Real.log (1 / α) * Smu + 2 * α * (3 * α - 2) ≤ -(116 / 100000 : ℝ) := by
  have ha_pos : 0 < α := by linarith
  have hlog := (log_inv_alpha_bounds ha1 ha2).2.2
  have hmul : 3 * α * Real.log (1 / α) ≤ (57 / 100 : ℝ) * α + 3000 / 3287 := by
    have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 3 * α)
    have h2 : 3 * α * (119 / 100 + (1 / α) / (3287 / 1000) - 1) = (57 / 100 : ℝ) * α + 3000 / 3287 := by
      field_simp; ring
    linarith
  have hS_pos : 0 ≤ Smu := by linarith
  have h1 : 3 * α * Real.log (1 / α) * Smu ≤ ((57 / 100 : ℝ) * α + 3000 / 3287) * Smu :=
    mul_le_mul_of_nonneg_right hmul hS_pos
  have h2 : ((57 / 100 : ℝ) * α + 3000 / 3287) * Smu ≤
      ((57 / 100 : ℝ) * α + 3000 / 3287) * (60805 / 100000) :=
    mul_le_mul_of_nonneg_left hS2 (by positivity)
  -- Now quadratic in α on [0.303, 0.305]: convex since leading coeff 6 > 0!
  have hconv : (α - 303 / 1000) * (α - 305 / 1000) ≤ 0 := by nlinarith
  nlinarith

lemma main_count_ineq {q : ℕ} (hq : 20000 ≤ q) :
    3 * countN q (totSum q) ≤ totSum q := by
  have hq1 : 1 ≤ q := by omega
  have hqR : (20000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  set T : ℕ := totSum q
  set α : ℝ := (T : ℝ) / (q : ℝ) ^ 2
  have ⟨ha1, ha2⟩ := T_alpha_bounds hq
  set Smu : ℝ := ∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) / (g : ℝ) ^ 2
  have ⟨hS1, hS2⟩ := S_mu_bounds hq
  set K0 : ℕ := q / 10
  have hK0_ge : 2000 ≤ K0 := by omega
  have hK0_le : K0 ≤ q := by omega
  -- Exact identity for 3 * N(q, T) - T + (11/10) * 1
  have hLHS : 3 * (countN q T : ℝ) - (T : ℝ) + (11 / 10 : ℝ) =
      ∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) *
        (3 * (latM (q / g) (T / (g * g)) : ℝ) - (triA (q / g) : ℝ) + (11 / 10 : ℝ) * ((q / g : ℕ) : ℝ)) := by
    have hN := N_eq_mobius q T
    have hT := T_eq_mobius q hq1
    have h1 := mobius_sum_one q hq1
    have hNR : (countN q T : ℝ) = ∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) * (latM (q / g) (T / (g * g)) : ℝ) := by
      have : ((countN q T : ℤ) : ℝ) = ((∑ g ∈ Finset.Icc 1 q, mu g * (latM (q / g) (T / (g * g)) : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hN
      push_cast at this; exact this
    have hTR : (T : ℝ) = ∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) * (triA (q / g) : ℝ) := by
      have : ((T : ℤ) : ℝ) = ((∑ g ∈ Finset.Icc 1 q, mu g * (triA (q / g) : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hT
      push_cast at this; exact this
    have h1R : (1 : ℝ) = ∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) * ((q / g : ℕ) : ℝ) := by
      have : (1 : ℝ) = ((∑ g ∈ Finset.Icc 1 q, mu g * ((q / g : ℕ) : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast h1.symm
      push_cast at this; exact this
    have h11R : (11 / 10 : ℝ) =
        ∑ g ∈ Finset.Icc 1 q, (11 / 10 : ℝ) * ((mu g : ℝ) * ((q / g : ℕ) : ℝ)) := by
      rw [← Finset.mul_sum, ← h1R]; ring
    conv_lhs => rw [hNR, hTR, h11R, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => by ring
  have hMainSum : ∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) *
      (3 * α * Real.log (1 / α) * ((q : ℝ) / (g : ℝ)) ^ 2 + (3 * α - 2) * ((q / g : ℕ) : ℝ) ^ 2) =
      (3 * α * Real.log (1 / α) * Smu + 2 * α * (3 * α - 2)) * (q : ℝ) ^ 2 - (3 * α - 2) := by
    have hsq := mobius_sum_sq q hq1
    have hsqR : ∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) * ((q / g : ℕ) : ℝ) ^ 2 = 2 * (T : ℝ) - 1 := by
      have : ((∑ g ∈ Finset.Icc 1 q, mu g * ((q / g : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) = ((2 * (T : ℤ) - 1 : ℤ) : ℝ) := by
        exact_mod_cast hsq
      push_cast at this; exact this
    have hT_eq : (T : ℝ) = α * (q : ℝ) ^ 2 := by dsimp [α]; field_simp
    have h1 : ∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) *
        (3 * α * Real.log (1 / α) * ((q : ℝ) / (g : ℝ)) ^ 2 + (3 * α - 2) * ((q / g : ℕ) : ℝ) ^ 2) =
        3 * α * Real.log (1 / α) * (q : ℝ) ^ 2 * Smu +
        (3 * α - 2) * ∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) * ((q / g : ℕ) : ℝ) ^ 2 := by
      dsimp [Smu]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [h1, hsqR, hT_eq]
    ring
  -- Split error sum at K0 = q / 10
  let errF : ℕ → ℝ := fun g =>
    (3 * (latM (q / g) (T / (g * g)) : ℝ) - (triA (q / g) : ℝ) + (11 / 10 : ℝ) * ((q / g : ℕ) : ℝ)) -
    (3 * α * Real.log (1 / α) * ((q : ℝ) / (g : ℝ)) ^ 2 + (3 * α - 2) * ((q / g : ℕ) : ℝ) ^ 2)
  have hDiffEq : (3 * (countN q T : ℝ) - (T : ℝ) + (11 / 10 : ℝ)) -
      ((3 * α * Real.log (1 / α) * Smu + 2 * α * (3 * α - 2)) * (q : ℝ) ^ 2 - (3 * α - 2)) =
      ∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) * errF g := by
    rw [hLHS, ← hMainSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => by dsimp [errF]; ring
  have herr_split : |∑ g ∈ Finset.Icc 1 q, (mu g : ℝ) * errF g| ≤
      (∑ g ∈ Finset.Icc 1 K0, |errF g|) + (∑ g ∈ Finset.Icc (K0 + 1) q, |errF g|) := by
    have hsp : Finset.Icc 1 q = Finset.Icc 1 K0 ∪ Finset.Icc (K0 + 1) q := by
      ext g; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 K0) (Finset.Icc (K0 + 1) q) :=
      Finset.disjoint_left.mpr fun g h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ g ∈ Finset.Icc 1 q, |(mu g : ℝ) * errF g| ≤ ∑ g ∈ Finset.Icc 1 q, |errF g| := by
      refine Finset.sum_le_sum fun g _ => ?_
      rw [abs_mul]
      calc |(mu g : ℝ)| * |errF g| ≤ 1 * |errF g| :=
            mul_le_mul_of_nonneg_right (abs_mu_le_one g) (abs_nonneg _)
        _ = |errF g| := one_mul _
    refine hle.trans_eq ?_
    rw [hsp, Finset.sum_union hdisj]
  -- Bound the low-g sum (g ∈ Icc 1 K0 => q / g ≥ 10)
  have hsum_low : ∑ g ∈ Finset.Icc 1 K0, |errF g| ≤
      (8 / 10 : ℝ) * (q : ℝ) * (Real.log (K0 : ℝ) + 1) + 46 * (K0 : ℝ) := by
    have hstep : ∀ g ∈ Finset.Icc 1 K0, |errF g| ≤ (8 / 10 : ℝ) * (q : ℝ) * ((1 : ℝ) / (g : ℝ)) + 46 := by
      intro g hg
      simp only [Finset.mem_Icc] at hg
      have hg_pos : 0 < g := by omega
      have hgR : (0 : ℝ) < g := by exact_mod_cast hg_pos
      have hm10 : 10 ≤ q / g := by
        refine (Nat.le_div_iff_mul_le hg_pos).mpr ?_
        have h1 : 10 * K0 ≤ q := by omega
        nlinarith
      have hx1 : ((q / g : ℕ) : ℝ) ≤ (q : ℝ) / (g : ℝ) :=
        (le_div_iff₀ hgR).mpr (by exact_mod_cast Nat.div_mul_le_self q g)
      have hx2 : (q : ℝ) / (g : ℝ) < ((q / g : ℕ) : ℝ) + 1 := by
        have hlt : q < (q / g + 1) * g := by
          have := Nat.lt_div_mul_add (a := q) (b := g) hg_pos; linarith
        have hltR : (q : ℝ) < (((q / g : ℕ) : ℝ) + 1) * (g : ℝ) := by exact_mod_cast hlt
        rwa [div_lt_iff₀ hgR]
      have hY_eq : α * ((q : ℝ) / (g : ℝ)) ^ 2 = (T : ℝ) / ((g * g : ℕ) : ℝ) := by
        dsimp [α]; push_cast; field_simp
      have hY1 : α * ((q : ℝ) / (g : ℝ)) ^ 2 - 1 < ((T / (g * g) : ℕ) : ℝ) := by
        rw [hY_eq]
        have hlt : T < (T / (g * g) + 1) * (g * g) := by
          have := Nat.lt_div_mul_add (a := T) (b := g * g) (by positivity); linarith
        have hltR : (T : ℝ) < (((T / (g * g) : ℕ) : ℝ) + 1) * ((g * g : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity : (0 : ℝ) < ((g * g : ℕ) : ℝ))]
        linarith
      have hY2 : ((T / (g * g) : ℕ) : ℝ) ≤ α * ((q : ℝ) / (g : ℝ)) ^ 2 := by
        rw [hY_eq, le_div_iff₀ (by positivity : (0 : ℝ) < ((g * g : ℕ) : ℝ))]
        exact_mod_cast Nat.div_mul_le_self T (g * g)
      have hD := D_err_large hm10 hx1 hx2 ha1 ha2 hY1 hY2
      have hcalc : (8 / 10 : ℝ) * ((q : ℝ) / (g : ℝ)) + 46 = (8 / 10 : ℝ) * (q : ℝ) * (1 / (g : ℝ)) + 46 := by
        ring
      dsimp [errF]
      rw [← hcalc]
      exact hD
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have hcard : ((K0 + 1 - 1 : ℕ) : ℝ) = (K0 : ℝ) := by
      have : K0 + 1 - 1 = K0 := by omega
      rw [this]
    rw [hcard]
    have hharm := harmonic_sum_le K0 (by omega)
    nlinarith
  -- Bound the high-g sum (g ∈ Icc (K0 + 1) q => 1 ≤ q / g ≤ 9)
  have hsum_high : ∑ g ∈ Finset.Icc (K0 + 1) q, |errF g| ≤
      (7 / 2 : ℝ) * (q : ℝ) * (5 / 2 : ℝ) := by
    have hstep : ∀ g ∈ Finset.Icc (K0 + 1) q, |errF g| ≤ (7 / 2 : ℝ) * (q : ℝ) * ((1 : ℝ) / (g : ℝ)) := by
      intro g hg
      simp only [Finset.mem_Icc] at hg
      have hg_pos : 0 < g := by omega
      have hgR : (0 : ℝ) < g := by exact_mod_cast hg_pos
      have hm1 : 1 ≤ q / g := Nat.div_pos hg.2 hg_pos
      have hm9 : q / g ≤ 9 := by
        have hlt : q < 10 * g := by omega
        have hdiv : q / g < 10 := (Nat.div_lt_iff_lt_mul hg_pos).mpr (by linarith)
        omega
      have hx1 : ((q / g : ℕ) : ℝ) ≤ (q : ℝ) / (g : ℝ) :=
        (le_div_iff₀ hgR).mpr (by exact_mod_cast Nat.div_mul_le_self q g)
      have hx2 : (q : ℝ) / (g : ℝ) < ((q / g : ℕ) : ℝ) + 1 := by
        have hlt : q < (q / g + 1) * g := by
          have := Nat.lt_div_mul_add (a := q) (b := g) hg_pos; linarith
        have hltR : (q : ℝ) < (((q / g : ℕ) : ℝ) + 1) * (g : ℝ) := by exact_mod_cast hlt
        rwa [div_lt_iff₀ hgR]
      have hY_eq : α * ((q : ℝ) / (g : ℝ)) ^ 2 = (T : ℝ) / ((g * g : ℕ) : ℝ) := by
        dsimp [α]; push_cast; field_simp
      have hY1 : α * ((q : ℝ) / (g : ℝ)) ^ 2 - 1 < ((T / (g * g) : ℕ) : ℝ) := by
        rw [hY_eq]
        have hlt : T < (T / (g * g) + 1) * (g * g) := by
          have := Nat.lt_div_mul_add (a := T) (b := g * g) (by positivity); linarith
        have hltR : (T : ℝ) < (((T / (g * g) : ℕ) : ℝ) + 1) * ((g * g : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity : (0 : ℝ) < ((g * g : ℕ) : ℝ))]
        linarith
      have hY2 : ((T / (g * g) : ℕ) : ℝ) ≤ α * ((q : ℝ) / (g : ℝ)) ^ 2 := by
        rw [hY_eq, le_div_iff₀ (by positivity : (0 : ℝ) < ((g * g : ℕ) : ℝ))]
        exact_mod_cast Nat.div_mul_le_self T (g * g)
      have hD := D_err_small hm1 hm9 hx1 hx2 ha1 ha2 hY1 hY2
      have hcalc : (7 / 2 : ℝ) * ((q : ℝ) / (g : ℝ)) = (7 / 2 : ℝ) * (q : ℝ) * (1 / (g : ℝ)) := by ring
      dsimp [errF]
      rw [← hcalc]
      exact hD
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.mul_sum]
    have htail := harmonic_tail_le K0 q (by omega) hK0_le
    have hK0_pos : (0 : ℝ) < K0 := by exact_mod_cast (by omega : 0 < K0)
    have hqK0 : (q : ℝ) / (K0 : ℝ) ≤ 11 := by
      rw [div_le_iff₀ hK0_pos]
      have hnat : q ≤ 11 * K0 := by omega
      exact_mod_cast hnat
    have hlog11 : Real.log ((q : ℝ) / (K0 : ℝ)) ≤ 5 / 2 :=
      (Real.log_le_log (div_pos hq_pos hK0_pos) hqK0).trans log_constants.2.1.le
    nlinarith
  -- Final assembly: compare total error against F_neg_bound * q^2
  have hK0_leR : (K0 : ℝ) ≤ (q : ℝ) / 10 := by
    have : 10 * K0 ≤ q := by omega
    have hR : (10 : ℝ) * (K0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
    linarith
  have hlogK0 : Real.log (K0 : ℝ) ≤ Real.log (q : ℝ) - 2 := by
    have hK0_pos : (0 : ℝ) < K0 := by exact_mod_cast (by omega : 0 < K0)
    have h1 := Real.log_le_log hK0_pos hK0_leR
    rw [Real.log_div hq_pos.ne' (by norm_num)] at h1
    linarith [log_constants.2.2]
  have hlog_q : Real.log (q : ℝ) ≤ 9 + (q : ℝ) / 20000 := by
    have hsp : Real.log (q : ℝ) = Real.log (20000 : ℝ) + Real.log ((q : ℝ) / 20000) := by
      rw [Real.log_div hq_pos.ne' (by norm_num)]; ring
    have hup := Real.log_le_sub_one_of_pos (div_pos hq_pos (by norm_num : (0 : ℝ) < 20000))
    linarith [log_constants.1]
  have hF := F_neg_bound ha1 ha2 hS1 hS2
  have hfinalR : 3 * (countN q T : ℝ) ≤ (T : ℝ) := by
    have herr_abs : (3 * (countN q T : ℝ) - (T : ℝ) + (11 / 10 : ℝ)) -
        ((3 * α * Real.log (1 / α) * Smu + 2 * α * (3 * α - 2)) * (q : ℝ) ^ 2 - (3 * α - 2)) ≤
        (8 / 10 : ℝ) * (q : ℝ) * (Real.log (K0 : ℝ) + 1) + 46 * (K0 : ℝ) +
        (7 / 2 : ℝ) * (q : ℝ) * (5 / 2 : ℝ) := by
      have h1 := (abs_le.mp (herr_split)).2
      linarith
    have hmain_neg : (3 * α * Real.log (1 / α) * Smu + 2 * α * (3 * α - 2)) * (q : ℝ) ^ 2 ≤
        -(116 / 100000 : ℝ) * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hF (sq_nonneg _)
    nlinarith only [herr_abs, hmain_neg, hlogK0, hlog_q, hK0_leR, hqR, ha1, ha2]
  exact_mod_cast hfinalR

end A262669H4

theorem OMA.solution : OMA.R_oeis_a262669_R2.H4 := by
  intro q hq
  have hq1 : 1 ≤ q := by omega
  rw [A262669H4.a_add_e_add_c_eq q hq1, A262669H4.a_add_e_eq q hq1]
  exact A262669H4.main_count_ineq hq
