import OMAReductions.R_oeis_a262669_R2

/-!
# Proof of OEIS A262669.R2.H2

For every `q ≥ 10^53`, `a (q - 1) < a q`, where `a n` counts adjacent Farey pairs in `F_n`
whose gap exceeds the average `1 / T(n)`.
-/

namespace OMA.Proof_oeis_a262669_R2_H2

open Finset OMA.S_oeis_a262669

-- ## Section 1: Farey denominator bijection and exact step inequality

private def fareyPairs (q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 q) ×ˢ (Finset.Icc 1 q)).filter fun bd =>
    Nat.Coprime bd.1 bd.2 ∧ q < bd.1 + bd.2

private def totSum (q : ℕ) : ℕ := ∑ m ∈ Finset.Icc 1 q, Nat.totient m

private def coprimeCount (q X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun b => Nat.Coprime b q).card

private def stripSet (q T H : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (q - 1)) ×ˢ (Finset.Icc 1 (q - 1))).filter fun p =>
    Nat.Coprime p.1 p.2 ∧ T ≤ p.1 * p.2 ∧ p.1 * p.2 < T + H

private lemma mem_farey_iff (q : ℕ) (_hq : 1 ≤ q) (x : ℚ) :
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

private lemma farey_adj_det {q : ℕ} (hq : 1 ≤ q) {x y : ℚ} (hxy : (x, y) ∈ adjPairs q) :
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
      push_cast; linarith
    have hmy : m < y := by
      rw [← Rat.num_div_den y]
      change ((a + c : ℤ) : ℚ) / ((b + d : ℕ) : ℚ) < (c : ℚ) / (d : ℚ)
      rw [div_lt_div_iff₀ (by exact_mod_cast hbd_pos) (by exact_mod_cast hd_pos)]
      have hdetQ : (0 : ℚ) < (c : ℚ) * b - (a : ℚ) * d := by exact_mod_cast hdet_pos
      push_cast; linarith
    exact hno m hmF ⟨hxm, hmy⟩
  have hcop : Int.gcd a (b : ℤ) = 1 := x.reduced
  have hbez := Int.gcd_eq_gcd_ab a (b : ℤ)
  rw [hcop] at hbez
  simp only [Nat.cast_one] at hbez
  set v1 : ℤ := -Int.gcdA a (b : ℤ)
  set u1 : ℤ := Int.gcdB a (b : ℤ)
  have huv1 : (b : ℤ) * u1 - a * v1 = 1 := by dsimp [u1, v1]; linarith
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
  have huv0 : (b : ℤ) * u0 - a * v0 = 1 := by dsimp [u0, v0]; linear_combination huv1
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
          congr 1; exact_mod_cast hv0cast.symm
        rw [this]; exact Int.ofNat_dvd.mp (Rat.den_dvd u0 v0.toNat)
      exact (Nat.le_of_dvd (by omega) hdiv).trans (by omega)
  have hxz : x < z := by
    rw [← Rat.num_div_den x]
    change (a : ℚ) / (b : ℚ) < (u0 : ℚ) / (v0 : ℚ)
    rw [div_lt_div_iff₀ (by exact_mod_cast hb_pos) (by exact_mod_cast hv0_pos)]
    have : (b : ℚ) * (u0 : ℚ) - (a : ℚ) * (v0 : ℚ) = 1 := by exact_mod_cast huv0
    linarith
  have hyz : y ≤ z := by
    by_contra hzy; push Not at hzy; exact hno z hzF ⟨hxz, hzy⟩
  have hyz_int : c * v0 ≤ u0 * (d : ℤ) := by
    rw [← Rat.num_div_den y] at hyz
    change (c : ℚ) / (d : ℚ) ≤ (u0 : ℚ) / (v0 : ℚ) at hyz
    exact_mod_cast (div_le_div_iff₀ (by exact_mod_cast hd_pos) (by exact_mod_cast hv0_pos)).mp hyz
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

private lemma farey_adj_gap {q : ℕ} (hq : 1 ≤ q) {x y : ℚ} (hxy : (x, y) ∈ adjPairs q) :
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

private lemma div_den_of_coprime {n : ℤ} {d : ℕ} (hd : 0 < d) (hcop : Int.gcd n (d : ℤ) = 1) :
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

private lemma fareyPairs_to_adj {q : ℕ} (hq : 1 ≤ q) {b d : ℕ} (hbd : (b, d) ∈ fareyPairs q) :
    ∃! p : ℚ × ℚ, p ∈ adjPairs q ∧ p.1.den = b ∧ p.2.den = d := by
  unfold fareyPairs at hbd
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hbd
  obtain ⟨⟨⟨hb1, hbq⟩, ⟨hd1, hdq⟩⟩, hcop, hsum⟩ := hbd
  have hbez := Int.gcd_eq_gcd_ab (d : ℤ) (b : ℤ)
  have hgcd : Int.gcd (d : ℤ) (b : ℤ) = 1 := by rw [Int.gcd_comm]; exact_mod_cast hcop
  rw [hgcd] at hbez
  simp only [Nat.cast_one] at hbez
  set a0 : ℤ := -Int.gcdA (d : ℤ) (b : ℤ)
  set aZ : ℤ := a0 % (b : ℤ)
  set t : ℤ := a0 / (b : ℤ)
  have haZ_b : 0 ≤ aZ ∧ aZ < (b : ℤ) :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hdm : (b : ℤ) * t + aZ = a0 := by dsimp [t, aZ]; exact Int.mul_ediv_add_emod a0 (b : ℤ)
  set cZ : ℤ := Int.gcdB (d : ℤ) (b : ℤ) - t * (d : ℤ)
  have hdet : cZ * (b : ℤ) - aZ * (d : ℤ) = 1 := by
    dsimp [cZ, a0] at hdm ⊢; linear_combination -hbez - (d : ℤ) * hdm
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
        exact_mod_cast (div_lt_div_iff₀ (by exact_mod_cast (by omega : 0 < b)) hv_pos).mp hxz
      have h2 : z.num * (d : ℤ) < cZ * (z.den : ℤ) := by
        rw [← Rat.num_div_den z] at hzy
        exact_mod_cast (div_lt_div_iff₀ hv_pos (by exact_mod_cast (by omega : 0 < d))).mp hzy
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
  obtain ⟨m, hm⟩ := hcop_bd.dvd_of_dvd_mul_right hdvd
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (b : ℤ) * m ≤ -(b : ℤ) := by nlinarith
      omega
    · have : (b : ℤ) ≤ (b : ℤ) * m := by nlinarith
      omega
  have ha_eq : x'.num = aZ := by rw [hm0, mul_zero] at hm; omega
  have hc_eq : y'.num = cZ := by
    have : (y'.num - cZ) * (b : ℤ) = 0 := by rw [ha_eq] at hdet'; linarith
    rcases mul_eq_zero.mp this with h1 | h2 <;> omega
  ext
  · rw [← Rat.num_div_den x', hx'b, ha_eq]
  · rw [← Rat.num_div_den y', hy'd, hc_eq]

private lemma totSum_pos {q : ℕ} (hq : 1 ≤ q) : 0 < totSum q := by
  unfold totSum
  have h1 : 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨le_rfl, hq⟩
  have hle : Nat.totient 1 ≤ ∑ m ∈ Finset.Icc 1 q, Nat.totient m :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1
  simp at hle
  omega

private lemma totSum_succ (n : ℕ) : totSum (n + 1) = totSum n + Nat.totient (n + 1) := by
  unfold totSum
  have h : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp), add_comm]

private lemma a_eq_card_fareyPairs (q : ℕ) (hq : 1 ≤ q) :
    a q = ((fareyPairs q).filter fun bd => bd.1 * bd.2 < totSum q).card := by
  unfold a
  have hTpos : (0 : ℚ) < (totSum q : ℚ) := by exact_mod_cast totSum_pos hq
  refine Finset.card_bij (fun p _ => (p.1.den, p.2.den)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    have ⟨hgap, hfp⟩ := farey_adj_gap hq hp.1
    refine ⟨hfp, ?_⟩
    have hlt : avg q < 1 / ((p.1.den : ℚ) * (p.2.den : ℚ)) := hgap ▸ hp.2
    unfold avg at hlt
    change 1 / (totSum q : ℚ) < 1 / ((p.1.den : ℚ) * (p.2.den : ℚ)) at hlt
    have hbd_pos : (0 : ℚ) < (p.1.den : ℚ) * (p.2.den : ℚ) := by
      exact mul_pos (by exact_mod_cast p.1.den_pos) (by exact_mod_cast p.2.den_pos)
    rw [one_div_lt_one_div hTpos hbd_pos] at hlt
    exact_mod_cast hlt
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter] at hp1 hp2
    have hbd := (farey_adj_gap hq hp1.1).2
    obtain ⟨_, _, huniq⟩ := fareyPairs_to_adj hq hbd
    exact (huniq p1 ⟨hp1.1, rfl, rfl⟩).trans (huniq p2 ⟨hp2.1, (Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩).symm
  · intro bd hbd
    simp only [Finset.mem_filter] at hbd
    obtain ⟨p, ⟨hp_adj, hp1, hp2⟩, _⟩ := fareyPairs_to_adj hq hbd.1
    refine ⟨p, Finset.mem_filter.mpr ⟨hp_adj, ?_⟩, Prod.ext hp1 hp2⟩
    have ⟨hgap, _⟩ := farey_adj_gap hq hp_adj
    rw [hgap, hp1, hp2]
    unfold avg
    change 1 / (totSum q : ℚ) < 1 / ((bd.1 : ℚ) * (bd.2 : ℚ))
    have hbd_pos : (0 : ℚ) < (bd.1 : ℚ) * (bd.2 : ℚ) := by
      have hm := hbd.1
      unfold fareyPairs at hm
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hm
      exact mul_pos (by exact_mod_cast (by omega : 0 < bd.1)) (by exact_mod_cast (by omega : 0 < bd.2))
    rw [one_div_lt_one_div hTpos hbd_pos]
    exact_mod_cast hbd.2

private lemma coprimeCount_eq_totient {q : ℕ} (hq : 2 ≤ q) :
    coprimeCount q (q - 1) = Nat.totient q := by
  unfold coprimeCount
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun x _ => x) ?_ (fun _ _ _ _ h => h) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2.symm⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hx ⊢
    have hxpos : 1 ≤ x := by
      by_contra h0
      have hx0 : x = 0 := by omega
      subst hx0
      have := hx.2
      simp only [Nat.coprime_zero_right] at this
      omega
    exact ⟨x, ⟨⟨hxpos, by omega⟩, hx.2.symm⟩, rfl⟩

private lemma a_step_ineq {q : ℕ} (hq : 2 ≤ q) (hT : q ^ 2 < 4 * totSum (q - 1))
    (hX : (totSum q - 1) / q ≤ q - 1) :
    a (q - 1) + 2 * coprimeCount q ((totSum q - 1) / q) +
        (stripSet q (totSum (q - 1)) (Nat.totient q)).card ≤
      a q + Nat.totient q := by
  set T := totSum (q - 1)
  set H := Nat.totient q
  set T' := totSum q
  have hT'_eq : T' = T + H := by
    have hq1 : q - 1 + 1 = q := by omega
    simpa [T', T, H, hq1] using totSum_succ (q - 1)
  have hT_pos : 0 < T := totSum_pos (by omega)
  have hH_pos : 0 < H := Nat.totient_pos.mpr (by omega)
  set X := (T' - 1) / q
  rw [a_eq_card_fareyPairs (q - 1) (by omega), a_eq_card_fareyPairs q (by omega)]
  set Lprev := (fareyPairs (q - 1)).filter fun bd => bd.1 * bd.2 < T
  set Lcur := (fareyPairs q).filter fun bd => bd.1 * bd.2 < T'
  set Sdrop := Lprev.filter fun bd => bd.1 + bd.2 = q
  set Skeep := Lprev.filter fun bd => bd.1 + bd.2 ≠ q
  set SnewL := ((Finset.Icc 1 X).filter fun b => Nat.Coprime b q).image (fun b => (b, q))
  set SnewR := ((Finset.Icc 1 X).filter fun b => Nat.Coprime b q).image (fun b => (q, b))
  set Sstr := stripSet q T H
  have hprev_split : Lprev.card = Skeep.card + Sdrop.card := by
    have := Finset.card_filter_add_card_filter_not (s := Lprev) (p := fun bd => bd.1 + bd.2 ≠ q)
    simpa [Skeep, Sdrop] using this.symm
  have hdrop_le : Sdrop.card ≤ H := by
    change Sdrop.card ≤ Nat.totient q
    rw [← coprimeCount_eq_totient hq]
    unfold coprimeCount
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Sdrop, Lprev, fareyPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      rcases hp with ⟨⟨⟨⟨⟨hb1, hbq⟩, ⟨_, _⟩⟩, hcop, _⟩, _⟩, hsum⟩
      refine ⟨⟨hb1, hbq⟩, ?_⟩
      have h1 : Nat.Coprime p.1 (p.1 + p.2) := by
        simpa [Nat.coprime_self_add_right] using hcop
      rwa [hsum] at h1
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, Sdrop, Finset.mem_filter] at hp1 hp2
      ext
      · exact heq
      · omega
  have hnewL_card : SnewL.card = coprimeCount q X := by
    unfold SnewL coprimeCount
    exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
  have hnewR_card : SnewR.card = coprimeCount q X := by
    unfold SnewR coprimeCount
    exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  have hsub_keep : Skeep ⊆ Lcur := by
    intro p hp
    simp only [Skeep, Lprev, Lcur, fareyPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    rcases hp with ⟨⟨⟨⟨⟨hb1, hbq⟩, ⟨hd1, hdq⟩⟩, hcop, hsum⟩, hprod⟩, hne⟩
    exact ⟨⟨⟨⟨hb1, by omega⟩, ⟨hd1, by omega⟩⟩, hcop, by omega⟩, by omega⟩
  have hsub_newL : SnewL ⊆ Lcur := by
    intro p hp
    simp only [SnewL, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨b, ⟨⟨hb1, hbX⟩, hbc⟩, rfl⟩ := hp
    simp only [Lcur, fareyPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hbq : b * q < T' := by
      have : b * q ≤ X * q := Nat.mul_le_mul_right q hbX
      have : X * q ≤ T' - 1 := Nat.div_mul_le_self (T' - 1) q
      omega
    exact ⟨⟨⟨⟨hb1, by omega⟩, ⟨by omega, le_rfl⟩⟩, hbc, by omega⟩, hbq⟩
  have hsub_newR : SnewR ⊆ Lcur := by
    intro p hp
    simp only [SnewR, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨b, ⟨⟨hb1, hbX⟩, hbc⟩, rfl⟩ := hp
    simp only [Lcur, fareyPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hqb : q * b < T' := by
      have : q * b ≤ q * X := Nat.mul_le_mul_left q hbX
      have : q * X ≤ T' - 1 := by rw [mul_comm]; exact Nat.div_mul_le_self (T' - 1) q
      omega
    exact ⟨⟨⟨⟨by omega, le_rfl⟩, ⟨hb1, by omega⟩⟩, hbc.symm, by omega⟩, hqb⟩
  have hsub_str : Sstr ⊆ Lcur := by
    intro p hp
    simp only [Sstr, stripSet, Lcur, fareyPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    have hsum : q < p.1 + p.2 := by
      have h4 : 4 * (p.1 * p.2) ≤ (p.1 + p.2) ^ 2 := by
        have hZ : (4 : ℤ) * ((p.1 : ℤ) * (p.2 : ℤ)) ≤ ((p.1 : ℤ) + (p.2 : ℤ)) ^ 2 := by
          nlinarith [sq_nonneg ((p.1 : ℤ) - (p.2 : ℤ))]
        exact_mod_cast hZ
      have hsq : q ^ 2 < (p.1 + p.2) ^ 2 := by omega
      nlinarith
    exact ⟨⟨⟨⟨hp.1.1.1, by omega⟩, ⟨hp.1.2.1, by omega⟩⟩, hp.2.1, hsum⟩, by omega⟩
  have hd_keep_newL : Disjoint Skeep SnewL := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Skeep, Lprev, fareyPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1
    simp only [SnewL, Finset.mem_image] at hp2
    obtain ⟨_, _, rfl⟩ := hp2; omega
  have hd_keep_newR : Disjoint Skeep SnewR := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Skeep, Lprev, fareyPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1
    simp only [SnewR, Finset.mem_image] at hp2
    obtain ⟨_, _, rfl⟩ := hp2; omega
  have hd_keep_str : Disjoint Skeep Sstr := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Skeep, Lprev, Finset.mem_filter] at hp1
    simp only [Sstr, stripSet, Finset.mem_filter] at hp2
    omega
  have hd_newL_newR : Disjoint SnewL SnewR := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [SnewL, SnewR, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
    obtain ⟨b1, ⟨⟨_, hb1X⟩, _⟩, rfl⟩ := hp1
    obtain ⟨b2, ⟨⟨_, hb2X⟩, _⟩, heq⟩ := hp2
    have := (Prod.mk.inj heq).1; omega
  have hd_newL_str : Disjoint SnewL Sstr := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [SnewL, Finset.mem_image] at hp1
    simp only [Sstr, stripSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp2
    obtain ⟨_, _, rfl⟩ := hp1; omega
  have hd_newR_str : Disjoint SnewR Sstr := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [SnewR, Finset.mem_image] at hp1
    simp only [Sstr, stripSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp2
    obtain ⟨_, _, rfl⟩ := hp1; omega
  have hunion_sub : Skeep ∪ (SnewL ∪ (SnewR ∪ Sstr)) ⊆ Lcur :=
    Finset.union_subset hsub_keep (Finset.union_subset hsub_newL (Finset.union_subset hsub_newR hsub_str))
  have hcard_le := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd_keep_newL, Finset.disjoint_union_right.mpr ⟨hd_keep_newR, hd_keep_str⟩⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd_newL_newR, hd_newL_str⟩),
      Finset.card_union_of_disjoint hd_newR_str,
      hnewL_card, hnewR_card] at hcard_le
  omega

-- ## Section 2: Elementary totient, prime-factor, and totSum bounds

private lemma pow_seven_le_pred_pow_eight {p : ℕ} (hp : 7 ≤ p) : p ^ 7 ≤ (p - 1) ^ 8 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 7 := ⟨p - 7, by omega⟩
  have h : (m + 7 - 1) ^ 8 = (m + 7) ^ 7 +
      (m ^ 8 + 47 * m ^ 7 + 959 * m ^ 6 + 11067 * m ^ 5 + 78715 * m ^ 4 +
       351421 * m ^ 3 + 953421 * m ^ 2 + 1415945 * m + 856073) := by
    have : m + 7 - 1 = m + 6 := by omega
    rw [this]; ring
  omega

private lemma factor_out_prime (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    ∃ k m : ℕ, 1 ≤ m ∧ n = p ^ k * m ∧ Nat.Coprime (p ^ k) m ∧ ¬ p ∣ m := by
  let k := n.factorization p
  let m := n / p ^ k
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  have hnm : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
  have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
  have hndvd : ¬ p ∣ m := by
    intro hpm
    have h1' : p ^ (k + 1) ∣ n := by
      rw [hnm, pow_succ]; exact Nat.mul_dvd_mul_left (p ^ k) hpm
    have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1'
    omega
  exact ⟨k, m, hm_pos, hnm, (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k, hndvd⟩

private lemma totient_pow8_of_ge7 : ∀ n : ℕ, 1 ≤ n →
    (∀ p, p.Prime → p ∣ n → 7 ≤ p) → n ^ 7 ≤ (Nat.totient n) ^ 8 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hge7
    by_cases h1 : n = 1
    · subst h1; simp
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hp7 : 7 ≤ p := hge7 p hp hpn
      obtain ⟨k, m, hm_pos, hnm, hcop, hndvd⟩ := factor_out_prime p hp n hn
      have hk : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at hnm; exact hndvd (hnm ▸ hpn)
      have hpk_ge : 2 ≤ p ^ k := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
      have hm_lt : m < n := by
        have : 1 * m < p ^ k * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      have hm_ge7 : ∀ q, q.Prime → q ∣ m → 7 ≤ q := fun q hq hqm =>
        hge7 q hq (dvd_trans hqm ⟨p ^ k, by rw [mul_comm, ← hnm]⟩)
      have ihm : m ^ 7 ≤ (Nat.totient m) ^ 8 := ih m hm_lt hm_pos hm_ge7
      have hpk_ineq : (p ^ k) ^ 7 ≤ (Nat.totient (p ^ k)) ^ 8 := by
        rw [Nat.totient_prime_pow hp (by omega), mul_pow, ← pow_mul, ← pow_mul]
        have heq1 : k * 7 = 7 * (k - 1) + 7 := by omega
        have heq2 : (k - 1) * 8 = 8 * (k - 1) := by ring
        rw [heq1, pow_add, heq2]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos (by omega)) (pow_seven_le_pred_pow_eight hp7)
      rw [hnm, mul_pow, Nat.totient_mul hcop, mul_pow]
      exact Nat.mul_le_mul hpk_ineq ihm

private lemma totient_pow8_ge {q : ℕ} (hq : 1 ≤ q) :
    q ^ 7 ≤ 2304 * (Nat.totient q) ^ 8 := by
  obtain ⟨a, n1, hn1, hq1, hcop2, hnd2⟩ := factor_out_prime 2 Nat.prime_two q hq
  obtain ⟨b, n2, hn2, hn1_eq, hcop3, hnd3⟩ := factor_out_prime 3 Nat.prime_three n1 hn1
  obtain ⟨c, m, hm, hn2_eq, hcop5, hnd5⟩ := factor_out_prime 5 Nat.prime_five n2 hn2
  have hm_ge7 : ∀ p, p.Prime → p ∣ m → 7 ≤ p := by
    intro p hp hpm
    have hpm2 : p ∣ n2 := dvd_trans hpm ⟨5 ^ c, by rw [mul_comm, ← hn2_eq]⟩
    have hpm1 : p ∣ n1 := dvd_trans hpm2 ⟨3 ^ b, by rw [mul_comm, ← hn1_eq]⟩
    have hp2 : p ≠ 2 := fun h => hnd2 (h ▸ hpm1)
    have hp3 : p ≠ 3 := fun h => hnd3 (h ▸ hpm2)
    have hp5 : p ≠ 5 := fun h => hnd5 (h ▸ hpm)
    have hp_ge2 := hp.two_le
    by_contra hlt
    have : p = 4 ∨ p = 6 := by omega
    rcases this with rfl | rfl <;> exact absurd hp (by decide)
  have hm_ineq : m ^ 7 ≤ (Nat.totient m) ^ 8 := totient_pow8_of_ge7 m hm hm_ge7
  have h2_ineq : (2 ^ a) ^ 7 ≤ 128 * (Nat.totient (2 ^ a)) ^ 8 := by
    rcases a with _ | a
    · simp
    · rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos a)]
      have hsub1 : a + 1 - 1 = a := by omega
      have hsub2 : 2 - 1 = 1 := rfl
      rw [hsub1, hsub2, mul_one, ← pow_mul, ← pow_mul]
      rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
  have h3_ineq : (3 ^ b) ^ 7 ≤ 9 * (Nat.totient (3 ^ b)) ^ 8 := by
    rcases b with _ | b
    · simp
    · rw [Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos b), mul_pow, ← pow_mul, ← pow_mul]
      have heq : (b + 1) * 7 = 7 * b + 7 := by omega
      rw [heq, pow_add, mul_comm (3 ^ (7 * b))]
      have hpow : 3 ^ (7 * b) ≤ 3 ^ ((b + 1 - 1) * 8) := Nat.pow_le_pow_right (by omega) (by omega)
      have hc : 3 ^ 7 ≤ 9 * (3 - 1) ^ 8 := by norm_num
      calc 3 ^ 7 * 3 ^ (7 * b) ≤ (9 * (3 - 1) ^ 8) * 3 ^ ((b + 1 - 1) * 8) := Nat.mul_le_mul hc hpow
        _ = 9 * (3 ^ ((b + 1 - 1) * 8) * (3 - 1) ^ 8) := by ring
  have h5_ineq : (5 ^ c) ^ 7 ≤ 2 * (Nat.totient (5 ^ c)) ^ 8 := by
    rcases c with _ | c
    · simp
    · rw [Nat.totient_prime_pow Nat.prime_five (Nat.succ_pos c), mul_pow, ← pow_mul, ← pow_mul]
      have heq : (c + 1) * 7 = 7 * c + 7 := by omega
      rw [heq, pow_add, mul_comm (5 ^ (7 * c))]
      have hpow : 5 ^ (7 * c) ≤ 5 ^ ((c + 1 - 1) * 8) := Nat.pow_le_pow_right (by omega) (by omega)
      have hc : 5 ^ 7 ≤ 2 * (5 - 1) ^ 8 := by norm_num
      calc 5 ^ 7 * 5 ^ (7 * c) ≤ (2 * (5 - 1) ^ 8) * 5 ^ ((c + 1 - 1) * 8) := Nat.mul_le_mul hc hpow
        _ = 2 * (5 ^ ((c + 1 - 1) * 8) * (5 - 1) ^ 8) := by ring
  have htot_q : Nat.totient q = Nat.totient (2 ^ a) * (Nat.totient (3 ^ b) * (Nat.totient (5 ^ c) * Nat.totient m)) := by
    rw [hq1, Nat.totient_mul hcop2, hn1_eq, Nat.totient_mul hcop3, hn2_eq, Nat.totient_mul hcop5]
  rw [htot_q, hq1, hn1_eq, hn2_eq]
  simp only [mul_pow]
  calc (2 ^ a) ^ 7 * ((3 ^ b) ^ 7 * ((5 ^ c) ^ 7 * m ^ 7))
      ≤ (128 * (Nat.totient (2 ^ a)) ^ 8) * ((9 * (Nat.totient (3 ^ b)) ^ 8) *
          ((2 * (Nat.totient (5 ^ c)) ^ 8) * (Nat.totient m) ^ 8)) :=
        Nat.mul_le_mul h2_ineq (Nat.mul_le_mul h3_ineq (Nat.mul_le_mul h5_ineq hm_ineq))
    _ = 2304 * ((Nat.totient (2 ^ a)) ^ 8 * ((Nat.totient (3 ^ b)) ^ 8 *
          ((Nat.totient (5 ^ c)) ^ 8 * (Nat.totient m) ^ 8))) := by ring

private lemma two_pow_omega_sq_of_ge5 : ∀ n : ℕ, 1 ≤ n →
    (∀ p, p.Prime → p ∣ n → 5 ≤ p) → (2 ^ n.primeFactors.card) ^ 2 ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hge5
    by_cases h1 : n = 1
    · subst h1; simp
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hp5 : 5 ≤ p := hge5 p hp hpn
      obtain ⟨k, m, hm, hnm, hcop, hnd⟩ := factor_out_prime p hp n hn
      have hk : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at hnm
        exact hnd (hnm ▸ hpn)
      have hpk_ge : 5 ≤ p ^ k := by
        calc 5 ≤ p := hp5
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
      have hm_lt : m < n := by
        have : 1 * m < p ^ k * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      have ihm := ih m hm_lt hm (fun q hq hqm => hge5 q hq (dvd_trans hqm ⟨p ^ k, by rw [mul_comm, ← hnm]⟩))
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [hnm, Nat.primeFactors_mul (by positivity) (by omega), Nat.primeFactors_pow p (by omega), hp.primeFactors]
        simp
      have hp_not : p ∉ m.primeFactors := by
        intro hmem; exact hnd (Nat.dvd_of_mem_primeFactors hmem)
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not, pow_succ 2, mul_pow]
      calc (2 ^ m.primeFactors.card) ^ 2 * 2 ^ 2 ≤ m * p ^ k := Nat.mul_le_mul ihm (by omega)
        _ = n := by rw [mul_comm, ← hnm]

private lemma two_pow_omega_sq_le {q : ℕ} (hq : 1 ≤ q) :
    (2 ^ q.primeFactors.card) ^ 2 ≤ 4 * q := by
  obtain ⟨a, n1, hn1, hq1, hcop2, hnd2⟩ := factor_out_prime 2 Nat.prime_two q hq
  obtain ⟨b, m, hm, hn1_eq, hcop3, hnd3⟩ := factor_out_prime 3 Nat.prime_three n1 hn1
  have hm_ge5 : ∀ p, p.Prime → p ∣ m → 5 ≤ p := by
    intro p hp hpm
    have hpm1 : p ∣ n1 := dvd_trans hpm ⟨3 ^ b, by rw [mul_comm, ← hn1_eq]⟩
    have hp2 : p ≠ 2 := fun h => hnd2 (h ▸ hpm1)
    have hp3 : p ≠ 3 := fun h => hnd3 (h ▸ hpm)
    have := hp.two_le
    by_contra hlt
    have : p = 4 := by omega
    subst this; exact absurd hp (by decide)
  have ihm := two_pow_omega_sq_of_ge5 m hm hm_ge5
  have hcard : q.primeFactors.card = (2 ^ a).primeFactors.card + (3 ^ b).primeFactors.card + m.primeFactors.card := by
    have h1 : q.primeFactors = (2 ^ a).primeFactors ∪ n1.primeFactors := by
      rw [hq1]; exact Nat.primeFactors_mul (by positivity) (by omega)
    have h2 : n1.primeFactors = (3 ^ b).primeFactors ∪ m.primeFactors := by
      rw [hn1_eq]; exact Nat.primeFactors_mul (by positivity) (by omega)
    have hd1 : Disjoint (2 ^ a).primeFactors n1.primeFactors := Nat.Coprime.disjoint_primeFactors hcop2
    have hd2 : Disjoint (3 ^ b).primeFactors m.primeFactors := Nat.Coprime.disjoint_primeFactors hcop3
    rw [h1, Finset.card_union_of_disjoint hd1, h2, Finset.card_union_of_disjoint hd2]
    omega
  have h2a : (2 ^ (2 ^ a).primeFactors.card) ^ 2 ≤ 2 * 2 ^ a := by
    rcases a with _ | a
    · simp
    · rw [Nat.primeFactors_pow 2 (Nat.succ_ne_zero a), Nat.prime_two.primeFactors]
      simp only [Finset.card_singleton, pow_one]
      have : 2 ≤ 2 ^ (a + 1) := by calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have h3b : (2 ^ (3 ^ b).primeFactors.card) ^ 2 ≤ 2 * 3 ^ b := by
    rcases b with _ | b
    · simp
    · rw [Nat.primeFactors_pow 3 (Nat.succ_ne_zero b), Nat.prime_three.primeFactors]
      simp only [Finset.card_singleton, pow_one]
      have : 3 ≤ 3 ^ (b + 1) := by calc 3 = 3 ^ 1 := by simp
        _ ≤ 3 ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  rw [hcard, pow_add, pow_add, mul_pow, mul_pow, hq1, hn1_eq]
  calc (2 ^ (2 ^ a).primeFactors.card) ^ 2 * (2 ^ (3 ^ b).primeFactors.card) ^ 2 *
        (2 ^ m.primeFactors.card) ^ 2
      ≤ (2 * 2 ^ a) * (2 * 3 ^ b) * m := Nat.mul_le_mul (Nat.mul_le_mul h2a h3b) ihm
    _ = 4 * (2 ^ a * (3 ^ b * m)) := by ring

private lemma card_Icc_one (m : ℕ) : (Finset.Icc 1 m).card = m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h, Finset.card_insert_of_notMem (by simp only [Finset.mem_Icc]; omega), ih]

private lemma card_filter_dvd_Icc (X d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 X).filter fun b => d ∣ b).card = X / d := by
  have hbij : ((Finset.Icc 1 X).filter fun b => d ∣ b).card = (Finset.Icc 1 (X / d)).card := by
    refine Finset.card_bij (fun b _ => b / d) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      obtain ⟨k, rfl⟩ := hb.2
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hb
        · exact hpos
      rw [Nat.mul_div_cancel_left k (by omega)]
      exact ⟨hk_pos, Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact hb.1.2)⟩
    · intro b1 hb1 b2 hb2 heq
      simp only [Finset.mem_filter] at hb1 hb2
      rw [← Nat.mul_div_cancel' hb1.2, ← Nat.mul_div_cancel' hb2.2, heq]
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right d k⟩,
        Nat.mul_div_cancel_left k (by omega)⟩
      calc d * k ≤ d * (X / d) := Nat.mul_le_mul_left d hk.2
        _ ≤ X := Nat.mul_div_le X d
  rw [hbij, card_Icc_one]

private lemma moebius_sum_divisors_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.moebius_mul_coe_zeta
  have h2 : ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n) =
      ((1 : ArithmeticFunction ℤ) n) := congrArg (fun f => f n) h
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d e =>
    (ArithmeticFunction.moebius d : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) e))] at h2
  have hlhs : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
      ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d)) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) := by
    apply Finset.sum_congr rfl
    intro d hd
    have hnd : n / d ≠ 0 := ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1)
      (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)))
    simp [ArithmeticFunction.zeta_apply, hnd]
  rw [hlhs, ArithmeticFunction.one_apply] at h2
  exact h2

private lemma totient_eq_sum_moebius_mul_div (m : ℕ) (hm : 1 ≤ m) :
    (Nat.totient m : ℤ) = ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) * ((m / d : ℕ) : ℤ) := by
  have h1 : ∀ d ∈ m.divisors, ((m / d : ℕ) : ℤ) = ∑ k ∈ (m / d).divisors, (Nat.totient k : ℤ) := by
    intro d _; exact_mod_cast (Nat.sum_totient (m / d)).symm
  have hstep1 : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) * ((m / d : ℕ) : ℤ) =
      ∑ d ∈ m.divisors, ∑ k ∈ m.divisors,
        if d * k ∣ m then (ArithmeticFunction.moebius d : ℤ) * (Nat.totient k : ℤ) else 0 := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [h1 d hd, Finset.mul_sum, ← Finset.sum_filter]
    congr 1; ext k
    simp only [Nat.mem_divisors, Finset.mem_filter]
    have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
    constructor
    · rintro ⟨hkd, _⟩
      have hdk : d * k ∣ m := by
        obtain ⟨r, hr⟩ := hkd
        refine ⟨r, ?_⟩
        calc m = d * (m / d) := (Nat.mul_div_cancel' hdm).symm
          _ = d * (k * r) := by rw [hr]
          _ = d * k * r := (mul_assoc _ _ _).symm
      exact ⟨⟨dvd_trans (dvd_mul_left k d) hdk, by omega⟩, hdk⟩
    · rintro ⟨_, hdk⟩
      refine ⟨?_, ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hdm) hd_pos)⟩
      obtain ⟨r, hr⟩ := hdk
      refine ⟨r, ?_⟩
      have : d * (m / d) = d * (k * r) := by rw [Nat.mul_div_cancel' hdm, ← mul_assoc, hr]
      exact mul_left_cancel₀ hd_pos.ne' this
  rw [hstep1, Finset.sum_comm]
  have hstep2 : ∑ k ∈ m.divisors, ∑ d ∈ m.divisors,
      (if d * k ∣ m then (ArithmeticFunction.moebius d : ℤ) * (Nat.totient k : ℤ) else 0) =
      ∑ k ∈ m.divisors, (Nat.totient k : ℤ) * (if m / k = 1 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ∣ m := (Nat.mem_divisors.mp hk).1
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkm (by omega)
    have hmk_pos : 1 ≤ m / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkm) hk_pos
    rw [← moebius_sum_divisors_eq (m / k) hmk_pos, Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : m.divisors.filter (fun d => d * k ∣ m) = (m / k).divisors := by
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hdk⟩
        refine ⟨?_, by omega⟩
        obtain ⟨r, hr⟩ := hdk
        refine ⟨r, ?_⟩
        have : k * (m / k) = k * (d * r) := by rw [Nat.mul_div_cancel' hkm]; linarith
        exact mul_left_cancel₀ hk_pos.ne' this
      · rintro ⟨hdmk, _⟩
        have hdk : d * k ∣ m := by
          obtain ⟨r, hr⟩ := hdmk
          refine ⟨r, ?_⟩
          have := Nat.mul_div_cancel' hkm
          rw [hr] at this; linarith
        exact ⟨⟨dvd_trans (dvd_mul_right d k) hdk, by omega⟩, hdk⟩
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro d _; ring
  rw [hstep2, Finset.sum_eq_single m]
  · simp [Nat.div_self (by omega : 0 < m)]
  · intro k hk hne
    have hkm := (Nat.mem_divisors.mp hk).1
    have hkle := Nat.le_of_dvd (by omega) hkm
    have hlt : k < m := lt_of_le_of_ne hkle hne
    have hmk : m / k ≠ 1 := by
      intro heq
      have := Nat.mul_div_cancel' hkm
      rw [heq, mul_one] at this; omega
    simp [hmk]
  · intro hm_not; exact absurd (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩) hm_not

private lemma sum_moebius_abs_divisors (q : ℕ) (hq : 1 ≤ q) :
    ∑ d ∈ q.divisors, |(ArithmeticFunction.moebius d : ℝ)| = (2 : ℝ) ^ q.primeFactors.card := by
  have hval : ∀ d ∈ q.divisors, |(ArithmeticFunction.moebius d : ℝ)| = if Squarefree d then 1 else 0 := by
    intro d _
    by_cases hs : Squarefree d
    · rw [if_pos hs, ArithmeticFunction.moebius_apply_of_squarefree hs]
      simp [abs_pow]
    · rw [if_neg hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
      simp
  rw [Finset.sum_congr rfl hval, Finset.sum_boole]
  have hcard : (q.divisors.filter Squarefree).card = (q.primeFactors.powerset).card := by
    refine Finset.card_bij (fun d _ => d.primeFactors) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_powerset] at hd ⊢
      exact Nat.primeFactors_mono hd.1.1 (by omega)
    · intro d1 hd1 d2 hd2 heq
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
      have h1 := Nat.prod_primeFactors_of_squarefree hd1.2
      have h2 := Nat.prod_primeFactors_of_squarefree hd2.2
      rw [← h1, ← h2, heq]
    · intro S hS
      simp only [Finset.mem_powerset] at hS
      let d := ∏ p ∈ S, p
      have hd_sf : Squarefree d := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro r hr
        by_contra hrr
        have hrS : r ∈ S := by
          have hrd : r ∣ d := dvd_trans (dvd_mul_left r r) hrr
          obtain ⟨p, hpS, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hrd
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (hS hpS)
          exact ((Nat.prime_dvd_prime_iff_eq hr hp_pr).mp hrp) ▸ hpS
        have hsplit : d = r * ∏ p ∈ S.erase r, p := (Finset.mul_prod_erase S id hrS).symm
        rw [hsplit] at hrr
        have hr_rest : r ∣ ∏ p ∈ S.erase r, p := (mul_dvd_mul_iff_left hr.ne_zero).mp hrr
        obtain ⟨p, hpE, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hr_rest
        have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (hS (Finset.mem_of_mem_erase hpE))
        exact (Finset.mem_erase.mp hpE).1 ((Nat.prime_dvd_prime_iff_eq hr hp_pr).mp hrp).symm
      have hd_dvd : d ∣ q :=
        dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id hS) (Nat.prod_primeFactors_dvd q)
      have hd_pf : d.primeFactors = S := by
        ext r
        simp only [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hr, hrd, _⟩
          obtain ⟨p, hpS, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hrd
          have hp_pr := Nat.prime_of_mem_primeFactors (hS hpS)
          exact ((Nat.prime_dvd_prime_iff_eq hr hp_pr).mp hrp) ▸ hpS
        · intro hrS
          have hr := Nat.prime_of_mem_primeFactors (hS hrS)
          refine ⟨hr, Finset.dvd_prod_of_mem id hrS, ?_⟩
          exact Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero
      exact ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩, hd_sf⟩, hd_pf⟩
  rw [hcard, Finset.card_powerset]
  simp

private lemma sum_moebius_div_eq_totient_div (q : ℕ) (hq : 1 ≤ q) :
    ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) = (Nat.totient q : ℝ) / (q : ℝ) := by
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [eq_div_iff hq_ne, Finset.sum_mul]
  have hterm : ∀ d ∈ q.divisors,
      (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * (q : ℝ) =
        ((ArithmeticFunction.moebius d : ℤ) * ((q / d : ℕ) : ℤ) : ℝ) := by
    intro d hd
    have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hd_ne : (d : ℝ) ≠ 0 := by
      have : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
      exact_mod_cast this
    have hqd : ((q / d : ℕ) : ℝ) * (d : ℝ) = (q : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hd_dvd
    have hmul : (ArithmeticFunction.moebius d : ℝ) * (q : ℝ) =
        ((ArithmeticFunction.moebius d : ℤ) * ((q / d : ℕ) : ℤ) : ℝ) * (d : ℝ) := by
      rw [Int.cast_natCast, mul_assoc, hqd]
    rw [div_mul_eq_mul_div, div_eq_iff hd_ne]
    exact hmul
  rw [Finset.sum_congr rfl hterm]
  have hZ := (totient_eq_sum_moebius_mul_div q hq).symm
  have hR := congrArg (Int.cast (R := ℝ)) hZ
  push_cast at hR
  exact hR

private lemma coprimeCount_ge (q X : ℕ) (hq : 1 ≤ q) :
    (X : ℝ) * (Nat.totient q : ℝ) / (q : ℝ) - (2 : ℝ) ^ q.primeFactors.card ≤
      (coprimeCount q X : ℝ) := by
  have hZ : (coprimeCount q X : ℤ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℤ) * ((X / d : ℕ) : ℤ) := by
    unfold coprimeCount
    have h1 : (((Finset.Icc 1 X).filter fun b => Nat.Coprime b q).card : ℤ) =
        ∑ b ∈ Finset.Icc 1 X, if Nat.gcd b q = 1 then (1 : ℤ) else 0 := by
      simp [Nat.Coprime, Finset.sum_boole]
    rw [h1]
    have h2 : ∀ b ∈ Finset.Icc 1 X,
        (if Nat.gcd b q = 1 then (1 : ℤ) else 0) =
          ∑ d ∈ (Nat.gcd b q).divisors, (ArithmeticFunction.moebius d : ℤ) := by
      intro b _
      have hg : 1 ≤ Nat.gcd b q := Nat.gcd_pos_of_pos_right b (by omega)
      exact (moebius_sum_divisors_eq _ hg).symm
    rw [Finset.sum_congr rfl h2]
    have h3 : ∀ b ∈ Finset.Icc 1 X,
        ∑ d ∈ (Nat.gcd b q).divisors, (ArithmeticFunction.moebius d : ℤ) =
          ∑ d ∈ q.divisors, if d ∣ b then (ArithmeticFunction.moebius d : ℤ) else 0 := by
      intro b _
      rw [← Finset.sum_filter]
      congr 1; ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hdb, hdq⟩, _⟩; exact ⟨⟨hdq, by omega⟩, hdb⟩
      · rintro ⟨⟨hdq, _⟩, hdb⟩
        exact ⟨⟨hdb, hdq⟩, ne_of_gt (Nat.gcd_pos_of_pos_right b (by omega))⟩
    rw [Finset.sum_congr rfl h3, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_dvd_Icc X d hd_pos, mul_comm]
  have hR : (coprimeCount q X : ℝ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((X / d : ℕ) : ℝ) := by
    have h1 := congrArg (Int.cast (R := ℝ)) hZ
    push_cast at h1
    exact h1
  rw [hR]
  have hmain : (X : ℝ) * (Nat.totient q : ℝ) / (q : ℝ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((X : ℝ) / (d : ℝ)) := by
    rw [mul_div_assoc, ← sum_moebius_div_eq_totient_div q hq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _; ring
  rw [hmain, ← sum_moebius_abs_divisors q hq]
  have hdiff :
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℝ) * ((X : ℝ) / (d : ℝ)) -
        (ArithmeticFunction.moebius d : ℝ) * ((X / d : ℕ) : ℝ)) ≤
      ∑ d ∈ q.divisors, |(ArithmeticFunction.moebius d : ℝ)| := by
    apply Finset.sum_le_sum
    intro d hd
    have hd_pos_nat : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
    have hfl1 : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self X d
    have hfl2 : (X : ℝ) / (d : ℝ) - ((X / d : ℕ) : ℝ) ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
      have hlt : X < (X / d + 1) * d := by
        have := Nat.lt_div_mul_add (a := X) (b := d) hd_pos_nat
        linarith
      have hltR : (X : ℝ) < ((X / d : ℕ) + 1) * (d : ℝ) := by exact_mod_cast hlt
      linarith
    have habs : |(X : ℝ) / (d : ℝ) - ((X / d : ℕ) : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]; exact hfl2
    calc (ArithmeticFunction.moebius d : ℝ) * ((X : ℝ) / (d : ℝ)) -
          (ArithmeticFunction.moebius d : ℝ) * ((X / d : ℕ) : ℝ)
        = (ArithmeticFunction.moebius d : ℝ) * ((X : ℝ) / (d : ℝ) - ((X / d : ℕ) : ℝ)) := by ring
      _ ≤ |(ArithmeticFunction.moebius d : ℝ) * ((X : ℝ) / (d : ℝ) - ((X / d : ℕ) : ℝ))| := le_abs_self _
      _ = |(ArithmeticFunction.moebius d : ℝ)| * |(X : ℝ) / (d : ℝ) - ((X / d : ℕ) : ℝ)| := abs_mul _ _
      _ ≤ |(ArithmeticFunction.moebius d : ℝ)| * 1 :=
        mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = |(ArithmeticFunction.moebius d : ℝ)| := mul_one _
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

private lemma harmonic_le_two_sqrt (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) + 1 := by
  let s := Nat.sqrt n
  have hs_pos : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_le : s ≤ n := Nat.sqrt_le_self n
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 s ∪ Finset.Icc (s + 1) n := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 s) (Finset.Icc (s + 1) n) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ d ∈ Finset.Icc 1 s, (1 : ℝ) / (d : ℝ) ≤ (s : ℝ) := by
    calc ∑ d ∈ Finset.Icc 1 s, (1 : ℝ) / (d : ℝ)
        ≤ ∑ _d ∈ Finset.Icc 1 s, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro d hd
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          exact div_le_one_of_le₀ this (by linarith)
      _ = (s : ℝ) := by simp
  have h2 : ∑ d ∈ Finset.Icc (s + 1) n, (1 : ℝ) / (d : ℝ) ≤ (s : ℝ) + 1 := by
    have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    calc ∑ d ∈ Finset.Icc (s + 1) n, (1 : ℝ) / (d : ℝ)
        ≤ ∑ _d ∈ Finset.Icc (s + 1) n, (1 : ℝ) / ((s : ℝ) + 1) := by
          apply Finset.sum_le_sum; intro d hd
          have hd_ge : (s : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          exact one_div_le_one_div_of_le hs1 hd_ge
      _ = ((Finset.Icc (s + 1) n).card : ℝ) / ((s : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (n : ℝ) / ((s : ℝ) + 1) := by
          apply div_le_div_of_nonneg_right _ hs1.le
          have hsub : Finset.Icc (s + 1) n ⊆ Finset.Icc 1 n := by
            intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
          have : (Finset.Icc (s + 1) n).card ≤ n := (Finset.card_le_card hsub).trans_eq (card_Icc_one n)
          exact_mod_cast this
      _ ≤ (s : ℝ) + 1 := by
          rw [div_le_iff₀ hs1]
          have hlt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
          have hltR : (n : ℝ) < ((s : ℝ) + 1) * ((s : ℝ) + 1) := by exact_mod_cast hlt
          linarith
  linarith

private lemma tail_inv_sq_le (D n : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Icc (D + 1) n, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 1 / (D : ℝ) := by
  by_cases hle : n ≤ D
  · have : Finset.Icc (D + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity
  · have hbound : ∑ d ∈ Finset.Icc (D + 1) n, (1 : ℝ) / ((d : ℝ) ^ 2) ≤
        ∑ d ∈ Finset.Icc (D + 1) n, ((1 : ℝ) / ((d : ℝ) - 1) - 1 / (d : ℝ)) := by
      apply Finset.sum_le_sum; intro d hd
      have hd2 : 2 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
      have hdR : (0 : ℝ) < (d : ℝ) := by positivity
      have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have hd1R : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      rw [div_sub_div _ _ hd1R.ne' hdR.ne', one_mul, mul_one, show (d : ℝ) - ((d : ℝ) - 1) = 1 by ring]
      exact one_div_le_one_div_of_le (mul_pos hd1R hdR) (by nlinarith)
    have htele : ∑ d ∈ Finset.Icc (D + 1) n, ((1 : ℝ) / ((d : ℝ) - 1) - 1 / (d : ℝ)) =
        1 / (D : ℝ) - 1 / (n : ℝ) := by
      have hn' : D + 1 ≤ n := by omega
      clear hle hbound
      induction n, hn' using Nat.le_induction with
      | base =>
        simp [Nat.cast_add, Nat.cast_one]
      | succ k hk ih =>
        have hIcc : Finset.Icc (D + 1) (k + 1) = insert (k + 1) (Finset.Icc (D + 1) k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; ring
    rw [htele] at hbound
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith

private lemma totSum_moebius_formula (n : ℕ) :
    (totSum n : ℤ) = ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℤ) *
      (((n / d) * (n / d + 1) / 2 : ℕ) : ℤ) := by
  unfold totSum
  have hphi : ∀ m ∈ Finset.Icc 1 n,
      (Nat.totient m : ℤ) = ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) * ((m / d : ℕ) : ℤ) :=
    fun m hm => totient_eq_sum_moebius_mul_div m (Finset.mem_Icc.mp hm).1
  push_cast
  rw [Finset.sum_congr rfl hphi]
  have hpad : ∀ m ∈ Finset.Icc 1 n,
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) * ((m / d : ℕ) : ℤ) =
        ∑ d ∈ Finset.Icc 1 n, if d ∣ m then (ArithmeticFunction.moebius d : ℤ) * ((m / d : ℕ) : ℤ) else 0 := by
    intro m hm
    rw [← Finset.sum_filter]
    congr 1; ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmn := (Finset.mem_Icc.mp hm).2
    constructor
    · rintro ⟨hdm, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdm (by omega), (Nat.le_of_dvd (by omega) hdm).trans hmn⟩, hdm⟩
    · rintro ⟨_, hdm⟩; exact ⟨hdm, by omega⟩
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  have hsum_k : ∑ m ∈ (Finset.Icc 1 n).filter (d ∣ ·), (m / d : ℕ) =
      ∑ k ∈ Finset.Icc 1 (n / d), k := by
    refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      obtain ⟨k, rfl⟩ := hm.2
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hm
        · exact hpos
      rw [Nat.mul_div_cancel_left k (by omega)]
      exact ⟨hk1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hm.1.2)⟩
    · intro m1 hm1 m2 hm2 heq
      simp only [Finset.mem_filter] at hm1 hm2
      rw [← Nat.mul_div_cancel' hm1.2, ← Nat.mul_div_cancel' hm2.2, heq]
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right d k⟩,
        Nat.mul_div_cancel_left k (by omega)⟩
      calc d * k ≤ d * (n / d) := Nat.mul_le_mul_left d hk.2
        _ ≤ n := Nat.mul_div_le n d
    · intro _ _; rfl
  have htri : ∑ k ∈ Finset.Icc 1 (n / d), k = (n / d) * (n / d + 1) / 2 := by
    have hgen : ∀ m : ℕ, 2 * ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ j ih =>
        have h : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        linarith
    have := hgen (n / d)
    omega
  exact_mod_cast hsum_k.trans htri

private def muSmall (d : ℕ) : ℤ :=
  if 1 ≤ d ∧ ¬ (4 ∣ d) ∧ ¬ (9 ∣ d) ∧ ¬ (25 ∣ d) ∧ ¬ (49 ∣ d) then
    (-1 : ℤ) ^ (((Finset.Icc 2 50).filter fun p => p.Prime ∧ p ∣ d).card)
  else 0

private lemma primeFactorsList_length_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactorsList.length = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_pr : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (hs_pr p hp).ne_zero
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hperm := Nat.perm_primeFactorsList_mul ha_pr.ne_zero hprod_ne
    rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime ha_pr, List.length_singleton,
      ih hs_pr, add_comm]

private lemma cardFactors_eq_card_primeFactors_of_sf {d : ℕ} (hs : Squarefree d) :
    ArithmeticFunction.cardFactors d = d.primeFactors.card := by
  rw [ArithmeticFunction.cardFactors_apply]
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
  exact primeFactorsList_length_prod_primes d.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp

private lemma moebius_eq_muSmall {d : ℕ} (hd1 : 1 ≤ d) (hd50 : d ≤ 50) :
    (ArithmeticFunction.moebius d : ℤ) = muSmall d := by
  have hsf : Squarefree d ↔ ¬ (4 ∣ d) ∧ ¬ (9 ∣ d) ∧ ¬ (25 ∣ d) ∧ ¬ (49 ∣ d) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using h 2 Nat.prime_two
      · simpa using h 3 Nat.prime_three
      · simpa using h 5 Nat.prime_five
      · simpa using h 7 (by decide)
    · rintro ⟨h4, h9, h25, h49⟩ p hp hpp
      have hp_le : p * p ≤ 50 := (Nat.le_of_dvd (by omega) hpp).trans hd50
      have hp2 := hp.two_le
      have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
        by_contra hnot
        have : p = 4 ∨ p = 6 ∨ 8 ≤ p := by omega
        rcases this with rfl | rfl | h8
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · nlinarith
      rcases hp_cases with rfl | rfl | rfl | rfl
      · exact h4 hpp
      · exact h9 hpp
      · exact h25 hpp
      · exact h49 hpp
  unfold muSmall
  by_cases hcond : ¬ (4 ∣ d) ∧ ¬ (9 ∣ d) ∧ ¬ (25 ∣ d) ∧ ¬ (49 ∣ d)
  · rw [if_pos ⟨hd1, hcond⟩]
    have hsq : Squarefree d := hsf.mpr hcond
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    congr 1
    rw [cardFactors_eq_card_primeFactors_of_sf hsq]
    congr 1
    ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hpd, _⟩
      exact ⟨⟨hp.two_le, (Nat.le_of_dvd (by omega) hpd).trans hd50⟩, hp, hpd⟩
    · rintro ⟨_, hp, hpd⟩; exact ⟨hp, hpd, by omega⟩
  · rw [if_neg (by tauto)]
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree (fun hs => hcond (hsf.mp hs))

private lemma sum_muSmall_int_bounds :
    607400 ≤ ∑ d ∈ Finset.Icc 1 50, muSmall d * ((1000000 / (d * d) : ℕ) : ℤ) ∧
    ∑ d ∈ Finset.Icc 1 50, muSmall d * ((1000000 / (d * d) : ℕ) : ℤ) ≤ 607600 := by
  decide

private lemma sum_muSmall_div_sq_bounds :
    (607 : ℝ) / 1000 ≤ ∑ d ∈ Finset.Icc 1 50, (muSmall d : ℝ) / ((d : ℝ) ^ 2) ∧
    ∑ d ∈ Finset.Icc 1 50, (muSmall d : ℝ) / ((d : ℝ) ^ 2) ≤ (608 : ℝ) / 1000 := by
  have hZ := sum_muSmall_int_bounds
  have hR1 : (607400 : ℝ) ≤ ∑ d ∈ Finset.Icc 1 50, (muSmall d : ℝ) * ((1000000 / (d * d) : ℕ) : ℝ) := by
    have hcast : ((∑ d ∈ Finset.Icc 1 50, muSmall d * ((1000000 / (d * d) : ℕ) : ℤ) : ℤ) : ℝ) =
        ∑ d ∈ Finset.Icc 1 50, (muSmall d : ℝ) * ((1000000 / (d * d) : ℕ) : ℝ) := by push_cast; rfl
    rw [← hcast]; exact_mod_cast hZ.1
  have hR2 : ∑ d ∈ Finset.Icc 1 50, (muSmall d : ℝ) * ((1000000 / (d * d) : ℕ) : ℝ) ≤ (607600 : ℝ) := by
    have hcast : ((∑ d ∈ Finset.Icc 1 50, muSmall d * ((1000000 / (d * d) : ℕ) : ℤ) : ℤ) : ℝ) =
        ∑ d ∈ Finset.Icc 1 50, (muSmall d : ℝ) * ((1000000 / (d * d) : ℕ) : ℝ) := by push_cast; rfl
    rw [← hcast]; exact_mod_cast hZ.2
  have herr : |∑ d ∈ Finset.Icc 1 50, (muSmall d : ℝ) * ((1000000 / (d * d) : ℕ) : ℝ) -
      1000000 * ∑ d ∈ Finset.Icc 1 50, (muSmall d : ℝ) / ((d : ℝ) ^ 2)| ≤ 50 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 50, ((muSmall d : ℝ) * ((1000000 / (d * d) : ℕ) : ℝ) -
            1000000 * ((muSmall d : ℝ) / ((d : ℝ) ^ 2)))|
        ≤ ∑ d ∈ Finset.Icc 1 50, |(muSmall d : ℝ) * ((1000000 / (d * d) : ℕ) : ℝ) -
            1000000 * ((muSmall d : ℝ) / ((d : ℝ) ^ 2))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 50, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro d hd
          have hd_pos : 0 < d * d := Nat.mul_pos (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).1
          have hd2R : (0 : ℝ) < (d : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hd_pos
          have hfac : (muSmall d : ℝ) * ((1000000 / (d * d) : ℕ) : ℝ) -
              1000000 * ((muSmall d : ℝ) / ((d : ℝ) ^ 2)) =
              (muSmall d : ℝ) * (((1000000 / (d * d) : ℕ) : ℝ) - 1000000 / ((d : ℝ) ^ 2)) := by ring
          rw [hfac, abs_mul]
          have hmu1 : |(muSmall d : ℝ)| ≤ 1 := by
            unfold muSmall; split_ifs <;> simp [abs_pow]
          have hfl1 : ((1000000 / (d * d) : ℕ) : ℝ) ≤ 1000000 / ((d : ℝ) ^ 2) := by
            rw [le_div_iff₀ hd2R, sq]; exact_mod_cast Nat.div_mul_le_self 1000000 (d * d)
          have hfl2 : 1000000 / ((d : ℝ) ^ 2) - ((1000000 / (d * d) : ℕ) : ℝ) ≤ 1 := by
            rw [sub_le_iff_le_add, div_le_iff₀ hd2R, sq]
            have hlt : 1000000 < (1000000 / (d * d) + 1) * (d * d) := by
              have := Nat.lt_div_mul_add (a := 1000000) (b := d * d) hd_pos; linarith
            have hltR : (1000000 : ℝ) < ((1000000 / (d * d) : ℕ) + 1) * ((d : ℝ) * (d : ℝ)) := by exact_mod_cast hlt
            linarith
          have habs : |((1000000 / (d * d) : ℕ) : ℝ) - 1000000 / ((d : ℝ) ^ 2)| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          calc |(muSmall d : ℝ)| * |((1000000 / (d * d) : ℕ) : ℝ) - 1000000 / ((d : ℝ) ^ 2)|
              ≤ 1 * 1 := mul_le_mul hmu1 habs (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = 50 := by simp
  have habs := abs_le.mp herr
  constructor <;> linarith

private lemma totSum_bounds {n : ℕ} (hn : 10 ^ 10 ≤ n) :
    293 * n ^ 2 ≤ 1000 * totSum n ∧ 1000 * totSum n ≤ 315 * n ^ 2 := by
  have h1 : (totSum n : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) *
        (((n / d) * (n / d + 1) / 2 : ℕ) : ℝ) := by
    have hZ := congrArg (Int.cast (R := ℝ)) (totSum_moebius_formula n)
    push_cast at hZ
    exact hZ
  have hterm_err : ∀ d ∈ Finset.Icc 1 n,
      |(((n / d) * (n / d + 1) / 2 : ℕ) : ℝ) - (n : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2)| ≤ (n : ℝ) / (d : ℝ) := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have heven : 2 ∣ (n / d) * (n / d + 1) := Nat.even_mul_succ_self (n / d) |>.two_dvd
    have hdiv2 : (((n / d) * (n / d + 1) / 2 : ℕ) : ℝ) =
        ((n / d : ℕ) : ℝ) * (((n / d : ℕ) : ℝ) + 1) / 2 := by
      have : ((n / d) * (n / d + 1) / 2 : ℕ) * 2 = (n / d) * (n / d + 1) := Nat.div_mul_cancel heven
      have hR : (((n / d) * (n / d + 1) / 2 : ℕ) : ℝ) * 2 = ((n / d : ℕ) : ℝ) * (((n / d : ℕ) : ℝ) + 1) := by
        exact_mod_cast this
      linarith
    rw [hdiv2]
    have hk_le : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdR]; exact_mod_cast Nat.div_mul_le_self n d
    have hk_ge : (n : ℝ) / (d : ℝ) - 1 ≤ ((n / d : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hdR]
      have hlt : n < (n / d + 1) * d := by
        have := Nat.lt_div_mul_add (a := n) (b := d) hd_pos; linarith
      exact_mod_cast hlt.le
    have hnd_nn : (0 : ℝ) ≤ (n : ℝ) / (d : ℝ) := by positivity
    have hsq_eq : (n : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) = ((n : ℝ) / (d : ℝ)) ^ 2 / 2 := by ring
    rw [hsq_eq, abs_le]
    constructor <;> nlinarith
  have hsum_err :
      |(totSum n : ℝ) - (n : ℝ) ^ 2 / 2 * ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) / ((d : ℝ) ^ 2)| ≤
        (n : ℝ) * (2 * (Nat.sqrt n : ℝ) + 1) := by
    rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius d : ℝ) * (((n / d) * (n / d + 1) / 2 : ℕ) : ℝ) -
            (n : ℝ) ^ 2 / 2 * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2))|
        ≤ ∑ d ∈ Finset.Icc 1 n, |(ArithmeticFunction.moebius d : ℝ) * (((n / d) * (n / d + 1) / 2 : ℕ) : ℝ) -
            (n : ℝ) ^ 2 / 2 * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 n, (n : ℝ) / (d : ℝ) := by
          apply Finset.sum_le_sum; intro d hd
          have hfac : (ArithmeticFunction.moebius d : ℝ) * (((n / d) * (n / d + 1) / 2 : ℕ) : ℝ) -
              (n : ℝ) ^ 2 / 2 * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) =
              (ArithmeticFunction.moebius d : ℝ) *
                ((((n / d) * (n / d + 1) / 2 : ℕ) : ℝ) - (n : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2)) := by ring
          rw [hfac, abs_mul]
          have hmu1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            by_cases hs : Squarefree d
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp [abs_pow]
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
          calc |(ArithmeticFunction.moebius d : ℝ)| * |(((n / d) * (n / d + 1) / 2 : ℕ) : ℝ) - (n : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2)|
              ≤ 1 * ((n : ℝ) / (d : ℝ)) := mul_le_mul hmu1 (hterm_err d hd) (abs_nonneg _) zero_le_one
            _ = (n : ℝ) / (d : ℝ) := one_mul _
      _ = (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
      _ ≤ (n : ℝ) * (2 * (Nat.sqrt n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_le_two_sqrt n (by omega)) (by positivity)
  have hsplit_mu : ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) / ((d : ℝ) ^ 2) =
      (∑ d ∈ Finset.Icc 1 50, (ArithmeticFunction.moebius d : ℝ) / ((d : ℝ) ^ 2)) +
      (∑ d ∈ Finset.Icc 51 n, (ArithmeticFunction.moebius d : ℝ) / ((d : ℝ) ^ 2)) := by
    have hU : Finset.Icc 1 n = Finset.Icc 1 50 ∪ Finset.Icc 51 n := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hD : Disjoint (Finset.Icc 1 50) (Finset.Icc 51 n) := by
      rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hU, Finset.sum_union hD]
  have hhead : (607 : ℝ) / 1000 ≤ ∑ d ∈ Finset.Icc 1 50, (ArithmeticFunction.moebius d : ℝ) / ((d : ℝ) ^ 2) ∧
      ∑ d ∈ Finset.Icc 1 50, (ArithmeticFunction.moebius d : ℝ) / ((d : ℝ) ^ 2) ≤ (608 : ℝ) / 1000 := by
    have heq : ∑ d ∈ Finset.Icc 1 50, (ArithmeticFunction.moebius d : ℝ) / ((d : ℝ) ^ 2) =
        ∑ d ∈ Finset.Icc 1 50, (muSmall d : ℝ) / ((d : ℝ) ^ 2) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdm := Finset.mem_Icc.mp hd
      have hm := moebius_eq_muSmall hdm.1 hdm.2
      rw [hm]
    rw [heq]
    exact sum_muSmall_div_sq_bounds
  have htail : |∑ d ∈ Finset.Icc 51 n, (ArithmeticFunction.moebius d : ℝ) / ((d : ℝ) ^ 2)| ≤ 1 / 50 := by
    calc |∑ d ∈ Finset.Icc 51 n, (ArithmeticFunction.moebius d : ℝ) / ((d : ℝ) ^ 2)|
        ≤ ∑ d ∈ Finset.Icc 51 n, |(ArithmeticFunction.moebius d : ℝ) / ((d : ℝ) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 51 n, (1 : ℝ) / ((d : ℝ) ^ 2) := by
          apply Finset.sum_le_sum; intro d _
          rw [abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
          have hmu1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            by_cases hs : Squarefree d
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp [abs_pow]
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
          exact div_le_div_of_nonneg_right hmu1 (sq_nonneg _)
      _ ≤ 1 / (50 : ℝ) := tail_inv_sq_le 50 n (by omega)
  have hsqrt_le : 2 * (Nat.sqrt n : ℝ) + 1 ≤ (n : ℝ) / 10000 := by
    have hs : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le n
    have hnR : (10 ^ 10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hs_nn : (0 : ℝ) ≤ (Nat.sqrt n : ℝ) := by positivity
    nlinarith [sq_nonneg ((Nat.sqrt n : ℝ) - 10 ^ 5)]
  have hmu_lo : (587 : ℝ) / 1000 ≤ ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) / ((d : ℝ) ^ 2) := by
    rw [hsplit_mu]; linarith [hhead.1, (abs_le.mp htail).1]
  have hmu_hi : ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) / ((d : ℝ) ^ 2) ≤ (628 : ℝ) / 1000 := by
    rw [hsplit_mu]; linarith [hhead.2, (abs_le.mp htail).2]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hloR : (293 : ℝ) * (n : ℝ) ^ 2 ≤ 1000 * (totSum n : ℝ) := by
    have h1' := (abs_le.mp hsum_err).1
    nlinarith [mul_le_mul_of_nonneg_left hsqrt_le hn_nn]
  have hhiR : 1000 * (totSum n : ℝ) ≤ (315 : ℝ) * (n : ℝ) ^ 2 := by
    have h2' := (abs_le.mp hsum_err).2
    nlinarith [mul_le_mul_of_nonneg_left hsqrt_le hn_nn]
  exact ⟨by exact_mod_cast hloR, by exact_mod_cast hhiR⟩

private lemma source1_bound {q : ℕ} (hq : 10 ^ 53 ≤ q) :
    (585 : ℝ) / 1000 * (Nat.totient q : ℝ) ≤ 2 * (coprimeCount q ((totSum q - 1) / q) : ℝ) := by
  have hT := totSum_bounds (n := q) (by omega)
  set X := (totSum q - 1) / q
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hX_ge : (2929 : ℝ) / 10000 * (q : ℝ) ≤ (X : ℝ) := by
    have h1 : totSum q - 1 < (X + 1) * q := by
      have := Nat.lt_div_mul_add (a := totSum q - 1) (b := q) (by omega)
      dsimp only [X]; linarith
    have h1R : (totSum q : ℝ) - 1 < ((X : ℝ) + 1) * (q : ℝ) := by
      have hTp : 1 ≤ totSum q := totSum_pos (by omega)
      have hsub : ((totSum q - 1 : ℕ) : ℝ) = (totSum q : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hTp
      rw [← hsub]; exact_mod_cast h1
    have hTlo : (293 : ℝ) * (q : ℝ) ^ 2 ≤ 1000 * (totSum q : ℝ) := by exact_mod_cast hT.1
    have hq53 : (10 ^ 53 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hcc := coprimeCount_ge q X (by omega)
  have hH_ge : (2 : ℝ) ^ q.primeFactors.card ≤ (Nat.totient q : ℝ) / 10000 := by
    have h1 : ((2 : ℝ) ^ q.primeFactors.card) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast two_pow_omega_sq_le (by omega : 1 ≤ q)
    have h2 : (q : ℝ) ^ 7 ≤ 2304 * (Nat.totient q : ℝ) ^ 8 := by exact_mod_cast totient_pow8_ge (by omega : 1 ≤ q)
    have hq53 : (10 ^ 53 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hHnn : (0 : ℝ) ≤ (Nat.totient q : ℝ) := by positivity
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ q.primeFactors.card := by positivity
    have hpow8 : (10000 * (2 : ℝ) ^ q.primeFactors.card) ^ 8 ≤ (Nat.totient q : ℝ) ^ 8 := by
      have h4 : ((2 : ℝ) ^ q.primeFactors.card) ^ 8 ≤ (4 * (q : ℝ)) ^ 4 := by
        calc ((2 : ℝ) ^ q.primeFactors.card) ^ 8 = (((2 : ℝ) ^ q.primeFactors.card) ^ 2) ^ 4 := by ring
          _ ≤ (4 * (q : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      have hq3 : (2304 : ℝ) * (10000 : ℝ) ^ 8 * 4 ^ 4 ≤ (q : ℝ) ^ 3 := by
        calc (2304 : ℝ) * (10000 : ℝ) ^ 8 * 4 ^ 4 ≤ (10 ^ 53 : ℝ) ^ 3 := by norm_num
          _ ≤ (q : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hq53 3
      calc (10000 * (2 : ℝ) ^ q.primeFactors.card) ^ 8
          = (10000 : ℝ) ^ 8 * ((2 : ℝ) ^ q.primeFactors.card) ^ 8 := by ring
        _ ≤ (10000 : ℝ) ^ 8 * (4 * (q : ℝ)) ^ 4 := by gcongr
        _ = (10000 : ℝ) ^ 8 * 4 ^ 4 * (q : ℝ) ^ 4 := by ring
        _ ≤ (q : ℝ) ^ 7 / 2304 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2304)]
            have : (2304 : ℝ) * ((10000 : ℝ) ^ 8 * 4 ^ 4) * (q : ℝ) ^ 4 ≤ (q : ℝ) ^ 3 * (q : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            linarith [show (q : ℝ) ^ 3 * (q : ℝ) ^ 4 = (q : ℝ) ^ 7 by ring]
        _ ≤ (Nat.totient q : ℝ) ^ 8 := by linarith
    have hle := le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) hHnn hpow8
    linarith
  have hmain : (2929 : ℝ) / 10000 * (Nat.totient q : ℝ) ≤ (X : ℝ) * (Nat.totient q : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hqR]
    have hHnn : (0 : ℝ) ≤ (Nat.totient q : ℝ) := by positivity
    nlinarith
  linarith

-- ## Section 3: Dirichlet approximation, unimodal Abel summation, Wheel-30, and line coprime bound

private lemma dirichlet_approx {α : ℝ} (hα : 0 ≤ α) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ r s : ℕ, 1 ≤ s ∧ s ≤ Q ∧ Nat.Coprime r s ∧
      |(r : ℝ) - (s : ℝ) * α| ≤ 1 / (Q : ℝ) := by
  have hQR : (0 : ℝ) < (Q : ℝ) := by positivity
  let g : Fin (Q + 1) → Fin Q := fun k =>
    ⟨⌊(Q : ℝ) * Int.fract ((k.1 : ℝ) * α)⌋₊, by
      apply (Nat.floor_lt (by positivity)).mpr
      have hf := Int.fract_lt_one ((k.1 : ℝ) * α)
      nlinarith⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨i, j, hij, hgij⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hex : ∃ a b : Fin (Q + 1), a.1 < b.1 ∧ g a = g b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i, j, hlt, hgij⟩
    · exact ⟨j, i, hgt, hgij.symm⟩
  obtain ⟨a, b, hab, hgab⟩ := hex
  set s0 : ℕ := b.1 - a.1
  have hs0_pos : 1 ≤ s0 := by omega
  have hs0_le : s0 ≤ Q := by omega
  have hfa : (a.1 : ℝ) * α ≤ (b.1 : ℝ) * α := by
    have : (a.1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast (le_of_lt hab)
    exact mul_le_mul_of_nonneg_right this hα
  have hfl_le : ⌊(a.1 : ℝ) * α⌋ ≤ ⌊(b.1 : ℝ) * α⌋ := Int.floor_mono hfa
  set r0Z : ℤ := ⌊(b.1 : ℝ) * α⌋ - ⌊(a.1 : ℝ) * α⌋
  have hr0Z_nn : 0 ≤ r0Z := sub_nonneg.mpr hfl_le
  set r0 : ℕ := r0Z.toNat
  have hr0_cast : (r0 : ℝ) = (r0Z : ℝ) := by
    have : (r0 : ℤ) = r0Z := Int.toNat_of_nonneg hr0Z_nn
    exact_mod_cast this
  have hs0_cast : (s0 : ℝ) = (b.1 : ℝ) - (a.1 : ℝ) := by
    dsimp only [s0]; exact_mod_cast Nat.cast_sub (R := ℝ) (le_of_lt hab)
  have hdiff_eq : (r0 : ℝ) - (s0 : ℝ) * α =
      Int.fract ((a.1 : ℝ) * α) - Int.fract ((b.1 : ℝ) * α) := by
    rw [hr0_cast, hs0_cast]
    dsimp only [r0Z]
    simp only [Int.fract, Int.cast_sub]
    ring
  have hfloor_eq : ⌊(Q : ℝ) * Int.fract ((a.1 : ℝ) * α)⌋₊ =
      ⌊(Q : ℝ) * Int.fract ((b.1 : ℝ) * α)⌋₊ := by
    have := congrArg Fin.val hgab
    exact this
  set m := ⌊(Q : ℝ) * Int.fract ((a.1 : ℝ) * α)⌋₊
  have hma1 : (m : ℝ) ≤ (Q : ℝ) * Int.fract ((a.1 : ℝ) * α) :=
    Nat.floor_le (mul_nonneg (le_of_lt hQR) (Int.fract_nonneg _))
  have hma2 : (Q : ℝ) * Int.fract ((a.1 : ℝ) * α) < (m : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmb1 : (m : ℝ) ≤ (Q : ℝ) * Int.fract ((b.1 : ℝ) * α) := by
    rw [hfloor_eq]; exact Nat.floor_le (mul_nonneg (le_of_lt hQR) (Int.fract_nonneg _))
  have hmb2 : (Q : ℝ) * Int.fract ((b.1 : ℝ) * α) < (m : ℝ) + 1 := by
    rw [hfloor_eq]; exact Nat.lt_floor_add_one _
  have hbound0 : |(r0 : ℝ) - (s0 : ℝ) * α| ≤ 1 / (Q : ℝ) := by
    rw [hdiff_eq, le_div_iff₀ hQR]
    have hmul_abs : |Int.fract ((a.1 : ℝ) * α) - Int.fract ((b.1 : ℝ) * α)| * (Q : ℝ) =
        |(Q : ℝ) * Int.fract ((a.1 : ℝ) * α) - (Q : ℝ) * Int.fract ((b.1 : ℝ) * α)| := by
      rw [show (Q : ℝ) * Int.fract ((a.1 : ℝ) * α) - (Q : ℝ) * Int.fract ((b.1 : ℝ) * α) =
          (Int.fract ((a.1 : ℝ) * α) - Int.fract ((b.1 : ℝ) * α)) * (Q : ℝ) by ring,
        abs_mul, abs_of_pos hQR]
    rw [hmul_abs, abs_le]
    constructor <;> linarith
  set d := Nat.gcd r0 s0
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r0 (by omega)
  set r := r0 / d
  set s := s0 / d
  have hcop : Nat.Coprime r s := Nat.coprime_div_gcd_div_gcd hd_pos
  have hr_eq : (r0 : ℝ) = (d : ℝ) * (r : ℝ) := by
    have : r * d = r0 := Nat.div_mul_cancel (Nat.gcd_dvd_left r0 s0)
    have : (r : ℝ) * (d : ℝ) = (r0 : ℝ) := by exact_mod_cast this
    linarith
  have hs_eq : (s0 : ℝ) = (d : ℝ) * (s : ℝ) := by
    have : s * d = s0 := Nat.div_mul_cancel (Nat.gcd_dvd_right r0 s0)
    have : (s : ℝ) * (d : ℝ) = (s0 : ℝ) := by exact_mod_cast this
    linarith
  have hs_pos : 1 ≤ s := by
    have hd_le : d ≤ s0 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right r0 s0)
    have : 1 ≤ s0 / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
    exact this
  have hs_le : s ≤ Q := le_trans (Nat.div_le_self s0 d) hs0_le
  have hdR_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hbound : |(r : ℝ) - (s : ℝ) * α| ≤ 1 / (Q : ℝ) := by
    have hfac : |(r0 : ℝ) - (s0 : ℝ) * α| = (d : ℝ) * |(r : ℝ) - (s : ℝ) * α| := by
      rw [hr_eq, hs_eq]
      have : (d : ℝ) * (r : ℝ) - (d : ℝ) * (s : ℝ) * α = (d : ℝ) * ((r : ℝ) - (s : ℝ) * α) := by ring
      rw [this, abs_mul, abs_of_nonneg (by positivity)]
    have hnn : 0 ≤ |(r : ℝ) - (s : ℝ) * α| := abs_nonneg _
    nlinarith
  exact ⟨r, s, hs_pos, hs_le, hcop, hbound⟩

private lemma abel_summation_range (N : ℕ) (g f : ℕ → ℝ) (hN : 1 ≤ N) :
    ∑ i ∈ Finset.range N, g i * f i =
      g (N - 1) * (∑ j ∈ Finset.range N, f j) +
        ∑ i ∈ Finset.range (N - 1), (g i - g (i + 1)) * (∑ j ∈ Finset.range (i + 1), f j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  clear hN
  induction m with
  | zero => simp
  | succ k ih =>
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ih ⊢
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun i => (g i - g (i + 1)) * ∑ j ∈ Finset.range (i + 1), f j)]
    have hS : ∑ j ∈ Finset.range (k + 1 + 1), f j = (∑ j ∈ Finset.range (k + 1), f j) + f (k + 1) :=
      Finset.sum_range_succ f (k + 1)
    rw [hS]
    ring

private lemma abel_unimodal_bound {N : ℕ} {g f : ℕ → ℝ} {μ Osc M : ℝ}
    (hOsc : 0 ≤ Osc) (hM : 0 ≤ M)
    (hg_nn : ∀ i < N, 0 ≤ g i)
    (hg_le : ∀ i < N, g i ≤ M)
    (huni : ∃ k0 : ℕ, (∀ i, i + 1 < N → i < k0 → g i ≤ g (i + 1)) ∧
                      (∀ i, i + 1 < N → k0 ≤ i → g (i + 1) ≤ g i))
    (hpref : ∀ m ≤ N, |∑ i ∈ Finset.range m, (f i - μ)| ≤ Osc) :
    |∑ i ∈ Finset.range N, g i * (f i - μ)| ≤ 2 * Osc * M := by
  by_cases hN0 : N = 0
  · subst hN0; simp; positivity
  have hN1 : 1 ≤ N := by omega
  rw [abel_summation_range N g (fun i => f i - μ) hN1]
  let S : ℕ → ℝ := fun m => ∑ j ∈ Finset.range m, (f j - μ)
  change |g (N - 1) * S N + ∑ i ∈ Finset.range (N - 1), (g i - g (i + 1)) * S (i + 1)| ≤ 2 * Osc * M
  have htri : |g (N - 1) * S N + ∑ i ∈ Finset.range (N - 1), (g i - g (i + 1)) * S (i + 1)| ≤
      |g (N - 1)| * |S N| + ∑ i ∈ Finset.range (N - 1), |g i - g (i + 1)| * |S (i + 1)| := by
    calc |g (N - 1) * S N + ∑ i ∈ Finset.range (N - 1), (g i - g (i + 1)) * S (i + 1)|
        ≤ |g (N - 1) * S N| + |∑ i ∈ Finset.range (N - 1), (g i - g (i + 1)) * S (i + 1)| := abs_add_le _ _
      _ ≤ |g (N - 1)| * |S N| + ∑ i ∈ Finset.range (N - 1), |(g i - g (i + 1)) * S (i + 1)| := by
          rw [abs_mul]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ = |g (N - 1)| * |S N| + ∑ i ∈ Finset.range (N - 1), |g i - g (i + 1)| * |S (i + 1)| := by
          congr 1; apply Finset.sum_congr rfl; intro i _; rw [abs_mul]
  have hstep : |g (N - 1)| * |S N| + ∑ i ∈ Finset.range (N - 1), |g i - g (i + 1)| * |S (i + 1)| ≤
      (g (N - 1) + ∑ i ∈ Finset.range (N - 1), |g i - g (i + 1)|) * Osc := by
    have h1 : |g (N - 1)| * |S N| ≤ g (N - 1) * Osc := by
      rw [abs_of_nonneg (hg_nn (N - 1) (by omega))]
      exact mul_le_mul_of_nonneg_left (hpref N le_rfl) (hg_nn (N - 1) (by omega))
    have h2 : ∑ i ∈ Finset.range (N - 1), |g i - g (i + 1)| * |S (i + 1)| ≤
        (∑ i ∈ Finset.range (N - 1), |g i - g (i + 1)|) * Osc := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i + 1 ≤ N := by have := Finset.mem_range.mp hi; omega
      exact mul_le_mul_of_nonneg_left (hpref (i + 1) hi') (abs_nonneg _)
    linarith
  obtain ⟨k0, hinc, hdec⟩ := huni
  set k := min k0 (N - 1)
  have hk_le : k ≤ N - 1 := min_le_right _ _
  have hk_le0 : k ≤ k0 := min_le_left _ _
  have hsplit : ∑ i ∈ Finset.range (N - 1), |g i - g (i + 1)| =
      (∑ i ∈ Finset.range k, |g i - g (i + 1)|) +
      (∑ i ∈ Finset.Ico k (N - 1), |g i - g (i + 1)|) := by
    have hu : Finset.range k ∪ Finset.Ico k (N - 1) = Finset.range (N - 1) := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range k) (Finset.Ico k (N - 1)) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
    rw [← hu, Finset.sum_union hdisj]
  have hleft : ∑ i ∈ Finset.range k, |g i - g (i + 1)| = g k - g 0 := by
    have hcongr : ∑ i ∈ Finset.range k, |g i - g (i + 1)| =
        ∑ i ∈ Finset.range k, (g (i + 1) - g i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hle := hinc i (by omega) (by omega)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    rw [hcongr]
    exact Finset.sum_range_sub g k
  have hright : ∑ i ∈ Finset.Ico k (N - 1), |g i - g (i + 1)| = g k - g (N - 1) := by
    have hcongr : ∑ i ∈ Finset.Ico k (N - 1), |g i - g (i + 1)| =
        ∑ i ∈ Finset.Ico k (N - 1), (g i - g (i + 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_Ico.mp hi
      have hge : k0 ≤ i := by
        by_contra hlt
        push Not at hlt
        have : k = k0 := min_eq_left (by omega)
        omega
      have hle := hdec i (by omega) hge
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [hcongr]
    have htel : ∀ m, k ≤ m → ∑ i ∈ Finset.Ico k m, (g i - g (i + 1)) = g k - g m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih]; ring
    exact htel (N - 1) hk_le
  have hvar : g (N - 1) + ∑ i ∈ Finset.range (N - 1), |g i - g (i + 1)| ≤ 2 * M := by
    rw [hsplit, hleft, hright]
    have hgk := hg_le k (by omega)
    have hg0 := hg_nn 0 (by omega)
    linarith
  have hmul : (g (N - 1) + ∑ i ∈ Finset.range (N - 1), |g i - g (i + 1)|) * Osc ≤ (2 * M) * Osc :=
    mul_le_mul_of_nonneg_right hvar hOsc
  linarith

private lemma periodic_shifted_prefix_le {d : ℕ} (hd : 1 ≤ d) {h : ℕ → ℝ} {C : ℝ}
    (hper : ∀ n, h (n + d) = h n)
    (hsum0 : ∑ j ∈ Finset.range d, h j = 0)
    (hrem : ∀ r < d, |∑ j ∈ Finset.range r, h j| ≤ C)
    (L0 m : ℕ) :
    |∑ i ∈ Finset.range m, h (L0 + i)| ≤ 2 * C := by
  have hmod : ∀ n, ∑ j ∈ Finset.range n, h j = ∑ j ∈ Finset.range (n % d), h j := by
    intro n
    have hblock : ∀ k r, ∑ j ∈ Finset.range (d * k + r), h j = ∑ j ∈ Finset.range r, h j := by
      intro k
      induction k with
      | zero => intro r; simp
      | succ k ih =>
        intro r
        have heq : d * (k + 1) + r = (d * k + r) + d := by ring
        rw [heq, Finset.sum_range_add]
        have hshift : ∑ j ∈ Finset.range d, h (d * k + r + j) = ∑ j ∈ Finset.range d, h j := by
          have hcyc : ∀ s, ∑ j ∈ Finset.range d, h (s + j) = ∑ j ∈ Finset.range d, h j := by
            intro s
            induction s with
            | zero => simp
            | succ s ihs =>
              have h1 : ∑ j ∈ Finset.range d, h (s + 1 + j) =
                  (∑ j ∈ Finset.range (d + 1), h (s + j)) - h s := by
                rw [Finset.sum_range_succ']
                have : ∑ j ∈ Finset.range d, h (s + (j + 1)) = ∑ j ∈ Finset.range d, h (s + 1 + j) := by
                  apply Finset.sum_congr rfl; intro j _; congr 1; omega
                rw [this]; ring
              rw [h1, Finset.sum_range_succ, ihs]
              have : h (s + d) = h s := hper s
              linarith
          exact hcyc (d * k + r)
        rw [hshift, hsum0, add_zero, ih]
    conv_lhs => rw [← Nat.div_add_mod n d]
    exact hblock (n / d) (n % d)
  have hsub : ∑ i ∈ Finset.range m, h (L0 + i) =
      (∑ j ∈ Finset.range (L0 + m), h j) - (∑ j ∈ Finset.range L0, h j) := by
    rw [Finset.sum_range_add]; ring
  rw [hsub, hmod (L0 + m), hmod L0]
  have h1 := hrem ((L0 + m) % d) (Nat.mod_lt _ (by omega))
  have h2 := hrem (L0 % d) (Nat.mod_lt _ (by omega))
  calc |(∑ j ∈ Finset.range ((L0 + m) % d), h j) - (∑ j ∈ Finset.range (L0 % d), h j)|
      ≤ |∑ j ∈ Finset.range ((L0 + m) % d), h j| + |∑ j ∈ Finset.range (L0 % d), h j| := abs_sub _ _
    _ ≤ C + C := add_le_add h1 h2
    _ = 2 * C := by ring

private def f30Num (r : ℕ) : ℕ := (30 / Nat.gcd r 30) * Nat.totient (Nat.gcd r 30)

private noncomputable def f30 (L : ℕ) : ℝ := (Nat.totient (Nat.gcd L 30) : ℝ) / (Nat.gcd L 30 : ℝ)

private lemma f30_eq_f30Num (L : ℕ) : f30 L = (f30Num (L % 30) : ℝ) / 30 := by
  unfold f30 f30Num
  have hgcd : Nat.gcd L 30 = Nat.gcd (L % 30) 30 := by
    rw [Nat.gcd_comm L 30, Nat.gcd_rec 30 L]
  rw [hgcd]
  set d := Nat.gcd (L % 30) 30
  have hd_dvd : d ∣ 30 := Nat.gcd_dvd_right _ _
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by norm_num)
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd_pos)
  have hmul : ((30 / d : ℕ) : ℝ) * (d : ℝ) = 30 := by
    exact_mod_cast Nat.div_mul_cancel hd_dvd
  rw [div_eq_div_iff hd_ne (by norm_num : (30 : ℝ) ≠ 0)]
  push_cast
  nlinarith

private lemma f30_nonneg (L : ℕ) : 0 ≤ f30 L := by
  unfold f30; positivity

private lemma f30_le_one (L : ℕ) : f30 L ≤ 1 := by
  unfold f30
  have hd_pos : 0 < Nat.gcd L 30 := Nat.gcd_pos_of_pos_right L (by norm_num)
  rw [div_le_one (by exact_mod_cast hd_pos)]
  exact_mod_cast Nat.totient_le _

private lemma f30Num_sum_zero :
    ∑ j ∈ Finset.range 30, (5 * (f30Num j : ℤ) - 96) = 0 := by decide

private lemma f30Num_prefix_le :
    ∀ r : Fin 30, |∑ j ∈ Finset.range r.1, (5 * (f30Num j : ℤ) - 96)| ≤ 150 := by decide

private lemma wheel30_shifted_prefix (L0 m : ℕ) :
    |∑ i ∈ Finset.range m, (f30 (L0 + i) - 16 / 25)| ≤ 2 := by
  have hterm : ∀ n, f30 n - 16 / 25 = ((5 * (f30Num (n % 30) : ℤ) - 96 : ℤ) : ℝ) / 150 := by
    intro n
    rw [f30_eq_f30Num]
    push_cast
    ring
  have hper : ∀ n, (f30 (n + 30) - 16 / 25) = (f30 n - 16 / 25) := by
    intro n
    rw [hterm, hterm]
    simp [Nat.add_mod_right]
  have hsum0 : ∑ j ∈ Finset.range 30, (f30 j - 16 / 25) = 0 := by
    have : ∑ j ∈ Finset.range 30, (f30 j - 16 / 25) =
        ((∑ j ∈ Finset.range 30, (5 * (f30Num j : ℤ) - 96) : ℤ) : ℝ) / 150 := by
      rw [Int.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j % 30 = j := Nat.mod_eq_of_lt (Finset.mem_range.mp hj)
      rw [hterm, hj']
    rw [this, f30Num_sum_zero]; simp
  have hrem : ∀ r < 30, |∑ j ∈ Finset.range r, (f30 j - 16 / 25)| ≤ 1 := by
    intro r hr
    have heq : ∑ j ∈ Finset.range r, (f30 j - 16 / 25) =
        ((∑ j ∈ Finset.range r, (5 * (f30Num j : ℤ) - 96) : ℤ) : ℝ) / 150 := by
      rw [Int.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j % 30 = j := Nat.mod_eq_of_lt (lt_trans (Finset.mem_range.mp hj) hr)
      rw [hterm, hj']
    rw [heq, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 150), div_le_one (by norm_num)]
    have hZ := f30Num_prefix_le ⟨r, hr⟩
    have hR : |((∑ j ∈ Finset.range r, (5 * (f30Num j : ℤ) - 96) : ℤ) : ℝ)| ≤ 150 := by
      exact_mod_cast hZ
    exact hR
  have h := periodic_shifted_prefix_le (d := 30) (by norm_num) hper hsum0 hrem L0 m
  linarith

private lemma prime_div_shifted_prefix {p : ℕ} (hp : 1 ≤ p) (L0 m : ℕ) :
    |∑ i ∈ Finset.range m, ((if p ∣ L0 + i then (1 : ℝ) else 0) - 1 / (p : ℝ))| ≤ 2 := by
  let h : ℕ → ℝ := fun n => (if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hper : ∀ n, h (n + p) = h n := by
    intro n
    dsimp only [h]
    have : p ∣ (n + p) ↔ p ∣ n := Nat.dvd_add_self_right
    simp [this]
  have hpart : ∀ r ≤ p, ∑ j ∈ Finset.range r, (if p ∣ j then (1 : ℝ) else 0) =
      if r = 0 then 0 else 1 := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [if_neg hr0]
      have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j hj hj0
        have hjlt := Finset.mem_range.mp hj
        have hnd : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        simp [hnd]
      · intro hnot; exact absurd h0 hnot
  have hsum0 : ∑ j ∈ Finset.range p, h j = 0 := by
    dsimp only [h]
    rw [Finset.sum_sub_distrib, hpart p le_rfl, if_neg (by omega), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  have hrem : ∀ r < p, |∑ j ∈ Finset.range r, h j| ≤ 1 := by
    intro r hr
    dsimp only [h]
    rw [Finset.sum_sub_distrib, hpart r (le_of_lt hr), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hrR : (0 : ℝ) ≤ (r : ℝ) := by positivity
    have hr_le : (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_lt hr)
    have hdiv_nn : 0 ≤ (r : ℝ) * (1 / (p : ℝ)) := by positivity
    have hdiv_le : (r : ℝ) * (1 / (p : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hpR]; exact hr_le
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [if_neg hr0, abs_le]; constructor <;> linarith
  have hres := periodic_shifted_prefix_le hp hper hsum0 hrem L0 m
  simpa [h] using hres

private lemma small_primes_6_22 :
    ∀ p ∈ Finset.Icc 6 22, p.Prime → p ∈ ({7, 11, 13, 17, 19} : Finset ℕ) := by decide

private lemma prime_recip_sq_sum_le (Y : ℕ) :
    ∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 9 / 100 := by
  let S1 : Finset ℕ := {7, 11, 13, 17, 19}
  let S2 : Finset ℕ := Finset.Icc 23 (max Y 22)
  have hsub : (Finset.Icc 6 Y).filter Nat.Prime ⊆ S1 ∪ S2 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_union]
    by_cases h22 : p ≤ 22
    · left; exact small_primes_6_22 p (Finset.mem_Icc.mpr ⟨hp.1.1, h22⟩) hp.2
    · right; exact Finset.mem_Icc.mpr ⟨by omega, le_trans hp.1.2 (le_max_left _ _)⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [S1, S2, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hp1 hp2
    omega
  have hsum_le : ∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      (∑ p ∈ S1, (1 : ℝ) / ((p : ℝ) ^ 2)) + (∑ p ∈ S2, (1 : ℝ) / ((p : ℝ) ^ 2)) := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hS1 : ∑ p ∈ S1, (1 : ℝ) / ((p : ℝ) ^ 2) =
      1 / 49 + 1 / 121 + 1 / 169 + 1 / 289 + 1 / 361 := by
    dsimp only [S1]; norm_num
  have hS2 : ∑ p ∈ S2, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (22 : ℝ) :=
    tail_inv_sq_le 22 (max Y 22) (by norm_num)
  linarith

private lemma harmonic_le_log2 {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ d ∈ Finset.Icc 1 Y, (1 : ℝ) / (d : ℝ) ≤ (Nat.log 2 Y : ℝ) + 1 := by
  have hpow : ∀ k : ℕ, ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ (k + 1) - 1), (1 : ℝ) / (d : ℝ) ≤ (k : ℝ) + 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (k + 1) ≤ 2 ^ (k + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsplit : Finset.Icc (1 : ℕ) (2 ^ (k + 1 + 1) - 1) =
          Finset.Icc (1 : ℕ) (2 ^ (k + 1) - 1) ∪ Finset.Icc (2 ^ (k + 1)) (2 ^ (k + 1 + 1) - 1) := by
        ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ (k + 1) - 1))
          (Finset.Icc (2 ^ (k + 1)) (2 ^ (k + 1 + 1) - 1)) := by
        rw [Finset.disjoint_left]; intro d hd1 hd2
        simp only [Finset.mem_Icc] at hd1 hd2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hblock : ∑ d ∈ Finset.Icc (2 ^ (k + 1) : ℕ) (2 ^ (k + 1 + 1) - 1), (1 : ℝ) / (d : ℝ) ≤ 1 := by
        have hterm : ∀ d ∈ Finset.Icc (2 ^ (k + 1) : ℕ) (2 ^ (k + 1 + 1) - 1),
            (1 : ℝ) / (d : ℝ) ≤ (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) := by
          intro d hd
          have hd' := (Finset.mem_Icc.mp hd).1
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hd')
        calc ∑ d ∈ Finset.Icc (2 ^ (k + 1) : ℕ) (2 ^ (k + 1 + 1) - 1), (1 : ℝ) / (d : ℝ)
            ≤ ∑ _d ∈ Finset.Icc (2 ^ (k + 1) : ℕ) (2 ^ (k + 1 + 1) - 1),
                (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) := Finset.sum_le_sum hterm
          _ = ((Finset.Icc (2 ^ (k + 1) : ℕ) (2 ^ (k + 1 + 1) - 1)).card : ℝ) *
                ((1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = 1 := by
              have hcard : (Finset.Icc (2 ^ (k + 1) : ℕ) (2 ^ (k + 1 + 1) - 1)).card = 2 ^ (k + 1) := by
                have hc := congrArg Finset.card hsplit
                rw [Finset.card_union_of_disjoint hdisj, card_Icc_one, card_Icc_one] at hc
                have : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
                omega
              rw [hcard]
              have hne : ((2 ^ (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp
      push_cast
      linarith
  have hlt : Y < 2 ^ (Nat.log 2 Y + 1) := Nat.lt_pow_succ_log_self (by norm_num) Y
  have hsub : Finset.Icc (1 : ℕ) Y ⊆ Finset.Icc (1 : ℕ) (2 ^ (Nat.log 2 Y + 1) - 1) := by
    intro d hd; simp only [Finset.mem_Icc] at hd ⊢; omega
  calc ∑ d ∈ Finset.Icc (1 : ℕ) Y, (1 : ℝ) / (d : ℝ)
      ≤ ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ (Nat.log 2 Y + 1) - 1), (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (Nat.log 2 Y : ℝ) + 1 := hpow (Nat.log 2 Y)

private lemma card_primeFactors_le_log2 {L : ℕ} (hL : 1 ≤ L) :
    L.primeFactors.card ≤ Nat.log 2 L := by
  have hpow : 2 ^ L.primeFactors.card ≤ L := by
    calc 2 ^ L.primeFactors.card
        = ∏ _p ∈ L.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ L.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ L := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd L)
  exact Nat.le_log_of_pow_le (by norm_num) hpow

private lemma card_Icc_int_eq (a b : ℤ) (hab : a ≤ b + 1) :
    ((Finset.Icc a b).card : ℤ) = b + 1 - a := by
  rw [Int.card_Icc]
  exact Int.toNat_of_nonneg (by omega)

private lemma card_Icc_int_coprime_block (x : ℤ) {g : ℕ} (hg : 1 ≤ g) :
    ((Finset.Icc x (x + (g : ℤ) - 1)).filter fun t => Int.gcd t g = 1).card = Nat.totient g := by
  have hgZ : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg
  let φ : ℤ → ℕ := fun t => (t % (g : ℤ)).toNat
  have hmod_gcd : ∀ t : ℤ, Int.gcd t g = Nat.gcd (φ t) g := by
    intro t
    have hnn : 0 ≤ t % (g : ℤ) := Int.emod_nonneg t (ne_of_gt hgZ)
    have h1 : Int.gcd t g = Int.gcd (t % (g : ℤ)) g := by
      have hdiv : t = (g : ℤ) * (t / (g : ℤ)) + t % (g : ℤ) := by
        linarith [Int.emod_add_mul_ediv t (g : ℤ)]
      conv_lhs => rw [hdiv]
      have hgcd_add : Int.gcd ((g : ℤ) * (t / (g : ℤ)) + t % (g : ℤ)) g = Int.gcd (t % (g : ℤ)) g := by
        apply Nat.dvd_antisymm
        · apply Nat.dvd_gcd
          · have hd1 : (Int.gcd ((g : ℤ) * (t / (g : ℤ)) + t % (g : ℤ)) g : ℤ) ∣
                (g : ℤ) * (t / (g : ℤ)) + t % (g : ℤ) := Int.gcd_dvd_left _ _
            have hd2 : (Int.gcd ((g : ℤ) * (t / (g : ℤ)) + t % (g : ℤ)) g : ℤ) ∣ (g : ℤ) :=
              Int.gcd_dvd_right _ _
            have hd3 : (Int.gcd ((g : ℤ) * (t / (g : ℤ)) + t % (g : ℤ)) g : ℤ) ∣ t % (g : ℤ) := by
              have := dvd_sub hd1 (dvd_mul_of_dvd_left hd2 (t / (g : ℤ)))
              simpa using this
            exact Int.ofNat_dvd_left.mp hd3
          · exact Int.ofNat_dvd.mp (Int.gcd_dvd_right _ _)
        · apply Nat.dvd_gcd
          · have hd1 : (Int.gcd (t % (g : ℤ)) g : ℤ) ∣ t % (g : ℤ) := Int.gcd_dvd_left _ _
            have hd2 : (Int.gcd (t % (g : ℤ)) g : ℤ) ∣ (g : ℤ) := Int.gcd_dvd_right _ _
            have hd3 : (Int.gcd (t % (g : ℤ)) g : ℤ) ∣ (g : ℤ) * (t / (g : ℤ)) + t % (g : ℤ) :=
              dvd_add (dvd_mul_of_dvd_left hd2 _) hd1
            exact Int.ofNat_dvd_left.mp hd3
          · exact Int.ofNat_dvd.mp (Int.gcd_dvd_right _ _)
      exact hgcd_add
    rw [h1]
    have hcast : ((φ t : ℕ) : ℤ) = t % (g : ℤ) := Int.toNat_of_nonneg hnn
    rw [← hcast]
    exact Int.gcd_natCast_natCast (φ t) g
  rw [Nat.totient_eq_card_coprime]
  have hcomm : ((Finset.range g).filter fun r => Nat.Coprime g r) =
      ((Finset.range g).filter fun r => Nat.Coprime r g) := by
    ext r; simp [Nat.coprime_comm]
  rw [hcomm]
  refine Finset.card_nbij' (fun t => φ t) (fun r => x + ((r : ℤ) - x) % (g : ℤ)) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at ht ⊢
    have hlt : t % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos t hgZ
    have hnn : 0 ≤ t % (g : ℤ) := Int.emod_nonneg t (ne_of_gt hgZ)
    refine ⟨by dsimp only [φ]; omega, ?_⟩
    rw [Nat.Coprime, ← hmod_gcd]; exact ht.2
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hr ⊢
    have hrem_nn : 0 ≤ ((r : ℤ) - x) % (g : ℤ) := Int.emod_nonneg _ (ne_of_gt hgZ)
    have hrem_lt : ((r : ℤ) - x) % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos _ hgZ
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [hmod_gcd]
    have hmod_eq : (x + ((r : ℤ) - x) % (g : ℤ)) % (g : ℤ) = (r : ℤ) := by
      have h1 : (x + ((r : ℤ) - x) % (g : ℤ)) % (g : ℤ) = (x + ((r : ℤ) - x)) % (g : ℤ) := by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      rw [h1, show x + ((r : ℤ) - x) = (r : ℤ) by ring]
      exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr.1)
    dsimp only [φ]; rw [hmod_eq]; simpa using hr.2
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ht
    dsimp only
    have h1 : ((φ t : ℤ) - x) % (g : ℤ) = (t - x) % (g : ℤ) := by
      have hnn : 0 ≤ t % (g : ℤ) := Int.emod_nonneg t (ne_of_gt hgZ)
      have hcast : (φ t : ℤ) = t % (g : ℤ) := Int.toNat_of_nonneg hnn
      rw [hcast]
      rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    dsimp only [φ]
    have h1 : (x + ((r : ℤ) - x) % (g : ℤ)) % (g : ℤ) = (r : ℤ) := by
      have : (x + ((r : ℤ) - x) % (g : ℤ)) % (g : ℤ) = (x + ((r : ℤ) - x)) % (g : ℤ) := by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      rw [this, show x + ((r : ℤ) - x) = (r : ℤ) by ring]
      exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr.1)
    rw [h1]; omega

private lemma card_Icc_int_coprime_ge (a b : ℤ) (hab : a ≤ b + 1) {g : ℕ} (hg : 1 ≤ g) :
    ((Finset.Icc a b).card / g) * Nat.totient g ≤
      ((Finset.Icc a b).filter fun t => Int.gcd t g = 1).card := by
  set N := (Finset.Icc a b).card
  set q := N / g
  have hN : (N : ℤ) = b + 1 - a := card_Icc_int_eq a b hab
  have hqg_le : q * g ≤ N := Nat.div_mul_le_self N g
  let B : ℕ → Finset ℤ := fun k =>
    (Finset.Icc (a + (k : ℤ) * (g : ℤ)) (a + (k : ℤ) * (g : ℤ) + (g : ℤ) - 1)).filter
      fun t => Int.gcd t g = 1
  have hsub : (Finset.range q).biUnion B ⊆ (Finset.Icc a b).filter fun t => Int.gcd t g = 1 := by
    intro t ht
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc, B] at ht ⊢
    rcases ht with ⟨k, hk, ⟨hlo, hhi⟩, hcop⟩
    refine ⟨⟨?_, ?_⟩, hcop⟩
    · have : (0 : ℤ) ≤ (k : ℤ) * (g : ℤ) := by positivity
      omega
    · have hk1 : (k + 1) * g ≤ q * g := Nat.mul_le_mul_right g (by omega)
      have hkg : ((k : ℤ) + 1) * (g : ℤ) ≤ (N : ℤ) := by exact_mod_cast (le_trans hk1 hqg_le)
      nlinarith
  have hdisj : Set.PairwiseDisjoint (Finset.range q : Set ℕ) B := by
    intro k1 _ k2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_Icc, B] at ht1 ht2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((k1 : ℤ) + 1) * (g : ℤ) ≤ (k2 : ℤ) * (g : ℤ) := by
        have : (k1 : ℤ) + 1 ≤ (k2 : ℤ) := by omega
        nlinarith
      linarith [ht1.1.2, ht2.1.1]
    · have : ((k2 : ℤ) + 1) * (g : ℤ) ≤ (k1 : ℤ) * (g : ℤ) := by
        have : (k2 : ℤ) + 1 ≤ (k1 : ℤ) := by omega
        nlinarith
      linarith [ht2.1.2, ht1.1.1]
  calc q * Nat.totient g
      = ∑ _k ∈ Finset.range q, Nat.totient g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = ∑ k ∈ Finset.range q, (B k).card := by
        apply Finset.sum_congr rfl; intro k _
        exact (card_Icc_int_coprime_block (a + (k : ℤ) * (g : ℤ)) hg).symm
    _ = ((Finset.range q).biUnion B).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.Icc a b).filter fun t => Int.gcd t g = 1).card := Finset.card_le_card hsub

private lemma card_Icc_int_dvd_le (a b : ℤ) (hab : a ≤ b + 1) {p : ℕ} (hp : 1 ≤ p) :
    ((Finset.Icc a b).filter fun t => (p : ℤ) ∣ t).card ≤ (Finset.Icc a b).card / p + 1 := by
  set N := (Finset.Icc a b).card
  have hN : (N : ℤ) = b + 1 - a := card_Icc_int_eq a b hab
  have hinj : Set.InjOn (fun t : ℤ => (t - a).toNat / p)
      (((Finset.Icc a b).filter fun t => (p : ℤ) ∣ t) : Set ℤ) := by
    intro t1 ht1 t2 ht2 hqeq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ht1 ht2
    have h1 : (t1 - a).toNat / p * p ≤ (t1 - a).toNat := Nat.div_mul_le_self _ _
    have h2 : (t1 - a).toNat < (t1 - a).toNat / p * p + p := Nat.lt_div_mul_add (by omega)
    have h3 : (t2 - a).toNat / p * p ≤ (t2 - a).toNat := Nat.div_mul_le_self _ _
    have h4 : (t2 - a).toNat < (t2 - a).toNat / p * p + p := Nat.lt_div_mul_add (by omega)
    dsimp only at hqeq
    rw [← hqeq] at h3 h4
    have hdiff : |t1 - t2| < (p : ℤ) := by
      have hc1 : ((t1 - a).toNat : ℤ) = t1 - a := Int.toNat_of_nonneg (by omega)
      have hc2 : ((t2 - a).toNat : ℤ) = t2 - a := Int.toNat_of_nonneg (by omega)
      have h12 : (t1 - a).toNat < (t2 - a).toNat + p := by omega
      have h21 : (t2 - a).toNat < (t1 - a).toNat + p := by omega
      rw [abs_lt]; constructor <;> omega
    obtain ⟨k, hk⟩ := dvd_sub ht1.2 ht2.2
    have hk0 : k = 0 := by
      by_contra hne
      have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
      have : (p : ℤ) ≤ |(p : ℤ) * k| := by
        rw [abs_mul, abs_of_pos hpZ]
        have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
        nlinarith
      rw [← hk] at this
      omega
    rw [hk0, mul_zero] at hk; omega
  have hmaps : Set.MapsTo (fun t : ℤ => (t - a).toNat / p)
      (((Finset.Icc a b).filter fun t => (p : ℤ) ∣ t) : Set ℤ)
      (Finset.range (N / p + 1) : Set ℕ) := by
    intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at ht ⊢
    have hlt : (t - a).toNat < N := by omega
    have hle : (t - a).toNat / p ≤ N / p := Nat.div_le_div_right (le_of_lt hlt)
    omega
  have hle := Finset.card_le_card_of_injOn (fun t : ℤ => (t - a).toNat / p) hmaps hinj
  simpa using hle

private lemma totient_dvd_30_le_8 {g : ℕ} (hg : g ∣ 30) : Nat.totient g ≤ 8 := by
  have hg_le : g ≤ 30 := Nat.le_of_dvd (by norm_num) hg
  have hdec : ∀ d ∈ Finset.Icc 1 30, d ∣ 30 → Nat.totient d ≤ 8 := by decide
  exact hdec g (Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hg (by norm_num), hg_le⟩) hg

private lemma line_coprime_lower {L Y : ℕ} (hL : 1 ≤ L) (hY : 1 ≤ Y) {A B : ℝ} (hAB : A ≤ B) :
    (B - A) * (f30 L -
      (∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime, if p ∣ L then (1 : ℝ) / (p : ℝ) else 0) -
      (Nat.log 2 L : ℝ) / (Y : ℝ)) - (9 + 2 * (Nat.log 2 L : ℝ)) ≤
    (((Finset.Icc (⌊A⌋ + 1) ⌊B⌋).filter fun t => Int.gcd t L = 1).card : ℝ) := by
  set a : ℤ := ⌊A⌋ + 1
  set b : ℤ := ⌊B⌋
  have hab : a ≤ b + 1 := by
    have : ⌊A⌋ ≤ ⌊B⌋ := Int.floor_mono hAB
    omega
  set S : Finset ℤ := Finset.Icc a b
  set N : ℕ := S.card
  have hN_eq : (N : ℝ) = (⌊B⌋ : ℝ) - (⌊A⌋ : ℝ) := by
    have hZ : (N : ℤ) = b + 1 - a := card_Icc_int_eq a b hab
    have hR : (N : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by exact_mod_cast hZ
    dsimp only [a, b] at hR
    push_cast at hR
    linarith
  have hN_ge : B - A - 1 ≤ (N : ℝ) := by
    have h1 := Int.sub_one_lt_floor B
    have h2 := Int.floor_le A
    linarith
  have hN_le : (N : ℝ) ≤ B - A + 1 := by
    have h1 := Int.floor_le B
    have h2 := Int.sub_one_lt_floor A
    linarith
  set g := Nat.gcd L 30
  have hg_dvd : g ∣ 30 := Nat.gcd_dvd_right L 30
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right L (by norm_num)
  let P := L.primeFactors.filter fun p => 6 ≤ p
  have hcover : S.filter (fun t => Int.gcd t g = 1) ⊆
      S.filter (fun t => Int.gcd t L = 1) ∪ P.biUnion (fun p => S.filter fun t => (p : ℤ) ∣ t) := by
    intro t ht
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, P] at ht ⊢
    by_cases hcop : Int.gcd t L = 1
    · left; exact ⟨ht.1, hcop⟩
    · right
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hcop
      have hp_t : (p : ℤ) ∣ t := Int.ofNat_dvd_left.mpr (dvd_trans hp_dvd (Nat.gcd_dvd_left _ _))
      have hp_L : p ∣ L := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
      have hp6 : 6 ≤ p := by
        by_contra hlt
        have hp30 : p ∣ 30 := by
          have : p = 2 ∨ p = 3 ∨ p = 5 := by
            have h2 := hp_prime.two_le
            have hne4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp_prime (by decide)
            omega
          rcases this with rfl | rfl | rfl <;> norm_num
        have hpg : p ∣ g := Nat.dvd_gcd hp_L hp30
        have hp_tg : p ∣ Int.gcd t g := Nat.dvd_gcd (dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)) hpg
        rw [ht.2] at hp_tg
        exact hp_prime.not_dvd_one hp_tg
      exact ⟨p, ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hp_L, by omega⟩, hp6⟩, ht.1, hp_t⟩
  have hcard_cover : (S.filter fun t => Int.gcd t g = 1).card ≤
      (S.filter fun t => Int.gcd t L = 1).card +
        ∑ p ∈ P, (S.filter fun t => (p : ℤ) ∣ t).card := by
    calc (S.filter fun t => Int.gcd t g = 1).card
        ≤ (S.filter (fun t => Int.gcd t L = 1) ∪
            P.biUnion (fun p => S.filter fun t => (p : ℤ) ∣ t)).card := Finset.card_le_card hcover
      _ ≤ (S.filter fun t => Int.gcd t L = 1).card +
            (P.biUnion (fun p => S.filter fun t => (p : ℤ) ∣ t)).card := Finset.card_union_le _ _
      _ ≤ (S.filter fun t => Int.gcd t L = 1).card +
            ∑ p ∈ P, (S.filter fun t => (p : ℤ) ∣ t).card := by
          gcongr; exact Finset.card_biUnion_le
  have hwheel : (B - A) * f30 L - 9 ≤ ((S.filter fun t => Int.gcd t g = 1).card : ℝ) := by
    have h1 := card_Icc_int_coprime_ge a b hab hg_pos
    have h1R : ((N / g : ℕ) : ℝ) * (Nat.totient g : ℝ) ≤
        ((S.filter fun t => Int.gcd t g = 1).card : ℝ) := by exact_mod_cast h1
    have hdiv : (N : ℝ) / (g : ℝ) - 1 ≤ ((N / g : ℕ) : ℝ) := by
      have hlt : N < (N / g + 1) * g := by
        have := Nat.lt_div_mul_add (a := N) (b := g) (by omega)
        nlinarith
      have hltR : (N : ℝ) < (((N / g : ℕ) : ℝ) + 1) * (g : ℝ) := by exact_mod_cast hlt
      have hgR : (0 : ℝ) < (g : ℝ) := by positivity
      rw [sub_le_iff_le_add, div_le_iff₀ hgR]
      linarith
    have htot_nn : (0 : ℝ) ≤ (Nat.totient g : ℝ) := by positivity
    have htot_le : (Nat.totient g : ℝ) ≤ 8 := by exact_mod_cast totient_dvd_30_le_8 hg_dvd
    have hf_eq : (N : ℝ) / (g : ℝ) * (Nat.totient g : ℝ) = (N : ℝ) * f30 L := by
      dsimp only [f30, g]; ring
    have hf_nn := f30_nonneg L
    have hf_le := f30_le_one L
    have h2 : (N : ℝ) * f30 L - 8 ≤ ((S.filter fun t => Int.gcd t g = 1).card : ℝ) := by
      have := mul_le_mul_of_nonneg_right hdiv htot_nn
      nlinarith
    have h3 : (B - A - 1) * f30 L ≤ (N : ℝ) * f30 L := mul_le_mul_of_nonneg_right hN_ge hf_nn
    linarith
  let P_lo := P.filter fun p => p ≤ Y
  let P_hi := P.filter fun p => ¬ p ≤ Y
  have hP_split : ∑ p ∈ P, ((S.filter fun t => (p : ℤ) ∣ t).card : ℝ) =
      (∑ p ∈ P_lo, ((S.filter fun t => (p : ℤ) ∣ t).card : ℝ)) +
      (∑ p ∈ P_hi, ((S.filter fun t => (p : ℤ) ∣ t).card : ℝ)) := by
    exact (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ Y) _).symm
  have hPlo_bound : ∑ p ∈ P_lo, ((S.filter fun t => (p : ℤ) ∣ t).card : ℝ) ≤
      (B - A) * (∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime,
        if p ∣ L then (1 : ℝ) / (p : ℝ) else 0) + 2 * (P_lo.card : ℝ) := by
    have hterm : ∀ p ∈ P_lo, ((S.filter fun t => (p : ℤ) ∣ t).card : ℝ) ≤
        (B - A) * (1 / (p : ℝ)) + 2 := by
      intro p hp
      have hp_mem : p ∈ L.primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hp_pos : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp_mem).one_le
      have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
      have hdvd := card_Icc_int_dvd_le a b hab hp_pos
      have hdvdR : ((S.filter fun t => (p : ℤ) ∣ t).card : ℝ) ≤ ((N / p : ℕ) : ℝ) + 1 := by
        exact_mod_cast hdvd
      have hdiv : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self N p
      have h1 : (N : ℝ) / (p : ℝ) ≤ (B - A + 1) / (p : ℝ) :=
        div_le_div_of_nonneg_right hN_le (by positivity)
      have h2 : (1 : ℝ) / (p : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hpR
      have h3 : (B - A + 1) / (p : ℝ) = (B - A) * (1 / (p : ℝ)) + 1 / (p : ℝ) := by ring
      linarith
    have hPlo_eq : P_lo = ((Finset.Icc 6 Y).filter Nat.Prime).filter fun p => p ∣ L := by
      ext p
      simp only [P_lo, P, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨⟨hpr, hdvd, _⟩, h6⟩, hle⟩; exact ⟨⟨⟨h6, hle⟩, hpr⟩, hdvd⟩
      · rintro ⟨⟨⟨h6, hle⟩, hpr⟩, hdvd⟩; exact ⟨⟨⟨hpr, hdvd, by omega⟩, h6⟩, hle⟩
    calc ∑ p ∈ P_lo, ((S.filter fun t => (p : ℤ) ∣ t).card : ℝ)
        ≤ ∑ p ∈ P_lo, ((B - A) * (1 / (p : ℝ)) + 2) := Finset.sum_le_sum hterm
      _ = (B - A) * (∑ p ∈ P_lo, (1 : ℝ) / (p : ℝ)) + 2 * (P_lo.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ = (B - A) * (∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime,
            if p ∣ L then (1 : ℝ) / (p : ℝ) else 0) + 2 * (P_lo.card : ℝ) := by
          rw [hPlo_eq, Finset.sum_filter]
  have hPhi_bound : ∑ p ∈ P_hi, ((S.filter fun t => (p : ℤ) ∣ t).card : ℝ) ≤
      (B - A) * ((Nat.log 2 L : ℝ) / (Y : ℝ)) + 2 * (P_hi.card : ℝ) := by
    have hYR : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    have hterm : ∀ p ∈ P_hi, ((S.filter fun t => (p : ℤ) ∣ t).card : ℝ) ≤
        (B - A) / (Y : ℝ) + 2 := by
      intro p hp
      have hp_gt : Y < p := by
        have := (Finset.mem_filter.mp hp).2; omega
      have hp_pos : 1 ≤ p := by omega
      have hpR : (Y : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_lt hp_gt)
      have hdvd := card_Icc_int_dvd_le a b hab hp_pos
      have hdvdR : ((S.filter fun t => (p : ℤ) ∣ t).card : ℝ) ≤ ((N / p : ℕ) : ℝ) + 1 := by
        exact_mod_cast hdvd
      have hdiv : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self N p
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
      have hdivY : (N : ℝ) / (p : ℝ) ≤ (N : ℝ) / (Y : ℝ) :=
        div_le_div_of_nonneg_left hNnn (by positivity) hpR
      have h1 : (N : ℝ) / (Y : ℝ) ≤ (B - A + 1) / (Y : ℝ) :=
        div_le_div_of_nonneg_right hN_le (by positivity)
      have h2 : (1 : ℝ) / (Y : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hYR
      have h3 : (B - A + 1) / (Y : ℝ) = (B - A) / (Y : ℝ) + 1 / (Y : ℝ) := by ring
      linarith
    have hcard_le : (P_hi.card : ℝ) ≤ (Nat.log 2 L : ℝ) := by
      have hsub1 : P_hi ⊆ L.primeFactors := by
        intro p hp; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      exact_mod_cast le_trans (Finset.card_le_card hsub1) (card_primeFactors_le_log2 hL)
    have hnn : 0 ≤ (B - A) / (Y : ℝ) := div_nonneg (sub_nonneg.mpr hAB) (by positivity)
    calc ∑ p ∈ P_hi, ((S.filter fun t => (p : ℤ) ∣ t).card : ℝ)
        ≤ ∑ _p ∈ P_hi, ((B - A) / (Y : ℝ) + 2) := Finset.sum_le_sum hterm
      _ = (P_hi.card : ℝ) * ((B - A) / (Y : ℝ)) + 2 * (P_hi.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (Nat.log 2 L : ℝ) * ((B - A) / (Y : ℝ)) + 2 * (P_hi.card : ℝ) := by
          gcongr
      _ = (B - A) * ((Nat.log 2 L : ℝ) / (Y : ℝ)) + 2 * (P_hi.card : ℝ) := by ring
  have hPcards : (P_lo.card : ℝ) + (P_hi.card : ℝ) ≤ (Nat.log 2 L : ℝ) := by
    have h1 : P_lo.card + P_hi.card = P.card := Finset.card_filter_add_card_filter_not (fun p => p ≤ Y)
    have h2 : P.card ≤ L.primeFactors.card := Finset.card_filter_le _ _
    have h3 : L.primeFactors.card ≤ Nat.log 2 L := card_primeFactors_le_log2 hL
    have : P_lo.card + P_hi.card ≤ Nat.log 2 L := by omega
    exact_mod_cast this
  have hcard_coverR : ((S.filter fun t => Int.gcd t g = 1).card : ℝ) ≤
      ((S.filter fun t => Int.gcd t L = 1).card : ℝ) +
        ∑ p ∈ P, ((S.filter fun t => (p : ℤ) ∣ t).card : ℝ) := by exact_mod_cast hcard_cover
  linarith

-- ## Section 4: Trapezoid sum, unimodular parallelogram, and good subinterval lower bound

private noncomputable def trapRamp (D m z : ℝ) : ℝ := min D (max 0 (z / m))

private noncomputable def trap (D W m z : ℝ) : ℝ := trapRamp D m z - trapRamp D m (z - W)

private lemma trapRamp_nonneg {D m : ℝ} (hD : 0 ≤ D) (z : ℝ) : 0 ≤ trapRamp D m z := by
  unfold trapRamp; exact le_min hD (le_max_left _ _)

private lemma trapRamp_le {D m : ℝ} (z : ℝ) : trapRamp D m z ≤ D := by
  unfold trapRamp; exact min_le_left _ _

private lemma trapRamp_eq_zero {D m z : ℝ} (hD : 0 ≤ D) (hm : 0 < m) (hz : z ≤ 0) :
    trapRamp D m z = 0 := by
  unfold trapRamp
  have hdiv : z / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz (le_of_lt hm)
  rw [max_eq_left hdiv, min_eq_right hD]

private lemma trapRamp_eq_D {D m z : ℝ} (hD : 0 ≤ D) (hm : 0 < m) (hz : m * D ≤ z) :
    trapRamp D m z = D := by
  unfold trapRamp
  have hdiv : D ≤ z / m := (le_div_iff₀ hm).mpr (by linarith)
  rw [max_eq_right (le_trans hD hdiv), min_eq_left hdiv]

private lemma trapRamp_mono {D m z1 z2 : ℝ} (hm : 0 < m) (hz : z1 ≤ z2) :
    trapRamp D m z1 ≤ trapRamp D m z2 := by
  unfold trapRamp
  apply min_le_min_left D
  apply max_le_max_left 0
  exact div_le_div_of_nonneg_right hz (le_of_lt hm)

private lemma trapRamp_lipschitz {D m z1 z2 : ℝ} (hD : 0 ≤ D) (hm : 0 < m) (hz : z1 ≤ z2) :
    trapRamp D m z2 - trapRamp D m z1 ≤ (z2 - z1) / m := by
  unfold trapRamp
  have hd : 0 ≤ (z2 - z1) / m := div_nonneg (sub_nonneg.mpr hz) (le_of_lt hm)
  rcases le_total (z1 / m) 0 with h1 | h1
  · rw [max_eq_left h1, min_eq_right hD, sub_zero]
    rcases le_total (z2 / m) 0 with h2 | h2
    · rw [max_eq_left h2, min_eq_right hD]; exact hd
    · calc min D (max 0 (z2 / m)) ≤ z2 / m := by rw [max_eq_right h2]; exact min_le_right _ _
        _ ≤ (z2 - z1) / m := by rw [sub_div]; linarith
  · rcases le_total (z1 / m) D with h1D | h1D
    · rw [max_eq_right h1, min_eq_right h1D]
      have h2 : 0 ≤ z2 / m := le_trans h1 (div_le_div_of_nonneg_right hz (le_of_lt hm))
      rw [max_eq_right h2]
      calc min D (z2 / m) - z1 / m ≤ z2 / m - z1 / m := by gcongr; exact min_le_right _ _
        _ = (z2 - z1) / m := by ring
    · rw [max_eq_right h1, min_eq_left h1D]
      have h2D : D ≤ z2 / m := le_trans h1D (div_le_div_of_nonneg_right hz (le_of_lt hm))
      rw [max_eq_right (le_trans hD h2D), min_eq_left h2D, sub_self]
      exact hd

private lemma trap_nonneg {D W m : ℝ} (hW : 0 ≤ W) (hm : 0 < m) (z : ℝ) : 0 ≤ trap D W m z := by
  unfold trap
  exact sub_nonneg.mpr (trapRamp_mono hm (by linarith))

private lemma trap_le_min {D W m : ℝ} (hD : 0 ≤ D) (hW : 0 ≤ W) (hm : 0 < m) (z : ℝ) :
    trap D W m z ≤ min D (W / m) := by
  unfold trap
  apply le_min
  · linarith [trapRamp_le (D := D) (m := m) z, trapRamp_nonneg (m := m) hD (z - W)]
  · have hlip := trapRamp_lipschitz (D := D) (m := m) hD hm (by linarith : z - W ≤ z)
    linarith [show (z - (z - W)) / m = W / m by ring]

private lemma trap_eq_max_min {D W m : ℝ} (hD : 0 ≤ D) (hW : 0 ≤ W) (hm : 0 < m) (z : ℝ) :
    trap D W m z = max 0 (min D (z / m) - max 0 ((z - W) / m)) := by
  unfold trap trapRamp
  rcases le_total (z / m) 0 with hz0 | hz0
  · have hzw0 : (z - W) / m ≤ 0 := by
      have : z - W ≤ z := by linarith
      exact le_trans (div_le_div_of_nonneg_right this (le_of_lt hm)) hz0
    rw [max_eq_left hz0, min_eq_right hD, max_eq_left hzw0, min_eq_right hD, sub_self,
      min_eq_right (le_trans hz0 hD), sub_zero, max_eq_left hz0]
  · rcases le_total (z / m) D with hzD | hzD
    · have hzwD : (z - W) / m ≤ D := by
        have : z - W ≤ z := by linarith
        exact le_trans (div_le_div_of_nonneg_right this (le_of_lt hm)) hzD
      rw [max_eq_right hz0, min_eq_right hzD]
      rcases le_total ((z - W) / m) 0 with hzw0 | hzw0
      · rw [max_eq_left hzw0, min_eq_right hD, sub_zero, max_eq_right hz0]
      · rw [max_eq_right hzw0, min_eq_right hzwD]
        have hdiff : 0 ≤ z / m - (z - W) / m := by
          rw [show z / m - (z - W) / m = W / m by ring]; positivity
        rw [max_eq_right hdiff]
    · rw [max_eq_right (le_trans hD hzD), min_eq_left hzD]
      rcases le_total ((z - W) / m) 0 with hzw0 | hzw0
      · rw [max_eq_left hzw0, min_eq_right hD, sub_zero, max_eq_right hD]
      · rcases le_total ((z - W) / m) D with hzwD | hzwD
        · rw [max_eq_right hzw0, min_eq_right hzwD, max_eq_right (sub_nonneg.mpr hzwD)]
        · rw [max_eq_right hzw0, min_eq_left hzwD, sub_self, max_eq_left (sub_nonpos.mpr hzwD)]

private lemma trap_mono_left {D W m z1 z2 : ℝ} (hD : 0 ≤ D) (hm : 0 < m)
    (h12 : z1 ≤ z2) (h2W : z2 ≤ W) : trap D W m z1 ≤ trap D W m z2 := by
  unfold trap
  rw [trapRamp_eq_zero hD hm (by linarith : z1 - W ≤ 0),
    trapRamp_eq_zero hD hm (by linarith : z2 - W ≤ 0), sub_zero, sub_zero]
  exact trapRamp_mono hm h12

private lemma trap_anti_right {D W m z1 z2 : ℝ} (hD : 0 ≤ D) (hW : 0 ≤ W) (hm : 0 < m)
    (hW1 : W ≤ z1) (h12 : z1 ≤ z2) : trap D W m z2 ≤ trap D W m z1 := by
  rcases le_total (z1 / m) D with hz1D | hz1D
  · have h1 : trap D W m z1 = W / m := by
      unfold trap trapRamp
      have hzw1_nn : 0 ≤ (z1 - W) / m := div_nonneg (sub_nonneg.mpr hW1) (le_of_lt hm)
      have hz1_nn : 0 ≤ z1 / m := div_nonneg (by linarith) (le_of_lt hm)
      have hzw1_le : (z1 - W) / m ≤ D := by
        have : z1 - W ≤ z1 := by linarith
        exact le_trans (div_le_div_of_nonneg_right this (le_of_lt hm)) hz1D
      rw [max_eq_right hz1_nn, min_eq_right hz1D, max_eq_right hzw1_nn, min_eq_right hzw1_le]
      ring
    rw [h1]
    exact le_trans (trap_le_min hD hW hm z2) (min_le_right _ _)
  · have hz2D : D ≤ z2 / m := le_trans hz1D (div_le_div_of_nonneg_right h12 (le_of_lt hm))
    unfold trap
    rw [trapRamp_eq_D (z := z1) hD hm (by linarith [(le_div_iff₀ hm).mp hz1D]),
      trapRamp_eq_D (z := z2) hD hm (by linarith [(le_div_iff₀ hm).mp hz2D])]
    have hmon := trapRamp_mono (D := D) (m := m) hm (by linarith : z1 - W ≤ z2 - W)
    linarith

private lemma discrete_unimodal_of_peak {φ : ℝ → ℝ} {c z0 : ℝ} {N : ℕ}
    (hinc : ∀ z1 z2, z1 ≤ z2 → z2 ≤ c → φ z1 ≤ φ z2)
    (hdec : ∀ z1 z2, c ≤ z1 → z1 ≤ z2 → φ z2 ≤ φ z1) :
    ∃ k0 : ℕ,
      (∀ i, i + 1 < N → i < k0 → φ (z0 + (i : ℝ)) ≤ φ (z0 + ((i + 1 : ℕ) : ℝ))) ∧
      (∀ i, i + 1 < N → k0 ≤ i → φ (z0 + ((i + 1 : ℕ) : ℝ)) ≤ φ (z0 + (i : ℝ))) := by
  by_cases hN : N = 0
  · subst hN; exact ⟨0, by intro i hi; omega, by intro i hi; omega⟩
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k0, hk0_mem, hk0_max⟩ := Finset.exists_max_image (Finset.range N) (fun j => φ (z0 + (j : ℝ))) hne
  have hk0_lt : k0 < N := Finset.mem_range.mp hk0_mem
  refine ⟨k0, ?_, ?_⟩
  · intro i hi hilt
    have hle1 : z0 + (i : ℝ) ≤ z0 + ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hle2 : z0 + ((i + 1 : ℕ) : ℝ) ≤ z0 + (k0 : ℝ) := by
      have : (i + 1 : ℕ) ≤ k0 := by omega
      have : ((i + 1 : ℕ) : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast this
      linarith
    rcases le_or_gt (z0 + ((i + 1 : ℕ) : ℝ)) c with hle_c | hgt_c
    · exact hinc _ _ hle1 hle_c
    · have hmax_i : φ (z0 + (i : ℝ)) ≤ φ (z0 + (k0 : ℝ)) := hk0_max i (Finset.mem_range.mpr (by omega))
      have hdec_step : φ (z0 + (k0 : ℝ)) ≤ φ (z0 + ((i + 1 : ℕ) : ℝ)) :=
        hdec _ _ (le_of_lt hgt_c) hle2
      linarith
  · intro i hi hige
    have hle1 : z0 + (k0 : ℝ) ≤ z0 + (i : ℝ) := by
      have : (k0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hige
      linarith
    have hle2 : z0 + (i : ℝ) ≤ z0 + ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
    rcases le_or_gt c (z0 + (i : ℝ)) with hge_c | hlt_c
    · exact hdec _ _ hge_c hle2
    · have hmax_i1 : φ (z0 + ((i + 1 : ℕ) : ℝ)) ≤ φ (z0 + (k0 : ℝ)) :=
        hk0_max (i + 1) (Finset.mem_range.mpr hi)
      have hinc_step : φ (z0 + (k0 : ℝ)) ≤ φ (z0 + (i : ℝ)) :=
        hinc _ _ hle1 (le_of_lt hlt_c)
      linarith

private lemma sum_Icc_sub_one (H : ℤ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ L ∈ Finset.Icc a b, (H (L : ℤ) - H ((L : ℤ) - 1)) = H (b : ℤ) - H ((a : ℤ) - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hsplit : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
      ext L; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    push_cast
    ring

private lemma trap_sum_ge {D W m L_start : ℝ} (hD : 0 < D) (hW : 0 < W) (hm : 0 < m)
    {L0 L1 : ℕ} (hL0 : (L0 : ℝ) ≤ L_start) (hL1 : L_start + W + m * D + 1 ≤ (L1 : ℝ)) :
    D * W - min D (W / m) ≤ ∑ L ∈ Finset.Icc L0 L1, trap D W m ((L : ℝ) - L_start) := by
  have hL01 : L0 ≤ L1 := by
    have : (L0 : ℝ) ≤ (L1 : ℝ) := by nlinarith
    exact_mod_cast this
  set K : ℕ := ⌊W⌋₊
  set θ : ℝ := W - (K : ℝ)
  have hK_le : (K : ℝ) ≤ W := Nat.floor_le (le_of_lt hW)
  have hθ_nn : 0 ≤ θ := sub_nonneg.mpr hK_le
  have hθ_lt : θ < 1 := by
    have : W < (K : ℝ) + 1 := Nat.lt_floor_add_one W
    dsimp only [θ]; linarith
  have hθ_le_W : θ ≤ W := by
    have : (0 : ℝ) ≤ (K : ℝ) := by positivity
    dsimp only [θ]; linarith
  let G : ℤ → ℝ := fun z => trapRamp D m ((z : ℝ) - L_start)
  have htel : ∀ J : ℕ, J ≤ K + 1 →
      ∑ L ∈ Finset.Icc L0 L1, (G (L : ℤ) - G ((L : ℤ) - (J : ℤ))) = (J : ℝ) * D := by
    intro J
    induction J with
    | zero => intro _; simp
    | succ J ih =>
      intro hJ
      have hsplit : ∑ L ∈ Finset.Icc L0 L1, (G (L : ℤ) - G ((L : ℤ) - ((J + 1 : ℕ) : ℤ))) =
          (∑ L ∈ Finset.Icc L0 L1, (G (L : ℤ) - G ((L : ℤ) - (J : ℤ)))) +
          (∑ L ∈ Finset.Icc L0 L1, (G ((L : ℤ) - (J : ℤ)) - G ((L : ℤ) - (J : ℤ) - 1))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro L _
        push_cast
        have : (L : ℤ) - ((J : ℤ) + 1) = (L : ℤ) - (J : ℤ) - 1 := by ring
        rw [this]; ring
      rw [hsplit, ih (by omega)]
      have hstep := sum_Icc_sub_one (fun z => G (z - (J : ℤ))) hL01
      have hstep' : ∑ L ∈ Finset.Icc L0 L1, (G ((L : ℤ) - (J : ℤ)) - G ((L : ℤ) - (J : ℤ) - 1)) =
          G ((L1 : ℤ) - (J : ℤ)) - G ((L0 : ℤ) - 1 - (J : ℤ)) := by
        rw [← hstep]
        apply Finset.sum_congr rfl; intro L _
        congr 2; ring
      rw [hstep']
      have hG1 : G ((L1 : ℤ) - (J : ℤ)) = D := by
        apply trapRamp_eq_D (le_of_lt hD) hm
        have hJK : (J : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : J ≤ K)
        push_cast; linarith
      have hG0 : G ((L0 : ℤ) - 1 - (J : ℤ)) = 0 := by
        apply trapRamp_eq_zero (le_of_lt hD) hm
        have hJnn : (0 : ℝ) ≤ (J : ℝ) := by positivity
        push_cast; linarith
      rw [hG1, hG0]
      push_cast; ring
  let e : ℕ → ℝ := fun L =>
    trapRamp D m ((L : ℝ) - L_start - W) -
      ((1 - θ) * G ((L : ℤ) - (K : ℤ)) + θ * G ((L : ℤ) - ((K + 1 : ℕ) : ℤ)))
  have hsum_eq : ∑ L ∈ Finset.Icc L0 L1, trap D W m ((L : ℝ) - L_start) =
      D * W - ∑ L ∈ Finset.Icc L0 L1, e L := by
    have hmain : ∑ L ∈ Finset.Icc L0 L1,
        (G (L : ℤ) - ((1 - θ) * G ((L : ℤ) - (K : ℤ)) + θ * G ((L : ℤ) - ((K + 1 : ℕ) : ℤ)))) =
        D * W := by
      have hcomb : ∀ L : ℕ,
          G (L : ℤ) - ((1 - θ) * G ((L : ℤ) - (K : ℤ)) + θ * G ((L : ℤ) - ((K + 1 : ℕ) : ℤ))) =
          (1 - θ) * (G (L : ℤ) - G ((L : ℤ) - (K : ℤ))) +
          θ * (G (L : ℤ) - G ((L : ℤ) - ((K + 1 : ℕ) : ℤ))) := by intro L; ring
      simp_rw [hcomb, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [htel K (by omega), htel (K + 1) le_rfl]
      push_cast; dsimp only [θ]; ring
    have hdiff : ∑ L ∈ Finset.Icc L0 L1, trap D W m ((L : ℝ) - L_start) +
        ∑ L ∈ Finset.Icc L0 L1, e L = D * W := by
      rw [← Finset.sum_add_distrib, ← hmain]
      apply Finset.sum_congr rfl; intro L _
      dsimp only [trap, e, G]; push_cast; ring
    linarith
  set LstarZ : ℤ := ⌊L_start + (K : ℝ) + m * D⌋ + 1
  have he_nonpos : ∀ L : ℕ, (L : ℤ) ≠ LstarZ → e L ≤ 0 := by
    intro L hne
    set y : ℝ := (L : ℝ) - L_start - (K : ℝ)
    have he_rw : e L = trapRamp D m (y - θ) -
        ((1 - θ) * trapRamp D m y + θ * trapRamp D m (y - 1)) := by
      dsimp only [e, G, y, θ]
      push_cast
      congr 1
      · congr 1; ring
      · congr 1
        · congr 2; ring
        · congr 2; ring
    rw [he_rw]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hleZ : (L : ℤ) ≤ ⌊L_start + (K : ℝ) + m * D⌋ := by omega
      have hleR : (L : ℝ) ≤ L_start + (K : ℝ) + m * D :=
        le_trans (by exact_mod_cast hleZ) (Int.floor_le _)
      have hyD : y ≤ m * D := by dsimp only [y]; linarith
      have hy_div : y / m ≤ D := (div_le_iff₀ hm).mpr (by linarith)
      have hy1_div : (y - 1) / m ≤ D := (div_le_iff₀ hm).mpr (by linarith)
      have hyθ_div : (y - θ) / m ≤ D := (div_le_iff₀ hm).mpr (by linarith)
      have hr : ∀ t : ℝ, t / m ≤ D → trapRamp D m t = max 0 (t / m) := fun t ht => by
        unfold trapRamp; exact min_eq_right (max_le (le_of_lt hD) ht)
      rw [hr (y - θ) hyθ_div, hr y hy_div, hr (y - 1) hy1_div]
      have hcomb_nn : 0 ≤ (1 - θ) * max 0 (y / m) + θ * max 0 ((y - 1) / m) := by
        have : 0 ≤ 1 - θ := by linarith
        positivity
      have hcomb_ge : (y - θ) / m ≤ (1 - θ) * max 0 (y / m) + θ * max 0 ((y - 1) / m) := by
        have h1 : (1 - θ) * (y / m) ≤ (1 - θ) * max 0 (y / m) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
        have h2 : θ * ((y - 1) / m) ≤ θ * max 0 ((y - 1) / m) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hθ_nn
        have hlin : (y - θ) / m = (1 - θ) * (y / m) + θ * ((y - 1) / m) := by ring
        linarith
      linarith [max_le hcomb_nn hcomb_ge]
    · have hgeZ : ⌊L_start + (K : ℝ) + m * D⌋ + 2 ≤ (L : ℤ) := by omega
      have hlt_fl : L_start + (K : ℝ) + m * D < (⌊L_start + (K : ℝ) + m * D⌋ : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have hgeR : (⌊L_start + (K : ℝ) + m * D⌋ : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast hgeZ
      have hy1 : m * D ≤ y - 1 := by dsimp only [y]; linarith
      rw [trapRamp_eq_D (le_of_lt hD) hm (by linarith : m * D ≤ y - θ),
        trapRamp_eq_D (le_of_lt hD) hm (by linarith : m * D ≤ y),
        trapRamp_eq_D (le_of_lt hD) hm hy1]
      linarith
  have he_star : ∀ L : ℕ, (L : ℤ) = LstarZ → e L ≤ min D (W / m) := by
    intro L heq
    set y : ℝ := (L : ℝ) - L_start - (K : ℝ)
    have he_rw : e L = trapRamp D m (y - θ) -
        ((1 - θ) * trapRamp D m y + θ * trapRamp D m (y - 1)) := by
      dsimp only [e, G, y, θ]
      push_cast
      congr 1
      · congr 1; ring
      · congr 1
        · congr 2; ring
        · congr 2; ring
    rw [he_rw]
    apply le_min
    · have h1 := trapRamp_le (D := D) (m := m) (y - θ)
      have h2 := trapRamp_nonneg (m := m) (le_of_lt hD) y
      have h3 := trapRamp_nonneg (m := m) (le_of_lt hD) (y - 1)
      have : 0 ≤ (1 - θ) * trapRamp D m y + θ * trapRamp D m (y - 1) := by
        have : 0 ≤ 1 - θ := by linarith
        positivity
      linarith
    · have hgt : L_start + (K : ℝ) + m * D < (L : ℝ) := by
        have hfl := Int.lt_floor_add_one (L_start + (K : ℝ) + m * D)
        have hLR : (L : ℝ) = (LstarZ : ℝ) := by exact_mod_cast heq
        dsimp only [LstarZ] at hLR; push_cast at hLR; linarith
      have hyD : m * D ≤ y := by dsimp only [y]; linarith
      rw [trapRamp_eq_D (le_of_lt hD) hm hyD]
      have hleD : trapRamp D m (y - θ) ≤ D := trapRamp_le _
      have hlip : trapRamp D m (y - θ) - trapRamp D m (y - 1) ≤ (1 - θ) / m := by
        have := trapRamp_lipschitz (D := D) (m := m) (le_of_lt hD) hm (by linarith : y - 1 ≤ y - θ)
        linarith [show (y - θ - (y - 1)) / m = (1 - θ) / m by ring]
      have h1 : trapRamp D m (y - θ) - ((1 - θ) * D + θ * trapRamp D m (y - 1)) ≤
          θ * (trapRamp D m (y - θ) - trapRamp D m (y - 1)) := by
        nlinarith [show 0 ≤ 1 - θ by linarith]
      have h2 : θ * (trapRamp D m (y - θ) - trapRamp D m (y - 1)) ≤ θ * ((1 - θ) / m) :=
        mul_le_mul_of_nonneg_left hlip hθ_nn
      have h3 : θ * ((1 - θ) / m) ≤ W / m := by
        have : (1 - θ) / m ≤ 1 / m := div_le_div_of_nonneg_right (by linarith) (le_of_lt hm)
        calc θ * ((1 - θ) / m) ≤ θ * (1 / m) := mul_le_mul_of_nonneg_left this hθ_nn
          _ = θ / m := by ring
          _ ≤ W / m := div_le_div_of_nonneg_right hθ_le_W (le_of_lt hm)
      linarith
  have hsum_e : ∑ L ∈ Finset.Icc L0 L1, e L ≤ min D (W / m) := by
    have hmin_nn : 0 ≤ min D (W / m) := le_min (le_of_lt hD) (by positivity)
    by_cases hmem : 0 ≤ LstarZ ∧ LstarZ.toNat ∈ Finset.Icc L0 L1
    · calc ∑ L ∈ Finset.Icc L0 L1, e L
          ≤ ∑ L ∈ Finset.Icc L0 L1, (if L = LstarZ.toNat then min D (W / m) else 0) := by
            apply Finset.sum_le_sum; intro L _
            by_cases hL : L = LstarZ.toNat
            · rw [if_pos hL]
              apply he_star L
              rw [hL]; exact Int.toNat_of_nonneg hmem.1
            · rw [if_neg hL]
              apply he_nonpos L
              intro heq; apply hL; omega
        _ = min D (W / m) := by rw [Finset.sum_ite_eq', if_pos hmem.2]
    · calc ∑ L ∈ Finset.Icc L0 L1, e L
          ≤ ∑ _L ∈ Finset.Icc L0 L1, (0 : ℝ) := by
            apply Finset.sum_le_sum; intro L hL
            apply he_nonpos L
            intro heq
            apply hmem
            refine ⟨by omega, ?_⟩
            have : LstarZ.toNat = L := by omega
            rwa [this]
        _ = 0 := by simp
        _ ≤ min D (W / m) := hmin_nn
  linarith

private lemma bezout_coprime {r s : ℕ} (hcop : Nat.Coprime r s) :
    ∃ a b : ℤ, (r : ℤ) * b - (s : ℤ) * a = 1 := by
  refine ⟨-Nat.gcdB r s, Nat.gcdA r s, ?_⟩
  have h := Nat.gcd_eq_gcd_ab r s
  rw [hcop.gcd_eq_one] at h
  push_cast at h
  linarith

private lemma unimodular_curv_le {q T H u_k Δ s : ℕ} {uZ : ℤ}
    (hThi : 1000 * T ≤ 315 * q ^ 2)
    (hΔsq : (Δ : ℝ) ^ 2 ≤ (H : ℝ) / 10000)
    (hsR_pos : (0 : ℝ) < (s : ℝ))
    (hu_k_ge : (32 : ℝ) / 100 * (q : ℝ) ≤ (u_k : ℝ))
    (hu_k_pos : (0 : ℝ) < (u_k : ℝ))
    (hu_rng : (u_k : ℤ) ≤ uZ ∧ uZ < (u_k : ℤ) + (Δ : ℤ)) :
    (s : ℝ) * (T : ℝ) * ((uZ : ℝ) - (u_k : ℝ)) ^ 2 / ((u_k : ℝ) ^ 2 * (uZ : ℝ)) ≤
      (4 : ℝ) / 1000 * ((s : ℝ) * (H : ℝ) / (u_k : ℝ)) := by
  have huk_le_u : (u_k : ℝ) ≤ (uZ : ℝ) := by exact_mod_cast hu_rng.1
  have huR_pos : (0 : ℝ) < (uZ : ℝ) := by linarith
  have hdx_nn : 0 ≤ (uZ : ℝ) - (u_k : ℝ) := by linarith
  have hdx_le : (uZ : ℝ) - (u_k : ℝ) ≤ (Δ : ℝ) := by
    have : (uZ : ℝ) < (u_k : ℝ) + (Δ : ℝ) := by exact_mod_cast hu_rng.2
    linarith
  have hdx_sq : ((uZ : ℝ) - (u_k : ℝ)) ^ 2 ≤ (H : ℝ) / 10000 := by
    calc ((uZ : ℝ) - (u_k : ℝ)) ^ 2 ≤ (Δ : ℝ) ^ 2 := pow_le_pow_left₀ hdx_nn hdx_le 2
      _ ≤ (H : ℝ) / 10000 := hΔsq
  have hT_le : (T : ℝ) ≤ (315 : ℝ) / 1000 * (q : ℝ) ^ 2 := by
    have : (1000 : ℝ) * (T : ℝ) ≤ 315 * (q : ℝ) ^ 2 := by exact_mod_cast hThi
    linarith
  rw [div_le_iff₀ (by positivity)]
  have hnum : (s : ℝ) * (T : ℝ) * ((uZ : ℝ) - (u_k : ℝ)) ^ 2 ≤
      (s : ℝ) * ((315 : ℝ) / 1000 * (q : ℝ) ^ 2) * ((H : ℝ) / 10000) := by
    have h1 : (T : ℝ) * ((uZ : ℝ) - (u_k : ℝ)) ^ 2 ≤
        ((315 : ℝ) / 1000 * (q : ℝ) ^ 2) * ((H : ℝ) / 10000) :=
      mul_le_mul hT_le hdx_sq (by positivity) (by positivity)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (le_of_lt hsR_pos)
  have hrhs : (4 : ℝ) / 1000 * ((s : ℝ) * (H : ℝ) / (u_k : ℝ)) * ((u_k : ℝ) ^ 2 * (uZ : ℝ)) =
      (4 : ℝ) / 1000 * ((s : ℝ) * (H : ℝ)) * ((u_k : ℝ) * (uZ : ℝ)) := by
    field_simp
  rw [hrhs]
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hprod_ge : ((32 : ℝ) / 100 * (q : ℝ)) ^ 2 ≤ (u_k : ℝ) * (uZ : ℝ) := by
    calc ((32 : ℝ) / 100 * (q : ℝ)) ^ 2 = ((32 : ℝ) / 100 * (q : ℝ)) * ((32 : ℝ) / 100 * (q : ℝ)) := by ring
      _ ≤ (u_k : ℝ) * (uZ : ℝ) := mul_le_mul hu_k_ge (le_trans hu_k_ge huk_le_u) (by positivity) (le_of_lt hu_k_pos)
  have hsh_nn : 0 ≤ (s : ℝ) * (H : ℝ) := by positivity
  calc (s : ℝ) * (T : ℝ) * ((uZ : ℝ) - (u_k : ℝ)) ^ 2
      ≤ (s : ℝ) * ((315 : ℝ) / 1000 * (q : ℝ) ^ 2) * ((H : ℝ) / 10000) := hnum
    _ = ((315 : ℝ) / 10000000 * (q : ℝ) ^ 2) * ((s : ℝ) * (H : ℝ)) := by ring
    _ ≤ ((4 : ℝ) / 1000 * ((32 : ℝ) / 100 * (q : ℝ)) ^ 2) * ((s : ℝ) * (H : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hsh_nn
        have : (0 : ℝ) ≤ (q : ℝ) ^ 2 := sq_nonneg _
        linarith [show (4 : ℝ) / 1000 * ((32 : ℝ) / 100 * (q : ℝ)) ^ 2 = (4096 : ℝ) / 10000000 * (q : ℝ) ^ 2 by ring]
    _ = (4 : ℝ) / 1000 * ((s : ℝ) * (H : ℝ)) * ((32 : ℝ) / 100 * (q : ℝ)) ^ 2 := by ring
    _ ≤ (4 : ℝ) / 1000 * ((s : ℝ) * (H : ℝ)) * ((u_k : ℝ) * (uZ : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_ge (by positivity)

private lemma unimodular_strip_mem {q T H u_k Δ r s : ℕ} {a b : ℤ}
    (hq : 10 ^ 53 ≤ q)
    (hTlo : 292 * q ^ 2 ≤ 1000 * T) (hThi : 1000 * T ≤ 315 * q ^ 2)
    (hH1 : 1 ≤ H) (hHle : H ≤ q)
    (hu_lo : 32 * q / 100 + 1 ≤ u_k) (hu_hi : u_k + Δ ≤ 98 * q / 100 + 1)
    (hΔsq : (Δ : ℝ) ^ 2 ≤ (H : ℝ) / 10000)
    (hs1 : 1 ≤ s) (hbez : (r : ℤ) * b - (s : ℤ) * a = 1)
    {L : ℕ} {t : ℤ}
    (hcop : Int.gcd t L = 1)
    (hu_rng : (u_k : ℤ) ≤ b * (L : ℤ) - (s : ℤ) * t ∧ b * (L : ℤ) - (s : ℤ) * t < (u_k : ℤ) + (Δ : ℤ))
    (hL_lo : (r : ℝ) * (u_k : ℝ) + (s : ℝ) * (T : ℝ) / (u_k : ℝ) +
        ((r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2)) *
          ((b * (L : ℤ) - (s : ℤ) * t : ℝ) - (u_k : ℝ)) +
        (5 : ℝ) / 1000 * ((s : ℝ) * (H : ℝ) / (u_k : ℝ)) ≤ (L : ℝ))
    (hL_hi : (L : ℝ) ≤ (r : ℝ) * (u_k : ℝ) + (s : ℝ) * (T : ℝ) / (u_k : ℝ) +
        ((r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2)) *
          ((b * (L : ℤ) - (s : ℤ) * t : ℝ) - (u_k : ℝ)) +
        (995 : ℝ) / 1000 * ((s : ℝ) * (H : ℝ) / (u_k : ℝ))) :
    0 ≤ b * (L : ℤ) - (s : ℤ) * t ∧ 0 ≤ -a * (L : ℤ) + (r : ℤ) * t ∧
      ((b * (L : ℤ) - (s : ℤ) * t).toNat, (-a * (L : ℤ) + (r : ℤ) * t).toNat) ∈
        (stripSet q T H).filter fun p => u_k ≤ p.1 ∧ p.1 < u_k + Δ := by
  set uZ : ℤ := b * (L : ℤ) - (s : ℤ) * t
  set vZ : ℤ := -a * (L : ℤ) + (r : ℤ) * t
  have hinvL : (r : ℤ) * uZ + (s : ℤ) * vZ = (L : ℤ) := by
    dsimp only [uZ, vZ]; linear_combination (L : ℤ) * hbez
  have hinvt : a * uZ + b * vZ = t := by
    dsimp only [uZ, vZ]; linear_combination t * hbez
  have huZ_pos : (1 : ℤ) ≤ uZ := by omega
  have hu_k_ge : (32 : ℝ) / 100 * (q : ℝ) ≤ (u_k : ℝ) := by
    have : 32 * q ≤ 100 * u_k := by omega
    have : (32 : ℝ) * (q : ℝ) ≤ 100 * (u_k : ℝ) := by exact_mod_cast this
    linarith
  have hu_k_pos : (0 : ℝ) < (u_k : ℝ) := by
    have : (10 ^ 53 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have huR_pos : (0 : ℝ) < (uZ : ℝ) := by
    have : (u_k : ℝ) ≤ (uZ : ℝ) := by exact_mod_cast hu_rng.1
    linarith
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by positivity
  set γ : ℝ := (r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2)
  set L_base : ℝ := (r : ℝ) * (u_k : ℝ) + (s : ℝ) * (T : ℝ) / (u_k : ℝ)
  set h_k : ℝ := (s : ℝ) * (H : ℝ) / (u_k : ℝ)
  set curv : ℝ := (s : ℝ) * (T : ℝ) * ((uZ : ℝ) - (u_k : ℝ)) ^ 2 / ((u_k : ℝ) ^ 2 * (uZ : ℝ))
  have halg : (s : ℝ) * ((uZ : ℝ) * (vZ : ℝ) - (T : ℝ)) =
      (uZ : ℝ) * ((L : ℝ) - L_base - γ * ((uZ : ℝ) - (u_k : ℝ)) - curv) := by
    have hinvLR : (r : ℝ) * (uZ : ℝ) + (s : ℝ) * (vZ : ℝ) = (L : ℝ) := by exact_mod_cast hinvL
    have hu_ne : (uZ : ℝ) ≠ 0 := ne_of_gt huR_pos
    have huk_ne : (u_k : ℝ) ≠ 0 := ne_of_gt hu_k_pos
    dsimp only [L_base, γ, curv]
    rw [← hinvLR]
    field_simp
    ring
  have hcurv_nn : 0 ≤ curv := by dsimp only [curv]; positivity
  have hcurv_le : curv ≤ (4 : ℝ) / 1000 * h_k :=
    unimodular_curv_le hThi hΔsq hsR_pos hu_k_ge hu_k_pos hu_rng
  have huZ_cast : (uZ : ℝ) = (b : ℝ) * ((L : ℤ) : ℝ) - ((s : ℤ) : ℝ) * (t : ℝ) := by
    dsimp only [uZ]; push_cast; rfl
  have hmid_lo : (1 : ℝ) / 1000 * h_k ≤ (L : ℝ) - L_base - γ * ((uZ : ℝ) - (u_k : ℝ)) - curv := by
    rw [huZ_cast]
    dsimp only [L_base, γ, h_k] at *
    linarith
  have hmid_hi : (L : ℝ) - L_base - γ * ((uZ : ℝ) - (u_k : ℝ)) - curv ≤ (995 : ℝ) / 1000 * h_k := by
    rw [huZ_cast]
    dsimp only [L_base, γ, h_k] at *
    linarith
  have hprod_pos : (0 : ℝ) < (uZ : ℝ) * (vZ : ℝ) - (T : ℝ) := by
    have hk_pos : 0 < h_k := by dsimp only [h_k]; positivity
    have h1 : 0 < (uZ : ℝ) * ((L : ℝ) - L_base - γ * ((uZ : ℝ) - (u_k : ℝ)) - curv) :=
      mul_pos huR_pos (by linarith)
    rw [← halg] at h1
    exact (mul_pos_iff_of_pos_left hsR_pos).mp h1
  have hΔ_le_small : (Δ : ℝ) ≤ (u_k : ℝ) / 1000 := by
    have hq53 : (10 ^ 53 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hHleR : (H : ℝ) ≤ (q : ℝ) := by exact_mod_cast hHle
    have hq1 : (10 ^ 10 : ℝ) ≤ (q : ℝ) := le_trans (by norm_num) hq53
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have hq2 : (10 ^ 10 : ℝ) * (q : ℝ) ≤ (q : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hq1 hq_nn
    have hsq : (Δ : ℝ) ^ 2 ≤ ((u_k : ℝ) / 1000) ^ 2 := by
      calc (Δ : ℝ) ^ 2 ≤ (H : ℝ) / 10000 := hΔsq
        _ ≤ (q : ℝ) / 10000 := by linarith
        _ ≤ ((32 : ℝ) / 100 * (q : ℝ) / 1000) ^ 2 := by
            linarith [show ((32 : ℝ) / 100 * (q : ℝ) / 1000) ^ 2 = (1024 : ℝ) / 10000000000 * (q : ℝ) ^ 2 by ring]
        _ ≤ ((u_k : ℝ) / 1000) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
  have hprod_lt_H : (uZ : ℝ) * (vZ : ℝ) - (T : ℝ) < (H : ℝ) := by
    have hu_ratio : (uZ : ℝ) ≤ (1001 : ℝ) / 1000 * (u_k : ℝ) := by
      have : (uZ : ℝ) < (u_k : ℝ) + (Δ : ℝ) := by exact_mod_cast hu_rng.2
      linarith
    have h1 : (s : ℝ) * ((uZ : ℝ) * (vZ : ℝ) - (T : ℝ)) ≤ (uZ : ℝ) * ((995 : ℝ) / 1000 * h_k) := by
      rw [halg]; exact mul_le_mul_of_nonneg_left hmid_hi (le_of_lt huR_pos)
    have h2 : (uZ : ℝ) * ((995 : ℝ) / 1000 * h_k) ≤
        ((1001 : ℝ) / 1000 * (u_k : ℝ)) * ((995 : ℝ) / 1000 * ((s : ℝ) * (H : ℝ) / (u_k : ℝ))) := by
      dsimp only [h_k]
      exact mul_le_mul_of_nonneg_right hu_ratio (by positivity)
    have h3 : ((1001 : ℝ) / 1000 * (u_k : ℝ)) * ((995 : ℝ) / 1000 * ((s : ℝ) * (H : ℝ) / (u_k : ℝ))) =
        (995995 : ℝ) / 1000000 * ((s : ℝ) * (H : ℝ)) := by
      field_simp; ring
    have hsH_pos : 0 < (s : ℝ) * (H : ℝ) := by positivity
    have h4 : (s : ℝ) * ((uZ : ℝ) * (vZ : ℝ) - (T : ℝ)) < (s : ℝ) * (H : ℝ) := by linarith
    exact (mul_lt_mul_iff_right₀ hsR_pos).mp h4
  have hvZ_pos : (1 : ℤ) ≤ vZ := by
    by_contra hle
    have hv0 : (vZ : ℝ) ≤ 0 := by exact_mod_cast (by omega : vZ ≤ 0)
    have hTpos : (0 : ℝ) < (T : ℝ) := by
      have h1 : (292 : ℝ) * (q : ℝ) ^ 2 ≤ 1000 * (T : ℝ) := by exact_mod_cast hTlo
      have hq53 : (10 ^ 53 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := sq_pos_of_pos hq_pos
      linarith
    have huv0 : (uZ : ℝ) * (vZ : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt huR_pos) hv0
    linarith
  have hvZ_lt_q : vZ ≤ (q : ℤ) - 1 := by
    have hq53 : (10 ^ 53 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hT_le : (T : ℝ) ≤ (315 : ℝ) / 1000 * (q : ℝ) ^ 2 := by
      have : (1000 : ℝ) * (T : ℝ) ≤ 315 * (q : ℝ) ^ 2 := by exact_mod_cast hThi
      linarith
    have hHleR : (H : ℝ) ≤ (q : ℝ) := by exact_mod_cast hHle
    have huv : (uZ : ℝ) * (vZ : ℝ) < (T : ℝ) + (H : ℝ) := by linarith
    have hu_ge : (32 : ℝ) / 100 * (q : ℝ) ≤ (uZ : ℝ) := by
      have : (u_k : ℝ) ≤ (uZ : ℝ) := by exact_mod_cast hu_rng.1
      linarith
    have hv_posR : (0 : ℝ) < (vZ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < vZ)
    have hvR : (vZ : ℝ) < (q : ℝ) := by
      have h1 : (32 : ℝ) / 100 * (q : ℝ) * (vZ : ℝ) ≤ (uZ : ℝ) * (vZ : ℝ) :=
        mul_le_mul_of_nonneg_right hu_ge (le_of_lt hv_posR)
      have h2 : (T : ℝ) + (H : ℝ) < (32 : ℝ) / 100 * (q : ℝ) * (q : ℝ) := by
        have hq2 : (1000 : ℝ) * (q : ℝ) ≤ (q : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) hq53) (le_of_lt hq_pos)
        linarith [show (32 : ℝ) / 100 * (q : ℝ) * (q : ℝ) = (32 : ℝ) / 100 * (q : ℝ) ^ 2 by ring]
      exact (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < (32 : ℝ) / 100 * (q : ℝ))).mp (lt_of_le_of_lt h1 (lt_trans huv h2))
    have hvZ_lt : vZ < (q : ℤ) := by exact_mod_cast hvR
    omega
  refine ⟨by omega, by omega, ?_⟩
  simp only [Finset.mem_filter, stripSet, Finset.mem_product, Finset.mem_Icc]
  have hu_cast : (uZ.toNat : ℤ) = uZ := Int.toNat_of_nonneg (by omega)
  have hv_cast : (vZ.toNat : ℤ) = vZ := Int.toNat_of_nonneg (by omega)
  refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_, ?_, ?_⟩, by omega, by omega⟩
  · rw [Nat.Coprime]
    apply Nat.eq_one_of_dvd_one
    rw [← hcop]
    apply Nat.dvd_gcd
    · have hd1 : (Nat.gcd uZ.toNat vZ.toNat : ℤ) ∣ uZ := by
        rw [← hu_cast]; exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hd2 : (Nat.gcd uZ.toNat vZ.toNat : ℤ) ∣ vZ := by
        rw [← hv_cast]; exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hdt : (Nat.gcd uZ.toNat vZ.toNat : ℤ) ∣ t := by
        rw [← hinvt]; exact dvd_add (dvd_mul_of_dvd_right hd1 a) (dvd_mul_of_dvd_right hd2 b)
      exact Int.ofNat_dvd_left.mp hdt
    · have hd1 : (Nat.gcd uZ.toNat vZ.toNat : ℤ) ∣ uZ := by
        rw [← hu_cast]; exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hd2 : (Nat.gcd uZ.toNat vZ.toNat : ℤ) ∣ vZ := by
        rw [← hv_cast]; exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hdL : (Nat.gcd uZ.toNat vZ.toNat : ℤ) ∣ (L : ℤ) := by
        rw [← hinvL]; exact dvd_add (dvd_mul_of_dvd_right hd1 (r : ℤ)) (dvd_mul_of_dvd_right hd2 (s : ℤ))
      exact Int.ofNat_dvd.mp hdL
  · have : (T : ℝ) < (uZ.toNat : ℝ) * (vZ.toNat : ℝ) := by
      have hc1 : (uZ.toNat : ℝ) = (uZ : ℝ) := by exact_mod_cast hu_cast
      have hc2 : (vZ.toNat : ℝ) = (vZ : ℝ) := by exact_mod_cast hv_cast
      rw [hc1, hc2]; linarith
    have : T < uZ.toNat * vZ.toNat := by exact_mod_cast this
    omega
  · have : (uZ.toNat : ℝ) * (vZ.toNat : ℝ) < (T : ℝ) + (H : ℝ) := by
      have hc1 : (uZ.toNat : ℝ) = (uZ : ℝ) := by exact_mod_cast hu_cast
      have hc2 : (vZ.toNat : ℝ) = (vZ : ℝ) := by exact_mod_cast hv_cast
      rw [hc1, hc2]; linarith
    exact_mod_cast this

private lemma log2_poly8_le_pow2 {k : ℕ} (hk : 176 ≤ k) :
    (589824 : ℝ) * (500 * (9 + 6 * (k : ℝ))) ^ 8 ≤ (2 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkR : (176 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep : 9 + 6 * ((k + 1 : ℕ) : ℝ) ≤ (105 : ℝ) / 100 * (9 + 6 * (k : ℝ)) := by
      push_cast; linarith
    have hpow : (500 * (9 + 6 * ((k + 1 : ℕ) : ℝ))) ^ 8 ≤
        ((105 : ℝ) / 100) ^ 8 * (500 * (9 + 6 * (k : ℝ))) ^ 8 := by
      have h1 : 500 * (9 + 6 * ((k + 1 : ℕ) : ℝ)) ≤
          (105 : ℝ) / 100 * (500 * (9 + 6 * (k : ℝ))) := by linarith
      calc (500 * (9 + 6 * ((k + 1 : ℕ) : ℝ))) ^ 8
          ≤ ((105 : ℝ) / 100 * (500 * (9 + 6 * (k : ℝ)))) ^ 8 :=
            pow_le_pow_left₀ (by positivity) h1 8
        _ = ((105 : ℝ) / 100) ^ 8 * (500 * (9 + 6 * (k : ℝ))) ^ 8 := by ring
    have h105 : ((105 : ℝ) / 100) ^ 8 ≤ 2 := by norm_num
    rw [pow_succ' (2 : ℝ) k]
    calc (589824 : ℝ) * (500 * (9 + 6 * ((k + 1 : ℕ) : ℝ))) ^ 8
        ≤ (589824 : ℝ) * (((105 : ℝ) / 100) ^ 8 * (500 * (9 + 6 * (k : ℝ))) ^ 8) :=
          mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = ((105 : ℝ) / 100) ^ 8 * ((589824 : ℝ) * (500 * (9 + 6 * (k : ℝ))) ^ 8) := by ring
      _ ≤ 2 * (2 : ℝ) ^ k := mul_le_mul h105 ih (by positivity) (by norm_num)

private lemma log2_poly16_le_pow2 {k : ℕ} (hk : 176 ≤ k) :
    (9 + 6 * (k : ℝ)) ^ 16 ≤ (2 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkR : (176 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep : 9 + 6 * ((k + 1 : ℕ) : ℝ) ≤ (104 : ℝ) / 100 * (9 + 6 * (k : ℝ)) := by
      push_cast; linarith
    have hpow : (9 + 6 * ((k + 1 : ℕ) : ℝ)) ^ 16 ≤
        ((104 : ℝ) / 100) ^ 16 * (9 + 6 * (k : ℝ)) ^ 16 := by
      calc (9 + 6 * ((k + 1 : ℕ) : ℝ)) ^ 16
          ≤ ((104 : ℝ) / 100 * (9 + 6 * (k : ℝ))) ^ 16 :=
            pow_le_pow_left₀ (by positivity) hstep 16
        _ = ((104 : ℝ) / 100) ^ 16 * (9 + 6 * (k : ℝ)) ^ 16 := by ring
    have h104 : ((104 : ℝ) / 100) ^ 16 ≤ 2 := by norm_num
    rw [pow_succ' (2 : ℝ) k]
    calc (9 + 6 * ((k + 1 : ℕ) : ℝ)) ^ 16
        ≤ ((104 : ℝ) / 100) ^ 16 * (9 + 6 * (k : ℝ)) ^ 16 := hpow
      _ ≤ 2 * (2 : ℝ) ^ k := mul_le_mul h104 ih (by positivity) (by norm_num)

private lemma good_term23_aux {q H u_k Δ Q L2 : ℕ}
    (hq_16 : q ≤ 16 * Q ^ 4) (hHpow : q ^ 7 ≤ 2304 * H ^ 8)
    (hu_pos : 0 < (u_k : ℝ)) (hu_le : (u_k : ℝ) ≤ (q : ℝ))
    (hQ_pos : 0 < (Q : ℝ)) (hH_pos : 0 < (H : ℝ)) (hΔ_pos : 0 < (Δ : ℝ))
    (hpoly8 : (589824 : ℝ) * (500 * (9 + 6 * (L2 : ℝ))) ^ 8 ≤ (q : ℝ)) :
    (2 * ((Δ : ℝ) / (Q : ℝ))) * (9 + 6 * (L2 : ℝ)) ≤
      (5 : ℝ) / 1000 * ((99 : ℝ) / 100 * ((H : ℝ) * (Δ : ℝ) / (u_k : ℝ))) := by
  have hQ8 : (q : ℝ) ^ 2 ≤ 256 * (Q : ℝ) ^ 8 := by
    have h1 : (q : ℝ) ≤ 16 * (Q : ℝ) ^ 4 := by exact_mod_cast hq_16
    calc (q : ℝ) ^ 2 ≤ (16 * (Q : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 256 * (Q : ℝ) ^ 8 := by ring
  have hHpowR : (q : ℝ) ^ 7 ≤ 2304 * (H : ℝ) ^ 8 := by exact_mod_cast hHpow
  have hQH8 : (q : ℝ) ^ 9 ≤ 589824 * ((Q : ℝ) * (H : ℝ)) ^ 8 := by
    calc (q : ℝ) ^ 9 = (q : ℝ) ^ 2 * (q : ℝ) ^ 7 := by ring
      _ ≤ (256 * (Q : ℝ) ^ 8) * (2304 * (H : ℝ) ^ 8) :=
          mul_le_mul hQ8 hHpowR (by positivity) (by positivity)
      _ = 589824 * ((Q : ℝ) * (H : ℝ)) ^ 8 := by ring
  have h8 : (500 * (9 + 6 * (L2 : ℝ)) * (q : ℝ)) ^ 8 ≤ ((Q : ℝ) * (H : ℝ)) ^ 8 := by
    have hdiv1 : (500 * (9 + 6 * (L2 : ℝ))) ^ 8 ≤ (q : ℝ) / 589824 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    calc (500 * (9 + 6 * (L2 : ℝ)) * (q : ℝ)) ^ 8
        = (500 * (9 + 6 * (L2 : ℝ))) ^ 8 * (q : ℝ) ^ 8 := by ring
      _ ≤ ((q : ℝ) / 589824) * (q : ℝ) ^ 8 :=
          mul_le_mul_of_nonneg_right hdiv1 (by positivity)
      _ = (q : ℝ) ^ 9 / 589824 := by ring
      _ ≤ ((Q : ℝ) * (H : ℝ)) ^ 8 := by rw [div_le_iff₀ (by norm_num)]; linarith
  have hkey : 500 * (9 + 6 * (L2 : ℝ)) * (q : ℝ) ≤ (Q : ℝ) * (H : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) h8
  have h1 : 500 * (9 + 6 * (L2 : ℝ)) * (u_k : ℝ) ≤ (Q : ℝ) * (H : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hu_le (by positivity)) hkey
  have h2 : 2 * ((Δ : ℝ) / (Q : ℝ)) * (9 + 6 * (L2 : ℝ)) ≤
      (4 : ℝ) / 1000 * ((H : ℝ) * (Δ : ℝ) / (u_k : ℝ)) := by
    rw [show 2 * ((Δ : ℝ) / (Q : ℝ)) * (9 + 6 * (L2 : ℝ)) =
      (2 * (9 + 6 * (L2 : ℝ)) * (Δ : ℝ)) / (Q : ℝ) by ring,
      show (4 : ℝ) / 1000 * ((H : ℝ) * (Δ : ℝ) / (u_k : ℝ)) =
      (4 * (H : ℝ) * (Δ : ℝ)) / (1000 * (u_k : ℝ)) by ring,
      div_le_div_iff₀ hQ_pos (by positivity)]
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt hΔ_pos)
    linarith
  have hpos : 0 < (H : ℝ) * (Δ : ℝ) / (u_k : ℝ) := by positivity
  linarith

private lemma good_combine_aux {q T H u_k Δ r s Q L2 L22 T0 Y L0 L1 : ℕ} {a b : ℤ}
    {ℓ : ℕ → ℝ} {W_max Area_k : ℝ}
    (hL2_ge : 176 ≤ L2) (hL2_eq : L2 = Nat.log 2 q)
    (hT0_eq : T0 = 1000 * (L22 + 10)) (hY_eq : Y = 300 * L2)
    (hlogY : (Nat.log 2 Y : ℝ) + 1 ≤ (L22 : ℝ) + 10)
    (hArea_eq : Area_k = (99 : ℝ) / 100 * ((H : ℝ) * (Δ : ℝ) / (u_k : ℝ)))
    (hArea_pos : 0 < Area_k)
    (hbez : (r : ℤ) * b - (s : ℤ) * a = 1)
    (hterm1 : (s : ℝ) * (H : ℝ) / (u_k : ℝ) * (9 + 6 * (L2 : ℝ)) ≤ (1 : ℝ) / 1000 * Area_k)
    (hterm23 : (2 * ((Δ : ℝ) / (Q : ℝ))) * (9 + 6 * (L2 : ℝ)) ≤ (5 : ℝ) / 1000 * Area_k)
    (hL0_1 : 1 ≤ L0) (hL01 : L0 ≤ L1) (hL1_le : (L1 : ℝ) ≤ (q : ℝ) ^ 2)
    (hWmax_nn : 0 ≤ W_max) (hWmax_le : W_max ≤ Area_k / ((99 : ℝ) / 100 * (T0 : ℝ)))
    (hℓ_bd : ∀ L ∈ Finset.Icc L0 L1, 0 ≤ ℓ L ∧ ℓ L ≤ W_max)
    (hℓ_uni : ∃ k0 : ℕ, (∀ i, i + 1 < L1 + 1 - L0 → i < k0 → ℓ (L0 + i) ≤ ℓ (L0 + (i + 1))) ∧
                        (∀ i, i + 1 < L1 + 1 - L0 → k0 ≤ i → ℓ (L0 + (i + 1)) ≤ ℓ (L0 + i)))
    (hℓ_sum : Area_k - W_max ≤ ∑ L ∈ Finset.Icc L0 L1, ℓ L)
    (hNL_le : ((L1 + 1 - L0 : ℕ) : ℝ) ≤ (s : ℝ) * (H : ℝ) / (u_k : ℝ) + 2 * ((Δ : ℝ) / (Q : ℝ)))
    (hslice : ∀ L ∈ Finset.Icc L0 L1, ℓ L > 0 →
      ∃ A B : ℝ, A ≤ B ∧ B - A = ℓ L ∧
        ∀ t ∈ Finset.Icc (⌊A⌋ + 1) ⌊B⌋, Int.gcd t L = 1 →
          0 ≤ b * (L : ℤ) - (s : ℤ) * t ∧ 0 ≤ -a * (L : ℤ) + (r : ℤ) * t ∧
          ((b * (L : ℤ) - (s : ℤ) * t).toNat, (-a * (L : ℤ) + (r : ℤ) * t).toNat) ∈
            (stripSet q T H).filter fun p => u_k ≤ p.1 ∧ p.1 < u_k + Δ) :
    (51 : ℝ) / 100 * ((H : ℝ) * (Δ : ℝ) / (u_k : ℝ)) ≤
      (((stripSet q T H).filter fun p => u_k ≤ p.1 ∧ p.1 < u_k + Δ).card : ℝ) := by
  have hY_ge : 1 ≤ Y := by omega
  let S_target := (stripSet q T H).filter fun p => u_k ≤ p.1 ∧ p.1 < u_k + Δ
  let Φ : ℕ × ℤ → ℕ × ℕ := fun p =>
    ((b * (p.1 : ℤ) - (s : ℤ) * p.2).toNat, (-a * (p.1 : ℤ) + (r : ℤ) * p.2).toNat)
  have hline : ∀ L ∈ Finset.Icc L0 L1,
      ℓ L * (f30 L -
        (∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime, if p ∣ L then (1 : ℝ) / (p : ℝ) else 0) -
        (3 * (L2 : ℝ)) / (Y : ℝ)) - (9 + 6 * (L2 : ℝ)) ≤
      ((S_target.filter fun uv => (r : ℤ) * (uv.1 : ℤ) + (s : ℤ) * (uv.2 : ℤ) = (L : ℤ)).card : ℝ) := by
    intro L hL
    have hL_ge : 1 ≤ L := by have := (Finset.mem_Icc.mp hL).1; omega
    have hL_le : (L : ℝ) ≤ (q : ℝ) ^ 2 := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hL).2) hL1_le
    have hlogL : Nat.log 2 L ≤ 3 * L2 := by
      have hlt : L < 2 ^ (3 * L2) := by
        have h1 : q < 2 ^ (L2 + 1) := by rw [hL2_eq]; exact Nat.lt_pow_succ_log_self (by norm_num) q
        have hq2 : q ^ 2 < 2 ^ (2 * L2 + 2) := by
          calc q ^ 2 < (2 ^ (L2 + 1)) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
            _ = 2 ^ (2 * L2 + 2) := by rw [← pow_mul]; congr 1; ring
        have h2 : 2 ^ (2 * L2 + 2) ≤ 2 ^ (3 * L2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hLq2 : L ≤ q ^ 2 := by exact_mod_cast hL_le
        omega
      by_contra hgt
      have hge : 3 * L2 ≤ Nat.log 2 L := by omega
      have hp : 2 ^ (3 * L2) ≤ L := le_trans (Nat.pow_le_pow_right (by norm_num) hge) (Nat.pow_log_le_self 2 (by omega))
      omega
    have hlogLR : (Nat.log 2 L : ℝ) ≤ 3 * (L2 : ℝ) := by exact_mod_cast hlogL
    by_cases hpos : 0 < ℓ L
    · obtain ⟨A, B, hAB, hBA, hmap⟩ := hslice L hL hpos
      have hlc := line_coprime_lower hL_ge hY_ge hAB
      rw [hBA] at hlc
      have hcard_le : ((Finset.Icc (⌊A⌋ + 1) ⌊B⌋).filter fun t => Int.gcd t L = 1).card ≤
          (S_target.filter fun uv => (r : ℤ) * (uv.1 : ℤ) + (s : ℤ) * (uv.2 : ℤ) = (L : ℤ)).card := by
        apply Finset.card_le_card_of_injOn (fun t => Φ (L, t))
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_filter] at ht ⊢
          obtain ⟨hu0, hv0, hmem⟩ := hmap t ht.1 ht.2
          refine ⟨hmem, ?_⟩
          dsimp only [Φ]
          rw [Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hv0]
          linear_combination (L : ℤ) * hbez
        · intro t1 ht1 t2 ht2 heq
          simp only [Finset.mem_coe, Finset.mem_filter] at ht1 ht2
          obtain ⟨hu1, hv1, _⟩ := hmap t1 ht1.1 ht1.2
          obtain ⟨hu2, hv2, _⟩ := hmap t2 ht2.1 ht2.2
          dsimp only [Φ] at heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp only at h1 h2
          have hu_eq : b * (L : ℤ) - (s : ℤ) * t1 = b * (L : ℤ) - (s : ℤ) * t2 := by
            have := congrArg (Nat.cast (R := ℤ)) h1
            rwa [Int.toNat_of_nonneg hu1, Int.toNat_of_nonneg hu2] at this
          have hv_eq : -a * (L : ℤ) + (r : ℤ) * t1 = -a * (L : ℤ) + (r : ℤ) * t2 := by
            have := congrArg (Nat.cast (R := ℤ)) h2
            rwa [Int.toNat_of_nonneg hv1, Int.toNat_of_nonneg hv2] at this
          linear_combination a * hu_eq + b * hv_eq - (t1 - t2) * hbez
      have hcard_leR : (((Finset.Icc (⌊A⌋ + 1) ⌊B⌋).filter fun t => Int.gcd t L = 1).card : ℝ) ≤
          ((S_target.filter fun uv => (r : ℤ) * (uv.1 : ℤ) + (s : ℤ) * (uv.2 : ℤ) = (L : ℤ)).card : ℝ) := by
        exact_mod_cast hcard_le
      have hdiv_le : (Nat.log 2 L : ℝ) / (Y : ℝ) ≤ (3 * (L2 : ℝ)) / (Y : ℝ) :=
        div_le_div_of_nonneg_right hlogLR (by positivity)
      have hℓ_nn : 0 ≤ ℓ L := le_of_lt hpos
      nlinarith [mul_le_mul_of_nonneg_left hdiv_le hℓ_nn]
    · have hℓ0 : ℓ L = 0 := le_antisymm (not_lt.mp hpos) (hℓ_bd L hL).1
      rw [hℓ0, zero_mul, zero_sub]
      have : (0 : ℝ) ≤ ((S_target.filter fun uv => (r : ℤ) * (uv.1 : ℤ) + (s : ℤ) * (uv.2 : ℤ) = (L : ℤ)).card : ℝ) := by positivity
      have : (0 : ℝ) ≤ (L2 : ℝ) := by positivity
      linarith
  have hdisj_sum : ∑ L ∈ Finset.Icc L0 L1,
      ((S_target.filter fun uv => (r : ℤ) * (uv.1 : ℤ) + (s : ℤ) * (uv.2 : ℤ) = (L : ℤ)).card : ℝ) ≤
      (S_target.card : ℝ) := by
    have hnat : ∑ L ∈ Finset.Icc L0 L1,
        (S_target.filter fun uv => (r : ℤ) * (uv.1 : ℤ) + (s : ℤ) * (uv.2 : ℤ) = (L : ℤ)).card ≤
        S_target.card := by
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card
        intro uv huv
        simp only [Finset.mem_biUnion, Finset.mem_filter] at huv
        rcases huv with ⟨_, _, hmem, _⟩; exact hmem
      · intro L1' _ L2' _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro uv h1 h2
        simp only [Finset.mem_filter] at h1 h2
        have : (L1' : ℤ) = (L2' : ℤ) := by linarith
        exact hne (by exact_mod_cast this)
    exact_mod_cast hnat
  set N_L := L1 + 1 - L0
  have hIcc_range : ∀ F : ℕ → ℝ, ∑ L ∈ Finset.Icc L0 L1, F L = ∑ i ∈ Finset.range N_L, F (L0 + i) := by
    intro F
    apply Finset.sum_nbij' (fun L => L - L0) (fun i => L0 + i)
    · intro L hL; simp only [Finset.mem_Icc, Finset.mem_range, N_L] at hL ⊢; omega
    · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range, N_L] at hi ⊢; omega
    · intro L hL; simp only [Finset.mem_Icc] at hL; omega
    · intro i _; omega
    · intro L hL; simp only [Finset.mem_Icc] at hL; congr 1; omega
  have hAbel_f30 : |∑ i ∈ Finset.range N_L, ℓ (L0 + i) * (f30 (L0 + i) - 16 / 25)| ≤ 4 * W_max := by
    have h := abel_unimodal_bound (N := N_L) (g := fun i => ℓ (L0 + i)) (f := fun i => f30 (L0 + i))
      (μ := 16 / 25) (Osc := 2) (M := W_max) (by norm_num) hWmax_nn
      (fun i hi => (hℓ_bd (L0 + i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1)
      (fun i hi => (hℓ_bd (L0 + i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2)
      hℓ_uni (fun m _ => wheel30_shifted_prefix L0 m)
    linarith
  have hAbel_p : ∀ p ∈ (Finset.Icc 6 Y).filter Nat.Prime,
      |∑ i ∈ Finset.range N_L, ℓ (L0 + i) * ((if p ∣ L0 + i then (1 : ℝ) else 0) - 1 / (p : ℝ))| ≤ 4 * W_max := by
    intro p hp
    have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_le
    have h := abel_unimodal_bound (N := N_L) (g := fun i => ℓ (L0 + i))
      (f := fun i => if p ∣ L0 + i then (1 : ℝ) else 0)
      (μ := 1 / (p : ℝ)) (Osc := 2) (M := W_max) (by norm_num) hWmax_nn
      (fun i hi => (hℓ_bd (L0 + i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1)
      (fun i hi => (hℓ_bd (L0 + i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2)
      hℓ_uni (fun m _ => prime_div_shifted_prefix hp1 L0 m)
    linarith
  set sumL := ∑ L ∈ Finset.Icc L0 L1, ℓ L
  have hsumL_nn : 0 ≤ sumL := Finset.sum_nonneg fun L hL => (hℓ_bd L hL).1
  have hsum_f30 : (16 : ℝ) / 25 * sumL - 4 * W_max ≤ ∑ L ∈ Finset.Icc L0 L1, ℓ L * f30 L := by
    rw [hIcc_range (fun L => ℓ L * f30 L)]
    have hdiff : ∑ i ∈ Finset.range N_L, ℓ (L0 + i) * f30 (L0 + i) - 16 / 25 * sumL =
        ∑ i ∈ Finset.range N_L, ℓ (L0 + i) * (f30 (L0 + i) - 16 / 25) := by
      dsimp only [sumL]; rw [hIcc_range ℓ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    linarith [(abs_le.mp hAbel_f30).1]
  have hsum_primes : ∑ L ∈ Finset.Icc L0 L1,
      ℓ L * (∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime, if p ∣ L then (1 : ℝ) / (p : ℝ) else 0) ≤
      (9 : ℝ) / 100 * sumL + 4 * W_max * ((L22 : ℝ) + 10) := by
    have hswap : ∑ L ∈ Finset.Icc L0 L1,
        ℓ L * (∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime, if p ∣ L then (1 : ℝ) / (p : ℝ) else 0) =
        ∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime,
          (1 / (p : ℝ)) * (∑ i ∈ Finset.range N_L, ℓ (L0 + i) * (if p ∣ L0 + i then (1 : ℝ) else 0)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      rw [hIcc_range (fun L => ℓ L * if p ∣ L then (1 : ℝ) / (p : ℝ) else 0)]
      apply Finset.sum_congr rfl; intro i _
      split_ifs <;> ring
    rw [hswap]
    have hterm_p : ∀ p ∈ (Finset.Icc 6 Y).filter Nat.Prime,
        (1 / (p : ℝ)) * (∑ i ∈ Finset.range N_L, ℓ (L0 + i) * (if p ∣ L0 + i then (1 : ℝ) else 0)) ≤
        (1 / ((p : ℝ) ^ 2)) * sumL + (1 / (p : ℝ)) * (4 * W_max) := by
      intro p hp
      have hp_nn : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
      have hdiff : ∑ i ∈ Finset.range N_L, ℓ (L0 + i) * (if p ∣ L0 + i then (1 : ℝ) else 0) -
          (1 / (p : ℝ)) * sumL =
          ∑ i ∈ Finset.range N_L, ℓ (L0 + i) * ((if p ∣ L0 + i then (1 : ℝ) else 0) - 1 / (p : ℝ)) := by
        dsimp only [sumL]; rw [hIcc_range ℓ, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      have hle := (abs_le.mp (hAbel_p p hp)).2
      have hinner : ∑ i ∈ Finset.range N_L, ℓ (L0 + i) * (if p ∣ L0 + i then (1 : ℝ) else 0) ≤
          (1 / (p : ℝ)) * sumL + 4 * W_max := by linarith
      calc (1 / (p : ℝ)) * (∑ i ∈ Finset.range N_L, ℓ (L0 + i) * (if p ∣ L0 + i then (1 : ℝ) else 0))
          ≤ (1 / (p : ℝ)) * ((1 / (p : ℝ)) * sumL + 4 * W_max) :=
            mul_le_mul_of_nonneg_left hinner hp_nn
        _ = (1 / ((p : ℝ) ^ 2)) * sumL + (1 / (p : ℝ)) * (4 * W_max) := by ring
    have hharm : ∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ (L22 : ℝ) + 10 := by
      have hsub : (Finset.Icc 6 Y).filter Nat.Prime ⊆ Finset.Icc 1 Y := by
        intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢; omega
      calc ∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 Y, (1 : ℝ) / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ (Nat.log 2 Y : ℝ) + 1 := harmonic_le_log2 hY_ge
        _ ≤ (L22 : ℝ) + 10 := hlogY
    calc ∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime,
            (1 / (p : ℝ)) * (∑ i ∈ Finset.range N_L, ℓ (L0 + i) * (if p ∣ L0 + i then (1 : ℝ) else 0))
        ≤ ∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime,
            ((1 / ((p : ℝ) ^ 2)) * sumL + (1 / (p : ℝ)) * (4 * W_max)) := Finset.sum_le_sum hterm_p
      _ = (∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)) * sumL +
          (∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) * (4 * W_max) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ (9 : ℝ) / 100 * sumL + ((L22 : ℝ) + 10) * (4 * W_max) := by
          gcongr; exact prime_recip_sq_sum_le Y
      _ = (9 : ℝ) / 100 * sumL + 4 * W_max * ((L22 : ℝ) + 10) := by ring
  have hY_ratio : (3 * (L2 : ℝ)) / (Y : ℝ) = (1 : ℝ) / 100 := by
    have hL2_ne : (L2 : ℝ) ≠ 0 := by
      have : (176 : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast hL2_ge
      linarith
    rw [hY_eq]; push_cast; field_simp; ring
  have hsum_all := Finset.sum_le_sum hline
  have hcard_Icc : ((Finset.Icc L0 L1).card : ℝ) = (N_L : ℝ) := by
    have hnat : (Finset.Icc L0 L1).card = N_L := by
      have : Finset.Icc L0 L1 = (Finset.range N_L).image (fun i => L0 + i) := by
        ext L; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range, N_L]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨L - L0, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
    exact_mod_cast hnat
  have hlhs_expand : ∑ L ∈ Finset.Icc L0 L1,
      (ℓ L * (f30 L -
        (∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime, if p ∣ L then (1 : ℝ) / (p : ℝ) else 0) -
        (3 * (L2 : ℝ)) / (Y : ℝ)) - (9 + 6 * (L2 : ℝ))) =
      (∑ L ∈ Finset.Icc L0 L1, ℓ L * f30 L) -
      (∑ L ∈ Finset.Icc L0 L1, ℓ L * (∑ p ∈ (Finset.Icc 6 Y).filter Nat.Prime, if p ∣ L then (1 : ℝ) / (p : ℝ) else 0)) -
      (1 : ℝ) / 100 * sumL - (N_L : ℝ) * (9 + 6 * (L2 : ℝ)) := by
    rw [hY_ratio]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_Icc]
    have : ∑ L ∈ Finset.Icc L0 L1, ℓ L * ((1 : ℝ) / 100) = (1 : ℝ) / 100 * sumL := by
      dsimp only [sumL]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro L _; ring
    rw [this]
  have hWmax_abel : 4 * W_max + 4 * W_max * ((L22 : ℝ) + 10) ≤ (9 : ℝ) / 1000 * Area_k := by
    have hT0R : (T0 : ℝ) = 1000 * ((L22 : ℝ) + 10) := by rw [hT0_eq]; push_cast; ring
    have hL22_nn : (0 : ℝ) ≤ (L22 : ℝ) := by positivity
    have hden_pos : (0 : ℝ) < (99 : ℝ) / 100 * (T0 : ℝ) := by rw [hT0R]; positivity
    have h1 : 4 * W_max + 4 * W_max * ((L22 : ℝ) + 10) = 4 * ((L22 : ℝ) + 11) * W_max := by ring
    rw [h1]
    calc 4 * ((L22 : ℝ) + 11) * W_max
        ≤ 4 * ((L22 : ℝ) + 11) * (Area_k / ((99 : ℝ) / 100 * (T0 : ℝ))) :=
          mul_le_mul_of_nonneg_left hWmax_le (by positivity)
      _ ≤ (9 : ℝ) / 1000 * Area_k := by
          rw [mul_div_assoc', div_le_iff₀ hden_pos, hT0R]
          nlinarith
  have hWmax_tiny : W_max ≤ (1 : ℝ) / 1000 * Area_k := by
    have hT0_ge : (10000 : ℝ) ≤ (T0 : ℝ) := by
      have : 10000 ≤ T0 := by omega
      exact_mod_cast this
    calc W_max ≤ Area_k / ((99 : ℝ) / 100 * (T0 : ℝ)) := hWmax_le
      _ ≤ (1 : ℝ) / 1000 * Area_k := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
  have hNL_err : (N_L : ℝ) * (9 + 6 * (L2 : ℝ)) ≤ (6 : ℝ) / 1000 * Area_k := by
    have h1 : (N_L : ℝ) * (9 + 6 * (L2 : ℝ)) ≤
        ((s : ℝ) * (H : ℝ) / (u_k : ℝ) + 2 * ((Δ : ℝ) / (Q : ℝ))) * (9 + 6 * (L2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hNL_le (by positivity)
    linarith
  have hfinal : (52 : ℝ) / 100 * Area_k ≤ (S_target.card : ℝ) := by
    have hA1 : (54 : ℝ) / 100 * (Area_k - W_max) ≤ (54 : ℝ) / 100 * sumL := by linarith
    linarith
  rw [hArea_eq] at hfinal hArea_pos
  linarith

private lemma good_term1_aux {q H u_k Δ s Q L2 : ℕ}
    (hq : 10 ^ 53 ≤ q) (hHpow : q ^ 7 ≤ 2304 * H ^ 8)
    (hQ4_le : Q ^ 4 ≤ q) (hsQ : s ≤ Q)
    (hu_pos : 0 < (u_k : ℝ))
    (hΔ_ge : (H : ℝ) / 20000 ≤ (Δ : ℝ) ^ 2)
    (hpoly16 : (9 + 6 * (L2 : ℝ)) ^ 16 ≤ (q : ℝ)) :
    4 * (Q : ℝ) ≤ (Δ : ℝ) ∧
    (s : ℝ) * (H : ℝ) / (u_k : ℝ) * (9 + 6 * (L2 : ℝ)) ≤
      (1 : ℝ) / 1000 * ((99 : ℝ) / 100 * ((H : ℝ) * (Δ : ℝ) / (u_k : ℝ))) := by
  have hq53 : (10 ^ 53 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hHpowR : (q : ℝ) ^ 7 ≤ 2304 * (H : ℝ) ^ 8 := by exact_mod_cast hHpow
  have hQ16 : (Q : ℝ) ^ 16 ≤ (q : ℝ) ^ 4 := by
    calc (Q : ℝ) ^ 16 = ((Q : ℝ) ^ 4) ^ 4 := by ring
      _ ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hQ4_le) 4
  have hΔ16 : (q : ℝ) ^ 7 / (2304 * 20000 ^ 8) ≤ (Δ : ℝ) ^ 16 := by
    have hH8 : (q : ℝ) ^ 7 / 2304 ≤ (H : ℝ) ^ 8 := by rw [div_le_iff₀ (by norm_num)]; linarith
    calc (q : ℝ) ^ 7 / (2304 * 20000 ^ 8)
        = ((q : ℝ) ^ 7 / 2304) / 20000 ^ 8 := by ring
      _ ≤ (H : ℝ) ^ 8 / 20000 ^ 8 := div_le_div_of_nonneg_right hH8 (by norm_num)
      _ = ((H : ℝ) / 20000) ^ 8 := by ring
      _ ≤ ((Δ : ℝ) ^ 2) ^ 8 := pow_le_pow_left₀ (by positivity) hΔ_ge 8
      _ = (Δ : ℝ) ^ 16 := by ring
  constructor
  · have hq3 : (4 : ℝ) ^ 16 * 2304 * 20000 ^ 8 ≤ (q : ℝ) ^ 3 := by
      calc (4 : ℝ) ^ 16 * 2304 * 20000 ^ 8 ≤ (10 ^ 53 : ℝ) ^ 3 := by norm_num
        _ ≤ (q : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hq53 3
    have h1 : (4 * (Q : ℝ)) ^ 16 ≤ (Δ : ℝ) ^ 16 := by
      calc (4 * (Q : ℝ)) ^ 16 = (4 : ℝ) ^ 16 * (Q : ℝ) ^ 16 := by ring
        _ ≤ (4 : ℝ) ^ 16 * (q : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hQ16 (by norm_num)
        _ ≤ (q : ℝ) ^ 7 / (2304 * 20000 ^ 8) := by
            rw [le_div_iff₀ (by norm_num)]
            calc (4 : ℝ) ^ 16 * (q : ℝ) ^ 4 * (2304 * 20000 ^ 8)
                = ((4 : ℝ) ^ 16 * 2304 * 20000 ^ 8) * (q : ℝ) ^ 4 := by ring
              _ ≤ (q : ℝ) ^ 3 * (q : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hq3 (by positivity)
              _ = (q : ℝ) ^ 7 := by ring
        _ ≤ (Δ : ℝ) ^ 16 := hΔ16
    exact le_of_pow_le_pow_left₀ (by norm_num : 16 ≠ 0) (by positivity) h1
  · have hsR_le : (s : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hsQ
    have hs16 : (s : ℝ) ^ 16 ≤ (q : ℝ) ^ 4 :=
      le_trans (pow_le_pow_left₀ (by positivity) hsR_le 16) hQ16
    have hq2 : (100000 : ℝ) ^ 16 * (2304 * 20000 ^ 8) ≤ (99 : ℝ) ^ 16 * (q : ℝ) ^ 2 := by
      calc (100000 : ℝ) ^ 16 * (2304 * 20000 ^ 8) ≤ (99 : ℝ) ^ 16 * (10 ^ 53 : ℝ) ^ 2 := by norm_num
        _ ≤ (99 : ℝ) ^ 16 * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq53 2) (by norm_num)
    have h16 : (100000 * (s : ℝ) * (9 + 6 * (L2 : ℝ))) ^ 16 ≤ (99 * (Δ : ℝ)) ^ 16 := by
      calc (100000 * (s : ℝ) * (9 + 6 * (L2 : ℝ))) ^ 16
          = (100000 : ℝ) ^ 16 * ((s : ℝ) ^ 16 * (9 + 6 * (L2 : ℝ)) ^ 16) := by ring
        _ ≤ (100000 : ℝ) ^ 16 * ((q : ℝ) ^ 4 * (q : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hs16 hpoly16 (by positivity) (by positivity)) (by norm_num)
        _ = (100000 : ℝ) ^ 16 * (q : ℝ) ^ 5 := by ring
        _ ≤ (99 : ℝ) ^ 16 * ((q : ℝ) ^ 7 / (2304 * 20000 ^ 8)) := by
            rw [mul_div_assoc', le_div_iff₀ (by norm_num)]
            calc (100000 : ℝ) ^ 16 * (q : ℝ) ^ 5 * (2304 * 20000 ^ 8)
                = ((100000 : ℝ) ^ 16 * (2304 * 20000 ^ 8)) * (q : ℝ) ^ 5 := by ring
              _ ≤ ((99 : ℝ) ^ 16 * (q : ℝ) ^ 2) * (q : ℝ) ^ 5 := mul_le_mul_of_nonneg_right hq2 (by positivity)
              _ = (99 : ℝ) ^ 16 * (q : ℝ) ^ 7 := by ring
        _ ≤ (99 : ℝ) ^ 16 * (Δ : ℝ) ^ 16 := mul_le_mul_of_nonneg_left hΔ16 (by norm_num)
        _ = (99 * (Δ : ℝ)) ^ 16 := by ring
    have hkey : 100000 * (s : ℝ) * (9 + 6 * (L2 : ℝ)) ≤ 99 * (Δ : ℝ) :=
      le_of_pow_le_pow_left₀ (by norm_num : 16 ≠ 0) (by positivity) h16
    have hmul := mul_le_mul_of_nonneg_right hkey (show (0 : ℝ) ≤ (H : ℝ) / (u_k : ℝ) by positivity)
    linarith [show (s : ℝ) * (H : ℝ) / (u_k : ℝ) * (9 + 6 * (L2 : ℝ)) =
      (s : ℝ) * (9 + 6 * (L2 : ℝ)) * ((H : ℝ) / (u_k : ℝ)) by ring,
      show (H : ℝ) * (Δ : ℝ) / (u_k : ℝ) = (Δ : ℝ) * ((H : ℝ) / (u_k : ℝ)) by ring]

private lemma good_nonzero_slice_aux {q T H u_k Δ r s L : ℕ} {a b : ℤ}
    (hq : 10 ^ 53 ≤ q)
    (hTlo : 292 * q ^ 2 ≤ 1000 * T) (hThi : 1000 * T ≤ 315 * q ^ 2)
    (hH1 : 1 ≤ H) (hHle : H ≤ q)
    (hu_lo : 32 * q / 100 + 1 ≤ u_k) (hu_hi : u_k + Δ ≤ 98 * q / 100 + 1)
    (hΔ1 : 1 ≤ Δ) (hΔsq : (Δ : ℝ) ^ 2 ≤ (H : ℝ) / 10000)
    (hs1 : 1 ≤ s) (hbez : (r : ℤ) * b - (s : ℤ) * a = 1)
    (hγ0 : (r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2) ≠ 0)
    (hpos : 0 < trap (Δ : ℝ) ((99 : ℝ) / 100 * ((s : ℝ) * (H : ℝ) / (u_k : ℝ)))
      |(r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2)|
      ((L : ℝ) - (if 0 < (r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2) then
        (r : ℝ) * (u_k : ℝ) + (s : ℝ) * (T : ℝ) / (u_k : ℝ) + (5 : ℝ) / 1000 * ((s : ℝ) * (H : ℝ) / (u_k : ℝ))
      else
        (r : ℝ) * (u_k : ℝ) + (s : ℝ) * (T : ℝ) / (u_k : ℝ) + (5 : ℝ) / 1000 * ((s : ℝ) * (H : ℝ) / (u_k : ℝ)) +
          ((r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2)) * (Δ : ℝ))) / (s : ℝ)) :
    ∃ A B : ℝ, A ≤ B ∧
      B - A = trap (Δ : ℝ) ((99 : ℝ) / 100 * ((s : ℝ) * (H : ℝ) / (u_k : ℝ)))
        |(r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2)|
        ((L : ℝ) - (if 0 < (r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2) then
          (r : ℝ) * (u_k : ℝ) + (s : ℝ) * (T : ℝ) / (u_k : ℝ) + (5 : ℝ) / 1000 * ((s : ℝ) * (H : ℝ) / (u_k : ℝ))
        else
          (r : ℝ) * (u_k : ℝ) + (s : ℝ) * (T : ℝ) / (u_k : ℝ) + (5 : ℝ) / 1000 * ((s : ℝ) * (H : ℝ) / (u_k : ℝ)) +
            ((r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2)) * (Δ : ℝ))) / (s : ℝ) ∧
      ∀ t ∈ Finset.Icc (⌊A⌋ + 1) ⌊B⌋, Int.gcd t L = 1 →
        0 ≤ b * (L : ℤ) - (s : ℤ) * t ∧ 0 ≤ -a * (L : ℤ) + (r : ℤ) * t ∧
        ((b * (L : ℤ) - (s : ℤ) * t).toNat, (-a * (L : ℤ) + (r : ℤ) * t).toNat) ∈
          (stripSet q T H).filter fun p => u_k ≤ p.1 ∧ p.1 < u_k + Δ := by
  set γ : ℝ := (r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2)
  set m : ℝ := |γ|
  set L_base : ℝ := (r : ℝ) * (u_k : ℝ) + (s : ℝ) * (T : ℝ) / (u_k : ℝ)
  set h_k : ℝ := (s : ℝ) * (H : ℝ) / (u_k : ℝ)
  set L_lo : ℝ := L_base + (5 : ℝ) / 1000 * h_k
  set L_hi : ℝ := L_base + (995 : ℝ) / 1000 * h_k
  set W : ℝ := (99 : ℝ) / 100 * h_k
  set L_start : ℝ := if 0 < γ then L_lo else L_lo + γ * (Δ : ℝ)
  have hu_k_pos : (0 : ℝ) < (u_k : ℝ) := by
    have : 1 ≤ u_k := by omega
    positivity
  have hΔR_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hW_pos : 0 < W := by dsimp only [W, h_k]; positivity
  have hm_pos : 0 < m := abs_pos.mpr hγ0
  have htrap_pos : 0 < trap (Δ : ℝ) W m ((L : ℝ) - L_start) :=
    (div_pos_iff_of_pos_right hsR_pos).mp hpos
  rw [trap_eq_max_min (le_of_lt hΔR_pos) (le_of_lt hW_pos) hm_pos] at htrap_pos
  have hdiff_pos : 0 < min (Δ : ℝ) (((L : ℝ) - L_start) / m) - max 0 (((L : ℝ) - L_start - W) / m) := by
    by_contra hle
    rw [max_eq_left (not_lt.mp hle)] at htrap_pos
    linarith
  have htrap_eq : trap (Δ : ℝ) W m ((L : ℝ) - L_start) =
      min (Δ : ℝ) (((L : ℝ) - L_start) / m) - max 0 (((L : ℝ) - L_start - W) / m) := by
    rw [trap_eq_max_min (le_of_lt hΔR_pos) (le_of_lt hW_pos) hm_pos, max_eq_right (le_of_lt hdiff_pos)]
  by_cases hγp : 0 < γ
  · have hm_eq : m = γ := abs_of_pos hγp
    have hLs_eq : L_start = L_lo := if_pos hγp
    set x_lo : ℝ := max 0 (((L : ℝ) - L_hi) / γ)
    set x_hi : ℝ := min (Δ : ℝ) (((L : ℝ) - L_lo) / γ)
    have hxdiff : x_hi - x_lo = trap (Δ : ℝ) W m ((L : ℝ) - L_start) := by
      rw [htrap_eq, hm_eq, hLs_eq]
      have : (L : ℝ) - L_lo - W = (L : ℝ) - L_hi := by dsimp only [L_lo, L_hi, W]; ring
      rw [this]
    let A : ℝ := ((b * (L : ℤ) - (u_k : ℤ) : ℝ) - x_hi) / (s : ℝ)
    let B : ℝ := ((b * (L : ℤ) - (u_k : ℤ) : ℝ) - x_lo) / (s : ℝ)
    refine ⟨A, B, ?_, ?_, ?_⟩
    · dsimp only [A, B]; apply div_le_div_of_nonneg_right _ (le_of_lt hsR_pos)
      linarith [show 0 < x_hi - x_lo by rw [hxdiff, htrap_eq]; exact hdiff_pos]
    · dsimp only [A, B]; rw [← hxdiff]; ring
    · intro t ht hcop_t
      have ht_gt : A < (t : ℝ) := by
        have h1 : (⌊A⌋ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
        linarith [Int.lt_floor_add_one A]
      have ht_le : (t : ℝ) ≤ B := by
        have h1 : (t : ℝ) ≤ (⌊B⌋ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).2
        linarith [Int.floor_le B]
      set xR : ℝ := (b * (L : ℤ) - (s : ℤ) * t : ℝ) - (u_k : ℝ)
      have hx_lo : x_lo ≤ xR := by
        have h1 : (s : ℝ) * (t : ℝ) ≤ (b * (L : ℤ) - (u_k : ℤ) : ℝ) - x_lo := by
          have := (le_div_iff₀ hsR_pos).mp ht_le; linarith
        dsimp only [xR]; push_cast at h1 ⊢; linarith
      have hx_hi : xR < x_hi := by
        have h1 : (b * (L : ℤ) - (u_k : ℤ) : ℝ) - x_hi < (s : ℝ) * (t : ℝ) := by
          have := (div_lt_iff₀ hsR_pos).mp ht_gt; linarith
        dsimp only [xR]; push_cast at h1 ⊢; linarith
      have hu_lo_t : (u_k : ℤ) ≤ b * (L : ℤ) - (s : ℤ) * t := by
        have : (u_k : ℝ) ≤ (b * (L : ℤ) - (s : ℤ) * t : ℝ) := by
          have := le_trans (le_max_left 0 (((L : ℝ) - L_hi) / γ)) hx_lo
          dsimp only [xR] at this; linarith
        exact_mod_cast this
      have hu_hi_t : b * (L : ℤ) - (s : ℤ) * t < (u_k : ℤ) + (Δ : ℤ) := by
        have : (b * (L : ℤ) - (s : ℤ) * t : ℝ) < ((u_k : ℤ) + (Δ : ℤ) : ℝ) := by
          have := lt_of_lt_of_le hx_hi (min_le_left (Δ : ℝ) _)
          dsimp only [xR] at this; push_cast at this ⊢; linarith
        exact_mod_cast this
      apply unimodular_strip_mem hq hTlo hThi hH1 hHle hu_lo hu_hi hΔsq hs1 hbez hcop_t ⟨hu_lo_t, hu_hi_t⟩
      · have h1 : xR < ((L : ℝ) - L_lo) / γ := lt_of_lt_of_le hx_hi (min_le_right _ _)
        have h2 : γ * xR < (L : ℝ) - L_lo := by have := (lt_div_iff₀ hγp).mp h1; linarith
        dsimp only [L_lo, L_base, γ, h_k, xR] at h2 ⊢; linarith
      · have h1 : ((L : ℝ) - L_hi) / γ ≤ xR := le_trans (le_max_right _ _) hx_lo
        have h2 : (L : ℝ) - L_hi ≤ γ * xR := by have := (div_le_iff₀ hγp).mp h1; linarith
        dsimp only [L_hi, L_base, γ, h_k, xR] at h2 ⊢; linarith
  · have hγn : γ < 0 := lt_of_le_of_ne (not_lt.mp hγp) hγ0
    have hm_eq : m = -γ := abs_of_neg hγn
    have hLs_eq : L_start = L_lo + γ * (Δ : ℝ) := if_neg hγp
    set x_lo : ℝ := max 0 ((L_lo - (L : ℝ)) / m)
    set x_hi : ℝ := min (Δ : ℝ) ((L_hi - (L : ℝ)) / m)
    have h1_eq : min (Δ : ℝ) (((L : ℝ) - L_start) / m) = (Δ : ℝ) - x_lo := by
      have harg : ((L : ℝ) - L_start) / m = (Δ : ℝ) - (L_lo - (L : ℝ)) / m := by
        rw [hLs_eq, hm_eq]; field_simp; ring
      rw [harg]
      dsimp only [x_lo]
      rcases le_total 0 ((L_lo - (L : ℝ)) / m) with h | h
      · rw [max_eq_right h, min_eq_right (by linarith)]
      · rw [max_eq_left h, min_eq_left (by linarith)]; ring
    have h2_eq : max 0 (((L : ℝ) - L_start - W) / m) = (Δ : ℝ) - x_hi := by
      have harg : ((L : ℝ) - L_start - W) / m = (Δ : ℝ) - (L_hi - (L : ℝ)) / m := by
        rw [hLs_eq, hm_eq]; dsimp only [L_lo, L_hi, W]; field_simp; ring
      rw [harg]
      dsimp only [x_hi]
      rcases le_total (Δ : ℝ) ((L_hi - (L : ℝ)) / m) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith)]
    have hxdiff : x_hi - x_lo = trap (Δ : ℝ) W m ((L : ℝ) - L_start) := by
      rw [htrap_eq, h1_eq, h2_eq]; ring
    let A : ℝ := ((b * (L : ℤ) - (u_k : ℤ) : ℝ) - x_hi) / (s : ℝ)
    let B : ℝ := ((b * (L : ℤ) - (u_k : ℤ) : ℝ) - x_lo) / (s : ℝ)
    refine ⟨A, B, ?_, ?_, ?_⟩
    · dsimp only [A, B]; apply div_le_div_of_nonneg_right _ (le_of_lt hsR_pos)
      linarith [show 0 < x_hi - x_lo by rw [hxdiff, htrap_eq]; exact hdiff_pos]
    · dsimp only [A, B]; rw [← hxdiff]; ring
    · intro t ht hcop_t
      have ht_gt : A < (t : ℝ) := by
        have h1 : (⌊A⌋ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
        linarith [Int.lt_floor_add_one A]
      have ht_le : (t : ℝ) ≤ B := by
        have h1 : (t : ℝ) ≤ (⌊B⌋ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).2
        linarith [Int.floor_le B]
      set xR : ℝ := (b * (L : ℤ) - (s : ℤ) * t : ℝ) - (u_k : ℝ)
      have hx_lo : x_lo ≤ xR := by
        have h1 : (s : ℝ) * (t : ℝ) ≤ (b * (L : ℤ) - (u_k : ℤ) : ℝ) - x_lo := by
          have := (le_div_iff₀ hsR_pos).mp ht_le; linarith
        dsimp only [xR]; push_cast at h1 ⊢; linarith
      have hx_hi : xR < x_hi := by
        have h1 : (b * (L : ℤ) - (u_k : ℤ) : ℝ) - x_hi < (s : ℝ) * (t : ℝ) := by
          have := (div_lt_iff₀ hsR_pos).mp ht_gt; linarith
        dsimp only [xR]; push_cast at h1 ⊢; linarith
      have hu_lo_t : (u_k : ℤ) ≤ b * (L : ℤ) - (s : ℤ) * t := by
        have : (u_k : ℝ) ≤ (b * (L : ℤ) - (s : ℤ) * t : ℝ) := by
          have := le_trans (le_max_left 0 ((L_lo - (L : ℝ)) / m)) hx_lo
          dsimp only [xR] at this; linarith
        exact_mod_cast this
      have hu_hi_t : b * (L : ℤ) - (s : ℤ) * t < (u_k : ℤ) + (Δ : ℤ) := by
        have : (b * (L : ℤ) - (s : ℤ) * t : ℝ) < ((u_k : ℤ) + (Δ : ℤ) : ℝ) := by
          have := lt_of_lt_of_le hx_hi (min_le_left (Δ : ℝ) _)
          dsimp only [xR] at this; push_cast at this ⊢; linarith
        exact_mod_cast this
      apply unimodular_strip_mem hq hTlo hThi hH1 hHle hu_lo hu_hi hΔsq hs1 hbez hcop_t ⟨hu_lo_t, hu_hi_t⟩
      · have h1 : (L_lo - (L : ℝ)) / m ≤ xR := le_trans (le_max_right _ _) hx_lo
        have h2 : L_lo - (L : ℝ) ≤ m * xR := by have := (div_le_iff₀ hm_pos).mp h1; linarith
        rw [hm_eq] at h2
        dsimp only [L_lo, L_base, γ, h_k, xR] at h2 ⊢; linarith
      · have h1 : xR < (L_hi - (L : ℝ)) / m := lt_of_lt_of_le hx_hi (min_le_right _ _)
        have h2 : m * xR < L_hi - (L : ℝ) := by have := (lt_div_iff₀ hm_pos).mp h1; linarith
        rw [hm_eq] at h2
        dsimp only [L_hi, L_base, γ, h_k, xR] at h2 ⊢; linarith

private lemma q_sqrt_log_aux {q : ℕ} (hq : 10 ^ 53 ≤ q) :
    176 ≤ Nat.log 2 q ∧
    10 ^ 13 ≤ Nat.sqrt (Nat.sqrt q) ∧
    (Nat.sqrt (Nat.sqrt q)) ^ 4 ≤ q ∧
    q ≤ 16 * (Nat.sqrt (Nat.sqrt q)) ^ 4 ∧
    (Nat.log 2 (300 * Nat.log 2 q) : ℝ) + 1 ≤ (Nat.log 2 (Nat.log 2 q) : ℝ) + 10 ∧
    (7 : ℝ) * (Nat.sqrt (Nat.sqrt q) : ℝ) ≤ (q : ℝ) := by
  set Q := Nat.sqrt (Nat.sqrt q)
  set L2 := Nat.log 2 q
  set L22 := Nat.log 2 L2
  set Y := 300 * L2
  have hL2_ge : 176 ≤ L2 := by
    apply Nat.le_log_of_pow_le (by norm_num)
    calc 2 ^ 176 ≤ 10 ^ 53 := by norm_num
      _ ≤ q := hq
  have hQ_ge : 10 ^ 13 ≤ Q := by
    have h1 : 10 ^ 26 ≤ Nat.sqrt q := Nat.le_sqrt.mpr (by calc 10 ^ 26 * 10 ^ 26 = 10 ^ 52 := by norm_num
      _ ≤ 10 ^ 53 := by norm_num
      _ ≤ q := hq)
    exact Nat.le_sqrt.mpr (by calc 10 ^ 13 * 10 ^ 13 = 10 ^ 26 := by norm_num
      _ ≤ Nat.sqrt q := h1)
  have hQ4_le : Q ^ 4 ≤ q := by
    have h1 : Q ^ 2 ≤ Nat.sqrt q := by rw [sq]; exact Nat.sqrt_le (Nat.sqrt q)
    have h2 : (Nat.sqrt q) ^ 2 ≤ q := by rw [sq]; exact Nat.sqrt_le q
    calc Q ^ 4 = (Q ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt q) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ q := h2
  have hq_le_16Q4 : q ≤ 16 * Q ^ 4 := by
    have h1 : q < (Nat.sqrt q + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt q
    have h2 : Nat.sqrt q < (Q + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (Nat.sqrt q)
    have h3 : Nat.sqrt q + 1 ≤ (Q + 1) ^ 2 := h2
    have h4 : Q + 1 ≤ 2 * Q := by omega
    calc q ≤ (Nat.sqrt q + 1) ^ 2 := le_of_lt h1
      _ ≤ ((Q + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (Q + 1) ^ 4 := by ring
      _ ≤ (2 * Q) ^ 4 := Nat.pow_le_pow_left h4 4
      _ = 16 * Q ^ 4 := by ring
  have hlogY : (Nat.log 2 Y : ℝ) + 1 ≤ (L22 : ℝ) + 10 := by
    have hlt : Y < 2 ^ (L22 + 10) := by
      have h1 : L2 < 2 ^ (L22 + 1) := Nat.lt_pow_succ_log_self (by norm_num) L2
      have h2 : 2 ^ (L22 + 10) = 512 * 2 ^ (L22 + 1) := by rw [pow_add]; norm_num; ring
      dsimp only [Y]; omega
    have hle : Nat.log 2 Y ≤ L22 + 9 := by
      by_contra hgt
      have hge : L22 + 10 ≤ Nat.log 2 Y := by omega
      have hp : 2 ^ (L22 + 10) ≤ Y := le_trans (Nat.pow_le_pow_right (by norm_num) hge) (Nat.pow_log_le_self 2 (by omega))
      omega
    have : (Nat.log 2 Y : ℝ) ≤ (L22 : ℝ) + 9 := by exact_mod_cast hle
    linarith
  have hQ_small : (7 : ℝ) * (Q : ℝ) ≤ (q : ℝ) := by
    have hq100 : (100 : ℝ) ≤ (q : ℝ) := by
      have : 100 ≤ q := le_trans (by norm_num) hq
      exact_mod_cast this
    have h4 : (7 * (Q : ℝ)) ^ 4 ≤ (q : ℝ) ^ 4 := by
      have hQ4R : (Q : ℝ) ^ 4 ≤ (q : ℝ) := by exact_mod_cast hQ4_le
      have hq3 : (7 : ℝ) ^ 4 ≤ (q : ℝ) ^ 3 := by
        calc (7 : ℝ) ^ 4 ≤ (100 : ℝ) ^ 3 := by norm_num
          _ ≤ (q : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hq100 3
      calc (7 * (Q : ℝ)) ^ 4 = (7 : ℝ) ^ 4 * (Q : ℝ) ^ 4 := by ring
        _ ≤ (q : ℝ) ^ 3 * (q : ℝ) := mul_le_mul hq3 hQ4R (by positivity) (by positivity)
        _ = (q : ℝ) ^ 4 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4
  exact ⟨hL2_ge, hQ_ge, hQ4_le, hq_le_16Q4, hlogY, hQ_small⟩

private lemma good_zero_case {q T H u_k Δ r s Q L2 L22 T0 Y : ℕ} {a b : ℤ}
    {L_base h_k L_lo L_hi W Area_k : ℝ}
    (hq : 10 ^ 53 ≤ q)
    (hTlo : 292 * q ^ 2 ≤ 1000 * T) (hThi : 1000 * T ≤ 315 * q ^ 2)
    (hH1 : 1 ≤ H) (hHle : H ≤ q)
    (hu_lo : 32 * q / 100 + 1 ≤ u_k) (hu_hi : u_k + Δ ≤ 98 * q / 100 + 1)
    (hΔ1 : 1 ≤ Δ) (hΔsq : (Δ : ℝ) ^ 2 ≤ (H : ℝ) / 10000)
    (hs1 : 1 ≤ s) (hbez : (r : ℤ) * b - (s : ℤ) * a = 1)
    (hL2_ge : 176 ≤ L2) (hL2_eq : L2 = Nat.log 2 q)
    (hT0_eq : T0 = 1000 * (L22 + 10)) (hY_eq : Y = 300 * L2)
    (hlogY : (Nat.log 2 Y : ℝ) + 1 ≤ (L22 : ℝ) + 10)
    (hLbase_eq : L_base = (r : ℝ) * (u_k : ℝ) + (s : ℝ) * (T : ℝ) / (u_k : ℝ))
    (hhk_eq : h_k = (s : ℝ) * (H : ℝ) / (u_k : ℝ))
    (hLlo_eq : L_lo = L_base + (5 : ℝ) / 1000 * h_k)
    (hLhi_eq : L_hi = L_base + (995 : ℝ) / 1000 * h_k)
    (hW_eq : W = (99 : ℝ) / 100 * h_k)
    (hArea_eq : Area_k = (99 : ℝ) / 100 * ((H : ℝ) * (Δ : ℝ) / (u_k : ℝ)))
    (hArea_pos : 0 < Area_k)
    (hu_k_pos : 0 < (u_k : ℝ)) (hu_k_le : (u_k : ℝ) ≤ (q : ℝ))
    (hL_base_lo : (29 : ℝ) / 100 * (q : ℝ) ≤ L_base)
    (hL_base_hi : L_base ≤ (5 : ℝ) * (Q : ℝ) * (q : ℝ))
    (hhk_le_Qq : h_k ≤ (Q : ℝ) * (q : ℝ))
    (h7Qq_le : (7 : ℝ) * (Q : ℝ) * (q : ℝ) ≤ (q : ℝ) ^ 2)
    (h4_le_ΔQ : (4 : ℝ) ≤ (Δ : ℝ) / (Q : ℝ))
    (hterm1 : (s : ℝ) * (H : ℝ) / (u_k : ℝ) * (9 + 6 * (L2 : ℝ)) ≤ (1 : ℝ) / 1000 * Area_k)
    (hterm23 : (2 * ((Δ : ℝ) / (Q : ℝ))) * (9 + 6 * (L2 : ℝ)) ≤ (5 : ℝ) / 1000 * Area_k)
    (hWmax_from_s : (T0 : ℝ) * (q : ℝ) / (H : ℝ) ≤ (s : ℝ) →
      (Δ : ℝ) / (s : ℝ) ≤ Area_k / ((99 : ℝ) / 100 * (T0 : ℝ)))
    (hγ0 : (r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2) = 0)
    (hgood : (T0 : ℝ) * (q : ℝ) / (H : ℝ) ≤ (s : ℝ) ∨
             (T0 : ℝ) / (Δ : ℝ) ≤ |(r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2)|) :
    (51 : ℝ) / 100 * ((H : ℝ) * (Δ : ℝ) / (u_k : ℝ)) ≤
      (((stripSet q T H).filter fun p => u_k ≤ p.1 ∧ p.1 < u_k + Δ).card : ℝ) := by
  have hq53 : (10 ^ 53 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hHR_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hΔR_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hs_ge : (T0 : ℝ) * (q : ℝ) / (H : ℝ) ≤ (s : ℝ) := by
    rcases hgood with h1 | h2
    · exact h1
    · exfalso
      have hT0_pos : (0 : ℝ) < (T0 : ℝ) := by rw [hT0_eq]; positivity
      have : (T0 : ℝ) / (Δ : ℝ) ≤ 0 := by simpa [hγ0] using h2
      have : (0 : ℝ) < (T0 : ℝ) / (Δ : ℝ) := by positivity
      linarith
  have hT0_ge : (10000 : ℝ) ≤ (T0 : ℝ) := by
    have : 10000 ≤ T0 := by omega
    exact_mod_cast this
  have hk_nn : 0 ≤ h_k := by rw [hhk_eq]; positivity
  have hW_ge2 : (2 : ℝ) ≤ W := by
    have hhk_ge : (T0 : ℝ) ≤ h_k := by
      rw [hhk_eq, le_div_iff₀ hu_k_pos]
      have hsH : (T0 : ℝ) * (q : ℝ) ≤ (s : ℝ) * (H : ℝ) := (div_le_iff₀ hHR_pos).mp hs_ge
      exact le_trans (mul_le_mul_of_nonneg_left hu_k_le (by positivity)) hsH
    rw [hW_eq]; linarith only [hT0_ge, hhk_ge]
  have hL_lo_ge1 : (1 : ℝ) ≤ L_lo := by rw [hLlo_eq]; linarith only [hL_base_lo, hq53, hk_nn]
  have hL_hi_nn : 0 ≤ L_hi := by rw [hLhi_eq]; linarith only [hL_base_lo, hq53, hk_nn]
  set L0 : ℕ := ⌊L_lo⌋₊ + 1
  set L1 : ℕ := ⌊L_hi⌋₊
  have hdiff_W : L_hi - L_lo = W := by rw [hLhi_eq, hLlo_eq, hW_eq]; ring
  have hL01 : L0 ≤ L1 := by
    have h1 : (L0 : ℝ) ≤ L_hi := by
      have hfl := Nat.floor_le (by linarith only [hL_lo_ge1] : 0 ≤ L_lo)
      dsimp only [L0]; push_cast; linarith only [hfl, hdiff_W, hW_ge2]
    exact Nat.le_floor h1
  have hL1_le : (L1 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have hfl := Nat.floor_le hL_hi_nn
    have hLhi_le : L_hi ≤ L_base + h_k := by rw [hLhi_eq]; linarith only [hk_nn]
    have hQq_nn : 0 ≤ (Q : ℝ) * (q : ℝ) := by positivity
    dsimp only [L1]
    linarith only [hfl, hLhi_le, hL_base_hi, hhk_le_Qq, hQq_nn, h7Qq_le]
  have hWmax_le : (Δ : ℝ) / (s : ℝ) ≤ Area_k / ((99 : ℝ) / 100 * (T0 : ℝ)) := hWmax_from_s hs_ge
  apply good_combine_aux (q := q) (T := T) (H := H) (u_k := u_k) (Δ := Δ) (r := r) (s := s)
    (Q := Q) (L2 := L2) (L22 := L22) (T0 := T0) (Y := Y) (L0 := L0) (L1 := L1) (a := a) (b := b)
    (ℓ := fun _ => (Δ : ℝ) / (s : ℝ)) (W_max := (Δ : ℝ) / (s : ℝ)) (Area_k := Area_k)
    hL2_ge hL2_eq hT0_eq hY_eq hlogY hArea_eq hArea_pos hbez hterm1 hterm23
    (by dsimp only [L0]; omega) hL01 hL1_le (by positivity) hWmax_le
    (fun _ _ => ⟨by positivity, le_rfl⟩)
    ⟨0, fun _ _ h => by omega, fun _ _ _ => le_rfl⟩
  · have hcard : ((Finset.Icc L0 L1).card : ℝ) = (⌊L_hi⌋₊ : ℝ) - (⌊L_lo⌋₊ : ℝ) := by
      have hnat : (Finset.Icc L0 L1).card = L1 + 1 - L0 := by
        have : Finset.Icc L0 L1 = (Finset.range (L1 + 1 - L0)).image (fun i => L0 + i) := by
          ext L; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨L - L0, by omega, by omega⟩
          · rintro ⟨i, hi, rfl⟩; omega
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
      rw [hnat]
      have : L1 + 1 - L0 = ⌊L_hi⌋₊ - ⌊L_lo⌋₊ := by dsimp only [L0, L1]; omega
      rw [this]
      have hle_fl : ⌊L_lo⌋₊ ≤ ⌊L_hi⌋₊ := by dsimp only [L0, L1] at hL01; omega
      exact Nat.cast_sub hle_fl
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have h1 : L_hi - 1 < (⌊L_hi⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one L_hi]
    have h2 : (⌊L_lo⌋₊ : ℝ) ≤ L_lo := Nat.floor_le (by linarith only [hL_lo_ge1])
    have hdiff : W - 1 ≤ (⌊L_hi⌋₊ : ℝ) - (⌊L_lo⌋₊ : ℝ) := by linarith only [h1, h2, hdiff_W]
    have hmul := mul_le_mul_of_nonneg_right hdiff (show (0 : ℝ) ≤ (Δ : ℝ) / (s : ℝ) by positivity)
    have hArea_eq' : W * ((Δ : ℝ) / (s : ℝ)) = Area_k := by
      rw [hW_eq, hhk_eq, hArea_eq]; field_simp
    linarith only [hmul, hArea_eq']
  · have hle_fl : ⌊L_lo⌋₊ ≤ ⌊L_hi⌋₊ := by dsimp only [L0, L1] at hL01; omega
    have hcast : ((L1 + 1 - L0 : ℕ) : ℝ) = (⌊L_hi⌋₊ : ℝ) - (⌊L_lo⌋₊ : ℝ) := by
      have : L1 + 1 - L0 = ⌊L_hi⌋₊ - ⌊L_lo⌋₊ := by dsimp only [L0, L1]; omega
      rw [this]; exact Nat.cast_sub hle_fl
    rw [hcast]
    have h1 : (⌊L_hi⌋₊ : ℝ) ≤ L_hi := Nat.floor_le hL_hi_nn
    have h2 : L_lo - 1 < (⌊L_lo⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one L_lo]
    have hW_le : W ≤ (s : ℝ) * (H : ℝ) / (u_k : ℝ) := by rw [hW_eq, ← hhk_eq]; linarith only [hk_nn]
    linarith only [h1, h2, hdiff_W, hW_le, h4_le_ΔQ]
  · intro L hL _
    have hL_ge : L_lo ≤ (L : ℝ) := by
      have h1 : (L0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hL).1
      have h2 := Nat.lt_floor_add_one L_lo
      dsimp only [L0] at h1; push_cast at h1; linarith only [h1, h2]
    have hL_le : (L : ℝ) ≤ L_hi := by
      have h1 : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hL).2
      have h2 := Nat.floor_le hL_hi_nn
      dsimp only [L1] at h1; linarith only [h1, h2]
    let A : ℝ := ((b * (L : ℤ) - (u_k : ℤ) : ℝ) - (Δ : ℝ)) / (s : ℝ)
    let B : ℝ := (b * (L : ℤ) - (u_k : ℤ) : ℝ) / (s : ℝ)
    refine ⟨A, B, ?_, ?_, ?_⟩
    · dsimp only [A, B]; exact div_le_div_of_nonneg_right (by linarith only [hΔR_pos]) (le_of_lt hsR_pos)
    · dsimp only [A, B]; ring
    · intro t ht hcop_t
      have ht_gt : A < (t : ℝ) := by
        have h1 : (⌊A⌋ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
        linarith only [h1, Int.lt_floor_add_one A]
      have ht_le : (t : ℝ) ≤ B := by
        have h1 : (t : ℝ) ≤ (⌊B⌋ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).2
        linarith only [h1, Int.floor_le B]
      have hu_lo_t : (u_k : ℤ) ≤ b * (L : ℤ) - (s : ℤ) * t := by
        have h1 : (s : ℝ) * (t : ℝ) ≤ (b * (L : ℤ) - (u_k : ℤ) : ℝ) := by
          have := (le_div_iff₀ hsR_pos).mp ht_le; linarith
        have h2 : (u_k : ℝ) ≤ (b * (L : ℤ) - (s : ℤ) * t : ℝ) := by push_cast at h1 ⊢; linarith
        exact_mod_cast h2
      have hu_hi_t : b * (L : ℤ) - (s : ℤ) * t < (u_k : ℤ) + (Δ : ℤ) := by
        have h1 : (b * (L : ℤ) - (u_k : ℤ) : ℝ) - (Δ : ℝ) < (s : ℝ) * (t : ℝ) := by
          have := (div_lt_iff₀ hsR_pos).mp ht_gt; linarith
        have h2 : (b * (L : ℤ) - (s : ℤ) * t : ℝ) < ((u_k : ℤ) + (Δ : ℤ) : ℝ) := by
          push_cast at h1 ⊢; linarith
        exact_mod_cast h2
      apply unimodular_strip_mem hq hTlo hThi hH1 hHle hu_lo hu_hi hΔsq hs1 hbez hcop_t ⟨hu_lo_t, hu_hi_t⟩
      · rw [hγ0, zero_mul, add_zero]
        rw [hLlo_eq, hLbase_eq, hhk_eq] at hL_ge; exact hL_ge
      · rw [hγ0, zero_mul, add_zero]
        rw [hLhi_eq, hLbase_eq, hhk_eq] at hL_le; exact hL_le

private lemma good_nonzero_case {q T H u_k Δ r s Q L2 L22 T0 Y : ℕ} {a b : ℤ}
    {γ L_base h_k L_lo L_hi W Area_k : ℝ}
    (hq : 10 ^ 53 ≤ q)
    (hTlo : 292 * q ^ 2 ≤ 1000 * T) (hThi : 1000 * T ≤ 315 * q ^ 2)
    (hH1 : 1 ≤ H) (hHle : H ≤ q)
    (hu_lo : 32 * q / 100 + 1 ≤ u_k) (hu_hi : u_k + Δ ≤ 98 * q / 100 + 1)
    (hΔ1 : 1 ≤ Δ) (hΔsq : (Δ : ℝ) ^ 2 ≤ (H : ℝ) / 10000)
    (hs1 : 1 ≤ s) (hbez : (r : ℤ) * b - (s : ℤ) * a = 1)
    (hL2_ge : 176 ≤ L2) (hL2_eq : L2 = Nat.log 2 q)
    (hT0_eq : T0 = 1000 * (L22 + 10)) (hY_eq : Y = 300 * L2)
    (hlogY : (Nat.log 2 Y : ℝ) + 1 ≤ (L22 : ℝ) + 10)
    (hγ_eq : γ = (r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2))
    (hLbase_eq : L_base = (r : ℝ) * (u_k : ℝ) + (s : ℝ) * (T : ℝ) / (u_k : ℝ))
    (hhk_eq : h_k = (s : ℝ) * (H : ℝ) / (u_k : ℝ))
    (hLlo_eq : L_lo = L_base + (5 : ℝ) / 1000 * h_k)
    (hLhi_eq : L_hi = L_base + (995 : ℝ) / 1000 * h_k)
    (hW_eq : W = (99 : ℝ) / 100 * h_k)
    (hArea_eq : Area_k = (99 : ℝ) / 100 * ((H : ℝ) * (Δ : ℝ) / (u_k : ℝ)))
    (hW_pos : 0 < W) (hArea_pos : 0 < Area_k)
    (hQR : (10 ^ 13 : ℝ) ≤ (Q : ℝ))
    (hu_k_pos : 0 < (u_k : ℝ))
    (hL_base_lo : (29 : ℝ) / 100 * (q : ℝ) ≤ L_base)
    (hL_base_hi : L_base ≤ (5 : ℝ) * (Q : ℝ) * (q : ℝ))
    (hγΔ_le : |γ| * (Δ : ℝ) ≤ (Δ : ℝ) / (Q : ℝ))
    (hΔQ_le : (Δ : ℝ) / (Q : ℝ) ≤ (q : ℝ) / 100)
    (hhk_le_Qq : h_k ≤ (Q : ℝ) * (q : ℝ))
    (h7Qq_le : (7 : ℝ) * (Q : ℝ) * (q : ℝ) ≤ (q : ℝ) ^ 2)
    (h4_le_ΔQ : (4 : ℝ) ≤ (Δ : ℝ) / (Q : ℝ))
    (hterm1 : (s : ℝ) * (H : ℝ) / (u_k : ℝ) * (9 + 6 * (L2 : ℝ)) ≤ (1 : ℝ) / 1000 * Area_k)
    (hterm23 : (2 * ((Δ : ℝ) / (Q : ℝ))) * (9 + 6 * (L2 : ℝ)) ≤ (5 : ℝ) / 1000 * Area_k)
    (hWmax_from_s : (T0 : ℝ) * (q : ℝ) / (H : ℝ) ≤ (s : ℝ) →
      (Δ : ℝ) / (s : ℝ) ≤ Area_k / ((99 : ℝ) / 100 * (T0 : ℝ)))
    (hγ0 : γ ≠ 0)
    (hgood : (T0 : ℝ) * (q : ℝ) / (H : ℝ) ≤ (s : ℝ) ∨ (T0 : ℝ) / (Δ : ℝ) ≤ |γ|) :
    (51 : ℝ) / 100 * ((H : ℝ) * (Δ : ℝ) / (u_k : ℝ)) ≤
      (((stripSet q T H).filter fun p => u_k ≤ p.1 ∧ p.1 < u_k + Δ).card : ℝ) := by
  have hq53 : (10 ^ 53 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hΔR_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hk_nn : 0 ≤ h_k := by rw [hhk_eq]; positivity
  set m : ℝ := |γ|
  have hm_pos : 0 < m := abs_pos.mpr hγ0
  set L_start : ℝ := if 0 < γ then L_lo else L_lo + γ * (Δ : ℝ)
  have hL_start_ge1 : (1 : ℝ) ≤ L_start := by
    have hLlo_ge : (29 : ℝ) / 100 * (q : ℝ) ≤ L_lo := by rw [hLlo_eq]; linarith only [hL_base_lo, hk_nn]
    dsimp only [L_start]
    split_ifs with hpos
    · linarith only [hLlo_ge, hq53]
    · have hneg : -|γ| * (Δ : ℝ) ≤ γ * (Δ : ℝ) :=
        mul_le_mul_of_nonneg_right (neg_abs_le γ) (le_of_lt hΔR_pos)
      linarith only [hLlo_ge, hneg, hγΔ_le, hΔQ_le, hq53]
  have hL_start_le : L_start ≤ L_lo := by
    dsimp only [L_start]
    split_ifs with hpos
    · exact le_rfl
    · have hmul : γ * (Δ : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hpos) (le_of_lt hΔR_pos)
      linarith only [hmul]
  set L0 : ℕ := ⌊L_start⌋₊
  set L1 : ℕ := ⌊L_start + W + m * (Δ : ℝ)⌋₊ + 2
  have hL0_1 : 1 ≤ L0 := Nat.le_floor (by simpa using hL_start_ge1)
  have hL0_le : (L0 : ℝ) ≤ L_start := Nat.floor_le (by linarith only [hL_start_ge1])
  have hL1_ge : L_start + W + m * (Δ : ℝ) + 1 ≤ (L1 : ℝ) := by
    have hfl := Nat.lt_floor_add_one (L_start + W + m * (Δ : ℝ))
    dsimp only [L1]; push_cast; linarith only [hfl]
  have hL01 : L0 ≤ L1 := by
    have hmΔ_nn : 0 ≤ m * (Δ : ℝ) := by positivity
    have : (L0 : ℝ) ≤ (L1 : ℝ) := by linarith only [hL0_le, hL1_ge, hW_pos, hmΔ_nn]
    exact_mod_cast this
  have hL1_le : (L1 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ L_start + W + m * (Δ : ℝ))
    dsimp only [L1]; push_cast
    have hLloW : L_lo + W ≤ L_base + h_k := by rw [hLlo_eq, hW_eq]; linarith only [hk_nn]
    have hmΔ : m * (Δ : ℝ) ≤ (q : ℝ) / 100 := le_trans hγΔ_le hΔQ_le
    have hq_le_Qq : (q : ℝ) ≤ (Q : ℝ) * (q : ℝ) :=
      le_mul_of_one_le_left (by positivity) (le_trans (by norm_num) hQR)
    linarith only [hfl, hL_start_le, hLloW, hL_base_hi, hhk_le_Qq, hmΔ, hq_le_Qq, hq53, h7Qq_le]
  set W_max : ℝ := min (Δ : ℝ) (W / m) / (s : ℝ)
  have hWmax_nn : 0 ≤ W_max := div_nonneg (le_min (le_of_lt hΔR_pos) (by positivity)) (le_of_lt hsR_pos)
  have hWmax_le : W_max ≤ Area_k / ((99 : ℝ) / 100 * (T0 : ℝ)) := by
    have hT0_pos : (0 : ℝ) < (T0 : ℝ) := by rw [hT0_eq]; positivity
    have hden_pos : (0 : ℝ) < (99 : ℝ) / 100 * (T0 : ℝ) := by positivity
    rcases hgood with hs_ge | hm_ge
    · have h1 : W_max ≤ (Δ : ℝ) / (s : ℝ) := div_le_div_of_nonneg_right (min_le_left _ _) (le_of_lt hsR_pos)
      exact le_trans h1 (hWmax_from_s hs_ge)
    · have h1 : W_max ≤ (W / m) / (s : ℝ) := div_le_div_of_nonneg_right (min_le_right _ _) (le_of_lt hsR_pos)
      have h2 : (W / m) / (s : ℝ) = ((99 : ℝ) / 100 * ((H : ℝ) / (u_k : ℝ))) / m := by
        rw [hW_eq, hhk_eq]; field_simp
      have h3 : ((99 : ℝ) / 100 * ((H : ℝ) / (u_k : ℝ))) / m ≤ Area_k / (T0 : ℝ) := by
        rw [hArea_eq, div_le_div_iff₀ hm_pos hT0_pos]
        have hT0_le : (T0 : ℝ) ≤ m * (Δ : ℝ) := (div_le_iff₀ hΔR_pos).mp hm_ge
        have hcoeff : 0 ≤ (99 : ℝ) / 100 * ((H : ℝ) / (u_k : ℝ)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hT0_le hcoeff
        linarith only [hmul, show (99 : ℝ) / 100 * ((H : ℝ) / (u_k : ℝ)) * (m * (Δ : ℝ)) =
          (99 : ℝ) / 100 * ((H : ℝ) * (Δ : ℝ) / (u_k : ℝ)) * m by ring]
      have h4 : Area_k / (T0 : ℝ) ≤ Area_k / ((99 : ℝ) / 100 * (T0 : ℝ)) :=
        div_le_div_of_nonneg_left (le_of_lt hArea_pos) hden_pos (by linarith only [hT0_pos])
      linarith only [h1, h2, h3, h4]
  let ℓ : ℕ → ℝ := fun L => trap (Δ : ℝ) W m ((L : ℝ) - L_start) / (s : ℝ)
  apply good_combine_aux (q := q) (T := T) (H := H) (u_k := u_k) (Δ := Δ) (r := r) (s := s)
    (Q := Q) (L2 := L2) (L22 := L22) (T0 := T0) (Y := Y) (L0 := L0) (L1 := L1) (a := a) (b := b)
    (ℓ := ℓ) (W_max := W_max) (Area_k := Area_k)
    hL2_ge hL2_eq hT0_eq hY_eq hlogY hArea_eq hArea_pos hbez hterm1 hterm23
    hL0_1 hL01 hL1_le hWmax_nn hWmax_le
  · intro L _
    exact ⟨div_nonneg (trap_nonneg (le_of_lt hW_pos) hm_pos _) (le_of_lt hsR_pos),
      div_le_div_of_nonneg_right (trap_le_min (le_of_lt hΔR_pos) (le_of_lt hW_pos) hm_pos _) (le_of_lt hsR_pos)⟩
  · have huni := discrete_unimodal_of_peak (φ := fun z => trap (Δ : ℝ) W m z / (s : ℝ))
      (c := W) (z0 := (L0 : ℝ) - L_start) (N := L1 + 1 - L0)
      (fun z1 z2 h12 h2W => div_le_div_of_nonneg_right (trap_mono_left (le_of_lt hΔR_pos) hm_pos h12 h2W) (le_of_lt hsR_pos))
      (fun z1 z2 hW1 h12 => div_le_div_of_nonneg_right (trap_anti_right (le_of_lt hΔR_pos) (le_of_lt hW_pos) hm_pos hW1 h12) (le_of_lt hsR_pos))
    obtain ⟨k0, hinc, hdec⟩ := huni
    refine ⟨k0, ?_, ?_⟩
    · intro i hi hilt
      have := hinc i hi hilt
      dsimp only [ℓ]; convert this using 2 <;> push_cast <;> ring
    · intro i hi hige
      have := hdec i hi hige
      dsimp only [ℓ]; convert this using 2 <;> push_cast <;> ring
  · have hsum := trap_sum_ge hΔR_pos hW_pos hm_pos hL0_le hL1_ge
    have hdiv : (∑ L ∈ Finset.Icc L0 L1, ℓ L) =
        (∑ L ∈ Finset.Icc L0 L1, trap (Δ : ℝ) W m ((L : ℝ) - L_start)) / (s : ℝ) := by
      dsimp only [ℓ]; rw [Finset.sum_div]
    rw [hdiv]
    have hArea_eq' : (Δ : ℝ) * W / (s : ℝ) = Area_k := by
      rw [hW_eq, hhk_eq, hArea_eq]; field_simp
    have := div_le_div_of_nonneg_right hsum (le_of_lt hsR_pos)
    rw [sub_div, hArea_eq'] at this
    exact this
  · have hcast : ((L1 + 1 - L0 : ℕ) : ℝ) = (L1 : ℝ) + 1 - (L0 : ℝ) := by
      have h1 : L0 ≤ L1 + 1 := by omega
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [hcast]
    have h1 : (L1 : ℝ) ≤ L_start + W + m * (Δ : ℝ) + 2 := by
      have := Nat.floor_le (by positivity : 0 ≤ L_start + W + m * (Δ : ℝ))
      dsimp only [L1]; push_cast; linarith only [this]
    have h2 : L_start - 1 < (L0 : ℝ) := by
      have := Nat.lt_floor_add_one L_start
      dsimp only [L0]; linarith only [this]
    have hW_le : W ≤ (s : ℝ) * (H : ℝ) / (u_k : ℝ) := by rw [hW_eq, ← hhk_eq]; linarith only [hk_nn]
    linarith only [h1, h2, hW_le, hγΔ_le, h4_le_ΔQ]
  · intro L _ hpos
    subst hγ_eq hLbase_eq hhk_eq hLlo_eq hLhi_eq hW_eq
    exact good_nonzero_slice_aux hq hTlo hThi hH1 hHle hu_lo hu_hi hΔ1 hΔsq hs1 hbez hγ0 hpos

private lemma good_subinterval_lower {q T H u_k Δ r s : ℕ}
    (hq : 10 ^ 53 ≤ q)
    (hTlo : 292 * q ^ 2 ≤ 1000 * T) (hThi : 1000 * T ≤ 315 * q ^ 2)
    (hH1 : 1 ≤ H) (hHle : H ≤ q) (hHpow : q ^ 7 ≤ 2304 * H ^ 8)
    (hu_lo : 32 * q / 100 + 1 ≤ u_k) (hu_hi : u_k + Δ ≤ 98 * q / 100 + 1)
    (hΔ1 : 1 ≤ Δ) (hΔsq : (Δ : ℝ) ^ 2 ≤ (H : ℝ) / 10000)
    (hΔ_ge : (H : ℝ) / 20000 ≤ (Δ : ℝ) ^ 2)
    (hs1 : 1 ≤ s) (hsQ : s ≤ Nat.sqrt (Nat.sqrt q)) (hcop : Nat.Coprime r s)
    (hγ : |(r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2)| ≤ 1 / (Nat.sqrt (Nat.sqrt q) : ℝ))
    (hgood : ((1000 * (Nat.log 2 (Nat.log 2 q) + 10) : ℕ) : ℝ) * (q : ℝ) / (H : ℝ) ≤ (s : ℝ) ∨
             ((1000 * (Nat.log 2 (Nat.log 2 q) + 10) : ℕ) : ℝ) / (Δ : ℝ) ≤
               |(r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2)|) :
    (51 : ℝ) / 100 * ((H : ℝ) * (Δ : ℝ) / (u_k : ℝ)) ≤
      (((stripSet q T H).filter fun p => u_k ≤ p.1 ∧ p.1 < u_k + Δ).card : ℝ) := by
  obtain ⟨a, b, hbez⟩ := bezout_coprime hcop
  set Q := Nat.sqrt (Nat.sqrt q)
  set L2 := Nat.log 2 q
  set L22 := Nat.log 2 L2
  set T0 := 1000 * (L22 + 10)
  set Y := 300 * L2
  have hq53 : (10 ^ 53 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  obtain ⟨hL2_ge, hQ_ge, hQ4_le, hq_le_16Q4, hlogY, hQ_small⟩ := q_sqrt_log_aux hq
  have hQR : (10 ^ 13 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hsR_le : (s : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hsQ
  have hHR_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hHR_le : (H : ℝ) ≤ (q : ℝ) := by exact_mod_cast hHle
  have hHpowR : (q : ℝ) ^ 7 ≤ 2304 * (H : ℝ) ^ 8 := by exact_mod_cast hHpow
  have hu_k_ge : (32 : ℝ) / 100 * (q : ℝ) ≤ (u_k : ℝ) := by
    have : 32 * q ≤ 100 * u_k := by omega
    have : (32 : ℝ) * (q : ℝ) ≤ 100 * (u_k : ℝ) := by exact_mod_cast this
    linarith
  have hu_k_le : (u_k : ℝ) ≤ (q : ℝ) := by
    have : u_k ≤ q := by omega
    exact_mod_cast this
  have hu_k_pos : (0 : ℝ) < (u_k : ℝ) := by linarith
  have hΔR_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hT_loR : (292 : ℝ) / 1000 * (q : ℝ) ^ 2 ≤ (T : ℝ) := by
    have : (292 : ℝ) * (q : ℝ) ^ 2 ≤ 1000 * (T : ℝ) := by exact_mod_cast hTlo
    linarith
  have hT_hiR : (T : ℝ) ≤ (315 : ℝ) / 1000 * (q : ℝ) ^ 2 := by
    have : (1000 : ℝ) * (T : ℝ) ≤ 315 * (q : ℝ) ^ 2 := by exact_mod_cast hThi
    linarith
  set γ : ℝ := (r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2)
  set L_base : ℝ := (r : ℝ) * (u_k : ℝ) + (s : ℝ) * (T : ℝ) / (u_k : ℝ)
  set h_k : ℝ := (s : ℝ) * (H : ℝ) / (u_k : ℝ)
  set L_lo : ℝ := L_base + (5 : ℝ) / 1000 * h_k
  set L_hi : ℝ := L_base + (995 : ℝ) / 1000 * h_k
  set W : ℝ := (99 : ℝ) / 100 * h_k
  set Area_k : ℝ := (99 : ℝ) / 100 * ((H : ℝ) * (Δ : ℝ) / (u_k : ℝ))
  have hW_pos : 0 < W := by dsimp only [W, h_k]; positivity
  have hArea_pos : 0 < Area_k := by dsimp only [Area_k]; positivity
  have hr_le : (r : ℝ) ≤ 4 * (s : ℝ) := by
    have h1 : (r : ℝ) ≤ (s : ℝ) * ((T : ℝ) / ((u_k : ℝ) ^ 2)) + 1 / (Q : ℝ) := by
      have := (abs_le.mp hγ).2
      have heq : (s : ℝ) * (T : ℝ) / ((u_k : ℝ) ^ 2) = (s : ℝ) * ((T : ℝ) / ((u_k : ℝ) ^ 2)) := by ring
      linarith
    have hα : (T : ℝ) / ((u_k : ℝ) ^ 2) ≤ (315 : ℝ) / 100 := by
      rw [div_le_iff₀ (by positivity)]
      have hu2 : ((32 : ℝ) / 100 * (q : ℝ)) ^ 2 ≤ (u_k : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hu_k_ge 2
      have hq2_nn : (0 : ℝ) ≤ (q : ℝ) ^ 2 := sq_nonneg _
      have hconst : (315 : ℝ) / 1000 * (q : ℝ) ^ 2 ≤ (315 : ℝ) / 100 * ((32 : ℝ) / 100 * (q : ℝ)) ^ 2 := by
        linarith [show (315 : ℝ) / 100 * ((32 : ℝ) / 100 * (q : ℝ)) ^ 2 = (32256 : ℝ) / 100000 * (q : ℝ) ^ 2 by ring]
      have hmul : (315 : ℝ) / 100 * ((32 : ℝ) / 100 * (q : ℝ)) ^ 2 ≤ (315 : ℝ) / 100 * (u_k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hu2 (by norm_num)
      linarith
    have hinvQ : 1 / (Q : ℝ) ≤ (1 : ℝ) / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have hsα : (s : ℝ) * ((T : ℝ) / ((u_k : ℝ) ^ 2)) ≤ (s : ℝ) * ((315 : ℝ) / 100) :=
      mul_le_mul_of_nonneg_left hα (le_of_lt hsR_pos)
    linarith only [h1, hsα, hinvQ, hs1R]
  have hlog2q_pow : (2 : ℝ) ^ L2 ≤ (q : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : q ≠ 0)
  have hpoly8 : (589824 : ℝ) * (500 * (9 + 6 * (L2 : ℝ))) ^ 8 ≤ (q : ℝ) :=
    le_trans (log2_poly8_le_pow2 hL2_ge) hlog2q_pow
  have hpoly16 : (9 + 6 * (L2 : ℝ)) ^ 16 ≤ (q : ℝ) :=
    le_trans (log2_poly16_le_pow2 hL2_ge) hlog2q_pow
  have hΔ_term1 := good_term1_aux hq hHpow hQ4_le hsQ hu_k_pos hΔ_ge hpoly16
  have hΔ_ge_4Q : 4 * (Q : ℝ) ≤ (Δ : ℝ) := hΔ_term1.1
  have hterm1 : (s : ℝ) * (H : ℝ) / (u_k : ℝ) * (9 + 6 * (L2 : ℝ)) ≤ (1 : ℝ) / 1000 * Area_k := hΔ_term1.2
  have hterm23 : (2 * ((Δ : ℝ) / (Q : ℝ))) * (9 + 6 * (L2 : ℝ)) ≤ (5 : ℝ) / 1000 * Area_k :=
    good_term23_aux hq_le_16Q4 hHpow hu_k_pos hu_k_le (by linarith) hHR_pos hΔR_pos hpoly8
  have hcombine := fun (L0 L1 : ℕ) (ℓ : ℕ → ℝ) (W_max : ℝ) =>
    good_combine_aux (q := q) (T := T) (H := H) (u_k := u_k) (Δ := Δ) (r := r) (s := s)
      (Q := Q) (L2 := L2) (L22 := L22) (T0 := T0) (Y := Y) (L0 := L0) (L1 := L1) (a := a) (b := b)
      (ℓ := ℓ) (W_max := W_max) (Area_k := Area_k)
      hL2_ge rfl rfl rfl hlogY rfl hArea_pos hbez hterm1 hterm23
  have hL_base_lo : (29 : ℝ) / 100 * (q : ℝ) ≤ L_base := by
    dsimp only [L_base]
    have h1 : (292 : ℝ) / 1000 * (q : ℝ) ≤ (s : ℝ) * (T : ℝ) / (u_k : ℝ) := by
      rw [le_div_iff₀ hu_k_pos]
      have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
      have ha : (292 : ℝ) / 1000 * (q : ℝ) * (u_k : ℝ) ≤ (292 : ℝ) / 1000 * (q : ℝ) ^ 2 := by
        calc (292 : ℝ) / 1000 * (q : ℝ) * (u_k : ℝ)
            ≤ (292 : ℝ) / 1000 * (q : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_left hu_k_le (by positivity)
          _ = (292 : ℝ) / 1000 * (q : ℝ) ^ 2 := by ring
      have hb : (292 : ℝ) / 1000 * (q : ℝ) ^ 2 ≤ (s : ℝ) * (T : ℝ) := by
        calc (292 : ℝ) / 1000 * (q : ℝ) ^ 2 ≤ 1 * (T : ℝ) := by linarith
          _ ≤ (s : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_right hs1R (by positivity)
      linarith
    have hru_nn : (0 : ℝ) ≤ (r : ℝ) * (u_k : ℝ) := by positivity
    linarith
  have hL_base_hi : L_base ≤ (5 : ℝ) * (Q : ℝ) * (q : ℝ) := by
    dsimp only [L_base]
    have h1 : (r : ℝ) * (u_k : ℝ) ≤ 4 * (Q : ℝ) * (q : ℝ) := by
      have hrQ : (r : ℝ) ≤ 4 * (Q : ℝ) := by linarith
      exact mul_le_mul hrQ hu_k_le (by positivity) (by positivity)
    have h2 : (s : ℝ) * (T : ℝ) / (u_k : ℝ) ≤ (Q : ℝ) * (q : ℝ) := by
      rw [div_le_iff₀ hu_k_pos]
      have h3 : (s : ℝ) * (T : ℝ) ≤ (Q : ℝ) * ((315 : ℝ) / 1000 * (q : ℝ) ^ 2) :=
        mul_le_mul hsR_le hT_hiR (by positivity) (by positivity)
      have h4 : (Q : ℝ) * ((315 : ℝ) / 1000 * (q : ℝ) ^ 2) ≤ (Q : ℝ) * ((q : ℝ) * (u_k : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hqu : (315 : ℝ) / 1000 * (q : ℝ) ≤ (u_k : ℝ) := by linarith
        calc (315 : ℝ) / 1000 * (q : ℝ) ^ 2 = (q : ℝ) * ((315 : ℝ) / 1000 * (q : ℝ)) := by ring
          _ ≤ (q : ℝ) * (u_k : ℝ) := mul_le_mul_of_nonneg_left hqu (by positivity)
      linarith [show (Q : ℝ) * ((q : ℝ) * (u_k : ℝ)) = (Q : ℝ) * (q : ℝ) * (u_k : ℝ) by ring]
    linarith
  have hγΔ_le : |γ| * (Δ : ℝ) ≤ (Δ : ℝ) / (Q : ℝ) := by
    have := mul_le_mul_of_nonneg_right hγ (le_of_lt hΔR_pos)
    linarith [show 1 / (Q : ℝ) * (Δ : ℝ) = (Δ : ℝ) / (Q : ℝ) by ring]
  have hΔQ_le : (Δ : ℝ) / (Q : ℝ) ≤ (q : ℝ) / 100 := by
    have hΔ_le_q : (Δ : ℝ) ≤ (q : ℝ) := by
      have hsq : (Δ : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := le_trans (by norm_num) hq53
        have hqq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_left (by positivity) hq1
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    rw [div_le_iff₀ (by linarith)]
    have h100Q : (100 : ℝ) ≤ (Q : ℝ) := le_trans (by norm_num) hQR
    calc (Δ : ℝ) ≤ (q : ℝ) := hΔ_le_q
      _ = (q : ℝ) / 100 * 100 := by ring
      _ ≤ (q : ℝ) / 100 * (Q : ℝ) := mul_le_mul_of_nonneg_left h100Q (by positivity)
  have h7Qq_le : (7 : ℝ) * (Q : ℝ) * (q : ℝ) ≤ (q : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hQ_small (by positivity)
  have hhk_le_Qq : h_k ≤ (Q : ℝ) * (q : ℝ) := by
    dsimp only [h_k]
    rw [div_le_iff₀ hu_k_pos]
    have h1 : (s : ℝ) * (H : ℝ) ≤ (Q : ℝ) * (q : ℝ) := mul_le_mul hsR_le hHR_le (by positivity) (by positivity)
    have h2 : (1 : ℝ) ≤ (u_k : ℝ) := by linarith
    exact le_trans h1 (le_mul_of_one_le_right (by positivity) h2)
  have h4_le_ΔQ : (4 : ℝ) ≤ (Δ : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hWmax_from_s : (T0 : ℝ) * (q : ℝ) / (H : ℝ) ≤ (s : ℝ) →
      (Δ : ℝ) / (s : ℝ) ≤ Area_k / ((99 : ℝ) / 100 * (T0 : ℝ)) := by
    intro hs_ge
    dsimp only [Area_k]
    have hden_pos : (0 : ℝ) < (99 : ℝ) / 100 * (T0 : ℝ) := by dsimp only [T0]; positivity
    rw [le_div_iff₀ hden_pos]
    have hsH : (T0 : ℝ) * (q : ℝ) ≤ (s : ℝ) * (H : ℝ) := (div_le_iff₀ hHR_pos).mp hs_ge
    have hTu : (T0 : ℝ) * (u_k : ℝ) ≤ (s : ℝ) * (H : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hu_k_le (by positivity)) hsH
    rw [show (Δ : ℝ) / (s : ℝ) * ((99 : ℝ) / 100 * (T0 : ℝ)) =
      (99 * (Δ : ℝ) * (T0 : ℝ)) / (100 * (s : ℝ)) by ring,
      show (99 : ℝ) / 100 * ((H : ℝ) * (Δ : ℝ) / (u_k : ℝ)) =
      (99 * (H : ℝ) * (Δ : ℝ)) / (100 * (u_k : ℝ)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hTu (show (0 : ℝ) ≤ 9900 * (Δ : ℝ) by positivity)
    linarith [show 9900 * (Δ : ℝ) * ((T0 : ℝ) * (u_k : ℝ)) = 99 * (Δ : ℝ) * (T0 : ℝ) * (100 * (u_k : ℝ)) by ring,
      show 9900 * (Δ : ℝ) * ((s : ℝ) * (H : ℝ)) = 99 * (H : ℝ) * (Δ : ℝ) * (100 * (s : ℝ)) by ring]
  by_cases hγ0 : γ = 0
  · exact good_zero_case hq hTlo hThi hH1 hHle hu_lo hu_hi hΔ1 hΔsq hs1 hbez
      hL2_ge rfl rfl rfl hlogY rfl rfl rfl rfl rfl rfl hArea_pos hu_k_pos hu_k_le
      hL_base_lo hL_base_hi hhk_le_Qq h7Qq_le h4_le_ΔQ hterm1 hterm23 hWmax_from_s hγ0 hgood
  · exact good_nonzero_case hq hTlo hThi hH1 hHle hu_lo hu_hi hΔ1 hΔsq hs1 hbez
      hL2_ge rfl rfl rfl hlogY rfl rfl rfl rfl rfl rfl rfl hW_pos hArea_pos hQR hu_k_pos
      hL_base_lo hL_base_hi hγΔ_le hΔQ_le hhk_le_Qq h7Qq_le h4_le_ΔQ hterm1 hterm23 hWmax_from_s hγ0 hgood

-- ## Section 5: Bad-subinterval bound, 4-band reciprocal sum, and final assembly

private lemma bad_poly_bound {k : ℕ} (hk : 176 ≤ k) :
    (2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 24 * (1000 * ((Nat.log 2 k : ℝ) + 10)) ^ 32 ≤ ((2 : ℝ) ^ k) ^ 5 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hlog176 : Nat.log 2 176 = 7 := by decide
    rw [hlog176]
    norm_num
  | succ k hk ih =>
    have hlog_ge : 7 ≤ Nat.log 2 k := by
      apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ 7 = 128 := by norm_num
        _ ≤ 176 := by norm_num
        _ ≤ k := hk
    have hlog_step : Nat.log 2 (k + 1) ≤ Nat.log 2 k + 1 := by
      have hlt : k + 1 < 2 ^ (Nat.log 2 k + 2) := by
        have h1 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
        have h2 : 2 ^ (Nat.log 2 k + 2) = 2 * 2 ^ (Nat.log 2 k + 1) := by rw [pow_succ']
        omega
      by_contra hgt
      have hge : Nat.log 2 k + 2 ≤ Nat.log 2 (k + 1) := by omega
      have hp : 2 ^ (Nat.log 2 k + 2) ≤ k + 1 :=
        le_trans (Nat.pow_le_pow_right (by norm_num) hge) (Nat.pow_log_le_self 2 (by omega))
      omega
    have hlogR_ge : (7 : ℝ) ≤ (Nat.log 2 k : ℝ) := by exact_mod_cast hlog_ge
    have hlogR_step : (Nat.log 2 (k + 1) : ℝ) ≤ (Nat.log 2 k : ℝ) + 1 := by exact_mod_cast hlog_step
    have hratio : 1000 * ((Nat.log 2 (k + 1) : ℝ) + 10) ≤
        (18 : ℝ) / 17 * (1000 * ((Nat.log 2 k : ℝ) + 10)) := by linarith
    have hpow : (1000 * ((Nat.log 2 (k + 1) : ℝ) + 10)) ^ 32 ≤
        ((18 : ℝ) / 17) ^ 32 * (1000 * ((Nat.log 2 k : ℝ) + 10)) ^ 32 := by
      calc (1000 * ((Nat.log 2 (k + 1) : ℝ) + 10)) ^ 32
          ≤ ((18 : ℝ) / 17 * (1000 * ((Nat.log 2 k : ℝ) + 10))) ^ 32 :=
            pow_le_pow_left₀ (by positivity) hratio 32
        _ = ((18 : ℝ) / 17) ^ 32 * (1000 * ((Nat.log 2 k : ℝ) + 10)) ^ 32 := by ring
    have h18 : ((18 : ℝ) / 17) ^ 32 ≤ 32 := by norm_num
    have h2pow : ((2 : ℝ) ^ (k + 1)) ^ 5 = 32 * ((2 : ℝ) ^ k) ^ 5 := by
      rw [pow_succ']; ring
    rw [h2pow]
    calc (2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 24 * (1000 * ((Nat.log 2 (k + 1) : ℝ) + 10)) ^ 32
        ≤ (2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 24 *
            (((18 : ℝ) / 17) ^ 32 * (1000 * ((Nat.log 2 k : ℝ) + 10)) ^ 32) :=
          mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = ((18 : ℝ) / 17) ^ 32 *
            ((2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 24 * (1000 * ((Nat.log 2 k : ℝ) + 10)) ^ 32) := by ring
      _ ≤ 32 * ((2 : ℝ) ^ k) ^ 5 := mul_le_mul h18 ih (by positivity) (by norm_num)

private lemma band_reciprocal_lower {u_start Δ K lo hi : ℕ}
    (hΔ : 1 ≤ Δ) (hlo_pos : 1 ≤ lo) (hlo : u_start ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ u_start + K * Δ) (hhi_pos : 1 ≤ hi) :
    ((hi - lo : ℕ) : ℝ) / (hi : ℝ) - (Δ : ℝ) / (hi : ℝ) ≤
      ∑ k ∈ (Finset.range K).filter (fun k => lo ≤ u_start + k * Δ ∧ u_start + k * Δ < hi),
        (Δ : ℝ) / ((u_start + k * Δ : ℕ) : ℝ) := by
  set k_lo := (lo - u_start + Δ - 1) / Δ
  set k_hi := (hi - u_start + Δ - 1) / Δ
  have hk_le : k_lo ≤ k_hi := Nat.div_le_div_right (by omega)
  have hk_hi_le : k_hi ≤ K := by
    have h1 : hi - u_start + Δ - 1 < (K + 1) * Δ := by
      have hmul : (K + 1) * Δ = K * Δ + Δ := by ring
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr h1)
  have hsub : Finset.Ico k_lo k_hi ⊆
      (Finset.range K).filter (fun k => lo ≤ u_start + k * Δ ∧ u_start + k * Δ < hi) := by
    intro k hk
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨by omega, ?_, ?_⟩
    · have h1 : lo - u_start + Δ - 1 < k_lo * Δ + Δ := Nat.lt_div_mul_add (by omega)
      have h2 : k_lo * Δ ≤ k * Δ := Nat.mul_le_mul_right Δ hk.1
      omega
    · have h1 : k + 1 ≤ k_hi := by omega
      have h2 : (k + 1) * Δ ≤ hi - u_start + Δ - 1 :=
        le_trans (Nat.mul_le_mul_right Δ h1) (Nat.div_mul_le_self _ _)
      have hmul : (k + 1) * Δ = k * Δ + Δ := by ring
      omega
  have hcard_ge : hi - lo ≤ (k_hi - k_lo) * Δ + Δ := by
    have h1 : k_lo * Δ ≤ lo - u_start + Δ - 1 := Nat.div_mul_le_self _ _
    have h2 : hi - u_start + Δ - 1 < k_hi * Δ + Δ := Nat.lt_div_mul_add (by omega)
    have hmul : (k_hi - k_lo) * Δ + k_lo * Δ = k_hi * Δ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hk_le]
    omega
  have hterm : ∀ k ∈ (Finset.range K).filter (fun k => lo ≤ u_start + k * Δ ∧ u_start + k * Δ < hi),
      (Δ : ℝ) / (hi : ℝ) ≤ (Δ : ℝ) / ((u_start + k * Δ : ℕ) : ℝ) := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    have hpos : 0 < u_start + k * Δ := by omega
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast le_of_lt hk'.2
  have hhiR_pos : (0 : ℝ) < (hi : ℝ) := by positivity
  calc ((hi - lo : ℕ) : ℝ) / (hi : ℝ) - (Δ : ℝ) / (hi : ℝ)
      = (((hi - lo : ℕ) : ℝ) - (Δ : ℝ)) / (hi : ℝ) := by ring
    _ ≤ (((k_hi - k_lo : ℕ) : ℝ) * (Δ : ℝ)) / (hi : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hhiR_pos)
        have hR : ((hi - lo : ℕ) : ℝ) ≤ ((k_hi - k_lo : ℕ) : ℝ) * (Δ : ℝ) + (Δ : ℝ) := by
          exact_mod_cast hcard_ge
        linarith
    _ = ((Finset.Ico k_lo k_hi).card : ℝ) * ((Δ : ℝ) / (hi : ℝ)) := by
        rw [Nat.card_Ico]; ring
    _ = ∑ _k ∈ Finset.Ico k_lo k_hi, (Δ : ℝ) / (hi : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _k ∈ (Finset.range K).filter (fun k => lo ≤ u_start + k * Δ ∧ u_start + k * Δ < hi),
          (Δ : ℝ) / (hi : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ k ∈ (Finset.range K).filter (fun k => lo ≤ u_start + k * Δ ∧ u_start + k * Δ < hi),
          (Δ : ℝ) / ((u_start + k * Δ : ℕ) : ℝ) := Finset.sum_le_sum hterm

private lemma bad_hit_card_le {q T Δ T0 u_start : ℕ} {S : Finset ℕ} {r s : ℕ}
    (hq : 10 ^ 53 ≤ q) (hTlo : 292 * q ^ 2 ≤ 1000 * T) (hΔ1 : 1 ≤ Δ) (hs1 : 1 ≤ s)
    (hS_u : ∀ k ∈ S, 32 * q / 100 + 1 ≤ u_start + k * Δ ∧ u_start + k * Δ ≤ q)
    (hS_hit : ∀ k ∈ S, |(r : ℝ) - (s : ℝ) * (T : ℝ) / (((u_start + k * Δ : ℕ) : ℝ) ^ 2)| < (T0 : ℝ) / (Δ : ℝ)) :
    (S.card : ℝ) ≤ (12 * (T0 : ℝ) * (q : ℝ)) / ((s : ℝ) * (Δ : ℝ) ^ 2) + 1 := by
  by_cases hne : S.Nonempty
  · set k_min := S.min' hne
    set k_max := S.max' hne
    have hmin_mem : k_min ∈ S := Finset.min'_mem _ hne
    have hmax_mem : k_max ∈ S := Finset.max'_mem _ hne
    have hle_mm : k_min ≤ k_max := Finset.min'_le _ _ hmax_mem
    have hsub_Icc : S ⊆ Finset.Icc k_min k_max := fun k hk =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ k hk, Finset.le_max' _ k hk⟩
    have hcard_le : S.card ≤ k_max - k_min + 1 := by
      have := Finset.card_le_card hsub_Icc
      have hIcc : (Finset.Icc k_min k_max).card = k_max - k_min + 1 := by
        have : Finset.Icc k_min k_max = (Finset.range (k_max - k_min + 1)).image (fun i => k_min + i) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨k - k_min, by omega, by omega⟩
          · rintro ⟨i, hi, rfl⟩; omega
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
      omega
    set u1 : ℕ := u_start + k_min * Δ
    set u2 : ℕ := u_start + k_max * Δ
    have h1_lt := hS_hit k_min hmin_mem
    have h2_lt := hS_hit k_max hmax_mem
    have hdiff_lt : (s : ℝ) * ((T : ℝ) / ((u1 : ℝ) ^ 2) - (T : ℝ) / ((u2 : ℝ) ^ 2)) <
        2 * (T0 : ℝ) / (Δ : ℝ) := by
      have h1 := (abs_lt.mp h1_lt).1
      have h2 := (abs_lt.mp h2_lt).2
      have heq : (s : ℝ) * ((T : ℝ) / ((u1 : ℝ) ^ 2) - (T : ℝ) / ((u2 : ℝ) ^ 2)) =
          ((r : ℝ) - (s : ℝ) * (T : ℝ) / ((u2 : ℝ) ^ 2)) -
          ((r : ℝ) - (s : ℝ) * (T : ℝ) / ((u1 : ℝ) ^ 2)) := by ring
      have h2T : 2 * (T0 : ℝ) / (Δ : ℝ) = (T0 : ℝ) / (Δ : ℝ) + (T0 : ℝ) / (Δ : ℝ) := by ring
      linarith
    have hu1_b := hS_u k_min hmin_mem
    have hu2_b := hS_u k_max hmax_mem
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hu1_ge : (32 : ℝ) / 100 * (q : ℝ) ≤ (u1 : ℝ) := by
      have : 32 * q ≤ 100 * u1 := by dsimp only [u1]; omega
      have : (32 : ℝ) * (q : ℝ) ≤ 100 * (u1 : ℝ) := by exact_mod_cast this
      linarith
    have hu2_ge : (32 : ℝ) / 100 * (q : ℝ) ≤ (u2 : ℝ) := by
      have : 32 * q ≤ 100 * u2 := by dsimp only [u2]; omega
      have : (32 : ℝ) * (q : ℝ) ≤ 100 * (u2 : ℝ) := by exact_mod_cast this
      linarith
    have hu1_le : (u1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hu1_b.2
    have hu2_le : (u2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hu2_b.2
    have hu1_pos : (0 : ℝ) < (u1 : ℝ) := by linarith
    have hu2_pos : (0 : ℝ) < (u2 : ℝ) := by linarith
    have hT_loR : (292 : ℝ) / 1000 * (q : ℝ) ^ 2 ≤ (T : ℝ) := by
      have : (292 : ℝ) * (q : ℝ) ^ 2 ≤ 1000 * (T : ℝ) := by exact_mod_cast hTlo
      linarith
    have hu_diff : (u2 : ℝ) - (u1 : ℝ) = ((k_max - k_min : ℕ) : ℝ) * (Δ : ℝ) := by
      have hle_u : u1 ≤ u2 := Nat.add_le_add_left (Nat.mul_le_mul_right Δ hle_mm) _
      have hnat : u2 - u1 = (k_max - k_min) * Δ := by
        dsimp only [u1, u2]
        have : k_min * Δ ≤ k_max * Δ := Nat.mul_le_mul_right Δ hle_mm
        rw [Nat.sub_mul]; omega
      have hR : ((u2 - u1 : ℕ) : ℝ) = ((k_max - k_min : ℕ) : ℝ) * (Δ : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hle_u] at hR; exact hR
    have hslope : (18 : ℝ) / (100 * (q : ℝ)) * (((k_max - k_min : ℕ) : ℝ) * (Δ : ℝ)) ≤
        (T : ℝ) / ((u1 : ℝ) ^ 2) - (T : ℝ) / ((u2 : ℝ) ^ 2) := by
      have halg : (T : ℝ) / ((u1 : ℝ) ^ 2) - (T : ℝ) / ((u2 : ℝ) ^ 2) =
          (T : ℝ) * (((u2 : ℝ) - (u1 : ℝ)) * ((u2 : ℝ) + (u1 : ℝ))) /
            (((u1 : ℝ) ^ 2) * ((u2 : ℝ) ^ 2)) := by
        field_simp; ring
      rw [halg, hu_diff]
      have hnum : (18 : ℝ) / 100 * (q : ℝ) ^ 3 ≤ (T : ℝ) * ((u2 : ℝ) + (u1 : ℝ)) := by
        have hsum_u : (64 : ℝ) / 100 * (q : ℝ) ≤ (u2 : ℝ) + (u1 : ℝ) := by linarith
        calc (18 : ℝ) / 100 * (q : ℝ) ^ 3
            ≤ ((292 : ℝ) / 1000 * (q : ℝ) ^ 2) * ((64 : ℝ) / 100 * (q : ℝ)) := by
              have : (0 : ℝ) ≤ (q : ℝ) ^ 3 := by positivity
              nlinarith
          _ ≤ (T : ℝ) * ((u2 : ℝ) + (u1 : ℝ)) := mul_le_mul hT_loR hsum_u (by positivity) (by positivity)
      have hden : ((u1 : ℝ) ^ 2) * ((u2 : ℝ) ^ 2) ≤ (q : ℝ) ^ 4 := by
        have h1 : (u1 : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
        have h2 : (u2 : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
        calc (u1 : ℝ) ^ 2 * (u2 : ℝ) ^ 2
            ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (q : ℝ) ^ 4 := by ring
      have hfrac : (18 : ℝ) / (100 * (q : ℝ)) ≤
          (T : ℝ) * ((u2 : ℝ) + (u1 : ℝ)) / (((u1 : ℝ) ^ 2) * ((u2 : ℝ) ^ 2)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc (18 : ℝ) * ((u1 : ℝ) ^ 2 * (u2 : ℝ) ^ 2)
            ≤ (18 : ℝ) * (q : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hden (by norm_num)
          _ = (100 * (q : ℝ)) * ((18 : ℝ) / 100 * (q : ℝ) ^ 3) := by ring
          _ ≤ (100 * (q : ℝ)) * ((T : ℝ) * ((u2 : ℝ) + (u1 : ℝ))) :=
              mul_le_mul_of_nonneg_left hnum (by positivity)
          _ = (T : ℝ) * ((u2 : ℝ) + (u1 : ℝ)) * (100 * (q : ℝ)) := by ring
      have hmul := mul_le_mul_of_nonneg_right hfrac
        (show (0 : ℝ) ≤ ((k_max - k_min : ℕ) : ℝ) * (Δ : ℝ) by positivity)
      have hrw : (T : ℝ) * ((u2 : ℝ) + (u1 : ℝ)) / ((u1 : ℝ) ^ 2 * (u2 : ℝ) ^ 2) *
          (((k_max - k_min : ℕ) : ℝ) * (Δ : ℝ)) =
        (T : ℝ) * (((k_max - k_min : ℕ) : ℝ) * (Δ : ℝ) * ((u2 : ℝ) + (u1 : ℝ))) /
          ((u1 : ℝ) ^ 2 * (u2 : ℝ) ^ 2) := by ring
      linarith
    have hsR_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hΔR_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
    have hk_diff_le : ((k_max - k_min : ℕ) : ℝ) ≤ (12 * (T0 : ℝ) * (q : ℝ)) / ((s : ℝ) * (Δ : ℝ) ^ 2) := by
      have h1 : (s : ℝ) * ((18 : ℝ) / (100 * (q : ℝ)) * (((k_max - k_min : ℕ) : ℝ) * (Δ : ℝ))) <
          2 * (T0 : ℝ) / (Δ : ℝ) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hslope (le_of_lt hsR_pos)) hdiff_lt
      rw [le_div_iff₀ (by positivity)]
      have h3 : (s : ℝ) * ((18 : ℝ) / (100 * (q : ℝ)) * (((k_max - k_min : ℕ) : ℝ) * (Δ : ℝ))) *
          (100 * (q : ℝ) * (Δ : ℝ)) < (2 * (T0 : ℝ) / (Δ : ℝ)) * (100 * (q : ℝ) * (Δ : ℝ)) :=
        mul_lt_mul_of_pos_right h1 (by positivity)
      have hL : (s : ℝ) * ((18 : ℝ) / (100 * (q : ℝ)) * (((k_max - k_min : ℕ) : ℝ) * (Δ : ℝ))) *
          (100 * (q : ℝ) * (Δ : ℝ)) = 18 * (((k_max - k_min : ℕ) : ℝ) * ((s : ℝ) * (Δ : ℝ) ^ 2)) := by
        field_simp
      have hR : (2 * (T0 : ℝ) / (Δ : ℝ)) * (100 * (q : ℝ) * (Δ : ℝ)) = 200 * (T0 : ℝ) * (q : ℝ) := by
        field_simp; ring
      have hT0q_nn : (0 : ℝ) ≤ (T0 : ℝ) * (q : ℝ) := by positivity
      linarith
    have hcardR : (S.card : ℝ) ≤ ((k_max - k_min : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    simp; positivity

private lemma bad_terms_aux {q H Δ T0 S0_nat : ℕ}
    (hH1 : 1 ≤ H) (hΔ1 : 1 ≤ Δ)
    (hHpow : q ^ 7 ≤ 2304 * H ^ 8)
    (hΔsq : (Δ : ℝ) ^ 2 ≤ (H : ℝ) / 10000)
    (hΔ_ge : (H : ℝ) / 20000 ≤ (Δ : ℝ) ^ 2)
    (hS0_le : (S0_nat : ℝ) ≤ (T0 : ℝ) * (q : ℝ) / (H : ℝ))
    (hpoly_q5 : (2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 24 * (T0 : ℝ) ^ 32 ≤ (q : ℝ) ^ 5) :
    ((S0_nat : ℝ) * (60 * (T0 : ℝ) * (q : ℝ) / ((Δ : ℝ) ^ 2)) + 5 * (S0_nat : ℝ) ^ 2) * (Δ : ℝ) ≤
      (6 : ℝ) / 1000 * (q : ℝ) := by
  have hHpowR : (q : ℝ) ^ 7 ≤ 2304 * (H : ℝ) ^ 8 := by exact_mod_cast hHpow
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hTermA : (S0_nat : ℝ) * (60 * (T0 : ℝ) * (q : ℝ) / ((Δ : ℝ) ^ 2)) * (Δ : ℝ) ≤ (3 : ℝ) / 1000 * (q : ℝ) := by
    have hstep1 : (S0_nat : ℝ) * (60 * (T0 : ℝ) * (q : ℝ) / ((Δ : ℝ) ^ 2)) * (Δ : ℝ) ≤
        60 * (T0 : ℝ) ^ 2 * (q : ℝ) ^ 2 / ((H : ℝ) * (Δ : ℝ)) := by
      have hΔ_ne : (Δ : ℝ) ≠ 0 := ne_of_gt hΔ_pos
      have heq1 : (S0_nat : ℝ) * (60 * (T0 : ℝ) * (q : ℝ) / ((Δ : ℝ) ^ 2)) * (Δ : ℝ) =
          (S0_nat : ℝ) * (60 * (T0 : ℝ) * (q : ℝ) / (Δ : ℝ)) := by field_simp
      rw [heq1]
      calc (S0_nat : ℝ) * (60 * (T0 : ℝ) * (q : ℝ) / (Δ : ℝ))
          ≤ ((T0 : ℝ) * (q : ℝ) / (H : ℝ)) * (60 * (T0 : ℝ) * (q : ℝ) / (Δ : ℝ)) :=
            mul_le_mul_of_nonneg_right hS0_le (by positivity)
        _ = 60 * (T0 : ℝ) ^ 2 * (q : ℝ) ^ 2 / ((H : ℝ) * (Δ : ℝ)) := by ring
    have hkeyA : 20000 * (T0 : ℝ) ^ 2 * (q : ℝ) ≤ (H : ℝ) * (Δ : ℝ) := by
      have h16 : (20000 * (T0 : ℝ) ^ 2 * (q : ℝ)) ^ 16 ≤ ((H : ℝ) * (Δ : ℝ)) ^ 16 := by
        have hH16 : (q : ℝ) ^ 14 ≤ 2304 ^ 2 * (H : ℝ) ^ 16 := by
          calc (q : ℝ) ^ 14 = ((q : ℝ) ^ 7) ^ 2 := by ring
            _ ≤ (2304 * (H : ℝ) ^ 8) ^ 2 := pow_le_pow_left₀ (by positivity) hHpowR 2
            _ = 2304 ^ 2 * (H : ℝ) ^ 16 := by ring
        have hΔ16 : (q : ℝ) ^ 7 ≤ 2304 * 20000 ^ 8 * (Δ : ℝ) ^ 16 := by
          have h1 : (H : ℝ) ^ 8 ≤ 20000 ^ 8 * (Δ : ℝ) ^ 16 := by
            have h2 : (H : ℝ) ≤ 20000 * (Δ : ℝ) ^ 2 := by linarith
            calc (H : ℝ) ^ 8 ≤ (20000 * (Δ : ℝ) ^ 2) ^ 8 := pow_le_pow_left₀ (by positivity) h2 8
              _ = 20000 ^ 8 * (Δ : ℝ) ^ 16 := by ring
          calc (q : ℝ) ^ 7 ≤ 2304 * (H : ℝ) ^ 8 := hHpowR
            _ ≤ 2304 * (20000 ^ 8 * (Δ : ℝ) ^ 16) := mul_le_mul_of_nonneg_left h1 (by norm_num)
            _ = 2304 * 20000 ^ 8 * (Δ : ℝ) ^ 16 := by ring
        have hHΔ16 : (q : ℝ) ^ 21 ≤ (2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 8 * ((H : ℝ) * (Δ : ℝ)) ^ 16 := by
          calc (q : ℝ) ^ 21 = (q : ℝ) ^ 14 * (q : ℝ) ^ 7 := by ring
            _ ≤ (2304 ^ 2 * (H : ℝ) ^ 16) * (2304 * 20000 ^ 8 * (Δ : ℝ) ^ 16) :=
                mul_le_mul hH16 hΔ16 (by positivity) (by positivity)
            _ = (2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 8 * ((H : ℝ) * (Δ : ℝ)) ^ 16 := by ring
        have hlhs : (2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 8 * (20000 * (T0 : ℝ) ^ 2 * (q : ℝ)) ^ 16 ≤ (q : ℝ) ^ 21 := by
          calc (2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 8 * (20000 * (T0 : ℝ) ^ 2 * (q : ℝ)) ^ 16
              = ((2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 24 * (T0 : ℝ) ^ 32) * (q : ℝ) ^ 16 := by ring
            _ ≤ (q : ℝ) ^ 5 * (q : ℝ) ^ 16 := mul_le_mul_of_nonneg_right hpoly_q5 (by positivity)
            _ = (q : ℝ) ^ 21 := by ring
        have hcomb : (2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 8 * (20000 * (T0 : ℝ) ^ 2 * (q : ℝ)) ^ 16 ≤
            (2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 8 * ((H : ℝ) * (Δ : ℝ)) ^ 16 := le_trans hlhs hHΔ16
        exact le_of_mul_le_mul_left hcomb (by norm_num : (0 : ℝ) < (2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 8)
      exact le_of_pow_le_pow_left₀ (by norm_num : 16 ≠ 0) (by positivity) h16
    have hstep2 : 60 * (T0 : ℝ) ^ 2 * (q : ℝ) ^ 2 / ((H : ℝ) * (Δ : ℝ)) ≤ (3 : ℝ) / 1000 * (q : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hkeyA (show (0 : ℝ) ≤ (3 : ℝ) / 1000 * (q : ℝ) by positivity)
      linarith [show 20000 * (T0 : ℝ) ^ 2 * (q : ℝ) * ((3 : ℝ) / 1000 * (q : ℝ)) =
        60 * (T0 : ℝ) ^ 2 * (q : ℝ) ^ 2 by ring,
        show (H : ℝ) * (Δ : ℝ) * ((3 : ℝ) / 1000 * (q : ℝ)) =
        (3 : ℝ) / 1000 * (q : ℝ) * ((H : ℝ) * (Δ : ℝ)) by ring]
    linarith
  have hTermB : 5 * (S0_nat : ℝ) ^ 2 * (Δ : ℝ) ≤ (3 : ℝ) / 1000 * (q : ℝ) := by
    have hstep1 : 5 * (S0_nat : ℝ) ^ 2 * (Δ : ℝ) ≤ 5 * (T0 : ℝ) ^ 2 * (q : ℝ) ^ 2 * (Δ : ℝ) / ((H : ℝ) ^ 2) := by
      have hsq : (S0_nat : ℝ) ^ 2 ≤ ((T0 : ℝ) * (q : ℝ) / (H : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hS0_le 2
      calc 5 * (S0_nat : ℝ) ^ 2 * (Δ : ℝ)
          ≤ 5 * ((T0 : ℝ) * (q : ℝ) / (H : ℝ)) ^ 2 * (Δ : ℝ) := by gcongr
        _ = 5 * (T0 : ℝ) ^ 2 * (q : ℝ) ^ 2 * (Δ : ℝ) / ((H : ℝ) ^ 2) := by ring
    have hkeyB : 5000 * (T0 : ℝ) ^ 2 * (q : ℝ) * (Δ : ℝ) ≤ 3 * (H : ℝ) ^ 2 := by
      have hsq : (5000 * (T0 : ℝ) ^ 2 * (q : ℝ) * (Δ : ℝ)) ^ 2 ≤ (3 * (H : ℝ) ^ 2) ^ 2 := by
        have hsub : 2500 * (T0 : ℝ) ^ 4 * (q : ℝ) ^ 2 ≤ 9 * (H : ℝ) ^ 3 := by
          have h8 : (2500 * (T0 : ℝ) ^ 4 * (q : ℝ) ^ 2) ^ 8 ≤ (9 * (H : ℝ) ^ 3) ^ 8 := by
            have hH24 : (q : ℝ) ^ 21 ≤ (2304 : ℝ) ^ 3 * (H : ℝ) ^ 24 := by
              calc (q : ℝ) ^ 21 = ((q : ℝ) ^ 7) ^ 3 := by ring
                _ ≤ (2304 * (H : ℝ) ^ 8) ^ 3 := pow_le_pow_left₀ (by positivity) hHpowR 3
                _ = (2304 : ℝ) ^ 3 * (H : ℝ) ^ 24 := by ring
            have hconst : (2304 : ℝ) ^ 3 * (2500 : ℝ) ^ 8 ≤ (9 : ℝ) ^ 8 * ((2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 24) := by
              norm_num
            have hcomb : (2304 : ℝ) ^ 3 * (2500 * (T0 : ℝ) ^ 4 * (q : ℝ) ^ 2) ^ 8 ≤
                (2304 : ℝ) ^ 3 * (9 * (H : ℝ) ^ 3) ^ 8 := by
              calc (2304 : ℝ) ^ 3 * (2500 * (T0 : ℝ) ^ 4 * (q : ℝ) ^ 2) ^ 8
                  = ((2304 : ℝ) ^ 3 * (2500 : ℝ) ^ 8) * ((T0 : ℝ) ^ 32 * (q : ℝ) ^ 16) := by ring
                _ ≤ ((9 : ℝ) ^ 8 * ((2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 24)) * ((T0 : ℝ) ^ 32 * (q : ℝ) ^ 16) :=
                    mul_le_mul_of_nonneg_right hconst (by positivity)
                _ = (9 : ℝ) ^ 8 * (((2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 24 * (T0 : ℝ) ^ 32) * (q : ℝ) ^ 16) := by ring
                _ ≤ (9 : ℝ) ^ 8 * ((q : ℝ) ^ 5 * (q : ℝ) ^ 16) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly_q5 (by positivity)) (by norm_num)
                _ = (9 : ℝ) ^ 8 * (q : ℝ) ^ 21 := by ring
                _ ≤ (9 : ℝ) ^ 8 * ((2304 : ℝ) ^ 3 * (H : ℝ) ^ 24) :=
                    mul_le_mul_of_nonneg_left hH24 (by norm_num)
                _ = (2304 : ℝ) ^ 3 * (9 * (H : ℝ) ^ 3) ^ 8 := by ring
            exact le_of_mul_le_mul_left hcomb (by norm_num : (0 : ℝ) < (2304 : ℝ) ^ 3)
          exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) h8
        calc (5000 * (T0 : ℝ) ^ 2 * (q : ℝ) * (Δ : ℝ)) ^ 2
            = (25000000 * (T0 : ℝ) ^ 4 * (q : ℝ) ^ 2) * (Δ : ℝ) ^ 2 := by ring
          _ ≤ (25000000 * (T0 : ℝ) ^ 4 * (q : ℝ) ^ 2) * ((H : ℝ) / 10000) := by gcongr
          _ = (2500 * (T0 : ℝ) ^ 4 * (q : ℝ) ^ 2) * (H : ℝ) := by ring
          _ ≤ (9 * (H : ℝ) ^ 3) * (H : ℝ) := by gcongr
          _ = (3 * (H : ℝ) ^ 2) ^ 2 := by ring
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    have hstep2 : 5 * (T0 : ℝ) ^ 2 * (q : ℝ) ^ 2 * (Δ : ℝ) / ((H : ℝ) ^ 2) ≤ (3 : ℝ) / 1000 * (q : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hkeyB (show (0 : ℝ) ≤ (q : ℝ) / 1000 by positivity)
      linarith [show 5000 * (T0 : ℝ) ^ 2 * (q : ℝ) * (Δ : ℝ) * ((q : ℝ) / 1000) =
        5 * (T0 : ℝ) ^ 2 * (q : ℝ) ^ 2 * (Δ : ℝ) by ring,
        show 3 * (H : ℝ) ^ 2 * ((q : ℝ) / 1000) = (3 : ℝ) / 1000 * (q : ℝ) * (H : ℝ) ^ 2 by ring]
    linarith
  linarith

private lemma four_band_total_aux {q Δ : ℕ}
    (hq : 10 ^ 53 ≤ q) (hΔ1 : 1 ≤ Δ) (hΔ_small : (Δ : ℝ) ≤ (q : ℝ) / 1000000) :
    (973 : ℝ) / 1000 ≤
      ∑ k ∈ Finset.range ((98 * q / 100 - (32 * q / 100 + 1)) / Δ),
        (Δ : ℝ) / (((32 * q / 100 + 1) + k * Δ : ℕ) : ℝ) := by
  set u_start := 32 * q / 100 + 1
  set u_end := 98 * q / 100
  set K := (u_end - u_start) / Δ
  let u_k : ℕ → ℕ := fun k => u_start + k * Δ
  set b0 := u_start
  set b1 := 44 * q / 100
  set b2 := 58 * q / 100
  set b3 := 76 * q / 100
  set b4 := u_start + K * Δ
  have hq53 : (10 ^ 53 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hb4_ge : u_end - Δ ≤ b4 := by
    have h1 : u_end - u_start < K * Δ + Δ := Nat.lt_div_mul_add (by omega)
    dsimp only [b4, u_start, u_end] at *
    omega
  have hb4_le : b4 ≤ u_end := by
    have : K * Δ ≤ u_end - u_start := Nat.div_mul_le_self _ _
    dsimp only [b4, u_start, u_end] at *; omega
  have hΔ_nat : Δ ≤ q / 1000000 := by
    have : (Δ : ℝ) * 1000000 ≤ (q : ℝ) := by linarith
    have : Δ * 1000000 ≤ q := by exact_mod_cast this
    omega
  let B1 := (Finset.range K).filter fun k => b0 ≤ u_k k ∧ u_k k < b1
  let B2 := (Finset.range K).filter fun k => b1 ≤ u_k k ∧ u_k k < b2
  let B3 := (Finset.range K).filter fun k => b2 ≤ u_k k ∧ u_k k < b3
  let B4 := (Finset.range K).filter fun k => b3 ≤ u_k k ∧ u_k k < b4
  have hdisj12 : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_filter, B1, B2] at h1 h2; omega
  have hdisj12_3 : Disjoint (B1 ∪ B2) B3 := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, B1, B2, B3] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  have hdisj123_4 : Disjoint ((B1 ∪ B2) ∪ B3) B4 := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, B1, B2, B3, B4] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> omega
  have hsub_all : ((B1 ∪ B2) ∪ B3) ∪ B4 ⊆ Finset.range K := by
    intro k hk
    simp only [Finset.mem_union, Finset.mem_filter, B1, B2, B3, B4] at hk
    rcases hk with ((h | h) | h) | h <;> exact h.1
  have hband1 := band_reciprocal_lower (u_start := u_start) (Δ := Δ) (K := K) (lo := b0) (hi := b1)
    hΔ1 (by dsimp only [b0, u_start]; omega) le_rfl (by dsimp only [b0, b1, u_start]; omega)
    (by dsimp only [b1, u_end] at *; omega) (by dsimp only [b1]; omega)
  have hband2 := band_reciprocal_lower (u_start := u_start) (Δ := Δ) (K := K) (lo := b1) (hi := b2)
    hΔ1 (by dsimp only [b1]; omega) (by dsimp only [b1, u_start]; omega) (by dsimp only [b1, b2]; omega)
    (by dsimp only [b2, u_end] at *; omega) (by dsimp only [b2]; omega)
  have hband3 := band_reciprocal_lower (u_start := u_start) (Δ := Δ) (K := K) (lo := b2) (hi := b3)
    hΔ1 (by dsimp only [b2]; omega) (by dsimp only [b2, u_start]; omega) (by dsimp only [b2, b3]; omega)
    (by dsimp only [b3, u_end] at *; omega) (by dsimp only [b3]; omega)
  have hband4 := band_reciprocal_lower (u_start := u_start) (Δ := Δ) (K := K) (lo := b3) (hi := b4)
    hΔ1 (by dsimp only [b3]; omega) (by dsimp only [b3, u_start]; omega) (by dsimp only [b3, u_end] at *; omega)
    le_rfl (by dsimp only [u_end] at *; omega)
  have hv1 : (272 : ℝ) / 1000 ≤ ((b1 - b0 : ℕ) : ℝ) / (b1 : ℝ) - (Δ : ℝ) / (b1 : ℝ) := by
    have hb1_hi : (b1 : ℝ) ≤ (44 : ℝ) / 100 * (q : ℝ) := by
      have : 100 * b1 ≤ 44 * q := by dsimp only [b1]; omega
      have : (100 : ℝ) * (b1 : ℝ) ≤ 44 * (q : ℝ) := by exact_mod_cast this
      linarith
    have hb1_pos : (0 : ℝ) < (b1 : ℝ) := by
      have : 1 ≤ b1 := by dsimp only [b1]; omega
      positivity
    have hnum : (1199 : ℝ) / 10000 * (q : ℝ) ≤ ((b1 - b0 : ℕ) : ℝ) - (Δ : ℝ) := by
      have h1 : 12 * q ≤ 100 * (b1 - b0) + 300 := by dsimp only [b1, b0, u_start]; omega
      have h1R : (12 : ℝ) * (q : ℝ) ≤ 100 * ((b1 - b0 : ℕ) : ℝ) + 300 := by exact_mod_cast h1
      linarith
    rw [← sub_div, le_div_iff₀ hb1_pos]; linarith
  have hv2 : (241 : ℝ) / 1000 ≤ ((b2 - b1 : ℕ) : ℝ) / (b2 : ℝ) - (Δ : ℝ) / (b2 : ℝ) := by
    have hb2_hi : (b2 : ℝ) ≤ (58 : ℝ) / 100 * (q : ℝ) := by
      have : 100 * b2 ≤ 58 * q := by dsimp only [b2]; omega
      have : (100 : ℝ) * (b2 : ℝ) ≤ 58 * (q : ℝ) := by exact_mod_cast this
      linarith
    have hb2_pos : (0 : ℝ) < (b2 : ℝ) := by
      have : 1 ≤ b2 := by dsimp only [b2]; omega
      positivity
    have hnum : (1399 : ℝ) / 10000 * (q : ℝ) ≤ ((b2 - b1 : ℕ) : ℝ) - (Δ : ℝ) := by
      have h1 : 14 * q ≤ 100 * (b2 - b1) + 200 := by dsimp only [b2, b1]; omega
      have h1R : (14 : ℝ) * (q : ℝ) ≤ 100 * ((b2 - b1 : ℕ) : ℝ) + 200 := by exact_mod_cast h1
      linarith
    rw [← sub_div, le_div_iff₀ hb2_pos]; linarith
  have hv3 : (236 : ℝ) / 1000 ≤ ((b3 - b2 : ℕ) : ℝ) / (b3 : ℝ) - (Δ : ℝ) / (b3 : ℝ) := by
    have hb3_hi : (b3 : ℝ) ≤ (76 : ℝ) / 100 * (q : ℝ) := by
      have : 100 * b3 ≤ 76 * q := by dsimp only [b3]; omega
      have : (100 : ℝ) * (b3 : ℝ) ≤ 76 * (q : ℝ) := by exact_mod_cast this
      linarith
    have hb3_pos : (0 : ℝ) < (b3 : ℝ) := by
      have : 1 ≤ b3 := by dsimp only [b3]; omega
      positivity
    have hnum : (1799 : ℝ) / 10000 * (q : ℝ) ≤ ((b3 - b2 : ℕ) : ℝ) - (Δ : ℝ) := by
      have h1 : 18 * q ≤ 100 * (b3 - b2) + 200 := by dsimp only [b3, b2]; omega
      have h1R : (18 : ℝ) * (q : ℝ) ≤ 100 * ((b3 - b2 : ℕ) : ℝ) + 200 := by exact_mod_cast h1
      linarith
    rw [← sub_div, le_div_iff₀ hb3_pos]; linarith
  have hv4 : (224 : ℝ) / 1000 ≤ ((b4 - b3 : ℕ) : ℝ) / (b4 : ℝ) - (Δ : ℝ) / (b4 : ℝ) := by
    have hb4_hi : (b4 : ℝ) ≤ (98 : ℝ) / 100 * (q : ℝ) := by
      have : 100 * b4 ≤ 98 * q := by dsimp only [u_end] at hb4_le; omega
      have : (100 : ℝ) * (b4 : ℝ) ≤ 98 * (q : ℝ) := by exact_mod_cast this
      linarith
    have hb4_pos : (0 : ℝ) < (b4 : ℝ) := by
      have : 1 ≤ b4 := by dsimp only [u_end] at hb4_ge; omega
      positivity
    have hnum : (2198 : ℝ) / 10000 * (q : ℝ) ≤ ((b4 - b3 : ℕ) : ℝ) - (Δ : ℝ) := by
      have h1 : 22 * q ≤ 100 * (b4 - b3) + 200 + 100 * Δ := by
        dsimp only [b3, u_end] at hb4_ge ⊢; omega
      have h1R : (22 : ℝ) * (q : ℝ) ≤ 100 * ((b4 - b3 : ℕ) : ℝ) + 200 + 100 * (Δ : ℝ) := by exact_mod_cast h1
      linarith
    rw [← sub_div, le_div_iff₀ hb4_pos]; linarith
  have hsum_union : ∑ k ∈ ((B1 ∪ B2) ∪ B3) ∪ B4, (Δ : ℝ) / (u_k k : ℝ) =
      (∑ k ∈ B1, (Δ : ℝ) / (u_k k : ℝ)) + (∑ k ∈ B2, (Δ : ℝ) / (u_k k : ℝ)) +
      (∑ k ∈ B3, (Δ : ℝ) / (u_k k : ℝ)) + (∑ k ∈ B4, (Δ : ℝ) / (u_k k : ℝ)) := by
    rw [Finset.sum_union hdisj123_4, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
  have hle_all := Finset.sum_le_sum_of_subset_of_nonneg hsub_all
    (f := fun k => (Δ : ℝ) / (u_k k : ℝ)) (fun _ _ _ => by positivity)
  linarith

private lemma stripSet_card_ge {q : ℕ} (hq : 10 ^ 53 ≤ q) :
    (48 : ℝ) / 100 * (Nat.totient q : ℝ) ≤
      ((stripSet q (totSum (q - 1)) (Nat.totient q)).card : ℝ) := by
  classical
  set T := totSum (q - 1)
  set H := Nat.totient q
  set M := Nat.sqrt H
  set Δ := M / 100
  set Q := Nat.sqrt (Nat.sqrt q)
  set L2 := Nat.log 2 q
  set L22 := Nat.log 2 L2
  set T0 := 1000 * (L22 + 10)
  set u_start := 32 * q / 100 + 1
  set u_end := 98 * q / 100
  set K := (u_end - u_start) / Δ
  let u_k : ℕ → ℕ := fun k => u_start + k * Δ
  have hq53 : (10 ^ 53 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hT_bounds := totSum_bounds (n := q - 1) (by omega)
  have hTlo : 292 * q ^ 2 ≤ 1000 * T := by
    have h1 := hT_bounds.1
    have hsq : 292 * q ^ 2 ≤ 293 * (q - 1) ^ 2 := by
      have hsub : (q - 1 : ℕ) + 1 = q := by omega
      nlinarith
    exact le_trans hsq h1
  have hThi : 1000 * T ≤ 315 * q ^ 2 := by
    have h1 := hT_bounds.2
    have hsq : (q - 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hH1 : 1 ≤ H := Nat.totient_pos.mpr (by omega)
  have hHle : H ≤ q := Nat.totient_le q
  have hHpow : q ^ 7 ≤ 2304 * H ^ 8 := totient_pow8_ge (by omega)
  have hH_ge45 : 10 ^ 45 ≤ H := by
    have h8 : (10 ^ 45 : ℝ) ^ 8 ≤ (H : ℝ) ^ 8 := by
      have h1 : (2304 : ℝ) * (10 ^ 45 : ℝ) ^ 8 ≤ (q : ℝ) ^ 7 := by
        calc (2304 : ℝ) * (10 ^ 45 : ℝ) ^ 8 ≤ (10 ^ 53 : ℝ) ^ 7 := by norm_num
          _ ≤ (q : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) hq53 7
      have h2 : (q : ℝ) ^ 7 ≤ 2304 * (H : ℝ) ^ 8 := by exact_mod_cast hHpow
      linarith
    have hR : (10 ^ 45 : ℝ) ≤ (H : ℝ) := le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) h8
    exact_mod_cast hR
  have hM_ge : 10 ^ 22 ≤ M := Nat.le_sqrt.mpr (by calc 10 ^ 22 * 10 ^ 22 = 10 ^ 44 := by norm_num
    _ ≤ 10 ^ 45 := by norm_num
    _ ≤ H := hH_ge45)
  have hΔ_ge20 : 10 ^ 20 ≤ Δ := by dsimp only [Δ]; omega
  have hΔ1 : 1 ≤ Δ := by omega
  have hΔsq : (Δ : ℝ) ^ 2 ≤ (H : ℝ) / 10000 := by
    have h1 : (100 * Δ) ^ 2 ≤ H := by
      have h100 : 100 * Δ ≤ M := by dsimp only [Δ]; omega
      calc (100 * Δ) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left h100 2
        _ ≤ H := by rw [sq]; exact Nat.sqrt_le H
    have h1R : (100 * (Δ : ℝ)) ^ 2 ≤ (H : ℝ) := by exact_mod_cast h1
    nlinarith
  have hΔ_ge : (H : ℝ) / 20000 ≤ (Δ : ℝ) ^ 2 := by
    have h1 : H ≤ 20000 * Δ ^ 2 := by
      have hM_lt : H < (M + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt H
      have hM_le : M + 1 ≤ 101 * Δ := by dsimp only [Δ]; omega
      calc H ≤ (M + 1) ^ 2 := le_of_lt hM_lt
        _ ≤ (101 * Δ) ^ 2 := Nat.pow_le_pow_left hM_le 2
        _ ≤ 20000 * Δ ^ 2 := by nlinarith
    have h1R : (H : ℝ) ≤ 20000 * (Δ : ℝ) ^ 2 := by exact_mod_cast h1
    linarith
  have hΔ_small : (Δ : ℝ) ≤ (q : ℝ) / 1000000 := by
    have hHleR : (H : ℝ) ≤ (q : ℝ) := by exact_mod_cast hHle
    have hsq : (1000000 * (Δ : ℝ)) ^ 2 ≤ (q : ℝ) ^ 2 := by
      calc (1000000 * (Δ : ℝ)) ^ 2 = (1000000 : ℝ) ^ 2 * (Δ : ℝ) ^ 2 := by ring
        _ ≤ (1000000 : ℝ) ^ 2 * ((H : ℝ) / 10000) := by gcongr
        _ ≤ (1000000 : ℝ) ^ 2 * ((q : ℝ) / 10000) := by gcongr
        _ ≤ (q : ℝ) ^ 2 := by nlinarith
    have hle := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    linarith
  have hQ_ge : 1 ≤ Q := by
    have h1 : 1 ≤ Nat.sqrt q := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hQ_ge13 : 10 ^ 13 ≤ Q := by
    have h1 : 10 ^ 26 ≤ Nat.sqrt q := Nat.le_sqrt.mpr (by calc 10 ^ 26 * 10 ^ 26 = 10 ^ 52 := by norm_num
      _ ≤ 10 ^ 53 := by norm_num
      _ ≤ q := hq)
    exact Nat.le_sqrt.mpr (by calc 10 ^ 13 * 10 ^ 13 = 10 ^ 26 := by norm_num
      _ ≤ Nat.sqrt q := h1)
  have hL2_ge : 176 ≤ L2 := by
    apply Nat.le_log_of_pow_le (by norm_num)
    calc 2 ^ 176 ≤ 10 ^ 53 := by norm_num
      _ ≤ q := hq
  let isGood : ℕ → Prop := fun k =>
    ∃ r s : ℕ, 1 ≤ s ∧ s ≤ Q ∧ Nat.Coprime r s ∧
      |(r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k k : ℝ) ^ 2)| ≤ 1 / (Q : ℝ) ∧
      ((T0 : ℝ) * (q : ℝ) / (H : ℝ) ≤ (s : ℝ) ∨
       (T0 : ℝ) / (Δ : ℝ) ≤ |(r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k k : ℝ) ^ 2)|)
  let Good := (Finset.range K).filter isGood
  let Bad := (Finset.range K).filter (fun k => ¬ isGood k)
  have huk_bounds : ∀ k ∈ Finset.range K,
      32 * q / 100 + 1 ≤ u_k k ∧ u_k k + Δ ≤ 98 * q / 100 + 1 := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    refine ⟨by dsimp only [u_k, u_start]; omega, ?_⟩
    have h1 : (k + 1) * Δ ≤ K * Δ := Nat.mul_le_mul_right Δ (by omega)
    have h2 : K * Δ ≤ u_end - u_start := Nat.div_mul_le_self _ _
    have hmul : (k + 1) * Δ = k * Δ + Δ := by ring
    dsimp only [u_k, u_start, u_end] at *
    omega
  have hBad_bound : (Bad.card : ℝ) * (Δ : ℝ) ≤ (6 : ℝ) / 1000 * (q : ℝ) := by
    set S0_nat : ℕ := ⌊(T0 : ℝ) * (q : ℝ) / (H : ℝ)⌋₊
    let Hit : ℕ → ℕ → Finset ℕ := fun r s =>
      Bad.filter fun k => |(r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k k : ℝ) ^ 2)| < (T0 : ℝ) / (Δ : ℝ)
    have hcover : Bad ⊆ (Finset.Icc 1 S0_nat).biUnion fun s =>
        (Finset.Icc 0 (4 * s)).biUnion fun r => Hit r s := by
      intro k hk
      have hk_rng : k ∈ Finset.range K := (Finset.mem_filter.mp hk).1
      have hk_not : ¬ isGood k := (Finset.mem_filter.mp hk).2
      have hα_nn : 0 ≤ (T : ℝ) / ((u_k k : ℝ) ^ 2) := by positivity
      obtain ⟨r, s, hs1, hsQ, hcop, hdir⟩ := dirichlet_approx hα_nn hQ_ge
      have hdir' : |(r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k k : ℝ) ^ 2)| ≤ 1 / (Q : ℝ) := by
        simpa [mul_div_assoc'] using hdir
      have hnot_or : ¬ ((T0 : ℝ) * (q : ℝ) / (H : ℝ) ≤ (s : ℝ) ∨
          (T0 : ℝ) / (Δ : ℝ) ≤ |(r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k k : ℝ) ^ 2)|) := fun hor =>
        hk_not ⟨r, s, hs1, hsQ, hcop, hdir', hor⟩
      have hs_lt : (s : ℝ) < (T0 : ℝ) * (q : ℝ) / (H : ℝ) := not_le.mp (fun h => hnot_or (Or.inl h))
      have hγ_lt : |(r : ℝ) - (s : ℝ) * (T : ℝ) / ((u_k k : ℝ) ^ 2)| < (T0 : ℝ) / (Δ : ℝ) :=
        not_le.mp (fun h => hnot_or (Or.inr h))
      have hs_le_S0 : s ≤ S0_nat := Nat.le_floor (le_of_lt hs_lt)
      have hr_le : r ≤ 4 * s := by
        have huk_ge : (32 : ℝ) / 100 * (q : ℝ) ≤ (u_k k : ℝ) := by
          have := (huk_bounds k hk_rng).1
          have : 32 * q ≤ 100 * u_k k := by omega
          have : (32 : ℝ) * (q : ℝ) ≤ 100 * (u_k k : ℝ) := by exact_mod_cast this
          linarith
        have hT_hiR : (T : ℝ) ≤ (315 : ℝ) / 1000 * (q : ℝ) ^ 2 := by
          have : (1000 : ℝ) * (T : ℝ) ≤ 315 * (q : ℝ) ^ 2 := by exact_mod_cast hThi
          linarith
        have hα_le : (T : ℝ) / ((u_k k : ℝ) ^ 2) ≤ (315 : ℝ) / 100 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have hQR : (10 ^ 13 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge13
        have hinvQ : 1 / (Q : ℝ) ≤ (1 : ℝ) / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hr1 := (abs_le.mp hdir').2
        have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        have hrR : (r : ℝ) ≤ 4 * (s : ℝ) := by
          have : (s : ℝ) * (T : ℝ) / ((u_k k : ℝ) ^ 2) = (s : ℝ) * ((T : ℝ) / ((u_k k : ℝ) ^ 2)) := by ring
          nlinarith
        exact_mod_cast hrR
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Hit]
      exact ⟨s, ⟨hs1, hs_le_S0⟩, r, ⟨Nat.zero_le r, hr_le⟩, hk, hγ_lt⟩
    have hHit_card : ∀ r s : ℕ, 1 ≤ s →
        ((Hit r s).card : ℝ) ≤ (12 * (T0 : ℝ) * (q : ℝ)) / ((s : ℝ) * (Δ : ℝ) ^ 2) + 1 := by
      intro r s hs1
      refine bad_hit_card_le (u_start := u_start) (r := r) hq hTlo hΔ1 hs1 ?_ ?_
      · intro k hk
        have hk_rng := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
        have hb := huk_bounds k hk_rng
        dsimp only [u_k] at hb
        exact ⟨hb.1, by omega⟩
      · intro k hk
        exact (Finset.mem_filter.mp hk).2
    have hBad_sum : (Bad.card : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 S0_nat, ∑ r ∈ Finset.Icc 0 (4 * s), ((Hit r s).card : ℝ) := by
      have hnat : Bad.card ≤ ∑ s ∈ Finset.Icc 1 S0_nat, ∑ r ∈ Finset.Icc 0 (4 * s), (Hit r s).card := by
        calc Bad.card
            ≤ ((Finset.Icc 1 S0_nat).biUnion fun s => (Finset.Icc 0 (4 * s)).biUnion fun r => Hit r s).card :=
              Finset.card_le_card hcover
          _ ≤ ∑ s ∈ Finset.Icc 1 S0_nat, ((Finset.Icc 0 (4 * s)).biUnion fun r => Hit r s).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ s ∈ Finset.Icc 1 S0_nat, ∑ r ∈ Finset.Icc 0 (4 * s), (Hit r s).card :=
              Finset.sum_le_sum fun s _ => Finset.card_biUnion_le
      exact_mod_cast hnat
    have hBad_alg : (Bad.card : ℝ) ≤
        (S0_nat : ℝ) * (60 * (T0 : ℝ) * (q : ℝ) / ((Δ : ℝ) ^ 2)) + 5 * (S0_nat : ℝ) ^ 2 := by
      have hinner : ∀ s ∈ Finset.Icc 1 S0_nat,
          ∑ r ∈ Finset.Icc 0 (4 * s), ((Hit r s).card : ℝ) ≤
            60 * (T0 : ℝ) * (q : ℝ) / ((Δ : ℝ) ^ 2) + 5 * (S0_nat : ℝ) := by
        intro s hs
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
        have hsS : s ≤ S0_nat := (Finset.mem_Icc.mp hs).2
        have hcard_r : (Finset.Icc 0 (4 * s)).card = 4 * s + 1 := by
          have : Finset.Icc 0 (4 * s) = Finset.range (4 * s + 1) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_range]; omega
          rw [this, Finset.card_range]
        have h5s : ((4 * s + 1 : ℕ) : ℝ) ≤ 5 * (s : ℝ) := by
          have : 4 * s + 1 ≤ 5 * s := by omega
          exact_mod_cast this
        calc ∑ r ∈ Finset.Icc 0 (4 * s), ((Hit r s).card : ℝ)
            ≤ ∑ _r ∈ Finset.Icc 0 (4 * s),
                ((12 * (T0 : ℝ) * (q : ℝ)) / ((s : ℝ) * (Δ : ℝ) ^ 2) + 1) :=
              Finset.sum_le_sum fun r _ => hHit_card r s hs1
          _ = ((4 * s + 1 : ℕ) : ℝ) * ((12 * (T0 : ℝ) * (q : ℝ)) / ((s : ℝ) * (Δ : ℝ) ^ 2) + 1) := by
              rw [Finset.sum_const, hcard_r, nsmul_eq_mul]
          _ ≤ (5 * (s : ℝ)) * ((12 * (T0 : ℝ) * (q : ℝ)) / ((s : ℝ) * (Δ : ℝ) ^ 2) + 1) :=
              mul_le_mul_of_nonneg_right h5s (by positivity)
          _ = 60 * (T0 : ℝ) * (q : ℝ) / ((Δ : ℝ) ^ 2) + 5 * (s : ℝ) := by
              have hs_ne : (s : ℝ) ≠ 0 := by positivity
              field_simp; ring
          _ ≤ 60 * (T0 : ℝ) * (q : ℝ) / ((Δ : ℝ) ^ 2) + 5 * (S0_nat : ℝ) := by
              have : (s : ℝ) ≤ (S0_nat : ℝ) := by exact_mod_cast hsS
              linarith
      calc (Bad.card : ℝ)
          ≤ ∑ s ∈ Finset.Icc 1 S0_nat, (60 * (T0 : ℝ) * (q : ℝ) / ((Δ : ℝ) ^ 2) + 5 * (S0_nat : ℝ)) :=
            le_trans hBad_sum (Finset.sum_le_sum hinner)
        _ = ((Finset.Icc 1 S0_nat).card : ℝ) *
              (60 * (T0 : ℝ) * (q : ℝ) / ((Δ : ℝ) ^ 2) + 5 * (S0_nat : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (S0_nat : ℝ) * (60 * (T0 : ℝ) * (q : ℝ) / ((Δ : ℝ) ^ 2)) + 5 * (S0_nat : ℝ) ^ 2 := by
            rw [card_Icc_one]; ring
    have hS0_le : (S0_nat : ℝ) ≤ (T0 : ℝ) * (q : ℝ) / (H : ℝ) := Nat.floor_le (by positivity)
    have hT0R : (T0 : ℝ) = 1000 * ((Nat.log 2 L2 : ℝ) + 10) := by
      dsimp only [T0, L22]; push_cast; ring
    have hpoly_q5 : (2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 24 * (T0 : ℝ) ^ 32 ≤ (q : ℝ) ^ 5 := by
      rw [hT0R]
      have h2L2 : (2 : ℝ) ^ L2 ≤ (q : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : q ≠ 0)
      calc (2304 : ℝ) ^ 3 * (20000 : ℝ) ^ 24 * (1000 * ((Nat.log 2 L2 : ℝ) + 10)) ^ 32
          ≤ ((2 : ℝ) ^ L2) ^ 5 := bad_poly_bound hL2_ge
        _ ≤ (q : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h2L2 5
    have hterms := bad_terms_aux hH1 hΔ1 hHpow hΔsq hΔ_ge hS0_le hpoly_q5
    have hmulΔ := mul_le_mul_of_nonneg_right hBad_alg (show (0 : ℝ) ≤ (Δ : ℝ) by positivity)
    linarith
  have hGood_recip : (95 : ℝ) / 100 ≤ ∑ k ∈ Good, (Δ : ℝ) / (u_k k : ℝ) := by
    have htotal : (973 : ℝ) / 1000 ≤ ∑ k ∈ Finset.range K, (Δ : ℝ) / (u_k k : ℝ) :=
      four_band_total_aux hq hΔ1 hΔ_small
    have hsplit_GB : ∑ k ∈ Finset.range K, (Δ : ℝ) / (u_k k : ℝ) =
        (∑ k ∈ Good, (Δ : ℝ) / (u_k k : ℝ)) + (∑ k ∈ Bad, (Δ : ℝ) / (u_k k : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range K) isGood _).symm
    have hBad_recip : ∑ k ∈ Bad, (Δ : ℝ) / (u_k k : ℝ) ≤ (2 : ℝ) / 100 := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have hterm : ∀ k ∈ Bad, (Δ : ℝ) / (u_k k : ℝ) ≤ (Δ : ℝ) / ((32 : ℝ) / 100 * (q : ℝ)) := by
        intro k hk
        have hk_rng := (Finset.mem_filter.mp hk).1
        have huk_ge : (32 : ℝ) / 100 * (q : ℝ) ≤ (u_k k : ℝ) := by
          have := (huk_bounds k hk_rng).1
          have : 32 * q ≤ 100 * u_k k := by omega
          have : (32 : ℝ) * (q : ℝ) ≤ 100 * (u_k k : ℝ) := by exact_mod_cast this
          linarith
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) huk_ge
      calc ∑ k ∈ Bad, (Δ : ℝ) / (u_k k : ℝ)
          ≤ ∑ _k ∈ Bad, (Δ : ℝ) / ((32 : ℝ) / 100 * (q : ℝ)) := Finset.sum_le_sum hterm
        _ = ((Bad.card : ℝ) * (Δ : ℝ)) / ((32 : ℝ) / 100 * (q : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((6 : ℝ) / 1000 * (q : ℝ)) / ((32 : ℝ) / 100 * (q : ℝ)) :=
            div_le_div_of_nonneg_right hBad_bound (by positivity)
        _ ≤ (2 : ℝ) / 100 := by
            rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hGood_sum : (51 : ℝ) / 100 * (H : ℝ) * (∑ k ∈ Good, (Δ : ℝ) / (u_k k : ℝ)) ≤
      ((stripSet q T H).card : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (Good : Set ℕ)
        (fun k => (stripSet q T H).filter fun p => u_k k ≤ p.1 ∧ p.1 < u_k k + Δ) := by
      intro k1 _ k2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, u_k] at hp1 hp2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (k1 + 1) * Δ ≤ k2 * Δ := Nat.mul_le_mul_right Δ (by omega)
        have h2 : (k1 + 1) * Δ = k1 * Δ + Δ := by ring
        omega
      · have h1 : (k2 + 1) * Δ ≤ k1 * Δ := Nat.mul_le_mul_right Δ (by omega)
        have h2 : (k2 + 1) * Δ = k2 * Δ + Δ := by ring
        omega
    have hcard_le : ∑ k ∈ Good,
        ((stripSet q T H).filter fun p => u_k k ≤ p.1 ∧ p.1 < u_k k + Δ).card ≤
        (stripSet q T H).card := by
      rw [← Finset.card_biUnion hdisj]
      apply Finset.card_le_card
      intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_filter] at hp
      rcases hp with ⟨_, _, hmem, _⟩; exact hmem
    have hcard_leR : ∑ k ∈ Good,
        (((stripSet q T H).filter fun p => u_k k ≤ p.1 ∧ p.1 < u_k k + Δ).card : ℝ) ≤
        ((stripSet q T H).card : ℝ) := by exact_mod_cast hcard_le
    have hterm : ∀ k ∈ Good,
        (51 : ℝ) / 100 * (H : ℝ) * ((Δ : ℝ) / (u_k k : ℝ)) ≤
          (((stripSet q T H).filter fun p => u_k k ≤ p.1 ∧ p.1 < u_k k + Δ).card : ℝ) := by
      intro k hk
      have hk_rng := (Finset.mem_filter.mp hk).1
      obtain ⟨r, s, hs1, hsQ, hcop, hγ, hgood⟩ := (Finset.mem_filter.mp hk).2
      have hlo := (huk_bounds k hk_rng).1
      have hhi := (huk_bounds k hk_rng).2
      have hsub := good_subinterval_lower hq hTlo hThi hH1 hHle hHpow hlo hhi hΔ1 hΔsq hΔ_ge
        hs1 hsQ hcop hγ hgood
      linarith [show (51 : ℝ) / 100 * (H : ℝ) * ((Δ : ℝ) / (u_k k : ℝ)) =
        (51 : ℝ) / 100 * ((H : ℝ) * (Δ : ℝ) / (u_k k : ℝ)) by ring]
    calc (51 : ℝ) / 100 * (H : ℝ) * (∑ k ∈ Good, (Δ : ℝ) / (u_k k : ℝ))
        = ∑ k ∈ Good, (51 : ℝ) / 100 * (H : ℝ) * ((Δ : ℝ) / (u_k k : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Good,
            (((stripSet q T H).filter fun p => u_k k ≤ p.1 ∧ p.1 < u_k k + Δ).card : ℝ) :=
          Finset.sum_le_sum hterm
      _ ≤ ((stripSet q T H).card : ℝ) := hcard_leR
  have h1 : (51 : ℝ) / 100 * (H : ℝ) * ((95 : ℝ) / 100) ≤
      (51 : ℝ) / 100 * (H : ℝ) * (∑ k ∈ Good, (Δ : ℝ) / (u_k k : ℝ)) :=
    mul_le_mul_of_nonneg_left hGood_recip (by positivity)
  have hHR_nn : (0 : ℝ) ≤ (H : ℝ) := by positivity
  linarith

end OMA.Proof_oeis_a262669_R2_H2

theorem OMA.solution : OMA.R_oeis_a262669_R2.H2 := by
  intro q hq
  have hstep := OMA.Proof_oeis_a262669_R2_H2.a_step_ineq (q := q) (by omega)
    (by
      have hT := OMA.Proof_oeis_a262669_R2_H2.totSum_bounds (n := q - 1) (by omega)
      have h1 := hT.1
      have hsub : (q - 1) + 1 = q := by omega
      nlinarith)
    (by
      have hT := OMA.Proof_oeis_a262669_R2_H2.totSum_bounds (n := q) (by omega)
      have h2 := hT.2
      have hdiv : (OMA.Proof_oeis_a262669_R2_H2.totSum q - 1) / q ≤ q - 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        have hsub : (q - 1) + 1 = q := by omega
        have hle : OMA.Proof_oeis_a262669_R2_H2.totSum q - 1 ≤ OMA.Proof_oeis_a262669_R2_H2.totSum q := Nat.sub_le _ _
        nlinarith
      exact hdiv)
  have hstepR : (OMA.S_oeis_a262669.a (q - 1) : ℝ) +
      2 * (OMA.Proof_oeis_a262669_R2_H2.coprimeCount q ((OMA.Proof_oeis_a262669_R2_H2.totSum q - 1) / q) : ℝ) +
      ((OMA.Proof_oeis_a262669_R2_H2.stripSet q (OMA.Proof_oeis_a262669_R2_H2.totSum (q - 1)) (Nat.totient q)).card : ℝ) ≤
      (OMA.S_oeis_a262669.a q : ℝ) + (Nat.totient q : ℝ) := by exact_mod_cast hstep
  have hs1 := OMA.Proof_oeis_a262669_R2_H2.source1_bound hq
  have hs2 := OMA.Proof_oeis_a262669_R2_H2.stripSet_card_ge hq
  have hH_pos : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hltR : (OMA.S_oeis_a262669.a (q - 1) : ℝ) < (OMA.S_oeis_a262669.a q : ℝ) := by linarith
  exact_mod_cast hltR
