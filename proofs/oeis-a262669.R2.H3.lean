import OMAReductions.R_oeis_a262669_R2

/-!
# Proof of `oeis-a262669.R2.H3`

We prove `∀ q : ℕ, 245 < q → q < 20000 → 3 * (a q + e q) ≤ a q + e q + c q`.
First we establish by induction on `n` the exact Farey adjacent-pair bijection
between `adjPairs n` and coprime denominator pairs
`D n = {(d₁, d₂) ∈ [1, n]² | n < d₁ + d₂ ∧ Nat.Coprime d₁ d₂}`,
showing `a n + e n + c n = T n` and `a n + e n = L n`.
We then express `L n` via exact Mobius inversion and Dirichlet hyperbola reduction,
combining an analytic bound for `10000 ≤ q < 20000` with telescoping block
and exact Mertens-grouped kernel certificates for `246 ≤ q < 10000`.
-/

namespace OMA.P_oeis_a262669_R2_H3

open Finset OMA.S_oeis_a262669

/-- Sum of Euler totients `T n = ∑_{m=1}^n φ(m)`. -/
def T (n : ℕ) : ℕ := ∑ m ∈ Icc 1 n, Nat.totient m

/-- Coprime Farey denominator pairs of order `n`. -/
def D (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter (fun p => n < p.1 + p.2 ∧ Nat.Coprime p.1 p.2)

/-- Count of Farey adjacent pairs with gap at least `1 / T n`. -/
def L (n : ℕ) : ℕ :=
  ((D n).filter (fun p => p.1 * p.2 ≤ T n)).card

/-- Uncoprime lattice count `S X Y = #{(u, v) ∈ [1, X]² | X < u + v ∧ u * v ≤ Y}`. -/
def S (X Y : ℕ) : ℕ :=
  ((Icc 1 X ×ˢ Icc 1 X).filter (fun p => X < p.1 + p.2 ∧ p.1 * p.2 ≤ Y)).card

-- === Section 1: Farey adjacent-pair bijection ===

private lemma mem_farey_iff {n : ℕ} {x : ℚ} :
    x ∈ farey n ↔ 0 ≤ x ∧ x ≤ 1 ∧ x.den ≤ n := by
  simp only [farey, mem_image, mem_filter, mem_product, mem_range, mem_Icc, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨⟨hp, hq1, hqn⟩, hpq⟩, rfl⟩
    have hqpos : (0 : ℚ) < q := Nat.cast_pos.mpr (by omega)
    refine ⟨div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q), ?_, ?_⟩
    · rw [div_le_one hqpos]; exact_mod_cast hpq
    · have hdiv : ((p : ℚ) / q).den ∣ q := by
        have h1 : ((((p : ℚ) / q).den : ℤ)) ∣ (q : ℤ) := by
          simpa [Rat.divInt_eq_div] using Rat.den_dvd (p : ℤ) q
        exact Int.ofNat_dvd.mp h1
      exact le_trans (Nat.le_of_dvd (by omega) hdiv) hqn
  · rintro ⟨hx0, hx1, hden⟩
    have hnum_nonneg : 0 ≤ x.num := Rat.num_nonneg.mpr hx0
    set p : ℕ := x.num.toNat
    have hp_eq : (p : ℤ) = x.num := Int.toNat_of_nonneg hnum_nonneg
    have hden_pos : 0 < x.den := x.den_pos
    have hp_le_den : p ≤ x.den := by
      have h1 : (x.num : ℚ) / (x.den : ℚ) ≤ 1 := by
        rwa [Rat.num_div_den]
      have h2 : (x.num : ℚ) ≤ (x.den : ℚ) := (div_le_one (Nat.cast_pos.mpr hden_pos)).mp h1
      have h3 : (p : ℚ) ≤ (x.den : ℚ) := by
        have : (p : ℚ) = (x.num : ℚ) := by exact_mod_cast hp_eq
        linarith
      exact_mod_cast h3
    refine ⟨p, x.den, ⟨⟨by omega, by omega, hden⟩, hp_le_den⟩, ?_⟩
    have : (p : ℚ) = (x.num : ℚ) := by exact_mod_cast hp_eq
    rw [this, Rat.num_div_den]

private lemma farey_mono {m n : ℕ} (h : m ≤ n) : farey m ⊆ farey n := by
  intro x hx
  rw [mem_farey_iff] at hx ⊢
  exact ⟨hx.1, hx.2.1, le_trans hx.2.2 h⟩

private lemma zero_mem_farey {n : ℕ} (hn : 1 ≤ n) : (0 : ℚ) ∈ farey n := by
  rw [mem_farey_iff]
  refine ⟨le_refl 0, zero_le_one, ?_⟩
  simpa using hn

private lemma one_mem_farey {n : ℕ} (hn : 1 ≤ n) : (1 : ℚ) ∈ farey n := by
  rw [mem_farey_iff]
  refine ⟨zero_le_one, le_refl 1, ?_⟩
  simpa using hn

private lemma farey_sdiff_succ (n : ℕ) (hn : 1 ≤ n) :
    ∀ z : ℚ, z ∈ farey (n + 1) \ farey n ↔
      0 < z ∧ z < 1 ∧ z.den = n + 1 := by
  intro z
  rw [mem_sdiff, mem_farey_iff, mem_farey_iff]
  constructor
  · rintro ⟨⟨hz0, hz1, hden⟩, hnot⟩
    have hdeq : z.den = n + 1 := by
      by_contra hne
      exact hnot ⟨hz0, hz1, by omega⟩
    have hz0' : 0 < z := by
      rcases lt_or_eq_of_le hz0 with h | rfl
      · exact h
      · simp at hdeq; omega
    have hz1' : z < 1 := by
      rcases lt_or_eq_of_le hz1 with h | rfl
      · exact h
      · simp at hdeq; omega
    exact ⟨hz0', hz1', hdeq⟩
  · rintro ⟨hz0, hz1, hdeq⟩
    exact ⟨⟨le_of_lt hz0, le_of_lt hz1, le_of_eq hdeq⟩, fun h => by omega⟩

private lemma rat_cross_sub_eq {x y : ℚ} :
    y - x = ((y.num * (x.den : ℤ) - x.num * (y.den : ℤ) : ℤ) : ℚ) /
      ((x.den : ℚ) * (y.den : ℚ)) := by
  have hx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  conv_lhs => rw [← Rat.num_div_den y, ← Rat.num_div_den x]
  field_simp [hx, hy]
  push_cast
  ring

private lemma rat_lt_iff_cross {x y : ℚ} :
    x < y ↔ x.num * (y.den : ℤ) < y.num * (x.den : ℤ) := by
  have hx : (0 : ℚ) < (x.den : ℚ) := Nat.cast_pos.mpr x.den_pos
  have hy : (0 : ℚ) < (y.den : ℚ) := Nat.cast_pos.mpr y.den_pos
  have hxy : (0 : ℚ) < (x.den : ℚ) * (y.den : ℚ) := mul_pos hx hy
  rw [← sub_pos, rat_cross_sub_eq, div_pos_iff_of_pos_right hxy]
  exact_mod_cast sub_pos

private lemma rat_unimodular_eq {x y : ℚ} (h : y.num * (x.den : ℤ) - x.num * (y.den : ℤ) = 1) :
    y - x = 1 / ((x.den : ℚ) * (y.den : ℚ)) := by
  rw [rat_cross_sub_eq, h]
  simp

private lemma rat_coprime_den_of_unimodular {x y : ℚ}
    (h : y.num * (x.den : ℤ) - x.num * (y.den : ℤ) = 1) :
    Nat.Coprime x.den y.den := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd x.den y.den
  have hgx : (g : ℤ) ∣ (x.den : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hgy : (g : ℤ) ∣ (y.den : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hg1 : (g : ℤ) ∣ 1 := by
    rw [← h]
    exact dvd_sub (dvd_mul_of_dvd_right hgx _) (dvd_mul_of_dvd_right hgy _)
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hg1)

private lemma mediant_props {x y : ℚ}
    (hx0 : 0 ≤ x) (hy1 : y ≤ 1)
    (huni : y.num * (x.den : ℤ) - x.num * (y.den : ℤ) = 1) :
    let z : ℚ := ((x.num + y.num : ℤ) : ℚ) / ((x.den + y.den : ℕ) : ℚ)
    x < z ∧ z < y ∧ z.num = x.num + y.num ∧ z.den = x.den + y.den ∧
    z.num * (x.den : ℤ) - x.num * (z.den : ℤ) = 1 ∧
    y.num * (z.den : ℤ) - z.num * (y.den : ℤ) = 1 ∧
    0 ≤ z ∧ z ≤ 1 := by
  intro z
  have hcop : Nat.Coprime (x.num + y.num).natAbs (x.den + y.den) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (x.num + y.num).natAbs (x.den + y.den)
    have hgn : (g : ℤ) ∣ (x.num + y.num) :=
      Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _))
    have hgd : (g : ℤ) ∣ ((x.den : ℤ) + (y.den : ℤ)) := by
      exact_mod_cast Nat.gcd_dvd_right (x.num + y.num).natAbs (x.den + y.den)
    have h1 : (g : ℤ) ∣ (y.num * ((x.den : ℤ) + (y.den : ℤ)) - (x.num + y.num) * (y.den : ℤ)) :=
      dvd_sub (dvd_mul_of_dvd_right hgd _) (dvd_mul_of_dvd_left hgn _)
    have h2 : y.num * ((x.den : ℤ) + (y.den : ℤ)) - (x.num + y.num) * (y.den : ℤ) = 1 := by
      linarith
    rw [h2] at h1
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp h1)
  have hpos : x.den + y.den ≠ 0 := by have := x.den_pos; omega
  let r : ℚ := { num := x.num + y.num, den := x.den + y.den, den_nz := hpos, reduced := hcop }
  have hzr : z = r := by
    have h1 : (r : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) := (Rat.num_div_den r).symm
    rw [h1]
  have hnum : z.num = x.num + y.num := by rw [hzr]
  have hden : z.den = x.den + y.den := by rw [hzr]
  have hu1 : z.num * (x.den : ℤ) - x.num * (z.den : ℤ) = 1 := by
    rw [hnum, hden]; push_cast; linarith
  have hu2 : y.num * (z.den : ℤ) - z.num * (y.den : ℤ) = 1 := by
    rw [hnum, hden]; push_cast; linarith
  have hxz : x < z := by rw [rat_lt_iff_cross]; linarith
  have hzy : z < y := by rw [rat_lt_iff_cross]; linarith
  exact ⟨hxz, hzy, hnum, hden, hu1, hu2, le_trans hx0 (le_of_lt hxz), le_trans (le_of_lt hzy) hy1⟩

private lemma exists_unique_adjPair_containing {n : ℕ} (hn : 1 ≤ n) {z : ℚ}
    (hz0 : 0 < z) (hz1 : z < 1) (hznot : z ∉ farey n) :
    ∃ p ∈ adjPairs n, p.1 < z ∧ z < p.2 := by
  let S_lo := (farey n).filter (fun w => w < z)
  let S_hi := (farey n).filter (fun w => z < w)
  have hlo_ne : S_lo.Nonempty := ⟨0, mem_filter.mpr ⟨zero_mem_farey hn, hz0⟩⟩
  have hhi_ne : S_hi.Nonempty := ⟨1, mem_filter.mpr ⟨one_mem_farey hn, hz1⟩⟩
  let x := S_lo.max' hlo_ne
  let y := S_hi.min' hhi_ne
  have hx_mem : x ∈ S_lo := max'_mem S_lo hlo_ne
  have hy_mem : y ∈ S_hi := min'_mem S_hi hhi_ne
  rw [mem_filter] at hx_mem hy_mem
  refine ⟨(x, y), ?_, hx_mem.2, hy_mem.2⟩
  rw [adjPairs, mem_filter, mem_product]
  refine ⟨⟨hx_mem.1, hy_mem.1⟩, lt_trans hx_mem.2 hy_mem.2, ?_⟩
  intro w hw ⟨hxw, hwy⟩
  rcases lt_trichotomy w z with hwz | rfl | hzw
  · have hle : w ≤ x := le_max' S_lo w (mem_filter.mpr ⟨hw, hwz⟩)
    exact not_lt_of_ge hle hxw
  · exact hznot hw
  · have hge : y ≤ w := min'_le S_hi w (mem_filter.mpr ⟨hw, hzw⟩)
    exact not_lt_of_ge hge hwy

private lemma adjPairs_unique_den {n : ℕ}
    (huni : ∀ p ∈ adjPairs n, p.2.num * (p.1.den : ℤ) - p.1.num * (p.2.den : ℤ) = 1)
    {p q : ℚ × ℚ} (hp : p ∈ adjPairs n) (hq : q ∈ adjPairs n)
    (hd1 : p.1.den = q.1.den) (hd2 : p.2.den = q.2.den) :
    p = q := by
  have hp_f : p.1 ∈ farey n ∧ p.2 ∈ farey n := by
    simpa [adjPairs] using (mem_filter.mp hp).1
  have hq_f : q.1 ∈ farey n ∧ q.2 ∈ farey n := by
    simpa [adjPairs] using (mem_filter.mp hq).1
  have hp1 := mem_farey_iff.mp hp_f.1
  have hp2 := mem_farey_iff.mp hp_f.2
  have hq1 := mem_farey_iff.mp hq_f.1
  have hq2 := mem_farey_iff.mp hq_f.2
  have hup := huni p hp
  have huq := huni q hq
  -- Note p.2.num * p.1.den - p.1.num * p.2.den = 1 = q.2.num * p.1.den - q.1.num * p.2.den
  have hdiff : (p.2.num - q.2.num) * (p.1.den : ℤ) = (p.1.num - q.1.num) * (p.2.den : ℤ) := by
    rw [hd1, hd2] at hup ⊢
    linarith
  have hcop : Nat.Coprime p.1.den p.2.den := rat_coprime_den_of_unimodular hup
  have hdvd : (p.1.den : ℤ) ∣ (p.1.num - q.1.num) := by
    have hcopZ : IsCoprime (p.1.den : ℤ) (p.2.den : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hmul : (p.1.den : ℤ) ∣ (p.1.num - q.1.num) * (p.2.den : ℤ) :=
      ⟨p.2.num - q.2.num, by linarith⟩
    exact hcopZ.dvd_of_dvd_mul_right hmul
  -- Also 0 <= p.1.num <= p.1.den and 0 <= q.1.num <= q.1.den = p.1.den.
  -- Since p.1 < p.2 <= 1, p.1 < 1, so p.1.num < p.1.den! Similarly q.1.num < p.1.den!
  have hp1_lt1 : p.1 < 1 := lt_of_lt_of_le (mem_filter.mp hp).2.1 hp2.2.1
  have hq1_lt1 : q.1 < 1 := lt_of_lt_of_le (mem_filter.mp hq).2.1 hq2.2.1
  have hp1_num_lt : p.1.num < (p.1.den : ℤ) := by
    have h := rat_lt_iff_cross.mp hp1_lt1
    simpa using h
  have hq1_num_lt : q.1.num < (p.1.den : ℤ) := by
    have h := rat_lt_iff_cross.mp hq1_lt1
    rw [← hd1] at h
    simpa using h
  have hp1_num_ge : 0 ≤ p.1.num := Rat.num_nonneg.mpr hp1.1
  have hq1_num_ge : 0 ≤ q.1.num := Rat.num_nonneg.mpr hq1.1
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by nlinarith
  have hnum1 : p.1.num = q.1.num := by rw [hk0, mul_zero] at hk; linarith
  have hnum2 : p.2.num = q.2.num := by
    have hpos : (p.1.den : ℤ) ≠ 0 := by exact_mod_cast p.1.den_nz
    have : (p.2.num - q.2.num) * (p.1.den : ℤ) = 0 := by rw [hdiff, hnum1]; ring
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact absurd h0 hpos
  have heq1 : p.1 = q.1 := by
    rw [← Rat.num_div_den p.1, ← Rat.num_div_den q.1, hnum1, hd1]
  have heq2 : p.2 = q.2 := by
    rw [← Rat.num_div_den p.2, ← Rat.num_div_den q.2, hnum2, hd2]
  exact Prod.ext heq1 heq2

private lemma mediant_forced_of_between {x y z : ℚ} {n : ℕ}
    (huni : y.num * (x.den : ℤ) - x.num * (y.den : ℤ) = 1)
    (hgt : n < x.den + y.den)
    (hxz : x < z) (hzy : z < y) (hzden : z.den = n + 1) :
    x.den + y.den = n + 1 ∧ z = ((x.num + y.num : ℤ) : ℚ) / ((x.den + y.den : ℕ) : ℚ) := by
  have ha_pos : 1 ≤ y.num * (z.den : ℤ) - z.num * (y.den : ℤ) := by
    have := rat_lt_iff_cross.mp hzy; omega
  have hb_pos : 1 ≤ z.num * (x.den : ℤ) - x.num * (z.den : ℤ) := by
    have := rat_lt_iff_cross.mp hxz; omega
  set a : ℤ := y.num * (z.den : ℤ) - z.num * (y.den : ℤ)
  set b : ℤ := z.num * (x.den : ℤ) - x.num * (z.den : ℤ)
  have hlin : a * (x.den : ℤ) + b * (y.den : ℤ) = (z.den : ℤ) := by
    calc a * (x.den : ℤ) + b * (y.den : ℤ)
        = (y.num * (x.den : ℤ) - x.num * (y.den : ℤ)) * (z.den : ℤ) := by ring
      _ = 1 * (z.den : ℤ) := by rw [huni]
      _ = (z.den : ℤ) := one_mul _
  have hd1p : (0 : ℤ) < x.den := by exact_mod_cast x.den_pos
  have hd2p : (0 : ℤ) < y.den := by exact_mod_cast y.den_pos
  have hsum_le : (x.den : ℤ) + (y.den : ℤ) ≤ (z.den : ℤ) := by nlinarith
  have hsum_eq : x.den + y.den = n + 1 := by omega
  have hzd : (z.den : ℤ) = (x.den : ℤ) + (y.den : ℤ) := by omega
  have ha_eq : a = 1 := by nlinarith
  have hb_eq : b = 1 := by nlinarith
  have hnum_eq : z.num = x.num + y.num := by
    have h1 : (z.num - (x.num + y.num)) * (x.den : ℤ) = 0 := by
      have h2 : z.num * (x.den : ℤ) - x.num * ((x.den : ℤ) + (y.den : ℤ)) = 1 := by
        rw [← hzd]; exact hb_eq
      linarith
    rcases mul_eq_zero.mp h1 with h0 | h0
    · linarith
    · exact absurd h0 (by exact_mod_cast x.den_nz)
  refine ⟨hsum_eq, ?_⟩
  rw [← Rat.num_div_den z, hnum_eq, hzden, ← hsum_eq]

private lemma farey_adjPairs_structure :
    ∀ n : ℕ, 1 ≤ n →
      (∀ p ∈ adjPairs n, p.2.num * (p.1.den : ℤ) - p.1.num * (p.2.den : ℤ) = 1 ∧
        n < p.1.den + p.2.den) ∧
      (adjPairs n).image (fun p => (p.1.den, p.2.den)) = D n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hf1 : farey 1 = {(0 : ℚ), (1 : ℚ)} := by
      ext x
      rw [mem_farey_iff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx0, hx1, hden⟩
        have hdeq : x.den = 1 := by have := x.den_pos; omega
        have hnum0 : 0 ≤ x.num := Rat.num_nonneg.mpr hx0
        have hnum1 : x.num ≤ 1 := by
          have h1 : (x.num : ℚ) / (1 : ℚ) ≤ 1 := by
            have := Rat.num_div_den x
            rw [hdeq, Nat.cast_one] at this
            linarith
          have h2 : (x.num : ℚ) ≤ 1 := by simpa using h1
          exact_mod_cast h2
        have : x.num = 0 ∨ x.num = 1 := by omega
        rcases this with h0 | h1
        · left; rw [← Rat.num_div_den x, h0, hdeq]; simp
        · right; rw [← Rat.num_div_den x, h1, hdeq]; simp
      · rintro (rfl | rfl)
        · exact ⟨le_refl 0, zero_le_one, by simp⟩
        · exact ⟨zero_le_one, le_refl 1, by simp⟩
    have ha1 : adjPairs 1 = {((0 : ℚ), (1 : ℚ))} := by
      ext ⟨x, y⟩
      simp only [adjPairs, hf1, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hlt, _⟩
        · exact absurd hlt (lt_irrefl _)
        · exact ⟨rfl, rfl⟩
        · norm_num at hlt
        · exact absurd hlt (lt_irrefl _)
      · rintro ⟨rfl, rfl⟩
        refine ⟨⟨Or.inl rfl, Or.inr rfl⟩, zero_lt_one, ?_⟩
        intro z hz ⟨h1, h2⟩
        rcases hz with rfl | rfl <;> linarith
    have hd1 : D 1 = {(1, 1)} := by
      decide
    constructor
    · intro p hp
      rw [ha1, mem_singleton] at hp
      subst hp
      norm_num
    · rw [ha1, hd1]
      simp
  | succ n hn ih =>
    rcases ih with ⟨ih_prop, ih_img⟩
    have ih_uni : ∀ p ∈ adjPairs n, p.2.num * (p.1.den : ℤ) - p.1.num * (p.2.den : ℤ) = 1 :=
      fun p hp => (ih_prop p hp).1
    -- Helper: characterization of adjPairs (n + 1)
    have hmem_succ : ∀ q : ℚ × ℚ, q ∈ adjPairs (n + 1) ↔
        (q ∈ adjPairs n ∧ n + 1 < q.1.den + q.2.den) ∨
        (∃ p ∈ adjPairs n, p.1.den + p.2.den = n + 1 ∧
          let z : ℚ := ((p.1.num + p.2.num : ℤ) : ℚ) / ((p.1.den + p.2.den : ℕ) : ℚ)
          q = (p.1, z) ∨ q = (z, p.2)) := by
      intro q
      constructor
      · intro hq
        have hq' := mem_filter.mp hq
        have hq_prod := mem_product.mp hq'.1
        have hq1_f := mem_farey_iff.mp hq_prod.1
        have hq2_f := mem_farey_iff.mp hq_prod.2
        have hq_lt : q.1 < q.2 := hq'.2.1
        have hq_nb : ∀ z ∈ farey (n + 1), ¬ (q.1 < z ∧ z < q.2) := hq'.2.2
        -- Check whether q.1 ∈ farey n and q.2 ∈ farey n
        by_cases h1n : q.1 ∈ farey n
        · by_cases h2n : q.2 ∈ farey n
          · -- Both in farey n => q ∈ adjPairs n
            have hq_old : q ∈ adjPairs n := by
              rw [adjPairs, mem_filter, mem_product]
              exact ⟨⟨h1n, h2n⟩, hq_lt, fun z hz => hq_nb z (farey_mono (Nat.le_succ n) hz)⟩
            have hp_prop := ih_prop q hq_old
            have hgt : n + 1 < q.1.den + q.2.den := by
              by_contra hle
              have heq : q.1.den + q.2.den = n + 1 := by omega
              have hm := mediant_props hq1_f.1 hq2_f.2.1 hp_prop.1
              set z : ℚ := ((q.1.num + q.2.num : ℤ) : ℚ) / ((q.1.den + q.2.den : ℕ) : ℚ)
              have hz_mem : z ∈ farey (n + 1) := by
                rw [mem_farey_iff]
                exact ⟨hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2, by rw [hm.2.2.2.1, heq]⟩
              exact hq_nb z hz_mem ⟨hm.1, hm.2.1⟩
            exact Or.inl ⟨hq_old, hgt⟩
          · -- q.1 ∈ farey n, q.2 ∈ farey (n + 1) \ farey n
            have hz2 := (farey_sdiff_succ n hn q.2).mp (mem_sdiff.mpr ⟨hq_prod.2, h2n⟩)
            obtain ⟨p, hp_mem, hp1z, hzp2⟩ :=
              exists_unique_adjPair_containing hn hz2.1 hz2.2.1 h2n
            have hp_p := ih_prop p hp_mem
            obtain ⟨hsum_eq, hq2_eq⟩ :=
              mediant_forced_of_between hp_p.1 hp_p.2 hp1z hzp2 hz2.2.2
            have hq1_eq : q.1 = p.1 := by
              have hp1_f : p.1 ∈ farey n := (mem_product.mp (mem_filter.mp hp_mem).1).1
              rcases lt_trichotomy q.1 p.1 with hlt | heq | hgt
              · exfalso; exact hq_nb p.1 (farey_mono (Nat.le_succ n) hp1_f) ⟨hlt, hp1z⟩
              · exact heq
              · exfalso
                exact (mem_filter.mp hp_mem).2.2 q.1 h1n ⟨hgt, lt_trans hq_lt hzp2⟩
            exact Or.inr ⟨p, hp_mem, hsum_eq, Or.inl (Prod.ext hq1_eq hq2_eq)⟩
        · -- q.1 ∉ farey n, so q.1 ∈ farey (n + 1) \ farey n
          have hz1 := (farey_sdiff_succ n hn q.1).mp (mem_sdiff.mpr ⟨hq_prod.1, h1n⟩)
          obtain ⟨p, hp_mem, hp1z, hzp2⟩ :=
            exists_unique_adjPair_containing hn hz1.1 hz1.2.1 h1n
          have hp_p := ih_prop p hp_mem
          obtain ⟨hsum_eq, hq1_eq⟩ :=
            mediant_forced_of_between hp_p.1 hp_p.2 hp1z hzp2 hz1.2.2
          -- Show q.2 ∈ farey n and q.2 = p.2!
          have hq2_eq : q.2 = p.2 := by
            have hp2_f : p.2 ∈ farey n := (mem_product.mp (mem_filter.mp hp_mem).1).2
            rcases lt_trichotomy q.2 p.2 with hlt | heq | hgt
            · exfalso
              have hq2_not : q.2 ∉ farey n := fun h =>
                (mem_filter.mp hp_mem).2.2 q.2 h ⟨lt_trans hp1z hq_lt, hlt⟩
              have hz2 := (farey_sdiff_succ n hn q.2).mp (mem_sdiff.mpr ⟨hq_prod.2, hq2_not⟩)
              obtain ⟨_, hq2_eq'⟩ :=
                mediant_forced_of_between hp_p.1 hp_p.2 (lt_trans hp1z hq_lt) hlt hz2.2.2
              have hq2_eq_q1 : q.2 = q.1 := by rw [hq2_eq', ← hq1_eq]
              exact ne_of_lt hq_lt hq2_eq_q1.symm
            · exact heq
            · exfalso; exact hq_nb p.2 (farey_mono (Nat.le_succ n) hp2_f) ⟨hzp2, hgt⟩
          exact Or.inr ⟨p, hp_mem, hsum_eq, Or.inr (Prod.ext hq1_eq hq2_eq)⟩
      · -- Reverse direction: every old pair with d1+d2 > n+1 and every split pair is in adjPairs (n+1)
        rintro (⟨hq_old, hgt⟩ | ⟨p, hp_mem, hsum_eq, hq_or⟩)
        · have hq' := mem_filter.mp hq_old
          have hq_prod := mem_product.mp hq'.1
          rw [adjPairs, mem_filter, mem_product]
          refine ⟨⟨farey_mono (Nat.le_succ n) hq_prod.1, farey_mono (Nat.le_succ n) hq_prod.2⟩,
            hq'.2.1, ?_⟩
          intro z hz ⟨h1z, hz2⟩
          by_cases hzn : z ∈ farey n
          · exact hq'.2.2 z hzn ⟨h1z, hz2⟩
          · have hz_s := (farey_sdiff_succ n hn z).mp (mem_sdiff.mpr ⟨hz, hzn⟩)
            have ha_pos : 1 ≤ q.2.num * (z.den : ℤ) - z.num * (q.2.den : ℤ) := by
              have := rat_lt_iff_cross.mp hz2; omega
            have hb_pos : 1 ≤ z.num * (q.1.den : ℤ) - q.1.num * (z.den : ℤ) := by
              have := rat_lt_iff_cross.mp h1z; omega
            have huni := (ih_prop q hq_old).1
            have hlin : (q.2.num * (z.den : ℤ) - z.num * (q.2.den : ℤ)) * (q.1.den : ℤ) +
                (z.num * (q.1.den : ℤ) - q.1.num * (z.den : ℤ)) * (q.2.den : ℤ) =
                (z.den : ℤ) := by
              calc _ = (q.2.num * (q.1.den : ℤ) - q.1.num * (q.2.den : ℤ)) * (z.den : ℤ) := by ring
                   _ = 1 * (z.den : ℤ) := by rw [huni]
                   _ = (z.den : ℤ) := one_mul _
            have hd1p : (0 : ℤ) < q.1.den := by exact_mod_cast q.1.den_pos
            have hd2p : (0 : ℤ) < q.2.den := by exact_mod_cast q.2.den_pos
            have : (z.den : ℤ) = (n + 1 : ℤ) := by exact_mod_cast hz_s.2.2
            nlinarith
        · have hp' := mem_filter.mp hp_mem
          have hp_prod := mem_product.mp hp'.1
          have hp1_f := mem_farey_iff.mp hp_prod.1
          have hp2_f := mem_farey_iff.mp hp_prod.2
          have hp_p := ih_prop p hp_mem
          have hm := mediant_props hp1_f.1 hp2_f.2.1 hp_p.1
          set z : ℚ := ((p.1.num + p.2.num : ℤ) : ℚ) / ((p.1.den + p.2.den : ℕ) : ℚ)
          have hz_mem : z ∈ farey (n + 1) := by
            rw [mem_farey_iff]
            exact ⟨hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2, by rw [hm.2.2.2.1, hsum_eq]⟩
          -- No w ∈ farey (n + 1) lies strictly between p.1 and z, or between z and p.2!
          have hno_between : ∀ w ∈ farey (n + 1), p.1 < w → w < p.2 → w = z := by
            intro w hw h1w hw2
            have hwn : w ∉ farey n := fun h => hp'.2.2 w h ⟨h1w, hw2⟩
            have hws := (farey_sdiff_succ n hn w).mp (mem_sdiff.mpr ⟨hw, hwn⟩)
            exact (mediant_forced_of_between hp_p.1 hp_p.2 h1w hw2 hws.2.2).2
          rcases hq_or with rfl | rfl
          · rw [adjPairs, mem_filter, mem_product]
            refine ⟨⟨farey_mono (Nat.le_succ n) hp_prod.1, hz_mem⟩, hm.1, ?_⟩
            intro w hw ⟨h1w, hwz⟩
            have := hno_between w hw h1w (lt_trans hwz hm.2.1)
            exact ne_of_lt hwz this
          · rw [adjPairs, mem_filter, mem_product]
            refine ⟨⟨hz_mem, farey_mono (Nat.le_succ n) hp_prod.2⟩, hm.2.1, ?_⟩
            intro w hw ⟨hzw, hw2⟩
            have := hno_between w hw (lt_trans hm.1 hzw) hw2
            exact ne_of_gt hzw this
    -- Now prove both parts of the induction step!
    constructor
    · intro q hq
      rcases (hmem_succ q).mp hq with ⟨hq_old, hgt⟩ | ⟨p, hp_mem, hsum_eq, hq_or⟩
      · exact ⟨(ih_prop q hq_old).1, hgt⟩
      · have hp' := mem_filter.mp hp_mem
        have hp_prod := mem_product.mp hp'.1
        have hm := mediant_props (mem_farey_iff.mp hp_prod.1).1
          (mem_farey_iff.mp hp_prod.2).2.1 (ih_prop p hp_mem).1
        have hzd : (((p.1.num + p.2.num : ℤ) : ℚ) / ((p.1.den + p.2.den : ℕ) : ℚ)).den =
            p.1.den + p.2.den := hm.2.2.2.1
        rcases hq_or with rfl | rfl
        · refine ⟨hm.2.2.2.2.1, ?_⟩
          dsimp only
          rw [hzd, hsum_eq]
          have := p.1.den_pos; omega
        · refine ⟨hm.2.2.2.2.2.1, ?_⟩
          dsimp only
          rw [hzd, hsum_eq]
          have := p.2.den_pos; omega
    · -- Image equality: (adjPairs (n + 1)).image (den, den) = D (n + 1)
      ext ⟨d1, d2⟩
      simp only [mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨q, hq, rfl, rfl⟩
        have hq' := mem_filter.mp hq
        have hq_prod := mem_product.mp hq'.1
        have hq1_f := mem_farey_iff.mp hq_prod.1
        have hq2_f := mem_farey_iff.mp hq_prod.2
        rcases (hmem_succ q).mp hq with ⟨hq_old, hgt⟩ | ⟨p, hp_mem, hsum_eq, hq_or⟩
        · rw [D, mem_filter, mem_product, mem_Icc, mem_Icc]
          exact ⟨⟨⟨q.1.den_pos, hq1_f.2.2⟩, ⟨q.2.den_pos, hq2_f.2.2⟩⟩,
            hgt, rat_coprime_den_of_unimodular (ih_prop q hq_old).1⟩
        · have hp_prod := mem_product.mp (mem_filter.mp hp_mem).1
          have hm := mediant_props (mem_farey_iff.mp hp_prod.1).1
            (mem_farey_iff.mp hp_prod.2).2.1 (ih_prop p hp_mem).1
          have hzd : (((p.1.num + p.2.num : ℤ) : ℚ) / ((p.1.den + p.2.den : ℕ) : ℚ)).den =
              p.1.den + p.2.den := hm.2.2.2.1
          rw [D, mem_filter, mem_product, mem_Icc, mem_Icc]
          rcases hq_or with rfl | rfl
          · refine ⟨⟨⟨p.1.den_pos, hq1_f.2.2⟩, ⟨?_, hq2_f.2.2⟩⟩, ?_,
              rat_coprime_den_of_unimodular hm.2.2.2.2.1⟩
            · dsimp only; rw [hzd]; have := p.1.den_pos; omega
            · dsimp only; rw [hzd, hsum_eq]; have := p.1.den_pos; omega
          · refine ⟨⟨⟨?_, hq1_f.2.2⟩, ⟨p.2.den_pos, hq2_f.2.2⟩⟩, ?_,
              rat_coprime_den_of_unimodular hm.2.2.2.2.2.1⟩
            · dsimp only; rw [hzd]; have := p.2.den_pos; omega
            · dsimp only; rw [hzd, hsum_eq]; have := p.2.den_pos; omega
      · intro hd
        rw [D, mem_filter, mem_product, mem_Icc, mem_Icc] at hd
        rcases hd with ⟨⟨⟨hd1_lo, hd1_hi⟩, ⟨hd2_lo, hd2_hi⟩⟩, hsum, hcop⟩
        by_cases h1 : d1 = n + 1
        · subst h1
          have hd2_le : d2 ≤ n := by
            by_contra hgt
            have : d2 = n + 1 := by omega
            subst this
            rw [Nat.coprime_self] at hcop
            omega
          -- Look up (n + 1 - d2, d2) in D n!
          have hmem_Dn : (n + 1 - d2, d2) ∈ D n := by
            rw [D, mem_filter, mem_product, mem_Icc, mem_Icc]
            refine ⟨⟨⟨by omega, by omega⟩, ⟨hd2_lo, hd2_le⟩⟩, by omega, ?_⟩
            have : Nat.Coprime (n + 1 - d2 + d2) d2 := by
              rw [Nat.sub_add_cancel (by omega)]; exact hcop
            simpa [Nat.coprime_add_self_right] using this
          rw [← ih_img, mem_image] at hmem_Dn
          obtain ⟨p, hp_mem, hpeq⟩ := hmem_Dn
          have hp1d : p.1.den = n + 1 - d2 := congrArg Prod.fst hpeq
          have hp2d : p.2.den = d2 := congrArg Prod.snd hpeq
          have hsum_p : p.1.den + p.2.den = n + 1 := by omega
          have hp_prod := mem_product.mp (mem_filter.mp hp_mem).1
          have hm := mediant_props (mem_farey_iff.mp hp_prod.1).1
            (mem_farey_iff.mp hp_prod.2).2.1 (ih_prop p hp_mem).1
          set z : ℚ := ((p.1.num + p.2.num : ℤ) : ℚ) / ((p.1.den + p.2.den : ℕ) : ℚ)
          refine ⟨(z, p.2), (hmem_succ (z, p.2)).mpr (Or.inr ⟨p, hp_mem, hsum_p, Or.inr rfl⟩), ?_, hp2d⟩
          rw [hm.2.2.2.1, hsum_p]
        · by_cases h2 : d2 = n + 1
          · subst h2
            have hd1_le : d1 ≤ n := by omega
            have hmem_Dn : (d1, n + 1 - d1) ∈ D n := by
              rw [D, mem_filter, mem_product, mem_Icc, mem_Icc]
              refine ⟨⟨⟨hd1_lo, hd1_le⟩, ⟨by omega, by omega⟩⟩, by omega, ?_⟩
              have : Nat.Coprime d1 (n + 1 - d1 + d1) := by
                rw [Nat.sub_add_cancel (by omega)]; exact hcop
              simpa [Nat.coprime_add_self_right] using this
            rw [← ih_img, mem_image] at hmem_Dn
            obtain ⟨p, hp_mem, hpeq⟩ := hmem_Dn
            have hp1d : p.1.den = d1 := congrArg Prod.fst hpeq
            have hp2d : p.2.den = n + 1 - d1 := congrArg Prod.snd hpeq
            have hsum_p : p.1.den + p.2.den = n + 1 := by omega
            have hp_prod := mem_product.mp (mem_filter.mp hp_mem).1
            have hm := mediant_props (mem_farey_iff.mp hp_prod.1).1
              (mem_farey_iff.mp hp_prod.2).2.1 (ih_prop p hp_mem).1
            set z : ℚ := ((p.1.num + p.2.num : ℤ) : ℚ) / ((p.1.den + p.2.den : ℕ) : ℚ)
            refine ⟨(p.1, z), (hmem_succ (p.1, z)).mpr (Or.inr ⟨p, hp_mem, hsum_p, Or.inl rfl⟩), hp1d, ?_⟩
            rw [hm.2.2.2.1, hsum_p]
          · -- Neither d1 nor d2 equals n + 1, so (d1, d2) ∈ D n with d1 + d2 > n + 1
            have hmem_Dn : (d1, d2) ∈ D n := by
              rw [D, mem_filter, mem_product, mem_Icc, mem_Icc]
              exact ⟨⟨⟨hd1_lo, by omega⟩, ⟨hd2_lo, by omega⟩⟩, by omega, hcop⟩
            rw [← ih_img, mem_image] at hmem_Dn
            obtain ⟨p, hp_mem, hpeq⟩ := hmem_Dn
            have hp1d : p.1.den = d1 := congrArg Prod.fst hpeq
            have hp2d : p.2.den = d2 := congrArg Prod.snd hpeq
            exact ⟨p, (hmem_succ p).mpr (Or.inl ⟨hp_mem, by omega⟩), hp1d, hp2d⟩

private lemma card_D_eq_T : ∀ n : ℕ, 1 ≤ n → (D n).card = T n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hD1 : D 1 = {(1, 1)} := by decide
    simp [hD1, T]
  | succ n hn ih =>
    -- D (n+1) is obtained from D n by removing {d1 + d2 = n + 1} (size φ(n+1))
    -- and adding {(n+1, d) | 1 ≤ d ≤ n, coprime} and {(d, n+1) | 1 ≤ d ≤ n, coprime} (2 * φ(n+1))
    let lost := (D n).filter (fun p => p.1 + p.2 = n + 1)
    let keep := (D n).filter (fun p => n + 1 < p.1 + p.2)
    let addL := ((Icc 1 n).filter (fun d => Nat.Coprime (n + 1) d)).image (fun d => (n + 1, d))
    let addR := ((Icc 1 n).filter (fun d => Nat.Coprime d (n + 1))).image (fun d => (d, n + 1))
    have hpart_old : (D n).card = keep.card + lost.card := by
      have hdisj : Disjoint keep lost := by
        rw [disjoint_filter]; intro p _ h1 h2; omega
      have hunion : keep ∪ lost = D n := by
        ext p; simp only [keep, lost, mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          have hgt : n < p.1 + p.2 := (mem_filter.mp h).2.1
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt hgt) with h1 | h2
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, h2.symm⟩
      rw [← hunion, card_union_of_disjoint hdisj]
    have hD_succ : D (n + 1) = keep ∪ (addL ∪ addR) := by
      ext ⟨d1, d2⟩
      simp only [D, keep, addL, addR, mem_union, mem_filter, mem_product, mem_Icc,
        mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, hsum, hcop⟩
        by_cases ha : d1 = n + 1
        · subst ha
          have h2le : d2 ≤ n := by
            by_contra hgt
            have : d2 = n + 1 := by omega
            subst this; rw [Nat.coprime_self] at hcop; omega
          exact Or.inr (Or.inl ⟨d2, ⟨⟨h2l, h2le⟩, hcop⟩, rfl, rfl⟩)
        · by_cases hb : d2 = n + 1
          · subst hb
            exact Or.inr (Or.inr ⟨d1, ⟨⟨h1l, by omega⟩, hcop⟩, rfl, rfl⟩)
          · exact Or.inl ⟨⟨⟨⟨h1l, by omega⟩, ⟨h2l, by omega⟩⟩, by omega, hcop⟩, hsum⟩
      · rintro (⟨⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, _, hcop⟩, hsum⟩ |
          ⟨d, ⟨⟨hdl, hdu⟩, hcop⟩, rfl, rfl⟩ | ⟨d, ⟨⟨hdl, hdu⟩, hcop⟩, rfl, rfl⟩)
        · exact ⟨⟨⟨h1l, by omega⟩, ⟨h2l, by omega⟩⟩, hsum, hcop⟩
        · exact ⟨⟨⟨by omega, le_refl _⟩, ⟨hdl, by omega⟩⟩, by omega, hcop⟩
        · exact ⟨⟨⟨hdl, by omega⟩, ⟨by omega, le_refl _⟩⟩, by omega, hcop⟩
    have hdisj1 : Disjoint addL addR := by
      rw [disjoint_left]
      intro p hp1 hp2
      simp only [addL, addR, mem_image, mem_filter, mem_Icc] at hp1 hp2
      rcases hp1 with ⟨d1, ⟨⟨_, hd1u⟩, _⟩, rfl⟩
      rcases hp2 with ⟨d2, ⟨⟨_, hd2u⟩, _⟩, hEq⟩
      have : n + 1 = d2 := congrArg Prod.fst hEq.symm
      omega
    have hdisj2 : Disjoint keep (addL ∪ addR) := by
      rw [disjoint_left]
      intro p hp1 hp2
      have h1 : p.1 ≤ n ∧ p.2 ≤ n := by
        have := mem_product.mp (mem_filter.mp (mem_filter.mp hp1).1).1
        rw [mem_Icc, mem_Icc] at this; exact ⟨this.1.2, this.2.2⟩
      simp only [addL, addR, mem_union, mem_image] at hp2
      rcases hp2 with ⟨d, _, rfl⟩ | ⟨d, _, rfl⟩ <;> omega
    have hphi_eq : ∀ m : ℕ, 2 ≤ m →
        ((Icc 1 (m - 1)).filter (fun d => Nat.Coprime m d)).card = Nat.totient m := by
      intro m hm
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext d
      simp only [mem_filter, mem_Icc, mem_range]
      constructor
      · rintro ⟨⟨_, hd⟩, hc⟩; exact ⟨by omega, hc⟩
      · rintro ⟨hd, hc⟩
        have hd0 : d ≠ 0 := by
          rintro rfl; simp only [Nat.coprime_zero_right] at hc; omega
        exact ⟨⟨by omega, by omega⟩, hc⟩
    have haddL : addL.card = Nat.totient (n + 1) := by
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      simpa using hphi_eq (n + 1) (by omega)
    have haddR : addR.card = Nat.totient (n + 1) := by
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      have hcomm : ((Icc 1 n).filter (fun d => Nat.Coprime d (n + 1))) =
          ((Icc 1 n).filter (fun d => Nat.Coprime (n + 1) d)) := by
        ext d; simp [Nat.coprime_comm]
      rw [hcomm]
      simpa using hphi_eq (n + 1) (by omega)
    have hlost : lost.card = Nat.totient (n + 1) := by
      have himg : lost = ((Icc 1 n).filter (fun d => Nat.Coprime (n + 1) d)).image
          (fun d => (d, n + 1 - d)) := by
        ext ⟨d1, d2⟩
        simp only [lost, D, mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, _, hcop⟩, hsum⟩
          refine ⟨d1, ⟨⟨h1l, h1u⟩, ?_⟩, rfl, by omega⟩
          rw [← hsum, Nat.coprime_comm]
          simpa [Nat.coprime_add_self_left] using hcop
        · rintro ⟨d, ⟨⟨hdl, hdu⟩, hcop⟩, rfl, rfl⟩
          refine ⟨⟨⟨⟨hdl, hdu⟩, ⟨by omega, by omega⟩⟩, by omega, ?_⟩, by omega⟩
          have : Nat.Coprime d (n + 1 - d + d) := by
            rw [Nat.sub_add_cancel (by omega)]; exact hcop.symm
          simpa [Nat.coprime_add_self_right] using this
      rw [himg, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      simpa using hphi_eq (n + 1) (by omega)
    have hT_succ : T (n + 1) = T n + Nat.totient (n + 1) := by
      rw [T, T, ← sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    rw [hD_succ, card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
      haddL, haddR, hT_succ]
    omega

private lemma a_add_e_add_c_eq_T {n : ℕ} (hn : 1 ≤ n) :
    a n + e n + c n = T n := by
  have h1 : a n + e n = ((adjPairs n).filter (fun p => avg n ≤ p.2 - p.1)).card := by
    rw [a, e, ← card_union_of_disjoint]
    · congr 1; ext p
      simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨h, hlt⟩ | ⟨h, heq⟩)
        · exact ⟨h, le_of_lt hlt⟩
        · exact ⟨h, le_of_eq heq.symm⟩
      · rintro ⟨h, hle⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, heq.symm⟩
    · rw [disjoint_filter]; intro p _ h1 h2; linarith
  have h2 : a n + e n + c n = (adjPairs n).card := by
    rw [h1, c, ← card_union_of_disjoint]
    · congr 1; ext p
      simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases le_or_gt (avg n) (p.2 - p.1) with hle | hgt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hgt⟩
    · rw [disjoint_filter]; intro p _ h1 h2; linarith
  have hstr := farey_adjPairs_structure n hn
  have hcard_adj : (adjPairs n).card = (D n).card := by
    rw [← hstr.2, card_image_of_injOn]
    intro p hp q hq hEq
    exact adjPairs_unique_den (fun r hr => (hstr.1 r hr).1) hp hq
      (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)
  rw [h2, hcard_adj, card_D_eq_T n hn]

private lemma a_add_e_eq_L {n : ℕ} (hn : 1 ≤ n) :
    a n + e n = L n := by
  have h1 : a n + e n = ((adjPairs n).filter (fun p => avg n ≤ p.2 - p.1)).card := by
    rw [a, e, ← card_union_of_disjoint]
    · congr 1; ext p
      simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨h, hlt⟩ | ⟨h, heq⟩)
        · exact ⟨h, le_of_lt hlt⟩
        · exact ⟨h, le_of_eq heq.symm⟩
      · rintro ⟨h, hle⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, heq.symm⟩
    · rw [disjoint_filter]; intro p _ h1 h2; linarith
  rw [h1, L]
  have hstr := farey_adjPairs_structure n hn
  have hTpos : 0 < T n := by
    have : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_refl 1, hn⟩
    have hle : Nat.totient 1 ≤ T n :=
      single_le_sum (fun _ _ => Nat.zero_le _) this
    have h1 : 1 ≤ T n := by simpa using hle
    omega
  have himg : ((adjPairs n).filter (fun p => avg n ≤ p.2 - p.1)).image
      (fun p => (p.1.den, p.2.den)) =
      (D n).filter (fun p => p.1 * p.2 ≤ T n) := by
    ext ⟨d1, d2⟩
    simp only [mem_image, mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨p, ⟨hp, hle⟩, rfl, rfl⟩
      have hd_mem : (p.1.den, p.2.den) ∈ D n := by
        rw [← hstr.2]; exact mem_image_of_mem _ hp
      refine ⟨hd_mem, ?_⟩
      have hgap := rat_unimodular_eq (hstr.1 p hp).1
      rw [hgap, avg] at hle
      change 1 / ((T n : ℕ) : ℚ) ≤ 1 / ((p.1.den : ℚ) * (p.2.den : ℚ)) at hle
      have hpos1 : (0 : ℚ) < ((p.1.den : ℚ) * (p.2.den : ℚ)) :=
        mul_pos (Nat.cast_pos.mpr p.1.den_pos) (Nat.cast_pos.mpr p.2.den_pos)
      have hpos2 : (0 : ℚ) < (T n : ℚ) := Nat.cast_pos.mpr hTpos
      have hle' : (p.1.den : ℚ) * (p.2.den : ℚ) ≤ (T n : ℚ) :=
        (one_div_le_one_div hpos2 hpos1).mp hle
      exact_mod_cast hle'
    · rintro ⟨hd_mem, hmul⟩
      rw [← hstr.2, mem_image] at hd_mem
      obtain ⟨p, hp, hpeq⟩ := hd_mem
      have hp1 : p.1.den = d1 := congrArg Prod.fst hpeq
      have hp2 : p.2.den = d2 := congrArg Prod.snd hpeq
      refine ⟨p, ⟨hp, ?_⟩, hp1, hp2⟩
      have hgap := rat_unimodular_eq (hstr.1 p hp).1
      rw [hgap, avg]
      change 1 / ((T n : ℕ) : ℚ) ≤ 1 / ((p.1.den : ℚ) * (p.2.den : ℚ))
      have hpos1 : (0 : ℚ) < ((p.1.den : ℚ) * (p.2.den : ℚ)) :=
        mul_pos (Nat.cast_pos.mpr p.1.den_pos) (Nat.cast_pos.mpr p.2.den_pos)
      have hpos2 : (0 : ℚ) < (T n : ℚ) := Nat.cast_pos.mpr hTpos
      apply (one_div_le_one_div hpos2 hpos1).mpr
      rw [hp1, hp2]
      exact_mod_cast hmul
  rw [← himg, card_image_of_injOn]
  intro p hp q hq hEq
  exact adjPairs_unique_den (fun r hr => (hstr.1 r hr).1)
    (mem_filter.mp hp).1 (mem_filter.mp hq).1
    (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)

-- === Section 2: Exact Mobius inversion and Dirichlet hyperbola identity ===

private lemma L_eq_mobius_sum (n : ℕ) :
    (L n : ℤ) = ∑ k ∈ Icc 1 n, (ArithmeticFunction.moebius k : ℤ) *
      (S (n / k) (T n / k ^ 2) : ℤ) := by
  let R := (Icc 1 n ×ˢ Icc 1 n).filter (fun p => n < p.1 + p.2 ∧ p.1 * p.2 ≤ T n)
  have hL : (L n : ℤ) = ∑ p ∈ R, if Nat.gcd p.1 p.2 = 1 then (1 : ℤ) else 0 := by
    rw [L, sum_boole]
    norm_cast
    congr 1
    ext p
    simp only [D, R, mem_filter, mem_product, Nat.Coprime]
    tauto
  rw [hL]
  have hmob : ∀ p ∈ R, (if Nat.gcd p.1 p.2 = 1 then (1 : ℤ) else 0) =
      ∑ k ∈ Icc 1 n, if k ∣ p.1 ∧ k ∣ p.2 then (ArithmeticFunction.moebius k : ℤ) else 0 := by
    intro p hp
    have hp1 : 1 ≤ p.1 ∧ p.1 ≤ n := mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1
    have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left _ (by omega)
    have hg_le : Nat.gcd p.1 p.2 ≤ n := le_trans (Nat.gcd_le_left _ (by omega)) hp1.2
    have hdiv_sub : (Nat.gcd p.1 p.2).divisors ⊆ Icc 1 n := by
      intro k hk
      rw [Nat.mem_divisors] at hk
      rw [mem_Icc]
      exact ⟨Nat.pos_of_dvd_of_pos hk.1 hg_pos, le_trans (Nat.le_of_dvd hg_pos hk.1) hg_le⟩
    have hsum_eq : ∑ k ∈ Icc 1 n, (if k ∣ p.1 ∧ k ∣ p.2 then (ArithmeticFunction.moebius k : ℤ) else 0) =
        ∑ k ∈ (Nat.gcd p.1 p.2).divisors, (ArithmeticFunction.moebius k : ℤ) := by
      rw [← sum_filter]
      congr 1
      ext k
      simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, _⟩
        have hkg : k ∣ Nat.gcd p.1 p.2 := Nat.dvd_gcd h1 h2
        exact ⟨⟨Nat.pos_of_dvd_of_pos hkg hg_pos, le_trans (Nat.le_of_dvd hg_pos hkg) hg_le⟩, h1, h2⟩
    rw [hsum_eq]
    have hsum_div : ∑ d ∈ (Nat.gcd p.1 p.2).divisors, (ArithmeticFunction.moebius d : ℤ) =
        if Nat.gcd p.1 p.2 = 1 then 1 else 0 := by
      have h1 := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd p.1 p.2))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
      rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
        ArithmeticFunction.moebius a * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) b))] at h1
      have h2 : ∑ d ∈ (Nat.gcd p.1 p.2).divisors,
          ArithmeticFunction.moebius d *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) (Nat.gcd p.1 p.2 / d)) =
          ∑ d ∈ (Nat.gcd p.1 p.2).divisors, (ArithmeticFunction.moebius d : ℤ) := by
        apply sum_congr rfl
        intro d hd
        have hd_mem := Nat.mem_divisors.mp hd
        have hq_ne : Nat.gcd p.1 p.2 / d ≠ 0 := by
          have := Nat.div_pos (Nat.le_of_dvd hg_pos hd_mem.1) (Nat.pos_of_dvd_of_pos hd_mem.1 hg_pos)
          omega
        simp [ArithmeticFunction.zeta_apply, hq_ne]
      rw [← h2]
      exact h1
    exact hsum_div.symm
  rw [sum_congr rfl hmob, sum_comm]
  apply sum_congr rfl
  intro k hk
  have hk_pos : 0 < k := (mem_Icc.mp hk).1
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  -- Bijection between {p ∈ R | k ∣ p.1 ∧ k ∣ p.2} and S_set (n / k) (T n / k ^ 2)
  rw [S]
  apply card_bij (fun p _ => (p.1 / k, p.2 / k))
  · intro p hp
    simp only [R, mem_filter, mem_product, mem_Icc] at hp ⊢
    rcases hp with ⟨⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, hsum, hprod⟩, hd1, hd2⟩
    obtain ⟨u, hu⟩ := hd1
    obtain ⟨v, hv⟩ := hd2
    have hu_eq : p.1 / k = u := by rw [hu, Nat.mul_div_cancel_left _ hk_pos]
    have hv_eq : p.2 / k = v := by rw [hv, Nat.mul_div_cancel_left _ hk_pos]
    rw [hu_eq, hv_eq]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩
    · by_contra h0; simp at h0; subst h0; simp at hu; omega
    · exact Nat.le_div_iff_mul_le hk_pos |>.mpr (by rw [mul_comm, ← hu]; exact h1u)
    · by_contra h0; simp at h0; subst h0; simp at hv; omega
    · exact Nat.le_div_iff_mul_le hk_pos |>.mpr (by rw [mul_comm, ← hv]; exact h2u)
    · by_contra hle
      have h1 : u + v ≤ n / k := by omega
      have h2 : k * (u + v) ≤ n := by
        calc k * (u + v) ≤ k * (n / k) := Nat.mul_le_mul_left k h1
             _ ≤ n := Nat.mul_div_le n k
      have h3 : p.1 + p.2 = k * (u + v) := by rw [hu, hv]; ring
      omega
    · rw [Nat.le_div_iff_mul_le (pow_pos hk_pos 2)]
      calc u * v * k ^ 2 = (k * u) * (k * v) := by ring
           _ = p.1 * p.2 := by rw [hu, hv]
           _ ≤ T n := hprod
  · intro p1 hp1 p2 hp2 hEq
    simp only [mem_filter] at hp1 hp2
    have h1 : p1.1 / k = p2.1 / k := congrArg Prod.fst hEq
    have h2 : p1.2 / k = p2.2 / k := congrArg Prod.snd hEq
    have ha : p1.1 = p2.1 := by
      rw [← Nat.mul_div_cancel' hp1.2.1, ← Nat.mul_div_cancel' hp2.2.1, h1]
    have hb : p1.2 = p2.2 := by
      rw [← Nat.mul_div_cancel' hp1.2.2, ← Nat.mul_div_cancel' hp2.2.2, h2]
    exact Prod.ext ha hb
  · intro q hq
    simp only [mem_filter, mem_product, mem_Icc] at hq
    rcases hq with ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hsum, hprod⟩
    refine ⟨(k * q.1, k * q.2), ?_, ?_⟩
    · simp only [R, mem_filter, mem_product, mem_Icc]
      refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩, dvd_mul_right k _, dvd_mul_right k _⟩
      · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
      · calc k * q.1 ≤ k * (n / k) := Nat.mul_le_mul_left k hu2
             _ ≤ n := Nat.mul_div_le n k
      · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
      · calc k * q.2 ≤ k * (n / k) := Nat.mul_le_mul_left k hv2
             _ ≤ n := Nat.mul_div_le n k
      · have h1 : n / k + 1 ≤ q.1 + q.2 := by omega
        have h2 : n < k * (n / k + 1) := by
          have := Nat.lt_mul_div_succ n hk_pos
          linarith
        calc n < k * (n / k + 1) := h2
             _ ≤ k * (q.1 + q.2) := Nat.mul_le_mul_left k h1
             _ = k * q.1 + k * q.2 := by ring
      · have h1 : q.1 * q.2 * k ^ 2 ≤ T n :=
          (Nat.le_div_iff_mul_le (pow_pos hk_pos 2)).mp hprod
        calc k * q.1 * (k * q.2) = q.1 * q.2 * k ^ 2 := by ring
             _ ≤ T n := h1
    · exact Prod.ext (Nat.mul_div_cancel_left _ hk_pos) (Nat.mul_div_cancel_left _ hk_pos)

/-- Hyperbola lattice count `H X Y = #{(u, v) ∈ [1, X]² | u * v ≤ Y}`. -/
def H (X Y : ℕ) : ℕ :=
  ((Icc 1 X ×ˢ Icc 1 X).filter (fun p => p.1 * p.2 ≤ Y)).card

private lemma card_triangle_le (X : ℕ) :
    ((Icc 1 X ×ˢ Icc 1 X).filter (fun p => p.1 + p.2 ≤ X)).card = X * (X - 1) / 2 := by
  induction X with
  | zero => decide
  | succ X ih =>
    let A := (Icc 1 (X + 1) ×ˢ Icc 1 (X + 1)).filter (fun p => p.1 + p.2 ≤ X + 1)
    let A0 := (Icc 1 X ×ˢ Icc 1 X).filter (fun p => p.1 + p.2 ≤ X)
    let B := (Icc 1 X).image (fun u => (u, X + 1 - u))
    have hEq : A = A0 ∪ B := by
      ext ⟨u, v⟩
      simp only [A, A0, B, mem_union, mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hsum⟩
        rcases lt_or_eq_of_le hsum with hlt | heq
        · exact Or.inl ⟨⟨⟨hu1, by omega⟩, ⟨hv1, by omega⟩⟩, by omega⟩
        · exact Or.inr ⟨u, ⟨hu1, by omega⟩, rfl, by omega⟩
      · rintro (⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hsum⟩ | ⟨u', ⟨hu1, hu2⟩, rfl, rfl⟩)
        · exact ⟨⟨⟨hu1, by omega⟩, ⟨hv1, by omega⟩⟩, by omega⟩
        · exact ⟨⟨⟨hu1, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
    have hdisj : Disjoint A0 B := by
      rw [disjoint_left]
      intro p hp1 hp2
      simp only [A0, B, mem_filter, mem_image, mem_Icc] at hp1 hp2
      rcases hp2 with ⟨u, ⟨_, hu2⟩, rfl⟩
      omega
    have hBcard : B.card = X := by
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      simp
    change A.card = (X + 1) * X / 2
    rw [hEq, card_union_of_disjoint hdisj, ih, hBcard]
    have h2 : 2 * (X * (X - 1) / 2 + X) = (X + 1) * X := by
      have hev : 2 ∣ X * (X - 1) := by
        rcases Nat.even_or_odd X with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · refine ⟨(2 * k + 1) * k, ?_⟩
          have : 2 * k + 1 - 1 = 2 * k := by omega
          rw [this]; ring
      have hdiv := Nat.mul_div_cancel' hev
      rcases X with _ | X'
      · simp
      · simp only [Nat.add_sub_cancel] at hdiv ⊢
        linarith
    have h2' : (X + 1) * X / 2 = X * (X - 1) / 2 + X := by
      rw [← h2, Nat.mul_div_cancel_left _ (by omega)]
    exact h2'.symm

private lemma S_add_triangle_eq_H {X Y : ℕ} (hY : X ^ 2 ≤ 4 * Y) :
    S X Y + X * (X - 1) / 2 = H X Y := by
  rw [S, H, ← card_triangle_le X]
  let P := (Icc 1 X ×ˢ Icc 1 X).filter (fun p => X < p.1 + p.2 ∧ p.1 * p.2 ≤ Y)
  let Q := (Icc 1 X ×ˢ Icc 1 X).filter (fun p => p.1 + p.2 ≤ X)
  have hdisj : Disjoint P Q := by
    rw [disjoint_filter]; intro p _ h1 h2; omega
  have hunion : P ∪ Q = (Icc 1 X ×ˢ Icc 1 X).filter (fun p => p.1 * p.2 ≤ Y) := by
    ext p
    simp only [P, Q, mem_union, mem_filter]
    constructor
    · rintro (⟨hp, _, hmul⟩ | ⟨hp, hsum⟩)
      · exact ⟨hp, hmul⟩
      · refine ⟨hp, ?_⟩
        have h4 : 4 * (p.1 * p.2) ≤ (p.1 + p.2) ^ 2 := by
          zify; nlinarith [sq_nonneg ((p.1 : ℤ) - (p.2 : ℤ))]
        have hsq : (p.1 + p.2) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hsum 2
        omega
    · rintro ⟨hp, hmul⟩
      rcases lt_or_ge X (p.1 + p.2) with hgt | hle
      · exact Or.inl ⟨hp, hgt, hmul⟩
      · exact Or.inr ⟨hp, hle⟩
  rw [← card_union_of_disjoint hdisj, hunion]

private lemma H_eq_hyperbola {X Y : ℕ} (hY : Y ≤ X ^ 2) :
    H X Y + (Nat.sqrt Y) ^ 2 =
      2 * (∑ u ∈ Icc (Y / X + 1) (Nat.sqrt Y), Y / u) + 2 * (Y / X) * X := by
  set R := Nat.sqrt Y
  set M := Y / X
  have hR_le_X : R ≤ X := by
    have h1 : R * R ≤ Y := Nat.sqrt_le Y
    nlinarith
  have hM_le_R : M ≤ R := by
    by_cases hX0 : X = 0
    · simp [M, hX0]
    · have h1 : M * X ≤ Y := Nat.div_mul_le_self Y X
      have h2 : M * M ≤ Y := by
        by_contra hgt
        have hgt' : Y < M * M := Nat.lt_of_not_ge hgt
        have hMX : M ≤ X := by
          rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
          nlinarith
        nlinarith
      exact Nat.le_sqrt.mpr h2
  let All := (Icc 1 X ×ˢ Icc 1 X).filter (fun p => p.1 * p.2 ≤ Y)
  let A := All.filter (fun p => p.1 ≤ R)
  let B := All.filter (fun p => p.2 ≤ R)
  have hAB : A ∪ B = All := by
    ext p
    simp only [A, B, All, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h1 : p.1 ≤ R
      · exact Or.inl ⟨h, h1⟩
      · right; refine ⟨h, ?_⟩
        by_contra h2
        have hlt : Y < (R + 1) * (R + 1) := Nat.lt_succ_sqrt Y
        have hmul : (R + 1) * (R + 1) ≤ p.1 * p.2 := Nat.mul_le_mul (by omega) (by omega)
        omega
  have hAinterB : A ∩ B = Icc 1 R ×ˢ Icc 1 R := by
    ext ⟨u, v⟩
    simp only [A, B, All, mem_inter, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, _⟩, huR⟩, ⟨_, hvR⟩⟩
      exact ⟨⟨hu1, huR⟩, ⟨hv1, hvR⟩⟩
    · rintro ⟨⟨hu1, huR⟩, ⟨hv1, hvR⟩⟩
      have hmul : u * v ≤ Y := le_trans (Nat.mul_le_mul huR hvR) (Nat.sqrt_le Y)
      exact ⟨⟨⟨⟨⟨hu1, le_trans huR hR_le_X⟩, ⟨hv1, le_trans hvR hR_le_X⟩⟩, hmul⟩, huR⟩,
        ⟨⟨⟨⟨hu1, le_trans huR hR_le_X⟩, ⟨hv1, le_trans hvR hR_le_X⟩⟩, hmul⟩, hvR⟩⟩
  have hBcard : B.card = A.card := by
    apply card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [A, B, All, mem_filter, mem_product, mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [mul_comm]; exact hp.1.2⟩, hp.2⟩
    · intro p1 _ p2 _ hEq
      exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [A, B, All, mem_filter, mem_product, mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [mul_comm]; exact hp.1.2⟩, hp.2⟩
  have hAcard : A.card = M * X + ∑ u ∈ Icc (M + 1) R, Y / u := by
    have hfib : A.card = ∑ u ∈ Icc 1 R, ((Icc 1 X).filter (fun v => u * v ≤ Y)).card := by
      have hmap : A = (Icc 1 R).biUnion (fun u =>
          ((Icc 1 X).filter (fun v => u * v ≤ Y)).image (fun v => (u, v))) := by
        ext ⟨u, v⟩
        simp only [A, All, mem_filter, mem_product, mem_Icc, mem_biUnion, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨⟨hu1, _⟩, ⟨hv1, hv2⟩⟩, hmul⟩, huR⟩
          exact ⟨u, ⟨hu1, huR⟩, v, ⟨⟨hv1, hv2⟩, hmul⟩, rfl, rfl⟩
        · rintro ⟨u', ⟨hu1, huR⟩, v', ⟨⟨hv1, hv2⟩, hmul⟩, rfl, rfl⟩
          exact ⟨⟨⟨⟨hu1, le_trans huR hR_le_X⟩, ⟨hv1, hv2⟩⟩, hmul⟩, huR⟩
      rw [hmap, card_biUnion]
      · apply sum_congr rfl
        intro u _
        exact card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro u1 _ u2 _ hne
        rw [Function.onFun, disjoint_left]
        intro p hp1 hp2
        simp only [mem_image] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩
        rcases hp2 with ⟨_, _, hEq⟩
        exact hne (congrArg Prod.fst hEq).symm
    rw [hfib]
    have hsplit : Icc 1 R = Icc 1 M ∪ Icc (M + 1) R := by
      ext u
      simp only [mem_union, mem_Icc]
      constructor
      · intro ⟨h1, h2⟩
        rcases le_or_gt u M with hle | hgt
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr ⟨hgt, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, le_trans h2 hM_le_R⟩
        · exact ⟨le_trans (Nat.le_add_left 1 M) h1, h2⟩
    have hdisj : Disjoint (Icc 1 M) (Icc (M + 1) R) := by
      rw [disjoint_left]; intro u h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hsplit, sum_union hdisj]
    congr 1
    · have h1 : ∀ u ∈ Icc 1 M, ((Icc 1 X).filter (fun v => u * v ≤ Y)).card = X := by
        intro u hu
        have huM : u ≤ M := (mem_Icc.mp hu).2
        have hflt : (Icc 1 X).filter (fun v => u * v ≤ Y) = Icc 1 X := by
          rw [filter_eq_self]
          intro v hv
          have hvX : v ≤ X := (mem_Icc.mp hv).2
          calc u * v ≤ M * X := Nat.mul_le_mul huM hvX
               _ ≤ Y := Nat.div_mul_le_self Y X
        rw [hflt, Nat.card_Icc, Nat.add_sub_cancel]
      rw [sum_congr rfl h1, sum_const, Nat.card_Icc, Nat.add_sub_cancel]
      simp
    · apply sum_congr rfl
      intro u hu
      have hu1 : M + 1 ≤ u := (mem_Icc.mp hu).1
      have huR : u ≤ R := (mem_Icc.mp hu).2
      have hupos : 0 < u := lt_of_lt_of_le (Nat.succ_pos M) hu1
      have hXpos : 0 < X := lt_of_lt_of_le hupos (le_trans huR hR_le_X)
      have hdiv_lt : Y / u ≤ X := by
        rw [Nat.div_le_iff_le_mul_add_pred hupos]
        have h1 : Y < (M + 1) * X := by
          simpa [M, mul_comm] using Nat.lt_mul_div_succ Y hXpos
        have h2 : (M + 1) * X ≤ u * X := Nat.mul_le_mul_right X hu1
        have h3 : u * X = X * u := mul_comm u X
        omega
      have hflt : (Icc 1 X).filter (fun v => u * v ≤ Y) = Icc 1 (Y / u) := by
        ext v
        simp only [mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨hv1, _⟩, hmul⟩
          exact ⟨hv1, (Nat.le_div_iff_mul_le hupos).mpr (by rw [mul_comm]; exact hmul)⟩
        · rintro ⟨hv1, hv2⟩
          exact ⟨⟨hv1, le_trans hv2 hdiv_lt⟩,
            by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hupos).mp hv2⟩
      rw [hflt, Nat.card_Icc, Nat.add_sub_cancel]
  have hinc := card_union_add_card_inter A B
  rw [hAB, hAinterB, hBcard, hAcard, card_product, Nat.card_Icc, Nat.add_sub_cancel] at hinc
  change All.card + R ^ 2 = 2 * (∑ u ∈ Icc (M + 1) R, Y / u) + 2 * M * X
  have hsq : R * R = R ^ 2 := by ring
  rw [hsq] at hinc
  linarith

-- === Section 3: Analytic bounds on H(X, Y) and S(X, Y) ===

/-- Continuous main term for `H X Y`. -/
noncomputable def Hcont (x y : ℝ) : ℝ := y * (1 + Real.log (x ^ 2 / y))

/-- Continuous main term for `S X Y`. -/
noncomputable def fcont (x y : ℝ) : ℝ := Hcont x y - x ^ 2 / 2

private lemma two_mul_le_log_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * x
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · apply ContinuousOn.sub
      · apply ContinuousOn.log
        · exact (continuousOn_const.add continuousOn_id).div
            (continuousOn_const.sub continuousOn_id) (fun x hx => by linarith [hx.2])
        · intro x hx
          exact div_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
      · exact continuousOn_const.mul continuousOn_id
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : 0 < 1 + x := by linarith [hx.1]
      have h2 : 0 < 1 - x := by linarith [hx.2]
      have hd1 : HasDerivAt (fun y => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
        have ha : HasDerivAt (fun y => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        have hb : HasDerivAt (fun y => 1 - y) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 1
        have hEq : (1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2 = 2 / (1 - x) ^ 2 := by ring
        rw [← hEq]
        exact ha.div hb (ne_of_gt h2)
      have hd2 : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)))
          ((2 / (1 - x) ^ 2) / ((1 + x) / (1 - x))) x :=
        hd1.log (div_ne_zero (ne_of_gt h1) (ne_of_gt h2))
      have hd3 : HasDerivAt (fun y => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      exact (hd2.sub hd3).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : 0 < 1 + x := by linarith [hx.1]
      have h2 : 0 < 1 - x := by linarith [hx.2]
      have hd1 : HasDerivAt (fun y => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
        have ha : HasDerivAt (fun y => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        have hb : HasDerivAt (fun y => 1 - y) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 1
        have hEq : (1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2 = 2 / (1 - x) ^ 2 := by ring
        rw [← hEq]
        exact ha.div hb (ne_of_gt h2)
      have hd2 : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)))
          ((2 / (1 - x) ^ 2) / ((1 + x) / (1 - x))) x :=
        hd1.log (div_ne_zero (ne_of_gt h1) (ne_of_gt h2))
      have hd3 : HasDerivAt (fun y => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      have hdg : HasDerivAt g ((2 / (1 - x) ^ 2) / ((1 + x) / (1 - x)) - 2) x := hd2.sub hd3
      rw [hdg.deriv]
      have hsimpl : (2 / (1 - x) ^ 2) / ((1 + x) / (1 - x)) - 2 =
          2 * x ^ 2 / ((1 + x) * (1 - x)) := by
        field_simp [ne_of_gt h1, ne_of_gt h2]
        ring
      rw [hsimpl]
      positivity
  have hle := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  rw [hg0] at hle
  linarith

private lemma log_ratio_le_trapezoid {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t / (1 - t ^ 2) := by
  let g : ℝ → ℝ := fun x => 2 * x / (1 - x ^ 2) - Real.log ((1 + x) / (1 - x))
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · apply ContinuousOn.sub
      · exact (continuousOn_const.mul continuousOn_id).div
          (continuousOn_const.sub (continuousOn_id.pow 2))
          (fun x hx => by nlinarith [hx.1, hx.2])
      · apply ContinuousOn.log
        · exact (continuousOn_const.add continuousOn_id).div
            (continuousOn_const.sub continuousOn_id) (fun x hx => by linarith [hx.2])
        · intro x hx
          exact div_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : 0 < 1 + x := by linarith [hx.1]
      have h2 : 0 < 1 - x := by linarith [hx.2]
      have hsq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hda : HasDerivAt (fun y => 2 * y / (1 - y ^ 2))
          (2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2) x := by
        have ha : HasDerivAt (fun y => 2 * y) 2 x := by
          simpa using (hasDerivAt_id x).const_mul 2
        have hb : HasDerivAt (fun y => 1 - y ^ 2) (-(2 * x)) x := by
          have hp : HasDerivAt (fun y => y ^ 2) (2 * x) x := by
            simpa using hasDerivAt_pow 2 x
          exact hp.const_sub 1
        have hEq : (2 * (1 - x ^ 2) - 2 * x * -(2 * x)) / (1 - x ^ 2) ^ 2 =
            2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2 := by ring
        rw [← hEq]
        exact ha.div hb (ne_of_gt hsq)
      have hd1 : HasDerivAt (fun y => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
        have ha : HasDerivAt (fun y => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        have hb : HasDerivAt (fun y => 1 - y) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 1
        have hEq : (1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2 = 2 / (1 - x) ^ 2 := by ring
        rw [← hEq]
        exact ha.div hb (ne_of_gt h2)
      have hdb : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)))
          ((2 / (1 - x) ^ 2) / ((1 + x) / (1 - x))) x :=
        hd1.log (div_ne_zero (ne_of_gt h1) (ne_of_gt h2))
      exact (hda.sub hdb).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : 0 < 1 + x := by linarith [hx.1]
      have h2 : 0 < 1 - x := by linarith [hx.2]
      have hsq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hda : HasDerivAt (fun y => 2 * y / (1 - y ^ 2))
          (2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2) x := by
        have ha : HasDerivAt (fun y => 2 * y) 2 x := by
          simpa using (hasDerivAt_id x).const_mul 2
        have hb : HasDerivAt (fun y => 1 - y ^ 2) (-(2 * x)) x := by
          have hp : HasDerivAt (fun y => y ^ 2) (2 * x) x := by
            simpa using hasDerivAt_pow 2 x
          exact hp.const_sub 1
        have hEq : (2 * (1 - x ^ 2) - 2 * x * -(2 * x)) / (1 - x ^ 2) ^ 2 =
            2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2 := by ring
        rw [← hEq]
        exact ha.div hb (ne_of_gt hsq)
      have hd1 : HasDerivAt (fun y => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
        have ha : HasDerivAt (fun y => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        have hb : HasDerivAt (fun y => 1 - y) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 1
        have hEq : (1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2 = 2 / (1 - x) ^ 2 := by ring
        rw [← hEq]
        exact ha.div hb (ne_of_gt h2)
      have hdb : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)))
          ((2 / (1 - x) ^ 2) / ((1 + x) / (1 - x))) x :=
        hd1.log (div_ne_zero (ne_of_gt h1) (ne_of_gt h2))
      have hdg : HasDerivAt g (2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2 -
          (2 / (1 - x) ^ 2) / ((1 + x) / (1 - x))) x := hda.sub hdb
      rw [hdg.deriv]
      have hsimpl : 2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2 -
          (2 / (1 - x) ^ 2) / ((1 + x) / (1 - x)) = 4 * x ^ 2 / (1 - x ^ 2) ^ 2 := by
        field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt hsq]
        ring
      rw [hsimpl]
      positivity
  have hle := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  rw [hg0] at hle
  linarith

private lemma inv_le_log_midpoint {u : ℕ} (hu : 1 ≤ u) :
    (1 : ℝ) / (u : ℝ) ≤ Real.log (((u : ℝ) + 1 / 2) / ((u : ℝ) - 1 / 2)) := by
  have hu' : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hpos : (0 : ℝ) < (u : ℝ) := by linarith
  set t : ℝ := 1 / (2 * (u : ℝ))
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h := two_mul_le_log_ratio ht0 ht1
  have h1 : 2 * t = 1 / (u : ℝ) := by
    simp only [t]; field_simp [ne_of_gt hpos]
  have h2 : (1 + t) / (1 - t) = ((u : ℝ) + 1 / 2) / ((u : ℝ) - 1 / 2) := by
    simp only [t]
    field_simp [ne_of_gt hpos]
  rwa [h1, h2] at h

private lemma log_le_trapezoid_step {u : ℕ} (hu : 1 ≤ u) :
    Real.log (((u : ℝ) + 1) / (u : ℝ)) ≤ ((1 : ℝ) / (u : ℝ) + (1 : ℝ) / ((u : ℝ) + 1)) / 2 := by
  have hu' : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hpos : (0 : ℝ) < (u : ℝ) := by linarith
  set t : ℝ := 1 / (2 * (u : ℝ) + 1)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h := log_ratio_le_trapezoid ht0 ht1
  have h1 : (1 + t) / (1 - t) = ((u : ℝ) + 1) / (u : ℝ) := by
    simp only [t]
    field_simp [ne_of_gt hpos, (by linarith : (2 * (u : ℝ) + 1) ≠ 0)]
    ring
  have h2 : 2 * t / (1 - t ^ 2) = ((1 : ℝ) / (u : ℝ) + (1 : ℝ) / ((u : ℝ) + 1)) / 2 := by
    have ht_ne : 1 - t ^ 2 ≠ 0 := by nlinarith only [ht0, ht1]
    have h2u1 : (2 * (u : ℝ) + 1) ≠ 0 := by linarith
    have hu1 : ((u : ℝ) + 1) ≠ 0 := by linarith
    have h1t : 1 - t ^ 2 = (4 * (u : ℝ) ^ 2 + 4 * (u : ℝ)) / (2 * (u : ℝ) + 1) ^ 2 := by
      simp only [t]; field_simp [h2u1]; ring
    rw [h1t]
    simp only [t]
    field_simp [ne_of_gt hpos, hu1, h2u1]
    ring
  rwa [h1, h2] at h

private lemma sum_inv_le_log_midpoint {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ u ∈ Icc a b, (1 : ℝ) / (u : ℝ) ≤ Real.log (((b : ℝ) + 1 / 2) / ((a : ℝ) - 1 / 2)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton]
    exact inv_le_log_midpoint ha
  | succ b hab ih =>
    rw [sum_Icc_succ_top (by omega : a ≤ b + 1)]
    have hstep := inv_le_log_midpoint (by omega : 1 ≤ b + 1)
    have ha' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hb' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    have hlog_add : Real.log (((b : ℝ) + 1 / 2) / ((a : ℝ) - 1 / 2)) +
        Real.log ((((b + 1 : ℕ) : ℝ) + 1 / 2) / (((b + 1 : ℕ) : ℝ) - 1 / 2)) =
        Real.log ((((b + 1 : ℕ) : ℝ) + 1 / 2) / ((a : ℝ) - 1 / 2)) := by
      rw [← Real.log_mul]
      · congr 1
        push_cast
        have hbn : (b : ℝ) + 1 - 1 / 2 = (b : ℝ) + 1 / 2 := by ring
        rw [hbn]
        field_simp [(by linarith : (a : ℝ) - 1 / 2 ≠ 0), (by linarith : (b : ℝ) + 1 / 2 ≠ 0)]
      · exact div_ne_zero (by linarith) (by linarith)
      · push_cast; exact div_ne_zero (by linarith) (by linarith)
    linarith

private lemma log_trapezoid_le_sum_inv {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / (a : ℝ)) + 1 / (2 * (a : ℝ)) + 1 / (2 * (b : ℝ)) ≤
      ∑ u ∈ Icc a b, (1 : ℝ) / (u : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have ha' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    simp only [Icc_self, sum_singleton, div_self (by linarith : (a : ℝ) ≠ 0), Real.log_one, zero_add]
    field_simp [(by linarith : (a : ℝ) ≠ 0)]
    linarith
  | succ b hab ih =>
    rw [sum_Icc_succ_top (by omega : a ≤ b + 1)]
    have hstep := log_le_trapezoid_step (by omega : 1 ≤ b)
    have ha' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hb' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    have hlog_add : Real.log ((b : ℝ) / (a : ℝ)) + Real.log (((b : ℝ) + 1) / (b : ℝ)) =
        Real.log ((((b + 1 : ℕ) : ℝ)) / (a : ℝ)) := by
      rw [← Real.log_mul]
      · congr 1; push_cast; field_simp [(by linarith : (a : ℝ) ≠ 0), (by linarith : (b : ℝ) ≠ 0)]
      · exact div_ne_zero (by linarith) (by linarith)
      · exact div_ne_zero (by linarith) (by linarith)
    have halg : 1 / (2 * (b : ℝ)) + 1 / (2 * ((b : ℝ) + 1)) =
        ((1 : ℝ) / (b : ℝ) + (1 : ℝ) / ((b : ℝ) + 1)) / 2 := by
      field_simp [(by linarith : (b : ℝ) ≠ 0), (by linarith : (b : ℝ) + 1 ≠ 0)]
    have halg2 : (1 : ℝ) / ((b + 1 : ℕ) : ℝ) =
        1 / (2 * ((b : ℝ) + 1)) + 1 / (2 * ((b : ℝ) + 1)) := by
      push_cast
      field_simp [(by linarith : (b : ℝ) + 1 ≠ 0)]
      ring
    have hcast : 1 / (2 * ((b + 1 : ℕ) : ℝ)) = 1 / (2 * ((b : ℝ) + 1)) := by push_cast; rfl
    rw [hcast]
    linarith

private lemma S_real_eq_hyperbola {X Y : ℕ} (hX : 1 ≤ X) (hY4 : X ^ 2 ≤ 4 * Y) (hYsq : Y ≤ X ^ 2) :
    (S X Y : ℝ) = 2 * (∑ u ∈ Icc (Y / X + 1) (Nat.sqrt Y), ((Y / u : ℕ) : ℝ)) +
      2 * ((Y / X : ℕ) : ℝ) * (X : ℝ) - ((Nat.sqrt Y : ℕ) : ℝ) ^ 2 -
      (X : ℝ) * ((X : ℝ) - 1) / 2 := by
  have hS_tri := S_add_triangle_eq_H hY4
  have hH_hyp := H_eq_hyperbola hYsq
  have htri_even : 2 ∣ X * (X - 1) := by
    rcases Nat.even_or_odd X with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this]; ring
  have h1 : 2 * (S X Y) + X * (X - 1) + 2 * (Nat.sqrt Y) ^ 2 =
      4 * (∑ u ∈ Icc (Y / X + 1) (Nat.sqrt Y), Y / u) + 4 * (Y / X) * X := by
    have hdiv := Nat.mul_div_cancel' htri_even
    linarith [hS_tri, hH_hyp, hdiv]
  have h1r : 2 * (S X Y : ℝ) + (X : ℝ) * ((X - 1 : ℕ) : ℝ) + 2 * ((Nat.sqrt Y : ℕ) : ℝ) ^ 2 =
      4 * (∑ u ∈ Icc (Y / X + 1) (Nat.sqrt Y), ((Y / u : ℕ) : ℝ)) +
      4 * ((Y / X : ℕ) : ℝ) * (X : ℝ) := by
    exact_mod_cast h1
  have hXm1 : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
    rw [Nat.cast_sub hX]; simp
  rw [hXm1] at h1r
  linarith

private lemma fcont_eq_sqrt_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    fcont x y = 2 * y * Real.log (Real.sqrt y / (y / x)) + y - x ^ 2 / 2 := by
  rw [fcont, Hcont]
  have hsqY : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
  have harg : x ^ 2 / y = (Real.sqrt y / (y / x)) ^ 2 := by
    rw [div_pow, hsqY]
    field_simp [ne_of_gt hy, ne_of_gt hx]
  rw [harg, Real.log_pow]
  ring

private lemma S_le_fcont_gen {X Y : ℕ} (hX : 5 ≤ X) (hY_lo : 25 * X ^ 2 ≤ 100 * Y)
    (hY_hi : 100 * Y ≤ 45 * X ^ 2) :
    (S X Y : ℝ) ≤ fcont (X : ℝ) (Y : ℝ) + (Real.sqrt (Y : ℝ) - (X : ℝ) / 2) + 5 / 2 := by
  have hXpos : 0 < X := by omega
  have hXr : (5 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hYlo_r : (1 / 4 : ℝ) * (X : ℝ) ^ 2 ≤ (Y : ℝ) := by
    have : (25 : ℝ) * (X : ℝ) ^ 2 ≤ 100 * (Y : ℝ) := by exact_mod_cast hY_lo
    linarith
  have hYhi_r : (Y : ℝ) ≤ (45 / 100 : ℝ) * (X : ℝ) ^ 2 := by
    have : 100 * (Y : ℝ) ≤ (45 : ℝ) * (X : ℝ) ^ 2 := by exact_mod_cast hY_hi
    linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by nlinarith only [hYlo_r, hXr]
  have hY_ge_X : X ≤ Y := by nlinarith only [hY_lo, hX]
  have hY4 : X ^ 2 ≤ 4 * Y := by nlinarith only [hY_lo, hX]
  have hYsq : Y ≤ X ^ 2 := by nlinarith only [hY_hi, hX]
  set M := Y / X
  set R := Nat.sqrt Y
  have hM1 : 1 ≤ M := Nat.div_pos hY_ge_X hXpos
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hM_le : (M : ℝ) * (X : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.div_mul_le_self Y X
  have hM_gt : (Y : ℝ) < ((M : ℝ) + 1) * (X : ℝ) := by
    have h1 : Y < (M + 1) * X := by simpa [M, mul_comm] using Nat.lt_mul_div_succ Y hXpos
    exact_mod_cast h1
  have hMR : M + 1 ≤ R := by
    have hM_ub : 20 * M ≤ 9 * X := by
      have : M * X ≤ Y := Nat.div_mul_le_self Y X
      nlinarith only [this, hY_hi, hX]
    have h1 : (M + 1) * (M + 1) ≤ Y := by
      have hMX : M * X ≤ Y := Nat.div_mul_le_self Y X
      by_cases hM2 : M ≤ 2
      · rcases Nat.le_succ_iff.mp hM2 with hM1' | hM2'
        · nlinarith only [hY_lo, hX, hM1']
        · nlinarith only [hMX, hX, hM2']
      · have hM3 : 3 ≤ M := by omega
        have h9 : 9 * ((M + 1) * (M + 1)) ≤ 9 * (M * X) := by
          nlinarith only [hM_ub, hM3]
        nlinarith only [h9, hMX]
    exact Nat.le_sqrt.mpr h1
  have hS_real : (S X Y : ℝ) = 2 * (∑ u ∈ Icc (M + 1) R, ((Y / u : ℕ) : ℝ)) +
      2 * (M : ℝ) * (X : ℝ) - (R : ℝ) ^ 2 - (X : ℝ) * ((X : ℝ) - 1) / 2 :=
    S_real_eq_hyperbola (by omega) hY4 hYsq
  have hsum_le : ∑ u ∈ Icc (M + 1) R, ((Y / u : ℕ) : ℝ) ≤
      (Y : ℝ) * Real.log (((R : ℝ) + 1 / 2) / ((M : ℝ) + 1 / 2)) := by
    calc ∑ u ∈ Icc (M + 1) R, ((Y / u : ℕ) : ℝ)
        ≤ ∑ u ∈ Icc (M + 1) R, (Y : ℝ) * ((1 : ℝ) / (u : ℝ)) := by
          apply sum_le_sum
          intro u hu
          have hupos : (0 : ℝ) < (u : ℝ) := by
            have := (mem_Icc.mp hu).1; exact_mod_cast (by omega : 0 < u)
          have hdiv : ((Y / u : ℕ) : ℝ) * (u : ℝ) ≤ (Y : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self Y u
          rw [mul_one_div, le_div_iff₀ hupos]
          exact hdiv
      _ = (Y : ℝ) * ∑ u ∈ Icc (M + 1) R, (1 : ℝ) / (u : ℝ) := by rw [← mul_sum]
      _ ≤ (Y : ℝ) * Real.log (((R : ℝ) + 1 / 2) / (((M + 1 : ℕ) : ℝ) - 1 / 2)) := by
          apply mul_le_mul_of_nonneg_left (sum_inv_le_log_midpoint (by omega) hMR) (le_of_lt hYpos)
      _ = (Y : ℝ) * Real.log (((R : ℝ) + 1 / 2) / ((M : ℝ) + 1 / 2)) := by
          congr 2; push_cast; ring
  have hsYpos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr hYpos
  have hsqY : (Real.sqrt (Y : ℝ)) ^ 2 = (Y : ℝ) := Real.sq_sqrt (le_of_lt hYpos)
  have hf_eq := fcont_eq_sqrt_log (by linarith : (0 : ℝ) < (X : ℝ)) hYpos
  have hlog_split : Real.log (((R : ℝ) + 1 / 2) / ((M : ℝ) + 1 / 2)) -
      Real.log (Real.sqrt (Y : ℝ) / ((Y : ℝ) / (X : ℝ))) =
      Real.log (((Y : ℝ) / (X : ℝ)) / ((M : ℝ) + 1 / 2)) +
      Real.log (((R : ℝ) + 1 / 2) / Real.sqrt (Y : ℝ)) := by
    have h1 : (((R : ℝ) + 1 / 2) / ((M : ℝ) + 1 / 2)) / (Real.sqrt (Y : ℝ) / ((Y : ℝ) / (X : ℝ))) =
        (((Y : ℝ) / (X : ℝ)) / ((M : ℝ) + 1 / 2)) * (((R : ℝ) + 1 / 2) / Real.sqrt (Y : ℝ)) := by
      field_simp [ne_of_gt hsYpos, ne_of_gt hYpos, (by linarith : (X : ℝ) ≠ 0),
        (by linarith : (M : ℝ) + 1 / 2 ≠ 0)]
    rw [← Real.log_div (div_ne_zero (by positivity) (by linarith))
      (div_ne_zero (ne_of_gt hsYpos) (div_ne_zero (ne_of_gt hYpos) (by linarith))),
      h1, Real.log_mul (div_ne_zero (div_ne_zero (ne_of_gt hYpos) (by linarith)) (by linarith))
      (div_ne_zero (by positivity) (ne_of_gt hsYpos))]
  have hlogA : Real.log (((Y : ℝ) / (X : ℝ)) / ((M : ℝ) + 1 / 2)) ≤
      ((Y : ℝ) / (X : ℝ)) / ((M : ℝ) + 1 / 2) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (div_pos hYpos (by linarith)) (by linarith))
  have hPieceA : 2 * ((M : ℝ) * (X : ℝ) - (Y : ℝ)) +
      2 * (Y : ℝ) * Real.log (((Y : ℝ) / (X : ℝ)) / ((M : ℝ) + 1 / 2)) ≤ -(X : ℝ) + 5 / 2 := by
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 / 2 := by linarith
    set δ : ℝ := (Y : ℝ) / (X : ℝ) - (M : ℝ)
    have hδ0 : 0 ≤ δ := by
      simp only [δ]; rw [sub_nonneg, le_div_iff₀ (by linarith)]; exact hM_le
    have hδ1 : δ < 1 := by
      simp only [δ]; rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]; linarith
    have hY_δ : (Y : ℝ) = ((M : ℝ) + δ) * (X : ℝ) := by
      simp only [δ]; field_simp [(by linarith : (X : ℝ) ≠ 0)]; ring
    have hM_lb : (1 / 5 : ℝ) * (X : ℝ) ≤ (M : ℝ) + 1 / 2 := by
      have h5M : 2 * X ≤ 10 * M + 5 := by
        have hMX : Y < (M + 1) * X := by simpa [M, mul_comm] using Nat.lt_mul_div_succ Y hXpos
        have h25 : X ^ 2 < 4 * (M + 1) * X := by nlinarith only [hY_lo, hMX]
        have h25' : X < 4 * (M + 1) := by nlinarith only [h25, hXpos]
        have := hM1
        omega
      have h5Mr : 2 * (X : ℝ) ≤ 10 * (M : ℝ) + 5 := by exact_mod_cast h5M
      linarith
    have hident : (2 * ((M : ℝ) * (X : ℝ) - (Y : ℝ)) +
        2 * (Y : ℝ) * (((Y : ℝ) / (X : ℝ)) / ((M : ℝ) + 1 / 2) - 1) - (-(X : ℝ) + 5 / 2)) *
        ((M : ℝ) + 1 / 2) =
        (X : ℝ) * (2 * (δ - 1 / 2) ^ 2) - (5 / 2 : ℝ) * ((M : ℝ) + 1 / 2) := by
      rw [hY_δ]
      field_simp [ne_of_gt hMpos, (by linarith : (X : ℝ) ≠ 0)]
      ring
    have hsq_le : 2 * (δ - 1 / 2) ^ 2 ≤ 1 / 2 := by nlinarith only [hδ0, hδ1]
    have hprod_le : (2 * ((M : ℝ) * (X : ℝ) - (Y : ℝ)) +
        2 * (Y : ℝ) * (((Y : ℝ) / (X : ℝ)) / ((M : ℝ) + 1 / 2) - 1) - (-(X : ℝ) + 5 / 2)) *
        ((M : ℝ) + 1 / 2) ≤ 0 := by
      rw [hident]; nlinarith only [hsq_le, hM_lb, hXr]
    have h1 : 2 * ((M : ℝ) * (X : ℝ) - (Y : ℝ)) +
        2 * (Y : ℝ) * (((Y : ℝ) / (X : ℝ)) / ((M : ℝ) + 1 / 2) - 1) ≤ -(X : ℝ) + 5 / 2 := by
      nlinarith only [hprod_le, hMpos]
    nlinarith only [h1, hlogA, hYpos]
  have hlogB : Real.log (((R : ℝ) + 1 / 2) / Real.sqrt (Y : ℝ)) ≤
      ((R : ℝ) + 1 / 2) / Real.sqrt (Y : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by positivity) hsYpos)
  have hPieceB : ((Y : ℝ) - (R : ℝ) ^ 2) +
      2 * (Y : ℝ) * Real.log (((R : ℝ) + 1 / 2) / Real.sqrt (Y : ℝ)) ≤ Real.sqrt (Y : ℝ) := by
    set s := Real.sqrt (Y : ℝ)
    have h1 : ((Y : ℝ) - (R : ℝ) ^ 2) +
        2 * (Y : ℝ) * (((R : ℝ) + 1 / 2) / s - 1) =
        -(s - (R : ℝ)) ^ 2 + s := by
      rw [← hsqY]
      field_simp [ne_of_gt hsYpos]
      ring
    nlinarith only [h1, hlogB, hYpos, sq_nonneg (s - (R : ℝ))]
  have hcomb : (S X Y : ℝ) - fcont (X : ℝ) (Y : ℝ) ≤
      (2 * ((M : ℝ) * (X : ℝ) - (Y : ℝ)) +
        2 * (Y : ℝ) * Real.log (((Y : ℝ) / (X : ℝ)) / ((M : ℝ) + 1 / 2))) +
      (((Y : ℝ) - (R : ℝ) ^ 2) +
        2 * (Y : ℝ) * Real.log (((R : ℝ) + 1 / 2) / Real.sqrt (Y : ℝ))) +
      (X : ℝ) / 2 := by
    have h1 : (S X Y : ℝ) ≤ 2 * (Y : ℝ) * Real.log (((R : ℝ) + 1 / 2) / ((M : ℝ) + 1 / 2)) +
        2 * (M : ℝ) * (X : ℝ) - (R : ℝ) ^ 2 - (X : ℝ) * ((X : ℝ) - 1) / 2 := by
      linarith only [hS_real, hsum_le]
    have hmul_log : 2 * (Y : ℝ) * Real.log (((R : ℝ) + 1 / 2) / ((M : ℝ) + 1 / 2)) -
        2 * (Y : ℝ) * Real.log (Real.sqrt (Y : ℝ) / ((Y : ℝ) / (X : ℝ))) =
        2 * (Y : ℝ) * Real.log (((Y : ℝ) / (X : ℝ)) / ((M : ℝ) + 1 / 2)) +
        2 * (Y : ℝ) * Real.log (((R : ℝ) + 1 / 2) / Real.sqrt (Y : ℝ)) := by
      linear_combination 2 * (Y : ℝ) * hlog_split
    have hXalg : (X : ℝ) * ((X : ℝ) - 1) / 2 = (X : ℝ) ^ 2 / 2 - (X : ℝ) / 2 := by ring
    linarith only [h1, hmul_log, hf_eq, hXalg]
  linarith only [hcomb, hPieceA, hPieceB]

private lemma fcont_le_S_gen {X Y : ℕ} (hX : 5 ≤ X) (hY_lo : 25 * X ^ 2 ≤ 100 * Y)
    (hY_hi : 100 * Y ≤ 45 * X ^ 2) :
    fcont (X : ℝ) (Y : ℝ) - (Real.sqrt (Y : ℝ) + (X : ℝ) / 2 - 2 * ((Y : ℝ) / (X : ℝ))) - 9 ≤
      (S X Y : ℝ) := by
  have hXpos : 0 < X := by omega
  have hXr : (5 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hYlo_r : (1 / 4 : ℝ) * (X : ℝ) ^ 2 ≤ (Y : ℝ) := by
    have : (25 : ℝ) * (X : ℝ) ^ 2 ≤ 100 * (Y : ℝ) := by exact_mod_cast hY_lo
    linarith
  have hYhi_r : (Y : ℝ) ≤ (45 / 100 : ℝ) * (X : ℝ) ^ 2 := by
    have : 100 * (Y : ℝ) ≤ (45 : ℝ) * (X : ℝ) ^ 2 := by exact_mod_cast hY_hi
    linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by nlinarith only [hYlo_r, hXr]
  have hY_ge_X : X ≤ Y := by nlinarith only [hY_lo, hX]
  have hY4 : X ^ 2 ≤ 4 * Y := by nlinarith only [hY_lo, hX]
  have hYsq : Y ≤ X ^ 2 := by nlinarith only [hY_hi, hX]
  set M := Y / X
  set R := Nat.sqrt Y
  have hM1 : 1 ≤ M := Nat.div_pos hY_ge_X hXpos
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hR2 : 2 ≤ R := Nat.le_sqrt.mpr (by nlinarith only [hY_lo, hX])
  have hRr : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
  have hM_le : (M : ℝ) * (X : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.div_mul_le_self Y X
  have hM_gt : (Y : ℝ) < ((M : ℝ) + 1) * (X : ℝ) := by
    have h1 : Y < (M + 1) * X := by simpa [M, mul_comm] using Nat.lt_mul_div_succ Y hXpos
    exact_mod_cast h1
  have hR_le : (R : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg R) (le_of_lt hYpos)]
    have : (R : ℝ) * (R : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.sqrt_le Y
    nlinarith only [this]
  have hR_gt : Real.sqrt (Y : ℝ) < (R : ℝ) + 1 := by
    rw [Real.sqrt_lt (le_of_lt hYpos) (by positivity)]
    have : (Y : ℝ) < ((R : ℝ) + 1) * ((R : ℝ) + 1) := by exact_mod_cast Nat.lt_succ_sqrt Y
    nlinarith only [this]
  have hMR : M + 1 ≤ R := by
    have hM_ub : 20 * M ≤ 9 * X := by
      have : M * X ≤ Y := Nat.div_mul_le_self Y X
      nlinarith only [this, hY_hi, hX]
    have h1 : (M + 1) * (M + 1) ≤ Y := by
      have hMX : M * X ≤ Y := Nat.div_mul_le_self Y X
      by_cases hM2 : M ≤ 2
      · rcases Nat.le_succ_iff.mp hM2 with hM1' | hM2'
        · nlinarith only [hY_lo, hX, hM1']
        · nlinarith only [hMX, hX, hM2']
      · have hM3 : 3 ≤ M := by omega
        have h9 : 9 * ((M + 1) * (M + 1)) ≤ 9 * (M * X) := by
          nlinarith only [hM_ub, hM3]
        nlinarith only [h9, hMX]
    exact Nat.le_sqrt.mpr h1
  have hS_real : (S X Y : ℝ) = 2 * (∑ u ∈ Icc (M + 1) R, ((Y / u : ℕ) : ℝ)) +
      2 * (M : ℝ) * (X : ℝ) - (R : ℝ) ^ 2 - (X : ℝ) * ((X : ℝ) - 1) / 2 :=
    S_real_eq_hyperbola (by omega) hY4 hYsq
  have hsum_ge : (Y : ℝ) * (Real.log ((R : ℝ) / ((M : ℝ) + 1)) +
      1 / (2 * ((M : ℝ) + 1)) + 1 / (2 * (R : ℝ))) - ((R : ℝ) - (M : ℝ)) ≤
      ∑ u ∈ Icc (M + 1) R, ((Y / u : ℕ) : ℝ) := by
    have h1 : ∑ u ∈ Icc (M + 1) R, ((Y : ℝ) * ((1 : ℝ) / (u : ℝ)) - 1) ≤
        ∑ u ∈ Icc (M + 1) R, ((Y / u : ℕ) : ℝ) := by
      apply sum_le_sum
      intro u hu
      have huposN : 0 < u := by have := (mem_Icc.mp hu).1; omega
      have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast huposN
      have hlt : Y < (Y / u + 1) * u := by simpa [mul_comm] using Nat.lt_mul_div_succ Y huposN
      have hltr : (Y : ℝ) < (((Y / u : ℕ) : ℝ) + 1) * (u : ℝ) := by exact_mod_cast hlt
      rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hupos]
      linarith
    have h2 : ∑ u ∈ Icc (M + 1) R, ((Y : ℝ) * ((1 : ℝ) / (u : ℝ)) - 1) =
        (Y : ℝ) * (∑ u ∈ Icc (M + 1) R, (1 : ℝ) / (u : ℝ)) - ((R : ℝ) - (M : ℝ)) := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc]
      have hcard : (R + 1 - (M + 1) : ℕ) = R - M := by omega
      rw [hcard, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : M ≤ R)]
    have htrap := log_trapezoid_le_sum_inv (by omega : 1 ≤ M + 1) hMR
    have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; rfl
    rw [hcast] at htrap
    have hmul := mul_le_mul_of_nonneg_left htrap (le_of_lt hYpos)
    linarith only [h1, h2, hmul]
  have hsYpos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr hYpos
  have hsqY : (Real.sqrt (Y : ℝ)) ^ 2 = (Y : ℝ) := Real.sq_sqrt (le_of_lt hYpos)
  have hf_eq := fcont_eq_sqrt_log (by linarith : (0 : ℝ) < (X : ℝ)) hYpos
  have hlog_split : Real.log (Real.sqrt (Y : ℝ) / ((Y : ℝ) / (X : ℝ))) -
      Real.log ((R : ℝ) / ((M : ℝ) + 1)) =
      Real.log (((M : ℝ) + 1) / ((Y : ℝ) / (X : ℝ))) +
      Real.log (Real.sqrt (Y : ℝ) / (R : ℝ)) := by
    have h1 : (Real.sqrt (Y : ℝ) / ((Y : ℝ) / (X : ℝ))) / ((R : ℝ) / ((M : ℝ) + 1)) =
        (((M : ℝ) + 1) / ((Y : ℝ) / (X : ℝ))) * (Real.sqrt (Y : ℝ) / (R : ℝ)) := by
      field_simp [ne_of_gt hsYpos, ne_of_gt hYpos, (by linarith : (X : ℝ) ≠ 0),
        (by linarith : (R : ℝ) ≠ 0), (by linarith : (M : ℝ) + 1 ≠ 0)]
    rw [← Real.log_div (div_ne_zero (ne_of_gt hsYpos) (div_ne_zero (ne_of_gt hYpos) (by linarith)))
      (div_ne_zero (by linarith) (by linarith)), h1,
      Real.log_mul (div_ne_zero (by linarith) (div_ne_zero (ne_of_gt hYpos) (by linarith)))
      (div_ne_zero (ne_of_gt hsYpos) (by linarith))]
  have hPieceA : 2 * ((Y : ℝ) - (M : ℝ) * (X : ℝ)) +
      2 * (Y : ℝ) * Real.log (((M : ℝ) + 1) / ((Y : ℝ) / (X : ℝ))) -
      (Y : ℝ) / ((M : ℝ) + 1) ≤ (X : ℝ) + 4 := by
    have hlogA : Real.log (((M : ℝ) + 1) / ((Y : ℝ) / (X : ℝ))) ≤
        ((M : ℝ) + 1) / ((Y : ℝ) / (X : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) (div_pos hYpos (by linarith)))
    have halg : 2 * ((Y : ℝ) - (M : ℝ) * (X : ℝ)) +
        2 * (Y : ℝ) * (((M : ℝ) + 1) / ((Y : ℝ) / (X : ℝ)) - 1) = 2 * (X : ℝ) := by
      field_simp [ne_of_gt hYpos, (by linarith : (X : ℝ) ≠ 0)]; ring
    have hdiv : (X : ℝ) - 4 ≤ (Y : ℝ) / ((M : ℝ) + 1) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < (M : ℝ) + 1)]
      have hM_lb : (1 / 4 : ℝ) * (X : ℝ) < (M : ℝ) + 1 := by nlinarith only [hYlo_r, hM_gt, hXr]
      nlinarith only [hM_le, hM_lb, hXr]
    nlinarith only [hlogA, hYpos, halg, hdiv]
  have hPieceB : ((R : ℝ) ^ 2 - (Y : ℝ)) +
      2 * (Y : ℝ) * Real.log (Real.sqrt (Y : ℝ) / (R : ℝ)) -
      (Y : ℝ) / (R : ℝ) ≤ -Real.sqrt (Y : ℝ) + 5 / 2 := by
    set s := Real.sqrt (Y : ℝ)
    have hlogB : Real.log (s / (R : ℝ)) ≤ s / (R : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hsYpos (by linarith))
    have he0 : 0 ≤ s - (R : ℝ) := by linarith only [hR_le]
    have he1 : s - (R : ℝ) < 1 := by linarith only [hR_gt]
    have h1 : (((R : ℝ) ^ 2 - (Y : ℝ)) +
        2 * (Y : ℝ) * (s / (R : ℝ) - 1) - (Y : ℝ) / (R : ℝ) + s) * (R : ℝ) =
        (s - (R : ℝ)) * ((s - (R : ℝ)) * (2 * s + (R : ℝ)) - s) := by
      rw [← hsqY]
      field_simp [(by linarith : (R : ℝ) ≠ 0)]
      ring
    have h2 : (s - (R : ℝ)) * ((s - (R : ℝ)) * (2 * s + (R : ℝ)) - s) ≤ (5 / 2 : ℝ) * (R : ℝ) := by
      have hinner : (s - (R : ℝ)) * (2 * s + (R : ℝ)) - s ≤ (5 / 2 : ℝ) * (R : ℝ) := by
        nlinarith only [he0, he1, hRr, hsYpos, hR_gt]
      nlinarith only [he0, he1, hinner, hRr]
    have h3 : ((R : ℝ) ^ 2 - (Y : ℝ)) +
        2 * (Y : ℝ) * (s / (R : ℝ) - 1) - (Y : ℝ) / (R : ℝ) + s ≤ 5 / 2 := by
      nlinarith only [h1, h2, hRr]
    nlinarith only [h3, hlogB, hYpos]
  have hM_ge : (Y : ℝ) / (X : ℝ) - 1 ≤ (M : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith : (0 : ℝ) < (X : ℝ))]
    linarith only [hM_gt]
  have hcomb : fcont (X : ℝ) (Y : ℝ) - (S X Y : ℝ) ≤
      (2 * ((Y : ℝ) - (M : ℝ) * (X : ℝ)) +
        2 * (Y : ℝ) * Real.log (((M : ℝ) + 1) / ((Y : ℝ) / (X : ℝ))) -
        (Y : ℝ) / ((M : ℝ) + 1)) +
      (((R : ℝ) ^ 2 - (Y : ℝ)) +
        2 * (Y : ℝ) * Real.log (Real.sqrt (Y : ℝ) / (R : ℝ)) -
        (Y : ℝ) / (R : ℝ)) +
      2 * ((R : ℝ) - (M : ℝ)) - (X : ℝ) / 2 := by
    have h1 : 2 * (Y : ℝ) * (Real.log ((R : ℝ) / ((M : ℝ) + 1)) +
        1 / (2 * ((M : ℝ) + 1)) + 1 / (2 * (R : ℝ))) =
        2 * (Y : ℝ) * Real.log ((R : ℝ) / ((M : ℝ) + 1)) +
        (Y : ℝ) / ((M : ℝ) + 1) + (Y : ℝ) / (R : ℝ) := by
      field_simp [(by linarith : (M : ℝ) + 1 ≠ 0), (by linarith : (R : ℝ) ≠ 0)]
    have hmul_log : 2 * (Y : ℝ) * Real.log (Real.sqrt (Y : ℝ) / ((Y : ℝ) / (X : ℝ))) -
        2 * (Y : ℝ) * Real.log ((R : ℝ) / ((M : ℝ) + 1)) =
        2 * (Y : ℝ) * Real.log (((M : ℝ) + 1) / ((Y : ℝ) / (X : ℝ))) +
        2 * (Y : ℝ) * Real.log (Real.sqrt (Y : ℝ) / (R : ℝ)) := by
      linear_combination 2 * (Y : ℝ) * hlog_split
    have hXalg : (X : ℝ) * ((X : ℝ) - 1) / 2 = (X : ℝ) ^ 2 / 2 - (X : ℝ) / 2 := by ring
    linarith only [hS_real, hsum_ge, hf_eq, hmul_log, h1, hXalg]
  linarith only [hcomb, hPieceA, hPieceB, hR_le, hM_ge]

private lemma fcont_shift_upper {x y X Y : ℝ}
    (hXpos : 0 < X) (hXx : X ≤ x) (hXx1 : x - 1 ≤ X)
    (hYpos : 0 < Y) (hYy : Y ≤ y)
    (hy_lo : (30 / 100 : ℝ) * x ^ 2 ≤ y) (hy_hi : y ≤ X ^ 2) :
    fcont X Y ≤ fcont x y + (2 / 5 : ℝ) * x := by
  -- Step 1: fcont X Y <= fcont X y (since t -> t*(1 + log(X^2/t)) is increasing on (0, X^2])
  have hstep1 : fcont X Y ≤ fcont X y := by
    rw [fcont, fcont, Hcont, Hcont]
    have hdiff : y * (1 + Real.log (X ^ 2 / y)) - Y * (1 + Real.log (X ^ 2 / Y)) =
        (y - Y) + (y - Y) * Real.log (X ^ 2 / y) + Y * Real.log (Y / y) := by
      have h1 : Real.log (X ^ 2 / y) - Real.log (X ^ 2 / Y) = Real.log (Y / y) := by
        rw [← Real.log_div (div_ne_zero (by positivity) (by linarith))
          (div_ne_zero (by positivity) (by linarith))]
        congr 1; field_simp [ne_of_gt hYpos, (by linarith : y ≠ 0)]
      linear_combination Y * h1
    have hlog1 : 0 ≤ Real.log (X ^ 2 / y) := by
      apply Real.log_nonneg
      rw [one_le_div (by linarith)]
      exact hy_hi
    have hlog2 : Real.log (y / Y) ≤ y / Y - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) hYpos)
    have hlog2' : -(y - Y) ≤ Y * Real.log (Y / y) := by
      have hinv : Real.log (Y / y) = -Real.log (y / Y) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      have hmul : Y * (y / Y - 1) = y - Y := by field_simp [ne_of_gt hYpos]
      nlinarith only [hlog2, hYpos, hmul]
    nlinarith only [hdiff, hlog1, hlog2', hYy]
  -- Step 2: fcont X y - fcont x y = 2*y*log(X/x) + (x^2 - X^2)/2 <= (2/5)*x
  have hstep2 : fcont X y ≤ fcont x y + (2 / 5 : ℝ) * x := by
    rw [fcont, fcont, Hcont, Hcont]
    have hxpos : 0 < x := by linarith
    have hypos : 0 < y := by linarith
    have hlog_diff : Real.log (X ^ 2 / y) - Real.log (x ^ 2 / y) = 2 * Real.log (X / x) := by
      rw [← Real.log_div (div_ne_zero (by positivity) (ne_of_gt hypos))
        (div_ne_zero (by positivity) (ne_of_gt hypos))]
      have h1 : (X ^ 2 / y) / (x ^ 2 / y) = (X / x) ^ 2 := by
        field_simp [ne_of_gt hypos, ne_of_gt hxpos]
      rw [h1, Real.log_pow]; ring
    have hlog_le : Real.log (X / x) ≤ X / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hXpos hxpos)
    have hmul : 2 * y * (X / x - 1) + (x ^ 2 - X ^ 2) / 2 ≤ (2 / 5 : ℝ) * x := by
      have h1 : (2 * y * (X / x - 1) + (x ^ 2 - X ^ 2) / 2) * x =
          (x - X) * (x * (x + X) / 2 - 2 * y) := by
        field_simp [ne_of_gt hxpos]; ring
      have h2 : (x - X) * (x * (x + X) / 2 - 2 * y) ≤ (2 / 5 : ℝ) * x ^ 2 := by
        have hbr : x * (x + X) / 2 - 2 * y ≤ (2 / 5 : ℝ) * x ^ 2 := by
          nlinarith only [hXx, hy_lo, hxpos]
        have hbr0 : 0 ≤ x - X := by linarith
        have hbr1 : x - X ≤ 1 := by linarith
        by_cases hneg : x * (x + X) / 2 - 2 * y ≤ 0
        · nlinarith only [hbr0, hneg, hxpos]
        · nlinarith only [hbr0, hbr1, hbr, hneg, hxpos]
      nlinarith only [h1, h2, hxpos]
    nlinarith only [hlog_diff, hlog_le, hypos, hmul]
  linarith

private lemma fcont_shift_lower {x y X Y : ℝ}
    (hX5 : 5 ≤ X) (hXx : X ≤ x) (hXx1 : x - 1 ≤ X)
    (hYpos : 0 < Y) (hYy : Y ≤ y) (hYy1 : y - 1 ≤ Y)
    (hYlo : (28 / 100 : ℝ) * X ^ 2 ≤ Y) (hy_hi : y ≤ (31 / 100 : ℝ) * x ^ 2) :
    fcont x y - 3 ≤ fcont X Y := by
  have hxpos : 0 < x := by linarith
  have hXpos : 0 < X := by linarith
  have hypos : 0 < y := by linarith
  -- Step 1: fcont x y <= fcont X y (since 2*y <= 0.62*x^2 <= X*(x+X)/2 for X >= 5)
  have hstep1 : fcont x y ≤ fcont X y := by
    rw [fcont, fcont, Hcont, Hcont]
    have hlog_diff : Real.log (x ^ 2 / y) - Real.log (X ^ 2 / y) = 2 * Real.log (x / X) := by
      rw [← Real.log_div (div_ne_zero (by positivity) (ne_of_gt hypos))
        (div_ne_zero (by positivity) (ne_of_gt hypos))]
      have h1 : (x ^ 2 / y) / (X ^ 2 / y) = (x / X) ^ 2 := by
        field_simp [ne_of_gt hypos, ne_of_gt hXpos]
      rw [h1, Real.log_pow]; ring
    have hlog_le : Real.log (x / X) ≤ x / X - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hxpos hXpos)
    have hmul : 2 * y * (x / X - 1) ≤ (x ^ 2 - X ^ 2) / 2 := by
      have h1 : (2 * y * (x / X - 1) - (x ^ 2 - X ^ 2) / 2) * X =
          (x - X) * (2 * y - X * (x + X) / 2) := by
        field_simp [ne_of_gt hXpos]; ring
      have hX_ratio : (5 / 6 : ℝ) * x ≤ X := by linarith
      have hneg : 2 * y - X * (x + X) / 2 ≤ 0 := by
        nlinarith only [hy_hi, hX_ratio, hxpos, hXpos]
      have hprod : (x - X) * (2 * y - X * (x + X) / 2) ≤ 0 := by
        nlinarith only [hXx, hneg]
      nlinarith only [h1, hprod, hXpos]
    nlinarith only [hlog_diff, hlog_le, hypos, hmul]
  -- Step 2: fcont X y - fcont X Y <= 3
  have hstep2 : fcont X y - fcont X Y ≤ 3 := by
    rw [fcont, fcont, Hcont, Hcont]
    have hdiff : y * (1 + Real.log (X ^ 2 / y)) - Y * (1 + Real.log (X ^ 2 / Y)) =
        (y - Y) * Real.log (X ^ 2 / Y) + (y - Y) - y * Real.log (y / Y) := by
      have h1 : Real.log (X ^ 2 / y) = Real.log (X ^ 2 / Y) - Real.log (y / Y) := by
        rw [← Real.log_div (div_ne_zero (by positivity) (ne_of_gt hYpos))
          (div_ne_zero (ne_of_gt hypos) (ne_of_gt hYpos))]
        congr 1; field_simp [ne_of_gt hYpos, ne_of_gt hypos]
      rw [h1]; ring
    -- Since y >= Y: log(y/Y) >= (y - Y)/y (from log(Y/y) <= Y/y - 1), so (y - Y) - y*log(y/Y) <= 0!
    have hlog_neg : (y - Y) - y * Real.log (y / Y) ≤ 0 := by
      have h1 : Real.log (Y / y) ≤ Y / y - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hYpos hypos)
      have hinv : Real.log (y / Y) = -Real.log (Y / y) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      have hmul : y * (Y / y - 1) = Y - y := by field_simp [ne_of_gt hypos]
      nlinarith only [h1, hypos, hmul]
    -- Also log(X^2 / Y) <= X^2 / Y - 1 <= 100/28 - 1 < 3
    have hlog_ub : Real.log (X ^ 2 / Y) ≤ 3 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (pow_pos hXpos 2) hYpos)
      have h2 : X ^ 2 / Y ≤ 4 := by
        rw [div_le_iff₀ hYpos]; nlinarith only [hYlo, hXpos]
      linarith
    have hlog_nn : 0 ≤ Real.log (X ^ 2 / Y) := by
      apply Real.log_nonneg; rw [one_le_div hYpos]
      have hxX : x ≤ (6 / 5 : ℝ) * X := by linarith
      nlinarith only [hYy, hy_hi, hxX, hX5, hxpos]
    nlinarith only [hdiff, hlog_neg, hlog_ub, hlog_nn, hYy, hYy1]
  linarith

private lemma fcont_scale {q B k : ℝ} (hk : 0 < k) :
    fcont (q / k) (B / k ^ 2) = fcont q B / k ^ 2 := by
  rw [fcont, fcont, Hcont, Hcont]
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hk)
  have harg : (q / k) ^ 2 / (B / k ^ 2) = q ^ 2 / B := by
    field_simp [ne_of_gt hk, hk2]
  rw [harg]
  field_simp [ne_of_gt hk, hk2]

private lemma S_le_Y_of_le_four {X Y : ℕ} (hX : X ≤ 4) : S X Y ≤ Y := by
  have hcard_le : S X Y ≤ X ^ 2 := by
    rw [S]
    calc ((Icc 1 X ×ˢ Icc 1 X).filter _).card ≤ (Icc 1 X ×ˢ Icc 1 X).card := card_filter_le _ _
         _ = X ^ 2 := by rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]; ring
  by_cases hY : 16 ≤ Y
  · calc S X Y ≤ X ^ 2 := hcard_le
         _ ≤ 16 := by nlinarith only [hX]
         _ ≤ Y := hY
  · have hYlt : Y ≤ 15 := by omega
    interval_cases X <;> interval_cases Y <;> decide

/-- Mertens prefix sum `Mert n = ∑_{k=1}^n μ(k)`. -/
def Mert (n : ℕ) : ℤ := ∑ k ∈ Icc 1 n, (ArithmeticFunction.moebius k : ℤ)

private lemma sum_moebius_Icc_eq_mert {a b : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Icc a b, (ArithmeticFunction.moebius k : ℤ) =
      if a ≤ b then Mert b - Mert (a - 1) else 0 := by
  by_cases hab : a ≤ b
  · rw [if_pos hab, Mert, Mert]
    have hsplit : Icc 1 b = Icc 1 (a - 1) ∪ Icc a b := by
      ext k; simp only [mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 (a - 1)) (Icc a b) := by
      rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hsplit, sum_union hdisj]; ring
  · rw [if_neg hab]
    have hemp : Icc a b = ∅ := Icc_eq_empty hab
    rw [hemp, sum_empty]

private lemma sum_moebius_S_const_X (q B X : ℕ) (hX : 1 ≤ X) :
    ∑ k ∈ Icc (q / (X + 1) + 1) (q / X),
      (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ) =
    ∑ p ∈ (Icc 1 X ×ˢ Icc 1 X).filter (fun p => X < p.1 + p.2),
      let lo := q / (X + 1) + 1
      let hi := min (q / X) (Nat.sqrt (B / (p.1 * p.2)))
      if lo ≤ hi then Mert hi - Mert (lo - 1) else 0 := by
  have hconst : ∀ k ∈ Icc (q / (X + 1) + 1) (q / X), q / k = X := by
    intro k hk
    have hk1 : q / (X + 1) + 1 ≤ k := (mem_Icc.mp hk).1
    have hk2 : k ≤ q / X := (mem_Icc.mp hk).2
    have hkpos : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) hk1
    have h1 : k * X ≤ q := by
      calc k * X ≤ (q / X) * X := Nat.mul_le_mul_right X hk2
           _ ≤ q := Nat.div_mul_le_self q X
    have h2 : q < k * (X + 1) := by
      have ha : q < (q / (X + 1) + 1) * (X + 1) := by
        simpa [mul_comm] using Nat.lt_mul_div_succ q (by omega : 0 < X + 1)
      have hb : (q / (X + 1) + 1) * (X + 1) ≤ k * (X + 1) := Nat.mul_le_mul_right (X + 1) hk1
      omega
    have hle : X ≤ q / k := (Nat.le_div_iff_mul_le hkpos).mpr (by rw [mul_comm]; exact h1)
    have hlt : q / k < X + 1 := (Nat.div_lt_iff_lt_mul hkpos).mpr (by rw [mul_comm]; exact h2)
    omega
  let P := (Icc 1 X ×ˢ Icc 1 X).filter (fun p => X < p.1 + p.2)
  have hS_eq : ∀ k ∈ Icc (q / (X + 1) + 1) (q / X),
      (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ) =
      ∑ p ∈ P, if k ≤ Nat.sqrt (B / (p.1 * p.2)) then (ArithmeticFunction.moebius k : ℤ) else 0 := by
    intro k hk
    have hkpos : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) (mem_Icc.mp hk).1
    rw [hconst k hk, S]
    have hflt : (Icc 1 X ×ˢ Icc 1 X).filter (fun p => X < p.1 + p.2 ∧ p.1 * p.2 ≤ B / k ^ 2) =
        P.filter (fun p => k ≤ Nat.sqrt (B / (p.1 * p.2))) := by
      ext p
      simp only [P, mem_filter, mem_product, mem_Icc]
      constructor
      · rintro ⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, hsum, hprod⟩
        refine ⟨⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, hsum⟩, ?_⟩
        have hppos : 0 < p.1 * p.2 := Nat.mul_pos (by omega) (by omega)
        have h1 : p.1 * p.2 * k ^ 2 ≤ B := (Nat.le_div_iff_mul_le (pow_pos hkpos 2)).mp hprod
        have h2 : k * k ≤ B / (p.1 * p.2) := by
          rw [Nat.le_div_iff_mul_le hppos]
          nlinarith only [h1]
        exact Nat.le_sqrt.mpr h2
      · rintro ⟨⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, hsum⟩, hksq⟩
        refine ⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, hsum, ?_⟩
        have hppos : 0 < p.1 * p.2 := Nat.mul_pos (by omega) (by omega)
        have h1 : k * k ≤ B / (p.1 * p.2) := Nat.le_sqrt.mp hksq
        have h2 : k * k * (p.1 * p.2) ≤ B := (Nat.le_div_iff_mul_le hppos).mp h1
        rw [Nat.le_div_iff_mul_le (pow_pos hkpos 2)]
        nlinarith only [h2]
    rw [hflt, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl hS_eq, sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter]
  have hI : (Icc (q / (X + 1) + 1) (q / X)).filter (fun k => k ≤ Nat.sqrt (B / (p.1 * p.2))) =
      Icc (q / (X + 1) + 1) (min (q / X) (Nat.sqrt (B / (p.1 * p.2)))) := by
    ext k; simp only [mem_filter, mem_Icc, le_min_iff]; tauto
  rw [hI, sum_moebius_Icc_eq_mert (Nat.succ_pos _)]

private lemma mertens_tail_X_le_4 {q B Mmax : ℕ}
    (hM : ∀ m ≤ q, |Mert m| ≤ (Mmax : ℤ)) :
    |∑ k ∈ Icc (q / 5 + 1) q, (ArithmeticFunction.moebius k : ℤ) *
      (S (q / k) (B / k ^ 2) : ℤ)| ≤ 40 * (Mmax : ℤ) := by
  have hpart : Icc (q / 5 + 1) q =
      ((Icc (q / 5 + 1) (q / 4) ∪ Icc (q / 4 + 1) (q / 3)) ∪
        Icc (q / 3 + 1) (q / 2)) ∪ Icc (q / 2 + 1) (q / 1) := by
    ext k
    simp only [mem_union, mem_Icc, Nat.div_one]
    have h4 : q / 5 ≤ q / 4 := Nat.div_le_div_left (by omega) (by omega)
    have h3 : q / 4 ≤ q / 3 := Nat.div_le_div_left (by omega) (by omega)
    have h2 : q / 3 ≤ q / 2 := Nat.div_le_div_left (by omega) (by omega)
    have h1 : q / 2 ≤ q := Nat.div_le_self q 2
    omega
  have hd1 : Disjoint (Icc (q / 5 + 1) (q / 4)) (Icc (q / 4 + 1) (q / 3)) := by
    rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
  have hd2 : Disjoint (Icc (q / 5 + 1) (q / 4) ∪ Icc (q / 4 + 1) (q / 3))
      (Icc (q / 3 + 1) (q / 2)) := by
    rw [disjoint_left]; intro k h1 h2; simp only [mem_union, mem_Icc] at h1 h2
    have : q / 4 ≤ q / 3 := Nat.div_le_div_left (by omega) (by omega)
    omega
  have hd3 : Disjoint ((Icc (q / 5 + 1) (q / 4) ∪ Icc (q / 4 + 1) (q / 3)) ∪
      Icc (q / 3 + 1) (q / 2)) (Icc (q / 2 + 1) (q / 1)) := by
    rw [disjoint_left]; intro k h1 h2; simp only [mem_union, mem_Icc] at h1 h2
    have : q / 4 ≤ q / 2 := Nat.div_le_div_left (by omega) (by omega)
    have : q / 3 ≤ q / 2 := Nat.div_le_div_left (by omega) (by omega)
    omega
  have hboundX : ∀ X : ℕ, 1 ≤ X →
      |∑ k ∈ Icc (q / (X + 1) + 1) (q / X), (ArithmeticFunction.moebius k : ℤ) *
        (S (q / k) (B / k ^ 2) : ℤ)| ≤
      (((Icc 1 X ×ˢ Icc 1 X).filter (fun p => X < p.1 + p.2)).card : ℤ) * (2 * (Mmax : ℤ)) := by
    intro X hX
    rw [sum_moebius_S_const_X q B X hX]
    calc |∑ p ∈ (Icc 1 X ×ˢ Icc 1 X).filter (fun p => X < p.1 + p.2), _|
        ≤ ∑ p ∈ (Icc 1 X ×ˢ Icc 1 X).filter (fun p => X < p.1 + p.2),
            |if q / (X + 1) + 1 ≤ min (q / X) (Nat.sqrt (B / (p.1 * p.2)))
              then Mert (min (q / X) (Nat.sqrt (B / (p.1 * p.2)))) - Mert (q / (X + 1))
              else 0| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ (Icc 1 X ×ˢ Icc 1 X).filter (fun p => X < p.1 + p.2), (2 * (Mmax : ℤ)) := by
          apply sum_le_sum
          intro p _
          split_ifs with hle
          · have hhi : min (q / X) (Nat.sqrt (B / (p.1 * p.2))) ≤ q :=
              le_trans (min_le_left _ _) (Nat.div_le_self q X)
            have hlo : q / (X + 1) ≤ q := Nat.div_le_self q (X + 1)
            have ha := hM _ hhi
            have hb := hM _ hlo
            have htri := abs_sub (Mert (min (q / X) (Nat.sqrt (B / (p.1 * p.2))))) (Mert (q / (X + 1)))
            linarith
          · simp
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [hpart, sum_union hd3, sum_union hd2, sum_union hd1]
  have hb4 := hboundX 4 (by omega)
  have hb3 := hboundX 3 (by omega)
  have hb2 := hboundX 2 (by omega)
  have hb1 := hboundX 1 (by omega)
  have hc4 : ((Icc 1 4 ×ˢ Icc 1 4).filter (fun p => 4 < p.1 + p.2)).card = 10 := by decide
  have hc3 : ((Icc 1 3 ×ˢ Icc 1 3).filter (fun p => 3 < p.1 + p.2)).card = 6 := by decide
  have hc2 : ((Icc 1 2 ×ˢ Icc 1 2).filter (fun p => 2 < p.1 + p.2)).card = 3 := by decide
  have hc1 : ((Icc 1 1 ×ˢ Icc 1 1).filter (fun p => 1 < p.1 + p.2)).card = 1 := by decide
  rw [hc4] at hb4; rw [hc3] at hb3; rw [hc2] at hb2; rw [hc1] at hb1
  have ht1 := abs_add_le
    ((∑ k ∈ Icc (q / 5 + 1) (q / 4), (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ)) +
     (∑ k ∈ Icc (q / 4 + 1) (q / 3), (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ)) +
     (∑ k ∈ Icc (q / 3 + 1) (q / 2), (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ)))
    (∑ k ∈ Icc (q / 2 + 1) (q / 1), (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ))
  have ht2 := abs_add_le
    ((∑ k ∈ Icc (q / 5 + 1) (q / 4), (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ)) +
     (∑ k ∈ Icc (q / 4 + 1) (q / 3), (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ)))
    (∑ k ∈ Icc (q / 3 + 1) (q / 2), (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ))
  have ht3 := abs_add_le
    (∑ k ∈ Icc (q / 5 + 1) (q / 4), (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ))
    (∑ k ∈ Icc (q / 4 + 1) (q / 3), (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ))
  push_cast at hb4 hb3 hb2 hb1
  linarith

private lemma log_100000_div_30403_le :
    Real.log ((100000 : ℝ) / 30403) ≤ 119065 / 100000 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have hsum := Real.sum_le_exp_of_nonneg (x := (119065 / 100000 : ℝ)) (by norm_num) 9
  have hnum : (100000 : ℝ) / 30403 ≤ ∑ i ∈ range 9, (119065 / 100000 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial]
    norm_num
  linarith

private lemma fcont_le_upper_ratio {q B : ℕ} (hq : 1 ≤ q)
    (hB_lo : 30395 * q ^ 2 ≤ 100000 * B) (hB_hi : 100000 * B ≤ 30403 * q ^ 2) :
    fcont (q : ℝ) (B : ℝ) ≤ (54608 / 100000 : ℝ) * (B : ℝ) ∧
    0 ≤ fcont (q : ℝ) (B : ℝ) := by
  have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hBlo : (30395 / 100000 : ℝ) * (q : ℝ) ^ 2 ≤ (B : ℝ) := by
    have : (30395 : ℝ) * (q : ℝ) ^ 2 ≤ 100000 * (B : ℝ) := by exact_mod_cast hB_lo
    linarith
  have hBhi : (B : ℝ) ≤ (30403 / 100000 : ℝ) * (q : ℝ) ^ 2 := by
    have : 100000 * (B : ℝ) ≤ (30403 : ℝ) * (q : ℝ) ^ 2 := by exact_mod_cast hB_hi
    linarith
  have hBpos : (0 : ℝ) < (B : ℝ) := by nlinarith only [hBlo, hqr]
  have hq2pos : (0 : ℝ) < (q : ℝ) ^ 2 := by nlinarith only [hqr]
  have hdiv_ge : (100000 : ℝ) / 30403 ≤ (q : ℝ) ^ 2 / (B : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hBpos]; linarith only [hBhi]
  have hdiv_le : (q : ℝ) ^ 2 / (B : ℝ) ≤ (100000 : ℝ) / 30395 := by
    rw [div_le_div_iff₀ hBpos (by positivity)]; linarith only [hBlo]
  -- log(q^2/B) = log(100000/30403) + log((q^2/B)/(100000/30403))
  have hlog_ub : Real.log ((q : ℝ) ^ 2 / (B : ℝ)) ≤ 119065 / 100000 +
      ((q : ℝ) ^ 2 / (B : ℝ) - 100000 / 30403) / (100000 / 30403) := by
    have hsplit : Real.log ((q : ℝ) ^ 2 / (B : ℝ)) =
        Real.log ((100000 : ℝ) / 30403) +
        Real.log (((q : ℝ) ^ 2 / (B : ℝ)) / ((100000 : ℝ) / 30403)) := by
      rw [← Real.log_mul (by positivity) (div_ne_zero (div_ne_zero (ne_of_gt hq2pos) (ne_of_gt hBpos)) (by positivity))]
      congr 1; field_simp
    have h2 := Real.log_le_sub_one_of_pos (div_pos (div_pos hq2pos hBpos) (by positivity : (0 : ℝ) < 100000 / 30403))
    have h3 : ((q : ℝ) ^ 2 / (B : ℝ)) / ((100000 : ℝ) / 30403) - 1 =
        ((q : ℝ) ^ 2 / (B : ℝ) - 100000 / 30403) / (100000 / 30403) := by field_simp
    linarith [hsplit, log_100000_div_30403_le, h2, h3]
  -- Actually: g(u) = 1 + log(u) - u/2 is DECREASING on [2, inf) because log(u/u0) <= (u - u0)/u0 < (u - u0)/2!
  -- Here u = q^2/B >= u0 = 100000/30403 > 3.289 > 2, so 1 + log(u) - u/2 <= 1 + log(u0) - u0/2!
  have hmain : (B : ℝ) * (1 + Real.log ((q : ℝ) ^ 2 / (B : ℝ))) - (q : ℝ) ^ 2 / 2 ≤
      (B : ℝ) * (1 + 119065 / 100000 - (100000 : ℝ) / (2 * 30403)) := by
    have hu : 1 + Real.log ((q : ℝ) ^ 2 / (B : ℝ)) - ((q : ℝ) ^ 2 / (B : ℝ)) / 2 ≤
        1 + 119065 / 100000 - (100000 : ℝ) / (2 * 30403) := by
      linarith only [hlog_ub, hdiv_ge]
    have hmul := mul_le_mul_of_nonneg_left hu (le_of_lt hBpos)
    have hlhs : (B : ℝ) * (1 + Real.log ((q : ℝ) ^ 2 / (B : ℝ)) - ((q : ℝ) ^ 2 / (B : ℝ)) / 2) =
        (B : ℝ) * (1 + Real.log ((q : ℝ) ^ 2 / (B : ℝ))) - (q : ℝ) ^ 2 / 2 := by
      field_simp [ne_of_gt hBpos]
    linarith only [hmul, hlhs]
  constructor
  · rw [fcont, Hcont]
    have hnum : (1 : ℝ) + 119065 / 100000 - (100000 : ℝ) / (2 * 30403) ≤ 54608 / 100000 := by
      norm_num
    nlinarith only [hmain, hnum, hBpos]
  · rw [fcont, Hcont]
    have hlog_lb : (1 : ℝ) ≤ Real.log ((q : ℝ) ^ 2 / (B : ℝ)) := by
      rw [Real.le_log_iff_exp_le (div_pos hq2pos hBpos)]
      have he : Real.exp 1 ≤ 3 := by
        have := Real.exp_one_lt_d9
        linarith
      linarith only [he, hdiv_ge]
    nlinarith only [hlog_lb, hBlo, hBpos]

private lemma moebius_cases (k : ℕ) :
    (ArithmeticFunction.moebius k : ℤ) = 0 ∨
    (ArithmeticFunction.moebius k : ℤ) = 1 ∨
    (ArithmeticFunction.moebius k : ℤ) = -1 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    rcases Nat.even_or_odd (ArithmeticFunction.cardFactors k) with ⟨m, hm⟩ | ⟨m, hm⟩
    · right; left; rw [hm, ← two_mul, pow_mul]; norm_num
    · right; right; rw [hm, pow_add, pow_mul]; norm_num
  · left
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf

private lemma regime1_analytic {q : ℕ} (hq_lo : 10000 ≤ q) (hq_hi : q < 20000)
    (hT_lo : 30395 * q ^ 2 ≤ 100000 * T q) (hT_hi : 100000 * T q ≤ 30403 * q ^ 2)
    (hM_bd : ∀ m ≤ q, |Mert m| ≤ 51)
    (hM1000 : ∑ k ∈ Icc 1 1000, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2 ≤ 60797 / 100000)
    (hPos2_200 : ∑ k ∈ Icc 2 200, (if (ArithmeticFunction.moebius k : ℤ) = 1 then (1 : ℝ) / k else 0) ≤ 112 / 100)
    (hPos201_1000 : ∑ k ∈ Icc 201 1000, (if (ArithmeticFunction.moebius k : ℤ) = 1 then (1 : ℝ) / k else 0) ≤ 51 / 100)
    (hNeg2_200 : ∑ k ∈ Icc 2 200, (if (ArithmeticFunction.moebius k : ℤ) = -1 then (1 : ℝ) / k else 0) ≤ 215 / 100)
    (hNeg201_1000 : ∑ k ∈ Icc 201 1000, (if (ArithmeticFunction.moebius k : ℤ) = -1 then (1 : ℝ) / k else 0) ≤ 48 / 100)
    (hCntPos1000 : ((Icc 1 1000).filter (fun k => (ArithmeticFunction.moebius k : ℤ) = 1)).card ≤ 305)
    (hCntNeg1000 : ((Icc 1 1000).filter (fun k => (ArithmeticFunction.moebius k : ℤ) = -1)).card ≤ 303)
    (hTail2 : ∑ k ∈ Icc 1001 3999, (if (ArithmeticFunction.moebius k : ℤ) = 1 then (1 : ℝ) / (k : ℝ) ^ 2 else 0) ≤ 23 / 100000)
    (hTail1 : ∑ k ∈ Icc 1001 3999, (if (ArithmeticFunction.moebius k : ℤ) = 1 then (1 : ℝ) / k else 0) ≤ 42 / 100)
    (hCntPosTail : ((Icc 1001 3999).filter (fun k => (ArithmeticFunction.moebius k : ℤ) = 1)).card ≤ 907) :
    3 * L q ≤ T q := by
  set B := T q
  have hqr : (10000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo
  have hBr_lo : (30395 / 100000 : ℝ) * (q : ℝ) ^ 2 ≤ (B : ℝ) := by
    have : (30395 : ℝ) * (q : ℝ) ^ 2 ≤ 100000 * (B : ℝ) := by exact_mod_cast hT_lo
    linarith
  have hBr_hi : (B : ℝ) ≤ (30403 / 100000 : ℝ) * (q : ℝ) ^ 2 := by
    have : 100000 * (B : ℝ) ≤ (30403 : ℝ) * (q : ℝ) ^ 2 := by exact_mod_cast hT_hi
    linarith
  have hfc := fcont_le_upper_ratio (by omega : 1 ≤ q) hT_lo hT_hi
  -- Split L q = sum_{k=1}^{1000} + sum_{k=1001}^{q/5} + sum_{k=q/5+1}^{q}
  have hL_real : (L q : ℝ) =
      ∑ k ∈ Icc 1 q, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (S (q / k) (B / k ^ 2) : ℝ) := by
    have hZ := L_eq_mobius_sum q
    exact_mod_cast hZ
  have hsplit1 : Icc 1 q = (Icc 1 1000 ∪ Icc 1001 (q / 5)) ∪ Icc (q / 5 + 1) q := by
    ext k; simp only [mem_union, mem_Icc]; omega
  have hd12 : Disjoint (Icc 1 1000) (Icc 1001 (q / 5)) := by
    rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
  have hd12_3 : Disjoint (Icc 1 1000 ∪ Icc 1001 (q / 5)) (Icc (q / 5 + 1) q) := by
    rw [disjoint_left]; intro k h1 h2; simp only [mem_union, mem_Icc] at h1 h2; omega
  -- Helper: bounds on X = q / k and Y = B / k^2 for any k in [1, q / 5]
  have hXY_props : ∀ k : ℕ, 1 ≤ k → k ≤ q / 5 →
      5 ≤ q / k ∧ 25 * (q / k) ^ 2 ≤ 100 * (B / k ^ 2) ∧ 100 * (B / k ^ 2) ≤ 45 * (q / k) ^ 2 ∧
      ((q : ℝ) / k - 1 ≤ (q / k : ℕ) ∧ ((q / k : ℕ) : ℝ) ≤ (q : ℝ) / k) ∧
      ((B : ℝ) / (k : ℝ) ^ 2 - 1 ≤ (B / k ^ 2 : ℕ) ∧ ((B / k ^ 2 : ℕ) : ℝ) ≤ (B : ℝ) / (k : ℝ) ^ 2) ∧
      (30395 / 100000 : ℝ) * ((q : ℝ) / k) ^ 2 ≤ (B : ℝ) / (k : ℝ) ^ 2 ∧
      (B : ℝ) / (k : ℝ) ^ 2 ≤ (30403 / 100000 : ℝ) * ((q : ℝ) / k) ^ 2 ∧
      (B : ℝ) / (k : ℝ) ^ 2 ≤ ((q / k : ℕ) : ℝ) ^ 2 := by
    intro k hk1 hk2
    have hkpos : 0 < k := by omega
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hX5 : 5 ≤ q / k := by
      rw [Nat.le_div_iff_mul_le hkpos]
      have h1 : k * 5 ≤ (q / 5) * 5 := Nat.mul_le_mul_right 5 hk2
      have h2 : (q / 5) * 5 ≤ q := Nat.div_mul_le_self q 5
      omega
    have hXr5 : (5 : ℝ) ≤ ((q / k : ℕ) : ℝ) := by exact_mod_cast hX5
    have hX_le : ((q / k : ℕ) : ℝ) ≤ (q : ℝ) / k := by
      rw [le_div_iff₀ (by linarith)]
      exact_mod_cast Nat.div_mul_le_self q k
    have hX_ge : (q : ℝ) / k - 1 ≤ ((q / k : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
      have h1 : q < (q / k + 1) * k := by simpa [mul_comm] using Nat.lt_mul_div_succ q hkpos
      have h1r : (q : ℝ) < (((q / k : ℕ) : ℝ) + 1) * (k : ℝ) := by exact_mod_cast h1
      linarith
    have hY_le : ((B / k ^ 2 : ℕ) : ℝ) ≤ (B : ℝ) / (k : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self B (k ^ 2)
    have hY_ge : (B : ℝ) / (k : ℝ) ^ 2 - 1 ≤ ((B / k ^ 2 : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      have h1 : B < (B / k ^ 2 + 1) * k ^ 2 := by
        simpa [mul_comm] using Nat.lt_mul_div_succ B (pow_pos hkpos 2)
      have h1r : (B : ℝ) < (((B / k ^ 2 : ℕ) : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast h1
      linarith
    have hq_div_le : (q : ℝ) / k ≤ (6 / 5 : ℝ) * ((q / k : ℕ) : ℝ) := by linarith only [hX_ge, hXr5]
    have hBk_lo : (30395 / 100000 : ℝ) * ((q : ℝ) / k) ^ 2 ≤ (B : ℝ) / (k : ℝ) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have : (30395 / 100000 : ℝ) * ((q : ℝ) ^ 2 / (k : ℝ) ^ 2) * (k : ℝ) ^ 2 =
          (30395 / 100000 : ℝ) * (q : ℝ) ^ 2 := by field_simp [ne_of_gt (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)]
      linarith only [hBr_lo, this]
    have hBk_hi : (B : ℝ) / (k : ℝ) ^ 2 ≤ (30403 / 100000 : ℝ) * ((q : ℝ) / k) ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have : (30403 / 100000 : ℝ) * ((q : ℝ) ^ 2 / (k : ℝ) ^ 2) * (k : ℝ) ^ 2 =
          (30403 / 100000 : ℝ) * (q : ℝ) ^ 2 := by field_simp [ne_of_gt (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)]
      linarith only [hBr_hi, this]
    have hY25 : 25 * (q / k) ^ 2 ≤ 100 * (B / k ^ 2) := by
      have h1 : (25 / 100 : ℝ) * ((q / k : ℕ) : ℝ) ^ 2 ≤ ((B / k ^ 2 : ℕ) : ℝ) := by
        nlinarith only [hBk_lo, hX_le, hY_ge, hXr5]
      have h2 : (25 : ℝ) * ((q / k : ℕ) : ℝ) ^ 2 ≤ 100 * ((B / k ^ 2 : ℕ) : ℝ) := by linarith only [h1]
      exact_mod_cast h2
    have hqk_nn : (0 : ℝ) ≤ (q : ℝ) / k := by positivity
    have hY45 : 100 * (B / k ^ 2) ≤ 45 * (q / k) ^ 2 := by
      have h1 : (B : ℝ) / (k : ℝ) ^ 2 ≤ (45 / 100 : ℝ) * ((q / k : ℕ) : ℝ) ^ 2 := by
        nlinarith only [hBk_hi, hq_div_le, hXr5, hqk_nn]
      have h2 : (100 : ℝ) * ((B / k ^ 2 : ℕ) : ℝ) ≤ (45 : ℝ) * ((q / k : ℕ) : ℝ) ^ 2 := by
        linarith only [hY_le, h1]
      exact_mod_cast h2
    have hBk_le_X2 : (B : ℝ) / (k : ℝ) ^ 2 ≤ ((q / k : ℕ) : ℝ) ^ 2 := by
      nlinarith only [hBk_hi, hq_div_le, hXr5, hqk_nn]
    exact ⟨hX5, hY25, hY45, ⟨hX_ge, hX_le⟩, ⟨hY_ge, hY_le⟩, hBk_lo, hBk_hi, hBk_le_X2⟩
  -- Part 1: k = 1..1000
  have hPart1 : ∑ k ∈ Icc 1 1000, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (S (q / k) (B / k ^ 2) : ℝ) ≤
      (60797 / 100000 : ℝ) * fcont (q : ℝ) (B : ℝ) +
      ((6 / 100 : ℝ) + (47 / 100 : ℝ) * (112 / 100 : ℝ) + (51 / 100 : ℝ) * (51 / 100 : ℝ) +
       (49 / 100 : ℝ) * (215 / 100 : ℝ) + (53 / 100 : ℝ) * (48 / 100 : ℝ)) * (q : ℝ) +
      (5 / 2 : ℝ) * 305 + 12 * 303 := by
    have hterm : ∀ k ∈ Icc 1 1000,
        ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (S (q / k) (B / k ^ 2) : ℝ) ≤
        ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2 * fcont (q : ℝ) (B : ℝ) +
        (if k = 1 then (6 / 100 : ℝ) * (q : ℝ) else
         if (ArithmeticFunction.moebius k : ℤ) = 1 then
           (if k ≤ 200 then (47 / 100 : ℝ) else (51 / 100 : ℝ)) * ((q : ℝ) / k)
         else if (ArithmeticFunction.moebius k : ℤ) = -1 then
           (if k ≤ 200 then (49 / 100 : ℝ) else (53 / 100 : ℝ)) * ((q : ℝ) / k)
         else 0) +
        (if (ArithmeticFunction.moebius k : ℤ) = 1 then (5 / 2 : ℝ)
         else if (ArithmeticFunction.moebius k : ℤ) = -1 then (12 : ℝ) else 0) := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hk1000 : k ≤ 1000 := (mem_Icc.mp hk).2
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hP := hXY_props k hk1 (by omega)
      rcases hP with ⟨hX5, hY25, hY45, ⟨hXge, hXle⟩, ⟨hYge, hYle⟩, hBk_lo, hBk_hi, hBk_X2⟩
      have hX10 : 10 ≤ q / k := by
        rw [Nat.le_div_iff_mul_le (by omega)]; omega
      have hXr10 : (10 : ℝ) ≤ ((q / k : ℕ) : ℝ) := by exact_mod_cast hX10
      have hYpos : (0 : ℝ) < ((B / k ^ 2 : ℕ) : ℝ) := by
        have : (25 : ℝ) * ((q / k : ℕ) : ℝ) ^ 2 ≤ 100 * ((B / k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hY25
        nlinarith only [this, hXr10]
      have hscale : fcont ((q : ℝ) / k) ((B : ℝ) / (k : ℝ) ^ 2) =
          fcont (q : ℝ) (B : ℝ) / (k : ℝ) ^ 2 := fcont_scale hkpos
      rcases moebius_cases k with hmu0 | hmu1 | hmu_1
      · simp [hmu0]
        split_ifs <;> positivity
      · -- mu(k) = 1
        rw [hmu1]; simp only [Int.cast_one, one_mul, one_div]
        have hSup := S_le_fcont_gen hX5 hY25 hY45
        by_cases hk_eq1 : k = 1
        · subst hk_eq1
          simp only [Nat.div_one, one_pow, Nat.cast_one, inv_one, one_mul, ↓reduceIte] at hSup ⊢
          have hsB : Real.sqrt (B : ℝ) ≤ (56 / 100 : ℝ) * (q : ℝ) := by
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith only [hBr_hi, hqr]
          linarith only [hSup, hsB]
        · simp only [hk_eq1, ↓reduceIte]
          have hqk_nn : (0 : ℝ) ≤ (q : ℝ) / k := by positivity
          have hsh := fcont_shift_upper (by linarith only [hXr10]) hXle hXge hYpos hYle
            (by nlinarith only [hBk_lo]) hBk_X2
          rw [hscale] at hsh
          have h1 : ((k : ℝ) ^ 2)⁻¹ * fcont (q : ℝ) (B : ℝ) =
              fcont (q : ℝ) (B : ℝ) / (k : ℝ) ^ 2 := by ring
          by_cases hk200 : k ≤ 200
          · simp only [hk200, ↓reduceIte]
            have hX50 : 50 ≤ q / k := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
            have hXr50 : (50 : ℝ) ≤ ((q / k : ℕ) : ℝ) := by exact_mod_cast hX50
            have hqx : (q : ℝ) / k ≤ (51 / 50 : ℝ) * ((q / k : ℕ) : ℝ) := by linarith only [hXge, hXr50]
            have hsY : Real.sqrt ((B / k ^ 2 : ℕ) : ℝ) ≤ (57 / 100 : ℝ) * ((q / k : ℕ) : ℝ) := by
              rw [Real.sqrt_le_left (by positivity)]
              nlinarith only [hYle, hBk_hi, hqx, hXr50, hqk_nn]
            linarith only [hSup, hsh, hsY, hXle, h1]
          · simp only [hk200, ↓reduceIte]
            have hqx : (q : ℝ) / k ≤ (11 / 10 : ℝ) * ((q / k : ℕ) : ℝ) := by linarith only [hXge, hXr10]
            have hsY : Real.sqrt ((B / k ^ 2 : ℕ) : ℝ) ≤ (61 / 100 : ℝ) * ((q / k : ℕ) : ℝ) := by
              rw [Real.sqrt_le_left (by positivity)]
              nlinarith only [hYle, hBk_hi, hqx, hXr10, hqk_nn]
            linarith only [hSup, hsh, hsY, hXle, h1]
      · -- mu(k) = -1 (so k >= 2!)
        have hk_ne1 : k ≠ 1 := by
          rintro rfl; simp at hmu_1
        rw [hmu_1]
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, hk_ne1, ↓reduceIte,
          (by norm_num : (-1 : ℤ) ≠ 1)]
        have hqk_nn : (0 : ℝ) ≤ (q : ℝ) / k := by positivity
        have hSlo := fcont_le_S_gen hX5 hY25 hY45
        have hY28 : (28 / 100 : ℝ) * ((q / k : ℕ) : ℝ) ^ 2 ≤ ((B / k ^ 2 : ℕ) : ℝ) := by
          nlinarith only [hBk_lo, hXle, hYge, hXr10]
        have hsh := fcont_shift_lower (by linarith only [hXr10]) hXle hXge hYpos hYle hYge hY28
          (by nlinarith only [hBk_hi])
        rw [hscale] at hsh
        have hY29 : (29 / 100 : ℝ) * ((q / k : ℕ) : ℝ) ≤ ((B / k ^ 2 : ℕ) : ℝ) / ((q / k : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by linarith only [hXr10])]
          nlinarith only [hBk_lo, hXle, hYge, hXr10]
        have h1 : (-1 : ℝ) / (k : ℝ) ^ 2 * fcont (q : ℝ) (B : ℝ) =
            -(fcont (q : ℝ) (B : ℝ) / (k : ℝ) ^ 2) := by ring
        by_cases hk200 : k ≤ 200
        · simp only [hk200, ↓reduceIte]
          have hX50 : 50 ≤ q / k := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
          have hXr50 : (50 : ℝ) ≤ ((q / k : ℕ) : ℝ) := by exact_mod_cast hX50
          have hqx : (q : ℝ) / k ≤ (51 / 50 : ℝ) * ((q / k : ℕ) : ℝ) := by linarith only [hXge, hXr50]
          have hsY : Real.sqrt ((B / k ^ 2 : ℕ) : ℝ) ≤ (57 / 100 : ℝ) * ((q / k : ℕ) : ℝ) := by
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith only [hYle, hBk_hi, hqx, hXr50, hqk_nn]
          linarith only [hSlo, hsh, hsY, hY29, hXle, h1]
        · simp only [hk200, ↓reduceIte]
          have hqx : (q : ℝ) / k ≤ (11 / 10 : ℝ) * ((q / k : ℕ) : ℝ) := by linarith only [hXge, hXr10]
          have hsY : Real.sqrt ((B / k ^ 2 : ℕ) : ℝ) ≤ (61 / 100 : ℝ) * ((q / k : ℕ) : ℝ) := by
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith only [hYle, hBk_hi, hqx, hXr10, hqk_nn]
          linarith only [hSlo, hsh, hsY, hY29, hXle, h1]
    have hsum := sum_le_sum hterm
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul] at hsum
    have hmain_le : (∑ k ∈ Icc 1 1000, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2) *
        fcont (q : ℝ) (B : ℝ) ≤ (60797 / 100000 : ℝ) * fcont (q : ℝ) (B : ℝ) :=
      mul_le_mul_of_nonneg_right hM1000 hfc.2
    -- Bound linear sum over 1..1000
    have hlin_le : ∑ k ∈ Icc 1 1000,
        (if k = 1 then (6 / 100 : ℝ) * (q : ℝ) else
         if (ArithmeticFunction.moebius k : ℤ) = 1 then
           (if k ≤ 200 then (47 / 100 : ℝ) else (51 / 100 : ℝ)) * ((q : ℝ) / k)
         else if (ArithmeticFunction.moebius k : ℤ) = -1 then
           (if k ≤ 200 then (49 / 100 : ℝ) else (53 / 100 : ℝ)) * ((q : ℝ) / k)
         else 0) ≤
        ((6 / 100 : ℝ) + (47 / 100 : ℝ) * (112 / 100 : ℝ) + (51 / 100 : ℝ) * (51 / 100 : ℝ) +
         (49 / 100 : ℝ) * (215 / 100 : ℝ) + (53 / 100 : ℝ) * (48 / 100 : ℝ)) * (q : ℝ) := by
      have hs1 : Icc 1 1000 = insert 1 (Icc 2 200 ∪ Icc 201 1000) := by
        ext k; simp only [mem_insert, mem_union, mem_Icc]; omega
      have h1not : 1 ∉ Icc 2 200 ∪ Icc 201 1000 := by simp
      have hd_2 : Disjoint (Icc 2 200) (Icc 201 1000) := by
        rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
      rw [hs1, sum_insert h1not, sum_union hd_2]
      simp only [↓reduceIte]
      have hA : ∑ k ∈ Icc 2 200,
          (if k = 1 then (6 / 100 : ℝ) * (q : ℝ) else
           if (ArithmeticFunction.moebius k : ℤ) = 1 then
             (if k ≤ 200 then (47 / 100 : ℝ) else (51 / 100 : ℝ)) * ((q : ℝ) / k)
           else if (ArithmeticFunction.moebius k : ℤ) = -1 then
             (if k ≤ 200 then (49 / 100 : ℝ) else (53 / 100 : ℝ)) * ((q : ℝ) / k)
           else 0) =
          (47 / 100 : ℝ) * (q : ℝ) * (∑ k ∈ Icc 2 200, if (ArithmeticFunction.moebius k : ℤ) = 1 then (1 : ℝ) / k else 0) +
          (49 / 100 : ℝ) * (q : ℝ) * (∑ k ∈ Icc 2 200, if (ArithmeticFunction.moebius k : ℤ) = -1 then (1 : ℝ) / k else 0) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro k hk
        have hk1 : k ≠ 1 := by have := (mem_Icc.mp hk).1; omega
        have hk2 : k ≤ 200 := (mem_Icc.mp hk).2
        simp only [hk1, hk2, ↓reduceIte]
        rcases moebius_cases k with h | h | h <;> simp [h] <;> ring
      have hB : ∑ k ∈ Icc 201 1000,
          (if k = 1 then (6 / 100 : ℝ) * (q : ℝ) else
           if (ArithmeticFunction.moebius k : ℤ) = 1 then
             (if k ≤ 200 then (47 / 100 : ℝ) else (51 / 100 : ℝ)) * ((q : ℝ) / k)
           else if (ArithmeticFunction.moebius k : ℤ) = -1 then
             (if k ≤ 200 then (49 / 100 : ℝ) else (53 / 100 : ℝ)) * ((q : ℝ) / k)
           else 0) =
          (51 / 100 : ℝ) * (q : ℝ) * (∑ k ∈ Icc 201 1000, if (ArithmeticFunction.moebius k : ℤ) = 1 then (1 : ℝ) / k else 0) +
          (53 / 100 : ℝ) * (q : ℝ) * (∑ k ∈ Icc 201 1000, if (ArithmeticFunction.moebius k : ℤ) = -1 then (1 : ℝ) / k else 0) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro k hk
        have hk1 : k ≠ 1 := by have := (mem_Icc.mp hk).1; omega
        have hk2 : ¬ (k ≤ 200) := by have := (mem_Icc.mp hk).1; omega
        simp only [hk1, hk2, ↓reduceIte]
        rcases moebius_cases k with h | h | h <;> simp [h] <;> ring
      rw [hA, hB]
      nlinarith only [hPos2_200, hPos201_1000, hNeg2_200, hNeg201_1000, hqr]
    -- Bound constant sum over 1..1000
    have hconst_le : ∑ k ∈ Icc 1 1000,
        (if (ArithmeticFunction.moebius k : ℤ) = 1 then (5 / 2 : ℝ)
         else if (ArithmeticFunction.moebius k : ℤ) = -1 then (12 : ℝ) else 0) ≤
        (5 / 2 : ℝ) * 305 + 12 * 303 := by
      have hEq : ∑ k ∈ Icc 1 1000,
          (if (ArithmeticFunction.moebius k : ℤ) = 1 then (5 / 2 : ℝ)
           else if (ArithmeticFunction.moebius k : ℤ) = -1 then (12 : ℝ) else 0) =
          (5 / 2 : ℝ) * (((Icc 1 1000).filter (fun k => (ArithmeticFunction.moebius k : ℤ) = 1)).card : ℝ) +
          12 * (((Icc 1 1000).filter (fun k => (ArithmeticFunction.moebius k : ℤ) = -1)).card : ℝ) := by
        rw [← sum_boole, ← sum_boole, mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro k _
        rcases moebius_cases k with h | h | h <;> simp [h]
      rw [hEq]
      have hp : (((Icc 1 1000).filter (fun k => (ArithmeticFunction.moebius k : ℤ) = 1)).card : ℝ) ≤ 305 := by
        exact_mod_cast hCntPos1000
      have hn : (((Icc 1 1000).filter (fun k => (ArithmeticFunction.moebius k : ℤ) = -1)).card : ℝ) ≤ 303 := by
        exact_mod_cast hCntNeg1000
      linarith only [hp, hn]
    linarith only [hsum, hmain_le, hlin_le, hconst_le]
  -- Part 2: k = 1001 .. q / 5 (subset of 1001..3999!)
  have hPart2 : ∑ k ∈ Icc 1001 (q / 5), ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (S (q / k) (B / k ^ 2) : ℝ) ≤
      (23 / 100000 : ℝ) * fcont (q : ℝ) (B : ℝ) + (58 / 100 : ℝ) * (42 / 100 : ℝ) * (q : ℝ) + (5 / 2 : ℝ) * 907 := by
    have hsub : Icc 1001 (q / 5) ⊆ Icc 1001 3999 := by
      intro k hk; simp only [mem_Icc] at hk ⊢; omega
    have hterm : ∀ k ∈ Icc 1001 (q / 5),
        ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (S (q / k) (B / k ^ 2) : ℝ) ≤
        if (ArithmeticFunction.moebius k : ℤ) = 1 then
          fcont (q : ℝ) (B : ℝ) / (k : ℝ) ^ 2 + (58 / 100 : ℝ) * ((q : ℝ) / k) + 5 / 2
        else 0 := by
      intro k hk
      have hk1 : 1 ≤ k := by have := (mem_Icc.mp hk).1; omega
      have hk2 : k ≤ q / 5 := (mem_Icc.mp hk).2
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      rcases moebius_cases k with hmu0 | hmu1 | hmu_1
      · simp [hmu0]
      · rw [hmu1]; simp only [Int.cast_one, one_mul, ↓reduceIte]
        have hP := hXY_props k hk1 hk2
        rcases hP with ⟨hX5, hY25, hY45, ⟨hXge, hXle⟩, ⟨hYge, hYle⟩, hBk_lo, _, hBk_X2⟩
        have hXr5 : (5 : ℝ) ≤ ((q / k : ℕ) : ℝ) := by exact_mod_cast hX5
        have hYpos : (0 : ℝ) < ((B / k ^ 2 : ℕ) : ℝ) := by
          have : (25 : ℝ) * ((q / k : ℕ) : ℝ) ^ 2 ≤ 100 * ((B / k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hY25
          nlinarith only [this, hXr5]
        have hSup := S_le_fcont_gen hX5 hY25 hY45
        have hsh := fcont_shift_upper (by linarith only [hXr5]) hXle hXge hYpos hYle
          (by nlinarith only [hBk_lo]) hBk_X2
        rw [fcont_scale hkpos] at hsh
        have hsY : Real.sqrt ((B / k ^ 2 : ℕ) : ℝ) ≤ (68 / 100 : ℝ) * ((q / k : ℕ) : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]
          have : (100 : ℝ) * ((B / k ^ 2 : ℕ) : ℝ) ≤ 45 * ((q / k : ℕ) : ℝ) ^ 2 := by exact_mod_cast hY45
          nlinarith only [this, hXr5]
        linarith only [hSup, hsh, hsY, hXle]
      · rw [hmu_1]; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul,
          (by norm_num : (-1 : ℤ) ≠ 1), ↓reduceIte]
        have : (0 : ℝ) ≤ (S (q / k) (B / k ^ 2) : ℝ) := Nat.cast_nonneg _
        linarith
    have hsum1 := sum_le_sum hterm
    have hnonneg : ∀ k ∈ Icc 1001 3999, (0 : ℝ) ≤
        if (ArithmeticFunction.moebius k : ℤ) = 1 then
          fcont (q : ℝ) (B : ℝ) / (k : ℝ) ^ 2 + (58 / 100 : ℝ) * ((q : ℝ) / k) + 5 / 2
        else 0 := by
      intro k _
      split_ifs
      · have h1 : (0 : ℝ) ≤ fcont (q : ℝ) (B : ℝ) / (k : ℝ) ^ 2 := div_nonneg hfc.2 (sq_nonneg _)
        have h2 : (0 : ℝ) ≤ (q : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith only [h1, h2]
      · exact le_refl 0
    have hsum2 : ∑ k ∈ Icc 1001 (q / 5), (if (ArithmeticFunction.moebius k : ℤ) = 1 then
          fcont (q : ℝ) (B : ℝ) / (k : ℝ) ^ 2 + (58 / 100 : ℝ) * ((q : ℝ) / k) + 5 / 2 else 0) ≤
        ∑ k ∈ Icc 1001 3999, (if (ArithmeticFunction.moebius k : ℤ) = 1 then
          fcont (q : ℝ) (B : ℝ) / (k : ℝ) ^ 2 + (58 / 100 : ℝ) * ((q : ℝ) / k) + 5 / 2 else 0) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnonneg k hk)
    have hsum3 : ∑ k ∈ Icc 1001 3999, (if (ArithmeticFunction.moebius k : ℤ) = 1 then
          fcont (q : ℝ) (B : ℝ) / (k : ℝ) ^ 2 + (58 / 100 : ℝ) * ((q : ℝ) / k) + 5 / 2 else 0) =
        fcont (q : ℝ) (B : ℝ) * (∑ k ∈ Icc 1001 3999, if (ArithmeticFunction.moebius k : ℤ) = 1 then (1 : ℝ) / (k : ℝ) ^ 2 else 0) +
        (58 / 100 : ℝ) * (q : ℝ) * (∑ k ∈ Icc 1001 3999, if (ArithmeticFunction.moebius k : ℤ) = 1 then (1 : ℝ) / k else 0) +
        (5 / 2 : ℝ) * (((Icc 1001 3999).filter (fun k => (ArithmeticFunction.moebius k : ℤ) = 1)).card : ℝ) := by
      rw [← sum_boole, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      split_ifs <;> ring
    have hcnt : (((Icc 1001 3999).filter (fun k => (ArithmeticFunction.moebius k : ℤ) = 1)).card : ℝ) ≤ 907 := by
      exact_mod_cast hCntPosTail
    nlinarith only [hsum1, hsum2, hsum3, hTail2, hTail1, hcnt, hfc.2, hqr]
  -- Part 3: k = q/5 + 1 .. q via Mertens tail <= 40 * 51 = 2040
  have hPart3 : ∑ k ∈ Icc (q / 5 + 1) q, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (S (q / k) (B / k ^ 2) : ℝ) ≤ 2040 := by
    have hZ := mertens_tail_X_le_4 (B := B) hM_bd
    have hZ' : ∑ k ∈ Icc (q / 5 + 1) q, (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ) ≤ 2040 := by
      have hle := le_of_abs_le hZ
      norm_num at hle
      exact hle
    have hcast : ((∑ k ∈ Icc (q / 5 + 1) q, (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ) : ℤ) : ℝ) ≤ (2040 : ℝ) := by
      exact_mod_cast hZ'
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hcast
  -- Combine all 3 parts and conclude 3 * L q <= B!
  have hL_ub : (L q : ℝ) ≤ (60820 / 100000 : ℝ) * fcont (q : ℝ) (B : ℝ) +
      (245 / 100 : ℝ) * (q : ℝ) + 8750 := by
    rw [hL_real, hsplit1, sum_union hd12_3, sum_union hd12]
    linarith only [hPart1, hPart2, hPart3, hqr]
  have h3L_le : 3 * (L q : ℝ) ≤ (B : ℝ) := by
    have hfc_B : fcont (q : ℝ) (B : ℝ) ≤ (54608 / 100000 : ℝ) * (B : ℝ) := hfc.1
    have hq2_a : 10000 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqr]
    have hq2_b : (100000000 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqr]
    linarith only [hL_ub, hfc_B, hBr_lo, hq2_a, hq2_b]
  exact_mod_cast h3L_le

-- === Section 3: Exact totient, Mobius, Mertens trees and Regime 1 closure ===

private inductive T8 where
  | Z : T8
  | V (v : ℕ) : T8
  | B (c0 c1 c2 c3 c4 c5 c6 c7 : T8) : T8

private def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139]

private def findSPFList (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => if Nat.blt p i && i % p == 0 then p else findSPFList i ps

private def findSPF (i : ℕ) : ℕ := findSPFList i smallPrimes

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by decide +kernel

private lemma findSPF_spec (i : ℕ) :
    findSPF i = 0 ∨ (Nat.Prime (findSPF i) ∧ findSPF i < i ∧ findSPF i ∣ i) := by
  have hgen : ∀ ps, (∀ p ∈ ps, Nat.Prime p) →
      findSPFList i ps = 0 ∨ (Nat.Prime (findSPFList i ps) ∧ findSPFList i ps < i ∧ findSPFList i ps ∣ i) := by
    intro ps hps
    induction ps with
    | nil => left; rfl
    | cons p rest ih =>
      unfold findSPFList
      by_cases h : (Nat.blt p i && i % p == 0) = true
      · rw [if_pos h]
        simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
        exact Or.inr ⟨hps p List.mem_cons_self, h.1, Nat.dvd_of_mod_eq_zero h.2⟩
      · rw [if_neg h]; exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
  exact hgen smallPrimes smallPrimes_prime

section Trees
open T8

private def pmC0 : T8 := (B (B (B (V 0xd0002400240008000500018000a0000) (V 0x10800640064001000150004400300010) (V 0x2d000a40062002000250006000840020) (V 0x3d0008800e400300024000c400a00020) (V 0x30801240124003000308010400a20040) (V 0x5d0016400c000500055000c801440040) (V 0x508012001a4006000408014001500040) (V 0x48001e401e400400075001c401220060)) (B (V 0x8d001880162008000850014801820080) (V 0x9d0018801e2009000500024402440060) (V 0x70802a40202006000a50028401b00080) (V 0x90802e401e200b000908018002c400a0) (V 0xcd00208032400a00078002a003040080) (V 0x90802880364009000d500344018400c0) (V 0xc0803a4024000e000b080248038400c0) (V 0xfd00240032000f000a0803c403700080)) (B (V 0x9000424036200a001050030802a20100) (V 0xf08046402e200c00115002c804440100) (V 0x12d0028004a4012000a800484038200c0) (V 0xd0804e404e400c000f0803c803000120) (V 0x14d005240284014001450036004220100) (V 0xf0003880564015000d80040804e000c0) (V 0xf08048805a400c001650058403a20140) (V 0x17d00488036001700140803c804820160)) (B (V 0x18d003c00624015000c10060406040100) (V 0x108006640502010001508064404220140) (V 0x150806a4046201a001a50030405a20180) (V 0x1bd00488060201400120806c405a20120) (V 0xf1005880724012001c50070403c00180) (V 0x1dd0060804e201d0017080480074401c0) (V 0x1b080508054001e00144006e007840100) (V 0x101007e406e2012001f500640052201e0)) (B (V 0x20d008240540018001b08054808040200) (V 0x21d00480086402100160806c806820140) (V 0x168008a408a4016001900088404840200) (V 0x1e080788048402300235005c808c40180) (V 0x1d0805400924024001808070808800180) (V 0x1908096407e2014002108094405a00240) (V 0x26d00788066201e002650060007820240) (V 0x2308068809e402700120009c409c40180)) (B (V 0x1b080a24078001b002408084806a20200) (V 0x21080a6406c0029002950050408a20280) (V 0x24c006c00962020001c0809c00a840180) (V 0x1b0007800ae401c002b500ac4058402a0) (V 0x2cd00b24060402c00230807480b040280) (V 0x2dd007880902024001b800b440ab00180) (V 0x19000a080ba401e0027080908078002c0) (V 0x2fd00be407e2024002f5006c00a8202e0)) (B (V 0x2c0806040c24030001f800c0407840200) (V 0x1b100c640c6401e0027080c44082202a0) (V 0x2d080a8806c0032002d0808480c840280) (V 0x290808400ae20330022080a080cc40200) (V 0x22800d240d240180034500b4808a20300) (V 0x35d00a880784035002d0808c80a000340) (V 0x36d009080c62036001c100b480d840240) (V 0x25080de40b020240037500c0807e00280)) (B (V 0x24100e24096203800320807800e040300) (V 0x39d007840e6402c0024000e440e440240) (V 0x27080b880c62024003a500e8407840380) (V 0x3bd00ee409c0030002d0009c80d2203a0) (V 0x3cd00a200c020370021100f040d820200) (V 0x1e000d880e02028003d500a800a2203c0) (V 0x3ed00fa40a62032003e500a480d2203c0) (V 0x360808040fe403f0027000dc80c820240))) (B (B (V 0x2b080d880e6202a00330810040a200400) (V 0x3c08106407800410041500a8010440300) (V 0x35080b080f02036002b800d080fd00280) (V 0x2d0810e410e402400348010c40b220420) (V 0x3f080c800b4004400445009040d820400) (V 0x3f080b40116404500241011440ea202c0) (V 0x288011a40e0202e00465011840a040300) (V 0x37000f080be203c004750090411c40460)) (B (V 0x41080c080f62038003008110012040300) (V 0x31080e8810e202a004950124409000480) (V 0x4ad010880c6204a0030100b4012840480) (V 0x4bd00c880dc004b0031800fc812c40280) (V 0x2810132413240300045080f080a840480) (V 0x420813640c6003c004d500cc8134403c0) (V 0x4ed00900120204e002d1013840fa00300) (V 0x348011880fc0034003f0813c40d2204e0)) (B (V 0x50d012080a840420050500d4814040400) (V 0x41080d881464051002d100f0012220360) (V 0x301014a414a402800525011480d800500) (V 0x4b0810880de2053004d080d800d840520) (V 0x48080e08152404e002d00150415040300) (V 0x39081260110203600555012c80e220400) (V 0x450815a40b400560056500b0413820540) (V 0x51080d8015e403c003a0815c414020380)) (B (V 0x3a801188162403a004b0816040b840500) (V 0x59d016640ee2059003c100c0414a20580) (V 0x5ad00dc0118005a003c08156013220300) (V 0x2a0016e416e403c00540812080f300480) (V 0x5cd013880d84048005c500f0014a20580) (V 0x5dd00c8013e2050003d801744128203c0) (V 0x371017a417a4036004b0815080fa205c0) (V 0x570817e40c0005f0051080fc817c40480)) (B (V 0x4b000fc018240600040080f0418040400) (V 0x3f00160815e2030005a0818440d840600) (V 0x540813881062062006250104813820540) (V 0x5c080d8418e406300341018c4168203c0) (V 0x430816881084042005a08190410800500) (V 0x5108168810e20540065500d8019440640) (V 0x66d0110819a4050003600198417a20400) (V 0x4508148819e404200675015c80c800660)) (B (V 0x68d01a2410e005a005308114815000600) (V 0x5280114013800690046081a4419600300) (V 0x360016881aa4046006308140011a20680) (V 0x6bd01ae40f04054006b500f041ac406a0) (V 0x63080e04186205a0044001b0415820480) (V 0x49081b641b64048004b0018c8120006c0) (V 0x6ed01ba40e84060006e500fc01b840500) (V 0x5908128819e206f004380160817a20480)) (B (V 0x3f1019081a0203c0069081c0410840600) (V 0x71d0120412c007100715012c816820700) (V 0x72d012001862072003c101c8419a20480) (V 0x4c801ce4168003c0069081cc413220580) (V 0x50101d241362074005e800f041d040700) (V 0x6e0813881d6405c004e0818c81d440480) (V 0x4f0816801b0204e0076501a480d800740) (V 0x66081de41184077005f0813801dc40600)) (B (V 0x78d010841802078004f801b081d100400) (V 0x3c001e6419e20510079501808120406e0) (V 0x7ad01ea41440054006e0814481e840780) (V 0x7bd00f001ce206c0045101c0818820500) (V 0x51001f241f240520063081a4814a20780) (V 0x75081f64108407d00740814c816840640) (V 0x541013801fa406e00540819081f840480) (V 0x4b101b081fe4040007f501fc4150007e0))) (B (B (V 0x80d019881260080007508144019000800) (V 0x81d015881e0206c0042001cc820440540) (V 0x570820a41684054006f08208415a20600) (V 0x69081e0814400830083500f0020c40820) (V 0x84d015c021240680058081fa01c220500) (V 0x48001a8821640580078081e08118406c0) (V 0x7b081a40166208600690016481f820840) (V 0x87d01688168408700558021c41fa20480)) (B (V 0x4810222422240480088501b0814a00800) (V 0x89d01f8816e2064007508168022440880) (V 0x7d08120422a408a005a001d4818040580) (V 0x5d081f8822e405a006f0822c4138408a0) (V 0x7380232412c008c008c50140420a20600) (V 0x710814401fe208d0054101c08234405c0) (V 0x5e8023a41e62048008408238417a208c0) (V 0x8fd01b8017e207800870817c81c820780)) (B (V 0x870818082102088003c08240424040600) (V 0x610820881d020600091501ec817a00700) (V 0x730024a4160409200925012001f220900) (V 0x7500188824e407400618021c821220540) (V 0x63081804230205a009450250413840900) (V 0x87082564144008400770818c825440940) (V 0x8c0818c01e0207e006408258425840500) (V 0x510025e425e40640081081b8016840960)) (B (V 0x98d022881684078008f08150426040900) (V 0x99d01404266409900660826441a400600) (V 0x571026a426a4066006c10268419800780) (V 0x93082108148409b008c0818c024020780) (V 0x7d081684216209c0067801f4027040600) (V 0x690827642402048009d5024081a2209c0) (V 0x96081f8819e009e0087081a481b8409c0) (V 0x9fd01a4027e408c0050001f8025220680)) (B (V 0x5a002824200206a00a050280416840800) (V 0x6c1028641ae209000a150150428440840) (V 0xa2d0168428a4078006c082448288406c0) (V 0x631020881e0406c00a35028c415000a20) (V 0xa4d029241b6208a0083081b0025820a00) (V 0xa5d0180420800a5005e80294429440500) (V 0x58102688276206c0097401b041ba20a40) (V 0x9c0825881bc00840099081bc823a20a60)) (B (V 0x9008168027620a80070082a0421820600) (V 0x7080240827e20700087082a44190409c0) (V 0xaad02aa4120209600a1081c482a840800) (V 0x7d001c882ae4093007208220829a006c0) (V 0x73082b242b2405800930827081b000a80) (V 0x9f0822881ce20ad00a208168022820ac0) (V 0xaed01d0827620ae005a00280825220700) (V 0x63102888230206c00a5082bc41d220780)) (B (V 0x8d0825881d400b000a40817042c040a00) (V 0xb1d01d4024c008c0069102c4428820740) (V 0x75001e042ca406000b250294816800b00) (V 0xb3d02ce41de20b30078101dc82cc40b20) (V 0xb4d01e0822000ab006c10264828a20600) (V 0x60102d642d6406e00b550230018c00b40) (V 0x87102a081e6209000b6501e602b220900) (V 0xb7d015002a020b70079802dc424820780)) (B (V 0x70102e24276207800910029481ea20b00) (V 0xb9d02e64168009c00b9501b042e440900) (V 0x84101ec02ea40ba00691025082e840780) (V 0x7c802ee42be206400bb5027c81f220a00) (V 0xbcd025881f620a800aa081f481f840b80) (V 0x9d801b842d020bd0064102f442c0206c0) (V 0x7f082888258007e00be502f841d400900) (V 0x99082b881b040bf00bf5018002b220be0))) (B (B (V 0xc0d020082d6207800798030042d820800) (V 0x73102580306407e009010304419840c00) (V 0xc2d02d0820400c2009b081b0430840c00) (V 0xc3d01f8027020b00082082bc829a20600) (V 0x5a003124294008200c450270820a20a80) (V 0xc5d02a081e0409c00c55020c82e220c40) (V 0xbd081a042a620c6007e802d0827820780) (V 0x78102e0831e406c008c1031c420a00c60)) (B (V 0xc8d02d081a840c800ab08210032040a00) (V 0x9010218832640b4008580210432440840) (V 0x870832a432a406c00ca5032841a400c80) (V 0xae08288821c00b400cb5021c825800a80) (V 0xb9081b0033240cc006c102f4830220800) (V 0x87003364228408800c308334422220a00) (V 0xa50833a41f840ae00bd08190030020cc0) (V 0xcfd022882ee20a400751033c433c40840)) (B (V 0x8b082988342408a00d0502a001b000c00) (V 0xc60834641f840d100a50021c02ca20b40) (V 0xb40823082a020d200780032c033400600) (V 0x7010294034e408a00c608270023220d20) (V 0xc30831881e600a000d450234835040d00) (V 0xcb081b0035640b4008e083544258408c0) (V 0x8e8035a43202078009300358423a20d40) (V 0xc30835e41b800d700d7501e0435c40a80)) (B (V 0xad08220036240d80090082b0828840900) (V 0x7b103188366407000cf0830c824000b40) (V 0xcc08258020840c600da5024002b820d80) (V 0xdbd024882ee20db006c0036c436c40900) (V 0x871037242c0207e00d208370424a20a00) (V 0xaf00376424c00dd00a5101d0434820c00) (V 0xded021c033020b00094082f4837840900) (V 0x94802c8837e409400df5033c818020de0)) (B (V 0xc008348825620e000b308210432a20c00) (V 0xcf081f842ac00c8009608340838440780) (V 0x6e0038a42f4009600e2502d0825200e00) (V 0xe3d038e425e209000d408258035a20e20) (V 0xe4d01e0436620e4007e0033482d000900) (V 0x9908396433e209000b70830c822840e40) (V 0xe6d034881e000e600d808264831220b00) (V 0x9c10264036020e7009a082d0038700780)) (B (V 0x94802f403a2407800c3003a0426a20e00) (V 0xe9d0280421040e900e95026c82e820e80) (V 0xead027083aa40c6007d003a843a840900) (V 0x901037082a0409c00c9083ac421c00b80) (V 0xbd083b2427620d200e1081b003b040e80) (V 0xd70827883b640b4009d80360832a209c0) (V 0x7e002f88386209c00ee503b841f840c00) (V 0xe108330827600ef00bf0823043bc40ee0)) (B (V 0xe60827c025800d800a0083a2038020800) (V 0x7e003c643c6408400f150300828220f00) (V 0xe7083ca428620c000cf08240437820dc0) (V 0xf3d01e003ce40f300911033c830820a20) (V 0xa308370839620a200b0103d0421c00f00) (V 0xd2083d6420840f500e10828803a820a80) (V 0xc30022843da40e000a200310837a20a00) (V 0xa5083de434e207800f75039c829220d80)) (B (V 0xe108318824000d200f850294831820f00) (V 0xf9d028803e640f9006c083e443e440a40) (V 0xa6803a0832020a600fa502d0426840c80) (V 0xb4103a8825840fb00fb50210434800fa0) (V 0xcc002a083c620c800a8083f043f040900) (V 0xa9082a043f6409c00fd503f4421c00dc0) (V 0xfed03fa424040fe00b4102a003ba20fc0) (V 0xf208258433020d800a9803fc43a820800))) (B (B (V 0x88103a8840240a200db0832002aa21000) (V 0x101d040642ac00cc00f50824c037001000) (V 0xf308210040a40e6009c1040842b840a80) (V 0x870040e43de20ac00cd003c082b220d80) (V 0x104d0378822841040104502b4841040c00) (V 0xd1082b88318410500a0102d0441440a80) (V 0xaf0841a43b6207801065041842b801040) (V 0x107d0348828840f000dc80288034821060)) (B (V 0xf3082c083f020fd008a00384842040a00) (V 0xb108426432000ae00f008424425840d00) (V 0xb4103c082be00f0010a50230442840d80) (V 0x10bd0240042e40d400a51042c442c40b00) (V 0xb280348039620b200fc083f081e021080) (V 0xfc083d882ce20d200d7082cc8434410c0) (V 0xf5082ac0360210e0099103f4843840900) (V 0x8c0043e441020b400f9082d042d0010e0)) (B (V 0x1050844242d620d801105029403a221000) (V 0xea0824043de211100b640444431840900) (V 0xb7083a883f600b400db0844842a041100) (V 0x113d044e41f800fc0113502dc841a20c80) (V 0xdd082d0045240ea00a510300443900b00) (V 0xa2003e88456409000ed0845442e221140) (V 0x1080837882e62116010408270437001140) (V 0x117d02e8845e40fc00941045c434840b40)) (B (V 0x9f10462438020a001185041482e200c00) (V 0xc81039c02ee2119011950258040821180) (V 0x10e082a0436040e000bb80468443820b80) (V 0xbd08388846e40a2011b503fc8258411a0) (V 0x111084208294011c00b4002f4847041180) (V 0x11dd02f40390211d00be083cc847440900) (V 0x9000438847a40be011108390828840f00) (V 0xf18047e42b840dc00f7802fc847c40f00)) (B (V 0x120d01e08482412000c008480439820c00) (V 0xc10843883de20c000e708420830001100) (V 0x10b0848a425800f60113082f4041a20e00) (V 0xe908308848e410400a2003a0844020c00) (V 0xaf10492449240900124503e482d041200) (V 0x125d039802f401250125502c0431841240) (V 0xfc0830c049a410e009c10424843820a80) (V 0xc4803a8034840c401140849c431220e80)) (B (V 0xe1004a242a04128012850270446221200) (V 0x129d031884a640c000b41046084a440b40) (V 0xc7083b884aa40c600e1104a8427001280) (V 0x12bd043882e0412b00ef0828804ac41080) (V 0x11f083208360412c00c6004b0440500a00) (V 0x8408460846e20c6012d503c082d040fc0) (V 0x12ed0408832400dc0122082d044b8412c0) (V 0xf010288040e212f00ca084bc43c000c80)) (B (V 0xca8047884c240a800f3084c0432a21200) (V 0x131d04c6428841140105082d044c440f00) (V 0xf5083308456213200bd10348049220c00) (V 0xcd084ce448e20a00133504cc428801320) (V 0x1080836043362134013450330038040f00) (V 0x129082b844d641350096004d444d440cc0) (V 0xcf08460834840c6011d08480833a20f00) (V 0xf908498833c0108012b08290449221360)) (B (V 0x138d033c04b020fa00a8004e0446a20c00) (V 0xca803e8848020b401290842c829841380) (V 0x11d084ea4346212000fb08344843221380) (V 0x1008034883e8013b00cb0048084ec40900) (V 0x9c0043884a020d2013c50370434801380) (V 0x13dd04b0829400fc013d5033c04c2213c0) (V 0x13ed028004fa40fc00d3804a483f820d00) (V 0xd5084fe44fe40d200d8104fc431841180))) (B (B (V 0x12c08502428801400122082d0449821000) (V 0xff002d004ce214100d608400844a20d40) (V 0xb40050a44d020a8014250508435a21080) (V 0x143d0360435e214301290835c839841200) (V 0x134083608444012200ac10510451040d80) (V 0xc310516441020b4013208514433000f00) (V 0x1050851a431841460117082a0051841440) (V 0x13b08318451e410400d8003c0451c40d80)) (B (V 0xdb0841884a620d8013b084b0825801400) (V 0xfc10526436c014900f01036c852441140) (V 0x14ad02f403f4014a00dc0852844da20a00) (V 0xae0052e446e20c0012c084100372214a0) (V 0x14cd04ba037620d8014c50374853041480) (V 0x14dd02c044e0213400bd104ec83c040d80) (V 0xcf104c8853a40de010900474832a014c0) (V 0x14fd04e082c8412c014f50378047a21080)) (B (V 0xd2003808542415000c600430854040c00) (V 0xd010480851020b40151504ec834841500) (V 0x152d043882f40152015250320443821380) (V 0x153d03840438412000b4104fc854c40e00) (V 0xe100508843800e2012308550438a21000) (V 0x11108556438e21550155502408554412c0) (V 0x13b08390855a411000cd10534042040d80) (V 0xc3103e8055e40e4014a0855c42d001260)) (B (V 0x14a084988396213800fc10360056041500) (V 0x159d039883a8415900e58056444e220b00) (V 0xb400510853620b4014408450834841580) (V 0x12e804f88396011401290839c856c415a0) (V 0x15cd02d00572414000e8084a4845820e00) (V 0xe880576457640e800fc104ec82f4015c0) (V 0x12c085288280215e015e503a4857840f00) (V 0x119083184540214400ea08460856200d80)) (B (V 0xeb08520843840b801605058043a801400) (V 0x14d084688370412c0140083a8046001600) (V 0x14c08348458a416200a200510858840e80) (V 0xd81058e447020ea01635049803b221180) (V 0x11d0859243b4014a0164502d0043841600) (V 0x132083a8059640f000ee08594459440c00) (V 0xd2003c0454620ee01590859842f841640) (V 0x167d059e433041670113003bc84e001660)) (B (V 0x168d03604480213200e880514856a20c00) (V 0xc0105a6451e20f001308044003ba01560) (V 0x16ad05aa43c62118014d0831805a841680) (V 0x15e0830045ae416b00d8005ac43d840dc0) (V 0xcf105b245b240f301041056483ca21200) (V 0x16dd043842d00150015f083cc856a21200) (V 0x125083cc04e6216e00f408490857820f00) (V 0xf3005be456020a8016f505408370416e0)) (B (V 0x1530848803d6214a013b083d4843841600) (V 0x14f0838045c6417100c4104ec85c440f00) (V 0xe7105ca44a020d80172505c8433c01200) (V 0xf0005ce43de21730173502d005cc41380) (V 0x15f083484546212800f7805d0455820f00) (V 0xf90842044ec00f60165085d4431841740) (V 0x176d05da43cc013e012b083e485a021400) (V 0x168083e404b0217700b40857c85dc40c80)) (B (V 0xc600550859620fa0178503f043a041700) (V 0x179d05e643a8412c0179503ec850a21500) (V 0x144083204570217a00fc08580844c00d80) (V 0xfd084ec05ee40dc012f085a083f0017a0) (V 0x159085f242a0217c0164083a805f041200) (V 0x114103f885be214400fc004b005f440fc0) (V 0xff085fa45fa40c001291056483fa217c0) (V 0x171084c88384015c017f5036044c8217e0))) (B (B (V 0x180d03cc05a0218000c8005b0852221000) (V 0xdc8060644d021000181505ac83a840f00) (V 0x1350848044062182015e08330460841800) (V 0x17308398452e212c01020860c45b220fc0) (V 0xf0104d8861240d8016508610431801800) (V 0x185d0616440e2168010810408058221840) (V 0x1790841084e2015e010380534861840c00) (V 0xb40861e45a020fc0177084e0837841600)) (B (V 0x1500862244140138017a08414862041500) (V 0x176082d005ee2189010608528048041040) (V 0xf30062a44b04106013b085c4841a21880) (V 0x18bd062e43484150018b503c045e821380) (V 0x13b003f405d6216800e1104f0863040f00) (V 0x109085e8863640d001540054c8420018c0) (V 0x18ed04604426218e018e5041403f0018c0) (V 0x156083c045ee217000d20063c45fa20d80)) (B (V 0x10b085588500210801905064043c041400) (V 0x1410864643600168015f00350464441900) (V 0x16d0842c064a410800fc10648464841080) (V 0x10c80480464e410c01590864c434801680) (V 0x1860865243d84194014308348061821900) (V 0x17c084388488419500fd10654456a20d80) (V 0xb40865a465a410e0196504b0040201500) (V 0x17708570843e2144019750438065c41680)) (B (V 0x198d03604576217a00f780604851821000) (V 0x111085c8862020d8014500664444221980) (V 0x183086188360019a015a80444860021400) (V 0x149084380630219b011208450452841100) (V 0x112805e8867240c8019c5060083a841980) (V 0x13b10528844e219d019d503f04528215c0) (V 0x19ed03a84636219e00c008678467841080) (V 0x1150867e44380114019f505dc843801480)) (B (V 0x1341068243e8415001a050360068041800) (V 0x1a1d04588600214c00ea00684464a21140) (V 0x117085280620210e01a250594837841680) (V 0x1a3d0630845c01a3012c103f0459a21a20) (V 0x144103c005402196010510668069040c00) (V 0xe1005a08696411801a550540846221a40) (V 0x18c08630839c013801950846485fa21a40) (V 0x1a7d0380469e414a011a0869c454821140)) (B (V 0xff106a24666211a0120106a043f001a00) (V 0x1a9d06188388418c019a083cc064221400) (V 0x1550847086aa41aa011b804b045b221180) (V 0xf310658860e20d80189086ac442041680) (V 0x19e08498046e01ac019708474855001a80) (V 0x1950847405be21ad00e41064086b440f00) (V 0x11e806ba44e040f00186086b8443841500) (V 0x15908618847e21af01501037006bc41ae0)) (B (V 0x1b0d048086c2415801200851046c041200) (V 0x1081056886c6411001b1506c442d001b00) (V 0x16f8067884384186015900480067221680) (V 0x18b083d84500418c011b806cc46af00e00) (V 0xe8106d245d6212001b450570848a21b00) (V 0x1a408660848c012c01b5504104648218c0) (V 0x1b6d0360060401b600f9106d8457821200) (V 0x108006de46de41240144105dc849221b60)) (B (V 0x1b8d0690839801b801950849485e221400) (V 0x12c1043846e641b901091058086e440fc0) (V 0x1270852846ea40e801ba50690849201800) (V 0x1ad0857803a801bb01bb50498058821ba0) (V 0x1bcd04a086f2417a00ea006f045a041200) (V 0x118106f64528410e017d0866084a221600) (V 0x12c006fa44a4019e01be5030086ba21bc0) (V 0x1bfd04a406fe4164012a086fc45e801280))) (B (B (V 0xf30059886c0210801a40865483b841800) (V 0x1b308600843841a40167084ac870441c00) (V 0x1c2d04b084c841a0012c08708467820f00) (V 0xf010678870e40fc01ad0855804b001900) (V 0x1c4d0712446041680159104a4071041c00) (V 0x1c5d037006ae21c5010e005e80578012c0) (V 0x12f086a0871a412c016b086b4840841c40) (V 0x1860871e43cc01c701c7504bc867221200)) (B (V 0x150103f00690219a0130085a006e021200) (V 0x10e00726461e20f001c9506cc847841c80) (V 0x1cad05b884c6218601b00845045b821c80) (V 0x1a7084c8872e41cb00d20067c872c41200) (V 0x133086c08528413201b90862484c801600) (V 0x1710873644ce21a401cd503c005a041cc0) (V 0x17b804d0873a416801320070e073840f00) (V 0x135084e0473e413201a4086c0836021ce0)) (B (V 0x1d0d0618041401d00173084d4870221c00) (V 0x1d1d04a405c8017a012010744472600f00) (V 0xf60074a474a41360168105d0846041d00) (V 0x1b90874e4498414001d350420470821d20) (V 0x19c803e806f621d401380875044f841200) (V 0x10b107564660013801770875444da018c0) (V 0x1d6d064883e841d601c708438075841700) (V 0x1770048045be01b8013980540475c41380)) (B (V 0x1201070886f620d801d85076044ea21d00) (V 0x1bc085e884ec01d90195084ec85e821a40) (V 0x1c7084ec076a41b000dc08654876841380) (V 0x136806b885f0213c01db5076c443841680) (V 0x1441077244b041dc01cb083f046d821800) (V 0x1ddd03f00776417c01291070c86c221380) (V 0x13f085f88666211801ce0877843c001dc0) (V 0x1b30870884fe2198015c104ec077c41de0)) (B (V 0x1e0d0500860021d1010e00700872221000) (V 0x100107308786413e01e1504b0050221b00) (V 0x1e2d078a4438018001c40850485e841e00) (V 0x199803f0075021e301420878c460821080) (V 0x14280678879241200177006f0850a21b80) (V 0x1ad00738836021e501b80850c879441800) (V 0x168104884720219e014408610879841440) (V 0x1450879e475e20f001a10879c451001e60)) (B (V 0x1e8d0580451621e801e850438057841e00) (V 0x1e9d051887a641b800fc0072c85e841440) (V 0xf0087088618014401ea50750851a21500) (V 0x1890869084a401eb01eb5041047ac41ea0) (V 0x1ecd051006962188012c106f4876221400) (V 0x1488061806fe211401ed507b4441841c00) (V 0x1dd087ba452621ce015010524877a21b00) (V 0x1efd052885a041ef014a0869c874020f00)) (B (V 0x104007c24770214a01ab80630846e01e00) (V 0x1aa08708852e218c01d908480078021a40) (V 0x1cb0836087ca41f2014b807c8463821480) (V 0x13b107ce46ae21440170107cc44ba01f20) (V 0x1f4d07d24420016801f4504d047d041900) (V 0x1681053407d641d0011d106408762214c0) (V 0x14d007da47da410801f65069004c841f40) (V 0x1e3085a044e041d401f7504b0452801f60)) (B (V 0x1b008540872621f8010c107e0479821200) (V 0x13b106600650215001d10878c854001900) (V 0x195087ea448041fa01fa5043807e841b80) (V 0x1dc08548879e2150012c007ec47ec41380) (V 0x13f105a04750215001ae80774843841f80) (V 0x1fdd07f6454601fd01950048047f441fc0) (V 0x1ef0854c05e841fe015408750861841000) (V 0xd80079087fe412c01ff50660850841b00))))
private def pmC1 : T8 := (B (B (B (V 0x1d1086d885562190020050554878022000) (V 0x201d044046de21d4014d00804466821440) (V 0x157087a887a62126019b086e0055802000) (V 0x203d080e43e80203019510558076821980) (V 0x19d084e048124204014400570481041500) (V 0x1590879887d02108020550814449841cc0) (V 0x1bc08668056401e001a410564867821b00) (V 0x207d0438081e42070114107bc881c41580)) (B (V 0x15a808224540015a01ef08820451041800) (V 0x19f0082644f841bc01f808450476222080) (V 0x1fa0850047e02168012910828482841500) (V 0x13b1068887ee215c01fb086304438020a0) (V 0x1b0108324576220c01a308570070222080) (V 0x1c2085788658020d015d8076c883440f00) (V 0x118106e407762144020e506908528420c0) (V 0x1fe0883e44a401a4020f50510483c41e00)) (B (V 0x210d0450084241c2016008840461801400) (V 0x15f0079887ce2160014a007e0852041fa0) (V 0x1fe08780846842120212504b0484841a00) (V 0x18c10588884e4213014410640071a215c0) (V 0x126008524852411802145085044ec01b00) (V 0x215d05a0458e21e001f40857c06a821e00) (V 0x1e50852846784216010e00858485841600) (V 0x1650885e46b0212002175085c459221a80)) (B (V 0x1ad087e0857c01f801cb083c0886042100) (V 0x1ef0859406e041a401660872c886441640) (V 0x166806b888162166020a0886843c022180) (V 0x1ce087e0859e21ec01af0859c87f221a40) (V 0x21cd04c846b801fa014510870481821200) (V 0x110007a8873e2156020d086c08510021c0) (V 0x20d087c885a62168021e505a00878421c0) (V 0x20108460087e421f012900820861841680)) (B (V 0x16b088824882414a018c1074485aa22000) (V 0x1ef08828848002210221505ac873801b00) (V 0x177005b2088a4222015910630480021200) (V 0x16c8075087e02120020d087bc85b222220) (V 0x224d06d88438222402120854046d822200) (V 0x215085b8889641d40124107ec082a21680) (V 0x1501089a46e0216e01b01083485b201900) (V 0x1b90889e45be222701f4083f0089c41f80)) (B (V 0x228d052848a24180016f80872076221600) (V 0x13b106e8885e2168020a088a4448801d40) (V 0x210087688540022a01bb085c4870842280) (V 0x22bd051005e841f40172088ac48ac41200) (V 0x10e0082088702138022c506e005ca22280) (V 0x22dd084085ce21bc01b9005cc88b4422c0) (V 0x20c084a04870222e017408690467841680) (V 0x175088be47bc017401bd008bc44ec01f80)) (B (V 0x1e0088c24420220a0230505c408c041800) (V 0x1a4104f848c6423101758070088a301400) (V 0x15f108ca4786212c01fe0881085da22300) (V 0x2070864045d601ce0233505dc868042320) (V 0x234d05dc08d2423400fc0887088d041700) (V 0x17880870870801500235506c0455041c00) (V 0x1c5088da45e621fe021b084b0479222340) (V 0x1b3105e8885e21c40160108dc482821440)) (B (V 0x168105a008e2417a0238508e044b002300) (V 0x2280888884ec021001c708528088822380) (V 0x23ad05f0866841e6015f008e848e841200) (V 0x12c008ee4860217a01e90872085f2223a0) (V 0x23cd088885f401c8021c08510488221e00) (V 0x23dd04800840221c0159108f44618417c0) (V 0x144007bc08fa417e01cb088f845fa21e00) (V 0x21c0878c04c8423f023f5057048b221b80))) (B (B (V 0x1a41060087b62240016c10730882a21800) (V 0x16b10906490640f0022b0890445b202400) (V 0x20d087388606221001ef08600070802200) (V 0x243d0608890e421c0132007bc88c021800) (V 0x183088988740217a024450834848021c00) (V 0x17a00858856402450245504b0091441ec0) (V 0x246d051008d621d0018408880891841800) (V 0x183007488738418402190891c44d842080)) (B (V 0x248d0922461621f20190005a0492042400) (V 0x2370857847502249014d1092448ca21200) (V 0x1381092a48040160024a50630461802480) (V 0x24bd092e461e21cc0237085e80708424a0) (V 0x1f8084e048a02212018780870875821500) (V 0x14a007e088f0218601b8109344622221c0) (V 0x237088a08438024e024e50624893841d00) (V 0x1d908624093e41d4017110690493c41880)) (B (V 0x168009424866213801fb088c4862a22400) (V 0x251d0708062e2251023f0854046c042500) (V 0x252d05a049062230013c1094847e001680) (V 0x1531094e4770218c021c0894c45ee01800) (V 0x1db0070845e842540225084e008ca22500) (V 0x255d063887fe21dc01878095448c0218c0) (V 0x18f08778895a4144025650958446022100) (V 0x257d095e45a0021c0198105c0495c42560)) (B (V 0x1ef106300744025801900880a096041400) (V 0x13e008f8896641900234086c0455842580) (V 0x1d41096a464621e00249085a0496841f80) (V 0x25bd0420888e22300192088dc8780018c0) (V 0x193089108816216801e308970464202580) (V 0x2490897644802204024508648092a21b80) (V 0x1e5086508906225e013b0078008b821900) (V 0x19508780497e4144024c0881c8652225e0)) (B (V 0x260d079886540260024908654867842400) (V 0x1e0106540986423c012c0098448a221500) (V 0x1950082887a02168024008988465a21e00) (V 0x1b81098e45704263025208510498c42280) (V 0x264d05e8488801a4018110924894a21800) (V 0x199087a889964198020d088ac851002640) (V 0x266d099a45c8426601eb08510090802640) (V 0x2370866887a8026701998091c879841400)) (B (V 0x114089a249a24198026850700461841e00) (V 0x269d0840865401b002300866c89a442680) (V 0x26ad04b00834026a0180109a8473841980) (V 0x17a0094889ae415c01ef089ac45e8426a0) (V 0x26cd08e885284240021308674889801e00) (V 0x1ef0067889b64230019e0869049b4418c0) (V 0x1771095889202148023d08924857c026c0) (V 0x1ef107c8867e224c026f5067807c822100)) (B (V 0x270d0540093622700144008d489c041800) (V 0x1a1089c645a0219e027150960868221f40) (V 0x1d0109488684021602725053049c842700) (V 0x273d065409ce41f4016510900896821680) (V 0x17a007d8898621a2023a08864852802700) (V 0x275d08e88630427501d41068c886a22400) (V 0x2178065807e02240019a009d849b501200) (V 0x15010804097e21a40277507d005a002760)) (B (V 0x267089e245a041b8027850690091822700) (V 0x23f084e00990221c01a58094087e821a40) (V 0x1a7089ea49ea419e01a400984863042780) (V 0x27bd09ee4540025802101052809ec41f80) (V 0x1fd0869c0906225201a8087f0888221a00) (V 0x16c809f649f64140027d509f446a221f80) (V 0x25b086c04618427e027e5063047f822300) (V 0x27fd06a887e0427f012c089fc49fc41a40))) (B (B (V 0x1ab0891087d00168026d0893086a802000) (V 0x1d41096086584281022508510098a22800) (V 0x26d086b089c0220001ab80894891a21a80) (V 0x190107f8097e216802835099c849802820) (V 0x1ef10a1246ae02840203086b48a1042100) (V 0x285d05a00810228501ae089a0894821500) (V 0x14a0094888a621ae02865073046ba22400) (V 0x27608a1e461841b00287506bc89ba22860)) (B (V 0x26f085604a224288014408a20478041b00) (V 0x1b1089a08a2641b002070888806c002440) (V 0x276089908568428a02418066008b221e00) (V 0x1bc106184960228b01b0008208a2c41680) (V 0x1b3088b889b62150026408a30467842880) (V 0x28dd082885c4028d028d506304708028c0) (V 0x249006c00a3a41e0015c10a384a3841b00) (V 0x186009d88830218c022c80a3c46d222080)) (B (V 0x20d089d886604258027e084b009d822800) (V 0x26d086d88a46420c01b60894c88ca21b00) (V 0x17710780495621b6027308a48451002280) (V 0x293d07e046de2293020d006d80a4c42920) (V 0x26c086e08708429401b7809b48a5041400) (V 0x16010a564a0e217a021c107e8069042940) (V 0x296d0960865402080237086e48a5842940) (V 0x284085700a5e429701a4108dc884821800)) (B (V 0x1b900a62499021ba021308a60452822900) (V 0x23a08a664578025d0299506ec89c021b00) (V 0x1e0105e84a6a427601bc087804a4401b00) (V 0x19810a6e48dc01600276089c086f002680) (V 0x29cd084806f6223a029c50654085822980) (V 0x27e08678497e2264012000a744a2821bc0) (V 0x1bf08a7a47e041bc0285088f486fa22100) (V 0x20d00a7e46f60270028a08590482842580)) (B (V 0x240086300a824218019510a8049ea21800) (V 0x1c08069009e021c002a150a84459842a00) (V 0x2a2d0a8a4600427601ec106904a8842a00) (V 0x2a3d068047e8424001c208a20899221680) (V 0x15600a924a924190024308870870802700) (V 0x23010a964678421c02a5505e80a9442a40) (V 0x2a6d05a04a50227e01bd80a98470801c00) (V 0x17a00a9e4a9e41c2021f08870471222400)) (B (V 0x27308918852802a802a8507148aa042000) (V 0x221087080870428401ad108700aa441c40) (V 0x1c680aaa4a562120029708aa846a042580) (V 0x2abd0888871e22ab020d1071c888822aa0) (V 0x2acd06684ab2429a01680084049d821b00) (V 0x1b3109d8889021c802ad50ab445e802200) (V 0x1d410a50872622ae0264005a009ba224c0) (V 0x2afd06184abe41f4019e00abc4a3a21c80)) (B (V 0x19f107e0493621b002b050ac045b842a00) (V 0x2b1d0a50872c024c02270872c8a6822700) (V 0x2b2d072c078002b20189109c48ac841600) (V 0x16800ace49ce21cc02b35075046c042b20) (V 0x29408a2087362228029908690493002b00) (V 0x21c105a00a6e228801c380a6c88a821680) (V 0x1b0109488ada41ce01f410ad8473802b40) (V 0x2910897404e0227c02b75072c0a9222280)) (B (V 0x22b007408ae2425201cf808b08ae041c00) (V 0x1d108ae64ae64168025508ae4461802800) (V 0x2bad07e046f6027602a3085e808b822b80) (V 0x27b087440a8022bb017410aec48a041d00) (V 0x18c00af2482841d2028508af0474a21e00) (V 0x23108960874e229402a3085008aaa22bc0) (V 0x2bed07508870423001d408ac40aa021b00) (V 0x1d5088c88a20218c029408a8085dc02880))) (B (B (V 0x2c0d0b02475622c001ce007500aaa22800) (V 0x2c1d075888d022900195008704b0441700) (V 0x15008a008b0a41d402c2508c0064842c00) (V 0x25e08a6886c0023402c3506e04b0c42580) (V 0x2b1085100b12428801d808b1047f841d00) (V 0x1d880a60897e21a4023500b14470842c40) (V 0x27880b1a45e8424c02c650764894842300) (V 0x210106c04b1e42c70195108e08b1c41d40)) (B (V 0x1db08b224b22416802b208870476202c00) (V 0x2c9d08e886b842c9029108768079842940) (V 0x237107708b2a42ca017a00b284ab821800) (V 0x1c31099088e801d402b808b2c477221e00) (V 0x21c10ac885e802cc028a085f04a8022c80) (V 0x2cdd06900b3641e001de08a8c8b3441dc0) (V 0x1d8808980b3a41de0267089c005f842cc0) (V 0x29708b3e470842cf023f086604a3222ce0)) (B (V 0x2be087440900228a01c010ad489a221800) (V 0x12c00b464abe21b002b508900878002640) (V 0x2d2d09840730422002d2507740af822ac0) (V 0x2d3d060049ae22d301e180a3c884041e00) (V 0x1e308a688960418c021c10b50478a22d00) (V 0x2d5d0b5645e802d5026d0878c8b5442300) (V 0x245086c00b5a42d601bc107b04af821b80) (V 0x1e480af08b5e4180027880b5c467842d60)) (B (V 0x24c00820473842b202d850794891002400) (V 0x2d9d06784a8022d9018410b644ac221e60) (V 0x1e708af887c841e602da50ad486cc02400) (V 0x24908b6e479e221c02db505a00b6c42a00) (V 0x258107a08b724248019500af08b7041e00) (V 0x1cb109288b7641e602dd509cc858022dc0) (V 0x2ded0b7a47a402a0023f006e049d222dc0) (V 0x26100798084842df01d410ac08b7c41500)) (B (V 0x186009d88b3621ea02ca08870470842c00) (V 0x2e1d0a988690424402b4087ac8b8442940) (V 0x2c0086204ae6227601bd10b88493821e00) (V 0x1ed08a788b4021c001d400b8c479802e20) (V 0x2e4d0b92461802e402e4506780b2222400) (V 0x251087384ae022e501ed80940890601b00) (V 0x1a710b9a4ab0216802e650b9847ba22700) (V 0x2a30878007bc02e702be087bc88c042e60)) (B (V 0x2d5087bc094842e8018c10ab08ba041e00) (V 0x1b000af8895021a402d608a8c87c222500) (V 0x25300b28870842ea027f086304b5222e80) (V 0x2d0087c88bae421001f2089d80b5221ec0) (V 0x1f3089588b6021f202ec50b40851002800) (V 0x28208bb647ce22ed021c107980ac8227c0) (V 0x2eed05a0896022be01ce00bb84b0021900) (V 0x19010b408a0e21f202ef5096087d222ee0)) (B (V 0x2c708bc247ce01f802b5087404aaa22e00) (V 0x2d9086300bc642a801a400b2c896001f40) (V 0x1c200bca4bca41f6023010a1487da22a00) (V 0x2f3d0bce45a022f302f3507504a1a22580) (V 0x204107e08bd242c001f8088980b4221b00) (V 0x1e310a2089d8419002e208ae087e002f40) (V 0x2bb08978866002d002f6507e0097822f40) (V 0x2f7d07e88b8e2276019500bdc4bdc41b80)) (B (V 0x1fb08b20898021d4024910be047ea22400) (V 0x23c10ac887ec02f902f9505408be442f80) (V 0x2cc087e00bea425801dd10be8494841f80) (V 0x1b0008a04b9021fc02df08b7c85a022880) (V 0x2df0894847f622b20263087f48bf042f80) (V 0x2b7087f8883402fd01d410bf44bf441800) (V 0x19810bfa4bfa41b002fe5099087f202fc0) (V 0x2ffd0b88879042640291087080ab002b80))) (B (B (V 0x300d064009d842d801ff80a44899822000) (V 0x20108c064bae21e6026708b4086d843000) (V 0x29408c0a466002d60302507504bb821e00) (V 0x21c006e40c0e430301b8009a08b9a22000) (V 0x20100af08a56219802eb08c1047a843000) (V 0x2ee089a8880e224002e10880c89a823040) (V 0x306d08108c1a4306015c08b648afa21f80) (V 0x20508b98890041cc030750a5c875002580)) (B (V 0x23010b28879843080308506300a6223000) (V 0x295807804c26426c020580c244c2441b00) (V 0x1ef108404c2a420402cd08b04866803080) (V 0x2dc08c2e4654030b024c1081c8b9a22d00) (V 0x30cd081c09c0229a020808c304c0901800) (V 0x19e00bc88af80208026d109c4082222bc0) (V 0x30ed0bb88826227002c6086f04c3842c00) (V 0x30fd05a08c3e430f020a08b40885841f80)) (B (V 0x18c08bd08c42420a027100c40478002a00) (V 0x311d0a808688431102fd088280b2222700) (V 0x2750883089d84294020a009004b9a22080) (V 0x1db10bb08c4e4168031350bdc883223120) (V 0x314d09d8883402e2027010834890043100) (V 0x302087980c56431501a4109604c02220c0) (V 0x1e600c5a489801e0031650bd086e402700) (V 0x21c10c5e483e231702d9086904c5c42a00)) (B (V 0x318d07084ba02278021008c604c6041e00) (V 0x1f8109d80a9e21fa02d008bac867802d00) (V 0x31ad0aa0079842a60258108400c6843180) (V 0x31bd0848894842f401c200c6c4c6c41a00) (V 0x19000c724c72420a02f7087e0078043180) (V 0x2df08c76484c0230031d5084c8aaa231c0) (V 0x267106900c7a431e021408bf489f821b00) (V 0x20e80ab08c7e41e0027f08bdc885222e00)) (B (V 0x30908c8245a0232002f4087804c1822800) (V 0x281088588b2c02ac021608a008a8042100) (V 0x21708af80c8a41a802aa80c8847bc03200) (V 0x30f08a08885e23230323506c00a0002d00) (V 0x30e087e04c302324016800c904ac222100) (V 0x1cb10b688a10221602f408c9447e042100) (V 0x28508ac8885e03260326506900c9842d00) (V 0x3020886409d84240021a08c9c4b7222180)) (B (V 0x21a80a188ca241a4030908c3086b843200) (V 0x2a310c3087e04329021c007b04ca443280) (V 0x2eb087e84a20232a021c08ad48ca841b00) (V 0x1b010be08c4e221c032b50910472c032a0) (V 0x2b808cb247a842580318088040c6022a00) (V 0x2fc085a08c1e232d021c00cb44a28221c0) (V 0x20810cba4a56021c028b08cb847c842d00) (V 0x31b08bb8869002b802e40887c8cbc42880)) (B (V 0x28d087bc0c66230201d110a308cc042000) (V 0x22080cc64c4e21b002f108aec888222f40) (V 0x332d0a2808284332033250884878023300) (V 0x2be088888c7e22e4018c08c408ccc41b00) (V 0x1ef10ad409604222033450c00888b02800) (V 0x28f00c188750430c0335506c00cd443340) (V 0x317088908cda422801f800a504cd842200) (V 0x1fb00a488bae221c02c108c6086d843360)) (B (V 0x338d0ce2489403000293087504c2a23300) (V 0x339d08940a5022f4020d10ce44a5041900) (V 0x17a00cea4c2021f802ee08a50889a22b80) (V 0x321089d8489e2294033b5089c8be8233a0) (V 0x30f086008b16233c021c80cf04a2802100) (V 0x22908cf64cf641d4029708c6c87bc033c0) (V 0x2ec00cfa46e842ee0288108700c7822900) (V 0x25d008a88cfe433f0229808700ca822280))) (B (B (V 0x22b08d024d0241b0034050d00476843000) (V 0x2ca089a047980341032c087d049d842a00) (V 0x342d07500bd6234201b800c948d0842280) (V 0x22c80d0e48e8422c032a08c00882042980) (V 0x26410d12484042ca0344506f04d1042d00) (V 0x345d08b88d16429401a408c408ca8221c0) (V 0x22f089604d1a41f8031808b3486f003440) (V 0x347d0d1e48be23180270108b80b2803460)) (B (V 0x2b9808284a780334022980d204ac841800) (V 0x1c010a204d2641e0033308a8088c2232c0) (V 0x2fd08d2a477402a00323088c48d2843480) (V 0x333087080c6022d0020410d2c49d842300) (V 0x23280ca88cb02232024010bf488ca23480) (V 0x33908c6086402318034d507380d3442700) (V 0x2a3008d08c30234e021c10a908b5222280) (V 0x1b008d3e4d3e41c0034f50d3c48ca02940)) (B (V 0x350d0900487043500302087e009f843400) (V 0x30f087f84b5e235101c200ccc8d4442340) (V 0x23708cd08aa021e6035250c8488da22800) (V 0x28410d4e48dc030c02d4807104c1223180) (V 0x354d08dc0c962258023808b648c8022300) (V 0x1ef00aa88d564238035550d5445a003540) (V 0x2dc08c488888435602ab088404d5842d00) (V 0x33e087984a68032c023a08c1c8d5c41b00)) (B (V 0x1c810cb88a50423a02d010aa008e803500) (V 0x359d0cf088ee224c032c408dc0d6443580) (V 0x35ad07204d6a432001e600d684ab821e00) (V 0x23d08ca88bdc023a027100b7c8888435a0) (V 0x34808c3086c0035c035c508704b8222a00) (V 0x24c108f40d20235d023e089c04d4b01e00) (V 0x20a00a804d2621b8035e50d7847bc035c0) (V 0x35fd0ac8878c030c035f508fc8ac8235e0)) (B (V 0x2d0109008d82428801cc10d804d0222400) (V 0x24108d864ac8024002b510d84490002b00) (V 0x28810d8a490623620341085a00c3003600) (V 0x34d088404c4e22b4024000d8c4b9a22200) (V 0x1ef10ac80d924240036450ce4873842d00) (V 0x365d0b7c090c033c027c108704cc0230c0) (V 0x366d08dc09484366020d10d5e0d9841c00) (V 0x1c200c588cde21ec036750a00489843180)) (B (V 0x368d0da2485842b802eb089148da043600) (V 0x369d07404d202369022010bac89d842400) (V 0x24708daa4daa420802bb08c90879803180) (V 0x27600d20874843300353089180dac42580) (V 0x294107c84db2436c021c00af08d4a22400) (V 0x24908db64ae041b0036d50c080922236c0) (V 0x35a08a20483402ee036e509248af0036c0) (V 0x36fd08400d3e236f018c08dbc4ca822480)) (B (V 0x23700ca88b00224a037050bc4892a22800) (V 0x29010dc6492e23480320087300af843700) (V 0x2f4088484d2622c0021c10dc84dc841f80) (V 0x24d089604dce421c035708dcc475003720) (V 0x374d0dd247e0434802c1009240c8a23000) (V 0x345089388a204294024d80dd44d8021d00) (V 0x1a408dda4d70224c02f708b1088a043740) (V 0x377d0d68893602bc0357087500d7a23760)) (B (V 0x333087500de24378023110b40493002400) (V 0x1f800de64c9e225002c708de4494222f40) (V 0x37ad0be8870803300344089448de842c00) (V 0x2c9088c04bee237b025208a504dec421c0) (V 0x25308df24d802180031d80d74887003780) (V 0x37dd0960094e237d02fd089480b28233c0) (V 0x37ed09508d20237e01d400bd00d5222500) (V 0x25508dfe4b30225202f410dfc470822c80))) (B (B (V 0x25800d208954032a036b087704daa23000) (V 0x32f087980d9e22cc025608d808e0442100) (V 0x22800b388af84256038250e08477843800) (V 0x35a08d98895e230002cf088704e0c43480) (V 0x384d09608a284384020280cf08d4a21e00) (V 0x1b008e164e164258038550990494803400) (V 0x36608d6888f842ac0386509600c1223200) (V 0x306087804e1e433c021c00e1c4aa001f80)) (B (V 0x23710ac84e22425202d308e20496a23800) (V 0x389d0e26463003890389508c04d0822d00) (V 0x2d5088700e2a42f4025c08af00cda22580) (V 0x25b00e2e4dd021b802d010d5c8910438a0) (V 0x33908b588976235a0333008104b5823880) (V 0x36b089788d6e235001e000e344c2a22580) (V 0x20710e3a4ac8425e038e50ce4897802400) (V 0x2d908c308780238f0365087980dc8238e0)) (B (V 0x37b089808c2402d0025f80dc08e4042400) (V 0x26108a804e4641f8039150d20879843340) (V 0x34b08e4a497e0366021c088f04df223900) (V 0x35c088700b680393026208c3c8e4c41e00) (V 0x1e600d808e524228039450b70882843900) (V 0x31208e56498e22dc037a0898c8c08430c0) (V 0x396d06900e5a433e024910e584a8042400) (V 0x22b10d388c4e226402df08e5c48dc03960)) (B (V 0x38108dc887a84312037b089900d8022c00) (V 0x2d5009988e10236001e600a504e6442640) (V 0x24710e6a4ce401e0038108b40499a23980) (V 0x36908b88899c039b03860899c89d843480) (V 0x313809900d50238701c008e704e7041e00) (V 0x26880bdc0b902268034808e7449a222d00) (V 0x2e508d2088404360039e506c08df2239c0) (V 0x357089a88e102270026a08e7c4e7c42640)) (B (V 0x26b08b988c60426a031b08e04870803800) (V 0x38708e864948430c02e7088280e8443a00) (V 0x34d089004ba023a2026b80e4c0c7221e00) (V 0x1a408e8e4e00225203a350b9008e842f40) (V 0x36c08b4049b402e803a4508c04e9043a00) (V 0x384087b00b4043a5024910e944ba8226c0) (V 0x26d00e9a4e9a4210029400e10895843a40) (V 0x3a7d0dc887c843a70321089304e9c42800)) (B (V 0x2ed089c08e4623a80235109f04ea042400) (V 0x25810ce40d8021f403a950dec87e003a80) (V 0x2f410bb889c623aa03aa509b40af843180) (V 0x396088584eae43ab01f200cc00d5222700) (V 0x24010e3889d8021c03ac50eb0494842e00) (V 0x2a810eb6497e03240374087d04eb443ac0) (V 0x37b089cc0eba42a0021910eb84eb842700) (V 0x27480bb80ebe424003af50b7c07d843700)) (B (V 0x3b0d0ec248e843b002f3089d48b8843a00) (V 0x2f7109004b004384027608dec8ec441b00) (V 0x1f400ca88eca4276039c08bd0898403480) (V 0x3b3d0de0880402f4030c109d80ecc43b20) (V 0x3b4d06e08ed2432a027600ed04b4042700) (V 0x25010e388e7e2276027600ed449e223600) (V 0x3b6d0eda475003b603b6508704d7a22d00) (V 0x2f9089b40e2e235c026110be08cba22780)) (B (V 0x1ef00e588ee241f8038408db089ea23000) (V 0x36f08a2049ee23b90395089604bb803b80) (V 0x3bad09484cc6238601fc10d848e0022700) (V 0x27d08eee4ac841f803bb50eec49ea02f80) (V 0x2fd08e7089f623bc0333087800ef043b80) (V 0x3a8089f88e8e22fc025200ccc8ca842300) (V 0x27f08ae04efa4276032010ef846c023bc0) (V 0x33608d9889fc038402fd009fc8efc43300))) (B (B (V 0x3c0d08700b604380024c10e448f0042000) (V 0x1e600f064ccc028003c150c00891043a20) (V 0x3c2d0f0a4960425803c250a048e9a23600) (V 0x36b088004de02398022510f0c4b58427c0) (V 0x26710e208f124282030308bd04a0803c00) (V 0x3c5d0f1647f803c503c5508700cea23000) (V 0x24008a108ca843c6028380c108eba22100) (V 0x26810ccc0f1e41f803b108ea08a1223c60)) (B (V 0x39c08bb80870037803b108a148c1823700) (V 0x3c9d0a140f26433c01cc08f244f2442400) (V 0x28680dc08c202286033f08f28494843000) (V 0x30700d680a1e239c0396086c08e4023ca0) (V 0x3b108a208ea62308028808f304bb842880) (V 0x22200b404f364244038108e408810033c0) (V 0x37508d0889a043ce030b08a200f3843cc0) (V 0x3b108a288a6843cf026400ebc8ea821e00)) (B (V 0x20810f424e10221c03ba08af0499043c00) (V 0x3d1d0f46492402c0034508a2c8f4443d00) (V 0x3b6087e00f4a4396028c08bd04c3002880) (V 0x25200f4e4e60228c030f08f4c48b843700) (V 0x30f10f52482843a8033910a348f5042a00) (V 0x311087808f564384028e08c300eea22880) (V 0x28f08f5a4d26220803b108f584a2003d40) (V 0x39c08c4889d8434803d7509480a5003d60)) (B (V 0x3d8d09604f62437a01c200ec48f6042800) (V 0x25310f664b88428803d950d2c89d843100) (V 0x31508f6a4a4403da038d088304ca203800) (V 0x34e08a440f6e430c029208dfc8f0822280) (V 0x29100a804e06229203dc50ef4878023600) (V 0x3ddd0ee887e023dd031708a4c8f00239c0) (V 0x3ded0a508c58034e026d10e808f4c01e00) (V 0x1fa00f7e4f7e429402fd10b404a5003de0)) (B (V 0x38100d5c0a56231803a4088dc0f8043c00) (V 0x3e1d08200f8643e1029580ee08a9842940) (V 0x23710ec88f30224002f410f00896043480) (V 0x3c008d508828038403e350a5c8eb223180) (V 0x2bc00a5c0c6043e4029808c708e5822900) (V 0x29880e588ede21b003cf08f944a6223e40) (V 0x3cf08b804a6623e60352809740c7823e40) (V 0x3b1089d84e2e23e701e008d5c8f9c42880)) (B (V 0x27010fa24c80226803cf08fa048dc03200) (V 0x2ac10fa64a6e23e903e9508400fa442d00) (V 0x3d4088e84e702320025f80ec48fa842980) (V 0x29d08b404ca8429a03bd08fac484803a00) (V 0x3ecd0fb249b403480323089904f1823e80) (V 0x39f08a680c9023ed023d10fb44d2042100) (V 0x21600fba4fba425803d808a500a7a23ec0) (V 0x39308f188a7e22d003ef509c04d7a23a80)) (B (V 0x360088604fc243f002a008f308c9822400) (V 0x2a108d808f5022a002d000e4c894803f00) (V 0x3f2d0e88869003c603da08a800fc843200) (V 0x329089d84fce4330027600ca08fcc42a00) (V 0x28810fd24fd2421c031810fd04a8a23700) (V 0x3f5d0ca889c003f5038b809004ca823f40) (V 0x3c8089600fda43f6021c10fd84ca842700) (V 0x23700ee08bb802a403f750f3c8a9222a00)) (B (V 0x32d08d740a9623ba03dd088704e6a23f00) (V 0x3bc089f84d9e22d002a608ea08f8a22a00) (V 0x21c08ca80f50224003fa50fe8487003f80) (V 0x3de08fee4a9e23fb02b810a8c0f5a23fa0) (V 0x3fcd0aa08c0843a802a780c304ff042000) (V 0x21c00f788e7e22a603fd50bd0491843fc0) (V 0x36780ffa4a8c033003fe50a104d8043600) (V 0x3ffd06c00f1e23c802aa08ffc4cc822580))))
private def pmC2 : T8 := (B (B (B (V 0x2aa810024db622aa02e410f008aaa24000) (V 0x3db08e888888436c03b108aac8fa223200) (V 0x30c10a680f962402021008cd0900842880) (V 0x2ad0900e500e4220040350dbc899c03a80) (V 0x404d0cd889d8437003cc08ab00ac804000) (V 0x31b10ab8901643d4021c00f4c9014424c0) (V 0x2af08ca84c0042ac040650ed08a5043300) (V 0x2f41101e4924040703e7087d00fc024060)) (B (V 0x408d0a200ea622b802b0090204f6222a00) (V 0x2b080ce89026427003750902447e024080) (V 0x3cc0902a4a50440a033900930502843980) (V 0x40bd0ac88cf023cc027110fa08ccc02100) (V 0x1d408d20503242b2040c50cf08ac203600) (V 0x3ac80de08ace233403f008ac8103443c00) (V 0x40ed08a04de623de0276010384bb842b00) (V 0x29b1103e503e421c033f0903c4a20440e0)) (B (V 0x3b108f7888700410034810a204fd823000) (V 0x34108ad40f00241102b608a80104442b40) (V 0x2b080fc08f66222803ed08ec4894844100) (V 0x37e08cf80974041303d4089f04d0823780) (V 0x3c3089484ff02414022c11050505042a00) (V 0x2b908fd08b284280041550fc08ae002d00) (V 0x33900fd88ae6231803b608870105844140) (V 0x401089d84ee00344023700fdc905c42b80)) (B (V 0x2bb08d18906242b8041850e0487e024100) (V 0x3f908d804ae60419031810aec8ca844180) (V 0x38408aec0cd003b602bc090684fd221e00) (V 0x1e000e108ffe22bc03c908cb00af2241a0) (V 0x41cd107249604348041c50a504f8a24180) (V 0x41dd08c05076437202b100eec8d2002880) (V 0x2a01107a4d98428802d0110784af803c00) (V 0x41fd0ff088c8441f041f509480fba23480)) (B (V 0x31810b009026242002be00c300d2042800) (V 0x21c090865086422803c0090844b0223840) (V 0x40508a500b0403f0042250a404d3823f40) (V 0x40b08af80e1c03cc023000f9c900822c00) (V 0x294010924d40225803e4090904a0043400) (V 0x35108ff08a6843c0038d088d04f4824240) (V 0x3c508a20509a432002c408e348ff822b80) (V 0x2c508c60503e22c4040b0909c479804260)) (B (V 0x390090a24a604428030c109d810a043600) (V 0x429d09300bb8042902c5810a450a442300) (V 0x23810fa08d6842be03f008d508b1a23c00) (V 0x42bd10ae4a2002d0042b50b1c90ac43c00) (V 0x3ec088701056242c021c090b04d5822c00) (V 0x2c700f28903e2294032c10cf04b22242c0) (V 0x3db090ba48e8442e042e50b248e5223500) (V 0x2df00b2890be442f02ca08d608e1042400)) (B (V 0x2cb08e5890c241e003ff090c04b2804200) (V 0x3c280d68899043f0040b08af80c8043f00) (V 0x432d0b3090ca4396023a010c84f7822c80) (V 0x2a310f788d7022ca039908dc04ac843480) (V 0x35d0905089d80434041d0878090d044300) (V 0x435d0b341050235c02700102c8e6a22cc0) (V 0x26400d7890da42ce043650fe4889803480) (V 0x41d08e708b3e23f0030c10b3c908023d80)) (B (V 0x438d0a284a20243802b51103090e042400) (V 0x240110e64fe02264041a08d700ae603f40) (V 0x43ad10688b462360039f08a200f5a24380) (V 0x39c1088010ee43d402cb80e7c8d8822ac0) (V 0x28f110f250f242d00361010f0498404380) (V 0x36011068890003e4040208b4c90f442d00) (V 0x33c1094810fa441002d408c3050f842d00) (V 0x2d4810088d204230043f510fc4a68443e0))) (B (B (V 0x41a08c604b5623a2044050b548d9824000) (V 0x441d0b58903e244101ec09104510442940) (V 0x2d70910a4d9802d6038410e700a2003600) (V 0x36908f788af044140443509000dc844420) (V 0x3a808ac85112431802d781000911042400) (V 0x2d908bb80fc022d9044551114482024440) (V 0x40b0906889b403de033010b64911844440) (V 0x3e308b640db023a802b510fc0911c42400)) (B (V 0x21c01090908622a003a680db08af844400) (V 0x449d11264b6e236c04495087090c224480) (V 0x431089204e6043f602bc110548bb842d00) (V 0x273110a8903e22dc036f0912c4b7003a80) (V 0x44cd0d804928441a044c50b640fd823200) (V 0x34810a804ebe244d029400dc0906a22dc0) (V 0x2b010fa0913a41f8044e511384b7a23f00) (V 0x44fd0dc88b64044f036010b7c8dc0044e0)) (B (V 0x450d0b7c11424439021c08ec48f7802c00) (V 0x2e0811464d204294042f0914449d843000) (V 0x294090508a984452043708910114843a80) (V 0x453d09d8514e437402e2090bc904022d00) (V 0x2e308dd88ec402e2045450e10493004500) (V 0x3ff090808a7843b4036b00a80106224540) (V 0x456d0b908de02456026d0115850fa22400) (V 0x2501115e515e4288041408bd04b9223e80)) (B (V 0x42f091624ad4037003f208b948e1044500) (V 0x37b1087010fe241002e6090e08cc042700) (V 0x2e680dc810e022e6037b091684b9a24580) (V 0x4440916e47800420045b50b9c8fd223780) (V 0x37d08ba09172434802ac10cf0517042d00) (V 0x2a3110609176425003bd090e08b9a045c0) (V 0x45ed0de80af8445e042b089d80df823f00) (V 0x3fc00ba88fd8045f025200f780efa22e80)) (B (V 0x276011824ca842e20460511804b2843000) (V 0x37f00f008bac0461046150840918444140) (V 0x40b08bac0f06238002d011146111222800) (V 0x2d900d205130227c03b11118c495844620) (V 0x464d0ff08bb62408030010bb48fd004600) (V 0x465d0af84e10246502ee08f0c919442580) (V 0x2581119a519a42ee046650d00487004640) (V 0x3c6090388b404320043d08bac113a239c0)) (B (V 0x401087e091a2443802b8011a04d5c02e00) (V 0x2cb111a64f1e22ee033c111a44bc224680) (V 0x453091aa49480360046a50aa051a843800) (V 0x38908bc4100e2438028510e1011ac42a00) (V 0x2be010d88f004258046c50f248bca24680) (V 0x45008e288bce246d046d50bcc8bd003fc0) (V 0x3cc08b005110246e022601050913a22880) (V 0x2b810d984d6842f40447090bc8bd003880)) (B (V 0x350111c24a204470047050960115824600) (V 0x471d0b4050ce22d002f4011c4502222f40) (V 0x2f708e3891ca429403cf09110897844700) (V 0x40b091408bdc0444038f089d8106824200) (V 0x474d0af80e10047402f8091d04f4222400) (V 0x1f8011d651d642f8044108cd04b2043cc0) (V 0x45608f488ac8439003cc10be491d844740) (V 0x477d09600f4e247702fa090c08d9842f40)) (B (V 0x2df110e091e242880393091048bd003c00) (V 0x462091e648a02444034800be811e443900) (V 0x39300ac851ea447a02fb80c30517822f80) (V 0x2fd091ee51ee4240046209080894824380) (V 0x38410e588bf4047c047c50bf48cf843c00) (V 0x47dd0a2010e023de0264111f4514822fc0) (V 0x2a3011fa4c4842b8047e511648bfa23700) (V 0x360110e08b8843c604650899051fc447e0))) (B (B (V 0x44c08b6052024398029111054909823000) (V 0x2d010d20505e2300048150f6c896004800) (V 0x482d11588c062482039b08b640f7224800) (V 0x3de08b584e1c048302be0120c520c41e00) (V 0x26810f789116230003f700e100c0a24400) (V 0x46b090688a56039c046708c0c921444200) (V 0x46e089900f7843de0304091808d8043000) (V 0x3048121e521e4304030c0121c4af044380)) (B (V 0x4650922249a8441a048850900922043800) (V 0x30c00c189226444c02d910e808f8a22f40) (V 0x2971122a51c622580444092284c1803d80) (V 0x48bd0bd00b98442c046a08ac80e88248a0) (V 0x48cd0c208e2e044002520123051ca23000) (V 0x309092364e880288048d511ac8b2843a00) (V 0x3a5090c88b40048e03b1109b0513a24100) (V 0x48fd0c18123e43a402c110e70523c43080)) (B (V 0x30a80c80124242d0043509240484024800) (V 0x3e5812464c2e249103a708c2c91ca23e40) (V 0x3f010a684ea02492030c091948f7842400) (V 0x271011b88e5842bc049350ea08c2a04920) (V 0x429092524bc84318047c08c30125044900) (V 0x495d09c051d02495029a010080ea822c00) (V 0x2d0111b8925a42f403ab08e104bb844940) (V 0x4620925e48700497049750c3c8ea043980)) (B (V 0x32410c3c12624438031008eb0923002a00) (V 0x30f00fc0926642700499511408bd044240) (V 0x49ad0dc04a80449a042e08c448d2004380) (V 0x49bd0a50126e43f00240091e0926c430c0) (V 0x2f7112724ec0231203b1112704c4803a00) (V 0x384111b88bb0445004410887010c2249c0) (V 0x49ed0b88527a43480313812784fc003100) (V 0x25808ec891602312049f5127c49d843a80)) (B (V 0x4a0d0fd88b64046203b100c54928044800) (V 0x48508b400ca844a102f4110cc918222700) (V 0x276011f890d622a004a250d804c5a24a00) (V 0x3f01128e4c5e238403bd10c5c928c44a20) (V 0x4a4d09e0520024a4031808fc00ed822d00) (V 0x2eb1129651ee22d0035c1120c8a8c04600) (V 0x3fc090e089d804a6048e08bdc129843000) (V 0x3b908a98529e44a7031800ee0912823180)) (B (V 0x31b091288f18427004a8511948aa004a00) (V 0x4a9d0ed80c6c038404a950bd04e1844a80) (V 0x43080c3c11a624aa01f801180922023180) (V 0x31c812ae4ef0231c049208ffc8c7223b80) (V 0x3bb012b24c7624ac0464088c0900224200) (V 0x3e700c788f7843bc02fd112b4524822880) (V 0x2f710cc0523622e004ae512b849d804ac0) (V 0x483092be4ab044af038410b40124824380)) (B (V 0x45308c808e00440502d0012c052c042800) (V 0x28010f7852c64318040508e880c8224b00) (V 0x4b2d11a08c84036004b250ab0525a24b00) (V 0x4b3d09f012ce447c0322092cc4bb803200) (V 0x2880124891f622d00398112d04af803f00) (V 0x44708ea04a0844b504b550c8c922a23c00) (V 0x3c508c909014046e032408f0012d843180) (V 0x325092de52de421004590911c8bd004600)) (B (V 0x47708f188b6844b8040b08c840f1824b00) (V 0x4b9d0c9892e6448802760102c91c022d00) (V 0x327092288de043240483092548ac843700) (V 0x33c112488c9604bb044c0890092ec44080) (V 0x492089d8129023c0030c1117092f043200) (V 0x2e200f288f30432804740920c8a1844bc0) (V 0x4bed12608c30440e039c10ca4913a24bc0) (V 0x4a608ca88f2803c002b5112fc52fc42880))) (B (B (V 0x244092489302432a049b08cf04bdc04800) (V 0x4c1d13064be043cc04c150ca80ee844c00) (V 0x40f80960130a44c20301811448f3822a00) (V 0x32d08f00514e232a03cf0930c4cb224780) (V 0x4c4d1200887004c4046508cb4928a23c00) (V 0x37000ca812602414032e08f40931442d00) (V 0x32e81290931a428803b1113184cba24500) (V 0x4c7d0dc04bb844c704c750ae04e5844c60)) (B (V 0x4a608c0852c02492028c11294906223000) (V 0x2bb113264ea042f404c9511100b9a03480) (V 0x384110688cc6245604ca50a20120024c80) (V 0x40b10cc88f7843d403318132c532c43300) (V 0x31010f589332428804a1092100a2804c80) (V 0x4cdd13364ccc04cd034810b90533444cc0) (V 0x4ad08ccc0de8448e030010f3051b822800) (V 0x288011b892ce233404cf50f500ad404ce0)) (B (V 0x420093424c18438004d050c30534043c00) (V 0x4d1d08a092de24d10294093444f6823300) (V 0x318111808f60433603cf013484cd804d00) (V 0x4d3d134e4a48442004d350ca812c023600) (V 0x3dd08c0051d024d402be00e70506843300) (V 0x33909356535642580492090680ce224d40) (V 0x41010f788cde04d604d650bd04d3844d40) (V 0x3cc10bd012de24a402941135c527a22b80)) (B (V 0x33a810988f78033a04d8511300cea23c00) (V 0x3e10936649d8247404d950a50536444800) (V 0x4bf08cf0936a4348033c09368525a23180) (V 0x31b10f78136e433c04050136c490004600) (V 0x4a4091e88cf62492038410af812d824d80) (V 0x4ddd0bb84f9024ac032a0124090aa22900) (V 0x21c0137a537a433c046b00f908cfa24200) (V 0x4c508f784cfc03e4049408cfc91b224980)) (B (V 0x4c808a2010b6246a0340093804f9823000) (V 0x2ee01386520022a003e70926c8d0224e00) (V 0x4e2d138a49a024b0042f08d04932023e80) (V 0x3e908d0890e044e3032510b40938c433c0) (V 0x3001139251c6229804c2093904af804e00) (V 0x43208e804d0e24a404bf08d080fa0042c0) (V 0x4e6d0b28539a4480029a012d0933222d00) (V 0x3101139e4d20032a04678139c4d1223e80)) (B (V 0x3ed091d08d140432047280a50121824e00) (V 0x4bb08bd013a643ec02cd1130c934023440) (V 0x34500ea053aa434604ea510d4896024800) (V 0x4ebd13ae4d1e2474038400c6050da24ea0) (V 0x3cf10cd00fc024ec03480936a128022400) (V 0x2a0110bc13b6432c04ed50fc08c3c04800) (V 0x4eed13ba4a2023e804ee50b4012d224ec0) (V 0x4efd0a8051ee24020349812fc8f1843480)) (B (V 0x34b093c2535623480330012308d2a24e00) (V 0x438113388a8c04f104d308b40530823700) (V 0x3f508d2c13ca44a002fd10fd090f223480) (V 0x2b5011f893ce427004f3513208ca844380) (V 0x4f4d0d200c6044c204da08c604fd824f00) (V 0x4f5d0d3890fe24f502a4113d45068433c0) (V 0x34f090804ee8429404f6513d84d3803f00) (V 0x384013de4d3e24f7044108a8013dc44b00)) (B (V 0x4ac08d4093e243f802f40110493e043400) (V 0x33310fe892fe234e04dd0920c890024a40) (V 0x40b113ea4bf404fa03fb08d4493e843f00) (V 0x4df08b640ea044fb0321113ec53ba02800) (V 0x2a6013f25116231804fc50ff08cd044600) (V 0x4fdd12d88d4e2360048808c3052c024fc0) (V 0x49b08960938024fe02d9113f84ff003480) (V 0x355093fe5340235403c810fc04d4a04fe0))) (B (B (V 0x500d13688aa84498050050d500ec404000) (V 0x36c10d5894064488031800fa0136822d00) (V 0x30711128935622880502513148c4845000) (V 0x503d0ea04b6404b0050350cb0500825020) (V 0x4bf08d5c1386244a02a801234941043500) (V 0x352813688dc0035803f0113808cb844000) (V 0x3d41141a4cf044ce04e208930141845040) (V 0x507d0c80541e43fc035a092fc913a22d00)) (B (V 0x2df110189248035a0492094204ab004200) (V 0x4bc08f784ca84509040708d5c142445080) (V 0x4d008d708d9804d0032a01290942842a00) (V 0x2700942e542e42d0050b510208c30450a0) (V 0x50cd14324d6e0398044e80d74943044800) (V 0x49708a5013ce24a4035e0914c9028235c0) (V 0x35e8143a543a435e03cc113748a80250c0) (V 0x456093b08ac8450f04ec08c3052a823600)) (B (V 0x40100a2091304510036008f00544043600) (V 0x36109378915e22b004f8094444d8005100) (V 0x512d10388d862444045010d800f7844880) (V 0x513d0d8893b024d0021c0144c533223600) (V 0x3630920c1040233004fb091648d8a23c00) (V 0x411093b08c6004c804e508ad0516a25140) (V 0x45c08d8013202410033911458527a22d00) (V 0x32a00de0545e430c0517512c08ac805160)) (B (V 0x438113208b7c0518041308cf0546045100) (V 0x4ec08d989050245c03578136c93e822a00) (V 0x2800946a546a4318045f08e100d4a05180) (V 0x51bd146e4c584414051b50b88146c451a0) (V 0x4f508ae052b4051c0367814704c6023600) (V 0x2eb11248147643600415014744da223c00) (V 0x51ed11640ae0051e04a608da493f224100) (V 0x41908c30118e24ec032411060934023180)) (B (V 0x369013f0948242580520513b08daa25000) (V 0x4e6090688d2044ec041d10cc04ed844b00) (V 0x50708db092f024a602bc11194948843600) (V 0x302013689068036c04d40948c4bac04180) (V 0x372013988db62524052450a20149044500) (V 0x4bf08bb8542e23c0036d812ac9400236c0) (V 0x36f090680ff0436c0507094984a2025240) (V 0x527d149e4c6003f0041f08dbc942825260)) (B (V 0x528d0dbc108024da02f1114a0542a22800) (V 0x2b20136094402370048a80e104ca845280) (V 0x4e3090e04dc623f4050f08d2051b225280) (V 0x42010b0054ae452b03720941c8fc042f40) (V 0x373091b894b2437203cc114b04c6c05280) (V 0x52dd14b6496024b004f108ca814b444100) (V 0x3c010d2054ba446e036d81090948503000) (V 0x3750942091b842b80438114bc4dd2252e0)) (B (V 0x530d10988dd40530053050a508fa005200) (V 0x531d0dc812de253102c411320913a03740) (V 0x2be014ca50a023760501093808dda23600) (V 0x429091d08d684533053350af013da24ba0) (V 0x534d0de091d623c002d00948814d043600) (V 0x37908f00544e22f40535514d44af804ec0) (V 0x519093b08de624e0038400de0133824d00) (V 0x537d0cc050b025370379811b812f222c00)) (B (V 0x294094e25320032a0538510b08be845300) (V 0x40b114e64d20042404d108dec93c224740) (V 0x53ad090014ea453a035d1145090b823780) (V 0x37b013f091ee233c042f092fc8df224c80) (V 0x4ec094288960047a053c50df4948224200) (V 0x3f010df894f6453d02f400fc054f443780) (V 0x37f09450940622c8053e510504df804b00) (V 0x4d7090680dfe253f04c408dec0e5844e00))) (B (B (V 0x44410ca85446254002ca013d4950043000) (V 0x3601120090d02318051f095044d2044300) (V 0x4330150a4b640542054250b3052e805400) (V 0x51e08e04150e43480382093c0936823800) (V 0x32a00f60551243480441115104b3845400) (V 0x545d15164d98454503f010c00548224ec0) (V 0x52d08e1090e02510033c11324921222d00) (V 0x2640951e532e234004fe08fd04e1004800)) (B (V 0x52e092188e162438051908e10145824e00) (V 0x549d0ab00fc0054903840152450e003200) (V 0x3870952a552a42f403d4115284d6845480) (V 0x54bd11804b40054b048908cf0548824380) (V 0x3e410dec1532454c038808e10140a23800) (V 0x34801536553642d0054d514a08ac824fc0) (V 0x48c090f88e262438054e50e24904044800) (V 0x48310bd014d0254f02bc0153c54d223840)) (B (V 0x357115424e88438a0550515404ca804000) (V 0x441093988e2e248c055150a50154445500) (V 0x552d0d6853562438030601548540023880) (V 0x38d09108954e438404e9090e04b5845080) (V 0x537094b88e340554041410d40524224b00) (V 0x48d80e340f7805550339114ac94e222400) (V 0x2d9010685308038e0504091108e3a25540) (V 0x5280955e4c304444055750e3c955c45560)) (B (V 0x53608b40156244200370113b08f7843600) (V 0x348115665566433403a8115644e4005340) (V 0x4dd0956a4a80255a051008bd0150024400) (V 0x44700d98556e44ec035a01120925a23900) (V 0x30f11320150622d0055c513748e4a24980) (V 0x52b08ea04ca80528055d50e4c8fd8055c0) (V 0x50c08cf01266255e02dc11474957843900) (V 0x3948157e5068430c055f5157c4d8043e80)) (B (V 0x44d095824e56256003de00b70551825400) (V 0x54608cf8551e23f003960926c948a23600) (V 0x3970913894f023960562514d089d804e00) (V 0x4531158e4d384528044f08e58122044980) (V 0x564d0c4850e404e2039601590551822c00) (V 0x29409596527e2396054008f000dc845640) (V 0x4a41159a4e6403a8056650d80559845640) (V 0x567d0b40159e456702d00939c914823980)) (B (V 0x39a814c8924843480451012600e6a25600) (V 0x569d14a08b884510056950e6c928a24500) (V 0x3b410e1c15aa4536039c0915093f822d00) (V 0x39d090e0546022d004ec094dc8e5805100) (V 0x54608fa04bdc056c053908e70115825680) (V 0x56dd0d8055b644a40288015b455b4439c0) (V 0x39f095ba5130039604a2815248d2044500) (V 0x410114888e7c04ba056f509c094fa24f80)) (B (V 0x4f108e7c141024580381115c051b843800) (V 0x30f0115815c643a00555095c44b9844a40) (V 0x572d12a88e862572042010c30149a25000) (V 0x50708e888d2025730393015cc55cc42d00) (V 0x2e40151895d242f40574511708d8005700) (V 0x555095d64e8e23f004ad08dec15d444ec0) (V 0x50280ba055662576034801140517823a00) (V 0x3a5093d895de43a2045f095008b4025760)) (B (V 0x4b0094288b880578052408e9494e223c00) (V 0x46108c6015e6457903841105053e223a40) (V 0x3720151892b40280050d095548e9a25780) (V 0x4fb091888dc844b0056108e9c918005280) (V 0x57cd0ea094a02562027c09540956223600) (V 0x37b115f6502043a8057d510e04ea004600) (V 0x465094a08ce40540057e50bb812d225100) (V 0x4b608ea895fe446403a38144095fc43180))) (B (B (V 0x33000e70158623a80534095548bb845000) (V 0x581d16064c84058103e800eac960445800) (V 0x582d0ca810e0443803ac09608553822e00) (V 0x2ee0160e550e23ac04b9091a08e3845200) (V 0x56a096124eb62460058450c90524845800) (V 0x585d0a80957e250003ae096144d8023a80) (V 0x2df0161a561a43700438116184eb204b00) (V 0x564092f08bb80534050700d80161c44680)) (B (V 0x46d08ec092f6258803af80ff0562043a00) (V 0x37b11588941e228804d0116244ec225100) (V 0x58ad11a80d80058a04bf08e1051b825880) (V 0x56108ec41590253002f4112fc962c43480) (V 0x3b10163251c023b2050a092904ca844600) (V 0x384013c40de0458d057208bd0563444980) (V 0x58ed0ca85506247003b409638557223a80) (V 0x3b509080530e236005700963c4a50058e0)) (B (V 0x590d15908e384438044410ec4164045800) (V 0x4b010ed891d02591032a01644548822d00) (V 0x2f81148895e023b4059250f304eda25280) (V 0x593d164e4e8e0474054608d70530805920) (V 0x48310bd014462594036c1157091d003000) (V 0x384011b8565643b80477096544e5845940) (V 0x596d15c08a202596059650ee4950023c00) (V 0x44410e1854a024c80361111d0162703a80)) (B (V 0x3bb0945095f022f804cb095008dec05900) (V 0x599d10e04eee2564059950bd011e825980) (V 0x52b08ef09566254602d001668515843b80) (V 0x3331166e51f02348059b5166c4e7043c00) (V 0x3de013388ef404e0059c50bf0567045980) (V 0x59dd0ec41248444c03be09674567443bc0) (V 0x3be811f8952023300573094648ae0259c0) (V 0x59fd14b88d98459f03c600e1055a8259e0)) (B (V 0x5a0d0e0051f8056a03911134495e023000) (V 0x300115f0954e23a20531092008ca805140) (V 0x480115a88f062480051e08f00161a24c80) (V 0x5a3d0960168e45a303c18157c920823600) (V 0x3c30969251b843ba0483095f08f0a25580) (V 0x57f096964c0004c2057308e60548224400) (V 0x48300f0c1626251e02f409080559223c00) (V 0x32a0169e55f0230005a75135c8e2045a60)) (B (V 0x58b090e04f1625a805a850f148f7845a00) (V 0x4da08f1896a645340304112c056a443180) (V 0x3a811368906843c60582096a84f1804600) (V 0x44c116ae4ccc05ab055408bd0136845aa0) (V 0x58d08de056b243d803c7815f096b043700) (V 0x3c90922895e023600465116b44bb805ac0) (V 0x594093c40f1e05ae042c10cf056b845ac0) (V 0x56108f241100457803ca096bc537a23000)) (B (V 0x288016c2562623ca0591092200dc044800) (V 0x597092600d680410059608e7056c445640) (V 0x52d08c20538625b203cc09584923823cc0) (V 0x390116ce56ce433c048d015008f3005b20) (V 0x4ec116d24b40256a04e308d9816d044800) (V 0x49108f3894be257c03cc00f9056d443cc0) (V 0x3af116da56da42d005b6516d84d0845400) (V 0x4e1812488f3c05b7057508f3c924824380)) (B (V 0x5b8d0ca816e2457802bc096e0538043c00) (V 0x3d0812c04f7803d0056a096e44f4224900) (V 0x495096ea4f4624e605ba50b00963825b80) (V 0x5bbd0e58566e249402f4096ec54a003cc0) (V 0x3d3091f8162623700564093a48bd005b80) (V 0x537096f64f4e25bd049708f48129045400) (V 0x4ce00ea050e0456003d3816f855ba22a00) (V 0x30c01308168023cc05a3090904f5225be0))) (B (B (V 0x5c0d16508b40043805c050e10570045800) (V 0x54f08c30170644ec03d60966c926823d40) (V 0x37b015a0967623d603f0117084f5a25280) (V 0x5c3d170e4c48454c04ec10d20570c44880) (V 0x45010de8571245c403b11127093b003c00) (V 0x34b116009716431005a3095cc8e1004ec0) (V 0x5c6d0ea00f6625c605c650f30106805c40) (V 0x5c7d0f689290453c031201680971c43800)) (B (V 0x37f117225188433c0555096448f6a24800) (V 0x4a1097264f6605c904f508c30154005c80) (V 0x5cad0f6c165024a003bd1120c16b223600) (V 0x3dc812889338439c05cb515c08a8025ca0) (V 0x4f8097324ee845cc046500f74966224e00) (V 0x5cdd0d38529025cd03a01156096fe02d00) (V 0x2d0095f093e623de04f1111804f7805cc0) (V 0x5cfd15188f7e23c005b208f78173c45ce0)) (B (V 0x5a908c6057424558035281740529823c00) (V 0x3b8116a895e023de04a7092904d5c05d00) (V 0x5d2d16b08c30054605d250f84924844a00) (V 0x38408d80174e457c03c0112a096da23480) (V 0x3e2813f89752431805d4516a48ec845d00) (V 0x510112980d504594056108e1052a825d40) (V 0x5d6d0f90953624ec031c116a4975843d80) (V 0x3e50968092b023e405010975c4f8a04200)) (B (V 0x4ab017624e5845a005d850a20176045000) (V 0x59608f98976644ac038b816c0930843e40) (V 0x357110e0562623cc05da515908b8024f80) (V 0x555014108ec405db04af08f9c96f225da0) (V 0x5dcd0e70101405dc03e809600954a23200) (V 0x3180177656d022d005dd512c08fa2257c0) (V 0x5550977a4fa624b004b010fa496f825dc0) (V 0x5bd08c80566e25a003b11141c90e003e40)) (B (V 0x3eb095a8978243a0047c115548d5c05c00) (V 0x50a096388b4025e105e150f9c178443f00) (V 0x4b508d20162025960396012c0178843e80) (V 0x3ed096c8942e231805af0978c4fb225500) (V 0x5e4d11804f9c050a055a08fb491b845400) (V 0x5c008e1015c025e5029401794579443ec0) (V 0x3a80179a52e023a805be094348fba24b00) (V 0x4881179e4f1845e705cc08b40924845e60)) (B (V 0x46e00fc097a2444c03cc1168497a043600) (V 0x3931102057a643f005e9517a44c9005800) (V 0x5ead17108d80457004bb08fc017a845e80) (V 0x5cd08f1852c0051003f0013b054a043200) (V 0x328117b2558623f00513092f08e8845e80) (V 0x5edd15d88ec404bc05cd08cc0172825a00) (V 0x5b708ca817ba45ee03f4097b8503843700) (V 0x360017be57be43f403c00971c8fd224ec0)) (B (V 0x5aec12484ca845f005f050fd497c044800) (V 0x4bf00fd89368459003f609300972223a80) (V 0x3cf117ca55f022a005a0097c84e1005f00) (V 0x5d6091e04ee04564051908fd8130825f20) (V 0x56908ee857d245f4032a01290576023f00) (V 0x3a811660931023f005f5517d44d7404b00) (V 0x414116f88ef405be05f650b4096f825100) (V 0x59c08d80157c045003fa09720969223f80)) (B (V 0x3f481318947623fa05f8517e04ca805f00) (V 0x5f9d16f88fee24a404c708fec960825640) (V 0x5cd08ea0524845fa030c097e857e843000) (V 0x2f4095b897ee43fc05fb510680ff005fa0) (V 0x5fcd17f24f7844c8052810fe4132045f80) (V 0x52208cc057f645fd03c6017f4515843600) (V 0x3ff0948897fa438404c9015600ffa25700) (V 0x573097fe4a2005c405e108f2057fc44c80))))
private def pmC3 : T8 := (B (B (B (V 0x4cd08ffc16b6252203c011330980044000) (V 0x40081806580643200520813b0500225b00) (V 0x58b093388e8845a005cd08db0523846000) (V 0x5e80900897a0260303341175c949a23cc0) (V 0x36f11812518003a80604517708f9c03c00) (V 0x4d1094a0900e2605051910cc0181445ac0) (V 0x606d0dc013b044d004020173495f004000) (V 0x3d3110e01790237206075181c4cd846060)) (B (V 0x5ac0975890140608042010f5055ea26000) (V 0x5ed090081350257803b4114ac978a23300) (V 0x2ee01708982a440605ee093508ca826080) (V 0x4ec11770901e24d4060b5101c982c44800) (V 0x60cd0ae0965025b20408095f4935823f00) (V 0x40909836520c040804a4118344f30060c0) (V 0x5bb0983a4ce8452e05f108ea0183844b00) (V 0x47411028983e45cc037201200583c43980)) (B (V 0x3e811842584243180582094c4902a26000) (V 0x5dc09180502c0594059400f30506806100) (V 0x5340902c184a4612033c11848584843600) (V 0x40b014ac124843c005cd0984c4d2024d80) (V 0x4ac116688de04582061450cd017ca26100) (V 0x57a80f7856e02420040e09854585444080) (V 0x40f0926057a0240e04c8117348cf005a00) (V 0x617d16e0903e261704dd00ca8185c46160)) (B (V 0x618d104091a8461803cc0181214e223000) (V 0x2a00186655cc040e0619513808f7845340) (V 0x61ad1368503e04e205e109044986845780) (V 0x61bd0cf014ee25e403b1115f012c044100) (V 0x3ba016309872437804e3098704fc045800) (V 0x61dd18764cf805dc053d0904c972224e00) (V 0x4a411050980625a00414090b054a043f00) (V 0x3f01187e587e42d0061f5187c4dec061e0)) (B (V 0x4bf113880fd04620062050f00120045400) (V 0x5cd08c6097a025e8032a01884588444140) (V 0x3f7117e890c8441405c4096448fd844e00) (V 0x4e70188e4ec4054005a908d10588c46220) (V 0x624d105017762480038111734989044100) (V 0x418813a89896441805fa093b04d1845280) (V 0x5fd0989a4d8025ee047411064950006240) (V 0x54608ed853b025d8041a0989c589c42d00)) (B (V 0x32c0138058a2441a062851200506206200) (V 0x5af098a64e1044ec062951068151845c40) (V 0x5cc08d20583024b003de01804938804180) (V 0x3bb1181098ae43cc0402018ac5072262a0) (V 0x62cd18b24d2005e8060508dc818b044e00) (V 0x4f108f3018b6462d041e09130136843c00) (V 0x37b016c896762348062e518b8507a25400) (V 0x62fd10e04ff0462f060b0907c9280462e0)) (B (V 0x5fa0908095362630030c018c055a843c00) (V 0x421098c65308438405a009740908004f00) (V 0x4f509680908625d6052b00cf018c845a00) (V 0x633d0fc056e024ec03d80153c98cc43f40) (V 0x3e7112c0585624200618098d04a5006300) (V 0x507118d65074055004f708f3058d4454c0) (V 0x52810e1013d806360424098d858d843400) (V 0x34e018de53e0442405fd09290509225e80)) (B (V 0x638d17b88ff043f0063850f00584226300) (V 0x60e08c8015184639038d118e453e824140) (V 0x427098ea58ea442604fb095548f3006380) (V 0x5dc096f88c60263b063b51098155a24600) (V 0x438010a0986025fa03b1013f098b803600) (V 0x4290933858f6434805c1098f450a2263c0) (V 0x63ed13f88dc805ee05e8090a493f825c00) (V 0x63fd1074187e25580354118fc56b223c00))) (B (B (V 0x42a817a0926043c00519118308fa045000) (V 0x4881184890ae264105f908b40990446400) (V 0x642d10b0990a4500042c09500557224200) (V 0x33c09408990e442c0627096580ca805580) (V 0x615095540f28464404b010f78186026400) (V 0x60b090b89128457c042d81914591443500) (V 0x3581191a591a436006270940010ba25a00) (V 0x5f10987890bc050404dd110bc95a846460)) (B (V 0x62708b4017a02648043009584933844200) (V 0x41d0187098ae23f004fb018608e5846480) (V 0x55f817a08d68464a05cd08fc056da24200) (V 0x50908e58592e45b4043209420992c442c0) (V 0x3700993254404348064c5193050c805a00) (V 0x64dd14288f784564064d510bc1340464c0) (V 0x64ed10d0993a464e02d0016e4987824300) (V 0x40b1181091f80432064f513b0505044800)) (B (V 0x4a41184890ce0618063008d7055a226400) (V 0x54a810d41946450c03f91194457c023480) (V 0x436810e0182623d805b1819484d7846500) (V 0x653d15184e704618050f08fc0594c46520) (V 0x654d10e09440256a040c11950575823600) (V 0x35c01758995643f40510114408f3c06540) (V 0x656d195a50e62488065650e5817fa26540) (V 0x5c308d80587e25f003cc0189c911004380)) (B (V 0x39f118c098b0240204d0118c0906845400) (V 0x659d15c08cc00659065950f50596444b00) (V 0x4c8110e01248065a043c09450996844380) (V 0x43c817e0988022d006330983c90f2265a0) (V 0x63f094589068465c057308f90545005a00) (V 0x570110405976465d030c094ac197444380) (V 0x43f097209460243e065e519784dec05100) (V 0x45c118d8900845dc062708d20197c45700)) (B (V 0x660d0e8858c02518043f81980572a24000) (V 0x4410946895de23de0642098cc8c6026040) (V 0x5781178891040576051901104980025e80) (V 0x61a0910414702663039c0189c991a23600) (V 0x3600199259924442057c10f00910a26600) (V 0x665d19964f78451406655105055ea26640) (V 0x57c08c60999a4620040011998547823600) (V 0x445095f097a0244404ec118fc902c05c80)) (B (V 0x668d19a24bb8060005d20911619a045000) (V 0x4ec10f78587e256a0445812c0584224440) (V 0x3f0119aa58202360057f099a8506846680) (V 0x66bd14781116060c066b50ea0529846180) (V 0x66cd0fc019262528036c119b0560224400) (V 0x32a018b894902448066d519b4509044500) (V 0x4b00160891262630066e50db057b8266c0) (V 0x66fd0fd815fc052404151175c99bc44380)) (B (V 0x44b09498973403a80670518548db006600) (V 0x651099c650a8467103f009128194a26000) (V 0x64a09068536846720445814a0591a23200) (V 0x370119ce5950244a05dc094a08d8025e80) (V 0x588097708fc0052806745113499d045700) (V 0x65908bd019d64675044e0984093c403f00) (V 0x44e819da5518444e052b097d08fa046740) (V 0x5f7099088dc844ec05a01113c99dc45280)) (B (V 0x4b0110e418f0267803b11145019e044200) (V 0x451098789970230006795162c913a06780) (V 0x630094b891462636067a50f7811b846780) (V 0x5898114895e0467b0366019ec57e823a80) (V 0x42f1144054c02438064b098f0905045200) (V 0x531097600ec4067d067d50dd0598025dc0) (V 0x6590914c1956243803840995099f844500) (V 0x3f0012e819fe44540591099fc4dd8467e0))) (B (B (V 0x62709a0250804680053308ed05a0046000) (V 0x681d115892c00681045609a04542843600) (V 0x2f409960998623e80682513b0515805400) (V 0x5eb09650915e24d0068350f301a0c46820) (V 0x5f100dc01656264a045781a10538044500) (V 0x43811a16580c03a80537097ac916226840) (V 0x686d19508ca80600054911040593225300) (V 0x52d01164196e2687045a091d0592824580)) (B (V 0x45a81a225a224378062409a204dc805a00) (V 0x59a09320516e268905f00908054e825940) (V 0x68ad0d209a2a4620033c09950999a24380) (V 0x43811a2e51e8445c060909a2c517005280) (V 0x53d098c09060459a068c50de0165846880) (V 0x654091789a3644b003b101a345a3443f00) (V 0x3de013805830245c0651096500de8068c0) (V 0x67209a3e517c068f053f0917c951846300)) (B (V 0x5401114c150026900460095905a4043000) (V 0x318015cc17de24140691514f0118226680) (V 0x692d19988f0045400666091849a4846580) (V 0x63908e005a4e4510045181a4c550823c00) (V 0x463099189a524462041a01a50518206900) (V 0x695d17e88d202695067808ee8168045400) (V 0x5450902059e626960463813b0559044600) (V 0x3c311998992e23840697518c08ff045a00)) (B (V 0x67509200507405fa061509194944046900) (V 0x5ff09194169e26540340099609a6444640) (V 0x46081a6a5518039c069a51a68519a24e00) (V 0x549099c89038463005a908c8099f226300) (V 0x65f090e0580625480468096a49a7044500) (V 0x4690951818e0246805cd118608bd0069c0) (V 0x53411a7a51a6269e054b091941a7845280) (V 0x69fd0d809530269f03fc01a7c59fa23800)) (B (V 0x3840181096a403f00672093f051aa26800) (V 0x61c01a8651a60480066f090e05a8446a00) (V 0x6a2d0e101a16266603c911a8850e024680) (V 0x46c818789a8e43fc054f096bc90d846a20) (V 0x60909a924e2846420681091b495a845000) (V 0x48c111b89a96466804141154099aa23cc0) (V 0x42f116a41a00238806a651824908006300) (V 0x67b094204d9826a706a7511b8151806180)) (B (V 0x65c091c0989025b20384019009aa044600) (V 0x47109aa65550246e05b50992c91c224b00) (V 0x55509aaa50e006aa05a010b401aa846a80) (V 0x62708f78193e2554044411aac56da24700) (V 0x3b1015589ab24420068d09ab04e3845a00) (V 0x6add16e091404624055501110581006ac0) (V 0x6aed11d09080260e047409ab85ab843600) (V 0x334099f09abe43cc06af514d0107406580)) (B (V 0x6900968051d625500561111d01ac046a00) (V 0x6b1d0e405ac6465c0475814a0556824740) (V 0x4301196216f8446e04ec11ac84f4846b00) (V 0x57c11ace4e10067806b3511dc9acc44980) (V 0x52810f3019e626b40441115709ad043c00) (V 0x47701ad655184390061809ad450e046400) (V 0x6b6d138811e625be069209110557826b40) (V 0x6b7d11e89ade4654030c097b8194024740)) (B (V 0x42011ae25580243806b851704902c05400) (V 0x4ec01a4091ee2618068f08d8016f806b80) (V 0x537111f09aea44e0047b81a9619b223c00) (V 0x47d092605aee447a065409a408e5846ba0) (V 0x6bcd1af24f3006bc052810f7818d826b80) (V 0x6bdd105013884540045911a4c9a2823700) (V 0x39601afa5986247e05c70959091fa26bc0) (V 0x67209afe50e04564063908f181a4026180))) (B (B (V 0x6c0d0e605b0246c0041511a04924804800) (V 0x3db116805a902480056709b04511005100) (V 0x69f095a84d2026c206a5092001b0845600) (V 0x51011208972e26c3044581590189224800) (V 0x48309a089a9622d006c451860115846c00) (V 0x5a011440510406c505c88120c94d846c40) (V 0x6c6d12001b1a46c60384017349b1844400) (V 0x48481a6895b0242006c75189c8f7845680)) (B (V 0x4a411b2250684672068908e7057a045a00) (V 0x6c9d0f785b264564046011b24590824800) (V 0x487093e05746243806ca519808e5806180) (V 0x69009b2e521e25be04ba012181b2c46780) (V 0x66f0906855b806af036001b305b3043800) (V 0x3a011b365b36446e06cd51290522226cc0) (V 0x6ae09b3a5224050006a709130551846300) (V 0x5d608e1017a0462c048a099bc95c823d80)) (B (V 0x40b0175899a0248a057309b40522a26c00) (V 0x6d1d1b464bd006d106d1510b05a0a25700) (V 0x4ec011005ad025d6048c093b05ab824800) (V 0x46b11b4e577043a005d909a40923006d20) (V 0x66c095d89236264806b308f3015d826300) (V 0x6d5d12389b5646d503a201b54576a24100) (V 0x39c09a9895e0248c05cd11b5850c844b00) (V 0x579093b01224069006d750e905b5c46600)) (B (V 0x6a5090e017762578049009a949aea24800) (V 0x490814a05b6643e4063f01b644c8006d80) (V 0x6bd09b6a5246260404b0112449b6846d80) (V 0x63b09248958806db0465115c059f223600) (V 0x3a811b7257b8449206dc515e00f9c06d80) (V 0x5be01ad091b845100674090681b7445dc0) (V 0x6ded0c6098f626de049201950950044900) (V 0x40201b7e578e2420057d01a7c925226de0)) (B (V 0x6e0d1b824ea005e206e0512549b8045000) (V 0x581091b819e026540384096009b0024940) (V 0x496819009af623980693095f051b846e00) (V 0x6c609480525e26e306e35125c90e026900) (V 0x5e8090e05a1626e403ac11b90590a23f00) (V 0x450117a095e0042406a509a4c925a05800) (V 0x50011ab88fc046e6065d08ea01b1226e40) (V 0x6e7d12689b1e24b0049981b9c5b1224380)) (B (V 0x478116081ba2449205a9119148dc026000) (V 0x6e9d1ba64f7806e9053410fc05ba446900) (V 0x6ae0926c162026ea049c09b00965003a00) (V 0x32a01a289bae449c06b709440527225280) (V 0x663097b891b84588064a091405bb046e80) (V 0x69e08d2097be26ed049e09ae0962824980) (V 0x49f09ab89bba43a8053011af4914c06ec0) (V 0x6efd1bbe4ec846b405f10926c193225780)) (B (V 0x58d091885b3025a0049f81260199824800) (V 0x433119989bc643a806cc09bc44fd846f00) (V 0x5971163890e006f206c209284963005e80) (V 0x6b308fc01a8e26f303600993c9b1224a00) (V 0x4a281a2090e024a206f451bd051f845800) (V 0x59109bd6528e25f406f550e101bd446600) (V 0x68c0929099b0252803f001bd85b3824380) (V 0x483116489a5e24600654097dc8ed006f60)) (B (V 0x6db098ec129626ba0591010e017e226f00) (V 0x57c11298965026f9047281b009be443000) (V 0x3b8117e89bea44a406bd0965090e046780) (V 0x6fbd1bee4fe404b006db0929c996006fa0) (V 0x65908ea01b3025e8046511aa4965824a00) (V 0x46e01bf65b7e24a804c811a40912846fc0) (V 0x6fed17a04ed806fe06fe50e109bf845900) (V 0x564112a8996e26ff04601166096b044a40))) (B (B (V 0x3ff11b589c0243b8067509b54925a06000) (V 0x6e4092c012ae26900701512a8151846540) (V 0x6e3092b097f406c0034801c085b1224200) (V 0x4ad09978938003cc06db09b3c92b225980) (V 0x55f01c1252b40704060308ef05c1047000) (V 0x6a5091401b90259c04ae095f0598224ac0) (V 0x438016789c1a4438070651c184cc026900) (V 0x52801ad092be26cc059f092bc9b4826000)) (B (V 0x708d101415a8467804b009a949c2043c00) (V 0x3a201c2656f844b007095145052c007080) (V 0x70ad1c2a4f7824c8070a5129019f826800) (V 0x70bd0d809b7e270b040201c2c568004b00) (V 0x4b309c325c3244b005a30982491a046400) (V 0x70dd1b308ee806b405dc111f0582a25580) (V 0x4c2010e01bc0270e04b4095401c3843f00) (V 0x4b4818309c3e43c006ae09c3c524846780)) (B (V 0x6cf096988ea027100630112d4947847000) (V 0x711d11b85b4e256403c001c445b8024a40) (V 0x44711c4a56a02460060f09a1092d805a00) (V 0x53411c4e52de271306e408c601c4c47120) (V 0x714d12e09aa0257804b1819b496c844b00) (V 0x40b116a899be243806f609c544f1845e80) (V 0x716d168052e406ae05ab092205b1227140) (V 0x6f6092d813380717049511ba09a2823700)) (B (V 0x360019981c6244080672096b0922847100) (V 0x719d19c8924845ac05cd112ec9c6446b40) (V 0x71ad0f001c6a471a045c1185496b824b00) (V 0x48311b589c6e44bc057811adc8ec406a00) (V 0x61809c724f284672071c512f01c7044800) (V 0x514010385878471d04bd815905ac024bc0) (V 0x4bf09b28986623cc06f909b909260471c0) (V 0x71fd16c892fc061806dd08f0096c8271e0)) (B (V 0x693092fc19e626e0033c09c805c8044800) (V 0x4bf01bd895a844c006b409848124845a00) (V 0x57c11c8a5306269006c008f30587226680) (V 0x61e093089c8e4540045111c8c5bda23f00) (V 0x4c3090e09c924478072451be48e1007200) (V 0x725d1a588f00272505b7092fc1c9446cc0) (V 0x7080931095e0461e04c381c9859ff03c00) (V 0x3d011ae09c9e4438056a016d0120047260)) (B (V 0x62711ca252fc05b8070a090505ca047200) (V 0x6bc08f301ca646c004c609ca4539844500) (V 0x41401bd09a7024c605b901810529046180) (V 0x6c9098908dc0272b072b5131c9c0825b80) (V 0x5bd092485896272c04a5115005bd824800) (V 0x44401cb65c202348072d51cb4520c067c0) (V 0x702096f89326272e0591111b81580472c0) (V 0x6fe091585cbe469c03cc0189c9cbc44c80)) (B (V 0x4cb09bd8951804c8073051b00906845800) (V 0x4ec11c08932c06e4073150f5057e846240) (V 0x6e008f301cca4528048401cc85cc844c80) (V 0x456016a8181e04cc073351c208f5846c00) (V 0x734d1c08933625a0054c113349cd047300) (V 0x735d12385710273503cc099c81bc823c00) (V 0x3d401c30986044ce0736513b0533206900) (V 0x737d1b4891b845c407375133818ba27360)) (B (V 0x63008e009b962738049201ce0571823c00) (V 0x4d10989c1ce644c8053c11aa09342270e0) (V 0x63011a408cf0073a071c093449ab805a00) (V 0x5c9093441cee45ee04d2097209c5224d00) (V 0x4bf01cf25cf2436005e811be4918047380) (V 0x73dd1728934e2690073d51080572006c00) (V 0x627113509c20273e039c09cf856c844c80) (V 0x41a01ab8973024d4073f51c20920004e00))) (B (B (V 0x5cd098d893562702074050e101c0227000) (V 0x72209358968045cc046e018c05c8224d40) (V 0x4d7097389d0a4414074251d084f7847400) (V 0x743d1c3891b8074304b0012905c9226180) (V 0x744d135c15604726044c018e49bc223c00) (V 0x3de01a689c702480074551740909847440) (V 0x63c09d1a536625c80719091d05d1845e80) (V 0x65410d209b60274704da09c00951844a40)) (B (V 0x4db09d2258f62460057c11d20536807400) (V 0x63b11b608f7805a00749513681c6225d00) (V 0x594112485cb0274a041d017509d2844d80) (V 0x49011c209c9e23d8074b5168051e8474a0) (V 0x74cd14a011940708074c512b053b007480) (V 0x642093681d36474d03e411d345ba224200) (V 0x4de819089680449806bd09d38537a25000) (V 0x5d701d3e4f7826e406a408f905d3c474e0)) (B (V 0x750d11a85cb624f804e009d405b8024800) (V 0x49b117689b0024e0064509c8c8f3007500) (V 0x72909d4a538626f605db08fc0192847500) (V 0x723092c05770267204e181b00991a23e80) (V 0x2d011d525d5244da06e4095f0538a26300) (V 0x735097a0538c05dc07010938c9d5447540) (V 0x756d0f9017a0466004e409aa4977004e00) (V 0x4e301cb09aae242c05a011d5c539227560)) (B (V 0x72609d624e8027580646812905ad005c00) (V 0x5e1092005d66471c04b4113b01ce824380) (V 0x4e709ba09d6a43e8068101d6850bc07580) (V 0x64e09540539e275b0654112fc165846480) (V 0x6ec090c85d72475c03de01d705d7044e00) (V 0x4c311bd8942844e6075d51d7451d045400) (V 0x5e509d7a51b805be075e50fb05cf226e00) (V 0x6b3093a41d7e45dc043511d7c5c7a24800)) (B (V 0x4a4017989c7024ea0760517104ea027400) (V 0x6cf09d8653ae276105e7091d057a047600) (V 0x654093b0957c06f604da81d885d8843600) (V 0x3f0117b85cb02480076351600533807080) (V 0x6ff09ce090bc05e80764513081d9046900) (V 0x74708fa01d964654043801d9455c044ec0) (V 0x4bf118605c4624ec051011d9853ba27640) (V 0x72309d9e4fc006f00740090081d9c45e80)) (B (V 0x5eb013b01da24768048c1168056f844e00) (V 0x43801da659e04370073809da453c226540) (V 0x6bd093b01338476a076a513c497b826c00) (V 0x76bd12805758471c03f411cfc9dac44ec0) (V 0x4c811db257c02438071709af493c205a00) (V 0x59011db651f8476d061810ea01d22276c0) (V 0x6db093085cb625f004a4019749db844f00) (V 0x4f5097c89d4024da076f51c5c8d2006b80)) (B (V 0x65b81c2093d406d80564113d49dc046000) (V 0x75008f7817d0272c04f609dc45dc443f00) (V 0x3f001ca8998624b0075309770108027700) (V 0x773d1b7893de25100773513dc995047720) (V 0x774d0fe05dd246c2044111c0096f844e00) (V 0x48311dd65dd644a405640198c93e0070c0) (V 0x776d1dda4fe847760690113d4187845f00) (V 0x4a4093e89d10277704f9815905ddc43f00)) (B (V 0x4fb0999898d843c0077851de053ea27700) (V 0x753097e8911607380779513ec97e827780) (V 0x77ad12901ba0066603fc119505de844600) (V 0x49201d4097e804fc05cd11d1c93f225f80) (V 0x5fd0990052d8477c077c50d809df047780) (V 0x759093f89bac057004fe09df4599804ec0) (V 0x3f0097e81dfa44fe075f09df84e1006600) (V 0x77fd19b093fe26cc05c4113f81ba827080))) (B (B (V 0x6c4812605488472204fe01e005e0044000) (V 0x3e801e065e064438071a096c0536847000) (V 0x782d1e0a5404060005f1012205e0847440) (V 0x783d0f301b4e278304c511998168045000) (V 0x4c201e125d902502060309d34912846c00) (V 0x62711e164ea027850762092c05e1444b00) (V 0x605091285e1a4786048d116b05c7a24f80) (V 0x4e011b5899ce2400071409bc0940a07300)) (B (V 0x6f309818936845e8078851410181007800) (V 0x789d13385d5e2710037201e2459c845040) (V 0x4bf11e2a58202438078a519d4941a26000) (V 0x57811e2e52c0078b078b50ff019da278a0) (V 0x6558141c1e324608050809d749a4044200) (V 0x502812009d2e2508078d519505018478c0) (V 0x73809d888f7827500609014249e38478c0) (V 0x71c0934056c8466604a411e3c5dc023f00)) (B (V 0x40811d889e42450a067b09830942806e00) (V 0x75909ce0942e25dc06e0090e01e4446f00) (V 0x792d0e609bf02792050b81e4854b844800) (V 0x45311e4e5dae250a05cc11e4c543226780) (V 0x794d19f88f78079407038129059a046000) (V 0x5941143419ec06e004dd118409da8250c0) (V 0x49201cb09e5a4360076209c80943a27940) (V 0x797d183813b046b406810943c984827380)) (B (V 0x798d14409da6279803c0097705de225100) (V 0x51109d8896084510077709d4c8f3006100) (V 0x52801c08937847200743090201e6846780) (V 0x79bd11101e6e45a0051001e6c5d8824880) (V 0x5130985898604510065411e70503847980) (V 0x73509ba8944c06840617093405d6a279c0) (V 0x79ed13201860275e045911d509e7843c00) (V 0x40e01d889c202514077a094d0520c079e0)) (B (V 0x72c09dd093b0457807a05132058c047800) (V 0x5be010405e8647a1051609c20986a04380) (V 0x4b011a289ce6251605e411e88544007a00) (V 0x7a3d1e8e4de027a307a3512481e8c45800) (V 0x5dc114609bc625e804da018601e9045100) (V 0x4db11db09e9643f0068d09e945320472c0) (V 0x7a6d1878946407a607a651170568046e00) (V 0x7a7d12901e0027a7038401cc09a3a25180)) (B (V 0x453019c85880251a07a851ea0546a25400) (V 0x5e811878546e27a90690110505d8827500) (V 0x776094709a462618051c09dd49bda25100) (V 0x51d098889d4e23c0078c09eac505007080) (V 0x6f909d88924807ac0540114401d0a27a80) (V 0x7add1478968007ad051d81a4c9e2a24100) (V 0x41811eba5eba44a407ae514a0116407ac0) (V 0x60c11ce09248062407af513b05ebc46900)) (B (V 0x74708e101ec2476204ec11ec057b845000) (V 0x4c801ec65a5e24b005d811ec453f046f40) (V 0x7b2d1eca5068469606fe093b05ec846200) (V 0x627012985ece47b30465117105c6825100) (V 0x52309c689e062418077109944148807000) (V 0x7b5d18a8936847b507b55148812c027b40) (V 0x654114909eda46fe03cc01e109d0024500) (V 0x4ab11a7097a0452207b751edc539846180)) (B (V 0x62d09ee25194077a079808f009ee046c00) (V 0x7b9d14881c802540052609c0c9ee445240) (V 0x526818b89c16252605e801e00906807380) (V 0x78c09eee549e2774062f08fc09e5a27ba0) (V 0x6b41136858c02740052809e98195043c00) (V 0x38409ef65e6e252806fb818b0149a069c0) (V 0x777097e8536045a007be514a01e7827bc0) (V 0x79708fd01a8e27bf04ec01efc575845280))) (B (B (V 0x50711d209f02446e062701f0050e027800) (V 0x7c1d1c08108006ae06a5094ac9f0446300) (V 0x550014ac1da62770052c095305f0845280) (V 0x4bf01f0e5f0e4410072909f0c51b847c20) (V 0x6a8097a054b6278007c4512c058d826900) (V 0x7c5d11b85c3e2764042411e609f1444800) (V 0x52f09f1a53b0052e07c651d6493b006300) (V 0x63909e00942046a807a6090501d4027080)) (B (V 0x7a9094c09d76263803de01cb09f2045200) (V 0x4c8115e01e50252e078f098c0509847c80) (V 0x7cad1e7894ac07ca063b094c4999847c80) (V 0x6ae094c417e8472c04e011dbc9c5223600) (V 0x41a01a941f3244ba07cc518f094ca27c80) (V 0x71709e7891d045c00723014cc9cc827cc0) (V 0x7ced0f009e9626ae052201f3857b845100) (V 0x53509d889d6024ec055811c5c94d007ce0)) (B (V 0x7d0d1e788f0027d00735091b81f4046400) (V 0x641093805eae27d10534019009aca24d00) (V 0x46e01f4a5e60242007b009f4853b045a00) (V 0x6e011560532007d306bd114dc990007d20) (V 0x7a1092fc19984762042c11f505f5045300) (V 0x53881ea09910247407ad09ce094e226400) (V 0x57c01de894e627d606b7090901c7a27400) (V 0x7d7d14e89f5e45a00514119505f5c45340)) (B (V 0x4bf119189f6244c807d851e308d8007d00) (V 0x6ba09f6653f047d90645013681f6446900) (V 0x7dad11e8592027da053b81a405cf824200) (V 0x3f009cf89734053407db51920942847da0) (V 0x7dcd1ec094f405280764094f49f7047d80) (V 0x7ddd10b01ef027dd041409f74592824b00) (V 0x53881f7a5ee624e005b411af4945047500) (V 0x7dfd1c989068078c0785094fc9a6a05a00)) (B (V 0x564115009b00479804f5119309f4104800) (V 0x54109b009f86443007e151f8452fc07e00) (V 0x79e096801200472607bc09290193827e00) (V 0x690115089f0e26c0043201ea09e6825400) (V 0x4f011ed09860454006c309f90550a26400) (V 0x64f01f965506074407c508d201bd8478c0) (V 0x7e6d13b01cb62650054409f985b1225400) (V 0x480019489f9e44ec07e751f9c4f6026600)) (B (V 0x7c8098c0551627e80618115149fa046e00) (V 0x77d0944055a847e904c911fa45dc024380) (V 0x3f409c5c1e96248006e411950951807e80) (V 0x7ebd1fae551e265406c4813801fac47ea0) (V 0x7ecd10e05fb247ec05460195056a804e00) (V 0x54909e409d4024b005f011fb4521847ec0) (V 0x62711fba5008079e07b3095249f3825400) (V 0x659091b81fbe4770054a097701fbc45480)) (B (V 0x4da01ee899c8443807cb09cd4952a27e00) (V 0x7c509968918026ba07f15152c996827740) (V 0x7ce095309ef02750038401f149fc845400) (V 0x52811de0997024fc078609b3c94e205a00) (V 0x65d09fd2553627f4073a090e0190847f00) (V 0x660110e09fd64654054d81ea09f0224800) (V 0x54f095c05f162546079b09eb490f847f40) (V 0x7f7d1ef091b807f705dc1153c9cf227f60)) (B (V 0x7af0953c19780618055009fe05e2a24000) (V 0x3de01fe65fe6455006d509810554227500) (V 0x7d109fea539845e807fa512305d1007f80) (V 0x7d9090e01fee47bc055209cfc95d8454c0) (V 0x43809ff25d062508066309b00541c06c00) (V 0x75f09b3c110847fd07fd515181ff446600) (V 0x659015509b6627fe04f8019909ff844b00) (V 0x52b11ffe5ffe4360074409e3c94b847900))))
private def pmC4 : T8 := (B (B (B (V 0x7c509720554e078006db09554988048000) (V 0x769815541e4e2801044411b6c9d4005540) (V 0x55681d889800455607d109f44906826400) (V 0x56a01ed8955e27440803511105f6826d80) (V 0x74909080a012466804ec12010601045100) (V 0x559098605b7e2534080551f2c90e008040) (V 0x78c0a01a556626de060c11338201847500) (V 0x807d156894a02807046e0201c5f4024400)) (B (V 0x44811e60a0224558080851590156a28000) (V 0x7e90a0265464066c07e9093b05b8a26e00) (V 0x654110e01f5627a604dd1202858c044980) (V 0x55c818d8602e455c066d0202c532007a80) (V 0x80cd20324ea0276807df094a0603046600) (V 0x67109578a0364654051d118005d4225580) (V 0x55f09f389f1023e806e709f809368080c0) (V 0x6db117a0557e280f07940924819c8280e0)) (B (V 0x810d15809fb62810044a01ec49b9005400) (V 0x49b1204659c80510070811d4c958225700) (V 0x67509ba89374081207e908fc0a04848100) (V 0x7ee0958419e0467405341204c5eda24e00) (V 0x561019c81bd84498081452050513847300) (V 0x7cb09e60958e281504ec094a0605448140) (V 0x816d138859e027d0056409998205844200) (V 0x3c00205e605e456407f2099e0926c07980)) (B (V 0x693120625596267807ee095841d3806c00) (V 0x7e808ea09fb0269005100206458d845640) (V 0x4e711f809bc62564067b0a068559a27800) (V 0x81bd1d6410e006f0081b5159c9de826680) (V 0x67d093b01f80281c0498017705e8025600) (V 0x568820765d7e2450081d51bcc94c847bc0) (V 0x81ed19f894a0481e077d094405518081c0) (V 0x6f6094d85ffe281f04541207c607c44380)) (B (V 0x53711a405a00251006e011fb0952a06000) (V 0x68109d8890e027bc0821510e0208448200) (V 0x7b3095b0a08a4540056a02088608845680) (V 0x56d09a089ffe256a06f909e008fa028220) (V 0x78309f6894400762060401290609048200) (V 0x70811584192847e0054911ecc9bea24500) (V 0x3a801ea0a09a44f8082651a1095ba26f00) (V 0x827d1bf09488467c0827512e81ff228260)) (B (V 0x7ac09160589c082805700a0a0580045400) (V 0x57109e18a01024a4068709fe095ba08280) (V 0x7f50a0aa515807e006ff095c01f3225a00) (V 0x689095c89f8027e804920165060ac45000) (V 0x57309db0a0b2443807bc0a0b052a848280) (V 0x702099c815cc07ec082d515cc988046300) (V 0x82ed11b81e3027ee045c120b85dba25700) (V 0x53882008966844ec082f51dc0151846880)) (B (V 0x5dc020c255d6270207e908fc09fe028200) (V 0x78f095d8a040268c04500a0c45f0225700) (V 0x540118c060462576083251950517008300) (V 0x81309fc893d846c0068f095cc1c1a28320) (V 0x708c15e09a402834057781fa4a01823c00) (V 0x41409c209ce045760835519a01428476c0) (V 0x836d1e48929006580769815e4a03a28340) (V 0x837d0f0020de4708055511ffc9a4005780)) (B (V 0x57a820e260602528051009f14951848300) (V 0x7bc0a0e6518848390839512c05de226900) (V 0x695095881f262776055011a401ae845100) (V 0x4380a0ee5e60246007dd0a0ec55f006e40) (V 0x83cd168055f6283c081b095f01a5827800) (V 0x83dd15005c3e283d046501b30602a25100) (V 0x510120fa57e844a4083e51f7494a046900) (V 0x654120fe55fc07f806a51119060fc483e0))) (B (B (V 0x840d15f021024618055511a40605825000) (V 0x580818c060102580071c1204c8e7008400) (V 0x71409e00960628420630116049e7827080) (V 0x843d10e09a68084305820a10c610c44500) (V 0x468121125b304520084451a7092fc07e80) (V 0x845d2028960e252807a109608211447e00) (V 0x717111801f2027ce04b6020109a7825800) (V 0x5850a0589ffe257c069f09c38161227980)) (B (V 0x7ae81f208fc008480848514005c6226800) (V 0x5a0014a01e1e2849058609a80a08a24b00) (V 0x51001c68a12a4468084a51e90961a28480) (V 0x7a709a8892f047f8084b514d0599847800) (V 0x82a096209fb6271a03fc09ff0a13045700) (V 0x58909e2899084510071882134562006400) (V 0x668120589588484e084e50f3020a0284c0) (V 0x80309628a13e463005460207c968025880)) (B (V 0x4bf11860614244ec08505214051a806c00) (V 0x78f09c809626085106a7094c0614448500) (V 0x852d162c16c8485204a40a148614844600) (V 0x46e0214e614e449807b401770163228520) (V 0x83409f8093c406a8072309634a05827800) (V 0x81f091c05e7807d0058e09ad05aa8257c0) (V 0x58f0a15a615a458e06a90215852fc07800) (V 0x7260a15e508028570794094401d8845a00)) (B (V 0x624110e0a1624858058981ab09fe225800) (V 0x59109f609c8c04380859520ac959048580) (V 0x8340996056440678085a51644983848580) (V 0x75011638216e479403cc0a07ca0e825280) (V 0x50a021725a900592085c51ca4948846a00) (V 0x65c11ed8964e285d081f091d05caa285c0) (V 0x6db11650a0d026b0055c11c20617844800) (V 0x595096f81e6e259407b90a17c51b8085e0)) (B (V 0x860d1ff891b828600678116501f8028400) (V 0x861d16589ad0272c059582184614303c00) (V 0x474020589ef0257c06811190055c047e00) (V 0x863d1e14152406b4082a09320610027e00) (V 0x864d11d021924864054011ef096f845900) (V 0x46e02196606025980654121945450472c0) (V 0x866d1cc890e026e0086651590611226900) (V 0x618115185cce27bc059a09ae0a19c45940)) (B (V 0x59b0a0e89fa023c008400a1a0566808600) (V 0x869d1ae8966e282806d5113b0186008680) (V 0x86ad13801e962816047a01cd49fda25980) (V 0x59d0a1ae5af0259a08340a0a0933846b80) (V 0x5400a1b2562607f207c50913020e226900) (V 0x8430932020d026bc0519121b461b4459c0) (V 0x546018605ce6259e08250a10091f847b00) (V 0x8310a0e894b8473806bd0167ca03a27e00)) (B (V 0x845095a85b00281804d1121c05eaa24800) (V 0x480121c661c64514087151440950008700) (V 0x717020d095f046b80872515cc1ce007e80) (V 0x73e092005ffe287305a001fc09b0824c80) (V 0x55f11cf8a1d2451006c309eb495a848700) (V 0x875d21d64e10083407f40968ca1d446c00) (V 0x6c50965c21da473e057c11b109d8845580) (V 0x56401ce061de444007410a1dc569227a80)) (B (V 0x878d1b08169628780735113081b1828700) (V 0x879d14785fe0287904200a1e45bd845a00) (V 0x4d71201099c845a608580a1e8569205a00) (V 0x6bd01b00569e2834082d092001ed227c80) (V 0x87cd16a09ab8461805a7821f061f045a00) (V 0x4b0099e061f644a4087d521f450e028200) (V 0x85e0a1fa56a4087e05be014d061f8487c0) (V 0x7c5016a41abc080405aa09a4061fc44600))) (B (B (V 0x46e022025ee625aa081f09b30936848000) (V 0x6db120d096ae26300881516aca20447440) (V 0x882d0f60a0d02882057c12208590005280) (V 0x5ad0a20e5c0845ac062c1207c94d008820) (V 0x85e09c2052284738088451440218a26c00) (V 0x6d1096b8a0ee288504da01b30221445ac0) (V 0x5af0a21a60462480075011b9053c408840) (V 0x887d1b4896b607bc0887515e0575848280)) (B (V 0x69f116bc22224800048802220619824800) (V 0x56a01d409920456408895222456c226300) (V 0x6d50a22a5260088a088a51040a22848880) (V 0x82a096c89d8845dc056111f80a22c45b20) (V 0x54011980623245b2070812230523008880) (V 0x88dd205896ce283406901136821a227bc0) (V 0x80c095a85b5807e00519022385d5224800) (V 0x3e409f18a1b025b2085b09b6096d227500)) (B (V 0x86109d3416d406d80890515f05d8848800) (V 0x891d10e01bd8484805b60a10c981005400) (V 0x5b68224a61c0243806db0a18496da28900) (V 0x7cb0a24e5248489306c0116dca04026d80) (V 0x654015e06252482a05b809770625045a00) (V 0x5b90a188a2564490089551cc052fc07ec0) (V 0x75781b7892c02896085e096e01b7827500) (V 0x897d1398625e485404200207ca1c025b80)) (B (V 0x5bb0a262578845b2084909fb096ea26400) (V 0x65412266558406c007d009250626448340) (V 0x89ad14a021c626e004e9120d4a1d225b80) (V 0x5bb01a405fe00540089b51d7c91f8089a0) (V 0x8520a27256f6289c06e3096f49ab847e00) (V 0x762095805b9027d005be0a2745de843f00) (V 0x42409b0061f625be082809b8015f0089c0) (V 0x81c0a27e530806e4089f516c8227c489e0)) (B (V 0x866090e0a2824762054601ef01b9825800) (V 0x59b122865f5e25be05dc02284565048720) (V 0x8400a178924808a208a2513b0628846000) (V 0x6e9097041fe028a305c209a405c0e05280) (V 0x4ec021b8a166248807da0a29055a047500) (V 0x882094a0970e282808a5515305ba828a40) (V 0x78c117109da6285e049c12080a29845a00) (V 0x5731229e5ba804ec08670a29c54dc06e80)) (B (V 0x6ed0a2a25600470806f01126022a048a00) (V 0x7df09718a22026ec05b201d8822a445c40) (V 0x5a011b5822aa454008aa520c48ea008a80) (V 0x72311ff8971c084006b4114f061c027680) (V 0x88b09368168028ac0591121f4a2b044800) (V 0x492022b65dbe25c8080109bc0972228ac0) (V 0x8aed20a0972625e8084b09724a17827d00) (V 0x8afd128062be48af0483022bc5bc825100)) (B (V 0x57011f909f3805ca06f309c20572208a00) (V 0x8b1d2178928848b1083a095a81dca26e00) (V 0x5f411730a1f6287005cb819805f9a24e00) (V 0x55811bd8622e243808910a1fc973228200) (V 0x7e909bd893d408b408b45173499c808b00) (V 0x8b5d173422d646e404600a1c0a0c025cc0) (V 0x5cd022da5ae845ce077709fa495f046f00) (V 0x6f90a220951848b708b750f00202828400)) (B (V 0x8b8d15606220267805d00a2e05de225a00) (V 0x4a409be8a25e25d008340a2e4529006900) (V 0x84309de896a8487005dc01734223828b80) (V 0x8700951857a0083005d1822ec62ec44a00) (V 0x4a812158a1b024ec08bc51bf096b047e00) (V 0x8bdd22f6544006f4077d095f05fc228bc0) (V 0x8bed129022fa47bc05a911df49bf825d00) (V 0x54601fe01ef045d406ff09fb013f848be0))) (B (B (V 0x6e412302529808c008c051650630046000) (V 0x690113b0226e28c105a911950630445c40) (V 0x5d70a30a5b30442008c252308575808280) (V 0x87309bf81680478008a2097581b0048c20) (V 0x8c4d1680631248a303cc02224a05825000) (V 0x5b0120589c1025d6078511e0c976227000) (V 0x70301d88576408c608c6512b05c2048c40) (V 0x781816c8231e4690056412260a31c44f80)) (B (V 0x5da81800632245da08c851fa010e028c00) (V 0x88e0a326541047f806cc1176ca14228100) (V 0x7fd0977099e04786058012328625224b00) (V 0x4b01232e632e457c073511c2095a808ca0) (V 0x8a30a33257762680088b090e0224a28c80) (V 0x798112c05fcc08cd05dd8233457e805dc0) (V 0x507121e8a12025d6070b0a274977a27380) (V 0x8cfd1e3092c0081c08cf51680633c46400)) (B (V 0x6b4115c01e3628d0055511ab8234045c00) (V 0x5da82008a34643f008d15234455a848700) (V 0x84c099e0563848d20738117849c3828d00) (V 0x8b109658634e48d304b001e3c9e7845dc0) (V 0x5e30a3525c40255008130235053b007000) (V 0x5640a29896c848d508af09290235446c00) (V 0x89d0942861c6270805e382358635845400) (V 0x5e509c489bd845e2085e0a01c918028700)) (B (V 0x8d8d236255180792071309794a2aa28d00) (V 0x8d9d15f01b58086c050d11e00636444b00) (V 0x4380236a636a45e608da517a0179a27f80) (V 0x8dbd2280979e271407801179c9e5a28da0) (V 0x798091302372482805a1122749ab845100) (V 0x5e909e60a2ce258007170a22097a008dc0) (V 0x89d0a2389020285e08a2097a01d8847100) (V 0x717015c0616026cc05e801ad0637c45e80)) (B (V 0x4ec0a382638244b00777022b0971048c00) (V 0x8e1d1a8056a408e10831094405c6828e00) (V 0x8e2d17a0225628e204bc120449ce045e80) (V 0x4c80238e59c845a008c10a19c97b225a00) (V 0x71d09e7895d8488808e4512f0630a28e00) (V 0x8e5d17b89cb0471c05ee0a394639445280) (V 0x5c711c78a39a44ec08160a0d092fc08400) (V 0x7bc1205897be28a00618117b8239c48880)) (B (V 0x8c0097c09b8048e805ef81e849f8044800) (V 0x4c0123a663a6457c08e951c20124828e80) (V 0x7a40a20897c40668082c8164063a847980) (V 0x80e80fc023ae48eb05f20a3ac5a4045f00) (V 0x5f101e605e8405f20690023b057ca28e80) (V 0x8edd22b091e027a408b709590632827200) (V 0x725097d0a076286004a409b3063b845e80) (V 0x5f50a3be63be44b0089d09e9c965c08ee0)) (B (V 0x8f0d1c989660488208f0517a0187847800) (V 0x7aa096f8610028700438023c463c445100) (V 0x5c811a401c9805f408ca0a3c856f847200) (V 0x6c012310944008f3088d09140a3cc48880) (V 0x7b0117dc23d2461805f80a2f0a08a25f00) (V 0x5f881c98231e256407ad0a3d4531848f40) (V 0x8250a31096f84840072b09290a3d848700) (V 0x8f7d17e89cb028f705fa0a3dc5d8844800)) (B (V 0x41a023e261f625fa08f8519f055f007800) (V 0x8ac09c2055b8472c08f9517e81fa048f80) (V 0x8c9093205d8848fa05f5822909cb825f80) (V 0x5fd0a3ee63ee4510069c121c097f227bc0) (V 0x8d60a3f2532008b206f9117f4a3f046e00) (V 0x6e41151823f648fd055801890630025700) (V 0x5ac02328a0e804c808dc0a3f8548848fc0) (V 0x7b609b0057fe287008ff5171059c8078c0))) (B (B (V 0x900d14886376282a04cc12130a40046000) (V 0x4ec0a260968025b009015240457fa07300) (V 0x7350a40a580627b60902512c0221a29000) (V 0x8c109680640e46900522020bca40c46000) (V 0x5d711cd89ef045b208d609ee4933849000) (V 0x87c0a416580c08ac07350180c9b9009040) (V 0x747115f01ce0290605dc12418641843c00) (V 0x4c801ef0a41e45ac080201c38181229060)) (B (V 0x908d1fb814a04708085509814a35828800) (V 0x8e709340638e27bc05cd1222c9ce826000) (V 0x6070a338a42a460605ee0242854a008400) (V 0x8e80a35890e00834090b514ac242c47380) (V 0x69011820a34628c005be01b005f0226000) (V 0x52b12370a43644c8090d51ef0575847bc0) (V 0x85b09860180c090e0884095e05cf828700) (V 0x8e5098241c20490f04d41243c643c46080)) (B (V 0x60a824425c08448008940a440570847000) (V 0x73f023289770491107c081350630a28340) (V 0x912d16c862202740057d11f14a17825e80) (V 0x60d098602300260c09135244c505008980) (V 0x7c80a22098362914074309830245047b00) (V 0x8ae094b85c980915057c0238c9ef044b00) (V 0x4800a3509f26256408d309d10983a29140) (V 0x8430a45e583c05e808dc09730645c48580)) (B (V 0x8ca09290219029180531123949ce806000) (V 0x5b20246664664610074709c5c184228800) (V 0x8c70a46a518028d608f7096505f3227400) (V 0x5a009848a2ce291b061209d10224025100) (V 0x61309d88647244d808e50a274984208200) (V 0x91dd1d2894ac08640848096801d28291c0) (V 0x91ed16086286273804ce0247863d226100) (V 0x6150a47e5c20460c07501247c566847480)) (B (V 0x74d0a1a897340920092051080a12a29000) (V 0x8f3098542486464005cd124845f4a25a00) (V 0x4bf01d38a3c02616086d0a394926027c80) (V 0x923d1f2c16e0492306e41185ca48c49220) (V 0x8f70986098d808ca060481ef0640024800) (V 0x4e011f805e784534092551d40986009240) (V 0x926d249a5866275007d70985423a029240) (V 0x89c09388249e48dc061981cb05bd845780)) (B (V 0x57c023e0a4a246180672024a0536829200) (V 0x7d5821489368092908d509790640026300) (V 0x753014d024aa4804061c09d50a46405800) (V 0x61c824ae5f6e24e009060a3a09630492a0) (V 0x81f11d5898762708092c51770598009280) (V 0x8570968064b648dc042c0a4b464b445e80) (V 0x61f0a4ba5d60261e092e51d40587807300) (V 0x71c12310987e292f0879090e01f7a292e0)) (B (V 0x7e0098809fb8475805a002460238225400) (V 0x6210992062ce261e09060a4c4538808700) (V 0x932d24ca529008a0075b097a063b828480) (V 0x8fc098781d7027e00591124cc643224e00) (V 0x4e602170a2a0262207e309a4017e848700) (V 0x87f0a4d6588e26e0093551500644829340) (V 0x91409200a4da48f005cd124d856f806180) (V 0x4ec0a4de63ee25280753024dc587807e00)) (B (V 0x7d011d8853a8493808cf09890244227400) (V 0x761097b85f9e2939062581d80a20826240) (V 0x6270a208a3f02438093a52184989a29380) (V 0x93bd1c20564408dc0798117605bd848a00) (V 0x93cd189c24f2493c048009f8024f046200) (V 0x627024f65d8805c4091b0a4f4538026900) (V 0x654124fa58a6293e0866093b0635227500) (V 0x8c1092c0a05847640601122c0a3a826240))) (B (B (V 0x62b09d881fb6262a09405250053b009000) (V 0x941d2506581047ec06f0116c821a228c40) (V 0x88b097a05da02866052b02304a45a24e00) (V 0x44c02428a50e45a009150995058b229420) (V 0x9060a51256c806c00944518b49fc229400) (V 0x7f2093b022e028fc062e0a1ac9da825400) (V 0x62e81de86184062e071c1251856c849440) (V 0x92109f8050e0294708f7098bca51c47080)) (B (V 0x76d098c0a52247e0063009db0a52045a00) (V 0x5d012526637e24f006540a40098c009480) (V 0x94ad1ae058c629060917095181db008c00) (V 0x92409758652e494b04da023dc9fda25a00) (V 0x54f124709b6045ee092a0a530568046000) (V 0x72c11fe097a00870094d513b02442294c0) (V 0x875098c01fd4077006340a250a0a046300) (V 0x5b201dc8a53e454c08e50a53c52c0294e0)) (B (V 0x950d254258d628ca065401540254049400) (V 0x951d18d89b084894063609e30654444e00) (V 0x4a40a54a649025e808c409c30551809500) (V 0x7fe0a54e58de276c0929098d8222007080) (V 0x8ff08fc024c028c005a0024409dd826300) (V 0x6390a1841ffe261e07770a34c97b849540) (V 0x9060a49092c007fe089d098e4a55847700) (V 0x738118e422bc0957055511de0a05846380)) (B (V 0x63902320a562446009585200498ea28400) (V 0x87f09dd816f84959091a098ec999849580) (V 0x738017e8656a495a04fc12490a4da25100) (V 0x63d09f381df0263c095b51ef058f007780) (V 0x6cc025725338295c08dc093b0241829580) (V 0x95dd17b865764660063d8246ca4ea25c00) (V 0x63f09c20643625a008070a49093f848700) (V 0x9360a41898ae095f06cc115606340295e0)) (B (V 0x960d16801c884960060c125805d8845000) (V 0x43802298a5864640096151c0057a0480a0) (V 0x92a0a02898484744096251904a21a29600) (V 0x963d14005ef047bc05400a58c5e0006300) (V 0x596025926592455807830a4b4990809600) (V 0x8e50a596540848d0080d0990824ea26c00) (V 0x78509910a2b0296605cd01770259846400) (V 0x6450a59e5fe044f809675259c555408f80)) (B (V 0x81009cc0591409680968515f01e1827e00) (V 0x8af09440249029240500023eca5a445a00) (V 0x646825aa57a02646088e0a454991a27800) (V 0x710122389878475009470941065ac496a0) (V 0x94809920a5b247800561125b0640226300) (V 0x61811e28a5b6464809300a02810e008dc0) (V 0x96ed22c89870488e078b097a01ef048c00) (V 0x753119289e28096f05e8025bc657704200)) (B (V 0x50812058a5c2464208b509e3097a049600) (V 0x8b9023b89584078c094a096d0650829700) (V 0x92d093b022562816064c0a3809d4045a00) (V 0x646825ce62e0264c0666025cc593229100) (V 0x9510a4189428492a08c40159063ca26e00) (V 0x75301938a5d6491405b911bc0606a26480) (V 0x4ec0a260a5da44800976525d8593808100) (V 0x977d19e05810492409775192c1e4829760)) (B (V 0x8f7098605e6048b8050a025e060d046400) (V 0x6510a4909e5024ec097952520984847800) (V 0x6e0123a0993e090607d11143062f829780) (V 0x97bd171025ee4794065209e6065ec46500) (V 0x5e801ce065f24652097c5227490e009780) (V 0x8220a5f65518293006b40186065f4481c0) (V 0x97ed15a85e60297e06540a5f865f845100) (V 0x51012530a07c0654094b09e50195007800))) (B (B (V 0x980d24d8975846780834117b8260049000) (V 0x981d1220a60649240561026045c8046540) (V 0x6271260a660a4654070801dd0595a29800) (V 0x8c70a60e544009830983517c05c5c07980) (V 0x6841180c258028a2063011e70a61045400) (V 0x5be0207c261644b008701261458c049840) (V 0x96309e7895c049860986519649d7848f00) (V 0x96509968a4c0278005141229ca0e846540)) (B (V 0x60f123289b58065a082b0a514995007800) (V 0x7a10a62657e049000989510e0256229880) (V 0x98ad1970a62a47a005d60262860b225a00) (V 0x52b01b8025a0265408ac0a4c0945848280) (V 0x98cd1d885860098c07a309974a63048a00) (V 0x8fc0997417a02948065e0a63464ea25100) (V 0x4ec0263a63940570098e51cb05720498c0) (V 0x98fd263e58d846e0083109770663c498e0)) (B (V 0x7f8114606436294a06600a0c49e9826000) (V 0x63312530a646460407a70a58095cc09240) (V 0x8340a64a54684888099251734240026900) (V 0x7a9095d862ce2993066181d40664c45e80) (V 0x6271265260d6251009270a400978849900) (V 0x96909c205986083409120998c9e7808ac0) (V 0x9560998c25b0299603c01265864f826600) (V 0x61e020585eb0266408d909ef0599227a80)) (B (V 0x7ad0a50899962908095a0945020d009900) (V 0x81301880666647ac06660a66462e225100) (V 0x63f11a40610045c8096f0a668529009980) (V 0x8bb0a66e55f0499b07ad0199825da299a0) (V 0x99cd18005d884798066842370a67045000) (V 0x4b00a568a58e266607e011bd059a2291c0) (V 0x8701267a573407a8099e515a82678499c0) (V 0x93209440267e48dc066a0a59c9a5846680)) (B (V 0x57c026826682461807b30a68059aa27800) (V 0x9a1d2100947809a108b38183061c047000) (V 0x7b5094a0a10629a2066c09ed0a5f826600) (V 0x66d0a68e647e245009a3525bc97a009a20) (V 0x9a4d1e7818b849a40762019b01bf849a00) (V 0x9a5d18c064de28c0052201ec06694466c0) (V 0x5d71269a5de8465409a652580960846c00) (V 0x6900269e57c409a709140949065c828400)) (B (V 0x97e095f0261627380615120d066a046600) (V 0x66f01ee89e004600096f0a3a0949849a80) (V 0x8eb0a49099c628340774119c4a6a849a80) (V 0x953099c89d0049ab05280a6ac66ac44b00) (V 0x528126b266b245e808ca09a70589c09a80) (V 0x96f0a08059ce27bc09ad519bc1f3849ac0) (V 0x84c094a0661629ae0673824f49c2005700) (V 0x61011e60661e25e807bf0a5bc977049480)) (B (V 0x98a0a6c251b8089809b0519d4a6c047800) (V 0x6ae019d426c6484c05f411ef0250a26740) (V 0x676826ca66ca4528084f0a6c859da29000) (V 0x96009f08990849b309b3513b09dc048e80) (V 0x990099e0a05849b40514024b49f2046300) (V 0x58b125f89e00467809840a6d4595606900) (V 0x76412028187849b609b65120026d848c00) (V 0x8f7098d8614e27bc05cd026dc664826780)) (B (V 0x67b09c2065e6257c09240a5b094b849b00) (V 0x9b9d252099ec08f406a8119eca6e449240) (V 0x9bad19501f180920063c12154a35a25200) (V 0x52e026ee659e25dc093609f20944029580) (V 0x76202358176007c80999099f4a6f048400) (V 0x992090e026f649bd0654126f45f2826780) (V 0x67f0a4a0a166267e072c1236499f209300) (V 0x97e0a62892e807bc09bf519f826fc47c80))) (B (B (V 0x73001a00a70249c0058e01f30a4ea26000) (V 0x6810a640a220451009c15216c9a0228d40) (V 0x9c2d1f389a040936086111a049ab849c00) (V 0x85e09770270e49c304ec0a400a70c45400) Z Z Z Z) Z Z Z Z Z Z Z))
private def mertC0 : T8 := (B (B (B (V 0x7cfdf3f7f020c0) (V 0x7ef9ebe7cfdf3e) (V 0x7cfdf3d7af9f3f) (V 0x78f5f3f7efdf3e) (V 0x80fdf3f7ef9ebc) (V 0x7af9ebd7af9fc0) (V 0x7cf5ebe7cf5ebd) (V 0x7efdf3f7f01fbe)) (B (V 0x7af9fbe7cfe03f) (V 0x78f5f3d7af5e3d) (V 0x7ef9ebc78f5e3c) (V 0x850603f7ef9f3f) (V 0x7cfe04183060c2) (V 0x78ede3d7af9ebe) (V 0x7af1dbb76e9dbc) (V 0x7cfdfbf7ef9ebd)) (B (V 0x7efdf3d7af9fbe) (V 0x7ef9ebc78f5f3f) (V 0x7f02041830603f) (V 0x80fdf3f7ef9fbf) (V 0x7f01fc081060c0) (V 0x78f1ebe7cf9fbf) (V 0x78ede3d7af9ebc) (V 0x76f1ebd7af1ebc)) (B (V 0x70e5cba74edd3b) (V 0x7af5e3b76e9cb8) (V 0x8301fbe7cfdf3d) (V 0x87122c4890e141) (V 0x810614387121c3) (V 0x7f020c080fdfc0) (V 0x7cf5f3e7cf9f3f) (V 0x7f01fbe7cfdfbe)) (B (V 0x7cfdf3e7cf5f3f) (V 0x7af9f3f7ef9fbe) (V 0x7af5e3d7af5e3d) (V 0x72e1cba74ede3d) (V 0x72e1c3972e1cb9) (V 0x7cf5e3b76e9cb9) (V 0x7af9fbe7cfdfbe) (V 0x78ede3d7af5e3d)) (B (V 0x7ef9ebd7af1ebc) (V 0x8506040810603f) (V 0x870e1c285060c2) (V 0x83060c2850e143) (V 0x7f01fc080fe041) (V 0x7f020c08101fbf) (V 0x7af5f3f7ef9fbf) (V 0x7cfdf3d7af9f3d)) (B (V 0x7ef9ebe7cf9ebe) (V 0x830a0c2850603f) (V 0x80fe04080fe041) (V 0x830203f7ef9fc0) (V 0x8101fc08106141) (V 0x7af9fc080fe040) (V 0x72e9dba74ede3d) (V 0x74e5c376ee1cb9)) (B (V 0x76f1dba74e5cba) (V 0x74edd3b76edd3b) (V 0x74e5d3972e9cba) (V 0x74edd3a74e9dba) (V 0x76f1e3b76f1dba) (V 0x76ede3b76f1e3b) (V 0x76f1dba74ede3b) (V 0x78edd3b76ede3b))) (B (B (V 0x7ef9fbe7cf5e3c) (V 0x7ef9ebd7af9f3f) (V 0x7ef9fbe7cf9fbf) (V 0x8506041830603f) (V 0x890e1c387121c2) (V 0x8b122458b1a2c4) (V 0x8d1a2c48916245) (V 0x8b163458b1a2c6)) (B (V 0x8d163458b12245) (V 0x8f1a3c68d1e346) (V 0x89163458b1a347) (V 0x8106142850a1c4) (V 0x7cfdf3f7ef9fc0) (V 0x7af1dbb76f1ebe) (V 0x7af9f3d7af9ebd) (V 0x7efe04080fdf3d)) (B (V 0x72e9dbc78f5f3f) (V 0x70ddc3972e9d39) (V 0x6ad9ab66cddc38) (V 0x6cd5b356ad1a35) (V 0x6ad1ab66cd9ab6) (V 0x6cd5ab468d5b35) (V 0x72e1bb76ee1bb6) (V 0x78eddbc78edd39)) (B (V 0x76ede3d7af1dbc) (V 0x7af9ebc78f5e3b) (V 0x7cfdfbf7ef9f3d) (V 0x7cf9ebe7cf5f3e) (V 0x76f1ebe7cfdfbe) (V 0x7af9f3d7af5e3b) (V 0x7af9ebe7cf5f3d) (V 0x7cf5e3c78ede3d)) (B (V 0x7cf9f3f7ef9ebe) (V 0x7efe03f7ef9ebe) (V 0x7ef9fbe7cfe03f) (V 0x8301fc0810603f) (V 0x8506143870a0c1) (V 0x83020c081060c2) (V 0x8106143870e141) (V 0x7af1ebe7cfe040)) (B (V 0x7af9ebd7af1ebd) (V 0x7efdfbf7ef9ebd) (V 0x7efe041830203f) (V 0x7af9ebe7cfdf3f) (V 0x850603f7efdf3d) (V 0x85060418306142) (V 0x7f01fc081060c2) (V 0x80fe03f7efe03f)) (B (V 0x81061418301fc0) (V 0x7f01fbf7f020c0) (V 0x81060c0810603f) (V 0x89121c3870a0c0) (V 0x8b1a2c489121c4) (V 0x870a1c4890e245) (V 0x870a141830a1c3) (V 0x890e143870a143)) (B (V 0x8916243870e244) (V 0x870e141830a1c4) (V 0x850e1428506143) (V 0x830a141830a1c2) (V 0x850a0c28506141) (V 0x850604183020c2) (V 0x7f0204183020c2) (V 0x78f5f3f7f01fbf))) (B (B (V 0x76f1ebd7af1e3c) (V 0x70e5d3972e5d3b) (V 0x78edd3b76e9cb8) (V 0x74e5d3a74eddbc) (V 0x74eddbc78eddba) (V 0x6eddc3972e1cba) (V 0x72e1c376eddc37) (V 0x70e5d3b76edd39)) (B (V 0x6ad9ab66cddc38) (V 0x68d5b356ad1a35) (V 0x66c98b264c99b4) (V 0x66c99b468cd933) (V 0x6ad5a3468d5a33) (V 0x68cd9b264cda35) (V 0x72e5c376ed9ab4) (V 0x74eddba74e5d39)) (B (V 0x78ede3b76e9cba) (V 0x76e9dba74ede3c) (V 0x76edd3b76f1e3b) (V 0x72e5d3b76ede3b) (V 0x76e9cb870e5c39) (V 0x78edd3a74e5d3b) (V 0x7ef9f3d7af1dbc) (V 0x7efdf3f7ef9f3f)) (B (V 0x7af9fc080fdf3f) (V 0x7cfdf3f7ef9ebd) (V 0x7af9ebe7cfdf3e) (V 0x7cf5f3f7ef9f3d) (V 0x80fdf3d7af5ebe) (V 0x850603f7f020c0) (V 0x83020c183020c2) (V 0x81060c2850a141)) (B (V 0x830603f7f01fc0) (V 0x830a0c08106041) (V 0x7f01fc080fe041) (V 0x78f5f3f7f01fbf) (V 0x7f01fbe7cf5ebc) (V 0x7f01fbf7efdf3f) (V 0x8106141830603f) (V 0x83020c183020c0)) (B (V 0x8d162c4890e141) (V 0x8f1e4478f1a2c6) (V 0x8f223c68d16347) (V 0x8b163478f1a3c7) (V 0x8d162458b122c5) (V 0x93224c8911e3c6) (V 0x91265499326549) (V 0x952e64b972a4c8)) (B (V 0x972a5cb972a4ca) (V 0x973264c993664b) (V 0x9326449932a5cb) (V 0x8f223c68d1e449) (V 0x89163468d1e447) (V 0x850e1438712244) (V 0x830a1c2850e1c2) (V 0x8712243870e141)) (B (V 0x8916243870e243) (V 0x87121c387121c4) (V 0x7cfdfc08106143) (V 0x7efdf3d7af9fbe) (V 0x7af9fbe7cf5f3f) (V 0x8101fbe7cfdf3d) (V 0x80fe0408106040) (V 0x7ef9fc081060c0))) (B (B (V 0x8106141830603f) (V 0x7af9f3f7f01fc0) (V 0x78f5f3e7cf5e3d) (V 0x7af9f3d7af1ebc) (V 0x7af5e3c78f5f3d) (V 0x72e9dbc78f5f3d) (V 0x78edd3972e5d39) (V 0x72e9dbc78f5e3c)) (B (V 0x6cddc3972e1c39) (V 0x66d1ab66cd9ab6) (V 0x68cd93366d19b3) (V 0x64c593264cda34) (V 0x62c183162c99b2) (V 0x68d19b468cd931) (V 0x6ed9ab66cd5ab4) (V 0x6ad9bb66cddb37)) (B (V 0x66c99b468d5ab5) (V 0x6ad19b468d1a33) (V 0x6cd5b356ad5ab5) (V 0x6cddbb870ddbb6) (V 0x66c99b366d1ab6) (V 0x68cd9b468cd933) (V 0x70e1bb66cd9ab4) (V 0x72e1bb76ee1bb8)) (B (V 0x70ddbb870ddc39) (V 0x6ad9bb870ddc38) (V 0x6ad1a356ad9b35) (V 0x68d5b356ad5a35) (V 0x70e5c376ed9ab4) (V 0x74e9cb972e9cb8) (V 0x72e9d3972e1cba) (V 0x6cd9bb870e5d39)) (B (V 0x74e5d3972e1bb6) (V 0x76e9cb972e1cba) (V 0x74e9cb972e9dbb) (V 0x7af9ebc78eddba) (V 0x7af9ebc78f1ebd) (V 0x7ef9ebc78ede3d) (V 0x7cfe04080fe03f) (V 0x7f0203f7ef9f3e)) (B (V 0x8102041830603f) (V 0x7cfdf3f7f020c0) (V 0x76f1ebe7cf9ebe) (V 0x74ede3d7af1dbb) (V 0x7af1dba74e5cba) (V 0x78ede3d7af5f3d) (V 0x76ede3b76f1dbc) (V 0x78ede3c78edd3b)) (B (V 0x7ef9f3e7cf5ebc) (V 0x7cf9ebe7cfe03f) (V 0x890e1418301fbe) (V 0x830a14387122c4) (V 0x8506141830a0c1) (V 0x8b121c4890e1c2) (V 0x8b162458b16345) (V 0x8f1a2c48916345)) (B (V 0x8d163468d1e447) (V 0x8b1a3478f1a2c6) (V 0x89122c48916245) (V 0x830a1c48916244) (V 0x850a1c28506041) (V 0x870a0c2850e142) (V 0x850e1438712243) (V 0x8f1a2c489121c2))) (B (B (V 0x8d1e4499322447) (V 0x8f223c78f1a346) (V 0x8d162c68d1e347) (V 0x91223c68d1a3c6) (V 0x850e2458b1a3c8) (V 0x80fe041830a0c2) (V 0x870a0c08106040) (V 0x830a1c48912243)) (B (V 0x80fe03f7efe041) (V 0x870a0c18301fc0) (V 0x8106142850e143) (V 0x7af9f3f7f01fc0) (V 0x7efdfbe7cf5f3d) (V 0x7ef9fbe7cf5f3f) (V 0x7cf5ebc78f5f3f) (V 0x850a0c080fdf3e)) (B (V 0x8b121c2850e1c2) (V 0x911e3458b16245) (V 0x93224c993223c8) (V 0x91264489126549) (V 0x911e3c89126448) (V 0x932654b972a4c8) (V 0x992e64b972a4c9) (V 0x912654b97325cc)) (B (V 0x8f223c68d1e448) (V 0x8f224478f22447) (V 0x95264499326447) (V 0x8d163478f224ca) (V 0x890e24489122c6) (V 0x8712243870a1c4) (V 0x81020c28506143) (V 0x7cf9ebe7cf9fc0)) (B (V 0x7cfe0418301fbe) (V 0x7ef9fbe7cf5f3e) (V 0x870a0c1830203f) (V 0x8506143870e243) (V 0x7cfdf3f7f020c2) (V 0x78f5ebd7af9ebe) (V 0x76e9d3b76f1ebc) (V 0x7af5ebe7cf5e3b)) (B (V 0x7cf9ebe7cfdf3d) (V 0x70e5d3b76f1ebe) (V 0x6ed9bb870e5c38) (V 0x68d5b376ed9b37) (V 0x68cda356ad5a34) (V 0x64c593162c99b4) (V 0x62c99b366c98b2) (V 0x66d1a3366c98b1)) (B (V 0x68d1ab66cd5a33) (V 0x68d5a356ad19b4) (V 0x6ad1ab468d5ab4) (V 0x70ddb356ad9ab5) (V 0x72e1bb66cddbb8) (V 0x74e5c3972e5c39) (V 0x74e5d3b76e9dba) (V 0x7af1ebd7af1dba)) (B (V 0x7f0203f7efdf3d) (V 0x7cf9fbe7cf5f3f) (V 0x850603f7ef9fbe) (V 0x7efe04081020c2) (V 0x7efe03f7f01fbf) (V 0x7af9fbf7f0203f) (V 0x76f1e3d7af5f3d) (V 0x76e9cba74edd3b))) (B (B (V 0x80fdf3e7cf5e3b) (V 0x850a14183020c0) (V 0x8b1624387121c2) (V 0x8b1a2c4890e245) (V 0x890e2448916245) (V 0x8f223c68d16244) (V 0x911e3478f1a347) (V 0x93223c891223c8)) (B (V 0x952654993224c9) (V 0x8f223c78f224ca) (V 0x932a54a9526447) (V 0x9b3664b972a549) (V 0x952e5ca952e64d) (V 0x91264478f224ca) (V 0x89163478f1e448) (V 0x830a1c489162c4)) (B (V 0x7af5f3f7efe041) (V 0x72e9dba74ede3d) (V 0x70e5d3a74edd39) (V 0x66d1a356ad9bb8) (V 0x6ad5b366cd5a33) (V 0x6ad19b264cda35) (V 0x64c593366d1a35) (V 0x64cd9b468cd932)) (B (V 0x62c18b060c58b2) (V 0x60c593366cd931) (V 0x5ebd82f5eb97b0) (V 0x5ab572e5cb572f) (V 0x58b56ae5cb572d) (V 0x54a94aa54ad62c) (V 0x509d4274ea14aa) (V 0x56a94a8509d428)) (B (V 0x54a552b56b15ab) (V 0x54a552b56a952a) (V 0x52a13a850a14aa) (V 0x54ad52952a9529) (V 0x54a542850a54aa) (V 0x56a952b56a94aa) (V 0x5cb96ac58ad52b) (V 0x58b562d5ab572e)) (B (V 0x5ab96ac58b16ac) (V 0x5cbd72d5ab56ad) (V 0x5ec17ae5cb56ae) (V 0x60bd72f5ebd72f) (V 0x5cbd72f5ec18b0) (V 0x5ec17af5eb97ae) (V 0x64c58b060bd82f) (V 0x62c582f5ec18b2)) (B (V 0x64c58b060bd831) (V 0x60bd72f5ec18b2) (V 0x62c98b060c5830) (V 0x62c582f5ec1831) (V 0x6cd5a3366cd931) (V 0x72e1bb76ed9ab6) (V 0x74edd3a74e5d39) (V 0x76e9d3972e1cba)) (B (V 0x74e9dba74edd3b) (V 0x70e5c3972e9dba) (V 0x76e9cb870ddc38) (V 0x76e9d3b76e9dbb) (V 0x7cf5e3b76e9d3b) (V 0x78f5f3d7af5ebe) (V 0x78edd3b76f1ebc) (V 0x7af1ebd7af9ebc))) (B (B (V 0x7af9f3d7af5f3d) (V 0x78f1dba74ede3d) (V 0x80fdf3d7af1dbc) (V 0x8d16243870a0c0) (V 0x8b1a3c8911e346) (V 0x8d1e3458b1a345) (V 0x890e24489122c6) (V 0x8d16243870a1c4)) (B (V 0x8f1a2c58b122c6) (V 0x93224478f1a347) (V 0x952a4ca9526549) (V 0x952e54b97325ca) (V 0x91224478f224ca) (V 0x8d163478f1e448) (V 0x8d1e3458b1a346) (V 0x972a4c891223c6)) (B (V 0x972a5ca952e54b) (V 0x9b325cb972e54b) (V 0x992e5cc993664d) (V 0x9d3a6ce9d3664c) (V 0xa3427d0a13e7ce) (V 0xa3428d2a54e951) (V 0xa3427d0a1468d1) (V 0xa13e84f9f42851)) (B (V 0xa34a8d0a1428d0) (V 0xa94ea53a74e951) (V 0xa94ea54a952ad4) (V 0xaf5ab55ab529d4) (V 0xa54a9d4a956b57) (V 0xa54ea53a7529d2) (V 0xa956a53a74a8d2) (V 0xa94e952a54ea54)) (B (V 0xa34a8d2a54e9d4) (V 0xa54ea53a74e951) (V 0xa34284f9f428d2) (V 0xa146952a54e951) (V 0x9d3e7ce9d3e7d0) (V 0x972e64d9b3a7ce) (V 0x992e64c992e64b) (V 0x9d3e74f9f3a6cc)) (B (V 0x9f427ce9d3e74e) (V 0x9d3e851a34284f) (V 0x9f3a7d0a1427ce) (V 0x9f428d0a13e74f) (V 0xa13e7cf9f3a7cf) (V 0x9f3a74d9b3a7d0) (V 0xa1427d0a13e74f) (V 0x9f3a7ce9d3e7d0)) (B (V 0x9b3a7d0a13e74f) (V 0x952e64d9b3a6cd) (V 0x932654b972e5ca) (V 0x972a4ca952a4c9) (V 0x97325ca952e64b) (V 0x992e64c993664b) (V 0x99366cd9b3a6cc) (V 0x972e54b97326cc)) (B (V 0x952e64c992e64b) (V 0x8d1e3478f224ca) (V 0x8b121c48916346) (V 0x8d162c58b1a345) (V 0x87122c68d1a2c6) (V 0x87121c4890e243) (V 0x870e142850e243) (V 0x87122458b121c3))) (B (B (V 0x850a1c28506143) (V 0x80fe04183020c2) (V 0x8106143870a0c0) (V 0x7cfe0418302040) (V 0x76f1dbc78f5ebe) (V 0x76f1e3b76eddbb) (V 0x72e1cba74e5d3b) (V 0x74e5c3870e5d39)) (B (V 0x78f5ebc78eddba) (V 0x76edd3972e9dbc) (V 0x7af9fbe7cf5e3b) (V 0x74e5d3b76ede3d) (V 0x72e1cba74e5d3a) (V 0x74e5c376ee1c39) (V 0x6eddc3972e5cba) (V 0x72e1bb870ddc37)) (B (V 0x72e9d3a74e5d39) (V 0x70e5cb972e9cb9) (V 0x6ad5a356ad9bb8) (V 0x6ed9ab66cddb35) (V 0x72e5cb870ddb37) (V 0x76f1dbb76e9cb9) (V 0x70e5d3b76e9d3b) (V 0x72e5c3870e1bb8)) (B (V 0x72e9dba74edd39) (V 0x74e5d3a74e5d39) (V 0x72e1c3972e1cba) (V 0x70e1cb870e5c39) (V 0x74edd3b76e9cb8) (V 0x6ee1c3972e9dba) (V 0x74e5d3972e1bb7) (V 0x72e1cb870e5cba)) (B (V 0x70e5d3972e5d39) (V 0x6ad9bb870e5cb8) (V 0x68d5a3468cda35) (V 0x70e1c376ed9ab4) (V 0x6cd9bb870e1cb8) (V 0x6ad5b356ad1ab6) (V 0x6ad9ab468cda35) (V 0x74e5c376ed9ab5)) (B (V 0x72e9cb870e5cba) (V 0x68d5b376eddc39) (V 0x66c99b366d1ab4) (V 0x64c593264cd933) (V 0x62c993162c99b2) (V 0x62c58b060c5831) (V 0x66c98b060c5931) (V 0x62c99b468cda33)) (B (V 0x64c98b060c18b1) (V 0x6ad1ab468cd9b2) (V 0x6cd5b376eddb35) (V 0x6ee1bb66cddb36) (V 0x6cddb366cddb37) (V 0x66d1a356ad9bb6) (V 0x62c583162c9933) (V 0x64c583162c98b1)) (B (V 0x68cda3366d19b2) (V 0x68d5ab468cda34) (V 0x66c98b264cd9b4) (V 0x68cda3366cd933) (V 0x66d19b264c99b4) (V 0x66d19b366cd933) (V 0x64c58b264c5933) (V 0x5ab572f5ec18b2))))
private def mertC1 : T8 := (B (B (B (V 0x5ab16ac58b572d) (V 0x60c582f5ebd72d) (V 0x64c593162c1830) (V 0x64cd93264cd9b2) (V 0x66c98b264c98b2) (V 0x66c99b264cd933) (V 0x66c993264cda33) (V 0x5cbd7b060c5933)) (B (V 0x60c17af5eb96ae) (V 0x66cd93366c98b0) (V 0x6ad19b264cd933) (V 0x6cddc376ed9ab5) (V 0x72e9cb870ddbb6) (V 0x6ed9bb76eddc39) (V 0x68d5ab468d5b37) (V 0x6ad19b366d19b4)) (B (V 0x6ad9b376ed9ab5) (V 0x66cda3366cda35) (V 0x62c18b264cd933) (V 0x5cbd83162c9931) (V 0x5cb96ae5cbd72e) (V 0x62c98b060bd7ae) (V 0x64c583162c5831) (V 0x6cd5a3366d19b2)) (B (V 0x6ad1ab56ad1ab6) (V 0x68cd9b468cda35) (V 0x6eddc376ed9ab4) (V 0x72e1cb870ddc37) (V 0x74edd3a74edd39) (V 0x74e9dba74e5d3a) (V 0x72e1cb870e5cba) (V 0x6ed9b376eddc39)) (B (V 0x6ed9ab66cddc37) (V 0x6ad1ab56ad9bb7) (V 0x6ad5ab66cddb35) (V 0x6cd9bb66cd5b35) (V 0x70e5d3972e1bb6) (V 0x6ed9bb870e5cb8) (V 0x6cddb356ad9bb7) (V 0x72e1bb66cd5ab6)) (B (V 0x72e9cba74e9d39) (V 0x74ede3b76e9cb9) (V 0x72e1cb972e1cba) (V 0x70e5cba74e5c39) (V 0x70e1cb870e5cb8) (V 0x6ad9bb66cd9bb8) (V 0x72e1bb66cd5a35) (V 0x78edd3a74e9cb9)) (B (V 0x7af1dba74eddbc) (V 0x76f1dbc78f1ebd) (V 0x7af9ebc78ede3b) (V 0x78edd3a74ede3d) (V 0x72e9d3b76e9dbc) (V 0x6eddc3870e5c39) (V 0x7af1dba74e5c37) (V 0x7af9fbe7cfdf3d)) (B (V 0x76f1e3d7af9ebd) (V 0x7af1ebd7af1e3b) (V 0x74ede3d7af5e3d) (V 0x7af5e3b76e9dba) (V 0x7cfe04080fdf3d) (V 0x7af9f3d7af9ebe) (V 0x7efdfc080fdf3d) (V 0x80fdfc0810603f))) (B (B (V 0x7cfe03f7f020c0) (V 0x7f01fc080fdf3e) (V 0x83020c080fdfbf) (V 0x7cfe0418306141) (V 0x7cf5f3d7af9fbe) (V 0x76ede3c78f5ebe) (V 0x74eddba74e5d3b) (V 0x72e5d3b76e9cba)) (B (V 0x74edd3972e5c39) (V 0x7cf5e3b76f1dba) (V 0x7cfdf3e7cfdf3e) (V 0x7f01fbe7cf5ebe) (V 0x850603f7efe03f) (V 0x870e24387121c2) (V 0x80fe0408106143) (V 0x7ef9f3f7f01fc0)) (B (V 0x850a0c080fe03f) (V 0x8712243870a0c2) (V 0x891624387121c3) (V 0x8f223c68d16244) (V 0x93264499322447) (V 0x952e64b972e549) (V 0x952654b97325ca) (V 0x932a4c9932a4ca)) (B (V 0x91264c99322449) (V 0x8f1e44993223c8) (V 0x932a4c8911e347) (V 0x912654993224c9) (V 0x972a5ca9526448) (V 0xa13e74d9b3264b) (V 0xa546951a3468d0) (V 0xa94e953a74a9d2)) (B (V 0xa34a9d3a74a9d4) (V 0xa34a953a74e951) (V 0xa952ad4a94e951) (V 0xa956a55ab529d4) (V 0xa7529d3a752ad4) (V 0xa546953a74a9d3) (V 0xa54e953a74a952) (V 0xa13e850a1428d2)) (B (V 0xa13e74f9f427d0) (V 0x9b3a7cf9f3a7d0) (V 0x973264c993664d) (V 0x952a5cc992e54b) (V 0x8f224ca952654a) (V 0x8d1a3c8911e347) (V 0x8b1a3c68d16346) (V 0x89163458b1a345)) (B (V 0x850e1c2850a1c4) (V 0x890e141830a1c2) (V 0x830a1c387121c4) (V 0x7cfdfc08106141) (V 0x7cf9fbe7cf5f3e) (V 0x74ede3d7af9fbe) (V 0x78f1e3b76edd3a) (V 0x76f1e3b76f1e3c)) (B (V 0x78edd3b76f1e3b) (V 0x7cf5ebc78f1ebc) (V 0x7af1dbc78f1ebe) (V 0x76f1dbb76f1e3d) (V 0x7cf5ebc78ede3b) (V 0x7efdf3f7f01fbe) (V 0x8301fc0810603f) (V 0x7f020c28506041))) (B (B (V 0x7ef9fbf7ef9fbf) (V 0x7cfe041830203f) (V 0x7ef9fbe7cf9fbe) (V 0x7af9f3d7af9fbf) (V 0x78f5e3c78ede3d) (V 0x7af9f3d7af1ebc) (V 0x7cf9fbe7cfdf3d) (V 0x7cf5e3d7af9fbe)) (B (V 0x80fdf3f7ef9ebe) (V 0x80fe0418302040) (V 0x80fe04183060c0) (V 0x7f01fbe7cf9fc0) (V 0x83020c080fdf3f) (V 0x7f020c1830a0c1) (V 0x7af5ebe7cfdf3f) (V 0x7efe03f7efdf3d)) (B (V 0x80fe041830203f) (V 0x80fe04183020c0) (V 0x87121c28506040) (V 0x87121c2850a143) (V 0x80fe0418306143) (V 0x7f01fbe7cfdfc0) (V 0x78f5f3e7cf5f3f) (V 0x76e9d3b76f1ebc)) (B (V 0x8101fbe7cf5e3b) (V 0x8301fbf7f020c0) (V 0x850e143870a0c1) (V 0x850e1428506142) (V 0x850e1c2850e1c2) (V 0x8f1a2c489121c2) (V 0x93223c8911e447) (V 0x972e54a9526449)) (B (V 0x992e5cc993664b) (V 0x993264b97325cc) (V 0x952e54b97325cc) (V 0x952e54b972a5ca) (V 0x952a4ca952654a) (V 0x8f223c891264ca) (V 0x932a4c891223c7) (V 0x99325cc992e549)) (B (V 0x93224c9932a5cc) (V 0x8f1a3478f22449) (V 0x952a4c8911e347) (V 0x9126549932a5ca) (V 0x932a4ca952a4c8) (V 0x9126549932a4c9) (V 0x912654993264c8) (V 0x932a4ca952a4c8)) (B (V 0x932a4c89126449) (V 0x912654a9526549) (V 0x89162c58b1a3c8) (V 0x8b1624387121c4) (V 0x911e4478f1a2c5) (V 0x91264c891224c8) (V 0x8b1a3c89126448) (V 0x8f1a3458b1a345)) (B (V 0x870e2458b16347) (V 0x8d162458b121c3) (V 0x9126448911e3c6) (V 0x93224478f223c8) (V 0x99325cc992e549) (V 0x9d3674d9b326cc) (V 0x9b3a7d0a13e7ce) (V 0x9d3674d9b326cd))) (B (B (V 0xa14684f9f3e7ce) (V 0x9f428d0a1427d0) (V 0x992e64d9b3a74f) (V 0x972a5cb97325cc) (V 0x992e5cc992e54b) (V 0x99326cc99325cc) (V 0x9326449932a5cc) (V 0x8b1a2c68d1e449)) (B (V 0x911e3478f1a2c5) (V 0x8b1a3c8911e3c8) (V 0x89163478f1e345) (V 0x8b1a3c78f1a2c4) (V 0x8d1e448911e345) (V 0x87122458b122c6) (V 0x850a143870a143) (V 0x8d162458b121c2)) (B (V 0x8f1a3458b1a3c6) (V 0x93264478f1a3c7) (V 0x8f22449932a549) (V 0x8d1e3458b16347) (V 0x8d163478f223c6) (V 0x8b1a2c58b122c6) (V 0x8d162c68d1e345) (V 0x89122c68d1a2c6)) (B (V 0x850a0c2850e244) (V 0x891624387121c2) (V 0x83020c2850e244) (V 0x850603f7f02041) (V 0x7af9fc081020c2) (V 0x72e9dbc78f5f3d) (V 0x76f1dbb76edd39) (V 0x6eddbb870e5d3b)) (B (V 0x70e1cb870ddb37) (V 0x68d5b376ed9bb8) (V 0x70ddb356ad9ab4) (V 0x74e5d3972e5c38) (V 0x74edd3a74eddba) (V 0x78edd3972e5d3a) (V 0x7cfdf3d7af9ebc) (V 0x7cf5ebd7af1ebe)) (B (V 0x76e9d3b76f1ebe) (V 0x78f1ebc78ede3b) (V 0x7af5f3f7ef9ebc) (V 0x7cf5f3f7ef9f3d) (V 0x7af1ebc78f5f3e) (V 0x80fdf3d7af9f3d) (V 0x830a1c2850a0c0) (V 0x7f020c08106141)) (B (V 0x890e142850603f) (V 0x870a143870e244) (V 0x850a0c2850e243) (V 0x891624387121c2) (V 0x87122c68d162c4) (V 0x8106143870a1c3) (V 0x80fe04081060c0) (V 0x7f020c08101fc0)) (B (V 0x83020c0810603f) (V 0x78f5f3e7cfe041) (V 0x76e9d3b76f1dbc) (V 0x7cf9ebc78ede3b) (V 0x80fdf3d7af1ebe) (V 0x7ef9fbf7f01fc0) (V 0x78f5e3d7af9fbf) (V 0x74ede3d7af1e3c))) (B (B (V 0x70e5cba74e9dba) (V 0x74e5c376ed9bb8) (V 0x7af1dbb76f1dba) (V 0x78f1e3d7af5f3d) (V 0x7af5f3d7af1dbc) (V 0x7ef9fbe7cf5f3d) (V 0x7af9fc080fe03f) (V 0x74e5d3b76f1ebd)) (B (V 0x6ee1cba74eddba) (V 0x6eddb376eddb37) (V 0x6cddb376ed9bb7) (V 0x6ed9ab56ad9bb6) (V 0x72e9d3972e1bb7) (V 0x70e1cb972e9d39) (V 0x70e5d3972e1bb8) (V 0x68d5b376ed9bb8)) (B (V 0x68cda356ad5a34) (V 0x66d1ab66cd5ab4) (V 0x68cda356ad5a33) (V 0x60c593366d1ab4) (V 0x56b16ad5ab97b0) (V 0x58ad5ac58b562b) (V 0x56ad52a54ad62c) (V 0x5ab96ac58ad52b)) (B (V 0x5ec17ae5cb562d) (V 0x5ec182f5eb97af) (V 0x56b162d5ab972f) (V 0x50a552b56ad52b) (V 0x50a13a8509d3a8) (V 0x52a13a74ea14a8) (V 0x50a54aa54a5529) (V 0x4e9d42952a14a8)) (B (V 0x5ab15aa54a5427) (V 0x58ad62c58ad62d) (V 0x5ab162d5ab562c) (V 0x5ab16ac58b56ad) (V 0x64c582f5ebd72d) (V 0x64cda3366c98b2) (V 0x60bd83060c58b2) (V 0x66c993366c98b0)) (B (V 0x60c18b264c5933) (V 0x5ab97b060c17b0) (V 0x5eb96ac58ad62d) (V 0x5cbd82f5ec17af) (V 0x62c17b060bd7ae) (V 0x68cda3366cd931) (V 0x6ad9ab56ad19b4) (V 0x68cda3468cda35)) (B (V 0x66c993162c99b4) (V 0x6cd9ab468cda33) (V 0x66d1a356ad9bb6) (V 0x66c99b264c5933) (V 0x5ec183162c99b3) (V 0x56ad62d5ab972f) (V 0x54a552b56ad52b) (V 0x52a552952a14aa)) (B (V 0x58b562c58ad529) (V 0x56b162b56b15ac) (V 0x5cb96ac58ad62b) (V 0x60bd72d5ab97ae) (V 0x64c593162c5830) (V 0x66c98b264c5932) (V 0x66cd93366d1a33) (V 0x64c99b468d1a33))) (B (B (V 0x64c583162c98b2) (V 0x6ad19b366c98b2) (V 0x66d1a3366cda35) (V 0x64c98b264c5933) (V 0x60c583162c98b2) (V 0x5cbd83162c18b0) (V 0x5eb96ae5cb572e) (V 0x5ec17ae5cbd7af)) (B (V 0x60c17af5ebd72f) (V 0x60c583162c18b0) (V 0x62c17af5eb97b0) (V 0x64c58b060c5831) (V 0x62c593162c99b2) (V 0x60bd82f5ec1831) (V 0x5ebd82f5ec18b0) (V 0x60bd72f5ec17af)) (B (V 0x5ec17b060bd7b0) (V 0x60bd72d5ab572f) (V 0x60bd82f5ec18b0) (V 0x64cd93264c98b0) (V 0x66d1a3366c99b2) (V 0x62c593366d19b3) (V 0x62c18b264c5831) (V 0x64c583060bd831)) (B (V 0x5cbd83162c9932) (V 0x58b572d5ab56ae) (V 0x5ab96ae5cb96ac) (V 0x56a95ab56ad62d) (V 0x58ad62c58b562b) (V 0x5cbd7ae5cb562c) (V 0x60c17ae5cbd72e) (V 0x5ab97af5ec18b0)) (B (V 0x56b16ae5cbd72d) (V 0x5ab15ab56b15ab) (V 0x5ec17ae5cb56ad) (V 0x68cd93162c582f) (V 0x5ec183162c99b4) (V 0x5ec183060c582f) (V 0x56b162d5ab972f) (V 0x54a95aa54ad52b)) (B (V 0x50a542952a14aa) (V 0x4c9d3254a993a8) (V 0x4e992a64c95326) (V 0x4a953274e99327) (V 0x48952254a95325) (V 0x4a911a448952a4) (V 0x4a911a346912a5) (V 0x50a54a8509d325)) (B (V 0x4e9d4274ea14a8) (V 0x50a54274e99327) (V 0x54a54274ea13a8) (V 0x5ab15ac58ad52a) (V 0x5ab96ae5cb972d) (V 0x5cb572f5ebd72d) (V 0x60bd72d5ab16ae) (V 0x60c593264c58b0)) (B (V 0x60bd7b060c5830) (V 0x6ad5a3366c98b0) (V 0x64cda3468cda35) (V 0x6cd5a3366c98b2) (V 0x70ddb356ad5b36) (V 0x74eddba74e5cb8) (V 0x74ede3b76eddba) (V 0x7cf5e3b76f1dba))) (B (B (V 0x81020c18301fbe) (V 0x830203f7ef9fc0) (V 0x7cf9fc08106041) (V 0x80fe03f7ef9ebe) (V 0x7af9fc081020c0) (V 0x7cf5e3d7af9ebd) (V 0x7af1ebe7cfdfbe) (V 0x7ef9ebe7cf9ebd)) (B (V 0x830a0c2850603f) (V 0x850e142850e141) (V 0x890e1c4890e1c2) (V 0x870e141830a1c4) (V 0x8d163458b16243) (V 0x93224c891223c6) (V 0x8d1e3478f224c9) (V 0x93224c8911e3c6)) (B (V 0x8f1a3c78f1e449) (V 0x8b121c48916347) (V 0x9526448911e345) (V 0x95264c993224ca) (V 0x8b163478f224ca) (V 0x8f1a2c4890e245) (V 0x89162c68d1e347) (V 0x8b1a3c68d16244)) (B (V 0x8d163478f1a345) (V 0x8d1a3c68d1a2c6) (V 0x932a4c993223c6) (V 0x911e448911e449) (V 0x952a54993223c8) (V 0x9d3a74d9b325ca) (V 0x992e64d9b3a7ce) (V 0x9d3674d9b325cc)) (B (V 0x9b326ce9d3674e) (V 0x9d3664d9b3264d) (V 0xa54684f9f3e7ce) (V 0xa74a8d0a1468d2) (V 0xa94e952a54e953) (V 0xab52a55ab5aad4) (V 0xa74e953a74ea55) (V 0xa34a9d4a94e953)) (B (V 0xa3428d0a146851) (V 0x9f4284f9f428d1) (V 0x993674d9b3a74f) (V 0x9d3664d9b366cc) (V 0x97326cd9b3a6ce) (V 0x993664c992e54b) (V 0x972a54b97325cc) (V 0x9122449932a54b)) (B (V 0x8d1e3478f1a3c8) (V 0x89162458b122c6) (V 0x850a1c4890e244) (V 0x7cfe04081060c2) (V 0x76f1ebe7cf9ebe) (V 0x78f5f3d7af5e3b) (V 0x7af9ebd7af9ebc) (V 0x7cf5ebc78f5f3d)) (B (V 0x7af5f3f7ef9fbe) (V 0x850603f7ef9ebd) (V 0x850e141830a1c2) (V 0x870a0c2850e142) (V 0x890e243870a143) (V 0x870a1c2850a1c4) (V 0x8b121c48916243) (V 0x870a1c3870e245))) (B (B (V 0x7cfdfc08106143) (V 0x78f1dbb76f1ebe) (V 0x74edd3b76f1ebc) (V 0x78edd3972e9cba) (V 0x76f1ebe7cf5e3c) (V 0x76f1dbb76f1e3b) (V 0x74e5d3b76ede3b) (V 0x72e9d3b76e9dba)) (B (V 0x76e9d3a74e5d39) (V 0x74eddbc78edd3b) (V 0x76ede3b76e9cba) (V 0x7af5ebc78ede3b) (V 0x7ef9fbe7cf5e3d) (V 0x7efdf3f7ef9fbf) (V 0x7cf5f3f7ef9f3f) (V 0x7af1ebe7cf9fbe)) (B (V 0x7f01fbe7cf5e3d) (V 0x7cfdf3e7cf5f3f) (V 0x80fdfc080fdf3e) (V 0x870e1418301fc0) (V 0x7f01fc08106143) (V 0x80fe041830203f) (V 0x8b121c28506040) (V 0x870a1c489162c5)) (B (V 0x81060418306143) (V 0x78f5e3d7af9fc0) (V 0x80fdf3e7cf5e3c) (V 0x830204183020c0) (V 0x850a0c08106141) (V 0x850e243870a1c2) (V 0x7cfe0408106142) (V 0x7cf9ebe7cfdf3e)) (B (V 0x7efdfbe7cf5ebe) (V 0x76f1e3d7af5f3f) (V 0x6ee1cb870e5d3b) (V 0x6cd5b366cddc37) (V 0x6cd9b376ed9bb6) (V 0x72e5d3972e1bb6) (V 0x7af1dba74e9d39) (V 0x7ef9ebc78ede3d)) (B (V 0x850e1418301fbf) (V 0x830a0c081060c2) (V 0x850603f7efe041) (V 0x8b121c4890e142) (V 0x9126448911e345) (V 0x93224478f223c8) (V 0x972e54b972a549) (V 0x9b326cc993664b)) (B (V 0x9f3a6ce9d3674d) (V 0x9f3a7ce9d3a7cf) (V 0x9b3a7cf9f3a74f) (V 0x992e54b972e64d) (V 0x993664d9b3a6cc) (V 0x993674e9d3a6cc) (V 0x972a54b97325cc) (V 0x932654a952e64b)) (B (V 0x9d366cc992e549) (V 0xa54684f9f3a7ce) (V 0xa94e9d2a54e952) (V 0xaf5aad4a956ad4) (V 0xa956b57af5eb57) (V 0xa74ea53a7529d4) (V 0xa74e952a54e953) (V 0xad5ebd6ad56a53))))
private def mertC2 : T8 := (B (B (B (V 0xaf5eb55ab5abd6) (V 0xaf5abd8b15ec57) (V 0xad5ebd6ad56b57) (V 0xab529d4a956b56) (V 0xa752ad6ad56ad5) (V 0x9d3e851a346953) (V 0x992e54b97326ce) (V 0x9d3e74e9d366cc)) (B (V 0xa34a951a3427ce) (V 0xa54a9d4a94e951) (V 0xa74a8d2a54a8d2) (V 0xa146951a34a9d3) (V 0x9f3a6ce9d3e850) (V 0x9f3e84f9f3a74f) (V 0xa14684f9f3e74f) (V 0xa146851a3427d0)) (B (V 0xa3428d1a34a8d0) (V 0xa74a951a342851) (V 0xa54a9d2a546953) (V 0xad56ad5ab529d2) (V 0xb15eb55ab5aad6) (V 0xab52ad6ad5ec58) (V 0xab56b55ab52a55) (V 0xab529d3a74ea55)) (B (V 0xa74a9d4a956b55) (V 0xa546850a146953) (V 0xad56ad5ab529d2) (V 0xb162cd8b15ebd6) (V 0xb166c59b36acd8) (V 0xad5eb57af5ec58) (V 0xab5aad6ad5eb56) (V 0xa54ea55ab5ab55)) (B (V 0xa146951a3468d2) (V 0xa94e953a74a8d0) (V 0xad56ad5ab5aad4) (V 0xaf5ab56ad5abd6) (V 0xb56acd8b15eb57) (V 0xb96ee5dbb72dda) (V 0xbd76e5dbb72edc) (V 0xc78b0e0c17ef5e)) (B (V 0xc587061c38b163) (V 0xc38b162c58b0e2) (V 0xbf830e2c587161) (V 0xb976e5cb976f5f) (V 0xc38305fbf7aedc) (V 0xc58b1e2c58f161) (V 0xc587061c38b1e2) (V 0xbf7f061c3830e2)) (B (V 0xc17f061c382fdf) (V 0xbd7afe0c17efe0) (V 0xbb7afe0c182fde) (V 0xbb7afdebd76e5d) (V 0xb96ee5cb96ee5d) (V 0xb976edcb972edc) (V 0xb162cdab56ee5c) (V 0xb15ec57af62cd8)) (B (V 0xad5eb55ab5abd8) (V 0xb166c57af5ab56) (V 0xb36addab566cd8) (V 0xaf62c59b366d59) (V 0xaf62bd8b162bd7) (V 0xa956b56ad56b57) (V 0xa752a55ab529d4) (V 0xa1428d2a54e953))) (B (B (V 0xa54684f9f428d0) (V 0xa54ea53a74a8d2) (V 0xa74a8d1a34a952) (V 0xa13e851a34a953) (V 0x9f3a6ce9d3a7d0) (V 0xa5468d0a14684f) (V 0x9f3a7cf9f428d2) (V 0x9d366cc993674f)) (B (V 0x99326cc99326ce) (V 0x993664b97326cc) (V 0x9526449932a5cc) (V 0x97326cc992e54a) (V 0x952e54b973264b) (V 0x97325ca952a5ca) (V 0x932a5cc993664b) (V 0x8b1a3c78f224c9)) (B (V 0x87122458b122c5) (V 0x89121c4890e143) (V 0x870a1c4890e1c4) (V 0x87121c4890e243) (V 0x870a1c387121c3) (V 0x870a1c48912243) (V 0x89163458b16243) (V 0x8d1e3478f1a2c4)) (B (V 0x8f1a2c58b122c6) (V 0x8d1e3c68d16347) (V 0x952a54993223c6) (V 0x972a4c9932a5ca) (V 0x93224ca952e54b) (V 0x8d1e44993224c9) (V 0x8d1e3c8911e3c6) (V 0x8d1a3c78f1e3c6)) (B (V 0x8b162458b1a2c6) (V 0x8306142850e245) (V 0x870a141830a141) (V 0x89121c2850e143) (V 0x830a1c2850e244) (V 0x830a0c080fe041) (V 0x8106041830a0c1) (V 0x83020c285060c0)) (B (V 0x83020c2850a0c1) (V 0x87121c2850e141) (V 0x890e142850e143) (V 0x890e1c2850e1c4) (V 0x830614387122c4) (V 0x80fe03f7f020c1) (V 0x870a0c081020c0) (V 0x850e143870a1c3)) (B (V 0x830a0c2850e1c2) (V 0x8916243870e141) (V 0x8506143870a1c4) (V 0x890e244890e1c2) (V 0x8d1e3c78f1a2c4) (V 0x8f1e3478f1a2c6) (V 0x870a1c48916347) (V 0x850e1c28506143)) (B (V 0x7f020c28506142) (V 0x8301fbe7cf9f3f) (V 0x870e143870e141) (V 0x8b121c4890e243) (V 0x8106142850e245) (V 0x830a141830a0c0) (V 0x8101fc08106141) (V 0x7cfe0418301fc0))) (B (B (V 0x7cf5e3d7af9fbe) (V 0x7af9ebc78f5f3e) (V 0x7cfe03f7ef9f3d) (V 0x80fdf3e7cf9ebe) (V 0x810614183060c0) (V 0x7ef9fbf7ef9fc0) (V 0x7cf5ebe7cf5f3f) (V 0x7cf9ebe7cf9ebe)) (B (V 0x78edd3b76f1ebe) (V 0x72e5d3b76f1ebc) (V 0x78f5e3b76e9cb9) (V 0x78f5ebe7cf5ebc) (V 0x78f5f3e7cf9ebc) (V 0x76e9cb972e9dbc) (V 0x78ede3c78f5e3b) (V 0x72e9d3b76f1dbc)) (B (V 0x76eddbc78edd39) (V 0x7cf9ebc78ede3b) (V 0x7cfdf3d7af1ebe) (V 0x74e9dbc78f5f3e) (V 0x76e9cba74e5cba) (V 0x7af9ebc78f1e3b) (V 0x76f1ebe7cf5e3d) (V 0x74e5c3870e5d3b)) (B (V 0x70e5cba74e5d3a) (V 0x66cda356ad9bb8) (V 0x64cd93366c99b3) (V 0x5ec183162c18b2) (V 0x60c582f5ec17af) (V 0x5ec18b264c58b0) (V 0x5ec17b060c17af) (V 0x5eb97ae5cbd72f)) (B (V 0x56b16ad5ab572f) (V 0x54a54aa54ad62b) (V 0x56ad62b56b15aa) (V 0x52a94a850a552b) (V 0x58b562b56a9529) (V 0x56b15aa54ad62c) (V 0x56a95ab56a952b) (V 0x58ad52b56ad62b)) (B (V 0x52a14aa54ad62c) (V 0x4ea142850a5429) (V 0x50a14274e9d427) (V 0x56ad52952a14a8) (V 0x5cb96ac58ad62b) (V 0x5ab572f5ec17ae) (V 0x5cbd72d5ab96ad) (V 0x5eb96ae5cbd7ae)) (B (V 0x5cb572f5ebd72f) (V 0x5ec17b060bd7ae) (V 0x5cbd83060c582f) (V 0x5cbd7b060bd72e) (V 0x5cb97ae5cbd72e) (V 0x5cb562d5ab97ae) (V 0x5cb572e5cb56ae) (V 0x5eb96ae5cb572e)) (B (V 0x60bd83162c182f) (V 0x5ab97b060c18b0) (V 0x56a95ac58ad62d) (V 0x50a552a54a552b) (V 0x4e993254a993a8) (V 0x48912a64c95327) (V 0x408512346912a4) (V 0x3e78f9f3e80fa0))) (B (B (V 0x407d0214280f9f) (V 0x3a78e9e3c7cfa0) (V 0x3870e1d3a74f1d) (V 0x448501f3e78e9c) (V 0x42891a346891a2) (V 0x42850a0407d021) (V 0x40810a2448d121) (V 0x3c7cf1f3e80fa0)) (B (V 0x407cf1d3a78f9e) (V 0x3c7cf1f3e81020) (V 0x3a78f9e3c7cf9e) (V 0x346ce1d3a74e1d) (V 0x3064d1b3668d1a) (V 0x2e60b972e60b98) (V 0x305cb983064c17) (V 0x2e5cc172e60c18)) (B (V 0x2e58a962c5cb17) (V 0x3268d9a3464c17) (V 0x2e60c9a3468c99) (V 0x2c5cb172e60c17) (V 0x3260b962c58a96) (V 0x386cd1b3668d19) (V 0x3268d9b3670d9c) (V 0x346cd9a346cd19)) (B (V 0x3264d1a346cd9a) (V 0x3668c983064c19) (V 0x3a70e9e3c74e1b) (V 0x3874e9e3c78e9d) (V 0x3a70e9c3874e9c) (V 0x3c7cf1d3a74f1d) (V 0x3c78e9e3c78f9e) (V 0x4280f9f3e78f9e)) (B (V 0x4c952a4488d121) (V 0x52a54274e993a6) Z Z Z Z Z Z) Z Z Z) Z Z Z Z)
private def pmTree : T8 := B pmC0 pmC1 pmC2 pmC3 pmC4 Z Z Z
private def mertTree : T8 := B mertC0 mertC1 mertC2 Z Z Z Z Z
end Trees

private def leafGetPM (v : ℕ) : ℕ → ℕ
  | 0 => v % 131072
  | 1 => (v / 131072) % 131072
  | 2 => (v / 17179869184) % 131072
  | 3 => (v / 2251799813685248) % 131072
  | 4 => (v / 295147905179352825856) % 131072
  | 5 => (v / 38685626227668133590597632) % 131072
  | 6 => (v / 5070602400912917605986812821504) % 131072
  | _ => (v / 664613997892457936451903530140172288) % 131072

private def leafGetMert (v : ℕ) : ℕ → ℕ
  | 0 => v % 128
  | 1 => (v / 128) % 128
  | 2 => (v / 16384) % 128
  | 3 => (v / 2097152) % 128
  | 4 => (v / 268435456) % 128
  | 5 => (v / 34359738368) % 128
  | 6 => (v / 4398046511104) % 128
  | _ => (v / 562949953421312) % 128

private lemma leafGetPM_eq (v r : ℕ) (hr : r < 8) :
    leafGetPM v r = (v / 131072 ^ r) % 131072 := by
  interval_cases r
  · simp [leafGetPM]
  all_goals rfl

private lemma leafGetMert_eq (v r : ℕ) (hr : r < 8) :
    leafGetMert v r = (v / 128 ^ r) % 128 := by
  interval_cases r
  · simp [leafGetMert]
  all_goals rfl

private def t8Pick (t : T8) (k : ℕ) : T8 :=
  match t with
  | .B c0 c1 c2 c3 c4 c5 c6 c7 =>
      match k with
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7
  | _ => .Z

private def t8LeafVal : T8 → ℕ
  | .V v => v
  | _ => 0

private def getPMFrom (root : T8) (idx : ℕ) : ℕ :=
  leafGetPM (t8LeafVal (t8Pick (t8Pick (t8Pick (t8Pick root (idx / 4096)) ((idx / 512) % 8)) ((idx / 64) % 8)) ((idx / 8) % 8))) (idx % 8)

private def getMertCodeFrom (root : T8) (idx : ℕ) : ℕ :=
  leafGetMert (t8LeafVal (t8Pick (t8Pick (t8Pick (t8Pick root (idx / 4096)) ((idx / 512) % 8)) ((idx / 64) % 8)) ((idx / 8) % 8))) (idx % 8)

private def t8At (B : ℕ) : ℕ → T8 → ℕ → ℕ
  | _, .Z, _ => 0
  | 0, .V v, idx => (v / B ^ idx) % B
  | d + 1, .B c0 c1 c2 c3 c4 c5 c6 c7, idx =>
      let stride := 8 ^ (d + 1)
      t8At B d (t8Pick (.B c0 c1 c2 c3 c4 c5 c6 c7) (idx / stride)) (idx % stride)
  | _, _, _ => 0

private def T8WF (d : ℕ) : T8 → Prop
  | .Z => True
  | .V _ => d = 0
  | .B c0 c1 c2 c3 c4 c5 c6 c7 =>
      match d with
      | 0 => False
      | d + 1 =>
          T8WF d c0 ∧ T8WF d c1 ∧ T8WF d c2 ∧ T8WF d c3 ∧
          T8WF d c4 ∧ T8WF d c5 ∧ T8WF d c6 ∧ T8WF d c7

private def t8WFb : ℕ → T8 → Bool
  | _, .Z => true
  | 0, .V _ => true
  | d + 1, .B c0 c1 c2 c3 c4 c5 c6 c7 =>
      t8WFb d c0 && t8WFb d c1 && t8WFb d c2 && t8WFb d c3 &&
      t8WFb d c4 && t8WFb d c5 && t8WFb d c6 && t8WFb d c7
  | _, _ => false

private lemma t8WF_of_b : ∀ d t, t8WFb d t = true → T8WF d t := by
  intro d
  induction d with
  | zero => intro t h; cases t <;> simp [t8WFb, T8WF] at h ⊢
  | succ d ih =>
    intro t h
    cases t with
    | Z => trivial
    | V _ => simp [t8WFb] at h
    | B c0 c1 c2 c3 c4 c5 c6 c7 =>
      simp only [t8WFb, Bool.and_eq_true] at h
      exact ⟨ih _ h.1.1.1.1.1.1.1, ih _ h.1.1.1.1.1.1.2, ih _ h.1.1.1.1.1.2, ih _ h.1.1.1.1.2,
             ih _ h.1.1.1.2, ih _ h.1.1.2, ih _ h.1.2, ih _ h.2⟩

private lemma t8WF_Z (d : ℕ) : T8WF d .Z := by simp [T8WF]

private lemma t8WF_pick {d : ℕ} {t : T8} (hwf : T8WF (d + 1) t) (k : ℕ) :
    T8WF d (t8Pick t k) := by
  cases t with
  | Z => exact t8WF_Z d
  | V _ => cases hwf
  | B c0 c1 c2 c3 c4 c5 c6 c7 =>
    rcases hwf with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    simp only [t8Pick]
    match k with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
    | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | _ + 7 => exact h7

private lemma t8At_succ (B d : ℕ) (t : T8) (hwf : T8WF (d + 1) t) (idx : ℕ) :
    t8At B (d + 1) t idx = t8At B d (t8Pick t (idx / 8 ^ (d + 1))) (idx % 8 ^ (d + 1)) := by
  cases t with
  | Z => simp [t8At, t8Pick]
  | V _ => cases hwf
  | B c0 c1 c2 c3 c4 c5 c6 c7 => rfl

private lemma getPMFrom_eq (root : T8) (hwf : T8WF 4 root) (idx : ℕ) :
    getPMFrom root idx = t8At 131072 4 root idx := by
  have h1 := t8WF_pick hwf (idx / 4096)
  have h2 := t8WF_pick h1 ((idx % 4096) / 512)
  have h3 := t8WF_pick h2 ((idx % 512) / 64)
  have h4 := t8WF_pick h3 ((idx % 64) / 8)
  have hr1 : (idx / 512) % 8 = (idx % 4096) / 512 := by omega
  have hr2 : (idx / 64) % 8 = (idx % 512) / 64 := by omega
  have hr3 : (idx / 8) % 8 = (idx % 64) / 8 := by omega
  have hm1 : (idx % 4096) % 512 = idx % 512 := by omega
  have hm2 : (idx % 512) % 64 = idx % 64 := by omega
  have hm3 : (idx % 64) % 8 = idx % 8 := by omega
  rw [t8At_succ _ 3 root hwf, show (8 : ℕ) ^ 4 = 4096 by decide]
  rw [t8At_succ _ 2 _ h1, show (8 : ℕ) ^ 3 = 512 by decide, hm1]
  rw [t8At_succ _ 1 _ h2, show (8 : ℕ) ^ 2 = 64 by decide, hm2]
  rw [t8At_succ _ 0 _ h3, show (8 : ℕ) ^ 1 = 8 by decide, hm3]
  rw [getPMFrom, hr1, hr2, hr3]
  generalize hlf : t8Pick (t8Pick (t8Pick (t8Pick root (idx / 4096)) (idx % 4096 / 512)) (idx % 512 / 64)) (idx % 64 / 8) = lf at h4 ⊢
  cases lf with
  | Z => simp [t8LeafVal, t8At, leafGetPM_eq _ _ (Nat.mod_lt idx (by decide))]
  | V v => simp [t8LeafVal, t8At, leafGetPM_eq _ _ (Nat.mod_lt idx (by decide))]
  | B _ _ _ _ _ _ _ _ => cases h4

private lemma getMertCodeFrom_eq (root : T8) (hwf : T8WF 4 root) (idx : ℕ) :
    getMertCodeFrom root idx = t8At 128 4 root idx := by
  have h1 := t8WF_pick hwf (idx / 4096)
  have h2 := t8WF_pick h1 ((idx % 4096) / 512)
  have h3 := t8WF_pick h2 ((idx % 512) / 64)
  have h4 := t8WF_pick h3 ((idx % 64) / 8)
  have hr1 : (idx / 512) % 8 = (idx % 4096) / 512 := by omega
  have hr2 : (idx / 64) % 8 = (idx % 512) / 64 := by omega
  have hr3 : (idx / 8) % 8 = (idx % 64) / 8 := by omega
  have hm1 : (idx % 4096) % 512 = idx % 512 := by omega
  have hm2 : (idx % 512) % 64 = idx % 64 := by omega
  have hm3 : (idx % 64) % 8 = idx % 8 := by omega
  rw [t8At_succ _ 3 root hwf, show (8 : ℕ) ^ 4 = 4096 by decide]
  rw [t8At_succ _ 2 _ h1, show (8 : ℕ) ^ 3 = 512 by decide, hm1]
  rw [t8At_succ _ 1 _ h2, show (8 : ℕ) ^ 2 = 64 by decide, hm2]
  rw [t8At_succ _ 0 _ h3, show (8 : ℕ) ^ 1 = 8 by decide, hm3]
  rw [getMertCodeFrom, hr1, hr2, hr3]
  generalize hlf : t8Pick (t8Pick (t8Pick (t8Pick root (idx / 4096)) (idx % 4096 / 512)) (idx % 512 / 64)) (idx % 64 / 8) = lf at h4 ⊢
  cases lf with
  | Z => simp [t8LeafVal, t8At, leafGetMert_eq _ _ (Nat.mod_lt idx (by decide))]
  | V v => simp [t8LeafVal, t8At, leafGetMert_eq _ _ (Nat.mod_lt idx (by decide))]
  | B _ _ _ _ _ _ _ _ => cases h4

-- Streaming sum over T8
private def leafSum8 (B : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, idx, v, acc => leafSum8 B f k (idx + 1) (v / B) (acc + f idx (v % B))

private def t8Sum (B : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → T8 → ℕ → ℕ → ℕ → ℕ
  | _, .Z, _, _, acc => acc
  | 0, .V v, _, base, acc => leafSum8 B f 8 base v acc
  | d + 1, .B c0 c1 c2 c3 c4 c5 c6 c7, stride, base, acc =>
      let s := stride / 8
      let a0 := t8Sum B f d c0 s base acc
      let a1 := t8Sum B f d c1 s (base + stride) a0
      let a2 := t8Sum B f d c2 s (base + 2 * stride) a1
      let a3 := t8Sum B f d c3 s (base + 3 * stride) a2
      let a4 := t8Sum B f d c4 s (base + 4 * stride) a3
      let a5 := t8Sum B f d c5 s (base + 5 * stride) a4
      let a6 := t8Sum B f d c6 s (base + 6 * stride) a5
      t8Sum B f d c7 s (base + 7 * stride) a6
  | _, _, _, _, acc => acc

private lemma leafSum8_eq (B : ℕ) (f : ℕ → ℕ → ℕ) :
    ∀ k base v acc,
      leafSum8 B f k base v acc =
        acc + ∑ j ∈ range k, f (base + j) ((v / B ^ j) % B) := by
  intro k
  induction k with
  | zero => intro base v acc; simp [leafSum8]
  | succ k ih =>
    intro base v acc
    rw [leafSum8, ih, sum_range_succ']
    simp only [pow_zero, Nat.div_one, add_zero]
    have hcongr : ∑ j ∈ range k, f (base + 1 + j) ((v / B / B ^ j) % B) =
        ∑ j ∈ range k, f (base + (j + 1)) ((v / B ^ (j + 1)) % B) := by
      apply sum_congr rfl; intro j _
      rw [Nat.div_div_eq_div_mul, pow_succ', show base + 1 + j = base + (j + 1) by omega]
    rw [hcongr]; omega

private lemma sum_range_eight_mul (M : ℕ) (g : ℕ → ℕ) :
    ∑ j ∈ range (8 * M), g j =
      (∑ j ∈ range M, g j) + (∑ j ∈ range M, g (M + j)) +
      (∑ j ∈ range M, g (2 * M + j)) + (∑ j ∈ range M, g (3 * M + j)) +
      (∑ j ∈ range M, g (4 * M + j)) + (∑ j ∈ range M, g (5 * M + j)) +
      (∑ j ∈ range M, g (6 * M + j)) + (∑ j ∈ range M, g (7 * M + j)) := by
  have hsplit : ∀ k : ℕ, ∑ j ∈ range ((k + 1) * M), g j =
      (∑ j ∈ range (k * M), g j) + ∑ j ∈ range M, g (k * M + j) := by
    intro k; rw [show (k + 1) * M = k * M + M by ring, sum_range_add]
  rw [show (8 : ℕ) * M = (7 + 1) * M by ring, hsplit 7,
      show (7 : ℕ) * M = (6 + 1) * M by ring, hsplit 6,
      show (6 : ℕ) * M = (5 + 1) * M by ring, hsplit 5,
      show (5 : ℕ) * M = (4 + 1) * M by ring, hsplit 4,
      show (4 : ℕ) * M = (3 + 1) * M by ring, hsplit 3,
      show (3 : ℕ) * M = (2 + 1) * M by ring, hsplit 2,
      show (2 : ℕ) * M = (1 + 1) * M by ring, hsplit 1]
  simp only [one_mul]

private lemma t8Sum_eq (B : ℕ) (f : ℕ → ℕ → ℕ) (hf0 : ∀ i, f i 0 = 0) :
    ∀ d t base acc, T8WF d t →
      t8Sum B f d t (8 ^ d) base acc =
        acc + ∑ j ∈ range (8 ^ (d + 1)), f (base + j) (t8At B d t j) := by
  intro d
  induction d with
  | zero =>
    intro t base acc hwf
    cases t with
    | Z => simp [t8Sum, t8At, hf0]
    | V v => rw [t8Sum, leafSum8_eq]; simp only [zero_add, pow_one, t8At]
    | B _ _ _ _ _ _ _ _ => cases hwf
  | succ d ih =>
    intro t base acc hwf
    cases t with
    | Z => simp [t8Sum, t8At, hf0]
    | V _ => cases hwf
    | B c0 c1 c2 c3 c4 c5 c6 c7 =>
      rcases hwf with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      have hdiv : 8 ^ (d + 1) / 8 = 8 ^ d := by rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
      simp only [t8Sum, hdiv]
      rw [ih c0 _ _ h0, ih c1 _ _ h1, ih c2 _ _ h2, ih c3 _ _ h3,
          ih c4 _ _ h4, ih c5 _ _ h5, ih c6 _ _ h6, ih c7 _ _ h7]
      have hM : 8 ^ (d + 2) = 8 * 8 ^ (d + 1) := by ring
      rw [hM, sum_range_eight_mul]
      have hchunk : ∀ (k : ℕ) (ck : T8),
          t8Pick (.B c0 c1 c2 c3 c4 c5 c6 c7) k = ck →
          ∑ j ∈ range (8 ^ (d + 1)),
            f (base + (k * 8 ^ (d + 1) + j))
              (t8At B (d + 1) (.B c0 c1 c2 c3 c4 c5 c6 c7) (k * 8 ^ (d + 1) + j)) =
          ∑ j ∈ range (8 ^ (d + 1)),
            f (base + k * 8 ^ (d + 1) + j) (t8At B d ck j) := by
        intro k ck hck
        apply sum_congr rfl; intro j hj
        rw [mem_range] at hj
        have hp : 0 < 8 ^ (d + 1) := by positivity
        have hq : (k * 8 ^ (d + 1) + j) / 8 ^ (d + 1) = k := by
          rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hj, add_zero]
        have hr : (k * 8 ^ (d + 1) + j) % 8 ^ (d + 1) = j := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        simp only [t8At, hq, hr, hck, Nat.add_assoc]
      have hc0 := hchunk 0 c0 rfl
      have hc1 := hchunk 1 c1 rfl
      have hc2 := hchunk 2 c2 rfl
      have hc3 := hchunk 3 c3 rfl
      have hc4 := hchunk 4 c4 rfl
      have hc5 := hchunk 5 c5 rfl
      have hc6 := hchunk 6 c6 rfl
      have hc7 := hchunk 7 c7 rfl
      simp only [zero_mul, zero_add, add_zero, one_mul] at hc0 hc1
      rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
      omega

-- Streaming 1-tree universal predicate check over T8
private def leafAll1 (B1 : ℕ) (P : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, idx, v1 => P idx (v1 % B1) && leafAll1 B1 P k (idx + 1) (v1 / B1)

private def t8All1 (B1 : ℕ) (P : ℕ → ℕ → Bool) : ℕ → T8 → ℕ → ℕ → Bool
  | _, .Z, _, base => Nat.ble 20000 base
  | 0, .V v1, _, base => leafAll1 B1 P 8 base v1
  | d + 1, .B a0 a1 a2 a3 a4 a5 a6 a7, stride, base =>
      let s := stride / 8
      t8All1 B1 P d a0 s base &&
      t8All1 B1 P d a1 s (base + stride) &&
      t8All1 B1 P d a2 s (base + 2 * stride) &&
      t8All1 B1 P d a3 s (base + 3 * stride) &&
      t8All1 B1 P d a4 s (base + 4 * stride) &&
      t8All1 B1 P d a5 s (base + 5 * stride) &&
      t8All1 B1 P d a6 s (base + 6 * stride) &&
      t8All1 B1 P d a7 s (base + 7 * stride)
  | _, _, _, _ => false

private lemma leafAll1_sound (B1 : ℕ) (P : ℕ → ℕ → Bool) :
    ∀ k base v1,
      leafAll1 B1 P k base v1 = true →
      ∀ j < k, P (base + j) ((v1 / B1 ^ j) % B1) = true := by
  intro k
  induction k with
  | zero => intro _ _ _ j hj; omega
  | succ k ih =>
    intro base v1 h j hj
    simp only [leafAll1, Bool.and_eq_true] at h
    rcases j with _ | j
    · simpa using h.1
    · have hsub := ih (base + 1) (v1 / B1) h.2 j (by omega)
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show base + 1 + j = base + (j + 1) by omega] at hsub
      exact hsub

private lemma t8All1_sound (B1 : ℕ) (P : ℕ → ℕ → Bool)
    (hP0 : ∀ i, 20000 ≤ i → P i 0 = true) :
    ∀ d t1 base, T8WF d t1 →
      t8All1 B1 P d t1 (8 ^ d) base = true →
      ∀ j < 8 ^ (d + 1), P (base + j) (t8At B1 d t1 j) = true := by
  intro d
  induction d with
  | zero =>
    intro t1 base h1 h j hj
    cases t1 with
    | Z =>
      have hb : 20000 ≤ base := by simpa [t8All1, Nat.ble_eq] using h
      simp only [t8At]; exact hP0 (base + j) (by omega)
    | V v =>
      simp only [t8All1] at h
      simpa [t8At] using leafAll1_sound B1 P 8 base v h j (by simpa using hj)
    | B _ _ _ _ _ _ _ _ => cases h1
  | succ d ih =>
    intro t1 base h1 h j hj
    have hdiv : 8 ^ (d + 1) / 8 = 8 ^ d := by rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
    have hq_lt : j / 8 ^ (d + 1) < 8 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc j < 8 ^ (d + 2) := hj
           _ = 8 * 8 ^ (d + 1) := by ring
    have hr_lt : j % 8 ^ (d + 1) < 8 ^ (d + 1) := Nat.mod_lt j (by positivity)
    have hjeq : base + (j / 8 ^ (d + 1)) * 8 ^ (d + 1) + j % 8 ^ (d + 1) = base + j := by
      have := Nat.div_add_mod j (8 ^ (d + 1)); nlinarith
    cases t1 with
    | Z =>
      have hb : 20000 ≤ base := by simpa [t8All1, Nat.ble_eq] using h
      simp only [t8At]; exact hP0 (base + j) (by omega)
    | V _ => cases h1
    | B a0 a1 a2 a3 a4 a5 a6 a7 =>
      rcases h1 with ⟨wa0, wa1, wa2, wa3, wa4, wa5, wa6, wa7⟩
      simp only [t8All1, hdiv, Bool.and_eq_true] at h
      rw [t8At_succ _ d (.B a0 a1 a2 a3 a4 a5 a6 a7) ⟨wa0, wa1, wa2, wa3, wa4, wa5, wa6, wa7⟩]
      set q := j / 8 ^ (d + 1)
      interval_cases q <;> simp only [t8Pick]
      · simpa [show base + j % 8 ^ (d + 1) = base + j by omega] using ih a0 base wa0 h.1.1.1.1.1.1.1 (j % 8 ^ (d + 1)) hr_lt
      · simpa [show base + 8 ^ (d + 1) + j % 8 ^ (d + 1) = base + j by omega] using ih a1 (base + 8 ^ (d + 1)) wa1 h.1.1.1.1.1.1.2 (j % 8 ^ (d + 1)) hr_lt
      · simpa [show base + 2 * 8 ^ (d + 1) + j % 8 ^ (d + 1) = base + j by omega] using ih a2 (base + 2 * 8 ^ (d + 1)) wa2 h.1.1.1.1.1.2 (j % 8 ^ (d + 1)) hr_lt
      · simpa [show base + 3 * 8 ^ (d + 1) + j % 8 ^ (d + 1) = base + j by omega] using ih a3 (base + 3 * 8 ^ (d + 1)) wa3 h.1.1.1.1.2 (j % 8 ^ (d + 1)) hr_lt
      · simpa [show base + 4 * 8 ^ (d + 1) + j % 8 ^ (d + 1) = base + j by omega] using ih a4 (base + 4 * 8 ^ (d + 1)) wa4 h.1.1.1.2 (j % 8 ^ (d + 1)) hr_lt
      · simpa [show base + 5 * 8 ^ (d + 1) + j % 8 ^ (d + 1) = base + j by omega] using ih a5 (base + 5 * 8 ^ (d + 1)) wa5 h.1.1.2 (j % 8 ^ (d + 1)) hr_lt
      · simpa [show base + 6 * 8 ^ (d + 1) + j % 8 ^ (d + 1) = base + j by omega] using ih a6 (base + 6 * 8 ^ (d + 1)) wa6 h.1.2 (j % 8 ^ (d + 1)) hr_lt
      · simpa [show base + 7 * 8 ^ (d + 1) + j % 8 ^ (d + 1) = base + j by omega] using ih a7 (base + 7 * 8 ^ (d + 1)) wa7 h.2 (j % 8 ^ (d + 1)) hr_lt

-- Prefix-sum streaming check over pmTree (for T bounds AND Regime 2/3 T verification!)
private def leafPrefT (P : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, _, acc => (true, acc)
  | k + 1, idx, v, acc =>
      let acc' := acc + (if idx == 0 then 0 else (v % 131072) / 4)
      if P idx acc' then leafPrefT P k (idx + 1) (v / 131072) acc' else (false, acc')

private def t8PrefT (P : ℕ → ℕ → Bool) : ℕ → T8 → ℕ → ℕ → ℕ → Bool × ℕ
  | _, .Z, _, base, acc => (Nat.ble 20000 base, acc)
  | 0, .V v, _, base, acc => leafPrefT P 8 base v acc
  | d + 1, .B c0 c1 c2 c3 c4 c5 c6 c7, stride, base, acc =>
      let s := stride / 8
      let (ok0, a0) := t8PrefT P d c0 s base acc
      if !ok0 then (false, a0) else
      let (ok1, a1) := t8PrefT P d c1 s (base + stride) a0
      if !ok1 then (false, a1) else
      let (ok2, a2) := t8PrefT P d c2 s (base + 2 * stride) a1
      if !ok2 then (false, a2) else
      let (ok3, a3) := t8PrefT P d c3 s (base + 3 * stride) a2
      if !ok3 then (false, a3) else
      let (ok4, a4) := t8PrefT P d c4 s (base + 4 * stride) a3
      if !ok4 then (false, a4) else
      let (ok5, a5) := t8PrefT P d c5 s (base + 5 * stride) a4
      if !ok5 then (false, a5) else
      let (ok6, a6) := t8PrefT P d c6 s (base + 6 * stride) a5
      if !ok6 then (false, a6) else
      t8PrefT P d c7 s (base + 7 * stride) a6
  | _, _, _, _, acc => (false, acc)

private lemma leafPrefT_sound (P : ℕ → ℕ → Bool) :
    ∀ k base v acc,
      (leafPrefT P k base v acc).1 = true →
      (leafPrefT P k base v acc).2 =
        acc + ∑ j ∈ range k, (if base + j == 0 then 0 else ((v / 131072 ^ j) % 131072) / 4) ∧
      ∀ m < k, P (base + m) (acc + ∑ j ∈ range (m + 1),
        (if base + j == 0 then 0 else ((v / 131072 ^ j) % 131072) / 4)) = true := by
  intro k
  induction k with
  | zero => intro base v acc _; exact ⟨by simp [leafPrefT], fun m hm => by omega⟩
  | succ k ih =>
    intro base v acc h
    unfold leafPrefT at h ⊢
    set acc' := acc + (if base == 0 then 0 else (v % 131072) / 4)
    cases hP : P base acc'
    · simp [hP] at h
    · simp only [hP, ↓reduceIte] at h ⊢
      obtain ⟨hsum, hall⟩ := ih (base + 1) (v / 131072) acc' h
      have hshift : ∀ r, ∑ j ∈ range r, (if base + 1 + j == 0 then 0 else ((v / 131072 / 131072 ^ j) % 131072) / 4) =
          ∑ j ∈ range r, (if base + (j + 1) == 0 then 0 else ((v / 131072 ^ (j + 1)) % 131072) / 4) := by
        intro r; apply sum_congr rfl; intro j _
        rw [Nat.div_div_eq_div_mul, pow_succ', show base + 1 + j = base + (j + 1) by omega]
      constructor
      · rw [hsum, hshift k, sum_range_succ']; simp only [pow_zero, Nat.div_one, add_zero]; omega
      · intro m hm
        rcases m with _ | m
        · simpa [acc'] using hP
        · have hm' := hall m (by omega)
          rw [hshift (m + 1)] at hm'
          have hseq : acc' + ∑ j ∈ range (m + 1),
              (if base + (j + 1) == 0 then 0 else ((v / 131072 ^ (j + 1)) % 131072) / 4) =
              acc + ∑ j ∈ range (m + 2),
                (if base + j == 0 then 0 else ((v / 131072 ^ j) % 131072) / 4) := by
            symm; rw [sum_range_succ']; simp only [pow_zero, Nat.div_one, add_zero]; omega
          rw [show base + 1 + m = base + (m + 1) by omega, hseq] at hm'
          exact hm'

private lemma pref_split_8 {α : Type*} [AddCommMonoid α] {Q : ℕ → α → Prop}
    {M : ℕ} {base : ℕ} {g : ℕ → α} {acc : α}
    (hstep : ∀ k < 8, ∀ m < M,
      Q (base + k * M + m) ((acc + ∑ j ∈ range (k * M), g j) + ∑ j ∈ range (m + 1), g (k * M + j))) :
    ∀ m < 8 * M, Q (base + m) (acc + ∑ j ∈ range (m + 1), g j) := by
  intro m hm
  have hMpos : 0 < M := by
    by_contra h0; simp at h0; subst h0; simp at hm
  set k := m / M
  set r := m % M
  have hk : k < 8 := (Nat.div_lt_iff_lt_mul hMpos).mpr (by linarith)
  have hr : r < M := Nat.mod_lt m hMpos
  have hmeq : k * M + r = m := by have := Nat.div_add_mod m M; rw [mul_comm] at this; exact this
  have hs := hstep k hk r hr
  rw [show base + k * M + r = base + m by omega, add_assoc, ← sum_range_add,
      show k * M + (r + 1) = m + 1 by omega] at hs
  exact hs

private lemma t8PrefT_sound (P : ℕ → ℕ → Bool) (hPz : ∀ i a, 20000 ≤ i → P i a = true) :
    ∀ d t base acc, T8WF d t →
      (t8PrefT P d t (8 ^ d) base acc).1 = true →
      (t8PrefT P d t (8 ^ d) base acc).2 =
        acc + ∑ j ∈ range (8 ^ (d + 1)), (if base + j == 0 then 0 else t8At 131072 d t j / 4) ∧
      ∀ m < 8 ^ (d + 1), P (base + m) (acc + ∑ j ∈ range (m + 1),
        (if base + j == 0 then 0 else t8At 131072 d t j / 4)) = true := by
  intro d
  induction d with
  | zero =>
    intro t base acc hwf h
    cases t with
    | Z =>
      have hbase : 20000 ≤ base := by simpa [t8PrefT, Nat.ble_eq] using h
      refine ⟨by simp [t8PrefT, t8At], fun m _ => ?_⟩
      simp only [t8At, Nat.zero_div, ite_self, sum_const_zero, add_zero]
      exact hPz (base + m) acc (by omega)
    | V v => simpa [t8PrefT, t8At] using leafPrefT_sound P 8 base v acc h
    | B _ _ _ _ _ _ _ _ => cases hwf
  | succ d ih =>
    intro t base acc hwf h
    cases t with
    | Z =>
      have hbase : 20000 ≤ base := by simpa [t8PrefT, Nat.ble_eq] using h
      refine ⟨by simp [t8PrefT, t8At], fun m _ => ?_⟩
      simp only [t8At, Nat.zero_div, ite_self, sum_const_zero, add_zero]
      exact hPz (base + m) acc (by omega)
    | V _ => cases hwf
    | B c0 c1 c2 c3 c4 c5 c6 c7 =>
      rcases hwf with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
      set M := 8 ^ (d + 1)
      have hdiv : M / 8 = 8 ^ d := by simp only [M]; rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
      have hMpos : 0 < M := by positivity
      unfold t8PrefT at h ⊢
      simp only [hdiv] at h ⊢
      set r0 := t8PrefT P d c0 (8 ^ d) base acc
      cases hok0 : r0.1; · simp [hok0] at h
      simp only [hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r1 := t8PrefT P d c1 (8 ^ d) (base + M) r0.2
      cases hok1 : r1.1; · simp [hok1] at h
      simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r2 := t8PrefT P d c2 (8 ^ d) (base + 2 * M) r1.2
      cases hok2 : r2.1; · simp [hok2] at h
      simp only [hok2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r3 := t8PrefT P d c3 (8 ^ d) (base + 3 * M) r2.2
      cases hok3 : r3.1; · simp [hok3] at h
      simp only [hok3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r4 := t8PrefT P d c4 (8 ^ d) (base + 4 * M) r3.2
      cases hok4 : r4.1; · simp [hok4] at h
      simp only [hok4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r5 := t8PrefT P d c5 (8 ^ d) (base + 5 * M) r4.2
      cases hok5 : r5.1; · simp [hok5] at h
      simp only [hok5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r6 := t8PrefT P d c6 (8 ^ d) (base + 6 * M) r5.2
      cases hok6 : r6.1; · simp [hok6] at h
      simp only [hok6, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r7 := t8PrefT P d c7 (8 ^ d) (base + 7 * M) r6.2
      obtain ⟨hs0, hp0⟩ := ih c0 base acc w0 hok0
      obtain ⟨hs1, hp1⟩ := ih c1 (base + M) r0.2 w1 hok1
      obtain ⟨hs2, hp2⟩ := ih c2 (base + 2 * M) r1.2 w2 hok2
      obtain ⟨hs3, hp3⟩ := ih c3 (base + 3 * M) r2.2 w3 hok3
      obtain ⟨hs4, hp4⟩ := ih c4 (base + 4 * M) r3.2 w4 hok4
      obtain ⟨hs5, hp5⟩ := ih c5 (base + 5 * M) r4.2 w5 hok5
      obtain ⟨hs6, hp6⟩ := ih c6 (base + 6 * M) r5.2 w6 hok6
      obtain ⟨hs7, hp7⟩ := ih c7 (base + 7 * M) r6.2 w7 h
      let g : ℕ → ℕ := fun j => if base + j == 0 then 0 else t8At 131072 (d + 1) (.B c0 c1 c2 c3 c4 c5 c6 c7) j / 4
      have hge : ∀ k ck, t8Pick (.B c0 c1 c2 c3 c4 c5 c6 c7) k = ck → ∀ r ≤ M,
          ∑ j ∈ range r, (if base + k * M + j == 0 then 0 else t8At 131072 d ck j / 4) =
          ∑ j ∈ range r, g (k * M + j) := by
        intro k ck hck r hr
        apply sum_congr rfl; intro j hj
        have hjM : j < M := lt_of_lt_of_le (mem_range.mp hj) hr
        have hq : (k * M + j) / M = k := by rw [mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hjM, add_zero]
        have hrm : (k * M + j) % M = j := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjM]
        simp only [g, t8At, show (8 : ℕ) ^ (d + 1) = M from rfl, hq, hrm, hck, Nat.add_assoc]
      have hg0 : ∀ r ≤ M, ∑ j ∈ range r, (if base + j == 0 then 0 else t8At 131072 d c0 j / 4) = ∑ j ∈ range r, g j := by
        intro r hr; simpa using hge 0 c0 rfl r hr
      have hg1 : ∀ r ≤ M, ∑ j ∈ range r, (if base + M + j == 0 then 0 else t8At 131072 d c1 j / 4) = ∑ j ∈ range r, g (1 * M + j) := by
        intro r hr; simpa using hge 1 c1 rfl r hr
      have ha0 : r0.2 = acc + ∑ j ∈ range (1 * M), g j := by rw [hs0, hg0 M le_rfl]; simp
      have ha1 : r1.2 = acc + ∑ j ∈ range (2 * M), g j := by
        rw [hs1, ha0, hg1 M le_rfl, add_assoc, ← sum_range_add]; simp [two_mul]
      have ha2 : r2.2 = acc + ∑ j ∈ range (3 * M), g j := by
        rw [hs2, ha1, hge 2 c2 rfl M le_rfl, add_assoc, ← sum_range_add, show 2 * M + M = 3 * M by ring]
      have ha3 : r3.2 = acc + ∑ j ∈ range (4 * M), g j := by
        rw [hs3, ha2, hge 3 c3 rfl M le_rfl, add_assoc, ← sum_range_add, show 3 * M + M = 4 * M by ring]
      have ha4 : r4.2 = acc + ∑ j ∈ range (5 * M), g j := by
        rw [hs4, ha3, hge 4 c4 rfl M le_rfl, add_assoc, ← sum_range_add, show 4 * M + M = 5 * M by ring]
      have ha5 : r5.2 = acc + ∑ j ∈ range (6 * M), g j := by
        rw [hs5, ha4, hge 5 c5 rfl M le_rfl, add_assoc, ← sum_range_add, show 5 * M + M = 6 * M by ring]
      have ha6 : r6.2 = acc + ∑ j ∈ range (7 * M), g j := by
        rw [hs6, ha5, hge 6 c6 rfl M le_rfl, add_assoc, ← sum_range_add, show 6 * M + M = 7 * M by ring]
      have ha7 : r7.2 = acc + ∑ j ∈ range (8 * M), g j := by
        rw [hs7, ha6, hge 7 c7 rfl M le_rfl, add_assoc, ← sum_range_add, show 7 * M + M = 8 * M by ring]
      have hpow : 8 ^ (d + 2) = 8 * M := by simp only [M]; ring
      constructor
      · rw [hpow]; exact ha7
      · rw [hpow]
        apply pref_split_8 (Q := fun i a => P i a = true)
        intro k hk m hm
        interval_cases k
        · simp only [zero_mul, zero_add, add_zero, range_zero, sum_empty]; rw [← hg0 (m + 1) (by omega)]; exact hp0 m hm
        · rw [← ha0, ← hg1 (m + 1) (by omega)]; simpa [one_mul] using hp1 m hm
        · rw [← ha1, ← hge 2 c2 rfl (m + 1) (by omega)]; exact hp2 m hm
        · rw [← ha2, ← hge 3 c3 rfl (m + 1) (by omega)]; exact hp3 m hm
        · rw [← ha3, ← hge 4 c4 rfl (m + 1) (by omega)]; exact hp4 m hm
        · rw [← ha4, ← hge 5 c5 rfl (m + 1) (by omega)]; exact hp5 m hm
        · rw [← ha5, ← hge 6 c6 rfl (m + 1) (by omega)]; exact hp6 m hm
        · rw [← ha6, ← hge 7 c7 rfl (m + 1) (by omega)]; exact hp7 m hm

-- Lockstep Mertens prefix check over (pmTree, mertTree), pure Nat (acc = Mert + 64!)
private def muDelta (c : ℕ) : ℤ :=
  if c = 1 then 1 else if c = 2 then -1 else 0

private def leafPrefMert : ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, _, _, acc => (true, acc)
  | k + 1, idx, vPM, vMert, acc =>
      let c := vPM % 4
      let acc' := if idx == 0 then acc else if c == 1 then acc + 1 else if c == 2 then acc - 1 else acc
      let ok := Nat.ble 13 acc' && Nat.ble acc' 115 &&
        (if Nat.blt idx 10000 then vMert % 128 == acc' else true)
      if ok then leafPrefMert k (idx + 1) (vPM / 131072) (vMert / 128) acc' else (false, acc')

private def t8PrefMert : ℕ → T8 → T8 → ℕ → ℕ → ℕ → Bool × ℕ
  | _, .Z, .Z, _, base, acc => (Nat.ble 20000 base && Nat.ble 13 acc && Nat.ble acc 115, acc)
  | 0, .V v1, .V v2, _, base, acc => leafPrefMert 8 base v1 v2 acc
  | 0, .V v1, .Z, _, base, acc => leafPrefMert 8 base v1 0 acc
  | d + 1, .B a0 a1 a2 a3 a4 a5 a6 a7, .B b0 b1 b2 b3 b4 b5 b6 b7, stride, base, acc =>
      let s := stride / 8
      let (ok0, x0) := t8PrefMert d a0 b0 s base acc
      if !ok0 then (false, x0) else
      let (ok1, x1) := t8PrefMert d a1 b1 s (base + stride) x0
      if !ok1 then (false, x1) else
      let (ok2, x2) := t8PrefMert d a2 b2 s (base + 2 * stride) x1
      if !ok2 then (false, x2) else
      let (ok3, x3) := t8PrefMert d a3 b3 s (base + 3 * stride) x2
      if !ok3 then (false, x3) else
      let (ok4, x4) := t8PrefMert d a4 b4 s (base + 4 * stride) x3
      if !ok4 then (false, x4) else
      let (ok5, x5) := t8PrefMert d a5 b5 s (base + 5 * stride) x4
      if !ok5 then (false, x5) else
      let (ok6, x6) := t8PrefMert d a6 b6 s (base + 6 * stride) x5
      if !ok6 then (false, x6) else
      t8PrefMert d a7 b7 s (base + 7 * stride) x6
  | d + 1, .B a0 a1 a2 a3 a4 a5 a6 a7, .Z, stride, base, acc =>
      let s := stride / 8
      let (ok0, x0) := t8PrefMert d a0 .Z s base acc
      if !ok0 then (false, x0) else
      let (ok1, x1) := t8PrefMert d a1 .Z s (base + stride) x0
      if !ok1 then (false, x1) else
      let (ok2, x2) := t8PrefMert d a2 .Z s (base + 2 * stride) x1
      if !ok2 then (false, x2) else
      let (ok3, x3) := t8PrefMert d a3 .Z s (base + 3 * stride) x2
      if !ok3 then (false, x3) else
      let (ok4, x4) := t8PrefMert d a4 .Z s (base + 4 * stride) x3
      if !ok4 then (false, x4) else
      let (ok5, x5) := t8PrefMert d a5 .Z s (base + 5 * stride) x4
      if !ok5 then (false, x5) else
      let (ok6, x6) := t8PrefMert d a6 .Z s (base + 6 * stride) x5
      if !ok6 then (false, x6) else
      t8PrefMert d a7 .Z s (base + 7 * stride) x6
  | _, _, _, _, _, acc => (false, acc)

private lemma leafPrefMert_sound :
    ∀ k base v1 v2 acc,
      1 ≤ acc →
      (leafPrefMert k base v1 v2 acc).1 = true →
      ((leafPrefMert k base v1 v2 acc).2 : ℤ) =
        (acc : ℤ) + ∑ j ∈ range k, (if base + j = 0 then (0 : ℤ) else muDelta (((v1 / 131072 ^ j) % 131072) % 4)) ∧
      1 ≤ (leafPrefMert k base v1 v2 acc).2 ∧
      ∀ m < k,
        let s : ℤ := (acc : ℤ) + ∑ j ∈ range (m + 1),
          (if base + j = 0 then (0 : ℤ) else muDelta (((v1 / 131072 ^ j) % 131072) % 4))
        (13 : ℤ) ≤ s ∧ s ≤ 115 ∧
        (base + m < 10000 → (((v2 / 128 ^ m) % 128 : ℕ) : ℤ) = s) := by
  intro k
  induction k with
  | zero =>
    intro base v1 v2 acc hacc _
    exact ⟨by simp [leafPrefMert], hacc, fun m hm => by omega⟩
  | succ k ih =>
    intro base v1 v2 acc hacc h
    dsimp only [leafPrefMert] at h ⊢
    set c := v1 % 4
    have hc_eq : (v1 % 131072) % 4 = c := Nat.mod_mod_of_dvd v1 (by decide : 4 ∣ 131072)
    set acc' := if base == 0 then acc else if c == 1 then acc + 1 else if c == 2 then acc - 1 else acc
    set ok := Nat.ble 13 acc' && Nat.ble acc' 115 &&
      (if Nat.blt base 10000 then v2 % 128 == acc' else true)
    cases hok : ok
    · simp [hok] at h
    · simp only [hok, ↓reduceIte] at h ⊢
      have hok_p : 13 ≤ acc' ∧ acc' ≤ 115 ∧ (base < 10000 → v2 % 128 = acc') := by
        simp only [ok, Bool.and_eq_true] at hok
        refine ⟨Nat.ble_eq.mp hok.1.1, Nat.ble_eq.mp hok.1.2, fun hlt => ?_⟩
        have hltb : Nat.blt base 10000 = true := Nat.blt_eq.mpr hlt
        have hm := hok.2
        simp only [hltb, ↓reduceIte, beq_iff_eq] at hm
        exact hm
      have hacc'_int : (acc' : ℤ) = (acc : ℤ) + (if base = 0 then 0 else muDelta c) := by
        by_cases hb0 : base = 0
        · simp [acc', hb0]
        · have hbe : (base == 0) = false := beq_false_of_ne hb0
          simp only [acc', hbe, Bool.false_eq_true, ↓reduceIte, hb0, muDelta]
          by_cases hc1 : c = 1
          · simp [hc1]
          · by_cases hc2 : c = 2
            · simp only [hc2, show (2 == 1) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                (by decide : (2 : ℕ) ≠ 1)]
              omega
            · simp [hc1, hc2, beq_false_of_ne hc1, beq_false_of_ne hc2]
      obtain ⟨hsum, hge1, hall⟩ := ih (base + 1) (v1 / 131072) (v2 / 128) acc' (by omega) h
      have hshift : ∀ r, ∑ j ∈ range r,
          (if base + 1 + j = 0 then (0 : ℤ) else muDelta (((v1 / 131072 / 131072 ^ j) % 131072) % 4)) =
          ∑ j ∈ range r,
          (if base + (j + 1) = 0 then (0 : ℤ) else muDelta (((v1 / 131072 ^ (j + 1)) % 131072) % 4)) := by
        intro r; apply sum_congr rfl; intro j _
        rw [Nat.div_div_eq_div_mul, pow_succ', show base + 1 + j = base + (j + 1) by omega]
      refine ⟨?_, hge1, ?_⟩
      · rw [hsum, hacc'_int, hshift k, sum_range_succ']
        simp only [pow_zero, Nat.div_one, add_zero, hc_eq]
        ring
      · intro m hm
        rcases m with _ | m
        · simp only [zero_add, add_zero, range_one, sum_singleton, pow_zero, Nat.div_one, hc_eq]
          rw [← hacc'_int]
          exact ⟨by exact_mod_cast hok_p.1, by exact_mod_cast hok_p.2.1,
                 fun hlt => by exact_mod_cast hok_p.2.2 hlt⟩
        · have hm' := hall m (by omega)
          rw [hshift (m + 1), hacc'_int] at hm'
          have hseq : (acc : ℤ) + (if base = 0 then 0 else muDelta c) +
              ∑ j ∈ range (m + 1),
                (if base + (j + 1) = 0 then (0 : ℤ) else muDelta (((v1 / 131072 ^ (j + 1)) % 131072) % 4)) =
              (acc : ℤ) + ∑ j ∈ range (m + 2),
                (if base + j = 0 then (0 : ℤ) else muDelta (((v1 / 131072 ^ j) % 131072) % 4)) := by
            symm; rw [sum_range_succ']; simp only [pow_zero, Nat.div_one, add_zero, hc_eq]; ring
          rw [hseq, show base + 1 + m = base + (m + 1) by omega,
              Nat.div_div_eq_div_mul, ← pow_succ'] at hm'
          exact hm'

private lemma t8PrefMert_sound :
    ∀ d t1 t2 base acc, T8WF d t1 → T8WF d t2 → 1 ≤ acc →
      (t8PrefMert d t1 t2 (8 ^ d) base acc).1 = true →
      ((t8PrefMert d t1 t2 (8 ^ d) base acc).2 : ℤ) =
        (acc : ℤ) + ∑ j ∈ range (8 ^ (d + 1)), (if base + j = 0 then (0 : ℤ) else muDelta (t8At 131072 d t1 j % 4)) ∧
      1 ≤ (t8PrefMert d t1 t2 (8 ^ d) base acc).2 ∧
      ∀ m < 8 ^ (d + 1),
        let s : ℤ := (acc : ℤ) + ∑ j ∈ range (m + 1),
          (if base + j = 0 then (0 : ℤ) else muDelta (t8At 131072 d t1 j % 4))
        (13 : ℤ) ≤ s ∧ s ≤ 115 ∧
        (base + m < 10000 → ((t8At 128 d t2 m : ℕ) : ℤ) = s) := by
  intro d
  induction d with
  | zero =>
    intro t1 t2 base acc w1 w2 hacc h
    cases t1 <;> cases t2
    · simp only [t8PrefMert, Bool.and_eq_true, Nat.ble_eq] at h
      refine ⟨by simp [t8PrefMert, t8At, muDelta], hacc, fun m _ => ?_⟩
      simp only [t8At, Nat.zero_mod, muDelta, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
        ↓reduceIte, ite_self, sum_const_zero, add_zero]
      exact ⟨by exact_mod_cast h.1.2, by exact_mod_cast h.2, fun hlt => by omega⟩
    · simp [t8PrefMert] at h
    · cases w2
    · simpa [t8PrefMert, t8At] using leafPrefMert_sound 8 base _ 0 acc hacc h
    · simpa [t8PrefMert, t8At] using leafPrefMert_sound 8 base _ _ acc hacc h
    · cases w2
    · cases w1
    · cases w1
    · cases w1
  | succ d ih =>
    intro t1 t2 base acc w1 w2 hacc h
    set M := 8 ^ (d + 1)
    have hdiv : M / 8 = 8 ^ d := by simp only [M]; rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
    have hMpos : 0 < M := by positivity
    have hpow : 8 ^ (d + 2) = 8 * M := by simp only [M]; ring
    match t1, t2 with
    | .Z, .Z =>
      simp only [t8PrefMert, Bool.and_eq_true, Nat.ble_eq] at h
      refine ⟨by simp [t8PrefMert, t8At, muDelta], hacc, fun m _ => ?_⟩
      simp only [t8At, Nat.zero_mod, muDelta, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
        ↓reduceIte, ite_self, sum_const_zero, add_zero]
      exact ⟨by exact_mod_cast h.1.2, by exact_mod_cast h.2, fun hlt => by omega⟩
    | .Z, .V _ => cases w2
    | .Z, .B _ _ _ _ _ _ _ _ => simp [t8PrefMert] at h
    | .V _, _ => cases w1
    | .B _ _ _ _ _ _ _ _, .V _ => cases w2
    | .B a0 a1 a2 a3 a4 a5 a6 a7, .Z =>
      rcases w1 with ⟨wa0, wa1, wa2, wa3, wa4, wa5, wa6, wa7⟩
      unfold t8PrefMert at h ⊢
      simp only [hdiv] at h ⊢
      set r0 := t8PrefMert d a0 .Z (8 ^ d) base acc
      cases hok0 : r0.1; · simp [hok0] at h
      simp only [hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r1 := t8PrefMert d a1 .Z (8 ^ d) (base + M) r0.2
      cases hok1 : r1.1; · simp [hok1] at h
      simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r2 := t8PrefMert d a2 .Z (8 ^ d) (base + 2 * M) r1.2
      cases hok2 : r2.1; · simp [hok2] at h
      simp only [hok2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r3 := t8PrefMert d a3 .Z (8 ^ d) (base + 3 * M) r2.2
      cases hok3 : r3.1; · simp [hok3] at h
      simp only [hok3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r4 := t8PrefMert d a4 .Z (8 ^ d) (base + 4 * M) r3.2
      cases hok4 : r4.1; · simp [hok4] at h
      simp only [hok4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r5 := t8PrefMert d a5 .Z (8 ^ d) (base + 5 * M) r4.2
      cases hok5 : r5.1; · simp [hok5] at h
      simp only [hok5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r6 := t8PrefMert d a6 .Z (8 ^ d) (base + 6 * M) r5.2
      cases hok6 : r6.1; · simp [hok6] at h
      simp only [hok6, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r7 := t8PrefMert d a7 .Z (8 ^ d) (base + 7 * M) r6.2
      obtain ⟨hs0, hg0', hp0⟩ := ih a0 .Z base acc wa0 (t8WF_Z d) hacc hok0
      obtain ⟨hs1, hg1', hp1⟩ := ih a1 .Z (base + M) r0.2 wa1 (t8WF_Z d) hg0' hok1
      obtain ⟨hs2, hg2', hp2⟩ := ih a2 .Z (base + 2 * M) r1.2 wa2 (t8WF_Z d) hg1' hok2
      obtain ⟨hs3, hg3', hp3⟩ := ih a3 .Z (base + 3 * M) r2.2 wa3 (t8WF_Z d) hg2' hok3
      obtain ⟨hs4, hg4', hp4⟩ := ih a4 .Z (base + 4 * M) r3.2 wa4 (t8WF_Z d) hg3' hok4
      obtain ⟨hs5, hg5', hp5⟩ := ih a5 .Z (base + 5 * M) r4.2 wa5 (t8WF_Z d) hg4' hok5
      obtain ⟨hs6, hg6', hp6⟩ := ih a6 .Z (base + 6 * M) r5.2 wa6 (t8WF_Z d) hg5' hok6
      obtain ⟨hs7, hg7', hp7⟩ := ih a7 .Z (base + 7 * M) r6.2 wa7 (t8WF_Z d) hg6' h
      let g : ℕ → ℤ := fun j => if base + j = 0 then 0 else muDelta (t8At 131072 (d + 1) (.B a0 a1 a2 a3 a4 a5 a6 a7) j % 4)
      have hge : ∀ k ck, t8Pick (.B a0 a1 a2 a3 a4 a5 a6 a7) k = ck → ∀ r ≤ M,
          ∑ j ∈ range r, (if base + k * M + j = 0 then (0 : ℤ) else muDelta (t8At 131072 d ck j % 4)) =
          ∑ j ∈ range r, g (k * M + j) := by
        intro k ck hck r hr
        apply sum_congr rfl; intro j hj
        have hjM : j < M := lt_of_lt_of_le (mem_range.mp hj) hr
        have hq : (k * M + j) / M = k := by rw [mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hjM, add_zero]
        have hrm : (k * M + j) % M = j := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjM]
        simp only [g, t8At, show (8 : ℕ) ^ (d + 1) = M from rfl, hq, hrm, hck, Nat.add_assoc]
      have hg0 : ∀ r ≤ M, ∑ j ∈ range r, (if base + j = 0 then (0 : ℤ) else muDelta (t8At 131072 d a0 j % 4)) = ∑ j ∈ range r, g j := by
        intro r hr; simpa using hge 0 a0 rfl r hr
      have hg1 : ∀ r ≤ M, ∑ j ∈ range r, (if base + M + j = 0 then (0 : ℤ) else muDelta (t8At 131072 d a1 j % 4)) = ∑ j ∈ range r, g (1 * M + j) := by
        intro r hr; simpa using hge 1 a1 rfl r hr
      have ha0 : (r0.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (1 * M), g j := by rw [hs0, hg0 M le_rfl]; simp
      have ha1 : (r1.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (2 * M), g j := by
        rw [hs1, ha0, hg1 M le_rfl, add_assoc, ← sum_range_add]; simp [two_mul]
      have ha2 : (r2.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (3 * M), g j := by
        rw [hs2, ha1, hge 2 a2 rfl M le_rfl, add_assoc, ← sum_range_add, show 2 * M + M = 3 * M by ring]
      have ha3 : (r3.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (4 * M), g j := by
        rw [hs3, ha2, hge 3 a3 rfl M le_rfl, add_assoc, ← sum_range_add, show 3 * M + M = 4 * M by ring]
      have ha4 : (r4.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (5 * M), g j := by
        rw [hs4, ha3, hge 4 a4 rfl M le_rfl, add_assoc, ← sum_range_add, show 4 * M + M = 5 * M by ring]
      have ha5 : (r5.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (6 * M), g j := by
        rw [hs5, ha4, hge 5 a5 rfl M le_rfl, add_assoc, ← sum_range_add, show 5 * M + M = 6 * M by ring]
      have ha6 : (r6.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (7 * M), g j := by
        rw [hs6, ha5, hge 6 a6 rfl M le_rfl, add_assoc, ← sum_range_add, show 6 * M + M = 7 * M by ring]
      have ha7 : (r7.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (8 * M), g j := by
        rw [hs7, ha6, hge 7 a7 rfl M le_rfl, add_assoc, ← sum_range_add, show 7 * M + M = 8 * M by ring]
      refine ⟨by rw [hpow]; exact ha7, hg7', ?_⟩
      rw [hpow]
      simp only [t8At, Nat.cast_zero]
      apply pref_split_8 (g := g) (Q := fun i s => (13 : ℤ) ≤ s ∧ s ≤ 115 ∧ (i < 10000 → (0 : ℤ) = s))
      intro k hk m hm
      interval_cases k
      · simp only [zero_mul, zero_add, add_zero, range_zero, sum_empty]; rw [← hg0 (m + 1) (by omega)]; simpa [t8At] using hp0 m hm
      · rw [← ha0, ← hg1 (m + 1) (by omega)]; simpa [one_mul, t8At] using hp1 m hm
      · rw [← ha1, ← hge 2 a2 rfl (m + 1) (by omega)]; simpa [t8At] using hp2 m hm
      · rw [← ha2, ← hge 3 a3 rfl (m + 1) (by omega)]; simpa [t8At] using hp3 m hm
      · rw [← ha3, ← hge 4 a4 rfl (m + 1) (by omega)]; simpa [t8At] using hp4 m hm
      · rw [← ha4, ← hge 5 a5 rfl (m + 1) (by omega)]; simpa [t8At] using hp5 m hm
      · rw [← ha5, ← hge 6 a6 rfl (m + 1) (by omega)]; simpa [t8At] using hp6 m hm
      · rw [← ha6, ← hge 7 a7 rfl (m + 1) (by omega)]; simpa [t8At] using hp7 m hm
    | .B a0 a1 a2 a3 a4 a5 a6 a7, .B b0 b1 b2 b3 b4 b5 b6 b7 =>
      rcases w1 with ⟨wa0, wa1, wa2, wa3, wa4, wa5, wa6, wa7⟩
      rcases w2 with ⟨wb0, wb1, wb2, wb3, wb4, wb5, wb6, wb7⟩
      unfold t8PrefMert at h ⊢
      simp only [hdiv] at h ⊢
      set r0 := t8PrefMert d a0 b0 (8 ^ d) base acc
      cases hok0 : r0.1; · simp [hok0] at h
      simp only [hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r1 := t8PrefMert d a1 b1 (8 ^ d) (base + M) r0.2
      cases hok1 : r1.1; · simp [hok1] at h
      simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r2 := t8PrefMert d a2 b2 (8 ^ d) (base + 2 * M) r1.2
      cases hok2 : r2.1; · simp [hok2] at h
      simp only [hok2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r3 := t8PrefMert d a3 b3 (8 ^ d) (base + 3 * M) r2.2
      cases hok3 : r3.1; · simp [hok3] at h
      simp only [hok3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r4 := t8PrefMert d a4 b4 (8 ^ d) (base + 4 * M) r3.2
      cases hok4 : r4.1; · simp [hok4] at h
      simp only [hok4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r5 := t8PrefMert d a5 b5 (8 ^ d) (base + 5 * M) r4.2
      cases hok5 : r5.1; · simp [hok5] at h
      simp only [hok5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r6 := t8PrefMert d a6 b6 (8 ^ d) (base + 6 * M) r5.2
      cases hok6 : r6.1; · simp [hok6] at h
      simp only [hok6, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set r7 := t8PrefMert d a7 b7 (8 ^ d) (base + 7 * M) r6.2
      obtain ⟨hs0, hg0', hp0⟩ := ih a0 b0 base acc wa0 wb0 hacc hok0
      obtain ⟨hs1, hg1', hp1⟩ := ih a1 b1 (base + M) r0.2 wa1 wb1 hg0' hok1
      obtain ⟨hs2, hg2', hp2⟩ := ih a2 b2 (base + 2 * M) r1.2 wa2 wb2 hg1' hok2
      obtain ⟨hs3, hg3', hp3⟩ := ih a3 b3 (base + 3 * M) r2.2 wa3 wb3 hg2' hok3
      obtain ⟨hs4, hg4', hp4⟩ := ih a4 b4 (base + 4 * M) r3.2 wa4 wb4 hg3' hok4
      obtain ⟨hs5, hg5', hp5⟩ := ih a5 b5 (base + 5 * M) r4.2 wa5 wb5 hg4' hok5
      obtain ⟨hs6, hg6', hp6⟩ := ih a6 b6 (base + 6 * M) r5.2 wa6 wb6 hg5' hok6
      obtain ⟨hs7, hg7', hp7⟩ := ih a7 b7 (base + 7 * M) r6.2 wa7 wb7 hg6' h
      let g : ℕ → ℤ := fun j => if base + j = 0 then 0 else muDelta (t8At 131072 (d + 1) (.B a0 a1 a2 a3 a4 a5 a6 a7) j % 4)
      have hge : ∀ k ck, t8Pick (.B a0 a1 a2 a3 a4 a5 a6 a7) k = ck → ∀ r ≤ M,
          ∑ j ∈ range r, (if base + k * M + j = 0 then (0 : ℤ) else muDelta (t8At 131072 d ck j % 4)) =
          ∑ j ∈ range r, g (k * M + j) := by
        intro k ck hck r hr
        apply sum_congr rfl; intro j hj
        have hjM : j < M := lt_of_lt_of_le (mem_range.mp hj) hr
        have hq : (k * M + j) / M = k := by rw [mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hjM, add_zero]
        have hrm : (k * M + j) % M = j := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjM]
        simp only [g, t8At, show (8 : ℕ) ^ (d + 1) = M from rfl, hq, hrm, hck, Nat.add_assoc]
      have hg0 : ∀ r ≤ M, ∑ j ∈ range r, (if base + j = 0 then (0 : ℤ) else muDelta (t8At 131072 d a0 j % 4)) = ∑ j ∈ range r, g j := by
        intro r hr; simpa using hge 0 a0 rfl r hr
      have hg1 : ∀ r ≤ M, ∑ j ∈ range r, (if base + M + j = 0 then (0 : ℤ) else muDelta (t8At 131072 d a1 j % 4)) = ∑ j ∈ range r, g (1 * M + j) := by
        intro r hr; simpa using hge 1 a1 rfl r hr
      have ha0 : (r0.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (1 * M), g j := by rw [hs0, hg0 M le_rfl]; simp
      have ha1 : (r1.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (2 * M), g j := by
        rw [hs1, ha0, hg1 M le_rfl, add_assoc, ← sum_range_add]; simp [two_mul]
      have ha2 : (r2.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (3 * M), g j := by
        rw [hs2, ha1, hge 2 a2 rfl M le_rfl, add_assoc, ← sum_range_add, show 2 * M + M = 3 * M by ring]
      have ha3 : (r3.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (4 * M), g j := by
        rw [hs3, ha2, hge 3 a3 rfl M le_rfl, add_assoc, ← sum_range_add, show 3 * M + M = 4 * M by ring]
      have ha4 : (r4.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (5 * M), g j := by
        rw [hs4, ha3, hge 4 a4 rfl M le_rfl, add_assoc, ← sum_range_add, show 4 * M + M = 5 * M by ring]
      have ha5 : (r5.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (6 * M), g j := by
        rw [hs5, ha4, hge 5 a5 rfl M le_rfl, add_assoc, ← sum_range_add, show 5 * M + M = 6 * M by ring]
      have ha6 : (r6.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (7 * M), g j := by
        rw [hs6, ha5, hge 6 a6 rfl M le_rfl, add_assoc, ← sum_range_add, show 6 * M + M = 7 * M by ring]
      have ha7 : (r7.2 : ℤ) = (acc : ℤ) + ∑ j ∈ range (8 * M), g j := by
        rw [hs7, ha6, hge 7 a7 rfl M le_rfl, add_assoc, ← sum_range_add, show 7 * M + M = 8 * M by ring]
      refine ⟨by rw [hpow]; exact ha7, hg7', ?_⟩
      intro m hm
      rw [hpow] at hm
      set k := m / M
      set r := m % M
      have hk : k < 8 := (Nat.div_lt_iff_lt_mul hMpos).mpr (by linarith)
      have hr : r < M := Nat.mod_lt m hMpos
      have hmeq : k * M + r = m := by have := Nat.div_add_mod m M; rw [mul_comm] at this; exact this
      have hm_at : ∀ ck, t8Pick (.B b0 b1 b2 b3 b4 b5 b6 b7) k = ck → t8At 128 (d + 1) (.B b0 b1 b2 b3 b4 b5 b6 b7) m = t8At 128 d ck r := by
        intro ck hck; simp only [t8At, show (8 : ℕ) ^ (d + 1) = M from rfl]; exact congrArg (fun t => t8At 128 d t r) hck
      have hsum_split : ∀ (rPrev : ℕ), (rPrev : ℤ) = (acc : ℤ) + ∑ j ∈ range (k * M), g j →
          ∀ ck, t8Pick (.B a0 a1 a2 a3 a4 a5 a6 a7) k = ck →
          (rPrev : ℤ) + ∑ j ∈ range (r + 1), (if base + k * M + j = 0 then (0 : ℤ) else muDelta (t8At 131072 d ck j % 4)) =
          (acc : ℤ) + ∑ j ∈ range (m + 1), g j := by
        intro rPrev hrp ck hck
        rw [hrp, hge k ck hck (r + 1) (by omega), add_assoc, ← sum_range_add, show k * M + (r + 1) = m + 1 by omega]
      interval_cases k
      · have h0 := hp0 r hr; rw [hm_at b0 rfl]
        have heq := hsum_split acc (by simp) a0 rfl
        simp only [zero_mul, add_zero] at heq h0 ⊢
        rw [heq, show base + r = base + m by omega] at h0; exact h0
      · have h1 := hp1 r hr; rw [hm_at b1 rfl]
        have heq := hsum_split r0.2 ha0 a1 rfl
        simp only [one_mul] at heq
        rw [heq, show base + M + r = base + m by omega] at h1; exact h1
      · have h2 := hp2 r hr; rw [hm_at b2 rfl]
        have heq := hsum_split r1.2 ha1 a2 rfl
        rw [heq, show base + 2 * M + r = base + m by omega] at h2; exact h2
      · have h3 := hp3 r hr; rw [hm_at b3 rfl]
        have heq := hsum_split r2.2 ha2 a3 rfl
        rw [heq, show base + 3 * M + r = base + m by omega] at h3; exact h3
      · have h4 := hp4 r hr; rw [hm_at b4 rfl]
        have heq := hsum_split r3.2 ha3 a4 rfl
        rw [heq, show base + 4 * M + r = base + m by omega] at h4; exact h4
      · have h5 := hp5 r hr; rw [hm_at b5 rfl]
        have heq := hsum_split r4.2 ha4 a5 rfl
        rw [heq, show base + 5 * M + r = base + m by omega] at h5; exact h5
      · have h6 := hp6 r hr; rw [hm_at b6 rfl]
        have heq := hsum_split r5.2 ha5 a6 rfl
        rw [heq, show base + 6 * M + r = base + m by omega] at h6; exact h6
      · have h7 := hp7 r hr; rw [hm_at b7 rfl]
        have heq := hsum_split r6.2 ha6 a7 rfl
        rw [heq, show base + 7 * M + r = base + m by omega] at h7; exact h7

-- Kernel certificates for Section 3!
private theorem h_wf_trees :
    t8WFb 4 pmTree = true ∧ t8WFb 4 mertTree = true ∧ t8WFb 3 pmC0 = true := by
  decide +kernel

private theorem h_euler_cert :
    t8Sum 131072 (fun i v => if i == 0 then 0 else (v / 4) * (19999 / i)) 4 pmTree 4096 0 0 = 199990000 := by
  decide +kernel

private def checkPMVal (phi_i mu_c p : ℕ) (divp : Bool) (pmq : ℕ) : Bool :=
  let pq := pmq / 4
  let mq := pmq % 4
  if divp then (phi_i == p * pq) && (mu_c == 0)
  else
    (phi_i == (p - 1) * pq) &&
    (match mq with | 1 => mu_c == 2 | 2 => mu_c == 1 | _ => mu_c == 0)

private def checkPMStep (root : T8) (phi_i mu_c p q : ℕ) : Bool :=
  checkPMVal phi_i mu_c p (q % p == 0) (getPMFrom root q)

private def spfPMPred (root : T8) (i pm_i : ℕ) : Bool :=
  if i == 0 || Nat.ble 20000 i then true
  else if i == 1 then pm_i == 5
  else
    let phi_i := pm_i / 4
    let mu_c := pm_i % 4
    let p := findSPF i
    if p == 0 then (phi_i == i - 1) && (mu_c == 2)
    else checkPMStep root phi_i mu_c p (i / p)

private theorem h_spf_pm_cert :
    t8All1 131072 (spfPMPred pmTree) 4 pmTree 4096 0 = true := by
  decide +kernel

private def TBoundsPred (q tq : ℕ) : Bool :=
  if Nat.ble 10000 q && Nat.blt q 20000 then
    Nat.ble (30395 * q * q) (100000 * tq) && Nat.ble (100000 * tq) (30403 * q * q)
  else true

private theorem h_T_bounds_cert :
    (t8PrefT TBoundsPred 4 pmTree 4096 0 0).1 = true := by
  decide +kernel

private theorem h_mert_cert :
    (t8PrefMert 4 pmTree mertTree 4096 0 64).1 = true := by
  decide +kernel

private theorem h_r1_sums_cert :
    let sM_pos := t8Sum 131072 (fun k v => if Nat.ble 1 k && Nat.ble k 1000 && v % 4 == 1 then 10000000000 / (k * k) + 1 else 0) 3 pmC0 512 0 0
    let sM_neg := t8Sum 131072 (fun k v => if Nat.ble 1 k && Nat.ble k 1000 && v % 4 == 2 then 10000000000 / (k * k) else 0) 3 pmC0 512 0 0
    let sP2_200 := t8Sum 131072 (fun k v => if Nat.ble 2 k && Nat.ble k 200 && v % 4 == 1 then 10000000 / k + 1 else 0) 3 pmC0 512 0 0
    let sP201 := t8Sum 131072 (fun k v => if Nat.ble 201 k && Nat.ble k 1000 && v % 4 == 1 then 10000000 / k + 1 else 0) 3 pmC0 512 0 0
    let sN2_200 := t8Sum 131072 (fun k v => if Nat.ble 2 k && Nat.ble k 200 && v % 4 == 2 then 10000000 / k + 1 else 0) 3 pmC0 512 0 0
    let sN201 := t8Sum 131072 (fun k v => if Nat.ble 201 k && Nat.ble k 1000 && v % 4 == 2 then 10000000 / k + 1 else 0) 3 pmC0 512 0 0
    let cP1000 := t8Sum 131072 (fun k v => if Nat.ble 1 k && Nat.ble k 1000 && v % 4 == 1 then 1 else 0) 3 pmC0 512 0 0
    let cN1000 := t8Sum 131072 (fun k v => if Nat.ble 1 k && Nat.ble k 1000 && v % 4 == 2 then 1 else 0) 3 pmC0 512 0 0
    let sT2 := t8Sum 131072 (fun k v => if Nat.ble 1001 k && Nat.ble k 3999 && v % 4 == 1 then 10000000000 / (k * k) + 1 else 0) 3 pmC0 512 0 0
    let sT1 := t8Sum 131072 (fun k v => if Nat.ble 1001 k && Nat.ble k 3999 && v % 4 == 1 then 10000000 / k + 1 else 0) 3 pmC0 512 0 0
    let cPTail := t8Sum 131072 (fun k v => if Nat.ble 1001 k && Nat.ble k 3999 && v % 4 == 1 then 1 else 0) 3 pmC0 512 0 0
    sM_pos * 100000 ≤ sM_neg * 100000 + 60797 * 10000000000 ∧
    sP2_200 ≤ 112 * 100000 ∧ sP201 ≤ 51 * 100000 ∧
    sN2_200 ≤ 215 * 100000 ∧ sN201 ≤ 48 * 100000 ∧
    cP1000 ≤ 305 ∧ cN1000 ≤ 303 ∧
    sT2 ≤ 23 * 100000 ∧ sT1 ≤ 42 * 100000 ∧ cPTail ≤ 907 := by
  decide +kernel

-- Number-theory soundness lemmas
private def getPhi (i : ℕ) : ℕ := t8At 131072 4 pmTree i / 4
private def getMuCode (i : ℕ) : ℕ := t8At 131072 4 pmTree i % 4
private def getMu (i : ℕ) : ℤ := muDelta (getMuCode i)

private lemma pmTree_wf : T8WF 4 pmTree := t8WF_of_b 4 pmTree h_wf_trees.1
private lemma mertTree_wf : T8WF 4 mertTree := t8WF_of_b 4 mertTree h_wf_trees.2.1
private lemma pmC0_wf : T8WF 3 pmC0 := t8WF_of_b 3 pmC0 h_wf_trees.2.2

private lemma pmC0_at_eq {i : ℕ} (hi : i < 4096) :
    t8At 131072 3 pmC0 i = t8At 131072 4 pmTree i := by
  rw [t8At_succ _ 3 pmTree pmTree_wf]
  have hdiv : i / 8 ^ 4 = 0 := Nat.div_eq_of_lt (by omega)
  have hmod : i % 8 ^ 4 = i := Nat.mod_eq_of_lt (by omega)
  rw [hdiv, hmod]
  rfl

private lemma totient_mul_prime {p q : ℕ} (hp : Nat.Prime p) (hq : 1 ≤ q) :
    Nat.totient (p * q) = if p ∣ q then p * Nat.totient q else (p - 1) * Nat.totient q := by
  by_cases hdvd : p ∣ q
  · rw [if_pos hdvd]
    have hq0 : q ≠ 0 := by omega
    set k := q.factorization p
    have hk_pos : 0 < k := by
      have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hq0⟩
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hmem))
    have hpk_dvd : p ^ k ∣ q := Nat.ordProj_dvd q p
    set r := q / p ^ k
    have hq_eq : q = p ^ k * r := (Nat.mul_div_cancel' hpk_dvd).symm
    have hndvd_r : ¬ p ∣ r := by
      intro hr
      have h1 : p ^ (k + 1) ∣ q := by
        obtain ⟨t, ht⟩ := hr
        refine ⟨t, ?_⟩
        rw [hq_eq, ht]; ring
      have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization hq0).mp h1
      omega
    have hcop_pr : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hndvd_r
    have hcop_k : Nat.Coprime (p ^ k) r := hcop_pr.pow_left k
    have hcop_k1 : Nat.Coprime (p ^ (k + 1)) r := hcop_pr.pow_left (k + 1)
    have hpq_eq : p * q = p ^ (k + 1) * r := by rw [hq_eq]; ring
    rw [hpq_eq, Nat.totient_mul hcop_k1, hq_eq, Nat.totient_mul hcop_k,
        Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp hk_pos]
    have hpow : p ^ k = p * p ^ (k - 1) := by
      rcases k with _ | k'
      · omega
      · simp [pow_succ']
    rw [Nat.add_sub_cancel, hpow]
    ring
  · rw [if_neg hdvd]
    rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hdvd), Nat.totient_prime hp]

private lemma prime_of_totient_eq_sub_one {n : ℕ} (hn : 2 ≤ n) (h : Nat.totient n = n - 1) :
    Nat.Prime n := by
  by_contra hnp
  have hex : ∃ d, d ∣ n ∧ 1 < d ∧ d < n := by
    have h1 := Nat.exists_dvd_of_not_prime2 (by omega) hnp
    rcases h1 with ⟨d, hd, h2, hlt⟩
    exact ⟨d, hd, by omega, hlt⟩
  rcases hex with ⟨d, hd, hd1, hdn⟩
  have hsub : (range n).filter (fun m => Nat.Coprime n m) ⊆ ((range n).erase 0).erase d := by
    intro m hm
    simp only [mem_filter, mem_range, mem_erase] at hm ⊢
    refine ⟨?_, ?_, hm.1⟩
    · intro hmd
      rw [hmd] at hm
      have hg := hm.2.gcd_eq_one
      have hgd : d ∣ Nat.gcd n d := Nat.dvd_gcd hd dvd_rfl
      rw [hg] at hgd
      have := Nat.le_of_dvd (by omega) hgd
      omega
    · intro hm0; subst hm0
      have hg := hm.2.gcd_eq_one
      simp at hg; omega
  have hcard := card_le_card hsub
  have hd_mem : d ∈ (range n).erase 0 := mem_erase.mpr ⟨by omega, mem_range.mpr hdn⟩
  have h0_mem : 0 ∈ range n := mem_range.mpr (by omega)
  rw [card_erase_of_mem hd_mem, card_erase_of_mem h0_mem, card_range] at hcard
  have htot : Nat.totient n = ((range n).filter (fun m => Nat.Coprime n m)).card := by
    rw [Nat.totient]
  omega

private lemma spf_pm_all : ∀ i < 20000, spfPMPred pmTree i (t8At 131072 4 pmTree i) = true := by
  have h0 : ∀ i, 20000 ≤ i → spfPMPred pmTree i 0 = true := by
    intro i hi
    have hble : Nat.ble 20000 i = true := Nat.ble_eq.mpr hi
    simp [spfPMPred, hble]
  have hall := t8All1_sound 131072 (spfPMPred pmTree) h0 4 pmTree 0 pmTree_wf h_spf_pm_cert
  intro i hi
  simpa using hall i (by omega)

private lemma totient_le_getPhi : ∀ i, 1 ≤ i → i < 20000 → Nat.totient i ≤ getPhi i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi1 hi2
    have hsp := spf_pm_all i hi2
    have hi0 : (i == 0) = false := beq_false_of_ne (by omega)
    have hbl : Nat.ble 20000 i = false := Bool.eq_false_iff.mpr (fun heq => by rw [Nat.ble_eq] at heq; omega)
    simp only [spfPMPred, hi0, hbl, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hsp
    by_cases h1 : i = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsp
      simp [getPhi, hsp]
    · have h1b : (i == 1) = false := beq_false_of_ne h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hsp
      rcases findSPF_spec i with hp0 | ⟨hprime, hplt, hdvd⟩
      · rw [hp0] at hsp
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsp
        have hlt : Nat.totient i < i := Nat.totient_lt i (by omega)
        change Nat.totient i ≤ t8At 131072 4 pmTree i / 4
        omega
      · set p := findSPF i
        have hpne : (p == 0) = false := beq_false_of_ne hprime.ne_zero
        simp only [hpne, Bool.false_eq_true, ↓reduceIte] at hsp
        set q := i / p
        have hqp : p * q = i := Nat.mul_div_cancel' hdvd
        have hq_ge1 : 1 ≤ q := by
          by_contra h0; simp at h0; rw [h0, mul_zero] at hqp; omega
        have hq_lt : q < i := by
          have hp2 : 2 ≤ p := hprime.two_le
          nlinarith only [hqp, hp2, hq_ge1]
        have ihq := ih q hq_lt hq_ge1 (by omega)
        simp only [checkPMStep, checkPMVal, getPMFrom_eq pmTree pmTree_wf q] at hsp
        have htot_eq := totient_mul_prime hprime hq_ge1
        rw [hqp] at htot_eq
        by_cases hqp_dvd : p ∣ q
        · have hmodq : (q % p == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hqp_dvd)
          simp only [hmodq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsp
          rw [htot_eq, if_pos hqp_dvd]
          change p * Nat.totient q ≤ t8At 131072 4 pmTree i / 4
          rw [hsp.1]
          exact Nat.mul_le_mul_left p ihq
        · have hmodq : (q % p == 0) = false := beq_false_of_ne (fun hz => hqp_dvd (Nat.dvd_of_mod_eq_zero hz))
          simp only [hmodq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsp
          rw [htot_eq, if_neg hqp_dvd]
          change (p - 1) * Nat.totient q ≤ t8At 131072 4 pmTree i / 4
          rw [hsp.1]
          exact Nat.mul_le_mul_left (p - 1) ihq

private lemma sum_totient_mul_div (M : ℕ) :
    ∑ d ∈ Icc 1 M, Nat.totient d * (M / d) = M * (M + 1) / 2 := by
  have h1 : ∑ m ∈ Icc 1 M, m = M * (M + 1) / 2 := by
    induction M with
    | zero => simp
    | succ M ih =>
      have hsp : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnm : M + 1 ∉ Icc 1 M := by simp
      rw [hsp, sum_insert hnm, ih]
      have hev : 2 ∣ M * (M + 1) := by
        rcases Nat.even_or_odd M with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      have hmul := Nat.mul_div_cancel' hev
      have h2 : 2 * (M + 1 + M * (M + 1) / 2) = (M + 1) * (M + 2) := by linarith
      rw [← h2, Nat.mul_div_cancel_left _ (by omega)]
  rw [← h1]
  have h2 : ∀ m ∈ Icc 1 M, m = ∑ d ∈ Icc 1 M, if d ∣ m then Nat.totient d else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hmM : m ≤ M := (mem_Icc.mp hm).2
    conv_lhs => rw [← Nat.sum_totient m]
    rw [← sum_filter]
    congr 1; ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), le_trans (Nat.le_of_dvd (by omega) hd) hmM⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [sum_congr rfl h2, sum_comm]
  apply sum_congr rfl
  intro d hd
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  congr 1
  have hbij : ((Icc 1 M).filter (fun m => d ∣ m)) = (Icc 1 (M / d)).image (fun k => d * k) := by
    ext m
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hm1, hmM⟩, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra h0; simp at h0; subst h0; simp at hm1
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    · rintro ⟨k, ⟨hk1, hkM⟩, rfl⟩
      refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)), ?_⟩, dvd_mul_right d k⟩
      calc d * k ≤ d * (M / d) := Nat.mul_le_mul_left d hkM
           _ ≤ M := Nat.mul_div_le M d
  rw [hbij, card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h),
      Nat.card_Icc, Nat.add_sub_cancel]

private lemma totient_eq_getPhi : ∀ i, 1 ≤ i → i < 20000 → Nat.totient i = getPhi i := by
  have heuler := h_euler_cert
  rw [show (4096 : ℕ) = 8 ^ 4 by decide,
      t8Sum_eq 131072 (fun i v => if i == 0 then 0 else (v / 4) * (19999 / i))
      (fun i => by split_ifs <;> simp) 4 pmTree 0 0 pmTree_wf] at heuler
  simp only [zero_add] at heuler
  have hsum_get : ∑ d ∈ Icc 1 19999, getPhi d * (19999 / d) = 199990000 := by
    have hsplit : ∑ j ∈ range (8 ^ 5), (if j == 0 then 0 else (t8At 131072 4 pmTree j / 4) * (19999 / j)) =
        ∑ d ∈ Icc 1 19999, getPhi d * (19999 / d) := by
      rw [← sum_subset (s₁ := Icc 1 19999) (s₂ := range (8 ^ 5))]
      · apply sum_congr rfl; intro d hd
        have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
        simp [getPhi, beq_false_of_ne (by omega : d ≠ 0)]
      · intro d hd; simp only [mem_Icc, mem_range] at hd ⊢; omega
      · intro j hj hnot
        simp only [mem_range, mem_Icc] at hj hnot
        by_cases hj0 : j = 0
        · simp [hj0]
        · have hjge : 20000 ≤ j := by omega
          have hdiv0 : 19999 / j = 0 := Nat.div_eq_of_lt (by omega)
          simp [hdiv0]
    rw [← hsplit, heuler]
  have hsum_tot : ∑ d ∈ Icc 1 19999, Nat.totient d * (19999 / d) = 199990000 := by
    have := sum_totient_mul_div 19999
    norm_num at this
    exact this
  have hle : ∀ d ∈ Icc 1 19999, Nat.totient d * (19999 / d) ≤ getPhi d * (19999 / d) := by
    intro d hd
    have hd' := mem_Icc.mp hd
    exact Nat.mul_le_mul_right _ (totient_le_getPhi d hd'.1 (by omega))
  have heq_all : ∀ d ∈ Icc 1 19999, Nat.totient d * (19999 / d) = getPhi d * (19999 / d) :=
    (sum_eq_sum_iff_of_le hle).mp (by rw [hsum_tot, hsum_get])
  intro i hi1 hi2
  have hdi := heq_all i (mem_Icc.mpr ⟨hi1, by omega⟩)
  have hpos : 0 < 19999 / i := Nat.div_pos (by omega) (by omega)
  exact Nat.eq_of_mul_eq_mul_right hpos hdi

private lemma moebius_eq_getMu : ∀ i, 1 ≤ i → i < 20000 → (ArithmeticFunction.moebius i : ℤ) = getMu i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi1 hi2
    have hsp := spf_pm_all i hi2
    have hi0 : (i == 0) = false := beq_false_of_ne (by omega)
    have hbl : Nat.ble 20000 i = false := Bool.eq_false_iff.mpr (fun heq => by rw [Nat.ble_eq] at heq; omega)
    simp only [spfPMPred, hi0, hbl, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hsp
    by_cases h1 : i = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsp
      simp [getMu, getMuCode, muDelta, hsp]
    · have h1b : (i == 1) = false := beq_false_of_ne h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hsp
      rcases findSPF_spec i with hp0 | ⟨hprime, hplt, hdvd⟩
      · rw [hp0] at hsp
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsp
        have htot : Nat.totient i = i - 1 := by
          rw [totient_eq_getPhi i hi1 hi2, getPhi, hsp.1]
        have hprime : Nat.Prime i := prime_of_totient_eq_sub_one (by omega) htot
        rw [ArithmeticFunction.moebius_apply_prime hprime]
        simp [getMu, getMuCode, muDelta, hsp.2]
      · set p := findSPF i
        have hpne : (p == 0) = false := beq_false_of_ne hprime.ne_zero
        simp only [hpne, Bool.false_eq_true, ↓reduceIte] at hsp
        set q := i / p
        have hqp : p * q = i := Nat.mul_div_cancel' hdvd
        have hq_ge1 : 1 ≤ q := by
          by_contra h0; simp at h0; rw [h0, mul_zero] at hqp; omega
        have hq_lt : q < i := by
          have hp2 : 2 ≤ p := hprime.two_le
          nlinarith only [hqp, hp2, hq_ge1]
        have ihq := ih q hq_lt hq_ge1 (by omega)
        simp only [checkPMStep, checkPMVal, getPMFrom_eq pmTree pmTree_wf q] at hsp
        by_cases hqp_dvd : p ∣ q
        · have hmodq : (q % p == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hqp_dvd)
          simp only [hmodq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsp
          have hnsf : ¬ Squarefree i := by
            intro hsf
            obtain ⟨t, ht⟩ := hqp_dvd
            have hpp : p * p ∣ i := ⟨t, by rw [← hqp, ht]; ring⟩
            exact hprime.ne_one (Nat.isUnit_iff.mp (hsf p hpp))
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf]
          simp [getMu, getMuCode, muDelta, hsp.2]
        · have hmodq : (q % p == 0) = false := beq_false_of_ne (fun hz => hqp_dvd (Nat.dvd_of_mod_eq_zero hz))
          simp only [hmodq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsp
          have hcop : Nat.Coprime p q := hprime.coprime_iff_not_dvd.mpr hqp_dvd
          rw [← hqp, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
              ArithmeticFunction.moebius_apply_prime hprime, ihq, hqp]
          have hmq := hsp.2
          change (-1 : ℤ) * muDelta (t8At 131072 4 pmTree q % 4) = muDelta (t8At 131072 4 pmTree i % 4)
          cases hm : t8At 131072 4 pmTree q % 4 with
          | zero => rw [hm] at hmq; simp at hmq; simp [muDelta, hmq]
          | succ m' =>
            cases m' with
            | zero => rw [hm] at hmq; simp at hmq; simp [muDelta, hmq]
            | succ m'' =>
              cases m'' with
              | zero => rw [hm] at hmq; simp at hmq; simp [muDelta, hmq]
              | succ m''' =>
                rw [hm] at hmq
                have hne2 : m''' + 3 ≠ 2 := by omega
                simp [muDelta, hne2] at hmq ⊢
                simp [hmq]

private lemma T_eq_prefix_sum {q : ℕ} (hq : q < 20000) :
    T q = ∑ j ∈ range (q + 1), (if j == 0 then 0 else t8At 131072 4 pmTree j / 4) := by
  rw [T]
  have hr : range (q + 1) = insert 0 (Icc 1 q) := by
    ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hr, sum_insert (by simp)]
  simp only [beq_self_eq_true, ↓reduceIte, zero_add]
  apply sum_congr rfl
  intro m hm
  have hm' := mem_Icc.mp hm
  have hne : (m == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact totient_eq_getPhi m hm'.1 (by omega)

private lemma T_bounds_10000_19999 {q : ℕ} (hq_lo : 10000 ≤ q) (hq_hi : q < 20000) :
    30395 * q ^ 2 ≤ 100000 * T q ∧ 100000 * T q ≤ 30403 * q ^ 2 := by
  have hPz : ∀ i a, 20000 ≤ i → TBoundsPred i a = true := by
    intro i a hi
    have hlt : Nat.blt i 20000 = false := Bool.eq_false_iff.mpr (fun heq => by rw [Nat.blt_eq] at heq; omega)
    simp [TBoundsPred, hlt]
  have hall := (t8PrefT_sound TBoundsPred hPz 4 pmTree 0 0 pmTree_wf h_T_bounds_cert).2
  have hq := hall q (by omega)
  simp only [zero_add] at hq
  rw [← T_eq_prefix_sum hq_hi] at hq
  have h1 : Nat.ble 10000 q = true := Nat.ble_eq.mpr hq_lo
  have h2 : Nat.blt q 20000 = true := Nat.blt_eq.mpr hq_hi
  simp only [TBoundsPred, h1, h2, Bool.and_self, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hq
  rw [sq, ← mul_assoc, ← mul_assoc]
  exact hq

private lemma Mert_eq_prefix_sum {m : ℕ} (hm : m < 20000) :
    Mert m = ∑ j ∈ range (m + 1), (if j = 0 then (0 : ℤ) else muDelta (t8At 131072 4 pmTree j % 4)) := by
  rw [Mert]
  have hr : range (m + 1) = insert 0 (Icc 1 m) := by
    ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hr, sum_insert (by simp)]
  simp only [↓reduceIte, zero_add]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_Icc.mp hk
  have hne : k ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact moebius_eq_getMu k hk'.1 (by omega)

private lemma abs_Mert_le_51 {m : ℕ} (hm : m < 20000) : |Mert m| ≤ 51 := by
  have hall := (t8PrefMert_sound 4 pmTree mertTree 0 64 pmTree_wf mertTree_wf (by omega) h_mert_cert).2.2
  have hm' := hall m (by omega)
  simp only [zero_add] at hm'
  rw [← Mert_eq_prefix_sum hm] at hm'
  rw [abs_le]
  omega

private lemma Mert_eq_getMert {m : ℕ} (hm : m < 10000) :
    Mert m = (getMertCodeFrom mertTree m : ℤ) - 64 := by
  have hall := (t8PrefMert_sound 4 pmTree mertTree 0 64 pmTree_wf mertTree_wf (by omega) h_mert_cert).2.2
  have hm' := hall m (by omega)
  simp only [zero_add] at hm'
  rw [← Mert_eq_prefix_sum (by omega)] at hm'
  have heq := hm'.2.2 (by omega)
  rw [getMertCodeFrom_eq mertTree mertTree_wf m]
  push_cast at heq
  linarith

-- Helper lemma to extract scaled real/Nat bounds from pmC0 sums
private lemma sum_pmC0_eq_Icc (f : ℕ → ℕ → ℕ) (a b : ℕ) (_ha : 1 ≤ a) (hb : b < 4096)
    (hf0 : ∀ k, f k 0 = 0) :
    t8Sum 131072 (fun k v => if Nat.ble a k && Nat.ble k b then f k (v % 4) else 0) 3 pmC0 512 0 0 =
      ∑ k ∈ Icc a b, f k (getMuCode k) := by
  rw [show (512 : ℕ) = 8 ^ 3 by decide,
      t8Sum_eq 131072 _ (fun k => by split_ifs <;> simp [hf0]) 3 pmC0 0 0 pmC0_wf]
  simp only [zero_add]
  symm
  rw [← sum_subset (s₁ := Icc a b) (s₂ := range (8 ^ 4))]
  · apply sum_congr rfl; intro k hk
    have hk' := mem_Icc.mp hk
    have h1 : Nat.ble a k = true := Nat.ble_eq.mpr hk'.1
    have h2 : Nat.ble k b = true := Nat.ble_eq.mpr hk'.2
    simp only [h1, h2, Bool.and_self, ↓reduceIte, getMuCode, pmC0_at_eq (by omega : k < 4096)]
  · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
  · intro k hk hnot
    simp only [mem_range, mem_Icc] at hk hnot
    by_cases h1 : a ≤ k
    · have h2 : ¬ k ≤ b := fun hb' => hnot ⟨h1, hb'⟩
      have hbf : Nat.ble k b = false := Bool.eq_false_iff.mpr (fun heq => by rw [Nat.ble_eq] at heq; omega)
      simp [hbf]
    · have haf : Nat.ble a k = false := Bool.eq_false_iff.mpr (fun heq => by rw [Nat.ble_eq] at heq; omega)
      simp [haf]

private lemma inv_le_div_succ {D k : ℕ} (hD : 0 < D) (hk : 1 ≤ k) :
    (1 : ℝ) / (k : ℝ) ≤ ((D / k + 1 : ℕ) : ℝ) / (D : ℝ) := by
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hkr hDr, one_mul]
  have hnat : D < (D / k + 1) * k := by
    have := Nat.lt_mul_div_succ D (by omega : 0 < k)
    rw [mul_comm] at this; exact this
  have hr : (D : ℝ) < ((D / k + 1 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hnat
  linarith

private lemma inv_sq_le_div_succ {D k : ℕ} (hD : 0 < D) (hk : 1 ≤ k) :
    (1 : ℝ) / (k : ℝ) ^ 2 ≤ ((D / (k * k) + 1 : ℕ) : ℝ) / (D : ℝ) := by
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hkr : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hkr hDr, one_mul]
  have hnat : D < (D / (k * k) + 1) * (k * k) := by
    have := Nat.lt_mul_div_succ D (Nat.mul_pos (by omega : 0 < k) (by omega : 0 < k))
    rw [mul_comm] at this; exact this
  have hr : (D : ℝ) < ((D / (k * k) + 1 : ℕ) : ℝ) * ((k : ℝ) ^ 2) := by
    have : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
    rw [← this]; exact_mod_cast hnat
  linarith

private lemma div_le_inv_sq {D k : ℕ} (hD : 0 < D) (hk : 1 ≤ k) :
    ((D / (k * k) : ℕ) : ℝ) / (D : ℝ) ≤ (1 : ℝ) / (k : ℝ) ^ 2 := by
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hkr : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hDr hkr, one_mul]
  have hnat : (D / (k * k)) * (k * k) ≤ D := Nat.div_mul_le_self D (k * k)
  have hr : ((D / (k * k) : ℕ) : ℝ) * ((k : ℝ) ^ 2) ≤ (D : ℝ) := by
    have : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
    rw [← this]; exact_mod_cast hnat
  linarith

private lemma muCode_eq_one_iff {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 20000) :
    getMuCode k = 1 ↔ (ArithmeticFunction.moebius k : ℤ) = 1 := by
  rw [moebius_eq_getMu k hk1 hk2, getMu, muDelta]
  by_cases h1 : getMuCode k = 1
  · simp [h1]
  · by_cases h2 : getMuCode k = 2
    · simp [h2]
    · simp [h1, h2]

private lemma muCode_eq_two_iff {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 20000) :
    getMuCode k = 2 ↔ (ArithmeticFunction.moebius k : ℤ) = -1 := by
  rw [moebius_eq_getMu k hk1 hk2, getMu, muDelta]
  by_cases h1 : getMuCode k = 1
  · simp [h1]
  · by_cases h2 : getMuCode k = 2
    · simp [h2]
    · simp [h1, h2]

private lemma sum_inv_bound_from_pmC0 (a b c_target num_lim : ℕ) (ha : 1 ≤ a) (hb : b < 4096)
    (hc : c_target = 1 ∨ c_target = 2)
    (hcert : t8Sum 131072 (fun k v => if Nat.ble a k && Nat.ble k b && v % 4 == c_target then 10000000 / k + 1 else 0) 3 pmC0 512 0 0 ≤ num_lim * 100000) :
    (∑ k ∈ Icc a b, if (ArithmeticFunction.moebius k : ℤ) = (if c_target = 1 then 1 else -1) then (1 : ℝ) / (k : ℝ) else 0) ≤
      (num_lim : ℝ) / 100 := by
  have hfn : (fun k v => if Nat.ble a k && Nat.ble k b && v % 4 == c_target then 10000000 / k + 1 else 0) =
      (fun k v => if Nat.ble a k && Nat.ble k b then (if v % 4 = c_target then 10000000 / k + 1 else 0) else 0) := by
    funext k v
    by_cases h1 : (Nat.ble a k && Nat.ble k b) = true
    · simp [h1]
    · have h1f : (Nat.ble a k && Nat.ble k b) = false := Bool.eq_false_iff.mpr h1
      simp [h1f]
  have hrew : t8Sum 131072 (fun k v => if Nat.ble a k && Nat.ble k b && v % 4 == c_target then 10000000 / k + 1 else 0) 3 pmC0 512 0 0 =
      ∑ k ∈ Icc a b, (if getMuCode k = c_target then 10000000 / k + 1 else 0) := by
    rw [hfn]
    exact sum_pmC0_eq_Icc (fun k c => if c = c_target then 10000000 / k + 1 else 0) a b ha hb
      (fun k => by rcases hc with rfl | rfl <;> simp)
  rw [hrew] at hcert
  have hterm : ∀ k ∈ Icc a b,
      (if (ArithmeticFunction.moebius k : ℤ) = (if c_target = 1 then 1 else -1) then (1 : ℝ) / (k : ℝ) else 0) ≤
      ((if getMuCode k = c_target then 10000000 / k + 1 else 0 : ℕ) : ℝ) / 10000000 := by
    intro k hk
    have hk' := mem_Icc.mp hk
    have hiff : (ArithmeticFunction.moebius k : ℤ) = (if c_target = 1 then 1 else -1) ↔ getMuCode k = c_target := by
      rcases hc with rfl | rfl
      · simpa using (muCode_eq_one_iff (by omega) (by omega)).symm
      · simpa using (muCode_eq_two_iff (by omega) (by omega)).symm
    by_cases hm : getMuCode k = c_target
    · rw [if_pos (hiff.mpr hm), if_pos hm]
      exact inv_le_div_succ (by norm_num) (by omega)
    · rw [if_neg (fun h => hm (hiff.mp h)), if_neg hm]; norm_num
  calc ∑ k ∈ Icc a b, (if (ArithmeticFunction.moebius k : ℤ) = (if c_target = 1 then 1 else -1) then (1 : ℝ) / (k : ℝ) else 0)
      ≤ ∑ k ∈ Icc a b, ((if getMuCode k = c_target then 10000000 / k + 1 else 0 : ℕ) : ℝ) / 10000000 := sum_le_sum hterm
    _ = ((∑ k ∈ Icc a b, if getMuCode k = c_target then 10000000 / k + 1 else 0 : ℕ) : ℝ) / 10000000 := by
        rw [← sum_div]; push_cast; rfl
    _ ≤ ((num_lim * 100000 : ℕ) : ℝ) / 10000000 := by
        apply div_le_div_of_nonneg_right (by exact_mod_cast hcert) (by norm_num)
    _ = (num_lim : ℝ) / 100 := by push_cast; ring

private lemma count_bound_from_pmC0 (a b c_target lim : ℕ) (ha : 1 ≤ a) (hb : b < 4096)
    (hc : c_target = 1 ∨ c_target = 2)
    (hcert : t8Sum 131072 (fun k v => if Nat.ble a k && Nat.ble k b && v % 4 == c_target then 1 else 0) 3 pmC0 512 0 0 ≤ lim) :
    ((Icc a b).filter (fun k => (ArithmeticFunction.moebius k : ℤ) = (if c_target = 1 then 1 else -1))).card ≤ lim := by
  have hfn : (fun k v => if Nat.ble a k && Nat.ble k b && v % 4 == c_target then 1 else 0) =
      (fun k v => if Nat.ble a k && Nat.ble k b then (if v % 4 = c_target then 1 else 0) else 0) := by
    funext k v
    by_cases h1 : (Nat.ble a k && Nat.ble k b) = true
    · simp [h1]
    · have h1f : (Nat.ble a k && Nat.ble k b) = false := Bool.eq_false_iff.mpr h1
      simp [h1f]
  have hrew : t8Sum 131072 (fun k v => if Nat.ble a k && Nat.ble k b && v % 4 == c_target then 1 else 0) 3 pmC0 512 0 0 =
      ∑ k ∈ Icc a b, (if getMuCode k = c_target then 1 else 0) := by
    rw [hfn]
    exact sum_pmC0_eq_Icc (fun _ c => if c = c_target then 1 else 0) a b ha hb
      (fun _ => by rcases hc with rfl | rfl <;> simp)
  rw [hrew] at hcert
  have hcard : ((Icc a b).filter (fun k => (ArithmeticFunction.moebius k : ℤ) = (if c_target = 1 then 1 else -1))).card =
      ∑ k ∈ Icc a b, (if getMuCode k = c_target then 1 else 0) := by
    rw [card_filter]
    apply sum_congr rfl; intro k hk
    have hk' := mem_Icc.mp hk
    have hiff : (ArithmeticFunction.moebius k : ℤ) = (if c_target = 1 then 1 else -1) ↔ getMuCode k = c_target := by
      rcases hc with rfl | rfl
      · simpa using (muCode_eq_one_iff (by omega) (by omega)).symm
      · simpa using (muCode_eq_two_iff (by omega) (by omega)).symm
    by_cases hm : getMuCode k = c_target
    · rw [if_pos (hiff.mpr hm), if_pos hm]
    · rw [if_neg (fun h => hm (hiff.mp h)), if_neg hm]
  omega

private lemma regime1_closed {q : ℕ} (hq_lo : 10000 ≤ q) (hq_hi : q < 20000) :
    3 * L q ≤ T q := by
  have hM1000 : ∑ k ∈ Icc 1 1000, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2 ≤ 60797 / 100000 := by
    have hM1000c := h_r1_sums_cert.1
    have hfn1 : (fun k v => if Nat.ble 1 k && Nat.ble k 1000 && v % 4 == 1 then 10000000000 / (k * k) + 1 else 0) =
        (fun k v => if Nat.ble 1 k && Nat.ble k 1000 then (if v % 4 = 1 then 10000000000 / (k * k) + 1 else 0) else 0) := by
      funext k v; by_cases h1 : (Nat.ble 1 k && Nat.ble k 1000) = true
      · simp [h1]
      · have h1f : (Nat.ble 1 k && Nat.ble k 1000) = false := Bool.eq_false_iff.mpr h1
        simp [h1f]
    have hfn2 : (fun k v => if Nat.ble 1 k && Nat.ble k 1000 && v % 4 == 2 then 10000000000 / (k * k) else 0) =
        (fun k v => if Nat.ble 1 k && Nat.ble k 1000 then (if v % 4 = 2 then 10000000000 / (k * k) else 0) else 0) := by
      funext k v; by_cases h1 : (Nat.ble 1 k && Nat.ble k 1000) = true
      · simp [h1]
      · have h1f : (Nat.ble 1 k && Nat.ble k 1000) = false := Bool.eq_false_iff.mpr h1
        simp [h1f]
    have hp : t8Sum 131072 (fun k v => if Nat.ble 1 k && Nat.ble k 1000 && v % 4 == 1 then 10000000000 / (k * k) + 1 else 0) 3 pmC0 512 0 0 =
        ∑ k ∈ Icc 1 1000, (if getMuCode k = 1 then 10000000000 / (k * k) + 1 else 0) := by
      rw [hfn1]; exact sum_pmC0_eq_Icc (fun k c => if c = 1 then 10000000000 / (k * k) + 1 else 0) 1 1000 (by decide) (by decide) (fun _ => by simp)
    have hn : t8Sum 131072 (fun k v => if Nat.ble 1 k && Nat.ble k 1000 && v % 4 == 2 then 10000000000 / (k * k) else 0) 3 pmC0 512 0 0 =
        ∑ k ∈ Icc 1 1000, (if getMuCode k = 2 then 10000000000 / (k * k) else 0) := by
      rw [hfn2]; exact sum_pmC0_eq_Icc (fun k c => if c = 2 then 10000000000 / (k * k) else 0) 1 1000 (by decide) (by decide) (fun _ => by simp)
    rw [hp, hn] at hM1000c
    have hterm : ∀ k ∈ Icc 1 1000, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2 ≤
        (((if getMuCode k = 1 then 10000000000 / (k * k) + 1 else 0 : ℕ) : ℝ) -
         ((if getMuCode k = 2 then 10000000000 / (k * k) else 0 : ℕ) : ℝ)) / 10000000000 := by
      intro k hk
      have hk' := mem_Icc.mp hk
      rw [moebius_eq_getMu k hk'.1 (lt_of_le_of_lt hk'.2 (by decide)), getMu, muDelta]
      by_cases h1 : getMuCode k = 1
      · rw [if_pos h1, if_pos h1, if_neg (by omega : getMuCode k ≠ 2)]
        simp only [Int.cast_one, Nat.cast_zero, sub_zero]
        exact inv_sq_le_div_succ (by norm_num) hk'.1
      · by_cases h2 : getMuCode k = 2
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
          simp only [Int.cast_neg, Int.cast_one, Nat.cast_zero, zero_sub]
          have hd := div_le_inv_sq (D := 10000000000) (by norm_num) hk'.1
          have hneg1 : (-1 : ℝ) / (k : ℝ) ^ 2 = -((1 : ℝ) / (k : ℝ) ^ 2) := by ring
          have hneg2 : -(((10000000000 / (k * k) : ℕ) : ℝ)) / 10000000000 =
              -(((10000000000 / (k * k) : ℕ) : ℝ) / 10000000000) := by ring
          linarith
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
          simp
    calc ∑ k ∈ Icc 1 1000, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Icc 1 1000, ((((if getMuCode k = 1 then 10000000000 / (k * k) + 1 else 0 : ℕ) : ℝ) -
            ((if getMuCode k = 2 then 10000000000 / (k * k) else 0 : ℕ) : ℝ)) / 10000000000) := sum_le_sum hterm
      _ = (((∑ k ∈ Icc 1 1000, if getMuCode k = 1 then 10000000000 / (k * k) + 1 else 0 : ℕ) : ℝ) -
           ((∑ k ∈ Icc 1 1000, if getMuCode k = 2 then 10000000000 / (k * k) else 0 : ℕ) : ℝ)) / 10000000000 := by
          rw [← sum_div, sum_sub_distrib]; push_cast; rfl
      _ ≤ 60797 / 100000 := by
          have hr : ((∑ k ∈ Icc 1 1000, if getMuCode k = 1 then 10000000000 / (k * k) + 1 else 0 : ℕ) : ℝ) * 100000 ≤
              ((∑ k ∈ Icc 1 1000, if getMuCode k = 2 then 10000000000 / (k * k) else 0 : ℕ) : ℝ) * 100000 +
              60797 * 10000000000 := by exact_mod_cast hM1000c
          linarith
  have hTail2 : (∑ k ∈ Icc 1001 3999, if (ArithmeticFunction.moebius k : ℤ) = 1 then (1 : ℝ) / (k : ℝ) ^ 2 else 0) ≤
      23 / 100000 := by
    have hT2c := h_r1_sums_cert.2.2.2.2.2.2.2.1
    have hfn : (fun k v => if Nat.ble 1001 k && Nat.ble k 3999 && v % 4 == 1 then 10000000000 / (k * k) + 1 else 0) =
        (fun k v => if Nat.ble 1001 k && Nat.ble k 3999 then (if v % 4 = 1 then 10000000000 / (k * k) + 1 else 0) else 0) := by
      funext k v; by_cases h1 : (Nat.ble 1001 k && Nat.ble k 3999) = true
      · simp [h1]
      · have h1f : (Nat.ble 1001 k && Nat.ble k 3999) = false := Bool.eq_false_iff.mpr h1
        simp [h1f]
    have ht : t8Sum 131072 (fun k v => if Nat.ble 1001 k && Nat.ble k 3999 && v % 4 == 1 then 10000000000 / (k * k) + 1 else 0) 3 pmC0 512 0 0 =
        ∑ k ∈ Icc 1001 3999, (if getMuCode k = 1 then 10000000000 / (k * k) + 1 else 0) := by
      rw [hfn]; exact sum_pmC0_eq_Icc (fun k c => if c = 1 then 10000000000 / (k * k) + 1 else 0) 1001 3999 (by decide) (by decide) (fun _ => by simp)
    rw [ht] at hT2c
    have hterm : ∀ k ∈ Icc 1001 3999,
        (if (ArithmeticFunction.moebius k : ℤ) = 1 then (1 : ℝ) / (k : ℝ) ^ 2 else 0) ≤
        ((if getMuCode k = 1 then 10000000000 / (k * k) + 1 else 0 : ℕ) : ℝ) / 10000000000 := by
      intro k hk
      have hk' := mem_Icc.mp hk
      have hk1 : 1 ≤ k := le_trans (by decide) hk'.1
      have hiff := muCode_eq_one_iff hk1 (lt_of_le_of_lt hk'.2 (by decide))
      by_cases hm : getMuCode k = 1
      · rw [if_pos (hiff.mp hm), if_pos hm]; exact inv_sq_le_div_succ (by norm_num) hk1
      · rw [if_neg (fun h => hm (hiff.mpr h)), if_neg hm]; norm_num
    calc ∑ k ∈ Icc 1001 3999, (if (ArithmeticFunction.moebius k : ℤ) = 1 then (1 : ℝ) / (k : ℝ) ^ 2 else 0)
        ≤ ∑ k ∈ Icc 1001 3999, ((if getMuCode k = 1 then 10000000000 / (k * k) + 1 else 0 : ℕ) : ℝ) / 10000000000 := sum_le_sum hterm
      _ = ((∑ k ∈ Icc 1001 3999, if getMuCode k = 1 then 10000000000 / (k * k) + 1 else 0 : ℕ) : ℝ) / 10000000000 := by
          rw [← sum_div]; push_cast; rfl
      _ ≤ ((23 * 100000 : ℕ) : ℝ) / 10000000000 := div_le_div_of_nonneg_right (by exact_mod_cast hT2c) (by norm_num)
      _ = 23 / 100000 := by norm_num
  have hT := T_bounds_10000_19999 hq_lo hq_hi
  exact regime1_analytic hq_lo hq_hi hT.1 hT.2
    (fun m hm => abs_Mert_le_51 (lt_of_le_of_lt hm hq_hi))
    hM1000
    (by simpa using sum_inv_bound_from_pmC0 2 200 1 112 (by decide) (by decide) (Or.inl rfl) h_r1_sums_cert.2.1)
    (by simpa using sum_inv_bound_from_pmC0 201 1000 1 51 (by decide) (by decide) (Or.inl rfl) h_r1_sums_cert.2.2.1)
    (by simpa using sum_inv_bound_from_pmC0 2 200 2 215 (by decide) (by decide) (Or.inr rfl) h_r1_sums_cert.2.2.2.1)
    (by simpa using sum_inv_bound_from_pmC0 201 1000 2 48 (by decide) (by decide) (Or.inr rfl) h_r1_sums_cert.2.2.2.2.1)
    (by simpa using count_bound_from_pmC0 1 1000 1 305 (by decide) (by decide) (Or.inl rfl) h_r1_sums_cert.2.2.2.2.2.1)
    (by simpa using count_bound_from_pmC0 1 1000 2 303 (by decide) (by decide) (Or.inr rfl) h_r1_sums_cert.2.2.2.2.2.2.1)
    hTail2
    (by simpa using sum_inv_bound_from_pmC0 1001 3999 1 42 (by decide) (by decide) (Or.inl rfl) h_r1_sums_cert.2.2.2.2.2.2.2.2.1)
    (by simpa using count_bound_from_pmC0 1001 3999 1 907 (by decide) (by decide) (Or.inl rfl) h_r1_sums_cert.2.2.2.2.2.2.2.2.2)

-- === Section 4: Linear-tangent block lemma and certified pure-Nat L_fast ===

private lemma log_1000_div_304_bounds :
    (1190727 / 1000000 : ℝ) ≤ Real.log ((1000 : ℝ) / 304) ∧
    Real.log ((1000 : ℝ) / 304) ≤ (1190728 / 1000000 : ℝ) := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    set x : ℝ := 1190727 / 2000000
    have h2x : (1190727 / 1000000 : ℝ) = x + x := by simp only [x]; ring
    rw [h2x, Real.exp_add]
    have hx_abs : |x| ≤ 1 := by simp only [x]; rw [abs_le]; constructor <;> norm_num
    have hbd := Real.exp_bound hx_abs (n := 11) (by decide)
    have hle_sum : Real.exp x ≤ (∑ m ∈ range 11, x ^ m / (Nat.factorial m : ℝ)) +
        |x| ^ 11 * ((12 : ℝ) / ((Nat.factorial 11 : ℝ) * 11)) := by
      have h1 := (abs_sub_le_iff.mp hbd).1
      norm_num at h1 ⊢
      linarith
    have hnum : (∑ m ∈ range 11, x ^ m / (Nat.factorial m : ℝ)) +
        |x| ^ 11 * ((12 : ℝ) / ((Nat.factorial 11 : ℝ) * 11)) ≤
        (18136905 / 10000000 : ℝ) := by
      simp only [x, sum_range_succ, range_zero, sum_empty, Nat.factorial]
      norm_num
    have hexp_le : Real.exp x ≤ 18136905 / 10000000 := le_trans hle_sum hnum
    have hexp_nn : 0 ≤ Real.exp x := le_of_lt (Real.exp_pos x)
    have hsq : Real.exp x * Real.exp x ≤ (18136905 / 10000000 : ℝ) * (18136905 / 10000000) :=
      mul_le_mul hexp_le hexp_le hexp_nn (by norm_num)
    linarith [hsq, (by norm_num : (18136905 / 10000000 : ℝ) * (18136905 / 10000000) ≤ 1000 / 304)]
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsum := Real.sum_le_exp_of_nonneg (x := (1190728 / 1000000 : ℝ)) (by norm_num) 12
    have hnum : (1000 : ℝ) / 304 ≤
        ∑ i ∈ range 12, (1190728 / 1000000 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial]
      norm_num
    linarith

private lemma Hcont_tangent_upper {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Hcont x y ≤ (304 / 1000 : ℝ) * x ^ 2 + (1190728 / 1000000 : ℝ) * y := by
  set y0 : ℝ := (304 / 1000 : ℝ) * x ^ 2
  have hy0 : 0 < y0 := by positivity
  have hsplit : x ^ 2 / y = (1000 / 304 : ℝ) * (y0 / y) := by
    simp only [y0]; field_simp [ne_of_gt hy]
  rw [Hcont, hsplit, Real.log_mul (by norm_num) (ne_of_gt (div_pos hy0 hy))]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hy)
  have hL0 := log_1000_div_304_bounds.2
  have h1 : y * (1 + (Real.log ((1000 : ℝ) / 304) + Real.log (y0 / y))) ≤
      y * (1 + (1190728 / 1000000 : ℝ) + (y0 / y - 1)) := by
    apply mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hy)
  have h2 : y * (1 + (1190728 / 1000000 : ℝ) + (y0 / y - 1)) =
      y0 + (1190728 / 1000000 : ℝ) * y := by
    field_simp [ne_of_gt hy]; ring
  linarith

private lemma Hcont_tangent_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (304 / 1000 : ℝ) * x ^ 2 + (1190727 / 1000000 : ℝ) * y -
      (y - (304 / 1000 : ℝ) * x ^ 2) ^ 2 / ((304 / 1000 : ℝ) * x ^ 2) ≤ Hcont x y := by
  set y0 : ℝ := (304 / 1000 : ℝ) * x ^ 2
  have hy0 : 0 < y0 := by positivity
  have hsplit : x ^ 2 / y = (1000 / 304 : ℝ) * (y0 / y) := by
    simp only [y0]; field_simp [ne_of_gt hy]
  rw [Hcont, hsplit, Real.log_mul (by norm_num) (ne_of_gt (div_pos hy0 hy))]
  have hlog : 1 - y / y0 ≤ Real.log (y0 / y) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy hy0)
    have hinv : Real.log (y0 / y) = -Real.log (y / y0) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have hL0 := log_1000_div_304_bounds.1
  have h1 : y * (1 + (1190727 / 1000000 : ℝ) + (1 - y / y0)) ≤
      y * (1 + (Real.log ((1000 : ℝ) / 304) + Real.log (y0 / y))) := by
    apply mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hy)
  have h2 : y * (1 + (1190727 / 1000000 : ℝ) + (1 - y / y0)) =
      y0 + (1190727 / 1000000 : ℝ) * y - (y - y0) ^ 2 / y0 := by
    field_simp [ne_of_gt hy0]; ring
  linarith

private lemma H_real_eq_S_add_tri {X Y : ℕ} (hY : X ^ 2 ≤ 4 * Y) :
    (H X Y : ℝ) = (S X Y : ℝ) + (X : ℝ) ^ 2 / 2 - (X : ℝ) / 2 := by
  have h1 := S_add_triangle_eq_H hY
  have hev : 2 ∣ X * (X - 1) := by
    rcases Nat.even_or_odd X with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this]; ring
  have hmul := Nat.mul_div_cancel' hev
  have hcast_tri : ((X * (X - 1) / 2 : ℕ) : ℝ) = (X : ℝ) ^ 2 / 2 - (X : ℝ) / 2 := by
    rcases X with _ | X'
    · simp
    · have hm : 2 * (( (X' + 1) * X' / 2 : ℕ) : ℝ) = ((X' + 1 : ℕ) : ℝ) * (X' : ℝ) := by
        exact_mod_cast (by simpa [Nat.add_sub_cancel] using hmul)
      push_cast at hm ⊢
      linarith
  have hHcast : (H X Y : ℝ) = (S X Y : ℝ) + ((X * (X - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast h1.symm
  linarith

private def cPos (X Yhi : ℕ) : ℕ :=
  if Nat.ble (100 * Yhi) (31 * X * X) then 440000
  else if Nat.ble (100 * Yhi) (35 * X * X) then 400000
  else 320000

private def cNeg (X Y1 : ℕ) : ℕ :=
  if Nat.ble (30 * X * X) (100 * Y1) then 960000
  else if Nat.ble (28 * X * X) (100 * Y1) then 980000
  else 1000000

private def absDiff (a b : ℕ) : ℕ :=
  if Nat.ble a b then b - a else a - b

private def qErr (X Y1 Yhi : ℕ) : ℕ :=
  let d1 := absDiff (1000 * Y1) (304 * X * X)
  let d2 := absDiff (1000 * Yhi) (304 * X * X)
  let dm := max d1 d2
  let denom := 304 * X * X
  (1000 * dm * dm + denom - 1) / denom

private lemma H_upper_linear {X Y Yhi : ℕ} (hX : 5 ≤ X) (hY_lo : 25 * X ^ 2 ≤ 100 * Y)
    (hY_le : Y ≤ Yhi) (hYhi : 100 * Yhi ≤ 45 * X ^ 2) :
    (H X Y : ℝ) ≤ (304 / 1000 : ℝ) * (X : ℝ) ^ 2 + (1190728 / 1000000 : ℝ) * (Y : ℝ) -
      (cPos X Yhi : ℝ) / 1000000 * (X : ℝ) + 5 / 2 := by
  have hY45 : 100 * Y ≤ 45 * X ^ 2 := by omega
  have hS := S_le_fcont_gen hX hY_lo hY45
  have hH := H_real_eq_S_add_tri (X := X) (Y := Y) (by nlinarith only [hY_lo])
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hYpos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by nlinarith only [hY_lo, hX])
  have htan := Hcont_tangent_upper hXpos hYpos
  have hsqrt : Real.sqrt (Y : ℝ) - (X : ℝ) ≤ -(cPos X Yhi : ℝ) / 1000000 * (X : ℝ) := by
    unfold cPos
    by_cases h31 : Nat.ble (100 * Yhi) (31 * X * X) = true
    · rw [if_pos h31]
      have h31n : 100 * Yhi ≤ 31 * X * X := Nat.ble_eq.mp h31
      have hle : Real.sqrt (Y : ℝ) ≤ (56 / 100 : ℝ) * (X : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        have : (100 : ℝ) * (Y : ℝ) ≤ 31 * (X : ℝ) * (X : ℝ) := by exact_mod_cast (by omega : 100 * Y ≤ 31 * X * X)
        nlinarith only [this, hXpos]
      norm_num; linarith
    · rw [if_neg h31]
      by_cases h35 : Nat.ble (100 * Yhi) (35 * X * X) = true
      · rw [if_pos h35]
        have h35n : 100 * Yhi ≤ 35 * X * X := Nat.ble_eq.mp h35
        have hle : Real.sqrt (Y : ℝ) ≤ (60 / 100 : ℝ) * (X : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]
          have : (100 : ℝ) * (Y : ℝ) ≤ 35 * (X : ℝ) * (X : ℝ) := by exact_mod_cast (by omega : 100 * Y ≤ 35 * X * X)
          nlinarith only [this, hXpos]
        norm_num; linarith
      · rw [if_neg h35]
        have hle : Real.sqrt (Y : ℝ) ≤ (68 / 100 : ℝ) * (X : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]
          have : (100 : ℝ) * (Y : ℝ) ≤ 45 * (X : ℝ) ^ 2 := by exact_mod_cast hY45
          nlinarith only [this, hXpos]
        norm_num; linarith
  rw [fcont] at hS
  linarith

private lemma H_lower_linear {X Y1 Y Yhi : ℕ} (hX : 5 ≤ X) (hY1_lo : 25 * X ^ 2 ≤ 100 * Y1)
    (h1 : Y1 ≤ Y) (h2 : Y ≤ Yhi) (hYhi : 100 * Yhi ≤ 45 * X ^ 2) :
    (304 / 1000 : ℝ) * (X : ℝ) ^ 2 + (1190727 / 1000000 : ℝ) * (Y : ℝ) -
      (qErr X Y1 Yhi : ℝ) / 1000000 - (cNeg X Y1 : ℝ) / 1000000 * (X : ℝ) - 9 ≤ (H X Y : ℝ) := by
  have hY_lo : 25 * X ^ 2 ≤ 100 * Y := by omega
  have hY45 : 100 * Y ≤ 45 * X ^ 2 := by omega
  have hS := fcont_le_S_gen hX hY_lo hY45
  have hH := H_real_eq_S_add_tri (X := X) (Y := Y) (by nlinarith only [hY_lo])
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hYpos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by nlinarith only [hY_lo, hX])
  have htan := Hcont_tangent_lower hXpos hYpos
  -- Bound linear term sqrt(Y) + X - 2*(Y/X) <= (cNeg X Y1 / 10^6) * X
  have hlin : Real.sqrt (Y : ℝ) + (X : ℝ) - 2 * ((Y : ℝ) / (X : ℝ)) ≤
      (cNeg X Y1 : ℝ) / 1000000 * (X : ℝ) := by
    set t : ℝ := Real.sqrt (Y : ℝ) / (X : ℝ)
    have ht_nn : 0 ≤ t := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hXpos)
    have ht_sq : t ^ 2 = (Y : ℝ) / (X : ℝ) ^ 2 := by
      simp only [t, div_pow, Real.sq_sqrt (le_of_lt hYpos)]
    have hident : Real.sqrt (Y : ℝ) + (X : ℝ) - 2 * ((Y : ℝ) / (X : ℝ)) =
        (1 - t * (2 * t - 1)) * (X : ℝ) := by
      have h1 : t * (X : ℝ) = Real.sqrt (Y : ℝ) := div_mul_cancel₀ _ (ne_of_gt hXpos)
      have h2 : t ^ 2 * (X : ℝ) = (Y : ℝ) / (X : ℝ) := by
        rw [ht_sq]; field_simp [ne_of_gt hXpos]
      nlinarith only [h1, h2]
    rw [hident]
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hXpos)
    unfold cNeg
    by_cases h30 : Nat.ble (30 * X * X) (100 * Y1) = true
    · rw [if_pos h30]
      have h30n : 30 * X * X ≤ 100 * Y1 := Nat.ble_eq.mp h30
      have ht_ge : (54 / 100 : ℝ) ≤ t := by
        have hsq : (54 / 100 : ℝ) ^ 2 ≤ t ^ 2 := by
          rw [ht_sq, le_div_iff₀ (sq_pos_of_pos hXpos)]
          have : (30 : ℝ) * (X : ℝ) * (X : ℝ) ≤ 100 * (Y : ℝ) := by exact_mod_cast (by omega : 30 * X * X ≤ 100 * Y)
          nlinarith only [this, hXpos]
        nlinarith only [hsq, ht_nn]
      norm_num; nlinarith only [ht_ge]
    · rw [if_neg h30]
      by_cases h28 : Nat.ble (28 * X * X) (100 * Y1) = true
      · rw [if_pos h28]
        have h28n : 28 * X * X ≤ 100 * Y1 := Nat.ble_eq.mp h28
        have ht_ge : (52 / 100 : ℝ) ≤ t := by
          have hsq : (52 / 100 : ℝ) ^ 2 ≤ t ^ 2 := by
            rw [ht_sq, le_div_iff₀ (sq_pos_of_pos hXpos)]
            have : (28 : ℝ) * (X : ℝ) * (X : ℝ) ≤ 100 * (Y : ℝ) := by exact_mod_cast (by omega : 28 * X * X ≤ 100 * Y)
            nlinarith only [this, hXpos]
          nlinarith only [hsq, ht_nn]
        norm_num; nlinarith only [ht_ge]
      · rw [if_neg h28]
        have ht_ge : (1 / 2 : ℝ) ≤ t := by
          have hsq : (1 / 2 : ℝ) ^ 2 ≤ t ^ 2 := by
            rw [ht_sq, le_div_iff₀ (sq_pos_of_pos hXpos)]
            have : (25 : ℝ) * (X : ℝ) ^ 2 ≤ 100 * (Y : ℝ) := by exact_mod_cast hY_lo
            nlinarith only [this, hXpos]
          nlinarith only [hsq, ht_nn]
        norm_num; nlinarith only [ht_ge]
  -- Bound quadratic error <= qErr / 10^6
  have hquad : ((Y : ℝ) - (304 / 1000 : ℝ) * (X : ℝ) ^ 2) ^ 2 / ((304 / 1000 : ℝ) * (X : ℝ) ^ 2) ≤
      (qErr X Y1 Yhi : ℝ) / 1000000 := by
    set d1 := absDiff (1000 * Y1) (304 * X * X)
    set d2 := absDiff (1000 * Yhi) (304 * X * X)
    set dm := max d1 d2
    set denom := 304 * X * X
    have hdenom_pos : 0 < denom := by simp only [denom]; nlinarith only [hX]
    have habs_cast : ∀ a b : ℕ, |(a : ℝ) - (b : ℝ)| = (absDiff a b : ℝ) := by
      intro a b
      unfold absDiff
      by_cases hab : Nat.ble a b = true
      · rw [if_pos hab]
        have hle : a ≤ b := Nat.ble_eq.mp hab
        rw [Nat.cast_sub hle, abs_of_nonpos (by exact_mod_cast Int.sub_nonpos_of_le (by exact_mod_cast hle : (a : ℤ) ≤ b))]
        ring
      · rw [if_neg hab]
        have hlt : b < a := by
          by_contra hle; exact hab (Nat.ble_eq.mpr (by omega))
        rw [Nat.cast_sub (le_of_lt hlt), abs_of_nonneg (by linarith [(by exact_mod_cast hlt : (b : ℝ) < a)])]
    have hdiff_le : |1000 * (Y : ℝ) - 304 * (X : ℝ) ^ 2| ≤ (dm : ℝ) := by
      have h1r : (Y1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast h1
      have h2r : (Y : ℝ) ≤ (Yhi : ℝ) := by exact_mod_cast h2
      have hd1 : (d1 : ℝ) ≤ (dm : ℝ) := by exact_mod_cast le_max_left d1 d2
      have hd2 : (d2 : ℝ) ≤ (dm : ℝ) := by exact_mod_cast le_max_right d1 d2
      have ha1 : |1000 * (Y1 : ℝ) - 304 * (X : ℝ) ^ 2| = (d1 : ℝ) := by
        have := habs_cast (1000 * Y1) (304 * X * X)
        push_cast at this; rw [← this]; ring_nf
      have ha2 : |1000 * (Yhi : ℝ) - 304 * (X : ℝ) ^ 2| = (d2 : ℝ) := by
        have := habs_cast (1000 * Yhi) (304 * X * X)
        push_cast at this; rw [← this]; ring_nf
      rw [abs_le]
      have hb1 := abs_le.mp (le_of_eq ha1)
      have hb2 := abs_le.mp (le_of_eq ha2)
      constructor <;> linarith
    have hsq_le : (1000 * (Y : ℝ) - 304 * (X : ℝ) ^ 2) ^ 2 ≤ (dm : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (Nat.cast_nonneg dm : (0 : ℝ) ≤ (dm : ℝ))]; exact hdiff_le)
    have hq_nat : 1000 * dm * dm ≤ qErr X Y1 Yhi * denom := by
      have hlt : 1000 * dm * dm + denom - 1 < (qErr X Y1 Yhi + 1) * denom := by
        have h1 := Nat.lt_mul_div_succ (1000 * dm * dm + denom - 1) hdenom_pos
        rw [Nat.mul_comm denom] at h1
        exact h1
      have hmul : (qErr X Y1 Yhi + 1) * denom = qErr X Y1 Yhi * denom + denom := by ring
      omega
    have hq_r : 1000 * (dm : ℝ) ^ 2 ≤ (qErr X Y1 Yhi : ℝ) * (304 * (X : ℝ) ^ 2) := by
      have h1 : ((1000 * dm * dm : ℕ) : ℝ) ≤ ((qErr X Y1 Yhi * denom : ℕ) : ℝ) := by exact_mod_cast hq_nat
      simp only [denom] at h1; push_cast at h1; nlinarith only [h1]
    have hden_pos : (0 : ℝ) < (304 / 1000 : ℝ) * (X : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 1000000)]
    nlinarith only [hsq_le, hq_r]
  rw [fcont] at hS
  linarith

-- === Combinatorial block decomposition ===

/-- Farey pairs with product at most `T n`. -/
def L_set (n : ℕ) : Finset (ℕ × ℕ) :=
  (D n).filter (fun p => p.1 * p.2 ≤ T n)

private lemma L_sdiff_identity (A q : ℕ) :
    L q + (L_set A \ L_set q).card = L A + (L_set q \ L_set A).card := by
  have h1 := card_sdiff_add_card_inter (L_set A) (L_set q)
  have h2 := card_sdiff_add_card_inter (L_set q) (L_set A)
  rw [inter_comm] at h2
  change (L_set q).card + (L_set A \ L_set q).card = (L_set A).card + (L_set q \ L_set A).card
  omega

private lemma T_mono {A q : ℕ} (h : A ≤ q) : T A ≤ T q := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx; simp only [mem_Icc] at hx ⊢; omega
  · intro _ _ _; exact Nat.zero_le _

private lemma T_sub_eq_sum_Icc {A q : ℕ} (h : A ≤ q) :
    T q - T A = ∑ s ∈ Icc (A + 1) q, Nat.totient s := by
  have hun : Icc 1 q = Icc 1 A ∪ Icc (A + 1) q := by
    ext x; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 A) (Icc (A + 1) q) := by
    rw [disjoint_left]; intro x h1 h2; simp only [mem_Icc] at h1 h2; omega
  have hTq : T q = T A + ∑ s ∈ Icc (A + 1) q, Nat.totient s := by
    rw [T, T, hun, sum_union hdisj]
  omega

private lemma card_lost_ge {A q B : ℕ} (hA : 1 ≤ A) (hAq : A ≤ q) (hqB : q ≤ B)
    (hB4 : B ^ 2 ≤ 4 * T A) :
    T q - T A ≤ (L_set A \ L_set q).card + (B - A) * (B - A - 1) := by
  let Bad : ℕ → Finset (ℕ × ℕ) := fun s =>
    ((Icc (s - A) A).filter (fun d => Nat.Coprime s d)).image (fun d => (d, s - d))
  have hsub : (Icc (A + 1) q).biUnion Bad ⊆ L_set A \ L_set q := by
    intro p hp
    simp only [mem_biUnion, Bad, mem_image, mem_filter, mem_Icc] at hp
    rcases hp with ⟨s, ⟨hs1, hsq⟩, d, ⟨⟨hd1, hd2⟩, hcop⟩, rfl⟩
    rw [mem_sdiff, L_set, mem_filter, D, mem_filter, mem_product, mem_Icc, mem_Icc]
    refine ⟨⟨⟨⟨⟨by omega, hd2⟩, ⟨by omega, by omega⟩⟩, by omega, ?_⟩, ?_⟩, ?_⟩
    · have hc : Nat.Coprime (s - d + d) d := by rwa [Nat.sub_add_cancel (by omega)]
      exact Nat.coprime_add_self_right.mp hc.symm
    · have h4 : 4 * (d * (s - d)) ≤ s ^ 2 := by
        have hsd : d + (s - d) = s := by omega
        zify [show d ≤ s by omega] at hsd ⊢
        nlinarith [sq_nonneg ((d : ℤ) - ((s : ℤ) - d))]
      have hsqB : s ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
      dsimp only; omega
    · intro hmem
      have hgt := (mem_filter.mp (mem_filter.mp hmem).1).2.1
      dsimp only at hgt; omega
  have hdisj : Set.PairwiseDisjoint (Icc (A + 1) q : Set ℕ) Bad := by
    intro s1 hs1 s2 hs2 hne
    have hs1' := mem_Icc.mp hs1
    have hs2' := mem_Icc.mp hs2
    rw [Function.onFun, disjoint_left]
    intro p hp1 hp2
    simp only [Bad, mem_image, mem_filter, mem_Icc] at hp1 hp2
    rcases hp1 with ⟨d1, ⟨⟨_, hd1u⟩, _⟩, rfl⟩
    rcases hp2 with ⟨d2, ⟨⟨_, hd2u⟩, _⟩, hEq⟩
    have h1 : d2 = d1 := congrArg Prod.fst hEq
    have h2 : s2 - d2 = s1 - d1 := congrArg Prod.snd hEq
    have h3 : d1 ≤ s1 := by omega
    have h4 : d2 ≤ s2 := by omega
    omega
  have hcard_union : ((Icc (A + 1) q).biUnion Bad).card = ∑ s ∈ Icc (A + 1) q, (Bad s).card :=
    card_biUnion hdisj
  have hcard_le := card_le_card hsub
  rw [hcard_union] at hcard_le
  have hbad_ge : ∀ s ∈ Icc (A + 1) q, Nat.totient s ≤ (Bad s).card + 2 * (s - A - 1) := by
    intro s hs
    have hs1 : A + 1 ≤ s := (mem_Icc.mp hs).1
    have hbad_eq : (Bad s).card = ((Icc (s - A) A).filter (fun d => Nat.Coprime s d)).card :=
      card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    rw [hbad_eq]
    have hphi : Nat.totient s = ((Icc 1 (s - 1)).filter (fun d => Nat.Coprime s d)).card := by
      rw [Nat.totient_eq_card_coprime]
      congr 1; ext d; simp only [mem_range, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hd, hc⟩
        have hd0 : d ≠ 0 := by rintro rfl; simp at hc; omega
        exact ⟨⟨by omega, by omega⟩, hc⟩
      · rintro ⟨⟨_, hd⟩, hc⟩; exact ⟨by omega, hc⟩
    rw [hphi]
    have hcov : (Icc 1 (s - 1)).filter (fun d => Nat.Coprime s d) ⊆
        ((Icc (s - A) A).filter (fun d => Nat.Coprime s d)) ∪
        (Icc 1 (s - A - 1) ∪ Icc (A + 1) (s - 1)) := by
      intro d hd
      simp only [mem_filter, mem_Icc, mem_union] at hd ⊢
      by_cases h1 : d ≤ s - A - 1
      · right; left; omega
      · by_cases h2 : A + 1 ≤ d
        · right; right; omega
        · left; exact ⟨⟨by omega, by omega⟩, hd.2⟩
    have hc1 := card_le_card hcov
    have hc2 := card_union_le ((Icc (s - A) A).filter (fun d => Nat.Coprime s d))
      (Icc 1 (s - A - 1) ∪ Icc (A + 1) (s - 1))
    have hc3 := card_union_le (Icc 1 (s - A - 1)) (Icc (A + 1) (s - 1))
    have hlen1 : (Icc 1 (s - A - 1)).card = s - A - 1 := by simp [Nat.card_Icc]
    have hlen2 : (Icc (A + 1) (s - 1)).card = s - A - 1 := by simp [Nat.card_Icc]; omega
    omega
  have hsum_bad := sum_le_sum hbad_ge
  rw [sum_add_distrib, ← T_sub_eq_sum_Icc hAq] at hsum_bad
  have hsum_2 : ∑ s ∈ Icc (A + 1) q, 2 * (s - A - 1) ≤ (B - A) * (B - A - 1) := by
    have hsubI : Icc (A + 1) q ⊆ Icc (A + 1) B := by
      intro x hx; simp only [mem_Icc] at hx ⊢; omega
    have hle1 : ∑ s ∈ Icc (A + 1) q, 2 * (s - A - 1) ≤ ∑ s ∈ Icc (A + 1) B, 2 * (s - A - 1) :=
      sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ => Nat.zero_le _)
    have heq2 : ∑ s ∈ Icc (A + 1) B, 2 * (s - A - 1) = (B - A) * (B - A - 1) := by
      set W := B - A
      have hbij : ∑ s ∈ Icc (A + 1) B, 2 * (s - A - 1) = ∑ i ∈ range W, 2 * i := by
        apply sum_bij (fun s _ => s - A - 1)
        · intro s hs; simp only [mem_Icc, mem_range] at hs ⊢; omega
        · intro s1 hs1 s2 hs2 heq; simp only [mem_Icc] at hs1 hs2; omega
        · intro i hi; simp only [mem_range] at hi
          exact ⟨A + 1 + i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hbij]
      clear hbij hle1 hsubI hsum_bad hbad_ge hcard_le hcard_union hdisj hsub hB4 hqB hAq hA
      induction W with
      | zero => simp
      | succ W ih =>
        rw [sum_range_succ, ih, Nat.add_sub_cancel]
        rcases W with _ | W'
        · simp
        · simp only [Nat.add_sub_cancel]
          ring
    omega
  omega

private lemma moebius_sum_divisors_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h1 := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
    ArithmeticFunction.moebius a * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) b))] at h1
  have h2 : ∑ d ∈ n.divisors,
      ArithmeticFunction.moebius d * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d)) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) := by
    apply sum_congr rfl; intro d hd
    have hdm := Nat.mem_divisors.mp hd
    have hq_ne : n / d ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd (by omega) hdm.1) (Nat.pos_of_dvd_of_pos hdm.1 (by omega))
      omega
    simp [ArithmeticFunction.zeta_apply, hq_ne]
  rw [← h2]; exact h1

private lemma sum_moebius_div_eq_totient_div {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) =
      (Nat.totient m : ℝ) / (m : ℝ) := by
  have hint : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) * ((m / d : ℕ) : ℤ) =
      (Nat.totient m : ℤ) := by
    have hstep : ∀ d ∈ m.divisors,
        (ArithmeticFunction.moebius d : ℤ) * ((m / d : ℕ) : ℤ) =
        ∑ k ∈ m.divisors, if k ∣ m / d then (ArithmeticFunction.moebius d : ℤ) * (Nat.totient k : ℤ) else 0 := by
      intro d hd
      have hdm := Nat.mem_divisors.mp hd
      have hqpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdm.1) (Nat.pos_of_dvd_of_pos hdm.1 (by omega))
      have hst : ((m / d : ℕ) : ℤ) = ∑ k ∈ (m / d).divisors, (Nat.totient k : ℤ) := by
        exact_mod_cast (Nat.sum_totient (m / d)).symm
      rw [hst, mul_sum, ← sum_filter]
      congr 1; ext k
      simp only [Nat.mem_divisors, mem_filter]
      constructor
      · rintro ⟨hk, _⟩
        exact ⟨⟨dvd_trans hk (Nat.div_dvd_of_dvd hdm.1), by omega⟩, hk⟩
      · rintro ⟨_, hk⟩
        exact ⟨hk, by omega⟩
    rw [sum_congr rfl hstep, sum_comm]
    have hinner : ∀ k ∈ m.divisors,
        (∑ d ∈ m.divisors, if k ∣ m / d then (ArithmeticFunction.moebius d : ℤ) * (Nat.totient k : ℤ) else 0) =
        if k = m then (Nat.totient m : ℤ) else 0 := by
      intro k hk
      have hkm := Nat.mem_divisors.mp hk
      have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkm.1 (by omega)
      have hqpos : 0 < m / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkm.1) hkpos
      have hfilt : (m.divisors).filter (fun d => k ∣ m / d) = (m / k).divisors := by
        ext d
        simp only [mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hdm, _⟩, ⟨t, ht⟩⟩
          refine ⟨⟨t, ?_⟩, by omega⟩
          have h1 : d * (k * t) = m := by rw [← ht, Nat.mul_div_cancel' hdm]
          have h2 : k * (d * t) = m := by linarith
          exact Nat.eq_of_mul_eq_mul_left hkpos (by rw [Nat.mul_div_cancel' hkm.1, h2])
        · rintro ⟨⟨t, ht⟩, _⟩
          have h1 : k * (d * t) = m := by rw [← ht, Nat.mul_div_cancel' hkm.1]
          have hdm : d ∣ m := ⟨k * t, by linarith⟩
          refine ⟨⟨hdm, by omega⟩, ⟨t, ?_⟩⟩
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
          exact Nat.eq_of_mul_eq_mul_left hdpos (by rw [Nat.mul_div_cancel' hdm]; linarith)
      rw [← sum_filter, hfilt, ← sum_mul, moebius_sum_divisors_eq hqpos]
      by_cases hkeq : k = m
      · subst hkeq; rw [Nat.div_self (by omega)]; simp
      · have hqne : m / k ≠ 1 := by
          intro h1
          have := Nat.mul_div_cancel' hkm.1
          rw [h1, mul_one] at this; exact hkeq this
        simp [hkeq, hqne]
    rw [sum_congr rfl hinner, sum_ite_eq' m.divisors m]
    simp [Nat.mem_divisors, show m ≠ 0 by omega]
  have hreal : ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((m / d : ℕ) : ℝ) =
      (Nat.totient m : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) hint
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at this
    exact this
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← hreal, sum_div]
  apply sum_congr rfl
  intro d hd
  have hdm := Nat.mem_divisors.mp hd
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hdm.1 (by omega))
  have hmul : (d : ℝ) * ((m / d : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdm.1
  field_simp [ne_of_gt hmpos, ne_of_gt hdpos]
  rw [← hmul]; ring

private lemma primeFactors_card_le_five {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 20000) :
    m.primeFactors.card ≤ 5 := by
  by_contra hgt
  have h6 : 6 ≤ m.primeFactors.card := by omega
  let P5 : Finset ℕ := {2, 3, 5, 7, 11}
  have hP5 : ∀ T ∈ P5.powerset, 30030 ≤ (∏ p ∈ T, p) * 13 ^ (6 - T.card) := by decide
  let S1 := m.primeFactors ∩ P5
  let S2 := m.primeFactors \ P5
  have hun : S1 ∪ S2 = m.primeFactors := by
    ext x; simp only [S1, S2, mem_union, mem_inter, mem_sdiff]; tauto
  have hdisj : Disjoint S1 S2 := by
    rw [disjoint_left]; intro x h1 h2; simp only [S1, S2, mem_inter, mem_sdiff] at h1 h2; exact h2.2 h1.2
  have hcard : S1.card + S2.card = m.primeFactors.card := by
    rw [← card_union_of_disjoint hdisj, hun]
  have hS1_sub : S1 ∈ P5.powerset := mem_powerset.mpr inter_subset_right
  have h30030 := hP5 S1 hS1_sub
  have hS2_ge : 13 ^ (6 - S1.card) ≤ ∏ p ∈ S2, p := by
    calc 13 ^ (6 - S1.card) ≤ 13 ^ S2.card := Nat.pow_le_pow_right (by decide) (by omega)
      _ = ∏ _p ∈ S2, 13 := by simp
      _ ≤ ∏ p ∈ S2, p := by
          apply prod_le_prod'
          intro p hp
          rw [mem_sdiff] at hp
          have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp.1
          have hnot : p ∉ P5 := hp.2
          by_contra hlt
          have hp13 : p < 13 := by omega
          interval_cases p <;> simp [P5] at hnot <;> norm_num at hpr
  have hprod_ge : 30030 ≤ ∏ p ∈ m.primeFactors, p := by
    rw [← hun, prod_union hdisj]
    exact le_trans h30030 (Nat.mul_le_mul_left _ hS2_ge)
  have hdvd : (∏ p ∈ m.primeFactors, p) ∣ m := Nat.prod_primeFactors_dvd m
  have hle_m : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma moebius_prod_primes :
    ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
      (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℤ) = (-1 : ℤ) ^ s.card := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert p s hp ih =>
    intro hall
    have hpr : Nat.Prime p := hall p (mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hall q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine hpr.coprime_iff_not_dvd.mpr fun hdvd => ?_
      obtain ⟨q, hqs, hpq⟩ := (hpr.prime.dvd_finsetProd_iff (fun q => q)).mp hdvd
      have hqpr := hs q hqs
      have heq := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq
      subst heq; exact hp hqs
    rw [prod_insert hp, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hpr, ih hs, card_insert_of_notMem hp, pow_succ']

private lemma card_moebius_neg_divisors_le_16 {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 20000) :
    (m.divisors.filter (fun d => (ArithmeticFunction.moebius d : ℤ) = -1)).card ≤ 16 := by
  let Neg := m.divisors.filter (fun d => (ArithmeticFunction.moebius d : ℤ) = -1)
  let OddSub := m.primeFactors.powerset.filter (fun s => Odd s.card)
  have hprod_eq : ∀ d ∈ Neg, ∏ p ∈ d.primeFactors, p = d := by
    intro d hd
    simp only [Neg, mem_filter, Nat.mem_divisors] at hd
    have hsf : Squarefree d := by
      by_contra hnsf
      have hz := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf
      rw [hz] at hd; norm_num at hd
    have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hd
    have hfac1 : ∀ p ∈ d.primeFactors, d.factorization p = 1 := by
      intro p hp
      have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hge1 : 1 ≤ d.factorization p := by
        have := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
        omega
      have hlt2 : d.factorization p < 2 := by
        by_contra hge2
        have hpp : p ^ 2 ∣ d := (hpr.pow_dvd_iff_le_factorization hd0).mpr (by omega)
        rw [sq] at hpp
        exact hpr.ne_one (Nat.isUnit_iff.mp (hsf p hpp))
      omega
    have hfp := Nat.prod_factorization_pow_eq_self hd0
    rw [Finsupp.prod, Nat.support_factorization] at hfp
    conv_rhs => rw [← hfp]
    apply prod_congr rfl; intro p hp; rw [hfac1 p hp, pow_one]
  have hmap : Neg.card ≤ OddSub.card := by
    apply card_le_card_of_injOn (fun d => d.primeFactors)
    · intro d hd
      have hd' : d ∈ Neg := mem_coe.mp hd
      have hpe := hprod_eq d hd'
      simp only [Neg, mem_filter, Nat.mem_divisors] at hd'
      have hsub : d.primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono hd'.1.1 (by omega)
      have hmu_eq : (ArithmeticFunction.moebius d : ℤ) = (-1 : ℤ) ^ d.primeFactors.card := by
        conv_lhs => rw [← hpe]
        exact moebius_prod_primes d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have hodd : Odd d.primeFactors.card := by
        rw [hmu_eq] at hd'
        rcases Nat.even_or_odd d.primeFactors.card with ⟨k, hk⟩ | hodd
        · rw [hk, ← two_mul, pow_mul] at hd'; norm_num at hd'
        · exact hodd
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr hsub, hodd⟩)
    · intro d1 hd1 d2 hd2 heq
      dsimp only at heq
      rw [← hprod_eq d1 (mem_coe.mp hd1), ← hprod_eq d2 (mem_coe.mp hd2), heq]
  have hodd_le : OddSub.card ≤ 16 := by
    by_cases hempty : m.primeFactors = ∅
    · have : OddSub = ∅ := by simp [OddSub, hempty]
      rw [this]; simp
    · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hempty
      let flip : Finset ℕ → Finset ℕ := fun s => if x ∈ s then s.erase x else insert x s
      have hflip_mem : ∀ s ∈ (OddSub : Set (Finset ℕ)), flip s ∈ ((m.primeFactors.powerset \ OddSub : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
        intro s hs
        have hs' : s ∈ OddSub := mem_coe.mp hs
        simp only [OddSub, mem_filter, mem_powerset] at hs'
        apply mem_coe.mpr
        rw [mem_sdiff, mem_powerset]
        by_cases hxs : x ∈ s
        · have hsub : s.erase x ⊆ m.primeFactors := subset_trans (erase_subset x s) hs'.1
          have hcard : (s.erase x).card + 1 = s.card := by
            have := card_erase_add_one hxs; omega
          have hnot : ¬ Odd (s.erase x).card := by
            rcases hs'.2 with ⟨k, hk⟩
            rintro ⟨j, hj⟩; omega
          simp only [flip, if_pos hxs]
          exact ⟨hsub, fun h => hnot (mem_filter.mp h).2⟩
        · have hsub : insert x s ⊆ m.primeFactors := insert_subset hx hs'.1
          have hcard : (insert x s).card = s.card + 1 := card_insert_of_notMem hxs
          have hnot : ¬ Odd (insert x s).card := by
            rcases hs'.2 with ⟨k, hk⟩
            rintro ⟨j, hj⟩; omega
          simp only [flip, if_neg hxs]
          exact ⟨hsub, fun h => hnot (mem_filter.mp h).2⟩
      have hflip_inj : Set.InjOn flip (OddSub : Set (Finset ℕ)) := by
        intro s1 _ s2 _ hEq
        have hinv : ∀ s, flip (flip s) = s := by
          intro s; simp only [flip]
          by_cases hxs : x ∈ s
          · rw [if_pos hxs, if_neg (notMem_erase x s), insert_erase hxs]
          · rw [if_neg hxs, if_pos (mem_insert_self x s), erase_insert hxs]
        rw [← hinv s1, ← hinv s2, hEq]
      have hle_diff := card_le_card_of_injOn flip hflip_mem hflip_inj
      have htot : OddSub.card + (m.primeFactors.powerset \ OddSub).card = 2 ^ m.primeFactors.card := by
        have hsub : OddSub ⊆ m.primeFactors.powerset := filter_subset _ _
        rw [add_comm, card_sdiff_add_card_eq_card hsub, card_powerset]
      have h5 := primeFactors_card_le_five hm1 hm2
      have hpow : 2 ^ m.primeFactors.card ≤ 32 := le_trans (Nat.pow_le_pow_right (by decide) h5) (by decide)
      omega
  change Neg.card ≤ 16
  omega

private lemma card_coprime_Icc_le {m N : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 20000) :
    (((Icc 1 N).filter (fun v => Nat.Coprime m v)).card : ℝ) ≤
      (N : ℝ) * ((Nat.totient m : ℝ) / (m : ℝ)) + 16 := by
  have hmob_int : (((Icc 1 N).filter (fun v => Nat.Coprime m v)).card : ℤ) =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) * ((N / d : ℕ) : ℤ) := by
    have h1 : (((Icc 1 N).filter (fun v => Nat.Coprime m v)).card : ℤ) =
        ∑ v ∈ Icc 1 N, if Nat.gcd m v = 1 then (1 : ℤ) else 0 := by
      rw [sum_boole]
    rw [h1]
    have h2 : ∀ v ∈ Icc 1 N, (if Nat.gcd m v = 1 then (1 : ℤ) else 0) =
        ∑ d ∈ m.divisors, if d ∣ v then (ArithmeticFunction.moebius d : ℤ) else 0 := by
      intro v _
      have hg_pos : 1 ≤ Nat.gcd m v := Nat.gcd_pos_of_pos_left v (by omega)
      rw [← moebius_sum_divisors_eq hg_pos, ← sum_filter]
      congr 1; ext d
      simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hd1, hd2⟩, _⟩; exact ⟨⟨hd1, by omega⟩, hd2⟩
      · rintro ⟨⟨hd1, _⟩, hd2⟩; exact ⟨⟨hd1, hd2⟩, by omega⟩
    rw [sum_congr rfl h2, sum_comm]
    apply sum_congr rfl; intro d hd
    have hdm := Nat.mem_divisors.mp hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdm.1 (by omega)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 1; norm_cast
    have hbij : ((Icc 1 N).filter (fun v => d ∣ v)) = (Icc 1 (N / d)).image (fun k => d * k) := by
      ext v; simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hv1, hvN⟩, k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra h0; simp at h0; subst h0; simp at hv1
        · exact (Nat.le_div_iff_mul_le hdpos).mpr (by linarith)
      · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
        refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)), ?_⟩, dvd_mul_right d k⟩
        calc d * k ≤ d * (N / d) := Nat.mul_le_mul_left d hkN
          _ ≤ N := Nat.mul_div_le N d
    rw [hbij, card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hdpos h),
        Nat.card_Icc, Nat.add_sub_cancel]
  have hreal : (((Icc 1 N).filter (fun v => Nat.Coprime m v)).card : ℝ) =
      ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) hmob_int
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at this
    exact this
  rw [hreal]
  have hterm : ∀ d ∈ m.divisors,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) ≤
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((N : ℝ) / (d : ℝ)) +
      (if (ArithmeticFunction.moebius d : ℤ) = -1 then (1 : ℝ) else 0) := by
    intro d hd
    have hdm := Nat.mem_divisors.mp hd
    have hdposN : 0 < d := Nat.pos_of_dvd_of_pos hdm.1 (by omega)
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdposN
    have hle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self N d
    have hge : (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hdpos]
      have := Nat.lt_mul_div_succ N hdposN
      rw [mul_comm] at this
      have hr : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast this
      linarith
    rcases moebius_cases d with h | h | h
    · simp [h]
    · simp [h]; linarith
    · simp [h]; linarith
  calc ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ)
      ≤ ∑ d ∈ m.divisors, (((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((N : ℝ) / (d : ℝ)) +
          (if (ArithmeticFunction.moebius d : ℤ) = -1 then (1 : ℝ) else 0)) := sum_le_sum hterm
    _ = (N : ℝ) * (∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) +
        (((m.divisors.filter (fun d => (ArithmeticFunction.moebius d : ℤ) = -1)).card : ℕ) : ℝ) := by
        rw [sum_add_distrib, ← sum_boole, mul_sum]
        congr 1; apply sum_congr rfl; intro d _; ring
    _ ≤ (N : ℝ) * ((Nat.totient m : ℝ) / (m : ℝ)) + 16 := by
        rw [sum_moebius_div_eq_totient_div hm1]
        have h16 : (((m.divisors.filter (fun d => (ArithmeticFunction.moebius d : ℤ) = -1)).card : ℕ) : ℝ) ≤ 16 := by
          exact_mod_cast card_moebius_neg_divisors_le_16 hm1 hm2
        linarith

private lemma card_boundary_le {A q B : ℕ} (hA : 1 ≤ A) (hAq : A ≤ q) (hqB : q ≤ B) (hB : B < 20000) :
    (((L_set q).filter (fun p => A < p.1 ∨ A < p.2)).card : ℝ) ≤
      2 * ((T B : ℝ) / (A : ℝ) ^ 2) * ((T q - T A : ℕ) : ℝ) + 32 * ((B - A : ℕ) : ℝ) := by
  let S1 := (L_set q).filter (fun p => A < p.1)
  let S2 := (L_set q).filter (fun p => A < p.2)
  have hun : (L_set q).filter (fun p => A < p.1 ∨ A < p.2) = S1 ∪ S2 := by
    ext p; simp only [S1, S2, mem_filter, mem_union]; tauto
  have hS2_eq : S2.card = S1.card := by
    apply card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [S1, S2, L_set, D, mem_filter, mem_product, mem_Icc] at hp ⊢
      exact ⟨⟨⟨⟨hp.1.1.1.2, hp.1.1.1.1⟩, by omega, hp.1.1.2.2.symm⟩, by rw [mul_comm]; exact hp.1.2⟩, hp.2⟩
    · intro p1 _ p2 _ hEq; exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [S1, S2, L_set, D, mem_filter, mem_product, mem_Icc] at hp ⊢
      exact ⟨⟨⟨⟨hp.1.1.1.2, hp.1.1.1.1⟩, by omega, hp.1.1.2.2.symm⟩, by rw [mul_comm]; exact hp.1.2⟩, hp.2⟩
  have hle_2S1 : ((L_set q).filter (fun p => A < p.1 ∨ A < p.2)).card ≤ 2 * S1.card := by
    rw [hun]; have := card_union_le S1 S2; omega
  have hS1_sub : S1 ⊆ (Icc (A + 1) q).biUnion (fun m =>
      ((Icc 1 (T q / m)).filter (fun v => Nat.Coprime m v)).image (fun v => (m, v))) := by
    rintro ⟨a, b⟩ hp
    simp only [S1, L_set, D, mem_filter, mem_product, mem_Icc, mem_biUnion, mem_image, Prod.mk.injEq] at hp ⊢
    refine ⟨a, ⟨by omega, hp.1.1.1.1.2⟩, b, ⟨⟨hp.1.1.1.2.1, ?_⟩, hp.1.1.2.2⟩, rfl, rfl⟩
    exact (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by rw [mul_comm]; exact hp.1.2)
  have hS1_card : (S1.card : ℝ) ≤ ∑ m ∈ Icc (A + 1) q,
      (((Icc 1 (T q / m)).filter (fun v => Nat.Coprime m v)).card : ℝ) := by
    have hnat : S1.card ≤ ∑ m ∈ Icc (A + 1) q, ((Icc 1 (T q / m)).filter (fun v => Nat.Coprime m v)).card := by
      calc S1.card ≤ ((Icc (A + 1) q).biUnion (fun m =>
              ((Icc 1 (T q / m)).filter (fun v => Nat.Coprime m v)).image (fun v => (m, v)))).card := card_le_card hS1_sub
        _ ≤ ∑ m ∈ Icc (A + 1) q, (((Icc 1 (T q / m)).filter (fun v => Nat.Coprime m v)).image (fun v => (m, v))).card := card_biUnion_le
        _ = ∑ m ∈ Icc (A + 1) q, ((Icc 1 (T q / m)).filter (fun v => Nat.Coprime m v)).card := by
            apply sum_congr rfl; intro m _; exact card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    exact_mod_cast hnat
  have hterm : ∀ m ∈ Icc (A + 1) q,
      (((Icc 1 (T q / m)).filter (fun v => Nat.Coprime m v)).card : ℝ) ≤
      ((T B : ℝ) / (A : ℝ) ^ 2) * (Nat.totient m : ℝ) + 16 := by
    intro m hm
    have hm' := mem_Icc.mp hm
    have h1 := card_coprime_Icc_le (N := T q / m) (by omega : 1 ≤ m) (by omega : m < 20000)
    have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hAm : (A : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : A ≤ m)
    have hTqB : (T q : ℝ) ≤ (T B : ℝ) := by exact_mod_cast T_mono hqB
    have hdiv_le : ((T q / m : ℕ) : ℝ) ≤ (T q : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hmpos]; exact_mod_cast Nat.div_mul_le_self (T q) m
    have hfrac_le : ((T q / m : ℕ) : ℝ) * ((Nat.totient m : ℝ) / (m : ℝ)) ≤
        ((T B : ℝ) / (A : ℝ) ^ 2) * (Nat.totient m : ℝ) := by
      have h1' : ((T q / m : ℕ) : ℝ) / (m : ℝ) ≤ (T B : ℝ) / (A : ℝ) ^ 2 := by
        calc ((T q / m : ℕ) : ℝ) / (m : ℝ) ≤ ((T q : ℝ) / (m : ℝ)) / (m : ℝ) :=
              div_le_div_of_nonneg_right hdiv_le (le_of_lt hmpos)
          _ = (T q : ℝ) / (m : ℝ) ^ 2 := by rw [div_div, ← sq]
          _ ≤ (T B : ℝ) / (A : ℝ) ^ 2 := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hmpos) (sq_pos_of_pos hApos)]
              have hA2m2 : (A : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith only [hAm, hApos]
              nlinarith only [hTqB, hA2m2, hApos, (Nat.cast_nonneg (T q) : (0 : ℝ) ≤ (T q : ℝ))]
      have hmul := mul_le_mul_of_nonneg_right h1' (Nat.cast_nonneg (Nat.totient m))
      have heq : ((T q / m : ℕ) : ℝ) * ((Nat.totient m : ℝ) / (m : ℝ)) =
          ((T q / m : ℕ) : ℝ) / (m : ℝ) * (Nat.totient m : ℝ) := by ring
      linarith
    linarith
  have hsum_le : (S1.card : ℝ) ≤ ((T B : ℝ) / (A : ℝ) ^ 2) * ((T q - T A : ℕ) : ℝ) + 16 * ((B - A : ℕ) : ℝ) := by
    calc (S1.card : ℝ) ≤ ∑ m ∈ Icc (A + 1) q, (((Icc 1 (T q / m)).filter (fun v => Nat.Coprime m v)).card : ℝ) := hS1_card
      _ ≤ ∑ m ∈ Icc (A + 1) q, (((T B : ℝ) / (A : ℝ) ^ 2) * (Nat.totient m : ℝ) + 16) := sum_le_sum hterm
      _ = ((T B : ℝ) / (A : ℝ) ^ 2) * (∑ m ∈ Icc (A + 1) q, (Nat.totient m : ℝ)) +
          16 * ((Icc (A + 1) q).card : ℝ) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
      _ ≤ ((T B : ℝ) / (A : ℝ) ^ 2) * ((T q - T A : ℕ) : ℝ) + 16 * ((B - A : ℕ) : ℝ) := by
          have hTsum : ∑ m ∈ Icc (A + 1) q, (Nat.totient m : ℝ) = ((T q - T A : ℕ) : ℝ) := by
            rw [T_sub_eq_sum_Icc hAq]; push_cast; rfl
          have hcardI : ((Icc (A + 1) q).card : ℝ) ≤ ((B - A : ℕ) : ℝ) := by
            have : (Icc (A + 1) q).card ≤ B - A := by simp [Nat.card_Icc]; omega
            exact_mod_cast this
          rw [hTsum]; linarith
  have h2r : (((L_set q).filter (fun p => A < p.1 ∨ A < p.2)).card : ℝ) ≤ 2 * (S1.card : ℝ) := by
    exact_mod_cast hle_2S1
  linarith

private lemma card_cross_le {A q M_P : ℕ} (hMP : 1 ≤ M_P) (hAq : A ≤ q) :
    ((((L_set q \ L_set A).filter (fun p => p.1 ≤ A ∧ p.2 ≤ A)).card : ℕ) : ℤ) ≤
      ∑ k ∈ M_P.divisors, (ArithmeticFunction.moebius k : ℤ) *
        ((H (A / k) (T q / k ^ 2) : ℤ) - (H (A / k) (T A / k ^ 2) : ℤ)) := by
  let BoxDiff := (Icc 1 A ×ˢ Icc 1 A).filter (fun p => T A < p.1 * p.2 ∧ p.1 * p.2 ≤ T q)
  let Cross := (L_set q \ L_set A).filter (fun p => p.1 ≤ A ∧ p.2 ≤ A)
  have hsub : Cross ⊆ BoxDiff.filter (fun p => Nat.gcd (Nat.gcd p.1 p.2) M_P = 1) := by
    intro p hp
    simp only [Cross, BoxDiff, L_set, D, mem_filter, mem_sdiff, mem_product, mem_Icc] at hp ⊢
    rcases hp with ⟨⟨⟨⟨⟨⟨h1l, _⟩, ⟨h2l, _⟩⟩, hsum, hcop⟩, hprod⟩, hnotA⟩, h1A, h2A⟩
    have hgt : T A < p.1 * p.2 := by
      by_contra hle
      exact hnotA ⟨⟨⟨⟨h1l, h1A⟩, ⟨h2l, h2A⟩⟩, by omega, hcop⟩, by omega⟩
    refine ⟨⟨⟨⟨h1l, h1A⟩, ⟨h2l, h2A⟩⟩, hgt, hprod⟩, ?_⟩
    rw [hcop.gcd_eq_one]; simp
  have hle1 : (Cross.card : ℤ) ≤ ((BoxDiff.filter (fun p => Nat.gcd (Nat.gcd p.1 p.2) M_P = 1)).card : ℤ) := by
    exact_mod_cast card_le_card hsub
  have hmob : ((BoxDiff.filter (fun p => Nat.gcd (Nat.gcd p.1 p.2) M_P = 1)).card : ℤ) =
      ∑ k ∈ M_P.divisors, (ArithmeticFunction.moebius k : ℤ) *
        ((BoxDiff.filter (fun p => k ∣ p.1 ∧ k ∣ p.2)).card : ℤ) := by
    have hsb : ((BoxDiff.filter (fun p => Nat.gcd (Nat.gcd p.1 p.2) M_P = 1)).card : ℤ) =
        ∑ p ∈ BoxDiff, if Nat.gcd (Nat.gcd p.1 p.2) M_P = 1 then (1 : ℤ) else 0 := by
      rw [sum_boole]
    rw [hsb]
    have hpt : ∀ p ∈ BoxDiff, (if Nat.gcd (Nat.gcd p.1 p.2) M_P = 1 then (1 : ℤ) else 0) =
        ∑ k ∈ M_P.divisors, if k ∣ p.1 ∧ k ∣ p.2 then (ArithmeticFunction.moebius k : ℤ) else 0 := by
      intro p _
      have hgpos : 1 ≤ Nat.gcd (Nat.gcd p.1 p.2) M_P := Nat.gcd_pos_of_pos_right _ (by omega)
      rw [← moebius_sum_divisors_eq hgpos, ← sum_filter]
      congr 1; ext k
      simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, _⟩; exact ⟨⟨h3, by omega⟩, h1, h2⟩
      · rintro ⟨⟨h3, _⟩, h1, h2⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, by omega⟩
    rw [sum_congr rfl hpt, sum_comm]
    apply sum_congr rfl; intro k _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hfib : ∀ k ∈ M_P.divisors,
      ((BoxDiff.filter (fun p => k ∣ p.1 ∧ k ∣ p.2)).card : ℤ) =
      (H (A / k) (T q / k ^ 2) : ℤ) - (H (A / k) (T A / k ^ 2) : ℤ) := by
    intro k hk
    have hkpos : 0 < k := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hk).1 (by omega)
    let Qq := (Icc 1 (A / k) ×ˢ Icc 1 (A / k)).filter (fun p => p.1 * p.2 ≤ T q / k ^ 2)
    let QA := (Icc 1 (A / k) ×ˢ Icc 1 (A / k)).filter (fun p => p.1 * p.2 ≤ T A / k ^ 2)
    have hQA_sub : QA ⊆ Qq := by
      intro p hp; simp only [QA, Qq, mem_filter] at hp ⊢
      exact ⟨hp.1, le_trans hp.2 (Nat.div_le_div_right (T_mono hAq))⟩
    have hbij : (BoxDiff.filter (fun p => k ∣ p.1 ∧ k ∣ p.2)).card = (Qq \ QA).card := by
      apply card_bij (fun p _ => (p.1 / k, p.2 / k))
      · intro p hp
        simp only [BoxDiff, Qq, QA, mem_filter, mem_sdiff, mem_product, mem_Icc] at hp ⊢
        rcases hp with ⟨⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, hgt, hle⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩
        have hu_eq : p.1 / k = u := by rw [hu, Nat.mul_div_cancel_left _ hkpos]
        have hv_eq : p.2 / k = v := by rw [hv, Nat.mul_div_cancel_left _ hkpos]
        rw [hu_eq, hv_eq]
        have hu1 : 1 ≤ u := by by_contra h0; simp at h0; subst h0; simp at hu; omega
        have hv1 : 1 ≤ v := by by_contra h0; simp at h0; subst h0; simp at hv; omega
        have hku : u ≤ A / k := (Nat.le_div_iff_mul_le hkpos).mpr (by rw [mul_comm, ← hu]; exact h1u)
        have hkv : v ≤ A / k := (Nat.le_div_iff_mul_le hkpos).mpr (by rw [mul_comm, ← hv]; exact h2u)
        have hmul_le : u * v ≤ T q / k ^ 2 :=
          (Nat.le_div_iff_mul_le (pow_pos hkpos 2)).mpr (by calc u * v * k ^ 2 = (k * u) * (k * v) := by ring
            _ = p.1 * p.2 := by rw [hu, hv]
            _ ≤ T q := hle)
        have hnot : ¬ (u * v ≤ T A / k ^ 2) := by
          intro hleA
          have h1 : u * v * k ^ 2 ≤ T A := (Nat.le_div_iff_mul_le (pow_pos hkpos 2)).mp hleA
          have h2 : p.1 * p.2 = u * v * k ^ 2 := by rw [hu, hv]; ring
          omega
        exact ⟨⟨⟨⟨hu1, hku⟩, ⟨hv1, hkv⟩⟩, hmul_le⟩, fun h => hnot h.2⟩
      · intro p1 hp1 p2 hp2 hEq
        simp only [mem_filter] at hp1 hp2
        have h1 : p1.1 / k = p2.1 / k := congrArg Prod.fst hEq
        have h2 : p1.2 / k = p2.2 / k := congrArg Prod.snd hEq
        exact Prod.ext
          (by rw [← Nat.mul_div_cancel' hp1.2.1, ← Nat.mul_div_cancel' hp2.2.1, h1])
          (by rw [← Nat.mul_div_cancel' hp1.2.2, ← Nat.mul_div_cancel' hp2.2.2, h2])
      · intro r hr
        simp only [Qq, QA, mem_filter, mem_sdiff, mem_product, mem_Icc] at hr
        rcases hr with ⟨⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hle⟩, hnotA⟩
        refine ⟨(k * r.1, k * r.2), ?_, Prod.ext (Nat.mul_div_cancel_left _ hkpos) (Nat.mul_div_cancel_left _ hkpos)⟩
        simp only [BoxDiff, mem_filter, mem_product, mem_Icc]
        have hgt : T A < k * r.1 * (k * r.2) := by
          by_contra hleA
          have hdiv : r.1 * r.2 ≤ T A / k ^ 2 :=
            (Nat.le_div_iff_mul_le (pow_pos hkpos 2)).mpr (by calc r.1 * r.2 * k ^ 2 = k * r.1 * (k * r.2) := by ring
              _ ≤ T A := by omega)
          exact hnotA ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hdiv⟩
        have hle' : k * r.1 * (k * r.2) ≤ T q := by
          have := (Nat.le_div_iff_mul_le (pow_pos hkpos 2)).mp hle
          calc k * r.1 * (k * r.2) = r.1 * r.2 * k ^ 2 := by ring
            _ ≤ T q := this
        refine ⟨⟨⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)),
            le_trans (Nat.mul_le_mul_left k hu2) (Nat.mul_div_le A k)⟩,
          ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)),
            le_trans (Nat.mul_le_mul_left k hv2) (Nat.mul_div_le A k)⟩⟩, hgt, hle'⟩,
          dvd_mul_right k _, dvd_mul_right k _⟩
    have hdiff : (Qq \ QA).card + QA.card = Qq.card := card_sdiff_add_card_eq_card hQA_sub
    have hnat : (BoxDiff.filter (fun p => k ∣ p.1 ∧ k ∣ p.2)).card + H (A / k) (T A / k ^ 2) =
        H (A / k) (T q / k ^ 2) := by
      rw [hbij]; exact hdiff
    omega
  rw [hmob] at hle1
  have hcongr : ∑ k ∈ M_P.divisors, (ArithmeticFunction.moebius k : ℤ) *
      ((BoxDiff.filter (fun p => k ∣ p.1 ∧ k ∣ p.2)).card : ℤ) =
      ∑ k ∈ M_P.divisors, (ArithmeticFunction.moebius k : ℤ) *
        ((H (A / k) (T q / k ^ 2) : ℤ) - (H (A / k) (T A / k ^ 2) : ℤ)) := by
    apply sum_congr rfl; intro k hk; rw [hfib k hk]
  linarith

-- === Certified pure-Nat fast H, L, and block checker ===

private def isqrtStep (Y r : ℕ) : ℕ :=
  if r == 0 then 0 else (r + Y / r) / 2

private def isqrtIter (Y : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => isqrtIter Y k (isqrtStep Y r)

private def isqrtFast (Y : ℕ) : ℕ :=
  if Y == 0 then 0
  else
    let r0 :=
      if Nat.ble 1000000 Y then 6000
      else if Nat.ble 10000 Y then 1000
      else if Nat.ble 100 Y then 100
      else Y
    let r := isqrtIter Y 8 r0
    if Nat.blt Y (r * r) then r - 1 else r

private def hyperSumLoop (Y : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, u, acc => hyperSumLoop Y n (u + 1) (acc + Y / u)

private lemma hyperSumLoop_eq (Y : ℕ) :
    ∀ n u acc, hyperSumLoop Y n u acc = acc + ∑ j ∈ range n, Y / (u + j) := by
  intro n
  induction n with
  | zero => intro u acc; simp [hyperSumLoop]
  | succ n ih =>
    intro u acc
    rw [hyperSumLoop, ih, sum_range_succ']
    have hcongr : ∑ j ∈ range n, Y / (u + 1 + j) = ∑ j ∈ range n, Y / (u + (j + 1)) := by
      apply sum_congr rfl; intro j _; rw [show u + 1 + j = u + (j + 1) by omega]
    rw [hcongr, add_zero]; omega

private def hFast (X Y : ℕ) : Bool × ℕ :=
  if X == 0 || Y == 0 then (true, 0)
  else
    let M := Y / X
    if Nat.ble X M then (true, X * X)
    else
      let R := isqrtFast Y
      if Nat.ble (R * R) Y && Nat.blt Y ((R + 1) * (R + 1)) then
        let s := hyperSumLoop Y (R - M) (M + 1) 0
        (true, 2 * s + 2 * M * X - R * R)
      else (false, 0)

private lemma hFast_sound {X Y h : ℕ} (hok : hFast X Y = (true, h)) : H X Y = h := by
  unfold hFast at hok
  by_cases h0 : (X == 0 || Y == 0) = true
  · simp only [h0, ↓reduceIte, Prod.mk.injEq] at hok
    rw [← hok.2]
    simp only [Bool.or_eq_true, beq_iff_eq] at h0
    rcases h0 with rfl | rfl
    · simp [H]
    · simp only [H, card_eq_zero, filter_eq_empty_iff, mem_product, mem_Icc]
      rintro ⟨u, v⟩ ⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩; nlinarith
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    have hX0 : 0 < X := by
      by_contra hle; apply h0; simp [show X = 0 by omega]
    have hY0 : 0 < Y := by
      by_contra hle; apply h0; simp [show Y = 0 by omega]
    set M := Y / X
    by_cases hXM : Nat.ble X M = true
    · simp only [hXM, ↓reduceIte, Prod.mk.injEq] at hok
      rw [← hok.2]
      have hXleM : X ≤ M := Nat.ble_eq.mp hXM
      have hX2Y : X * X ≤ Y := le_trans (Nat.mul_le_mul_right X hXleM) (Nat.div_mul_le_self Y X)
      have hflt : (Icc 1 X ×ˢ Icc 1 X).filter (fun p => p.1 * p.2 ≤ Y) = Icc 1 X ×ˢ Icc 1 X := by
        rw [filter_eq_self]
        intro p hp; simp only [mem_product, mem_Icc] at hp
        exact le_trans (Nat.mul_le_mul hp.1.2 hp.2.2) hX2Y
      rw [H, hflt, card_product, Nat.card_Icc, Nat.add_sub_cancel]
    · simp only [hXM, Bool.false_eq_true, ↓reduceIte] at hok
      have hMltX : M < X := by
        by_contra hge; exact hXM (Nat.ble_eq.mpr (by omega))
      have hYleX2 : Y ≤ X ^ 2 := by
        have h1 : Y < (M + 1) * X := by simpa [M, mul_comm] using Nat.lt_mul_div_succ Y hX0
        have h2 : (M + 1) * X ≤ X * X := Nat.mul_le_mul_right X (by omega)
        rw [sq]; omega
      set R := isqrtFast Y
      by_cases hsq : (Nat.ble (R * R) Y && Nat.blt Y ((R + 1) * (R + 1))) = true
      · simp only [hsq, ↓reduceIte, Prod.mk.injEq] at hok
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hsq
        have hR_eq : R = Nat.sqrt Y := Nat.eq_sqrt.mpr hsq
        have hMleR : M ≤ R := by
          rw [hR_eq]; apply Nat.le_sqrt.mpr
          have h1 : M * M ≤ M * X := Nat.mul_le_mul_left M (le_of_lt hMltX)
          exact le_trans h1 (Nat.div_mul_le_self Y X)
        have hsum_eq : hyperSumLoop Y (R - M) (M + 1) 0 = ∑ u ∈ Icc (M + 1) R, Y / u := by
          rw [hyperSumLoop_eq, zero_add]
          apply sum_bij (fun j _ => M + 1 + j)
          · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
          · intro j1 _ j2 _ heq; omega
          · intro u hu; simp only [mem_Icc] at hu
            exact ⟨u - (M + 1), mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        have hhyp := H_eq_hyperbola hYleX2
        rw [← hR_eq, ← hsum_eq, sq] at hhyp
        rcases hok with ⟨_, rfl⟩
        change H X Y = 2 * hyperSumLoop Y (R - M) (M + 1) 0 + 2 * M * X - R * R
        dsimp only [M] at hhyp ⊢
        omega
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hok
        exact absurd hok.1 (by decide)

-- Fast S X Y via hFast + triangle check
private def sFast (X Y : ℕ) : Bool × ℕ :=
  if Nat.ble (X * X) (4 * Y) then
    let (ok, h) := hFast X Y
    (ok, h - X * (X - 1) / 2)
  else (false, 0)

private lemma sFast_sound {X Y s : ℕ} (hok : sFast X Y = (true, s)) : S X Y = s := by
  unfold sFast at hok
  by_cases h4 : Nat.ble (X * X) (4 * Y) = true
  · simp only [h4, ↓reduceIte] at hok
    have h4n : X ^ 2 ≤ 4 * Y := by rw [sq]; exact Nat.ble_eq.mp h4
    cases hf : hFast X Y with
    | mk ok h =>
      rw [hf] at hok
      simp only [Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      have hH := hFast_sound hf
      have hS := S_add_triangle_eq_H h4n
      omega
  · simp only [h4, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hok
    exact absurd hok.1 (by decide)

-- Pruned T8 walk computing (ok, pos, neg) for 1 <= k <= lim (skipping k | M_skip if M_skip != 0)
private def leafLPN (q B lim M_skip : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | 0, _, _, pos, neg => (true, pos, neg)
  | rem + 1, k, v, pos, neg =>
      if Nat.blt lim k then (true, pos, neg)
      else if k == 0 || (M_skip != 0 && Nat.ble k M_skip && M_skip % k == 0) then
        leafLPN q B lim M_skip rem (k + 1) (v / 131072) pos neg
      else
        let mc := v % 4
        if mc == 1 then
          let (ok, s) := sFast (q / k) (B / (k * k))
          if ok then leafLPN q B lim M_skip rem (k + 1) (v / 131072) (pos + s) neg
          else (false, pos, neg)
        else if mc == 2 then
          let (ok, s) := sFast (q / k) (B / (k * k))
          if ok then leafLPN q B lim M_skip rem (k + 1) (v / 131072) pos (neg + s)
          else (false, pos, neg)
        else
          leafLPN q B lim M_skip rem (k + 1) (v / 131072) pos neg

private def t8LPN (q B lim M_skip : ℕ) : ℕ → T8 → ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | _, .Z, _, base, pos, neg => (Nat.blt lim base || Nat.ble 20000 base, pos, neg)
  | 0, .V v, _, base, pos, neg =>
      if Nat.blt lim base then (true, pos, neg) else leafLPN q B lim M_skip 8 base v pos neg
  | d + 1, .B c0 c1 c2 c3 c4 c5 c6 c7, stride, base, pos, neg =>
      if Nat.blt lim base then (true, pos, neg)
      else
        let s := stride / 8
        let (ok0, p0, n0) := t8LPN q B lim M_skip d c0 s base pos neg
        if !ok0 then (false, p0, n0) else
        let (ok1, p1, n1) := t8LPN q B lim M_skip d c1 s (base + stride) p0 n0
        if !ok1 then (false, p1, n1) else
        let (ok2, p2, n2) := t8LPN q B lim M_skip d c2 s (base + 2 * stride) p1 n1
        if !ok2 then (false, p2, n2) else
        let (ok3, p3, n3) := t8LPN q B lim M_skip d c3 s (base + 3 * stride) p2 n2
        if !ok3 then (false, p3, n3) else
        let (ok4, p4, n4) := t8LPN q B lim M_skip d c4 s (base + 4 * stride) p3 n3
        if !ok4 then (false, p4, n4) else
        let (ok5, p5, n5) := t8LPN q B lim M_skip d c5 s (base + 5 * stride) p4 n4
        if !ok5 then (false, p5, n5) else
        let (ok6, p6, n6) := t8LPN q B lim M_skip d c6 s (base + 6 * stride) p5 n5
        if !ok6 then (false, p6, n6) else
        t8LPN q B lim M_skip d c7 s (base + 7 * stride) p6 n6
  | _, _, _, _, pos, neg => (false, pos, neg)

private def lpnTerm (q B lim M_skip k mc : ℕ) : ℤ :=
  if 1 ≤ k ∧ k ≤ lim ∧ ¬ (M_skip ≠ 0 ∧ k ∣ M_skip) then
    muDelta mc * (S (q / k) (B / k ^ 2) : ℤ)
  else 0

private lemma leafLPN_sound (q B lim M_skip : ℕ) :
    ∀ rem base v pos neg,
      (leafLPN q B lim M_skip rem base v pos neg).1 = true →
      ((leafLPN q B lim M_skip rem base v pos neg).2.1 : ℤ) -
        ((leafLPN q B lim M_skip rem base v pos neg).2.2 : ℤ) =
        ((pos : ℤ) - (neg : ℤ)) +
        ∑ j ∈ range rem, lpnTerm q B lim M_skip (base + j) (((v / 131072 ^ j) % 131072) % 4) := by
  intro rem
  induction rem with
  | zero => intro base v pos neg _; simp [leafLPN]
  | succ rem ih =>
    intro base v pos neg h
    dsimp only [leafLPN] at h ⊢
    by_cases hgt : Nat.blt lim base = true
    · simp only [hgt, ↓reduceIte] at h ⊢
      have hlim : lim < base := Nat.blt_eq.mp hgt
      have hzero : ∑ j ∈ range (rem + 1), lpnTerm q B lim M_skip (base + j) (((v / 131072 ^ j) % 131072) % 4) = 0 := by
        apply sum_eq_zero; intro j _; unfold lpnTerm; rw [if_neg (by omega)]
      rw [hzero, add_zero]
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hle : base ≤ lim := by by_contra hlt; exact hgt (Nat.blt_eq.mpr (by omega))
      have hshift : ∑ j ∈ range rem, lpnTerm q B lim M_skip (base + 1 + j) (((v / 131072 / 131072 ^ j) % 131072) % 4) =
          ∑ j ∈ range rem, lpnTerm q B lim M_skip (base + (j + 1)) (((v / 131072 ^ (j + 1)) % 131072) % 4) := by
        apply sum_congr rfl; intro j _
        rw [Nat.div_div_eq_div_mul, pow_succ', show base + 1 + j = base + (j + 1) by omega]
      have hmod4 : (v % 131072) % 4 = v % 4 := Nat.mod_mod_of_dvd v (by decide : 4 ∣ 131072)
      have hskip_iff : (base == 0 || (M_skip != 0 && Nat.ble base M_skip && M_skip % base == 0)) = true ↔
          ¬ (1 ≤ base ∧ base ≤ lim ∧ ¬ (M_skip ≠ 0 ∧ base ∣ M_skip)) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Nat.ble_eq]
        constructor
        · rintro (rfl | ⟨⟨hM0, hble⟩, hmod0⟩)
          · omega
          · intro h1; exact h1.2.2 ⟨hM0, Nat.dvd_of_mod_eq_zero hmod0⟩
        · intro hnot
          by_cases hb0 : base = 0
          · exact Or.inl hb0
          · right
            have hdiv : M_skip ≠ 0 ∧ base ∣ M_skip := by
              by_contra hnd; exact hnot ⟨by omega, hle, hnd⟩
            exact ⟨⟨hdiv.1, Nat.le_of_dvd (by omega) hdiv.2⟩, Nat.mod_eq_zero_of_dvd hdiv.2⟩
      by_cases hsk : (base == 0 || (M_skip != 0 && Nat.ble base M_skip && M_skip % base == 0)) = true
      · simp only [hsk, ↓reduceIte] at h ⊢
        rw [ih (base + 1) (v / 131072) pos neg h, hshift, sum_range_succ']
        simp only [pow_zero, Nat.div_one, add_zero, hmod4]
        have h0 : lpnTerm q B lim M_skip base (v % 4) = 0 := by
          unfold lpnTerm; rw [if_neg (hskip_iff.mp hsk)]
        rw [h0]; ring
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at h ⊢
        have hcond : 1 ≤ base ∧ base ≤ lim ∧ ¬ (M_skip ≠ 0 ∧ base ∣ M_skip) := by
          by_contra hnot; exact hsk (hskip_iff.mpr hnot)
        by_cases hm1 : (v % 4 == 1) = true
        · simp only [hm1, ↓reduceIte] at h ⊢
          have hm1e : v % 4 = 1 := beq_iff_eq.mp hm1
          cases hs : sFast (q / base) (B / (base * base)) with
          | mk ok s =>
            rw [hs] at h
            cases ok
            · simp at h
            · simp only [↓reduceIte] at h ⊢
              have hS : S (q / base) (B / base ^ 2) = s := by
                rw [sq]; exact sFast_sound hs
              rw [ih (base + 1) (v / 131072) (pos + s) neg h, hshift, sum_range_succ']
              simp only [pow_zero, Nat.div_one, add_zero, hmod4, lpnTerm, if_pos hcond, hm1e, muDelta, ↓reduceIte, hS]
              push_cast; ring
        · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hm1n : v % 4 ≠ 1 := fun heq => hm1 (beq_iff_eq.mpr heq)
          by_cases hm2 : (v % 4 == 2) = true
          · simp only [hm2, ↓reduceIte] at h ⊢
            have hm2e : v % 4 = 2 := beq_iff_eq.mp hm2
            cases hs : sFast (q / base) (B / (base * base)) with
            | mk ok s =>
              rw [hs] at h
              cases ok
              · simp at h
              · simp only [↓reduceIte] at h ⊢
                have hS : S (q / base) (B / base ^ 2) = s := by
                  rw [sq]; exact sFast_sound hs
                rw [ih (base + 1) (v / 131072) pos (neg + s) h, hshift, sum_range_succ']
                simp only [pow_zero, Nat.div_one, add_zero, hmod4, lpnTerm, if_pos hcond, hm2e, muDelta,
                  (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, hS]
                push_cast; ring
          · simp only [hm2, Bool.false_eq_true, ↓reduceIte] at h ⊢
            have hm2n : v % 4 ≠ 2 := fun heq => hm2 (beq_iff_eq.mpr heq)
            rw [ih (base + 1) (v / 131072) pos neg h, hshift, sum_range_succ']
            simp only [pow_zero, Nat.div_one, add_zero, hmod4, lpnTerm, if_pos hcond, muDelta,
              if_neg hm1n, if_neg hm2n, zero_mul]

private lemma t8LPN_sound (q B lim M_skip : ℕ) (hlim : lim < 20000) :
    ∀ d t base pos neg, T8WF d t →
      (t8LPN q B lim M_skip d t (8 ^ d) base pos neg).1 = true →
      ((t8LPN q B lim M_skip d t (8 ^ d) base pos neg).2.1 : ℤ) -
        ((t8LPN q B lim M_skip d t (8 ^ d) base pos neg).2.2 : ℤ) =
        ((pos : ℤ) - (neg : ℤ)) +
        ∑ j ∈ range (8 ^ (d + 1)), lpnTerm q B lim M_skip (base + j) (t8At 131072 d t j % 4) := by
  intro d
  induction d with
  | zero =>
    intro t base pos neg hwf h
    cases t with
    | Z =>
      simp only [t8LPN, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h ⊢
      have hzero : ∑ j ∈ range (8 ^ 1), lpnTerm q B lim M_skip (base + j) (t8At 131072 0 .Z j % 4) = 0 := by
        apply sum_eq_zero; intro j _; unfold lpnTerm; rw [if_neg (by omega)]
      rw [hzero, add_zero]
    | V v =>
      unfold t8LPN at h ⊢
      by_cases hgt : Nat.blt lim base = true
      · simp only [hgt, ↓reduceIte] at h ⊢
        have hlim' : lim < base := Nat.blt_eq.mp hgt
        have hzero : ∑ j ∈ range (8 ^ 1), lpnTerm q B lim M_skip (base + j) (t8At 131072 0 (.V v) j % 4) = 0 := by
          apply sum_eq_zero; intro j _; unfold lpnTerm; rw [if_neg (by omega)]
        rw [hzero, add_zero]
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at h ⊢
        simpa [t8At, pow_one] using leafLPN_sound q B lim M_skip 8 base v pos neg h
    | B _ _ _ _ _ _ _ _ => cases hwf
  | succ d ih =>
    intro t base pos neg hwf h
    cases t with
    | Z =>
      simp only [t8LPN, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h ⊢
      have hzero : ∑ j ∈ range (8 ^ (d + 2)), lpnTerm q B lim M_skip (base + j) (t8At 131072 (d + 1) .Z j % 4) = 0 := by
        apply sum_eq_zero; intro j _; unfold lpnTerm; rw [if_neg (by omega)]
      rw [hzero, add_zero]
    | V _ => cases hwf
    | B c0 c1 c2 c3 c4 c5 c6 c7 =>
      rcases hwf with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
      set M := 8 ^ (d + 1)
      have hdiv : M / 8 = 8 ^ d := by simp only [M]; rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
      have hMpos : 0 < M := by positivity
      unfold t8LPN at h ⊢
      by_cases hgt : Nat.blt lim base = true
      · simp only [hgt, ↓reduceIte] at h ⊢
        have hlim' : lim < base := Nat.blt_eq.mp hgt
        have hzero : ∑ j ∈ range (8 ^ (d + 2)), lpnTerm q B lim M_skip (base + j) (t8At 131072 (d + 1) (.B c0 c1 c2 c3 c4 c5 c6 c7) j % 4) = 0 := by
          apply sum_eq_zero; intro j _; unfold lpnTerm; rw [if_neg (by omega)]
        rw [hzero, add_zero]
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte, hdiv] at h ⊢
        set r0 := t8LPN q B lim M_skip d c0 (8 ^ d) base pos neg
        cases hok0 : r0.1; · simp [hok0] at h
        simp only [hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        set r1 := t8LPN q B lim M_skip d c1 (8 ^ d) (base + M) r0.2.1 r0.2.2
        cases hok1 : r1.1; · simp [hok1] at h
        simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        set r2 := t8LPN q B lim M_skip d c2 (8 ^ d) (base + 2 * M) r1.2.1 r1.2.2
        cases hok2 : r2.1; · simp [hok2] at h
        simp only [hok2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        set r3 := t8LPN q B lim M_skip d c3 (8 ^ d) (base + 3 * M) r2.2.1 r2.2.2
        cases hok3 : r3.1; · simp [hok3] at h
        simp only [hok3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        set r4 := t8LPN q B lim M_skip d c4 (8 ^ d) (base + 4 * M) r3.2.1 r3.2.2
        cases hok4 : r4.1; · simp [hok4] at h
        simp only [hok4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        set r5 := t8LPN q B lim M_skip d c5 (8 ^ d) (base + 5 * M) r4.2.1 r4.2.2
        cases hok5 : r5.1; · simp [hok5] at h
        simp only [hok5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        set r6 := t8LPN q B lim M_skip d c6 (8 ^ d) (base + 6 * M) r5.2.1 r5.2.2
        cases hok6 : r6.1; · simp [hok6] at h
        simp only [hok6, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        set r7 := t8LPN q B lim M_skip d c7 (8 ^ d) (base + 7 * M) r6.2.1 r6.2.2
        have hs0 := ih c0 base pos neg w0 hok0
        have hs1 := ih c1 (base + M) r0.2.1 r0.2.2 w1 hok1
        have hs2 := ih c2 (base + 2 * M) r1.2.1 r1.2.2 w2 hok2
        have hs3 := ih c3 (base + 3 * M) r2.2.1 r2.2.2 w3 hok3
        have hs4 := ih c4 (base + 4 * M) r3.2.1 r3.2.2 w4 hok4
        have hs5 := ih c5 (base + 5 * M) r4.2.1 r4.2.2 w5 hok5
        have hs6 := ih c6 (base + 6 * M) r5.2.1 r5.2.2 w6 hok6
        have hs7 := ih c7 (base + 7 * M) r6.2.1 r6.2.2 w7 h
        let g : ℕ → ℤ := fun j => lpnTerm q B lim M_skip (base + j) (t8At 131072 (d + 1) (.B c0 c1 c2 c3 c4 c5 c6 c7) j % 4)
        have hge : ∀ k ck, t8Pick (.B c0 c1 c2 c3 c4 c5 c6 c7) k = ck →
            ∑ j ∈ range M, lpnTerm q B lim M_skip (base + k * M + j) (t8At 131072 d ck j % 4) =
            ∑ j ∈ range M, g (k * M + j) := by
          intro k ck hck
          apply sum_congr rfl; intro j hj
          have hjM : j < M := mem_range.mp hj
          have hq : (k * M + j) / M = k := by rw [mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hjM, add_zero]
          have hrm : (k * M + j) % M = j := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjM]
          simp only [g, t8At, show (8 : ℕ) ^ (d + 1) = M from rfl, hq, hrm, hck, Nat.add_assoc]
        have hg0 : ∑ j ∈ range M, lpnTerm q B lim M_skip (base + j) (t8At 131072 d c0 j % 4) = ∑ j ∈ range M, g j := by
          simpa using hge 0 c0 rfl
        have hg1 : ∑ j ∈ range M, lpnTerm q B lim M_skip (base + M + j) (t8At 131072 d c1 j % 4) = ∑ j ∈ range M, g (M + j) := by
          simpa using hge 1 c1 rfl
        have hpow : 8 ^ (d + 2) = 8 * M := by simp only [M]; ring
        rw [hpow]
        have h8 : ∑ j ∈ range (8 * M), g j =
            (∑ j ∈ range M, g j) + (∑ j ∈ range M, g (M + j)) +
            (∑ j ∈ range M, g (2 * M + j)) + (∑ j ∈ range M, g (3 * M + j)) +
            (∑ j ∈ range M, g (4 * M + j)) + (∑ j ∈ range M, g (5 * M + j)) +
            (∑ j ∈ range M, g (6 * M + j)) + (∑ j ∈ range M, g (7 * M + j)) := by
          rw [show 8 * M = 7 * M + M by ring, sum_range_add]
          rw [show 7 * M = 6 * M + M by ring, sum_range_add]
          rw [show 6 * M = 5 * M + M by ring, sum_range_add]
          rw [show 5 * M = 4 * M + M by ring, sum_range_add]
          rw [show 4 * M = 3 * M + M by ring, sum_range_add]
          rw [show 3 * M = 2 * M + M by ring, sum_range_add]
          rw [show 2 * M = M + M by ring, sum_range_add]
        rw [h8, hs7, hs6, hs5, hs4, hs3, hs2, hs1, hs0, hg0, hg1,
            hge 2 c2 rfl, hge 3 c3 rfl, hge 4 c4 rfl, hge 5 c5 rfl, hge 6 c6 rfl, hge 7 c7 rfl]
        ring

-- Exact Mertens-6 tail (X = 1..6) using cached lo-1 tree lookups!
private def triProds : ℕ → List (ℕ × ℕ)
  | 1 => [(1, 1)]
  | 2 => [(2, 2), (4, 1)]
  | 3 => [(3, 2), (4, 1), (6, 2), (9, 1)]
  | 4 => [(4, 2), (6, 2), (8, 2), (9, 1), (12, 2), (16, 1)]
  | 5 => [(5, 2), (8, 2), (9, 1), (10, 2), (12, 2), (15, 2), (16, 1), (20, 2), (25, 1)]
  | 6 => [(6, 2), (10, 2), (12, 4), (15, 2), (16, 1), (18, 2), (20, 2), (24, 2), (25, 1), (30, 2), (36, 1)]
  | _ => []

private def triList : ℕ → List (ℕ × ℕ)
  | 1 => [(1, 1)]
  | 2 => [(1, 2), (2, 1), (2, 2)]
  | 3 => [(1, 3), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]
  | 4 => [(1, 4), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4)]
  | 5 => [(1, 5), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 2), (4, 3), (4, 4), (4, 5),
          (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)]
  | 6 => [(1, 6), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 3), (4, 4), (4, 5), (4, 6),
          (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6)]
  | _ => []

private lemma triList_spec : ∀ X ∈ Icc 1 6,
    (Icc 1 X ×ˢ Icc 1 X).filter (fun p => X < p.1 + p.2) = (triList X).toFinset ∧ (triList X).Nodup := by
  decide +kernel

private lemma S_eq_triProds_sum (X Y : ℕ) (hX1 : 1 ≤ X) (hX6 : X ≤ 6) :
    S X Y = ((triProds X).map (fun pm => if pm.1 ≤ Y then pm.2 else 0)).sum := by
  have hS_sum : S X Y = ∑ p ∈ (Icc 1 X ×ˢ Icc 1 X).filter (fun p => X < p.1 + p.2),
      if p.1 * p.2 ≤ Y then 1 else 0 := by
    rw [S, ← card_filter, filter_filter]
  obtain ⟨hset, hnd⟩ := triList_spec X (mem_Icc.mpr ⟨hX1, hX6⟩)
  rw [hS_sum, hset, List.sum_toFinset _ hnd]
  have h2 : ∀ a : ℕ, (if a ≤ Y then (1 : ℕ) else 0) + (if a ≤ Y then 1 else 0) = if a ≤ Y then 2 else 0 := by
    intro a; split_ifs <;> rfl
  have h4 : ∀ a : ℕ, (if a ≤ Y then (1 : ℕ) else 0) + (if a ≤ Y then 1 else 0) + (if a ≤ Y then 1 else 0) + (if a ≤ Y then 1 else 0) = if a ≤ Y then 4 else 0 := by
    intro a; split_ifs <;> rfl
  interval_cases X
  · simp [triList, triProds]
  · simp only [triList, triProds, List.map, List.sum_cons, List.sum_nil, add_zero, Nat.reduceMul]
    linarith only [h2 2]
  · simp only [triList, triProds, List.map, List.sum_cons, List.sum_nil, add_zero, Nat.reduceMul]
    linarith only [h2 3, h2 6]
  · simp only [triList, triProds, List.map, List.sum_cons, List.sum_nil, add_zero, Nat.reduceMul]
    linarith only [h2 4, h2 6, h2 8, h2 12]
  · simp only [triList, triProds, List.map, List.sum_cons, List.sum_nil, add_zero, Nat.reduceMul]
    linarith only [h2 5, h2 8, h2 10, h2 12, h2 15, h2 20]
  · simp only [triList, triProds, List.map, List.sum_cons, List.sum_nil, add_zero, Nat.reduceMul]
    linarith only [h2 6, h2 10, h4 12, h2 15, h2 18, h2 20, h2 24, h2 30]

private def mertProdsLoop (mRoot : T8) (B lo hi mLo : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool × ℕ × ℕ
  | [], pos, neg => (true, pos, neg)
  | (p, mult) :: rest, pos, neg =>
      if Nat.blt B (p * lo * lo) then
        mertProdsLoop mRoot B lo hi mLo rest pos neg
      else
        let bp := B / p
        let r := isqrtFast bp
        if Nat.ble (r * r) bp && Nat.blt bp ((r + 1) * (r + 1)) then
          let hiP := if Nat.ble hi r then hi else r
          let mHi := getMertCodeFrom mRoot hiP
          mertProdsLoop mRoot B lo hi mLo rest (pos + mult * mHi) (neg + mult * mLo)
        else (false, pos, neg)

private def mertXStep (mRoot : T8) (q B X pos neg : ℕ) : Bool × ℕ × ℕ :=
  let lo := q / (X + 1) + 1
  let hi := q / X
  if Nat.blt hi lo then (true, pos, neg)
  else
    let mLo := getMertCodeFrom mRoot (lo - 1)
    mertProdsLoop mRoot B lo hi mLo (triProds X) pos neg

private def mert6PN (mRoot : T8) (q B pos neg : ℕ) : Bool × ℕ × ℕ :=
  let (ok1, p1, n1) := mertXStep mRoot q B 1 pos neg
  if !ok1 then (false, p1, n1) else
  let (ok2, p2, n2) := mertXStep mRoot q B 2 p1 n1
  if !ok2 then (false, p2, n2) else
  let (ok3, p3, n3) := mertXStep mRoot q B 3 p2 n2
  if !ok3 then (false, p3, n3) else
  let (ok4, p4, n4) := mertXStep mRoot q B 4 p3 n3
  if !ok4 then (false, p4, n4) else
  let (ok5, p5, n5) := mertXStep mRoot q B 5 p4 n4
  if !ok5 then (false, p5, n5) else
  mertXStep mRoot q B 6 p5 n5

private lemma mertProdsLoop_sound (B lo hi : ℕ) (hlo1 : 1 ≤ lo) (hlo_hi : lo ≤ hi) (hhi : hi < 10000) :
    ∀ (ps : List (ℕ × ℕ)), (∀ pm ∈ ps, 1 ≤ pm.1) →
      ∀ pos neg,
        (mertProdsLoop mertTree B lo hi (getMertCodeFrom mertTree (lo - 1)) ps pos neg).1 = true →
        ((mertProdsLoop mertTree B lo hi (getMertCodeFrom mertTree (lo - 1)) ps pos neg).2.1 : ℤ) -
          ((mertProdsLoop mertTree B lo hi (getMertCodeFrom mertTree (lo - 1)) ps pos neg).2.2 : ℤ) =
          ((pos : ℤ) - (neg : ℤ)) +
          ∑ k ∈ Icc lo hi, (ArithmeticFunction.moebius k : ℤ) *
            ((ps.map (fun pm => if pm.1 ≤ B / k ^ 2 then pm.2 else 0)).sum : ℤ) := by
  intro ps
  induction ps with
  | nil => intro _ pos neg _; simp [mertProdsLoop]
  | cons pm rest ih =>
    intro hps pos neg h
    rcases pm with ⟨p, mult⟩
    have hp1 : 1 ≤ p := hps (p, mult) List.mem_cons_self
    have hrest : ∀ x ∈ rest, 1 ≤ x.1 := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    dsimp only [mertProdsLoop] at h ⊢
    have hcons : ∑ k ∈ Icc lo hi, (ArithmeticFunction.moebius k : ℤ) *
        ((((p, mult) :: rest).map (fun x => if x.1 ≤ B / k ^ 2 then x.2 else 0)).sum : ℤ) =
        (mult : ℤ) * (∑ k ∈ Icc lo hi, if p ≤ B / k ^ 2 then (ArithmeticFunction.moebius k : ℤ) else 0) +
        ∑ k ∈ Icc lo hi, (ArithmeticFunction.moebius k : ℤ) *
          ((rest.map (fun x => if x.1 ≤ B / k ^ 2 then x.2 else 0)).sum : ℤ) := by
      simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, mul_sum]
      congr 1; apply sum_congr rfl; intro k _; split_ifs <;> ring
    rw [hcons]
    have hcond_iff : ∀ k ∈ Icc lo hi, p ≤ B / k ^ 2 ↔ k ^ 2 ≤ B / p := by
      intro k hk
      have hkpos : 0 < k := by have := (mem_Icc.mp hk).1; omega
      rw [Nat.le_div_iff_mul_le (pow_pos hkpos 2), Nat.le_div_iff_mul_le (by omega : 0 < p), mul_comm]
    by_cases hskip : Nat.blt B (p * lo * lo) = true
    · simp only [hskip, ↓reduceIte] at h ⊢
      have hBlt : B < p * lo * lo := Nat.blt_eq.mp hskip
      have hzero : ∑ k ∈ Icc lo hi, (if p ≤ B / k ^ 2 then (ArithmeticFunction.moebius k : ℤ) else 0) = 0 := by
        apply sum_eq_zero; intro k hk
        have hkl : lo ≤ k := (mem_Icc.mp hk).1
        have hnot : ¬ (p ≤ B / k ^ 2) := by
          rw [hcond_iff k hk, Nat.le_div_iff_mul_le (by omega : 0 < p)]
          have : lo ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hkl 2
          nlinarith only [hBlt, this, hp1]
        rw [if_neg hnot]
      rw [hzero, mul_zero, zero_add]
      exact ih hrest pos neg h
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hBge : p * lo * lo ≤ B := by by_contra hlt; exact hskip (Nat.blt_eq.mpr (by omega))
      set bp := B / p
      set r := isqrtFast bp
      by_cases hsq : (Nat.ble (r * r) bp && Nat.blt bp ((r + 1) * (r + 1))) = true
      · simp only [hsq, ↓reduceIte] at h ⊢
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hsq
        have hr_ge : lo ≤ r := by
          by_contra hlt
          have h1 : r + 1 ≤ lo := by omega
          have h2 : (r + 1) * (r + 1) ≤ lo * lo := Nat.mul_le_mul h1 h1
          have h3 : lo * lo ≤ bp := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by nlinarith only [hBge])
          omega
        set hiP := if Nat.ble hi r then hi else r
        have hhiP_eq : hiP = min hi r := by
          simp only [hiP]
          by_cases hhr : Nat.ble hi r = true
          · rw [if_pos hhr, min_eq_left (Nat.ble_eq.mp hhr)]
          · rw [if_neg hhr, min_eq_right (by by_contra hlt; exact hhr (Nat.ble_eq.mpr (by omega)))]
        have hlo_hiP : lo ≤ hiP := by rw [hhiP_eq]; exact le_min hlo_hi hr_ge
        have hhiP_lt : hiP < 10000 := by rw [hhiP_eq]; exact lt_of_le_of_lt (min_le_left _ _) hhi
        have hsum_mert : ∑ k ∈ Icc lo hi, (if p ≤ B / k ^ 2 then (ArithmeticFunction.moebius k : ℤ) else 0) =
            (getMertCodeFrom mertTree hiP : ℤ) - (getMertCodeFrom mertTree (lo - 1) : ℤ) := by
          have hfilt : (Icc lo hi).filter (fun k => p ≤ B / k ^ 2) = Icc lo hiP := by
            ext k; simp only [mem_filter, mem_Icc]
            constructor
            · rintro ⟨⟨hkl, hkh⟩, hpB⟩
              have hksq : k ^ 2 ≤ bp := (hcond_iff k (mem_Icc.mpr ⟨hkl, hkh⟩)).mp hpB
              have hkr : k ≤ r := by
                by_contra hgt
                have h1 : r + 1 ≤ k := by omega
                have h2 : (r + 1) * (r + 1) ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
                omega
              exact ⟨hkl, by rw [hhiP_eq]; exact le_min hkh hkr⟩
            · rintro ⟨hkl, hkhP⟩
              rw [hhiP_eq] at hkhP
              have hkh : k ≤ hi := le_trans hkhP (min_le_left _ _)
              have hkr : k ≤ r := le_trans hkhP (min_le_right _ _)
              refine ⟨⟨hkl, hkh⟩, (hcond_iff k (mem_Icc.mpr ⟨hkl, hkh⟩)).mpr ?_⟩
              rw [sq]; exact le_trans (Nat.mul_le_mul hkr hkr) hsq.1
          rw [← sum_filter, hfilt]
          have hM1 := Mert_eq_getMert hhiP_lt
          have hM0 := Mert_eq_getMert (by omega : lo - 1 < 10000)
          have hsplit : Icc 1 hiP = Icc 1 (lo - 1) ∪ Icc lo hiP := by
            ext x; simp only [mem_Icc, mem_union]; omega
          have hdisj : Disjoint (Icc 1 (lo - 1)) (Icc lo hiP) := by
            rw [disjoint_left]; intro x h1 h2; simp only [mem_Icc] at h1 h2; omega
          have hMeq : Mert hiP = Mert (lo - 1) + ∑ k ∈ Icc lo hiP, (ArithmeticFunction.moebius k : ℤ) := by
            rw [Mert, Mert, hsplit, sum_union hdisj]
          linarith
        rw [ih hrest (pos + mult * getMertCodeFrom mertTree hiP) (neg + mult * getMertCodeFrom mertTree (lo - 1)) h,
            hsum_mert]
        push_cast; ring
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte] at h

private lemma mertXStep_sound {q B X pos neg : ℕ} (hq : q < 10000) (hX1 : 1 ≤ X) (hX6 : X ≤ 6)
    (h : (mertXStep mertTree q B X pos neg).1 = true) :
    ((mertXStep mertTree q B X pos neg).2.1 : ℤ) -
      ((mertXStep mertTree q B X pos neg).2.2 : ℤ) =
      ((pos : ℤ) - (neg : ℤ)) +
      ∑ k ∈ Icc (q / (X + 1) + 1) (q / X), (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ) := by
  dsimp only [mertXStep] at h ⊢
  set lo := q / (X + 1) + 1
  set hi := q / X
  have hlo1 : 1 ≤ lo := Nat.succ_pos _
  by_cases hempty : Nat.blt hi lo = true
  · simp only [hempty, ↓reduceIte] at h ⊢
    have hlt : hi < lo := Nat.blt_eq.mp hempty
    have hI : Icc lo hi = ∅ := Icc_eq_empty (by omega)
    rw [hI, sum_empty, add_zero]
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hle : lo ≤ hi := by by_contra hlt; exact hempty (Nat.blt_eq.mpr (by omega))
    have hhi_lt : hi < 10000 := lt_of_le_of_lt (Nat.div_le_self q X) hq
    have hps : ∀ pm ∈ triProds X, 1 ≤ pm.1 := by interval_cases X <;> decide
    have hm := mertProdsLoop_sound B lo hi hlo1 hle hhi_lt (triProds X) hps pos neg h
    rw [hm]
    congr 1
    apply sum_congr rfl
    intro k hk
    have hk' := mem_Icc.mp hk
    have hqk : q / k = X := by
      have hkpos : 0 < k := by omega
      have h1 : X * k ≤ q := by
        have hle' : k ≤ q / X := hk'.2
        calc X * k ≤ X * (q / X) := Nat.mul_le_mul_left X hle'
          _ ≤ q := Nat.mul_div_le q X
      have h2 : q < (X + 1) * k := by
        have hlt1 : q < (X + 1) * (q / (X + 1) + 1) := by
          have := Nat.lt_mul_div_succ q (by omega : 0 < X + 1)
          linarith
        exact lt_of_lt_of_le hlt1 (Nat.mul_le_mul_left (X + 1) hk'.1)
      have hge : X ≤ q / k := (Nat.le_div_iff_mul_le hkpos).mpr (by linarith)
      have hlt : q / k < X + 1 := (Nat.div_lt_iff_lt_mul hkpos).mpr (by linarith)
      omega
    rw [hqk, S_eq_triProds_sum X (B / k ^ 2) hX1 hX6]
    congr 1
    generalize triProds X = l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      split_ifs <;> simp

private lemma mert6PN_sound_gen (mRoot : T8)
    (hstep : ∀ {q B X pos neg : ℕ}, q < 10000 → 1 ≤ X → X ≤ 6 →
      (mertXStep mRoot q B X pos neg).1 = true →
      ((mertXStep mRoot q B X pos neg).2.1 : ℤ) - ((mertXStep mRoot q B X pos neg).2.2 : ℤ) =
        ((pos : ℤ) - (neg : ℤ)) +
        ∑ k ∈ Icc (q / (X + 1) + 1) (q / X), (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ))
    {q B pos neg : ℕ} (hq : q < 10000)
    (h : (mert6PN mRoot q B pos neg).1 = true) :
    ((mert6PN mRoot q B pos neg).2.1 : ℤ) -
      ((mert6PN mRoot q B pos neg).2.2 : ℤ) =
      ((pos : ℤ) - (neg : ℤ)) +
      ∑ k ∈ Icc (q / 7 + 1) q, (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ) := by
  unfold mert6PN at h ⊢
  set r1 := mertXStep mRoot q B 1 pos neg
  cases hok1 : r1.1; · simp [hok1] at h
  simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  set r2 := mertXStep mRoot q B 2 r1.2.1 r1.2.2
  cases hok2 : r2.1; · simp [hok2] at h
  simp only [hok2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  set r3 := mertXStep mRoot q B 3 r2.2.1 r2.2.2
  cases hok3 : r3.1; · simp [hok3] at h
  simp only [hok3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  set r4 := mertXStep mRoot q B 4 r3.2.1 r3.2.2
  cases hok4 : r4.1; · simp [hok4] at h
  simp only [hok4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  set r5 := mertXStep mRoot q B 5 r4.2.1 r4.2.2
  cases hok5 : r5.1; · simp [hok5] at h
  simp only [hok5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have hs1 := hstep hq (by decide) (by decide) hok1
  have hs2 := hstep hq (by decide) (by decide) hok2
  have hs3 := hstep hq (by decide) (by decide) hok3
  have hs4 := hstep hq (by decide) (by decide) hok4
  have hs5 := hstep hq (by decide) (by decide) hok5
  have hs6 := hstep hq (by decide) (by decide) h
  have hpart : ∀ (a b c : ℕ), a ≤ b → b ≤ c →
      ∀ f : ℕ → ℤ, ∑ k ∈ Icc (a + 1) c, f k = (∑ k ∈ Icc (a + 1) b, f k) + ∑ k ∈ Icc (b + 1) c, f k := by
    intro a b c hab hbc f
    have hun : Icc (a + 1) c = Icc (a + 1) b ∪ Icc (b + 1) c := by
      ext k; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc (a + 1) b) (Icc (b + 1) c) := by
      rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hun, sum_union hdisj]
  have hd65 : q / 7 ≤ q / 6 := Nat.div_le_div_left (by decide) (by decide)
  have hd54 : q / 6 ≤ q / 5 := Nat.div_le_div_left (by decide) (by decide)
  have hd43 : q / 5 ≤ q / 4 := Nat.div_le_div_left (by decide) (by decide)
  have hd32 : q / 4 ≤ q / 3 := Nat.div_le_div_left (by decide) (by decide)
  have hd21 : q / 3 ≤ q / 2 := Nat.div_le_div_left (by decide) (by decide)
  have hd10 : q / 2 ≤ q := Nat.div_le_self q 2
  rw [hpart (q / 7) (q / 6) q hd65 (le_trans hd54 (le_trans hd43 (le_trans hd32 (le_trans hd21 hd10)))),
      hpart (q / 6) (q / 5) q hd54 (le_trans hd43 (le_trans hd32 (le_trans hd21 hd10))),
      hpart (q / 5) (q / 4) q hd43 (le_trans hd32 (le_trans hd21 hd10)),
      hpart (q / 4) (q / 3) q hd32 (le_trans hd21 hd10),
      hpart (q / 3) (q / 2) q hd21 hd10]
  simp only [Nat.div_one] at hs1
  linarith only [hs1, hs2, hs3, hs4, hs5, hs6]

private lemma mert6PN_sound {q B pos neg : ℕ} (hq : q < 10000)
    (h : (mert6PN mertTree q B pos neg).1 = true) :
    ((mert6PN mertTree q B pos neg).2.1 : ℤ) -
      ((mert6PN mertTree q B pos neg).2.2 : ℤ) =
      ((pos : ℤ) - (neg : ℤ)) +
      ∑ k ∈ Icc (q / 7 + 1) q, (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ) :=
  mert6PN_sound_gen mertTree (fun hq h1 h6 h => mertXStep_sound hq h1 h6 h) hq h

-- Single-point exact checker
private def checkOneExact (pRoot mRoot : T8) (q B : ℕ) : Bool :=
  let (ok1, p1, n1) := t8LPN q B (q / 7) 0 4 pRoot 4096 0 0 0
  if !ok1 then false
  else
    let (ok2, p2, n2) := mert6PN mRoot q B p1 n1
    ok2 && Nat.ble (3 * p2) (B + 3 * n2)

private lemma t8LPN_Icc_eq (q B M_skip p0 n0 : ℕ) (hq : q < 10000)
    (h : (t8LPN q B (q / 7) M_skip 4 pmTree 4096 0 p0 n0).1 = true) :
    ((t8LPN q B (q / 7) M_skip 4 pmTree 4096 0 p0 n0).2.1 : ℤ) -
      ((t8LPN q B (q / 7) M_skip 4 pmTree 4096 0 p0 n0).2.2 : ℤ) =
      ((p0 : ℤ) - (n0 : ℤ)) +
      ∑ k ∈ (Icc 1 (q / 7)).filter (fun k => ¬ (M_skip ≠ 0 ∧ k ∣ M_skip)),
        (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ) := by
  have hq7 : q / 7 < 20000 := lt_of_le_of_lt (Nat.div_le_self q 7) (lt_trans hq (by decide))
  have h1 := t8LPN_sound q B (q / 7) M_skip hq7 4 pmTree 0 p0 n0 pmTree_wf
    (by simpa [show (8 : ℕ) ^ 4 = 4096 by decide] using h)
  simp only [show (8 : ℕ) ^ 4 = 4096 by decide, zero_add] at h1
  rw [h1]
  apply congrArg (((p0 : ℤ) - (n0 : ℤ)) + ·)
  have hsub : (Icc 1 (q / 7)).filter (fun k => ¬ (M_skip ≠ 0 ∧ k ∣ M_skip)) ⊆ range (8 ^ 5) := by
    intro k hk; simp only [mem_filter, mem_Icc, mem_range] at hk ⊢
    exact lt_of_le_of_lt hk.1.2 (lt_trans hq7 (by decide))
  rw [← sum_subset hsub]
  · apply sum_congr rfl; intro k hk
    simp only [mem_filter, mem_Icc] at hk
    unfold lpnTerm
    rw [if_pos ⟨hk.1.1, hk.1.2, hk.2⟩]
    have hmu := moebius_eq_getMu k hk.1.1 (lt_of_le_of_lt hk.1.2 hq7)
    rw [hmu, getMu, getMuCode]
  · intro k hk hnot
    simp only [mem_range, mem_filter, mem_Icc] at hk hnot
    unfold lpnTerm
    rw [if_neg (fun hc => hnot ⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩)]

private lemma checkOneExact_sound {q : ℕ} (hq : q < 10000)
    (hok : checkOneExact pmTree mertTree q (T q) = true) : 3 * L q ≤ T q := by
  unfold checkOneExact at hok
  set r1 := t8LPN q (T q) (q / 7) 0 4 pmTree 4096 0 0 0
  cases hok1 : r1.1
  · simp [hok1] at hok
  · simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    set r2 := mert6PN mertTree q (T q) r1.2.1 r1.2.2
    simp only [Bool.and_eq_true, Nat.ble_eq] at hok
    have hL1 := t8LPN_Icc_eq q (T q) 0 0 0 hq hok1
    simp only [Nat.cast_zero, sub_self, zero_add] at hL1
    have hfilt : (Icc 1 (q / 7)).filter (fun k => ¬ ((0 : ℕ) ≠ 0 ∧ k ∣ 0)) = Icc 1 (q / 7) := by
      ext k; simp
    rw [hfilt] at hL1
    have hL2 := mert6PN_sound hq hok.1
    have hsplit : Icc 1 q = Icc 1 (q / 7) ∪ Icc (q / 7 + 1) q := by
      ext k; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 (q / 7)) (Icc (q / 7 + 1) q) := by
      rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
    have hLeq : (L q : ℤ) = (r2.2.1 : ℤ) - (r2.2.2 : ℤ) := by
      rw [L_eq_mobius_sum, hsplit, sum_union hdisj, ← hL1]; linarith
    have hble : (3 * (r2.2.1 : ℤ)) ≤ (T q : ℤ) + 3 * (r2.2.2 : ℤ) := by exact_mod_cast hok.2
    omega

-- Exact-anchor linear-tangent block checker
private def blockM : ℕ → ℕ
  | 1 => 2
  | 2 => 6
  | 3 => 30
  | 4 => 210
  | _ => 1

private def blockSlope : ℕ → ℕ
  | 1 => 2679139
  | 2 => 2381458
  | 3 => 2286199
  | 4 => 2239542
  | _ => 4000000

private def blockDivs : ℕ → List (ℕ × Bool)
  | 1 => [(1, true), (2, false)]
  | 2 => [(1, true), (2, false), (3, false), (6, true)]
  | 3 => [(1, true), (2, false), (3, false), (5, false), (6, true), (10, true), (15, true), (30, false)]
  | 4 => [(1, true), (2, false), (3, false), (5, false), (6, true), (7, false),
          (10, true), (14, true), (15, true), (21, true), (30, false), (35, true),
          (42, false), (70, false), (105, false), (210, true)]
  | _ => []

private def evalDivsLoop (A TA TB : ℕ) : List (ℕ × Bool) → ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ × ℕ × ℕ
  | [], pL, nL, eP, eN => (true, pL, nL, eP, eN)
  | (k, isPos) :: rest, pL, nL, eP, eN =>
      let X := A / k
      let kk := k * k
      let Y1 := TA / kk
      let Yhi := TB / kk
      if Nat.ble 7 X && Nat.ble (25 * X * X) (100 * Y1) && Nat.ble (100 * Yhi) (45 * X * X) then
        let (ok, h1) := hFast X Y1
        if !ok then (false, pL, nL, eP, eN)
        else
          let s1 := h1 - X * (X - 1) / 2
          if isPos then
            let cp := cPos X Yhi
            let eP' := eP + (304000 * X * X + 1190728 * (Y1 + 1) + 2500000)
            let eN' := eN + (cp * X + 1000000 * h1)
            evalDivsLoop A TA TB rest (pL + s1) nL eP' eN'
          else
            let cn := cNeg X Y1
            let qe := qErr X Y1 Yhi
            let eP' := eP + (1000000 * h1 + qe + cn * X + 9000000)
            let eN' := eN + (304000 * X * X + 1190727 * (Y1 - 1))
            evalDivsLoop A TA TB rest pL (nL + s1) eP' eN'
      else (false, pL, nL, eP, eN)

private def checkBlockExact (pRoot mRoot : T8) (A B TA TB pCode : ℕ) : Bool :=
  if pCode == 0 then
    A == B && Nat.blt A 10000 && checkOneExact pRoot mRoot A TA
  else if Nat.ble 1 pCode && Nat.ble pCode 4 then
    if !(Nat.ble 1 A && Nat.ble A B && Nat.blt B 10000 && Nat.ble (B * B) (4 * TA) && Nat.ble TA TB) then false
    else
      let mp := blockM pCode
      let (okD, pD, nD, eP, eN) := evalDivsLoop A TA TB (blockDivs pCode) 0 0 0 0
      if !okD then false
      else
        let (okL, pL, nL) := t8LPN A TA (A / 7) mp 4 pRoot 4096 0 pD nD
        if !okL then false
        else
          let (okM, posL, negL) := mert6PN mRoot A TA pL nL
          if !okM || !Nat.ble negL posL then false
          else
            let LA := posL - negL
            if !Nat.ble (3 * LA) TA then false
            else
              let W := B - A
              let DT := TB - TA
              let AA := A * A
              let sLHS := 6000000 * TB + blockSlope pCode * AA
              let sRHS := 4000000 * AA
              let slopeTerm := if Nat.ble sRHS sLHS then (sLHS - sRHS) * DT else 0
              let lhs := (3 * eP + (96 * W + 3 * W * (W - 1)) * 1000000) * AA + slopeTerm
              let rhs := (3 * eN + (TA - 3 * LA) * 1000000) * AA
              Nat.ble lhs rhs
  else false

private lemma blockDivs_spec (pCode : ℕ) (h1 : 1 ≤ pCode) (h4 : pCode ≤ 4) :
    (blockDivs pCode).Nodup ∧
    (∀ x ∈ blockDivs pCode, x.1 ∈ (blockM pCode).divisors ∧
      (ArithmeticFunction.moebius x.1 : ℤ) = if x.2 then 1 else -1) ∧
    (∀ k ∈ (blockM pCode).divisors, (k, (ArithmeticFunction.moebius k : ℤ) == 1) ∈ blockDivs pCode) ∧
    3 * ∑ k ∈ (blockM pCode).divisors,
      (if (ArithmeticFunction.moebius k : ℤ) = 1 then (1190728 : ℝ) / (k : ℝ) ^ 2
       else -(1190727 : ℝ) / (k : ℝ) ^ 2) ≤ (blockSlope pCode : ℝ) := by
  have hm1 : (ArithmeticFunction.moebius 1 : ℤ) = 1 := by simp
  have hm2 : (ArithmeticFunction.moebius 2 : ℤ) = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm3 : (ArithmeticFunction.moebius 3 : ℤ) = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm5 : (ArithmeticFunction.moebius 5 : ℤ) = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm7 : (ArithmeticFunction.moebius 7 : ℤ) = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hmul : ∀ a b : ℕ, Nat.Coprime a b →
      (ArithmeticFunction.moebius (a * b) : ℤ) = ArithmeticFunction.moebius a * ArithmeticFunction.moebius b :=
    fun a b hc => ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc
  have hm6 : (ArithmeticFunction.moebius 6 : ℤ) = 1 := by rw [show (6 : ℕ) = 2 * 3 by rfl, hmul 2 3 (by decide), hm2, hm3]; norm_num
  have hm10 : (ArithmeticFunction.moebius 10 : ℤ) = 1 := by rw [show (10 : ℕ) = 2 * 5 by rfl, hmul 2 5 (by decide), hm2, hm5]; norm_num
  have hm14 : (ArithmeticFunction.moebius 14 : ℤ) = 1 := by rw [show (14 : ℕ) = 2 * 7 by rfl, hmul 2 7 (by decide), hm2, hm7]; norm_num
  have hm15 : (ArithmeticFunction.moebius 15 : ℤ) = 1 := by rw [show (15 : ℕ) = 3 * 5 by rfl, hmul 3 5 (by decide), hm3, hm5]; norm_num
  have hm21 : (ArithmeticFunction.moebius 21 : ℤ) = 1 := by rw [show (21 : ℕ) = 3 * 7 by rfl, hmul 3 7 (by decide), hm3, hm7]; norm_num
  have hm30 : (ArithmeticFunction.moebius 30 : ℤ) = -1 := by rw [show (30 : ℕ) = 6 * 5 by rfl, hmul 6 5 (by decide), hm6, hm5]; norm_num
  have hm35 : (ArithmeticFunction.moebius 35 : ℤ) = 1 := by rw [show (35 : ℕ) = 5 * 7 by rfl, hmul 5 7 (by decide), hm5, hm7]; norm_num
  have hm42 : (ArithmeticFunction.moebius 42 : ℤ) = -1 := by rw [show (42 : ℕ) = 6 * 7 by rfl, hmul 6 7 (by decide), hm6, hm7]; norm_num
  have hm70 : (ArithmeticFunction.moebius 70 : ℤ) = -1 := by rw [show (70 : ℕ) = 10 * 7 by rfl, hmul 10 7 (by decide), hm10, hm7]; norm_num
  have hm105 : (ArithmeticFunction.moebius 105 : ℤ) = -1 := by rw [show (105 : ℕ) = 15 * 7 by rfl, hmul 15 7 (by decide), hm15, hm7]; norm_num
  have hm210 : (ArithmeticFunction.moebius 210 : ℤ) = 1 := by rw [show (210 : ℕ) = 30 * 7 by rfl, hmul 30 7 (by decide), hm30, hm7]; norm_num
  interval_cases pCode
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · intro x hx
      simp only [blockDivs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨by decide, by simp [hm1, hm2]⟩
    · intro k hk
      have : k ∈ ({1, 2} : Finset ℕ) := by simpa [show (blockM 1).divisors = {1, 2} by decide] using hk
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> (simp only [hm1, hm2]; decide)
    · rw [show (blockM 1).divisors = {1, 2} by decide]
      simp only [sum_insert, mem_singleton, sum_singleton, (by decide : (1 : ℕ) ≠ 2), not_false_eq_true, hm1, hm2, blockSlope]
      norm_num
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · intro x hx
      simp only [blockDivs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by simp [hm1, hm2, hm3, hm6]⟩
    · intro k hk
      have : k ∈ ({1, 2, 3, 6} : Finset ℕ) := by simpa [show (blockM 2).divisors = {1, 2, 3, 6} by decide] using hk
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl <;> (simp only [hm1, hm2, hm3, hm6]; decide)
    · rw [show (blockM 2).divisors = {1, 2, 3, 6} by decide]
      simp only [sum_insert, sum_singleton, blockSlope,
        (by decide : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)), (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
        (by decide : (3 : ℕ) ∉ ({6} : Finset ℕ)), not_false_eq_true, hm1, hm2, hm3, hm6]
      norm_num
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · intro x hx
      simp only [blockDivs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, by simp [hm1, hm2, hm3, hm5, hm6, hm10, hm15, hm30]⟩
    · intro k hk
      have : k ∈ ({1, 2, 3, 5, 6, 10, 15, 30} : Finset ℕ) := by
        simpa [show (blockM 3).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide] using hk
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [hm1, hm2, hm3, hm5, hm6, hm10, hm15, hm30]; decide)
    · rw [show (blockM 3).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide]
      simp only [sum_insert, sum_singleton, blockSlope,
        (by decide : (1 : ℕ) ∉ ({2, 3, 5, 6, 10, 15, 30} : Finset ℕ)),
        (by decide : (2 : ℕ) ∉ ({3, 5, 6, 10, 15, 30} : Finset ℕ)),
        (by decide : (3 : ℕ) ∉ ({5, 6, 10, 15, 30} : Finset ℕ)),
        (by decide : (5 : ℕ) ∉ ({6, 10, 15, 30} : Finset ℕ)),
        (by decide : (6 : ℕ) ∉ ({10, 15, 30} : Finset ℕ)),
        (by decide : (10 : ℕ) ∉ ({15, 30} : Finset ℕ)),
        (by decide : (15 : ℕ) ∉ ({30} : Finset ℕ)), not_false_eq_true,
        hm1, hm2, hm3, hm5, hm6, hm10, hm15, hm30]
      norm_num
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · intro x hx
      simp only [blockDivs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, by simp [hm1, hm2, hm3, hm5, hm6, hm7, hm10, hm14, hm15, hm21, hm30, hm35, hm42, hm70, hm105, hm210]⟩
    · intro k hk
      have : k ∈ ({1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210} : Finset ℕ) := by
        simpa [show (blockM 4).divisors = {1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210} by decide] using hk
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [hm1, hm2, hm3, hm5, hm6, hm7, hm10, hm14, hm15, hm21, hm30, hm35, hm42, hm70, hm105, hm210]; decide)
    · rw [show (blockM 4).divisors = {1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210} by decide]
      simp only [sum_insert, sum_singleton, blockSlope,
        (by decide : (1 : ℕ) ∉ ({2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210} : Finset ℕ)),
        (by decide : (2 : ℕ) ∉ ({3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210} : Finset ℕ)),
        (by decide : (3 : ℕ) ∉ ({5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210} : Finset ℕ)),
        (by decide : (5 : ℕ) ∉ ({6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210} : Finset ℕ)),
        (by decide : (6 : ℕ) ∉ ({7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210} : Finset ℕ)),
        (by decide : (7 : ℕ) ∉ ({10, 14, 15, 21, 30, 35, 42, 70, 105, 210} : Finset ℕ)),
        (by decide : (10 : ℕ) ∉ ({14, 15, 21, 30, 35, 42, 70, 105, 210} : Finset ℕ)),
        (by decide : (14 : ℕ) ∉ ({15, 21, 30, 35, 42, 70, 105, 210} : Finset ℕ)),
        (by decide : (15 : ℕ) ∉ ({21, 30, 35, 42, 70, 105, 210} : Finset ℕ)),
        (by decide : (21 : ℕ) ∉ ({30, 35, 42, 70, 105, 210} : Finset ℕ)),
        (by decide : (30 : ℕ) ∉ ({35, 42, 70, 105, 210} : Finset ℕ)),
        (by decide : (35 : ℕ) ∉ ({42, 70, 105, 210} : Finset ℕ)),
        (by decide : (42 : ℕ) ∉ ({70, 105, 210} : Finset ℕ)),
        (by decide : (70 : ℕ) ∉ ({105, 210} : Finset ℕ)),
        (by decide : (105 : ℕ) ∉ ({210} : Finset ℕ)), not_false_eq_true,
        hm1, hm2, hm3, hm5, hm6, hm7, hm10, hm14, hm15, hm21, hm30, hm35, hm42, hm70, hm105, hm210]
      norm_num

private lemma evalDivsLoop_sound (A q B : ℕ) (hAq : A ≤ q) (hqB : q ≤ B) :
    ∀ (ds : List (ℕ × Bool)),
      (∀ x ∈ ds, 1 ≤ x.1 ∧ (ArithmeticFunction.moebius x.1 : ℤ) = if x.2 then 1 else -1) →
      ∀ pL nL eP eN,
        (evalDivsLoop A (T A) (T B) ds pL nL eP eN).1 = true →
        let res := evalDivsLoop A (T A) (T B) ds pL nL eP eN
        (∀ x ∈ ds, x.1 ≤ A / 7) ∧
        ((res.2.1 : ℤ) - (res.2.2.1 : ℤ) = ((pL : ℤ) - (nL : ℤ)) +
          (ds.map (fun x => (ArithmeticFunction.moebius x.1 : ℤ) * (S (A / x.1) (T A / x.1 ^ 2) : ℤ))).sum) ∧
        (ds.map (fun x => ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) *
            ((H (A / x.1) (T q / x.1 ^ 2) : ℝ) - (H (A / x.1) (T A / x.1 ^ 2) : ℝ)))).sum ≤
          ((T q - T A : ℕ) : ℝ) / 1000000 *
            (ds.map (fun x => if (ArithmeticFunction.moebius x.1 : ℤ) = 1 then (1190728 : ℝ) / (x.1 : ℝ) ^ 2
                              else -(1190727 : ℝ) / (x.1 : ℝ) ^ 2)).sum +
          (((res.2.2.2.1 : ℝ) - (res.2.2.2.2 : ℝ)) - ((eP : ℝ) - (eN : ℝ))) / 1000000 := by
  intro ds
  induction ds with
  | nil =>
    intro _ pL nL eP eN _
    exact ⟨fun _ h => by simp at h, by simp [evalDivsLoop], by simp [evalDivsLoop]⟩
  | cons x rest ih =>
    intro hds pL nL eP eN h
    rcases x with ⟨k, isPos⟩
    have hx := hds (k, isPos) List.mem_cons_self
    have hk1 : 1 ≤ k := hx.1
    have hmu : (ArithmeticFunction.moebius k : ℤ) = if isPos then 1 else -1 := hx.2
    have hrest : ∀ y ∈ rest, 1 ≤ y.1 ∧ (ArithmeticFunction.moebius y.1 : ℤ) = if y.2 then 1 else -1 :=
      fun y hy => hds y (List.mem_cons_of_mem _ hy)
    dsimp only [evalDivsLoop] at h ⊢
    set X := A / k
    set Y1 := T A / (k * k)
    set Yhi := T B / (k * k)
    by_cases hcond : (Nat.ble 7 X && Nat.ble (25 * X * X) (100 * Y1) && Nat.ble (100 * Yhi) (45 * X * X)) = true
    · simp only [hcond, ↓reduceIte] at h ⊢
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
      rcases hcond with ⟨⟨hX7, hY1_25⟩, hYhi_45⟩
      have hX7' : k ≤ A / 7 := by
        have h1 : 7 * k ≤ A := le_trans (Nat.mul_le_mul_right k hX7) (Nat.div_mul_le_self A k)
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 7)).mpr (by linarith)
      cases hf : hFast X Y1 with
      | mk ok h1 =>
        rw [hf] at h
        cases ok
        · simp at h
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hH1 : H X Y1 = h1 := hFast_sound hf
          have hY1_25' : 25 * X ^ 2 ≤ 100 * Y1 := by rw [sq, ← mul_assoc]; exact hY1_25
          have hYhi_45' : 100 * Yhi ≤ 45 * X ^ 2 := by rw [sq, ← mul_assoc]; exact hYhi_45
          have hY1_sq : X ^ 2 ≤ 4 * Y1 := by omega
          have hS1 : S X Y1 = h1 - X * (X - 1) / 2 := by
            have := S_add_triangle_eq_H hY1_sq; omega
          set Y2 := T q / (k * k)
          have hY12 : Y1 ≤ Y2 := Nat.div_le_div_right (T_mono hAq)
          have hY2hi : Y2 ≤ Yhi := Nat.div_le_div_right (T_mono hqB)
          have hkposR : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
          have hdT_eq : (T q : ℝ) = (T A : ℝ) + ((T q - T A : ℕ) : ℝ) := by
            rw [Nat.cast_sub (T_mono hAq)]; ring
          have hk2_eq : k ^ 2 = k * k := sq k
          cases isPos
          · -- isPos = false (mu(k) = -1)
            simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            set eP1 := 1000000 * h1 + qErr X Y1 Yhi + cNeg X Y1 * X + 9000000
            set eN1 := 304000 * X * X + 1190727 * (Y1 - 1)
            set rNext := evalDivsLoop A (T A) (T B) rest pL (nL + (h1 - X * (X - 1) / 2)) (eP + eP1) (eN + eN1)
            obtain ⟨hall_r, hL_r, herr_r⟩ := ih hrest pL (nL + (h1 - X * (X - 1) / 2)) (eP + eP1) (eN + eN1) h
            have hX2_49 : 49 ≤ X ^ 2 := by rw [sq]; exact Nat.mul_le_mul hX7 hX7
            have hY1_ge1 : 1 ≤ Y1 := by omega
            have hY2_lb : ((Y1 - 1 : ℕ) : ℝ) + ((T q - T A : ℕ) : ℝ) / (k : ℝ) ^ 2 ≤ (Y2 : ℝ) := by
              have h1' : (T q : ℝ) / (k : ℝ) ^ 2 - 1 ≤ (Y2 : ℝ) := by
                rw [sub_le_iff_le_add, div_le_iff₀ hkposR]
                have hlt := Nat.lt_mul_div_succ (T q) (Nat.mul_pos (by omega : 0 < k) (by omega : 0 < k))
                rw [mul_comm] at hlt
                have hr : (T q : ℝ) < ((Y2 : ℝ) + 1) * (k : ℝ) ^ 2 := by
                  have hkk : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
                  rw [← hkk]; exact_mod_cast hlt
                linarith
              have h2' : (Y1 : ℝ) ≤ (T A : ℝ) / (k : ℝ) ^ 2 := by
                rw [le_div_iff₀ hkposR]
                have hle := Nat.div_mul_le_self (T A) (k * k)
                have hkk : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
                rw [← hkk]; exact_mod_cast hle
              rw [hdT_eq, add_div] at h1'
              rw [Nat.cast_sub hY1_ge1, Nat.cast_one]
              linarith
            have hlo := H_lower_linear (by omega : 5 ≤ X) hY1_25' hY12 hY2hi hYhi_45'
            have hstep_bound : (-1 : ℝ) * ((H X Y2 : ℝ) - (H X Y1 : ℝ)) ≤
                ((T q - T A : ℕ) : ℝ) / 1000000 * (-(1190727 : ℝ) / (k : ℝ) ^ 2) +
                ((eP1 : ℝ) - (eN1 : ℝ)) / 1000000 := by
              rw [hH1]
              simp only [eP1, eN1]
              push_cast
              have hXsq : (304000 : ℝ) * (X : ℝ) * (X : ℝ) = 304000 * (X : ℝ) ^ 2 := by ring
              have hdiv_eq : ((T q - T A : ℕ) : ℝ) / 1000000 * (-(1190727 : ℝ) / (k : ℝ) ^ 2) =
                  -(1190727 / 1000000 : ℝ) * (((T q - T A : ℕ) : ℝ) / (k : ℝ) ^ 2) := by ring
              rw [hXsq, hdiv_eq]
              linarith only [hlo, hY2_lb]
            refine ⟨fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact hX7'; exact hall_r y hy',
                    ?_, ?_⟩
            · rw [hL_r]
              simp only [List.map_cons, List.sum_cons, hmu, Bool.false_eq_true, ↓reduceIte, hk2_eq]
              rw [hS1]; push_cast; ring
            · simp only [List.map_cons, List.sum_cons, hmu, Bool.false_eq_true, ↓reduceIte,
                (by norm_num : (-1 : ℤ) ≠ 1), Int.cast_neg, Int.cast_one]
              rw [mul_add]
              have hcast_e : ((rNext.2.2.2.1 : ℝ) - (rNext.2.2.2.2 : ℝ) - ((eP : ℝ) - (eN : ℝ))) =
                  ((rNext.2.2.2.1 : ℝ) - (rNext.2.2.2.2 : ℝ) - (((eP + eP1 : ℕ) : ℝ) - ((eN + eN1 : ℕ) : ℝ))) +
                  ((eP1 : ℝ) - (eN1 : ℝ)) := by push_cast; ring
              rw [hcast_e, add_div, hk2_eq]
              linarith only [hstep_bound, herr_r]
          · -- isPos = true (mu(k) = +1)
            simp only [↓reduceIte] at h ⊢
            set eP1 := 304000 * X * X + 1190728 * (Y1 + 1) + 2500000
            set eN1 := cPos X Yhi * X + 1000000 * h1
            set rNext := evalDivsLoop A (T A) (T B) rest (pL + (h1 - X * (X - 1) / 2)) nL (eP + eP1) (eN + eN1)
            obtain ⟨hall_r, hL_r, herr_r⟩ := ih hrest (pL + (h1 - X * (X - 1) / 2)) nL (eP + eP1) (eN + eN1) h
            have hY2_ub : (Y2 : ℝ) ≤ ((Y1 + 1 : ℕ) : ℝ) + ((T q - T A : ℕ) : ℝ) / (k : ℝ) ^ 2 := by
              have h1' : (Y2 : ℝ) ≤ (T q : ℝ) / (k : ℝ) ^ 2 := by
                rw [le_div_iff₀ hkposR]
                have hle := Nat.div_mul_le_self (T q) (k * k)
                have hkk : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
                rw [← hkk]; exact_mod_cast hle
              have h2' : (T A : ℝ) / (k : ℝ) ^ 2 ≤ ((Y1 + 1 : ℕ) : ℝ) := by
                rw [div_le_iff₀ hkposR]
                have hlt := Nat.lt_mul_div_succ (T A) (Nat.mul_pos (by omega : 0 < k) (by omega : 0 < k))
                rw [mul_comm] at hlt
                have hr : (T A : ℝ) < ((Y1 + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2 := by
                  have hkk : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
                  rw [← hkk]; exact_mod_cast hlt
                linarith
              rw [hdT_eq, add_div] at h1'
              linarith
            have hup := H_upper_linear (by omega : 5 ≤ X) (by omega : 25 * X ^ 2 ≤ 100 * Y2) hY2hi hYhi_45'
            have hstep_bound : (1 : ℝ) * ((H X Y2 : ℝ) - (H X Y1 : ℝ)) ≤
                ((T q - T A : ℕ) : ℝ) / 1000000 * ((1190728 : ℝ) / (k : ℝ) ^ 2) +
                ((eP1 : ℝ) - (eN1 : ℝ)) / 1000000 := by
              rw [hH1]
              simp only [eP1, eN1]
              push_cast
              push_cast at hY2_ub
              have hXsq : (304000 : ℝ) * (X : ℝ) * (X : ℝ) = 304000 * (X : ℝ) ^ 2 := by ring
              have hdiv_eq : ((T q - T A : ℕ) : ℝ) / 1000000 * ((1190728 : ℝ) / (k : ℝ) ^ 2) =
                  (1190728 / 1000000 : ℝ) * (((T q - T A : ℕ) : ℝ) / (k : ℝ) ^ 2) := by ring
              rw [hXsq, hdiv_eq]
              linarith only [hup, hY2_ub]
            refine ⟨fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact hX7'; exact hall_r y hy',
                    ?_, ?_⟩
            · rw [hL_r]
              simp only [List.map_cons, List.sum_cons, hmu, ↓reduceIte, hk2_eq]
              rw [hS1]; push_cast; ring
            · simp only [List.map_cons, List.sum_cons, hmu, ↓reduceIte, Int.cast_one]
              rw [mul_add]
              have hcast_e : ((rNext.2.2.2.1 : ℝ) - (rNext.2.2.2.2 : ℝ) - ((eP : ℝ) - (eN : ℝ))) =
                  ((rNext.2.2.2.1 : ℝ) - (rNext.2.2.2.2 : ℝ) - (((eP + eP1 : ℕ) : ℝ) - ((eN + eN1 : ℕ) : ℝ))) +
                  ((eP1 : ℝ) - (eN1 : ℝ)) := by push_cast; ring
              rw [hcast_e, add_div, hk2_eq]
              linarith only [hstep_bound, herr_r]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h

private lemma list_sum_blockDivs {α : Type*} [AddCommMonoid α] (pCode : ℕ) (h1 : 1 ≤ pCode) (h4 : pCode ≤ 4)
    (f : ℕ → α) :
    ((blockDivs pCode).map (fun x => f x.1)).sum = ∑ k ∈ (blockM pCode).divisors, f k := by
  obtain ⟨hnodup, hmem, hsurj, _⟩ := blockDivs_spec pCode h1 h4
  have h1' : ((blockDivs pCode).map (fun x => f x.1)).sum =
      ∑ x ∈ (blockDivs pCode).toFinset, f x.1 := by
    rw [List.sum_toFinset _ hnodup]
  rw [h1']
  apply sum_bij (fun x _ => x.1)
  · intro x hx; exact (hmem x (List.mem_toFinset.mp hx)).1
  · intro x1 hx1 x2 hx2 heq
    have h1m := (hmem x1 (List.mem_toFinset.mp hx1)).2
    have h2m := (hmem x2 (List.mem_toFinset.mp hx2)).2
    rw [heq] at h1m
    cases hb1 : x1.2 <;> cases hb2 : x2.2
    · exact Prod.ext heq (by rw [hb1, hb2])
    · rw [hb1] at h1m; rw [hb2] at h2m; simp at h1m h2m; omega
    · rw [hb1] at h1m; rw [hb2] at h2m; simp at h1m h2m; omega
    · exact Prod.ext heq (by rw [hb1, hb2])
  · intro k hk
    exact ⟨(k, (ArithmeticFunction.moebius k : ℤ) == 1), List.mem_toFinset.mpr (hsurj k hk), rfl⟩
  · intro _ _; rfl

private lemma checkBlockExact_sound_gen (pRoot mRoot : T8)
    (hpLPN : ∀ q B M_skip p0 n0, q < 10000 →
      (t8LPN q B (q / 7) M_skip 4 pRoot 4096 0 p0 n0).1 = true →
      ((t8LPN q B (q / 7) M_skip 4 pRoot 4096 0 p0 n0).2.1 : ℤ) -
        ((t8LPN q B (q / 7) M_skip 4 pRoot 4096 0 p0 n0).2.2 : ℤ) =
        ((p0 : ℤ) - (n0 : ℤ)) +
        ∑ k ∈ (Icc 1 (q / 7)).filter (fun k => ¬ (M_skip ≠ 0 ∧ k ∣ M_skip)),
          (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ))
    (hmMert : ∀ q B p0 n0, q < 10000 →
      (mert6PN mRoot q B p0 n0).1 = true →
      ((mert6PN mRoot q B p0 n0).2.1 : ℤ) - ((mert6PN mRoot q B p0 n0).2.2 : ℤ) =
        ((p0 : ℤ) - (n0 : ℤ)) +
        ∑ k ∈ Icc (q / 7 + 1) q, (ArithmeticFunction.moebius k : ℤ) * (S (q / k) (B / k ^ 2) : ℤ))
    (hOneOk : ∀ q, q < 10000 → checkOneExact pRoot mRoot q (T q) = true → 3 * L q ≤ T q)
    {A B pCode : ℕ}
    (hok : checkBlockExact pRoot mRoot A B (T A) (T B) pCode = true) :
    ∀ q, A ≤ q → q ≤ B → 3 * L q ≤ T q := by
  unfold checkBlockExact at hok
  by_cases hp0 : (pCode == 0) = true
  · simp only [hp0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hok
    rcases hok with ⟨⟨hAB, hA10k⟩, hOne⟩
    intro q hAq hqB
    have hqA : q = A := by omega
    subst hqA
    exact hOneOk _ hA10k hOne
  · simp only [hp0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hp14 : (Nat.ble 1 pCode && Nat.ble pCode 4) = true
    · simp only [hp14, ↓reduceIte] at hok
      simp only [Bool.and_eq_true, Nat.ble_eq] at hp14
      by_cases hpre : (Nat.ble 1 A && Nat.ble A B && Nat.blt B 10000 && Nat.ble (B * B) (4 * T A) && Nat.ble (T A) (T B)) = true
      · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hpre
        rcases hpre with ⟨⟨⟨⟨hA1, hAB⟩, hB10k⟩, hB4⟩, hTAB⟩
        have hA10k : A < 10000 := lt_of_le_of_lt hAB hB10k
        set mp := blockM pCode
        have hmp1 : 1 ≤ mp := by simp only [mp]; rcases hp14 with ⟨h1, h4⟩; interval_cases pCode <;> decide
        cases hD_eq : evalDivsLoop A (T A) (T B) (blockDivs pCode) 0 0 0 0 with
        | mk okD restD =>
          rcases restD with ⟨pD, nD, eP, eN⟩
          cases okD
          · simp [hD_eq] at hok
          · simp only [hD_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
            cases hL_eq : t8LPN A (T A) (A / 7) mp 4 pRoot 4096 0 pD nD with
            | mk okL restL =>
              rcases restL with ⟨pL, nL⟩
              cases okL
              · simp [hL_eq] at hok
              · simp only [hL_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                cases hM_eq : mert6PN mRoot A (T A) pL nL with
                | mk okM restM =>
                  rcases restM with ⟨posL, negL⟩
                  cases okM
                  · simp [hM_eq] at hok
                  · simp only [hM_eq, Bool.not_true, Bool.false_or] at hok
                    have hL_part : (pL : ℤ) - (nL : ℤ) = ((pD : ℤ) - (nD : ℤ)) +
                        ∑ k ∈ (Icc 1 (A / 7)).filter (fun k => ¬ (mp ≠ 0 ∧ k ∣ mp)),
                          (ArithmeticFunction.moebius k : ℤ) * (S (A / k) (T A / k ^ 2) : ℤ) := by
                      have h := hpLPN A (T A) mp pD nD hA10k (by rw [hL_eq])
                      simpa [hL_eq] using h
                    have hM_sum : (posL : ℤ) - (negL : ℤ) = ((pL : ℤ) - (nL : ℤ)) +
                        ∑ k ∈ Icc (A / 7 + 1) A, (ArithmeticFunction.moebius k : ℤ) * (S (A / k) (T A / k ^ 2) : ℤ) := by
                      have h := hmMert A (T A) pL nL hA10k (by rw [hM_eq])
                      simpa [hM_eq] using h
                    clear hL_eq hM_eq
                    by_cases hnp : Nat.ble negL posL = true
                    · simp only [hnp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                      set LA := posL - negL
                      by_cases h3LA : Nat.ble (3 * LA) (T A) = true
                      · simp only [h3LA, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at hok
                        intro q hAq hqB
                        obtain ⟨_, hD_mem, _, hslope_le⟩ := blockDivs_spec pCode hp14.1 hp14.2
                        have hD_hyp : ∀ x ∈ blockDivs pCode, 1 ≤ x.1 ∧ (ArithmeticFunction.moebius x.1 : ℤ) = if x.2 then 1 else -1 := by
                          intro x hx
                          have hm := hD_mem x hx
                          exact ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hm.1).1 (by omega), hm.2⟩
                        have hD_res := evalDivsLoop_sound A q B hAq hqB (blockDivs pCode) hD_hyp 0 0 0 0 (by rw [hD_eq])
                        simp only [hD_eq] at hD_res
                        rcases hD_res with ⟨hD_le7, hD_L, hD_err⟩
                        clear hD_eq
                        -- Step 1: Prove LA = L A!
                        have hLA_eq : LA = L A := by
                          have hD_sum : ((blockDivs pCode).map (fun x =>
                              (ArithmeticFunction.moebius x.1 : ℤ) * (S (A / x.1) (T A / x.1 ^ 2) : ℤ))).sum =
                              ∑ k ∈ mp.divisors, (ArithmeticFunction.moebius k : ℤ) * (S (A / k) (T A / k ^ 2) : ℤ) :=
                            list_sum_blockDivs pCode hp14.1 hp14.2 (fun k => (ArithmeticFunction.moebius k : ℤ) * (S (A / k) (T A / k ^ 2) : ℤ))
                          have hdiv_sub : mp.divisors ⊆ Icc 1 (A / 7) := by
                            intro k hk
                            have hmem := (blockDivs_spec pCode hp14.1 hp14.2).2.2.1 k hk
                            exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hk).1 (by omega),
                              hD_le7 (k, (ArithmeticFunction.moebius k : ℤ) == 1) hmem⟩
                          have hpart1 : Icc 1 (A / 7) = mp.divisors ∪ (Icc 1 (A / 7)).filter (fun k => ¬ (mp ≠ 0 ∧ k ∣ mp)) := by
                            ext k; simp only [mem_union, mem_filter, mem_Icc, Nat.mem_divisors]
                            constructor
                            · intro hk
                              by_cases hd : k ∣ mp
                              · left; exact ⟨hd, by omega⟩
                              · right; exact ⟨hk, fun h => hd h.2⟩
                            · rintro (⟨hd, _⟩ | ⟨hk, _⟩)
                              · exact mem_Icc.mp (hdiv_sub (Nat.mem_divisors.mpr ⟨hd, by omega⟩))
                              · exact hk
                          have hdisj1 : Disjoint mp.divisors ((Icc 1 (A / 7)).filter (fun k => ¬ (mp ≠ 0 ∧ k ∣ mp))) := by
                            rw [disjoint_left]; intro k h1 h2
                            simp only [Nat.mem_divisors, mem_filter] at h1 h2
                            exact h2.2 ⟨h1.2, h1.1⟩
                          have hpart2 : Icc 1 A = Icc 1 (A / 7) ∪ Icc (A / 7 + 1) A := by
                            ext k; simp only [mem_Icc, mem_union]; omega
                          have hdisj2 : Disjoint (Icc 1 (A / 7)) (Icc (A / 7 + 1) A) := by
                            rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
                          have hLeq : (L A : ℤ) = (posL : ℤ) - (negL : ℤ) := by
                            rw [L_eq_mobius_sum, hpart2, sum_union hdisj2, hpart1, sum_union hdisj1,
                                ← hD_sum]
                            simp only [Nat.cast_zero, sub_self, zero_add] at hD_L
                            linarith
                          have hle_np : negL ≤ posL := Nat.ble_eq.mp hnp
                          have hLA_def : LA = posL - negL := rfl
                          omega
                        -- Step 2: Combine Lost, NewBdry, Cross bounds to prove 3 * L q <= T q!
                        have hId := L_sdiff_identity A q
                        have hLost := card_lost_ge hA1 hAq hqB (by rw [sq]; exact hB4)
                        have hBdry := card_boundary_le hA1 hAq hqB (by omega)
                        have hCross_int := card_cross_le hmp1 hAq
                        have hPart_sdiff : (L_set q \ L_set A).card ≤
                            ((L_set q).filter (fun p => A < p.1 ∨ A < p.2)).card +
                            ((L_set q \ L_set A).filter (fun p => p.1 ≤ A ∧ p.2 ≤ A)).card := by
                          have hsub : L_set q \ L_set A ⊆
                              ((L_set q).filter (fun p => A < p.1 ∨ A < p.2)) ∪
                              ((L_set q \ L_set A).filter (fun p => p.1 ≤ A ∧ p.2 ≤ A)) := by
                            intro p hp
                            rw [mem_union, mem_filter, mem_filter]
                            by_cases h1 : p.1 ≤ A ∧ p.2 ≤ A
                            · right; exact ⟨hp, h1⟩
                            · left; exact ⟨(mem_sdiff.mp hp).1, by omega⟩
                          exact le_trans (card_le_card hsub) (card_union_le _ _)
                        have hCross_real :
                            ((((L_set q \ L_set A).filter (fun p => p.1 ≤ A ∧ p.2 ≤ A)).card : ℕ) : ℝ) ≤
                            ((T q - T A : ℕ) : ℝ) / 1000000 * ((blockSlope pCode : ℝ) / 3) +
                            ((eP : ℝ) - (eN : ℝ)) / 1000000 := by
                          have hCr : ((((L_set q \ L_set A).filter (fun p => p.1 ≤ A ∧ p.2 ≤ A)).card : ℕ) : ℝ) ≤
                              ∑ k ∈ mp.divisors, ((ArithmeticFunction.moebius k : ℤ) : ℝ) *
                                ((H (A / k) (T q / k ^ 2) : ℝ) - (H (A / k) (T A / k ^ 2) : ℝ)) := by
                            exact_mod_cast hCross_int
                          have hls1 : ((blockDivs pCode).map (fun x => ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) *
                              ((H (A / x.1) (T q / x.1 ^ 2) : ℝ) - (H (A / x.1) (T A / x.1 ^ 2) : ℝ)))).sum =
                              ∑ k ∈ mp.divisors, ((ArithmeticFunction.moebius k : ℤ) : ℝ) *
                                ((H (A / k) (T q / k ^ 2) : ℝ) - (H (A / k) (T A / k ^ 2) : ℝ)) :=
                            list_sum_blockDivs pCode hp14.1 hp14.2 (fun k => ((ArithmeticFunction.moebius k : ℤ) : ℝ) *
                              ((H (A / k) (T q / k ^ 2) : ℝ) - (H (A / k) (T A / k ^ 2) : ℝ)))
                          have hls2 : ((blockDivs pCode).map (fun x => if (ArithmeticFunction.moebius x.1 : ℤ) = 1
                              then (1190728 : ℝ) / (x.1 : ℝ) ^ 2 else -(1190727 : ℝ) / (x.1 : ℝ) ^ 2)).sum =
                              ∑ k ∈ mp.divisors, if (ArithmeticFunction.moebius k : ℤ) = 1
                                then (1190728 : ℝ) / (k : ℝ) ^ 2 else -(1190727 : ℝ) / (k : ℝ) ^ 2 :=
                            list_sum_blockDivs pCode hp14.1 hp14.2 (fun k => if (ArithmeticFunction.moebius k : ℤ) = 1
                              then (1190728 : ℝ) / (k : ℝ) ^ 2 else -(1190727 : ℝ) / (k : ℝ) ^ 2)
                          rw [hls1, hls2] at hD_err
                          simp only [Nat.cast_zero, sub_self, sub_zero] at hD_err
                          have hdT_nn : (0 : ℝ) ≤ ((T q - T A : ℕ) : ℝ) / 1000000 := by positivity
                          have hsm := mul_le_mul_of_nonneg_left (by linarith only [hslope_le] :
                            (∑ k ∈ mp.divisors, if (ArithmeticFunction.moebius k : ℤ) = 1
                              then (1190728 : ℝ) / (k : ℝ) ^ 2 else -(1190727 : ℝ) / (k : ℝ) ^ 2) ≤ (blockSlope pCode : ℝ) / 3) hdT_nn
                          linarith only [hCr, hD_err, hsm]
                        -- Combine all pieces in R!
                        set dT : ℕ := T q - T A
                        set DT : ℕ := T B - T A
                        set W : ℕ := B - A
                        have hdT_le : (dT : ℝ) ≤ (DT : ℝ) := by
                          have : T q ≤ T B := T_mono hqB
                          exact_mod_cast (by omega : T q - T A ≤ T B - T A)
                        have h3LA_le : 3 * LA ≤ T A := Nat.ble_eq.mp h3LA
                        have hA2_pos : (0 : ℝ) < (A : ℝ) ^ 2 := by positivity
                        have hLq_r : (L q : ℝ) ≤ (L A : ℝ) - (dT : ℝ) + ((W * (W - 1) : ℕ) : ℝ) +
                            (2 * ((T B : ℝ) / (A : ℝ) ^ 2) * (dT : ℝ) + 32 * (W : ℝ)) +
                            ((dT : ℝ) / 1000000 * ((blockSlope pCode : ℝ) / 3) +
                             ((eP : ℝ) - (eN : ℝ)) / 1000000) := by
                          have h1 : (L q : ℝ) + ((L_set A \ L_set q).card : ℝ) = (L A : ℝ) + ((L_set q \ L_set A).card : ℝ) := by
                            exact_mod_cast hId
                          have h2 : (dT : ℝ) ≤ ((L_set A \ L_set q).card : ℝ) + ((W * (W - 1) : ℕ) : ℝ) := by
                            exact_mod_cast hLost
                          have h3 : ((L_set q \ L_set A).card : ℝ) ≤
                              (((L_set q).filter (fun p => A < p.1 ∨ A < p.2)).card : ℝ) +
                              ((((L_set q \ L_set A).filter (fun p => p.1 ≤ A ∧ p.2 ≤ A)).card : ℕ) : ℝ) := by
                            exact_mod_cast hPart_sdiff
                          linarith only [h1, h2, h3, hBdry, hCross_real]
                        have hTq_r : (T q : ℝ) = (T A : ℝ) + (dT : ℝ) := by
                          rw [Nat.cast_sub (T_mono hAq)]; ring
                        set sTerm : ℕ := if 4000000 * (A * A) ≤ 6000000 * T B + blockSlope pCode * (A * A) then
                            (6000000 * T B + blockSlope pCode * (A * A) - 4000000 * (A * A)) * DT else 0
                        have hslope_bound :
                            ((6000000 * (T B : ℝ) + (blockSlope pCode : ℝ) * (A : ℝ) ^ 2) - 4000000 * (A : ℝ) ^ 2) * (dT : ℝ) ≤
                            (sTerm : ℝ) := by
                          simp only [sTerm]
                          by_cases hsl : 4000000 * (A * A) ≤ 6000000 * T B + blockSlope pCode * (A * A)
                          · rw [if_pos hsl]
                            rw [Nat.cast_mul, Nat.cast_sub hsl]
                            push_cast
                            have hnn : (0 : ℝ) ≤ 6000000 * (T B : ℝ) + (blockSlope pCode : ℝ) * (A : ℝ) ^ 2 - 4000000 * (A : ℝ) ^ 2 := by
                              have hr : ((4000000 * (A * A) : ℕ) : ℝ) ≤ ((6000000 * T B + blockSlope pCode * (A * A) : ℕ) : ℝ) := by
                                exact_mod_cast hsl
                              push_cast at hr; nlinarith only [hr]
                            have hsqA : (A : ℝ) * (A : ℝ) = (A : ℝ) ^ 2 := (sq (A : ℝ)).symm
                            rw [hsqA]
                            exact mul_le_mul_of_nonneg_left hdT_le hnn
                          · rw [if_neg hsl, Nat.cast_zero]
                            have hlt_s : 6000000 * T B + blockSlope pCode * (A * A) < 4000000 * (A * A) := by omega
                            have hr : ((6000000 * T B + blockSlope pCode * (A * A) : ℕ) : ℝ) < ((4000000 * (A * A) : ℕ) : ℝ) := by
                              exact_mod_cast hlt_s
                            push_cast at hr
                            nlinarith only [hr, (Nat.cast_nonneg dT : (0 : ℝ) ≤ (dT : ℝ))]
                        have hok_r :
                            (3 * (eP : ℝ) + (96 * (W : ℝ) + 3 * ((W * (W - 1) : ℕ) : ℝ)) * 1000000) * (A : ℝ) ^ 2 +
                            (sTerm : ℝ) ≤
                            (3 * (eN : ℝ) + ((T A : ℝ) - 3 * (LA : ℝ)) * 1000000) * (A : ℝ) ^ 2 := by
                          have hnat : (3 * eP + (96 * W + 3 * W * (W - 1)) * 1000000) * (A * A) + sTerm ≤
                              (3 * eN + (T A - 3 * LA) * 1000000) * (A * A) := hok
                          have h := (Nat.cast_le (α := ℝ)).mpr hnat
                          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
                          have hAA : (A : ℝ) * (A : ℝ) = (A : ℝ) ^ 2 := (sq (A : ℝ)).symm
                          have hsub : ((T A - 3 * LA : ℕ) : ℝ) = (T A : ℝ) - 3 * (LA : ℝ) := by
                            rw [Nat.cast_sub h3LA_le]; push_cast; rfl
                          have h3W : (3 : ℝ) * (W : ℝ) * ((W - 1 : ℕ) : ℝ) = 3 * ((W * (W - 1) : ℕ) : ℝ) := by
                            rw [Nat.cast_mul]; ring
                          rw [hAA, hsub, h3W] at h
                          exact h
                        have hdiff_le : (3 * (L q : ℝ) - (T q : ℝ)) * (1000000 * (A : ℝ) ^ 2) ≤ 0 := by
                          have hLA_r : (L A : ℝ) = (LA : ℝ) := by exact_mod_cast hLA_eq.symm
                          have hmul_Lq := mul_le_mul_of_nonneg_right (by linarith only [hLq_r, hTq_r, hLA_r] :
                            3 * (L q : ℝ) - (T q : ℝ) ≤
                              3 * (LA : ℝ) - (T A : ℝ) - 4 * (dT : ℝ) + 3 * ((W * (W - 1) : ℕ) : ℝ) +
                              6 * ((T B : ℝ) / (A : ℝ) ^ 2) * (dT : ℝ) + 96 * (W : ℝ) +
                              (dT : ℝ) / 1000000 * (blockSlope pCode : ℝ) +
                              3 * ((eP : ℝ) - (eN : ℝ)) / 1000000)
                            (by positivity : (0 : ℝ) ≤ 1000000 * (A : ℝ) ^ 2)
                          have hexp :
                              (3 * (LA : ℝ) - (T A : ℝ) - 4 * (dT : ℝ) + 3 * ((W * (W - 1) : ℕ) : ℝ) +
                                6 * ((T B : ℝ) / (A : ℝ) ^ 2) * (dT : ℝ) + 96 * (W : ℝ) +
                                (dT : ℝ) / 1000000 * (blockSlope pCode : ℝ) +
                                3 * ((eP : ℝ) - (eN : ℝ)) / 1000000) * (1000000 * (A : ℝ) ^ 2) =
                              ((3 * (eP : ℝ) + (96 * (W : ℝ) + 3 * ((W * (W - 1) : ℕ) : ℝ)) * 1000000) * (A : ℝ) ^ 2 -
                               (3 * (eN : ℝ) + ((T A : ℝ) - 3 * (LA : ℝ)) * 1000000) * (A : ℝ) ^ 2) +
                              ((6000000 * (T B : ℝ) + (blockSlope pCode : ℝ) * (A : ℝ) ^ 2) - 4000000 * (A : ℝ) ^ 2) * (dT : ℝ) := by
                            field_simp [ne_of_gt hA2_pos]; ring
                          linarith only [hmul_Lq, hexp, hslope_bound, hok_r]
                        have h3L_r : 3 * (L q : ℝ) ≤ (T q : ℝ) := by nlinarith only [hdiff_le, hA2_pos]
                        exact_mod_cast h3L_r
                      · simp only [h3LA, Bool.not_false, ↓reduceIte] at hok; exact absurd hok (by decide)
                    · simp only [hnp, Bool.not_false, ↓reduceIte] at hok; exact absurd hok (by decide)
      · simp only [hpre, Bool.not_false, ↓reduceIte] at hok; exact absurd hok (by decide)
    · simp only [hp14, Bool.false_eq_true, ↓reduceIte] at hok

private lemma checkBlockExact_sound {A B pCode : ℕ}
    (hok : checkBlockExact pmTree mertTree A B (T A) (T B) pCode = true) :
    ∀ q, A ≤ q → q ≤ B → 3 * L q ≤ T q :=
  checkBlockExact_sound_gen pmTree mertTree
    (fun q B M p0 n0 hq h => t8LPN_Icc_eq q B M p0 n0 hq h)
    (fun _ _ _ _ hq h => mert6PN_sound hq h)
    (fun _ hq h => checkOneExact_sound hq h) hok

-- === Streaming T-verifier for block endpoints over pmTree ===

private def endpointsOfBlocks : List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (A, B, TA, TB, _) :: rest =>
      if A == B && TA == TB then (A, TA) :: endpointsOfBlocks rest
      else (A, TA) :: (B, TB) :: endpointsOfBlocks rest

private def leafVerifyTPairs : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool × ℕ × List (ℕ × ℕ)
  | 0, _, _, acc, todo => (true, acc, todo)
  | k + 1, idx, v, acc, todo =>
      let acc' := acc + (if idx == 0 then 0 else (v % 131072) / 4)
      match todo with
      | [] => leafVerifyTPairs k (idx + 1) (v / 131072) acc' []
      | (q, tq) :: rest =>
          if idx == q then
            if acc' == tq then leafVerifyTPairs k (idx + 1) (v / 131072) acc' rest
            else (false, acc', todo)
          else leafVerifyTPairs k (idx + 1) (v / 131072) acc' todo

private def t8VerifyTPairs : ℕ → T8 → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool × ℕ × List (ℕ × ℕ)
  | _, .Z, _, _, acc, todo => (todo.isEmpty, acc, todo)
  | 0, .V v, _, base, acc, todo => leafVerifyTPairs 8 base v acc todo
  | d + 1, .B c0 c1 c2 c3 c4 c5 c6 c7, stride, base, acc, todo =>
      if todo.isEmpty then (true, acc, [])
      else
        let s := stride / 8
        let (ok0, a0, t0) := t8VerifyTPairs d c0 s base acc todo
        if !ok0 then (false, a0, t0) else
        let (ok1, a1, t1) := t8VerifyTPairs d c1 s (base + stride) a0 t0
        if !ok1 then (false, a1, t1) else
        let (ok2, a2, t2) := t8VerifyTPairs d c2 s (base + 2 * stride) a1 t1
        if !ok2 then (false, a2, t2) else
        let (ok3, a3, t3) := t8VerifyTPairs d c3 s (base + 3 * stride) a2 t2
        if !ok3 then (false, a3, t3) else
        let (ok4, a4, t4) := t8VerifyTPairs d c4 s (base + 4 * stride) a3 t3
        if !ok4 then (false, a4, t4) else
        let (ok5, a5, t5) := t8VerifyTPairs d c5 s (base + 5 * stride) a4 t4
        if !ok5 then (false, a5, t5) else
        let (ok6, a6, t6) := t8VerifyTPairs d c6 s (base + 6 * stride) a5 t5
        if !ok6 then (false, a6, t6) else
        t8VerifyTPairs d c7 s (base + 7 * stride) a6 t6
  | _, _, _, _, acc, todo => (false, acc, todo)

private def verifyTPairsAll (root : T8) (todo : List (ℕ × ℕ)) : Bool :=
  let (ok, _, rem) := t8VerifyTPairs 4 root 4096 0 0 todo
  ok && rem.isEmpty

private lemma leafVerifyTPairs_sound :
    ∀ k base v acc todo,
      (leafVerifyTPairs k base v acc todo).1 = true →
      let res := leafVerifyTPairs k base v acc todo
      res.2.1 = acc + ∑ j ∈ range k, (if base + j == 0 then 0 else ((v / 131072 ^ j) % 131072) / 4) ∧
      ∃ consumed : List (ℕ × ℕ),
        todo = consumed ++ res.2.2 ∧
        ∀ p ∈ consumed, ∃ m < k, p.1 = base + m ∧
          p.2 = acc + ∑ j ∈ range (m + 1), (if base + j == 0 then 0 else ((v / 131072 ^ j) % 131072) / 4) := by
  intro k
  induction k with
  | zero =>
    intro base v acc todo _
    exact ⟨by simp [leafVerifyTPairs], [], by simp [leafVerifyTPairs], fun _ h => by simp at h⟩
  | succ k ih =>
    intro base v acc todo h
    dsimp only [leafVerifyTPairs] at h ⊢
    set acc' := acc + (if base == 0 then 0 else (v % 131072) / 4)
    have hshift : ∀ r, ∑ j ∈ range r, (if base + 1 + j == 0 then 0 else ((v / 131072 / 131072 ^ j) % 131072) / 4) =
        ∑ j ∈ range r, (if base + (j + 1) == 0 then 0 else ((v / 131072 ^ (j + 1)) % 131072) / 4) := by
      intro r; apply sum_congr rfl; intro j _
      rw [Nat.div_div_eq_div_mul, pow_succ', show base + 1 + j = base + (j + 1) by omega]
    have hseq : ∀ m, acc' + ∑ j ∈ range (m + 1),
        (if base + (j + 1) == 0 then 0 else ((v / 131072 ^ (j + 1)) % 131072) / 4) =
        acc + ∑ j ∈ range (m + 2),
          (if base + j == 0 then 0 else ((v / 131072 ^ j) % 131072) / 4) := by
      intro m; symm; rw [sum_range_succ']; simp only [pow_zero, Nat.div_one, add_zero]; omega
    cases todo with
    | nil =>
      obtain ⟨hsum, consumed, hcons, hall⟩ := ih (base + 1) (v / 131072) acc' [] h
      refine ⟨by rw [hsum, hshift k, sum_range_succ']; simp only [pow_zero, Nat.div_one, add_zero]; omega,
              consumed, hcons, fun p hp => ?_⟩
      obtain ⟨m, hm, h1, h2⟩ := hall p hp
      rw [hshift (m + 1), hseq m] at h2
      exact ⟨m + 1, by omega, by omega, h2⟩
    | cons hd rest =>
      rcases hd with ⟨q, tq⟩
      by_cases hbq : (base == q) = true
      · simp only [hbq, ↓reduceIte] at h ⊢
        have hq_eq : q = base := (beq_iff_eq.mp hbq).symm
        by_cases hat : (acc' == tq) = true
        · simp only [hat, ↓reduceIte] at h ⊢
          have htq_eq : tq = acc' := (beq_iff_eq.mp hat).symm
          obtain ⟨hsum, consumed, hcons, hall⟩ := ih (base + 1) (v / 131072) acc' rest h
          refine ⟨by rw [hsum, hshift k, sum_range_succ']; simp only [pow_zero, Nat.div_one, add_zero]; omega,
                  (q, tq) :: consumed, by rw [List.cons_append, ← hcons], fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨0, by omega, by omega, by simp [htq_eq, acc']⟩
          · obtain ⟨m, hm, h1, h2⟩ := hall p hp'
            rw [hshift (m + 1), hseq m] at h2
            exact ⟨m + 1, by omega, by omega, h2⟩
        · simp only [hat, Bool.false_eq_true, ↓reduceIte] at h
      · simp only [hbq, Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨hsum, consumed, hcons, hall⟩ := ih (base + 1) (v / 131072) acc' ((q, tq) :: rest) h
        refine ⟨by rw [hsum, hshift k, sum_range_succ']; simp only [pow_zero, Nat.div_one, add_zero]; omega,
                consumed, hcons, fun p hp => ?_⟩
        obtain ⟨m, hm, h1, h2⟩ := hall p hp
        rw [hshift (m + 1), hseq m] at h2
        exact ⟨m + 1, by omega, by omega, h2⟩

private lemma t8VerifyTPairs_sound :
    ∀ d t base acc todo, T8WF d t →
      (t8VerifyTPairs d t (8 ^ d) base acc todo).1 = true →
      let res := t8VerifyTPairs d t (8 ^ d) base acc todo
      (res.2.2 = [] ∨ res.2.1 = acc + ∑ j ∈ range (8 ^ (d + 1)), (if base + j == 0 then 0 else t8At 131072 d t j / 4)) ∧
      ∃ consumed : List (ℕ × ℕ),
        todo = consumed ++ res.2.2 ∧
        ∀ p ∈ consumed, ∃ m < 8 ^ (d + 1), p.1 = base + m ∧
          p.2 = acc + ∑ j ∈ range (m + 1), (if base + j == 0 then 0 else t8At 131072 d t j / 4) := by
  intro d
  induction d with
  | zero =>
    intro t base acc todo hwf h
    cases t with
    | Z =>
      simp only [t8VerifyTPairs, List.isEmpty_iff] at h ⊢
      exact ⟨Or.inl h, [], by simp, fun _ hp => by simp at hp⟩
    | V v =>
      obtain ⟨hsum, consumed, hcons, hall⟩ := leafVerifyTPairs_sound 8 base v acc todo h
      exact ⟨Or.inr (by simpa [t8VerifyTPairs, t8At, pow_one] using hsum),
             consumed, hcons, by simpa [t8At, pow_one] using hall⟩
    | B _ _ _ _ _ _ _ _ => cases hwf
  | succ d ih =>
    intro t base acc todo hwf h
    cases t with
    | Z =>
      simp only [t8VerifyTPairs, List.isEmpty_iff] at h ⊢
      exact ⟨Or.inl h, [], by simp, fun _ hp => by simp at hp⟩
    | V _ => cases hwf
    | B c0 c1 c2 c3 c4 c5 c6 c7 =>
      rcases hwf with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
      set M := 8 ^ (d + 1)
      have hdiv : M / 8 = 8 ^ d := by simp only [M]; rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
      have hMpos : 0 < M := by positivity
      have hpow : 8 ^ (d + 2) = 8 * M := by simp only [M]; ring
      unfold t8VerifyTPairs at h ⊢
      by_cases hemp : todo.isEmpty = true
      · simp only [hemp, ↓reduceIte] at h ⊢
        have ht0 : todo = [] := List.isEmpty_iff.mp hemp
        exact ⟨Or.inl trivial, [], by simp [ht0], fun _ hp => by simp at hp⟩
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, hdiv] at h ⊢
        let g : ℕ → ℕ := fun j => if base + j == 0 then 0 else t8At 131072 (d + 1) (.B c0 c1 c2 c3 c4 c5 c6 c7) j / 4
        have hge : ∀ k ck, t8Pick (.B c0 c1 c2 c3 c4 c5 c6 c7) k = ck → ∀ r ≤ M,
            ∑ j ∈ range r, (if base + k * M + j == 0 then 0 else t8At 131072 d ck j / 4) =
            ∑ j ∈ range r, g (k * M + j) := by
          intro k ck hck r hr
          apply sum_congr rfl; intro j hj
          have hjM : j < M := lt_of_lt_of_le (mem_range.mp hj) hr
          have hq : (k * M + j) / M = k := by rw [mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hjM, add_zero]
          have hrm : (k * M + j) % M = j := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjM]
          simp only [g, t8At, show (8 : ℕ) ^ (d + 1) = M from rfl, hq, hrm, hck, Nat.add_assoc]
        have hstep : ∀ (k : ℕ) (ck : T8) (hck : t8Pick (.B c0 c1 c2 c3 c4 c5 c6 c7) k = ck) (hk : k < 8)
            (wk : T8WF d ck) (aPrev : ℕ) (tPrev : List (ℕ × ℕ))
            (hprev : tPrev = [] ∨ aPrev = acc + ∑ j ∈ range (k * M), g j)
            (hok : (t8VerifyTPairs d ck (8 ^ d) (base + k * M) aPrev tPrev).1 = true),
            let res := t8VerifyTPairs d ck (8 ^ d) (base + k * M) aPrev tPrev
            (res.2.2 = [] ∨ res.2.1 = acc + ∑ j ∈ range ((k + 1) * M), g j) ∧
            ∃ cs : List (ℕ × ℕ), tPrev = cs ++ res.2.2 ∧
              ∀ p ∈ cs, ∃ m < 8 * M, p.1 = base + m ∧ p.2 = acc + ∑ j ∈ range (m + 1), g j := by
          intro k ck hck hk wk aPrev tPrev hprev hok
          obtain ⟨hsum_k, cs, hcs, hall_k⟩ := ih ck (base + k * M) aPrev tPrev wk hok
          rcases hprev with rfl | haPrev
          · have hcs0 : cs = [] ∧ (t8VerifyTPairs d ck (8 ^ d) (base + k * M) aPrev []).2.2 = [] :=
              List.append_eq_nil_iff.mp hcs.symm
            exact ⟨Or.inl hcs0.2, [], by simp [hcs0.2], fun _ hp => by simp at hp⟩
          · refine ⟨?_, cs, hcs, fun p hp => ?_⟩
            · rcases hsum_k with hemp' | hsum'
              · exact Or.inl hemp'
              · right
                rw [hsum', haPrev, hge k ck hck M le_rfl, add_assoc, ← sum_range_add,
                    show k * M + M = (k + 1) * M by ring]
            · obtain ⟨m, hm, hp1, hp2⟩ := hall_k p hp
              refine ⟨k * M + m, by nlinarith only [hk, hm], by omega, ?_⟩
              rw [hp2, haPrev, hge k ck hck (m + 1) (by omega), add_assoc, ← sum_range_add,
                  show k * M + (m + 1) = k * M + m + 1 by omega]
        set r0 := t8VerifyTPairs d c0 (8 ^ d) base acc todo
        cases hok0 : r0.1; · simp [hok0] at h
        simp only [hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        set r1 := t8VerifyTPairs d c1 (8 ^ d) (base + M) r0.2.1 r0.2.2
        cases hok1 : r1.1; · simp [hok1] at h
        simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        set r2 := t8VerifyTPairs d c2 (8 ^ d) (base + 2 * M) r1.2.1 r1.2.2
        cases hok2 : r2.1; · simp [hok2] at h
        simp only [hok2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        set r3 := t8VerifyTPairs d c3 (8 ^ d) (base + 3 * M) r2.2.1 r2.2.2
        cases hok3 : r3.1; · simp [hok3] at h
        simp only [hok3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        set r4 := t8VerifyTPairs d c4 (8 ^ d) (base + 4 * M) r3.2.1 r3.2.2
        cases hok4 : r4.1; · simp [hok4] at h
        simp only [hok4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        set r5 := t8VerifyTPairs d c5 (8 ^ d) (base + 5 * M) r4.2.1 r4.2.2
        cases hok5 : r5.1; · simp [hok5] at h
        simp only [hok5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        set r6 := t8VerifyTPairs d c6 (8 ^ d) (base + 6 * M) r5.2.1 r5.2.2
        cases hok6 : r6.1; · simp [hok6] at h
        simp only [hok6, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨hp0, cs0, heq0, ha0⟩ := hstep 0 c0 rfl (by decide) w0 acc todo (Or.inr (by simp)) (by simpa using hok0)
        simp only [zero_mul, add_zero] at hp0 heq0
        obtain ⟨hp1, cs1, heq1, ha1⟩ := hstep 1 c1 rfl (by decide) w1 r0.2.1 r0.2.2 hp0 (by simpa using hok1)
        simp only [one_mul] at hp1 heq1
        obtain ⟨hp2, cs2, heq2, ha2⟩ := hstep 2 c2 rfl (by decide) w2 r1.2.1 r1.2.2 hp1 hok2
        obtain ⟨hp3, cs3, heq3, ha3⟩ := hstep 3 c3 rfl (by decide) w3 r2.2.1 r2.2.2 hp2 hok3
        obtain ⟨hp4, cs4, heq4, ha4⟩ := hstep 4 c4 rfl (by decide) w4 r3.2.1 r3.2.2 hp3 hok4
        obtain ⟨hp5, cs5, heq5, ha5⟩ := hstep 5 c5 rfl (by decide) w5 r4.2.1 r4.2.2 hp4 hok5
        obtain ⟨hp6, cs6, heq6, ha6⟩ := hstep 6 c6 rfl (by decide) w6 r5.2.1 r5.2.2 hp5 hok6
        obtain ⟨hp7, cs7, heq7, ha7⟩ := hstep 7 c7 rfl (by decide) w7 r6.2.1 r6.2.2 hp6 h
        rw [hpow]
        refine ⟨hp7, cs0 ++ cs1 ++ cs2 ++ cs3 ++ cs4 ++ cs5 ++ cs6 ++ cs7, ?_, fun p hp => ?_⟩
        · simp only [List.append_assoc]
          rw [← heq7, ← heq6, ← heq5, ← heq4, ← heq3, ← heq2, ← heq1, ← heq0]
        · simp only [List.mem_append] at hp
          rcases hp with ((((((h' | h') | h') | h') | h') | h') | h') | h'
          · exact ha0 p h'
          · exact ha1 p h'
          · exact ha2 p h'
          · exact ha3 p h'
          · exact ha4 p h'
          · exact ha5 p h'
          · exact ha6 p h'
          · exact ha7 p h'

private lemma verifyTPairsAll_sound {todo : List (ℕ × ℕ)}
    (h : verifyTPairsAll pmTree todo = true) :
    ∀ p ∈ todo, p.1 < 20000 → T p.1 = p.2 := by
  unfold verifyTPairsAll at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨_, consumed, hcons, hall⟩ := t8VerifyTPairs_sound 4 pmTree 0 0 todo pmTree_wf
    (by simpa [show (8 : ℕ) ^ 4 = 4096 by decide] using h.1)
  have hrem : (t8VerifyTPairs 4 pmTree (8 ^ 4) 0 0 todo).2.2 = [] := by
    simpa [show (8 : ℕ) ^ 4 = 4096 by decide] using h.2
  rw [hrem, List.append_nil] at hcons
  intro p hp hp20k
  rw [hcons] at hp
  obtain ⟨m, _, hp1, hp2⟩ := hall p hp
  simp only [zero_add] at hp1 hp2
  rw [hp2, hp1, T_eq_prefix_sum (by omega)]

private def checkBlockList (pRoot mRoot : T8) : List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (A, B, TA, TB, pCode) :: rest =>
      checkBlockExact pRoot mRoot A B TA TB pCode && checkBlockList pRoot mRoot rest

private def blocksCover : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | cur, target, [] => Nat.ble target cur
  | cur, target, (A, B, _, _, _) :: rest =>
      Nat.ble A cur && Nat.ble cur B && Nat.blt B 10000 && blocksCover (B + 1) target rest

private lemma mem_endpointsOfBlocks {b : ℕ × ℕ × ℕ × ℕ × ℕ} {bs : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hb : b ∈ bs) :
    (b.1, b.2.2.1) ∈ endpointsOfBlocks bs ∧ (b.2.1, b.2.2.2.1) ∈ endpointsOfBlocks bs := by
  induction bs with
  | nil => simp at hb
  | cons hd rest ih =>
    rcases hd with ⟨A, B, TA, TB, pCode⟩
    rcases List.mem_cons.mp hb with rfl | hb'
    · unfold endpointsOfBlocks
      by_cases hAB : (A == B && TA == TB) = true
      · rw [if_pos hAB]
        simp only [Bool.and_eq_true, beq_iff_eq] at hAB
        exact ⟨List.mem_cons_self, by rw [← hAB.1, ← hAB.2]; exact List.mem_cons_self⟩
      · rw [if_neg hAB]
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih hb'
      unfold endpointsOfBlocks
      by_cases hAB : (A == B && TA == TB) = true
      · rw [if_pos hAB]; exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
      · rw [if_neg hAB]
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
               List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩

private lemma checkBlockList_sound {bs : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hT : ∀ b ∈ bs, b.1 < 20000 → b.2.1 < 20000 → T b.1 = b.2.2.1 ∧ T b.2.1 = b.2.2.2.1)
    (hchk : checkBlockList pmTree mertTree bs = true) :
    ∀ {lo hi : ℕ}, blocksCover lo hi bs = true → ∀ q, lo ≤ q → q < hi → 3 * L q ≤ T q := by
  induction bs with
  | nil =>
    intro lo hi hcov q hlo hhi
    simp only [blocksCover, Nat.ble_eq] at hcov; omega
  | cons hd rest ih =>
    rcases hd with ⟨A, B, TA, TB, pCode⟩
    simp only [checkBlockList, Bool.and_eq_true] at hchk
    intro lo hi hcov q hlo hhi
    simp only [blocksCover, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcov
    rcases hcov with ⟨⟨⟨hAlo, hloB⟩, hB10k⟩, hcov_r⟩
    by_cases hqB : q ≤ B
    · have hTA_TB := hT (A, B, TA, TB, pCode) List.mem_cons_self (by dsimp only; omega) (by dsimp only; omega)
      dsimp only at hTA_TB
      rw [← hTA_TB.1, ← hTA_TB.2] at hchk
      exact checkBlockExact_sound hchk.1 q (by omega) hqB
    · exact ih (fun b hb => hT b (List.mem_cons_of_mem _ hb)) hchk.2 hcov_r q (by omega) hhi


-- === Section 5: Kernel certificates for [246, 10000) and final assembly ===

private lemma exactRange_closed (lo hi : ℕ) (hhi : hi ≤ 10000)
    (hcert : (t8PrefT (fun q tq => if Nat.ble lo q && Nat.blt q hi then checkOneExact pmTree mertTree q tq else true) 4 pmTree 4096 0 0).1 = true) :
    ∀ q, lo ≤ q → q < hi → 3 * L q ≤ T q := by
  have hPz : ∀ i a, 20000 ≤ i → (if Nat.ble lo i && Nat.blt i hi then checkOneExact pmTree mertTree i a else true) = true := by
    intro i a hi20
    have hlt : Nat.blt i hi = false := Bool.eq_false_iff.mpr (fun h => by rw [Nat.blt_eq] at h; omega)
    simp [hlt]
  have hall := (t8PrefT_sound _ hPz 4 pmTree 0 0 pmTree_wf
    (by simpa [show (8 : ℕ) ^ 4 = 4096 by decide] using hcert)).2
  intro q hlo hqhi
  have hq := hall q (by omega)
  simp only [zero_add] at hq
  rw [← T_eq_prefix_sum (by omega)] at hq
  have h1 : Nat.ble lo q = true := Nat.ble_eq.mpr hlo
  have h2 : Nat.blt q hi = true := Nat.blt_eq.mpr hqhi
  simp only [h1, h2, Bool.and_self, ↓reduceIte] at hq
  exact checkOneExact_sound (by omega) hq

private theorem h_lo_0 :
    (t8PrefT (fun q tq => if Nat.ble 246 q && Nat.blt q 520 then checkOneExact pmTree mertTree q tq else true) 4 pmTree 4096 0 0).1 = true := by
  decide +kernel

private theorem h_lo_1 :
    (t8PrefT (fun q tq => if Nat.ble 520 q && Nat.blt q 740 then checkOneExact pmTree mertTree q tq else true) 4 pmTree 4096 0 0).1 = true := by
  decide +kernel

private theorem h_lo_2 :
    (t8PrefT (fun q tq => if Nat.ble 740 q && Nat.blt q 920 then checkOneExact pmTree mertTree q tq else true) 4 pmTree 4096 0 0).1 = true := by
  decide +kernel

private theorem h_lo_3 :
    (t8PrefT (fun q tq => if Nat.ble 920 q && Nat.blt q 1067 then checkOneExact pmTree mertTree q tq else true) 4 pmTree 4096 0 0).1 = true := by
  decide +kernel

private def blk0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1067,1068,346548,346900,1),(1069,1069,347968,347968,0),(1070,1070,348392,348392,0),(1071,1071,348968,348968,0),(1072,1072,349496,349496,0),(1073,1073,350504,350504,0),(1074,1074,350860,350860,0),(1075,1075,351700,351700,0),(1076,1076,352236,352236,0),(1077,1077,352952,352952,0),(1078,1078,353372,353372,0),(1079,1080,354356,354644,1),(1081,1081,355656,355656,0),(1082,1082,356196,356196,0),(1083,1083,356880,356880,0),(1084,1084,357420,357420,0),(1085,1086,358140,358500,1),(1087,1087,359586,359586,0),(1088,1088,360098,360098,0),(1089,1089,360758,360758,0),(1090,1090,361190,361190,0),(1091,1092,362280,362568,1),(1093,1093,363660,363660,0),(1094,1094,364206,364206,0),(1095,1095,364782,364782,0),(1096,1096,365326,365326,0),(1097,1098,366422,366782,1),(1099,1100,367718,368118,1),(1101,1101,368850,368850,0),(1102,1102,369354,369354,0),(1103,1103,370456,370456,0),(1104,1104,370808,370808,0),(1105,1105,371576,371576,0),(1106,1106,372044,372044,0),(1107,1107,372764,372764,0),(1108,1108,373316,373316,0),(1109,1110,374424,374712,1),(1111,1111,375712,375712,0),(1112,1112,376264,376264,0),(1113,1113,376888,376888,0),(1114,1114,377444,377444,0),(1115,1116,378332,378692,1),(1117,1118,379808,380312,1),(1119,1120,381056,381440,1),(1121,1122,382484,382804,1),(1123,1123,383926,383926,0),(1124,1124,384486,384486,0),(1125,1125,385086,385086,0),(1126,1126,385648,385648,0),(1127,1128,386572,386940,1),(1129,1130,388068,388516,1),(1131,1131,389188,389188,0),(1132,1132,389752,389752,0),(1133,1134,390772,391096,1),(1135,1136,392000,392560,1),(1137,1138,393316,393884,1),(1139,1140,394940,395228,1),(1141,1142,396200,396770,1),(1143,1144,397526,398006,1),(1145,1146,398918,399298,1),(1147,1148,400378,400858,1),(1149,1150,401622,402062,1),(1151,1152,403212,403596,1),(1153,1154,404748,405324,1),(1155,1156,405804,406348,1),(1157,1158,407404,407788,1),(1159,1160,408868,409316,1),(1161,1162,410072,410564,1),(1163,1164,411726,412110,1),(1165,1166,413038,413558,1),(1167,1168,414334,414910,1),(1169,1170,415906,416194,1),(1171,1172,417364,417948,1),(1173,1174,418652,419238,1),(1175,1176,420158,420494,1),(1177,1178,421554,422094,1),(1179,1180,422874,423338,1),(1181,1182,424518,424910,1),(1183,1184,425846,426422,1),(1185,1186,427046,427638,1),(1187,1188,428824,429184,1),(1189,1190,430304,430688,1),(1191,1192,431480,432072,1),(1193,1194,433264,433660,1),(1195,1196,434612,435140,1),(1197,1198,435788,436386,1),(1199,1200,437466,437786,1),(1201,1202,438986,439586,1),(1203,1204,440386,440890,1),(1205,1206,441850,442246,1),(1207,1208,443366,443966,1),(1209,1210,444686,445126,1),(1211,1212,446158,446558,1),(1213,1214,447770,448376,1),(1215,1216,449024,449600,1),(1217,1218,450816,451152,1),(1219,1220,452296,452776,1),(1221,1222,453496,454048,1),(1223,1224,455270,455654,1),(1225,1226,456494,457106,1),(1227,1228,457922,458534,1),(1229,1230,459762,460082,1),(1231,1232,461312,461792,1),(1233,1234,462608,463224,1),(1235,1236,464088,464496,1),(1237,1238,465732,466350,1),(1239,1240,467046,467526,1),(1241,1242,468678,469074,1),(1243,1244,470194,470814,1),(1245,1246,471470,471998,1),(1247,1248,473174,473558,1),(1249,1250,474806,475306,1),(1251,1252,476134,476758,1),(1253,1254,477826,478186,1),(1255,1256,479186,479810,1),(1257,1258,480646,481222,1),(1259,1260,482480,482768,1),(1261,1262,483920,484550,1),(1263,1264,485390,486014,1),(1265,1266,486894,487314,1),(1267,1268,488394,489026,1),(1269,1270,489854,490358,1),(1271,1272,491558,491974,1),(1273,1274,493162,493666,1),(1275,1276,494306,494866,1),(1277,1278,496142,496562,1),(1279,1280,497840,498352,1),(1281,1282,499072,499712,1),(1283,1284,500994,501418,1),(1285,1286,502442,503084,1),(1287,1288,503804,504332,1),(1289,1290,505620,505956,1),(1291,1292,507246,507822,1),(1293,1294,508682,509328,1),(1295,1296,510192,510624,1),(1297,1298,511920,512500,1),(1299,1300,513364,513844,1),(1301,1302,515144,515504,1),(1303,1304,516806,517454,1),(1305,1306,518126,518778,1),(1307,1308,520084,520516,1),(1309,1310,521476,521996,1),(1311,1312,522788,523428,1),(1313,1314,524628,525060,1),(1315,1316,526108,526660,1),(1317,1318,527536,528194,1),(1319,1320,529512,529832,1),(1321,1322,531152,531812,1),(1323,1324,532568,533228,1),(1325,1326,534268,534652,1),(1327,1328,535978,536634,1),(1329,1330,537518,537950,1),(1331,1332,539160,539592,1)]
private def blk1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1333,1334,540852,541468,1),(1335,1336,542172,542836,1),(1337,1338,543976,544420,1),(1339,1340,545644,546172,1),(1341,1342,547060,547660,1),(1343,1344,548908,549292,1),(1345,1346,550364,551036,1),(1347,1348,551932,552604,1),(1349,1350,553864,554224,1),(1351,1352,555376,556000,1),(1353,1354,556800,557476,1),(1355,1356,558556,559004,1),(1357,1358,560280,560856,1),(1359,1360,561756,562268,1),(1361,1362,563628,564080,1),(1363,1365,565368,566544,1),(1366,1367,567226,568592,1),(1368,1369,569024,570356,1),(1370,1371,570900,571812,1),(1372,1373,572400,573772,1),(1374,1375,574228,575228,1),(1376,1377,575900,576764,1),(1378,1379,577388,578564,1),(1380,1381,578916,580296,1),(1382,1383,580986,581906,1),(1384,1385,582594,583698,1),(1386,1387,584058,585354,1),(1388,1389,586046,586970,1),(1390,1391,587522,588794,1),(1392,1393,589242,590430,1),(1394,1395,591070,591790,1),(1396,1397,592486,593746,1),(1398,1399,594210,595608,1),(1400,1401,596088,597020,1),(1402,1403,597720,599040,1),(1404,1405,599472,600592,1),(1406,1408,601240,602672,1),(1409,1410,604080,604448,1),(1411,1412,605760,606464,1),(1413,1414,607400,608000,1),(1415,1416,609128,609592,1),(1417,1418,610888,611596,1),(1419,1420,612436,612996,1),(1421,1422,614172,614640,1),(1423,1424,616062,616766,1),(1425,1426,617486,618146,1),(1427,1428,619572,619956,1),(1429,1431,621384,622800,1),(1432,1433,623512,624944,1),(1434,1435,625420,626380,1),(1436,1437,627096,628052,1),(1438,1439,628770,630208,1),(1440,1441,630592,631892,1),(1442,1443,632504,633368,1),(1444,1445,634052,635140,1),(1446,1447,635620,637066,1),(1448,1450,637786,639138,1),(1451,1452,640588,641028,1),(1453,1455,642480,643974,1),(1456,1457,644550,645930,1),(1458,1459,646416,647874,1),(1460,1462,648450,650094,1),(1463,1464,651174,651654,1),(1465,1466,652822,653554,1),(1467,1468,654526,655258,1),(1469,1470,656602,656938,1),(1471,1473,658408,660092,1),(1474,1476,660752,662392,1),(1477,1479,663652,665286,1),(1480,1481,665862,667342,1),(1482,1483,667774,669256,1),(1484,1486,669880,671342,1),(1487,1488,672828,673308,1),(1489,1491,674796,676228,1),(1492,1493,676972,678464,1),(1494,1496,678956,680652,1),(1497,1498,681648,682284,1),(1499,1501,683782,685586,1),(1502,1504,686336,688068,1),(1505,1507,689076,690936,1),(1508,1510,691608,693212,1),(1511,1513,694722,696562,1),(1514,1516,697318,698874,1),(1517,1519,700314,702014,1),(1520,1522,702590,704286,1),(1523,1525,705808,707512,1),(1526,1528,708160,709936,1),(1529,1531,711316,713230,1),(1532,1534,713994,715554,1),(1535,1537,716778,718746,1),(1538,1540,719514,720966,1),(1541,1543,722418,724472,1),(1544,1546,725240,726828,1),(1547,1549,727980,730032,1),(1550,1552,730632,732320,1),(1553,1555,733872,735544,1),(1556,1558,736320,738072,1),(1559,1561,739630,741346,1),(1562,1564,742046,743790,1),(1565,1567,745038,747108,1),(1568,1570,747780,749448,1),(1571,1573,751018,752858,1),(1574,1576,753644,755148,1),(1577,1579,756624,758726,1),(1580,1582,759350,760982,1),(1583,1585,762564,764308,1),(1586,1588,765028,766832,1),(1589,1591,768188,770116,1),(1592,1594,770908,772748,1),(1595,1597,773868,775896,1),(1598,1600,776632,778232,1),(1601,1604,779832,782528,2),(1605,1608,783376,786230,2),(1609,1612,787838,790154,1),(1613,1616,791766,794254,1),(1617,1619,795094,797520,1),(1620,1622,797952,800382,1),(1623,1626,801462,803874,1),(1627,1630,805500,807948,1),(1631,1634,809340,812148,2),(1635,1638,813012,815896,2)]
private def blk2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1639,1642,817376,819928,1),(1643,1646,821488,823958,1),(1647,1650,825038,827790,1),(1651,1654,829302,831832,1),(1655,1658,833152,836164,2),(1659,1662,837100,839808,1),(1663,1666,841470,843774,1),(1667,1670,845440,848324,1),(1671,1674,849436,852124,1),(1675,1678,853444,856126,1),(1679,1682,857710,860546,1),(1683,1686,861506,864250,1),(1687,1690,865690,868278,1),(1691,1694,869862,872766,1),(1695,1698,873662,876754,2),(1699,1702,878452,880856,1),(1703,1706,882416,885028,1),(1707,1710,886164,889024,1),(1711,1714,890648,893492,1),(1715,1718,894668,897606,1),(1719,1722,898746,901618,1),(1723,1726,903340,905942,1),(1727,1730,907502,910062,1),(1731,1734,911214,914354,2),(1735,1738,915738,918390,1),(1739,1742,920046,923026,1),(1743,1746,924010,926842,1),(1747,1751,928588,932652,2),(1752,1755,933228,936720,2),(1756,1759,937596,941438,2),(1760,1763,942078,945810,2),(1764,1768,946314,950452,2),(1769,1773,952132,955976,2),(1774,1777,956862,960614,2),(1778,1782,961370,965430,2),(1783,1787,967212,971482,2),(1788,1792,972074,976530,2),(1793,1797,978150,982202,2),(1798,1801,983042,986858,2),(1802,1806,987690,991562,2),(1807,1810,993218,996022,1),(1811,1815,997832,1001730,2),(1816,1820,1002634,1007222,2),(1821,1824,1008434,1011742,1),(1825,1829,1013182,1017662,2),(1830,1834,1018142,1022768,2),(1835,1839,1024232,1028610,2),(1840,1843,1029314,1033226,2),(1844,1848,1034146,1038272,2),(1849,1853,1040078,1044682,2),(1854,1858,1045294,1049602,2),(1859,1863,1051162,1055446,2),(1864,1868,1056374,1061280,2),(1869,1873,1062336,1067294,2),(1874,1878,1068230,1072522,2),(1879,1884,1074400,1079388,2),(1885,1889,1080732,1085580,2),(1890,1894,1086012,1090858,2),(1895,1899,1092370,1096738,2),(1900,1904,1097458,1102478,2),(1905,1909,1103486,1108772,2),(1910,1914,1109532,1113964,2),(1915,1920,1115492,1120836,2),(1921,1926,1122628,1127538,2),(1927,1932,1129378,1134848,2),(1933,1938,1136780,1141986,2),(1939,1944,1143642,1149168,2),(1945,1950,1150720,1156108,2),(1951,1956,1158058,1163130,2),(1957,1962,1164966,1170342,2),(1963,1968,1172142,1177464,2),(1969,1974,1179244,1184744,2),(1975,1980,1186304,1191866,2),(1981,1986,1193558,1199072,2),(1987,1992,1201058,1206298,2),(1993,1998,1208290,1213790,2),(1999,2004,1215788,1221206,2),(2005,2010,1222806,1228274,2),(2011,2016,1230284,1235440,2),(2017,2022,1237456,1243212,2),(2023,2028,1244844,1250466,2),(2029,2035,1252494,1259546,2),(2036,2041,1260562,1267154,2),(2042,2047,1268174,1274562,2),(2048,2053,1275586,1282202,2),(2054,2060,1283138,1290374,2),(2061,2066,1291742,1297930,2),(2067,2072,1299178,1305502,2),(2073,2079,1306882,1314268,2),(2080,2086,1315036,1322922,2),(2087,2093,1325008,1332396,2),(2094,2100,1333092,1340822,2),(2101,2107,1342722,1350312,2)]
private def blk3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(2108,2114,1351272,1359170,2),(2115,2121,1360274,1367982,2),(2122,2128,1369042,1376600,2),(2129,2135,1378728,1386182,2),(2136,2142,1386886,1394974,2),(2143,2149,1397116,1404704,2),(2150,2156,1405544,1413472,2),(2157,2163,1414908,1422880,2),(2164,2170,1423960,1431572,2),(2171,2178,1433564,1442114,2),(2179,2186,1444292,1453038,2),(2187,2194,1454496,1463544,2),(2195,2202,1465296,1474076,2),(2203,2210,1476278,1485236,2),(2211,2218,1486556,1495880,2),(2219,2226,1497776,1506356,2),(2227,2234,1508436,1517548,2),(2235,2242,1518732,1528246,2),(2243,2250,1530488,1539098,2),(2251,2258,1541348,1550520,2),(2259,2266,1552020,1560824,2),(2267,2275,1563090,1574010,3),(2276,2284,1575146,1586194,3),(2285,2293,1588018,1599464,3),(2294,2302,1600544,1611118,2),(2303,2311,1613050,1624596,3),(2312,2320,1625684,1636392,2),(2321,2329,1638492,1649874,3),(2330,2338,1650802,1661698,2),(2339,2347,1664036,1675324,3),(2348,2356,1676496,1687498,2),(2357,2366,1689854,1701938,3),(2367,2376,1703510,1716134,3),(2377,2386,1718510,1731016,3),(2387,2396,1732816,1745744,3),(2397,2406,1747216,1759904,3),(2407,2416,1762200,1774454,2),(2417,2426,1776870,1789784,3),(2427,2436,1791400,1803860,2),(2437,2446,1806296,1818890,2),(2447,2457,1821336,1835536,3),(2458,2467,1836764,1851098,3),(2468,2477,1852330,1866386,3),(2478,2487,1867082,1880750,3),(2488,2497,1881990,1896286,3),(2498,2508,1897534,1912348,3),(2509,2519,1914652,1929878,3),(2520,2530,1930454,1945710,3),(2531,2541,1948240,1963170,3),(2542,2552,1964370,1980522,3),(2553,2563,1982106,1997904,3),(2564,2574,1999184,2014406,3),(2575,2586,2016446,2032802,3),(2587,2598,2035178,2051984,3),(2599,2610,2054448,2071026,3),(2611,2622,2073258,2090160,3),(2623,2634,2092680,2109536,3),(2635,2646,2111456,2128162,3),(2647,2658,2130808,2147938,3),(2659,2670,2150596,2167092,3),(2671,2683,2169762,2189332,3),(2684,2696,2190532,2209958,3),(2697,2709,2211638,2231502,3),(2710,2722,2232582,2252742,3),(2723,2735,2255070,2275190,3),(2736,2748,2276054,2295938,3),(2749,2762,2298686,2319706,3),(2763,2776,2321542,2342740,3),(2777,2790,2345516,2366400,3)]
private def blk4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(2791,2804,2369190,2391246,3),(2805,2818,2392526,2414442,3),(2819,2832,2417260,2438172,3),(2833,2847,2441004,2464732,4),(2848,2862,2466140,2490504,3),(2863,2878,2492952,2517970,4),(2879,2893,2520848,2545206,3),(2894,2908,2546652,2570864,3),(2909,2924,2573772,2599942,4),(2925,2940,2601382,2627734,4),(2941,2956,2630486,2656340,3),(2957,2972,2659296,2686074,3),(2973,2988,2688054,2714560,3),(2989,3005,2717080,2745932,4),(3006,3022,2746928,2776486,4),(3023,3039,2779508,2808276,4),(3040,3056,2809428,2839650,4),(3057,3073,2841686,2871766,4),(3074,3090,2873222,2902888,4),(3091,3108,2905688,2936584,4),(3109,3126,2939692,2970796,4),(3127,3144,2973812,3005320,3),(3145,3162,3007624,3039226,3),(3163,3180,3042388,3073916,3),(3181,3199,3077096,3111988,4),(3200,3218,3113268,3148796,4),(3219,3237,3150812,3185896,4),(3238,3256,3187514,3222658,4),(3257,3276,3225914,3262618,4),(3277,3296,3265754,3302838,4),(3297,3316,3304710,3342610,4),(3317,3336,3345790,3383116,4),(3337,3356,3386336,3424112,4),(3357,3377,3426344,3468116,4),(3378,3398,3469240,3510860,4),(3399,3419,3512900,3554882,4),(3420,3441,3555746,3600050,4),(3442,3463,3601770,3647098,4),(3464,3485,3648826,3692954,4),(3486,3507,3693938,3739328,4),(3508,3529,3741080,3787318,4),(3530,3552,3788726,3835814,4),(3553,3575,3838694,3886130,4),(3576,3598,3887314,3935420,4),(3599,3622,3938900,3988132,4),(3623,3646,3991754,4041508,4),(3647,3670,4044628,4094240,4),(3671,3694,4097910,4148554,4),(3695,3719,4151506,4205946,4),(3720,3744,4206906,4261826,4)]
private def blk5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(3745,3769,4264370,4320166,4),(3770,3795,4321510,4378540,4),(3796,3821,4380268,4439524,4),(3822,3848,4440532,4501932,4),(3849,3875,4504496,4565618,4),(3876,3902,4566770,4629232,4),(3903,3930,4631832,4695296,4),(3931,3958,4699226,4762508,4),(3959,3986,4766324,4830248,4),(3987,4014,4832900,4898584,4),(4015,4042,4901464,4966802,4),(4043,4071,4970522,5038526,4),(4072,4100,5040558,5110922,4),(4101,4130,5113654,5185776,4),(4131,4160,5188368,5261648,4),(4161,4191,5264240,5340244,4),(4192,4222,5342324,5418868,4),(4223,4253,5422948,5500416,4),(4254,4284,5501832,5579448,4),(4285,4316,5582872,5663334,4),(4317,4348,5666210,5746870,4),(4349,4380,5751218,5831984,4),(4381,4413,5836016,5921064,4),(4414,4446,5923270,6008322,4),(4447,4480,6012768,6100846,4),(4481,4514,6105326,6195220,4),(4515,4548,6197236,6288108,4),(4549,4583,6292656,6386994,4),(4584,4618,6388514,6482806,4),(4619,4653,6487246,6582886,4),(4654,4689,6585022,6685124,4),(4690,4726,6686708,6789546,4),(4727,4763,6794082,6898088,4),(4764,4800,6899672,7004198,4),(4801,4838,7008998,7115984,4),(4839,4876,7119208,7227476,4),(4877,4915,7232352,7344744,4)]
private def blk6 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(4916,4954,7347200,7461080,4),(4955,4993,7465040,7580052,4),(4994,5033,7582312,7702082,4),(5034,5074,7703758,7826884,4),(5075,5115,7830244,7954344,4),(5116,5156,7956900,8082228,4),(5157,5198,8085648,8214758,4),(5199,5240,8218222,8347742,4),(5241,5283,8351234,8485960,4),(5284,5326,8488600,8623266,4),(5327,5370,8627826,8765350,4),(5371,5414,8770550,8911442,4),(5415,5459,8914178,9060840,4),(5460,5505,9061992,9213198,4),(5506,5551,9215950,9368216,4),(5552,5598,9370984,9526662,4),(5599,5645,9531742,9687886,4),(5646,5692,9689766,9848940,4),(5693,5740,9854632,10015172,4),(5741,5788,10020912,10184070,4),(5789,5837,10189026,10358710,4),(5838,5887,10360366,10536884,4),(5888,5937,10539700,10715800,4),(5938,5988,10718768,10899902,4),(5989,6040,10905726,11089708,4),(6041,6092,11094880,11283420,4),(6093,6145,11287476,11480662,4),(6146,6198,11483290,11677826,4)]
private def blk7 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(6199,6252,11684024,11881890,4),(6253,6306,11887506,12088186,4),(6307,6361,12093178,12302234,4),(6362,6417,12305414,12518284,4),(6418,6473,12521492,12740168,4),(6474,6530,12742136,12963226,4),(6531,6588,12966946,13193722,4),(6589,6646,13199702,13426408,4),(6647,6705,13432392,13667502,4),(6706,6765,13670370,13912614,4),(6766,6826,13915782,14163470,4),(6827,6887,14170296,14420348,4),(6888,6948,14422268,14674982,4),(6949,7011,14681930,14942902,4),(7012,7074,14946406,15212246,4),(7075,7138,15217886,15488530,4),(7139,7203,15494910,15772712,4),(7204,7268,15776312,16058740,4),(7269,7334,16063584,16352746,4),(7335,7401,16356634,16651380,4),(7402,7469,16655080,16959786,4),(7470,7538,16961754,17274186,4)]
private def blk8 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(7539,7607,17278482,17593382,4),(7608,7677,17595910,17917060,4),(7678,7748,17920540,18249982,4),(7749,7820,18254302,18589998,4),(7821,7893,18594678,18939212,4),(7894,7966,18943158,19289618,4),(7967,8040,19297298,19649924,4),(8041,8115,19656644,20018714,4),(8116,8190,20022770,20389324,4),(8191,8267,20397514,20777136,4),(8268,8344,20779632,21164414,4),(8345,8422,21171086,21561354,4),(8423,8501,21569776,21970222,4),(8502,8581,21972814,22386388,4),(8582,8662,22390060,22807566,4),(8663,8744,22816228,23243256,4),(8745,8827,23247416,23686666,4),(8828,8911,23691078,24139382,4)]
private def blk9 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(8912,8996,24143830,24600044,4),(8997,9082,24606040,25073254,4),(9083,9169,25082014,25558804,4),(9170,9257,25561924,26051590,4),(9258,9346,26054674,26551920,4),(9347,9436,26560536,27065348,4),(9437,9527,27074784,27592846,4),(9528,9619,27596014,28129258,4),(9620,9712,28132714,28672128,4),(9713,9806,28680948,29231130,4),(9807,9901,29236722,29802162,4),(9902,9997,29807112,30382488,4),(9998,9999,30387486,30393486,1)]

private def allBlks : List (ℕ × ℕ × ℕ × ℕ × ℕ) := blk0 ++ blk1 ++ blk2 ++ blk3 ++ blk4 ++ blk5 ++ blk6 ++ blk7 ++ blk8 ++ blk9

private theorem h_blocks_T_cert :
    verifyTPairsAll pmTree (endpointsOfBlocks allBlks) = true := by
  decide +kernel

private theorem h_blk_0 :
    checkBlockList pmTree mertTree blk0 = true ∧ blocksCover 1067 1333 blk0 = true := by
  decide +kernel

private theorem h_blk_1 :
    checkBlockList pmTree mertTree blk1 = true ∧ blocksCover 1333 1639 blk1 = true := by
  decide +kernel

private theorem h_blk_2 :
    checkBlockList pmTree mertTree blk2 = true ∧ blocksCover 1639 2108 blk2 = true := by
  decide +kernel

private theorem h_blk_3 :
    checkBlockList pmTree mertTree blk3 = true ∧ blocksCover 2108 2791 blk3 = true := by
  decide +kernel

private theorem h_blk_4 :
    checkBlockList pmTree mertTree blk4 = true ∧ blocksCover 2791 3745 blk4 = true := by
  decide +kernel

private theorem h_blk_5 :
    checkBlockList pmTree mertTree blk5 = true ∧ blocksCover 3745 4916 blk5 = true := by
  decide +kernel

private theorem h_blk_6 :
    checkBlockList pmTree mertTree blk6 = true ∧ blocksCover 4916 6199 blk6 = true := by
  decide +kernel

private theorem h_blk_7 :
    checkBlockList pmTree mertTree blk7 = true ∧ blocksCover 6199 7539 blk7 = true := by
  decide +kernel

private theorem h_blk_8 :
    checkBlockList pmTree mertTree blk8 = true ∧ blocksCover 7539 8912 blk8 = true := by
  decide +kernel

private theorem h_blk_9 :
    checkBlockList pmTree mertTree blk9 = true ∧ blocksCover 8912 10000 blk9 = true := by
  decide +kernel

private lemma blk_T_ok {b : ℕ × ℕ × ℕ × ℕ × ℕ} (hb : b ∈ allBlks)
    (h1 : b.1 < 20000) (h2 : b.2.1 < 20000) :
    T b.1 = b.2.2.1 ∧ T b.2.1 = b.2.2.2.1 := by
  have hall := verifyTPairsAll_sound h_blocks_T_cert
  have hmem := mem_endpointsOfBlocks hb
  exact ⟨hall (b.1, b.2.2.1) hmem.1 h1, hall (b.2.1, b.2.2.2.1) hmem.2 h2⟩

private lemma regime2_closed {q : ℕ} (hlo : 1067 ≤ q) (hhi : q < 10000) :
    3 * L q ≤ T q := by
  by_cases h0 : q < 1333
  · exact checkBlockList_sound (fun b hb => blk_T_ok (by simp only [allBlks, List.mem_append]; tauto)) h_blk_0.1 h_blk_0.2 q (by omega) h0
  ·
    by_cases h1 : q < 1639
    · exact checkBlockList_sound (fun b hb => blk_T_ok (by simp only [allBlks, List.mem_append]; tauto)) h_blk_1.1 h_blk_1.2 q (by omega) h1
    ·
      by_cases h2 : q < 2108
      · exact checkBlockList_sound (fun b hb => blk_T_ok (by simp only [allBlks, List.mem_append]; tauto)) h_blk_2.1 h_blk_2.2 q (by omega) h2
      ·
        by_cases h3 : q < 2791
        · exact checkBlockList_sound (fun b hb => blk_T_ok (by simp only [allBlks, List.mem_append]; tauto)) h_blk_3.1 h_blk_3.2 q (by omega) h3
        ·
          by_cases h4 : q < 3745
          · exact checkBlockList_sound (fun b hb => blk_T_ok (by simp only [allBlks, List.mem_append]; tauto)) h_blk_4.1 h_blk_4.2 q (by omega) h4
          ·
            by_cases h5 : q < 4916
            · exact checkBlockList_sound (fun b hb => blk_T_ok (by simp only [allBlks, List.mem_append]; tauto)) h_blk_5.1 h_blk_5.2 q (by omega) h5
            ·
              by_cases h6 : q < 6199
              · exact checkBlockList_sound (fun b hb => blk_T_ok (by simp only [allBlks, List.mem_append]; tauto)) h_blk_6.1 h_blk_6.2 q (by omega) h6
              ·
                by_cases h7 : q < 7539
                · exact checkBlockList_sound (fun b hb => blk_T_ok (by simp only [allBlks, List.mem_append]; tauto)) h_blk_7.1 h_blk_7.2 q (by omega) h7
                ·
                  by_cases h8 : q < 8912
                  · exact checkBlockList_sound (fun b hb => blk_T_ok (by simp only [allBlks, List.mem_append]; tauto)) h_blk_8.1 h_blk_8.2 q (by omega) h8
                  ·
                    exact checkBlockList_sound (fun b hb => blk_T_ok (by simp only [allBlks, List.mem_append]; tauto)) h_blk_9.1 h_blk_9.2 q (by omega) hhi

private lemma main_3L_le_T {q : ℕ} (hq1 : 245 < q) (hq2 : q < 20000) :
    3 * L q ≤ T q := by
  by_cases h0 : q < 520
  · exact exactRange_closed 246 520 (by decide) h_lo_0 q (by omega) h0
  · by_cases h1 : q < 740
    · exact exactRange_closed 520 740 (by decide) h_lo_1 q (by omega) h1
    · by_cases h2 : q < 920
      · exact exactRange_closed 740 920 (by decide) h_lo_2 q (by omega) h2
      · by_cases h3 : q < 1067
        · exact exactRange_closed 920 1067 (by decide) h_lo_3 q (by omega) h3
        · by_cases h4 : q < 10000
          · exact regime2_closed (by omega) h4
          · exact regime1_closed (by omega) hq2

theorem main_H3 : OMA.R_oeis_a262669_R2.H3 := by
  intro q hq1 hq2
  rw [a_add_e_add_c_eq_T (by omega), a_add_e_eq_L (by omega)]
  exact main_3L_le_T hq1 hq2

end OMA.P_oeis_a262669_R2_H3

theorem OMA.solution : OMA.R_oeis_a262669_R2.H3 :=
  OMA.P_oeis_a262669_R2_H3.main_H3
