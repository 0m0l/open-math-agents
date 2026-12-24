import OMAStatements.S_mo_190954
import Mathlib

open OMA.S_mo_190954

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/proofs/wp-n-conjecture.lean (via LTS Wiki)
-- Disproof of the Browkin-Brzezinski n-conjecture (exponent 2n-5) for n = 12.
-- The counterexample family and all supporting lemmas are ported from the merged
-- disproof of the twin statement wp-n-conjecture (same rad, same row, same n = 12).

namespace OMA.P_mo_190954

namespace Twelve

/- We use row (u k) for k ≥ 1. Every magnitude is a natural number.
   Positions 0 and 3 are positive. The last eight positions have the form
   -b x^(19-2i) v^(2i+1) for i = 0, 3, 4, ..., 9 in this order. -/

def u (k : ℕ) : ℕ := 2 ^ (9*k+1)

def v (x : ℕ) : ℕ := x^2 - 1

def A (x : ℕ) : ℕ := 7 * v x * (x+1)^38

def G (x : ℕ) : ℕ := 163208757248 * x^13

def row (x : ℕ) : Fin 12 → ℤ :=
  ![↑(A x),
    -↑(7 * v x * (x-1)^38 : ℕ),
    -↑(163208757248 * x^27 : ℕ),
    ↑(G x),
    -↑(781684047872 * x^19 * v x : ℕ),
    -↑(149183004672 * x^13 * (v x)^7 : ℕ),
    -↑(50763661312 * x^11 * (v x)^9 : ℕ),
    -↑(4985716736 * x^9 * (v x)^11 : ℕ),
    -↑(287637504 * x^7 * (v x)^13 : ℕ),
    -↑(8988672 * x^5 * (v x)^15 : ℕ),
    -↑(127680 * x^3 * (v x)^17 : ℕ),
    -↑(532 * x * (v x)^19 : ℕ)]

theorem large {k : ℕ} (hk : 1 ≤ k) : 1024 ≤ u k := by
  change 2^10 ≤ 2^(9*k+1)
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem le_v {x : ℕ} (hx : 1024 ≤ x) : x ≤ v x := by
  unfold v
  have h : x + 1 ≤ x^2 := by nlinarith
  omega

theorem v_eq {x : ℕ} (hx : 1024 ≤ x) : v x = (x-1)*(x+1) := by
  have h : (x-1)*(x+1) + 1 = x^2 := by
    have ht : x-1+1 = x := by omega
    nlinarith [congrArg (fun y => y*x) ht]
  unfold v
  omega

theorem at_zero (x : ℕ) : row x 0 = ↑(A x) := rfl

theorem at_three (x : ℕ) : row x 3 = ↑(G x) := rfl

-- Expand the sum before substituting the large terms.
theorem sum_row (a b c d e f g h i j l m : ℤ) :
    ∑ t : Fin 12, ![a,b,c,d,e,f,g,h,i,j,l,m] t =
      a+(b+(c+(d+(e+(f+(g+(h+(i+(j+(l+m)))))))))) := by
  simp [Fin.sum_univ_succ]

set_option maxHeartbeats 1200000 in
theorem balance {x : ℕ} (hx : 1024 ≤ x) : ∑ i, row x i = 0 := by
  have h : 1 ≤ x := by omega
  have h2 : 1 ≤ x^2 := by nlinarith
  rw [row, sum_row]
  simp only [A, G, v, Nat.cast_sub h, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  -- The remaining goal is a polynomial identity over the integers.
  grind only

-- Squaring removes the alternating sign of 2^(9*k) modulo 19.
theorem coprime_terms {k : ℕ} (hk : 1 ≤ k) : Nat.Coprime (A (u k)) (G (u k)) := by
  have hx := large hk
  have hv : v (u k) + 1 = (u k)^2 := Nat.sub_add_cancel (by nlinarith)
  have h19 : (u k)^2 ≡ 4 [MOD 19] := by
    have ht : (2^18 : ℕ) ≡ 1 [MOD 19] := by decide
    calc
      (u k)^2 = (2^18)^k * 4 := by
        unfold u
        rw [← pow_mul, ← pow_mul, show (9*k+1)*2 = 18*k+2 by omega, pow_add]
        rfl
      _ ≡ 1^k * 4 [MOD 19] := (ht.pow k).mul (Nat.ModEq.refl _)
      _ = 4 := by simp
  have h2 : 2 ∣ (u k)^2 := dvd_pow (dvd_pow_self _ (by omega : 9*k+1 ≠ 0)) (by decide)
  change (u k)^2 % 19 = 4 % 19 at h19
  have hv2 : Nat.Coprime (v (u k)) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have hv19 : Nat.Coprime (v (u k)) 19 :=
    ((show Nat.Prime 19 by decide).coprime_iff_not_dvd.mpr (by omega)).symm
  have hd : u k + 1 ∣ v (u k) := by
    rw [v_eq hx]
    exact dvd_mul_left _ _
  have ha (p : ℕ) (h7 : Nat.Coprime 7 p) (hp : Nat.Coprime (v (u k)) p) :
      Nat.Coprime (A (u k)) p :=
    (h7.mul_left hp).mul_left ((hp.of_dvd_left hd).pow_left 38)
  have ha2 := ha 2 (by decide) hv2
  have ha19 := ha 19 (by decide) hv19
  unfold G
  rw [show (163208757248 : ℕ) = 19 * 2^33 by decide]
  exact (ha19.mul_right (ha2.pow_right 33)).mul_right ((ha2.pow_right (9*k+1)).pow_right 13)

theorem primitive {k : ℕ} (hk : 1 ≤ k) : Finset.univ.gcd (row (u k)) = 1 := by
  let d := Finset.univ.gcd (row (u k))
  have hd (i : Fin 12) : d.natAbs ∣ (row (u k) i).natAbs :=
    Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  have ha : d.natAbs ∣ A (u k) := by simpa only [at_zero, Int.natAbs_natCast] using hd 0
  have hg : d.natAbs ∣ G (u k) := by simpa only [at_three, Int.natAbs_natCast] using hd 3
  have h1 := Nat.dvd_gcd ha hg
  rw [(coprime_terms hk).gcd_eq_one] at h1
  have hd1 : d ∣ (1 : ℤ) := Int.natAbs_dvd_natAbs.mp h1
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact isUnit_of_dvd_one hd1

theorem G_bounds {x : ℕ} (hx : 1024 ≤ x) : 0 < G x ∧ G x < x^20 := by
  have xp : 0 < x := by omega
  have h : 163208757248 < x^7 :=
    lt_of_lt_of_le (by decide : 163208757248 < 1024^7) (Nat.pow_le_pow_left hx _)
  refine ⟨by unfold G; positivity, ?_⟩
  calc
    G x < x^7 * x^13 := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = x^20 := (pow_add x 7 13).symm

theorem negative {x : ℕ} (hx : 1024 ≤ x) (i : Fin 12) (hi : i ≠ 0) (hj : i ≠ 3) :
    row x i < -(G x : ℤ) := by
  have hv := le_v hx
  have hn (n : ℕ) (h : x^20 ≤ n) : -(n : ℤ) < -(G x : ℤ) :=
    neg_lt_neg (Int.ofNat_lt.mpr ((G_bounds hx).2.trans_le h))
  have he (b m n : ℕ) (hb : 1 ≤ b) (heq : m+n = 20) :
      -↑(b*x^m*(v x)^n : ℕ) < -(G x : ℤ) := by
    apply hn
    calc
      x^20 = 1*x^m*x^n := by rw [one_mul, ← pow_add, heq]
      _ ≤ b*x^m*(v x)^n := Nat.mul_le_mul (Nat.mul_le_mul_right _ hb) (Nat.pow_le_pow_left hv _)
  fin_cases i
  · exact (hi rfl).elim
  · change -↑(7 * v x * (x-1)^38 : ℕ) < -(G x : ℤ)
    apply hn
    have hxm : x ≤ (x-1)^2 := by
      have hh : x-1+1 = x := by omega
      nlinarith [show 2 ≤ x-1 by omega]
    calc
      x^20 = 1*x*x^19 := by rw [one_mul, ← pow_succ']
      _ ≤ 7 * v x * ((x-1)^2)^19 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide) hv) (Nat.pow_le_pow_left hxm _)
      _ = _ := by rw [← pow_mul]
  · change -↑(163208757248 * x^27 : ℕ) < -(G x : ℤ)
    apply hn
    calc
      x^20 = 1*x^20 := (one_mul _).symm
      _ ≤ 163208757248 * x^27 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  · exact (hj rfl).elim
  · have h := he 781684047872 19 1 (by decide) rfl
    rw [pow_one] at h
    exact h
  · exact he 149183004672 13 7 (by decide) rfl
  · exact he 50763661312 11 9 (by decide) rfl
  · exact he 4985716736 9 11 (by decide) rfl
  · exact he 287637504 7 13 (by decide) rfl
  · exact he 8988672 5 15 (by decide) rfl
  · exact he 127680 3 17 (by decide) rfl
  · have h := he 532 1 19 (by decide) rfl
    rw [pow_one] at h
    exact h

-- Away from index 0, one negative term outweighs all the positive terms.
theorem sum_negative {x : ℕ} (hx : 1024 ≤ x) {s : Finset (Fin 12)}
    (h0 : 0 ∉ s) (i : Fin 12) (hi : i ∈ s) (hi3 : i ≠ 3) :
    ∑ j ∈ s, row x j < 0 := by
  have hg := (G_bounds hx).1
  have h : ∀ j ∈ s.erase i, row x j ≤ if j = 3 then (G x : ℤ) else 0 := by
    intro j hj
    split
    · subst j
      exact (at_three x).le
    · rename_i h3
      have hj0 : j ≠ 0 := by
        rintro rfl
        exact h0 (Finset.mem_of_mem_erase hj)
      have := negative hx j hj0 h3
      omega
  have hb : ∑ j ∈ s.erase i, row x j ≤ (G x : ℤ) := by
    refine (Finset.sum_le_sum h).trans ?_
    by_cases h3 : 3 ∈ s.erase i <;> simp [h3]
  have hi0 : i ≠ 0 := by rintro rfl; exact h0 hi
  have hn := negative hx i hi0 hi3
  rw [← Finset.sum_erase_add s _ hi]
  omega

theorem nondegenerate {x : ℕ} (hx : 1024 ≤ x) (s : Finset (Fin 12))
    (hs : s.Nonempty) (ht : s ≠ Finset.univ) : ∑ j ∈ s, row x j ≠ 0 := by
  -- Both sides of a proper zero sum would have to contain index 0.
  have must (t : Finset (Fin 12)) (hne : t.Nonempty) (hz : ∑ j ∈ t, row x j = 0) :
      0 ∈ t := by
    by_contra hn
    have only (i : Fin 12) (hi : i ∈ t) : i = 3 := by
      by_contra h
      exact (sum_negative hx hn i hi h).ne hz
    obtain ⟨i, hi⟩ := hne
    have h3 : (3 : Fin 12) ∈ t := (only i hi) ▸ hi
    have ht3 : t = {3} := by
      ext j
      rw [Finset.mem_singleton]
      exact ⟨only j, by rintro rfl; exact h3⟩
    rw [ht3, Finset.sum_singleton, at_three] at hz
    have := (G_bounds hx).1
    omega
  intro h
  have hc : sᶜ.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt (Finset.compl_eq_empty_iff s).mp ht)
  have hz := Finset.sum_add_sum_compl s (row x)
  rw [h, zero_add, balance hx] at hz
  exact (Finset.mem_compl.mp (must sᶜ hc hz)) (must s hs h)

theorem height {x : ℕ} (hx : 1024 ≤ x) :
    Finset.univ.sup (fun i => (row x i).natAbs) = A x := by
  -- After deleting 0 and any other index, at least one of 1 and 2 remains.
  have hl (i : Fin 12) (hi : i ≠ 0) : -(A x : ℤ) < row x i := by
    let t := (Finset.univ : Finset (Fin 12)).erase 0
    have hm : i ∈ t := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    have hs : 0 ∉ t.erase i := by simp [t]
    have hneg : ∑ j ∈ t.erase i, row x j < 0 := by
      by_cases h : i = 1
      · exact sum_negative hx hs 2 (by simp [t, h]) (by decide)
      · exact sum_negative hx hs 1 (by simp [t, Ne.symm h]) (by decide)
    have ht : ∑ j ∈ t, row x j + row x 0 = 0 :=
      (Finset.sum_erase_add Finset.univ (row x) (Finset.mem_univ 0)).trans (balance hx)
    rw [← Finset.sum_erase_add t _ hm, at_zero] at ht
    omega
  have hg : G x < A x := by
    have := hl 1 (by decide)
    have := negative hx 1 (by decide) (by decide)
    omega
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    by_cases hi : i = 0
    · subst i
      exact le_rfl
    by_cases hi3 : i = 3
    · subst i
      exact hg.le
    have := hl i hi
    have := negative hx i hi hi3
    omega
  · have h := Finset.le_sup (f := fun i => (row x i).natAbs) (Finset.mem_univ (0 : Fin 12))
    simpa only [at_zero, Int.natAbs_natCast] using h

theorem rad_pos (m : ℕ) : 0 < rad m := by
  exact Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem rad_le {m : ℕ} (hm : 1 ≤ m) : rad m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

theorem rad_pow (m j : ℕ) (hj : 1 ≤ j) : rad (m^j) = rad m := by
  unfold rad
  rw [Nat.primeFactors_pow m (by omega : j ≠ 0)]

theorem rad_mul_le (a b : ℕ) : rad (a*b) ≤ rad a * rad b := by
  have hpos : 0 < rad a * rad b := Nat.mul_pos (rad_pos a) (rad_pos b)
  by_cases ha : a = 0
  · rw [show a*b = 0 by simp [ha], show rad 0 = 1 by simp [rad]]
    exact hpos
  by_cases hb : b = 0
  · rw [show a*b = 0 by simp [hb], show rad 0 = 1 by simp [rad]]
    exact hpos
  apply Nat.le_of_dvd hpos
  unfold rad
  rw [Nat.primeFactors_mul ha hb]
  exact ⟨_, Finset.prod_union_inter.symm⟩

theorem rad_dvd {m n : ℕ} (h : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ∣ n) :
    rad m ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  have hs : m.primeFactors ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpp, hpm, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, h p hpp hpm, hn⟩
  exact (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans
    (Nat.prod_primeFactors_dvd n)

/-- Every prime divisor of m also divides d. -/
def Supported (d m : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ m → p ∣ d

theorem Supported.of_dvd {d a : ℕ} (h : a ∣ d) : Supported d a :=
  fun _ _ hp => hp.trans h

theorem Supported.mul {d a b : ℕ} (ha : Supported d a) (hb : Supported d b) :
    Supported d (a*b) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (ha p hp) (hb p hp)

theorem Supported.pow {d a : ℕ} (ha : Supported d a) (n : ℕ) : Supported d (a^n) :=
  fun p hp h => ha p hp (hp.dvd_of_dvd_pow h)

theorem Supported.neg {d a : ℕ} (ha : Supported d a) :
    Supported d (-(a : ℤ)).natAbs := by
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact ha

theorem support {k : ℕ} (hk : 1 ≤ k) (i : Fin 12) :
    Supported (570570 * v (u k)) (row (u k) i).natAbs := by
  let x := u k
  -- All fixed coefficients divide 570570^33, as checked separately below.
  have hc (c : ℕ) (hd : c ∣ 570570^33) : Supported (570570 * v x) c := by
    intro p hp h
    exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow (h.trans hd)) _
  have hu : Supported (570570 * v x) x := (hc 2 (by decide)).pow (9*k+1)
  have hv : Supported (570570 * v x) (v x) := Supported.of_dvd (dvd_mul_left _ _)
  have he : v x = (x-1)*(x+1) := v_eq (large hk)
  have hp : Supported (570570 * v x) (x+1) := by
    apply Supported.of_dvd
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hm : Supported (570570 * v x) (x-1) := by
    apply Supported.of_dvd
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  change Supported (570570 * v x) (row x i).natAbs
  fin_cases i
  · exact ((hc 7 (by decide)).mul hv).mul (hp.pow 38)
  · exact (((hc 7 (by decide)).mul hv).mul (hm.pow 38)).neg
  · exact ((hc 163208757248 (by decide)).mul (hu.pow 27)).neg
  · exact (hc 163208757248 (by decide)).mul (hu.pow 13)
  · exact (((hc 781684047872 (by decide)).mul (hu.pow 19)).mul hv).neg
  · exact (((hc 149183004672 (by decide)).mul (hu.pow 13)).mul (hv.pow 7)).neg
  · exact (((hc 50763661312 (by decide)).mul (hu.pow 11)).mul (hv.pow 9)).neg
  · exact (((hc 4985716736 (by decide)).mul (hu.pow 9)).mul (hv.pow 11)).neg
  · exact (((hc 287637504 (by decide)).mul (hu.pow 7)).mul (hv.pow 13)).neg
  · exact (((hc 8988672 (by decide)).mul (hu.pow 5)).mul (hv.pow 15)).neg
  · exact (((hc 127680 (by decide)).mul (hu.pow 3)).mul (hv.pow 17)).neg
  · exact (((hc 532 (by decide)).mul hu).mul (hv.pow 19)).neg

theorem radical_bound {k : ℕ} (hk : 1 ≤ k) :
    rad (∏ i, (row (u k) i).natAbs) ≤ 570570 * v (u k) := by
  have hv : 0 < v (u k) := lt_of_lt_of_le (by have := large hk; omega) (le_v (large hk))
  apply Nat.le_of_dvd (by positivity)
  apply rad_dvd
  intro p hp hd
  obtain ⟨i, _, hi⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff
    (fun i => (row (u k) i).natAbs)).mp hd
  exact support hk i p hp hi

-- With y = v x, cancel one factor y and use y^(37/2) ≤ x^37.
theorem power_bound (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : y ≤ x^2) :
    7*x / 570570^(39/2 : ℝ) * (570570*y)^(39/2 : ℝ) < 7*y*(x+1)^38 := by
  have hpow : y^(37/2 : ℝ) ≤ x^37 := by
    calc
      _ ≤ (x^2)^(37/2 : ℝ) := Real.rpow_le_rpow hy.le hxy (by norm_num)
      _ = x ^ ((↑(2 : ℕ) : ℝ) * (37/2 : ℝ)) := (Real.rpow_natCast_mul hx.le 2 _).symm
      _ = x ^ (↑(37 : ℕ) : ℝ) := by norm_num
      _ = x^37 := Real.rpow_natCast x 37
  calc
    _ = 7*x*y^(39/2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 570570) hy.le,
        ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    _ = 7*y*(x*y^(37/2 : ℝ)) := by
      rw [show (39/2 : ℝ) = 1+37/2 by norm_num, Real.rpow_add hy, Real.rpow_one]
      ring
    _ ≤ 7*y*(x*x^37) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow hx.le) (by positivity)
    _ = 7*y*x^38 := by rw [← pow_succ']
    _ < 7*y*(x+1)^38 := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (by linarith) hx.le (by decide)) (by positivity)

theorem ratio {k : ℕ} (hk : 1 ≤ k) :
    7*(u k : ℝ) / 570570^(39/2 : ℝ) <
      ((Finset.univ.sup (fun i => (row (u k) i).natAbs) : ℕ) : ℝ) /
        (rad (∏ i, (row (u k) i).natAbs) : ℝ) ^ (39/2 : ℝ) := by
  have hx := large hk
  have hv := le_v hx
  have hxp : 0 < (u k : ℝ) := by exact_mod_cast (show 0 < u k by omega)
  have hvp : 0 < (v (u k) : ℝ) := by exact_mod_cast (show 0 < v (u k) by omega)
  have hxy : (v (u k) : ℝ) ≤ (u k : ℝ)^2 := by
    exact_mod_cast (show v (u k) ≤ (u k)^2 from Nat.sub_le _ _)
  have hr : (rad (∏ i, (row (u k) i).natAbs) : ℝ) ≤ 570570 * (v (u k) : ℝ) := by
    exact_mod_cast radical_bound hk
  have hp : 0 < (rad (∏ i, (row (u k) i).natAbs) : ℝ) := by exact_mod_cast rad_pos _
  rw [height hx, lt_div_iff₀ (Real.rpow_pos_of_pos hp _)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp.le hr (by norm_num : (0 : ℝ) ≤ 39/2)) (by positivity)) ?_
  unfold A
  push_cast
  exact power_bound _ _ hxp hvp hxy

theorem grows (C : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ max C 0 < 7*(u k : ℝ) / 570570^(39/2 : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0 * 570570^(39/2 : ℝ))
  refine ⟨n+1, Nat.succ_pos _, (lt_div_iff₀ (by positivity)).mpr (hn.trans ?_)⟩
  have h : n < u (n+1) := by
    unfold u
    exact lt_trans (by omega : n < 9*(n+1)+1) Nat.lt_two_pow_self
  exact_mod_cast (show n < 7*u (n+1) by omega)

end Twelve

set_option maxHeartbeats 1600000 in
open Twelve in
theorem not_main : ¬ (type_of% @OMA.S_mo_190954.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 12 (by decide) (1/2) (by norm_num)
  obtain ⟨k, hk, hbig⟩ := grows C
  have hx := large hk
  -- mo-190954 lists sum = 0 before gcd = 1 (the twin lists them in the opposite order).
  have ht := hC (row (u k)) (balance hx) (primitive hk) (nondegenerate hx)
  -- Bridge rad (∏ a).natAbs to rad (∏ |a|): natAbs is multiplicative over products.
  have hnp : (∏ i, row (u k) i).natAbs = ∏ i, (row (u k) i).natAbs :=
    map_prod Int.natAbsHom (row (u k)) Finset.univ
  have ht0 := ht 0
  rw [hnp, show (2 * ((12 : ℕ) : ℝ) - 5) + 1/2 = (39/2 : ℝ) by norm_num] at ht0
  have hp : 0 < (rad (∏ i, (row (u k) i).natAbs) : ℝ) := by exact_mod_cast rad_pos _
  have hc := (le_max_left C 0).trans_lt (hbig.trans (ratio hk))
  -- The max |a i| is attained at index 0, where |a 0| = A (u k).
  have hna : (row (u k) 0).natAbs
      = Finset.univ.sup (fun i => (row (u k) i).natAbs) := by
    rw [height hx, at_zero, Int.natAbs_natCast]
  have key : |(↑(row (u k) 0) : ℝ)|
      = ((Finset.univ.sup (fun i => (row (u k) i).natAbs) : ℕ) : ℝ) := by
    rw [← hna, Nat.cast_natAbs, Int.cast_abs]
  have hlt : C * (rad (∏ i, (row (u k) i).natAbs) : ℝ) ^ (39/2 : ℝ)
      < ((Finset.univ.sup (fun i => (row (u k) i).natAbs) : ℕ) : ℝ) :=
    (lt_div_iff₀ (Real.rpow_pos_of_pos hp _)).mp hc
  have hlt2 : C * (rad (∏ i, (row (u k) i).natAbs) : ℝ) ^ (39/2 : ℝ)
      < |(↑(row (u k) 0) : ℝ)| := by rw [key]; exact hlt
  exact absurd ht0 (not_le.mpr hlt2)

end OMA.P_mo_190954

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_190954.main) := OMA.P_mo_190954.not_main
