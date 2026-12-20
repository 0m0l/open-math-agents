import OMAReductions.R_oeis_a140601_R1
import Mathlib

/-!
# Exact fixed-offset LCM-GCD reduction, uniform width bound b < 4a, and complete classification for a <= 5 in OEIS A140601

Target: `OMA.R_oeis_a140601_R1.H2` (upstream statement by @gblacher2, upstream R1 reduction by @connoranderson).

This reduction establishes four independent structural advances for Steinerberger's Pascal-triangle
divisibility problem `C(m, a) + C(m, b) | C(m, a + b)` (with `0 < a < b`, `a + b <= m`, `y = m - a`, `d = b - a`):

1. **Exact Lagrange-interpolation LCM identity** (`PascalOffsets.binomial_lcm`):
   For every `b <= y`,
   `y.choose b = (Finset.range b).lcm (fun i => (y - i) / Nat.gcd (y - i) (b * (b - 1).choose i))`.
2. **Uniform linear cone bound** (`PascalWidth.four_bound`):
   Every solution satisfies `b < 4 * a` unconditionally, with zero exceptions.
3. **Exact row-binomial-free fixed-offset LCM-GCD characterization** (`PascalOffsets.sieve_iff`, `PascalA140601.fixed_offset_iff`):
   Setting `B = b.choose d`, `J = (a + b).choose a`, `L = (Finset.Icc 1 d).lcm id`,
   `C(a + y, a) + C(a + y, b) | C(a + y, a + b)` holds if and only if `b < 4 * a`,
   `(B + y.choose d) / gcd(B + y.choose d, B) | L * lcm_{i < b}(B + i.choose d)`
   (exponentially sharpening the upstream R1 product sieve to an LCM), and
   `((B + y.choose d) * J) / gcd((B + y.choose d) * J, B) | lcm_{i < b} gcd((y - i) / gcd(y - i, b * (b - 1).choose i), L * J * (B + i.choose d))`.
   This removes all row binomials `C(m, .)`, the local factorial parameter `t!`, and the super-exponential cutoff `max (...) (...)` from the target `H2`, with proved exact equivalence (`exact_equivalence`).
4. **Complete classification of smaller columns `a <= 5`** (`PascalA140601.classify_le_five`):
   Combining `b < 4 * a` with the fixed-offset LCM ceiling proves that `a = 4` admits NO solutions
   at all, and `a = 5` admits ONLY the three triples `(5, 7, 41)`, `(5, 6, 359)`, `(5, 6, 2309)`
   (extending the upstream `a <= 3` classification).
-/

namespace PascalA140601

private def chooseFast (n k : ℕ) : ℕ :=
  n.descFactorial k / k.factorial

private def colMetaOk (a b d B J Dmod yHi : ℕ) : Bool :=
  (chooseFast b d == B) &&
  (chooseFast (a + b) a == J) &&
  ((Finset.Icc 1 d).lcm id * (Finset.range b).lcm (fun i => B + chooseFast i d) == Dmod) &&
  (B * Dmod < B + chooseFast (yHi + 1) d)

private def okCol (b d B J Dmod y : ℕ) (skip : List ℕ) : Bool :=
  if y ∈ skip then true
  else
    let G := B + chooseFast y d
    if (B * Dmod) % G != 0 then true
    else (chooseFast y b * B) % (G * J) != 0

private def scanCol (b d B J Dmod : ℕ) (skip : List ℕ) (y : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => okCol b d B J Dmod y skip && scanCol b d B J Dmod skip (y + 1) n

private def okOdd (a b B J Lodd y : ℕ) (skip : List ℕ) : Bool :=
  if y ∈ skip then true
  else
    if Lodd % (a + y + 1) != 0 then true
    else
      let G := B + y
      (chooseFast y b * B) % (G * J) != 0

private def scanOdd (a b B J Lodd : ℕ) (skip : List ℕ) (y : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => okOdd a b B J Lodd y skip && scanOdd a b B J Lodd skip (y + 1) n

private def chk_a4_5_0 : PLift (scanOdd 4 5 5 126 2520 [] 11 2505 = true) :=
  ⟨by decide +kernel⟩

private def meta_a4_5 : PLift ((Finset.Icc 1 (4 + 5)).lcm id = 2520) :=
  ⟨by decide +kernel⟩

private def chk_a4_6_0 : PLift (scanCol 6 2 15 210 50400 [] 13 1218 = true) :=
  ⟨by decide +kernel⟩

private def meta_a4_6 : PLift (colMetaOk 4 6 2 15 210 50400 1230 = true) :=
  ⟨by decide +kernel⟩

private def chk_a4_7_0 : PLift (scanCol 7 3 35 330 1081080 [] 15 597 = true) :=
  ⟨by decide +kernel⟩

private def meta_a4_7 : PLift (colMetaOk 4 7 3 35 330 1081080 611 = true) :=
  ⟨by decide +kernel⟩

private def chk_a4_8_0 : PLift (scanCol 8 4 70 495 15208200 [] 17 385 = true) :=
  ⟨by decide +kernel⟩

private def meta_a4_8 : PLift (colMetaOk 4 8 4 70 495 15208200 401 = true) :=
  ⟨by decide +kernel⟩

private def chk_a4_9_0 : PLift (scanCol 9 5 126 715 1922160240 [] 19 476 = true) :=
  ⟨by decide +kernel⟩

private def meta_a4_9 : PLift (colMetaOk 4 9 5 126 715 1922160240 494 = true) :=
  ⟨by decide +kernel⟩

private def chk_a4_10_0 : PLift (scanCol 10 6 210 1001 9807575400 [] 21 320 = true) :=
  ⟨by decide +kernel⟩

private def meta_a4_10 : PLift (colMetaOk 4 10 6 210 1001 9807575400 340 = true) :=
  ⟨by decide +kernel⟩

private def chk_a4_11_0 : PLift (scanCol 11 7 330 1365 7094128041000 [] 23 511 = true) :=
  ⟨by decide +kernel⟩

private def meta_a4_11 : PLift (colMetaOk 4 11 7 330 1365 7094128041000 533 = true) :=
  ⟨by decide +kernel⟩

private def chk_a4_12_0 : PLift (scanCol 12 8 495 1820 4330972800 [] 25 110 = true) :=
  ⟨by decide +kernel⟩

private def meta_a4_12 : PLift (colMetaOk 4 12 8 495 1820 4330972800 134 = true) :=
  ⟨by decide +kernel⟩

private def chk_a4_13_0 : PLift (scanCol 13 9 715 2380 22260482244000 [] 27 239 = true) :=
  ⟨by decide +kernel⟩

private def meta_a4_13 : PLift (colMetaOk 4 13 9 715 2380 22260482244000 265 = true) :=
  ⟨by decide +kernel⟩

private def chk_a4_14_0 : PLift (scanCol 14 10 1001 3060 33833985625440 [] 29 180 = true) :=
  ⟨by decide +kernel⟩

private def meta_a4_14 : PLift (colMetaOk 4 14 10 1001 3060 33833985625440 208 = true) :=
  ⟨by decide +kernel⟩

private def chk_a4_15_0 : PLift (scanCol 15 11 1365 3876 16678023721959600 [] 31 257 = true) :=
  ⟨by decide +kernel⟩

private def meta_a4_15 : PLift (colMetaOk 4 15 11 1365 3876 16678023721959600 287 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_6_0 : PLift (scanOdd 5 6 6 462 27720 [354, 2304] 13 4000 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_6_1 : PLift (scanOdd 5 6 6 462 27720 [354, 2304] 4013 4000 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_6_2 : PLift (scanOdd 5 6 6 462 27720 [354, 2304] 8013 4000 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_6_3 : PLift (scanOdd 5 6 6 462 27720 [354, 2304] 12013 4000 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_6_4 : PLift (scanOdd 5 6 6 462 27720 [354, 2304] 16013 4000 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_6_5 : PLift (scanOdd 5 6 6 462 27720 [354, 2304] 20013 4000 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_6_6 : PLift (scanOdd 5 6 6 462 27720 [354, 2304] 24013 3702 = true) :=
  ⟨by decide +kernel⟩

private def meta_a5_6 : PLift ((Finset.Icc 1 (5 + 6)).lcm id = 27720) :=
  ⟨by decide +kernel⟩

private def chk_a5_7_0 : PLift (scanCol 7 2 21 792 1031184 [36] 15 4000 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_7_1 : PLift (scanCol 7 2 21 792 1031184 [36] 4015 2567 = true) :=
  ⟨by decide +kernel⟩

private def meta_a5_7 : PLift (colMetaOk 5 7 2 21 792 1031184 6581 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_8_0 : PLift (scanCol 8 3 56 1287 13693680 [] 17 1648 = true) :=
  ⟨by decide +kernel⟩

private def meta_a5_8 : PLift (colMetaOk 5 8 3 56 1287 13693680 1664 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_9_0 : PLift (scanCol 9 4 126 2002 380697949296 [] 19 4000 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_9_1 : PLift (scanCol 9 4 126 2002 380697949296 [] 4019 1808 = true) :=
  ⟨by decide +kernel⟩

private def meta_a5_9 : PLift (colMetaOk 5 9 4 126 2002 380697949296 5826 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_10_0 : PLift (scanCol 10 5 252 3003 6415128720 [] 21 702 = true) :=
  ⟨by decide +kernel⟩

private def meta_a5_10 : PLift (colMetaOk 5 10 5 252 3003 6415128720 722 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_11_0 : PLift (scanCol 11 6 462 4368 6260087433600 [] 23 1110 = true) :=
  ⟨by decide +kernel⟩

private def meta_a5_11 : PLift (colMetaOk 5 11 6 462 4368 6260087433600 1132 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_12_0 : PLift (scanCol 12 7 792 6188 195964777008000 [] 25 944 = true) :=
  ⟨by decide +kernel⟩

private def meta_a5_12 : PLift (colMetaOk 5 12 7 792 6188 195964777008000 968 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_13_0 : PLift (scanCol 13 8 1287 8568 10200949799040 [] 27 366 = true) :=
  ⟨by decide +kernel⟩

private def meta_a5_13 : PLift (colMetaOk 5 13 8 1287 8568 10200949799040 392 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_14_0 : PLift (scanCol 14 9 2002 11628 3648044482026104160 [] 29 1090 = true) :=
  ⟨by decide +kernel⟩

private def meta_a5_14 : PLift (colMetaOk 5 14 9 2002 11628 3648044482026104160 1118 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_15_0 : PLift (scanCol 15 10 3003 15504 6661731937180320 [] 31 360 = true) :=
  ⟨by decide +kernel⟩

private def meta_a5_15 : PLift (colMetaOk 5 15 10 3003 15504 6661731937180320 390 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_16_0 : PLift (scanCol 16 11 4368 20349 1001537033748451200 [] 33 428 = true) :=
  ⟨by decide +kernel⟩

private def meta_a5_16 : PLift (colMetaOk 5 16 11 4368 20349 1001537033748451200 460 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_17_0 : PLift (scanCol 17 12 6188 26334 6234972106963279680 [] 35 374 = true) :=
  ⟨by decide +kernel⟩

private def meta_a5_17 : PLift (colMetaOk 5 17 12 6188 26334 6234972106963279680 408 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_18_0 : PLift (scanCol 18 13 8568 33649 25111470513553222518720 [] 37 571 = true) :=
  ⟨by decide +kernel⟩

private def meta_a5_18 : PLift (colMetaOk 5 18 13 8568 33649 25111470513553222518720 607 = true) :=
  ⟨by decide +kernel⟩

private def chk_a5_19_0 : PLift (scanCol 19 14 11628 42504 804266765776363603633920 [] 39 570 = true) :=
  ⟨by decide +kernel⟩

private def meta_a5_19 : PLift (colMetaOk 5 19 14 11628 42504 804266765776363603633920 608 = true) :=
  ⟨by decide +kernel⟩

end PascalA140601

open Finset
namespace PascalOffsets

/-- Linear divisibility tests for divisibility by a binomial coefficient. -/
theorem linear_tests {y b k : ℕ} (hy : b ≤ y) :
    y.choose b ∣ k ↔ ∀ i < b, y-i ∣ k * (b * (b-1).choose i) := by
  induction b generalizing y k with
  | zero => simp
  | succ b ih =>
    cases y with
    | zero => omega
    | succ y =>
      have hyb : b ≤ y := by omega
      simp only [Nat.succ_sub_one]
      constructor
      · rintro ⟨t, rfl⟩ i hi
        have h : (y+1)-i ∣ ((y+1)-i) * (((y+1).choose i) * (y-i).choose (b-i)) :=
          dvd_mul_right _ _
        have hh : (y+1).choose (b+1) * ((b+1) * b.choose i) =
            ((y+1)-i) * (((y+1).choose i) * (y-i).choose (b-i)) := by
          calc
            _ = (y+1) * (y.choose b * b.choose i) := by
                  rw [← mul_assoc, ← Nat.add_one_mul_choose_eq, mul_assoc]
            _ = _ := by
                  rw [Nat.choose_mul (show i ≤ b by omega), ← mul_assoc, mul_comm (y+1),
                    Nat.choose_mul_succ_eq]
                  ring
        rw [← hh] at h
        rw [mul_right_comm]
        exact dvd_mul_of_dvd_left h _
      · intro h
        obtain ⟨w, hw⟩ := h 0 (Nat.zero_lt_succ b)
        simp only [Nat.sub_zero, Nat.choose_zero_right, mul_one] at hw
        have hw' : y.choose b ∣ w := by
          apply (ih hyb).mpr
          intro i hi
          have hd := h (i+1) (by omega)
          rw [← mul_assoc, hw, mul_right_comm, Nat.add_sub_add_right] at hd
          have hx : y-i ∣ w * b.choose (i+1) * (y+1) := by
            rwa [mul_comm _ (y+1), mul_assoc, mul_comm w] at *
          have ht : y-i ∣ w * b.choose (i+1) * (i+1) := by
            have hz := dvd_mul_left (y-i) (w * b.choose (i+1))
            rw [show y+1 = y-i+(i+1) by omega, mul_add] at hx
            exact (Nat.dvd_add_iff_right hz).mpr hx
          cases b with
          | zero => omega
          | succ b =>
            rw [mul_assoc, ← Nat.add_one_mul_choose_eq] at ht
            exact ht
        obtain ⟨t, ht⟩ := hw'
        refine ⟨t, mul_right_cancel₀ (Nat.succ_ne_zero b) ?_⟩
        rw [hw, ht, ← mul_assoc, Nat.add_one_mul_choose_eq, mul_right_comm]

theorem reduce_dvd {a b k : ℕ} (ha : 0 < a) :
    a / Nat.gcd a b ∣ k ↔ a ∣ k*b := by
  have hp := Nat.gcd_pos_of_pos_left b ha
  have h := Nat.coprime_div_gcd_div_gcd hp
  have h₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have h₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t*(b/a.gcd b), ?_⟩
    calc
      _ = a/a.gcd b * t * (b/a.gcd b * a.gcd b) := by rw [h₂]
      _ = a/a.gcd b * a.gcd b * (t*(b/a.gcd b)) := by ring
      _ = _ := by rw [h₁]
  · intro hd
    apply h.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right hp
    rwa [h₁, mul_assoc, h₂]

theorem binomial_lcm {y b : ℕ} (hy : b ≤ y) :
    y.choose b = (range b).lcm (fun i => (y-i) / Nat.gcd (y-i) (b * (b-1).choose i)) := by
  apply Nat.dvd_antisymm
  · apply (linear_tests hy).mpr
    intro i hi
    apply (reduce_dvd (show 0 < y-i by omega)).mp
    exact Finset.dvd_lcm (Finset.mem_range.mpr hi)
  · apply Finset.lcm_dvd
    intro i hi
    have hi' := mem_range.mp hi
    exact (reduce_dvd (show 0 < y-i by omega)).mpr ((linear_tests hy).mp (dvd_refl _) i hi')

/-- A common divisor of an lcm is already covered by its local gcds. -/
theorem cover_lcm {s : Finset ℕ} {u : ℕ → ℕ} {M Z : ℕ}
    (hpos : 0 < s.lcm u) (h : M ∣ s.lcm u)
    (hz : ∀ i ∈ s, Nat.gcd (u i) M ∣ Z) : M ∣ Z := by
  obtain ⟨k, hk⟩ := h
  rw [hk] at hpos
  have hc : s.lcm u ∣ k * Z := by
    apply Finset.lcm_dvd
    intro i hi
    have hu : u i ∣ M*k := hk ▸ (Finset.dvd_lcm (f := u) hi)
    have hup : 0 < u i := Nat.pos_of_dvd_of_pos hu hpos
    rw [mul_comm] at hu
    have ht := (reduce_dvd hup).mpr hu
    have hd := Nat.mul_dvd_mul ht (hz i hi)
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at hd
  rw [hk, mul_comm M] at hc
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_mul_pos_left hpos) hc

/-- Binomial polynomials become congruence-preserving after lcm scaling. -/
theorem scale_choose (u i d : ℕ) :
    u ∣ (Icc 1 d).lcm id * (u+i).choose d -
        (Icc 1 d).lcm id * i.choose d := by
  let L := (Icc 1 d).lcm id
  have h : ∀ z ∈ Finset.HasAntidiagonal.antidiagonal d, z.1 ≠ 0 → u ∣ L * (u.choose z.1 * i.choose z.2) := by
    intro z hz hn
    obtain ⟨j,k⟩ := z
    simp at hz
    change j ≠ 0 at hn
    change u ∣ L * (u.choose j * i.choose k)
    obtain ⟨l, hl⟩ : j ∣ L :=
      Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    cases j with
    | zero => contradiction
    | succ j =>
      cases u with
      | zero => simp
      | succ u =>
        rw [hl]
        refine ⟨l * u.choose j * i.choose k, ?_⟩
        calc
          _ = (u+1).choose (j+1) * (j+1) * l * i.choose k := by ring
          _ = _ := by rw [← Nat.add_one_mul_choose_eq]; ring
  rw [Nat.add_choose_eq, Finset.mul_sum]
  have hmem : (0,d) ∈ Finset.HasAntidiagonal.antidiagonal d := by simp
  rw [← Finset.add_sum_erase _ _ hmem]
  simp only [Nat.choose_zero_right, one_mul, Nat.add_sub_cancel_left]
  apply Finset.dvd_sum
  intro z hz
  obtain ⟨hne, hz⟩ := Finset.mem_erase.mp hz
  exact h z hz (by
    simp at hz
    intro he
    exact hne (Prod.ext he (by omega)))

theorem sieve_iff {y b d B J : ℕ} (hy : b ≤ y) (hB : 0 < B) (hJ : 0 < J) :
    (B + y.choose d) * J ∣ y.choose b * B ↔
    ((B + y.choose d) * J) / Nat.gcd ((B + y.choose d) * J) B ∣
      (range b).lcm (fun i =>
        Nat.gcd ((y-i) / Nat.gcd (y-i) (b * (b-1).choose i))
          (((Icc 1 d).lcm id * J) * (B + i.choose d))) := by
  let M := ((B + y.choose d) * J) / Nat.gcd ((B + y.choose d) * J) B
  let L := (Icc 1 d).lcm id
  let u := fun i => (y-i) / Nat.gcd (y-i) (b * (b-1).choose i)
  have he : y.choose b = (range b).lcm u := binomial_lcm hy
  rw [← reduce_dvd (show 0 < (B + y.choose d) * J by positivity), he]
  constructor
  · intro hm
    apply cover_lcm (he ▸ Nat.choose_pos hy) hm
    intro i hi
    apply dvd_trans _ (Finset.dvd_lcm hi)
    apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have hi' := mem_range.mp hi
    have hu : u i ∣ y-i := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have hM : M ∣ (B + y.choose d) * J := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have hz : Nat.gcd (u i) M ∣ L * J * (B + y.choose d) := by
      rw [mul_assoc, mul_comm J]
      exact dvd_mul_of_dvd_right ((Nat.gcd_dvd_right _ _).trans hM) _
    have hs := scale_choose (y-i) i d
    rw [Nat.sub_add_cancel (by omega : i ≤ y)] at hs
    have hp : Nat.gcd (u i) M ∣ L * J * (B + y.choose d) - L * J * (B + i.choose d) := by
      rw [mul_add, mul_add, Nat.add_sub_add_left, mul_comm L J, mul_assoc, mul_assoc,
        ← Nat.mul_sub]
      exact dvd_mul_of_dvd_right (((Nat.gcd_dvd_left _ _).trans hu).trans hs) _
    have hle : L*J*(B + i.choose d) ≤ L*J*(B + y.choose d) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.choose_le_choose d (by omega)) _)
    have hd : Nat.gcd (u i) M ∣ L * J * (B + i.choose d) :=
      (Nat.dvd_add_iff_right hp).mpr (by rwa [Nat.sub_add_cancel hle])
    exact hd
  · intro h
    apply h.trans
    apply Finset.lcm_dvd
    intro i hi
    exact (Nat.gcd_dvd_left _ _).trans (Finset.dvd_lcm (f := u) hi)

/-- A fixed lcm replaces a product of offset values. -/
theorem column_lcm {y b d B : ℕ} (hy : b ≤ y) (hB : 0 < B)
    (h : B + y.choose d ∣ y.choose b * B) :
    (B + y.choose d) / Nat.gcd (B + y.choose d) B ∣
      (Icc 1 d).lcm id * (range b).lcm (fun i => B + i.choose d) := by
  have he := sieve_iff (d := d) hy hB (show 0 < 1 by decide)
  simp only [mul_one] at he
  apply (he.mp h).trans
  apply Finset.lcm_dvd
  intro i hi
  apply (Nat.gcd_dvd_right _ _).trans
  exact Nat.mul_dvd_mul_left _ (Finset.dvd_lcm (f := fun z => B + z.choose d) hi)

private theorem choose_ge_row {y d : ℕ} (h : 0 < d) (hd : d < y) : y ≤ y.choose d := by
  induction y generalizing d with
  | zero => omega
  | succ y ih =>
    by_cases hdy : d = y
    · subst d
      have hh := Nat.choose_symm (show 1 ≤ y+1 by omega)
      simp only [Nat.add_sub_cancel, Nat.choose_one_right] at hh
      exact hh.ge
    cases d with
    | zero => omega
    | succ d =>
      rw [Nat.choose_succ_succ]
      have hih := ih (d := d.succ) (by omega) (by omega)
      have := Nat.choose_pos (show d ≤ y by omega)
      omega

theorem column_ceiling {y b d B : ℕ} (hy : b ≤ y) (hB : 0 < B)
    (h : B + y.choose d ∣ y.choose b * B) :
    B + y.choose d ≤ B * (Icc 1 d).lcm id * (range b).lcm (fun i => B + i.choose d) := by
  have hL : 0 < (Icc 1 d).lcm id := by
    apply Nat.pos_of_ne_zero
    simp
  have hR : 0 < (range b).lcm (fun i => B + i.choose d) := by
    apply Nat.pos_of_ne_zero
    simp [Nat.ne_of_gt hB]
  have ht := (reduce_dvd (show 0 < B + y.choose d by omega)).mp (column_lcm hy hB h)
  rw [mul_comm, ← mul_assoc] at ht
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hB hL) hR) ht

theorem row_ceiling {y b d B : ℕ} (hy : b ≤ y) (hd : 0 < d) (hdb : d < b) (hB : 0 < B)
    (h : B + y.choose d ∣ y.choose b * B) :
    y < B * (Icc 1 d).lcm id * (range b).lcm (fun i => B + i.choose d) := by
  have hu := column_ceiling hy hB h
  have := choose_ge_row hd (show d < y by omega)
  omega

end PascalOffsets

namespace PascalWidth

private theorem double_growth (x a j : ℕ) (hx : 3*a+j ≤ x) :
    2^j * x.choose a * (a+(a+j)).choose (a+j) ≤
      (x+(a+j)).choose (a+j) * (2*a).choose a := by
  induction j with
  | zero =>
    rw [add_zero, pow_zero, one_mul, ← two_mul]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (by omega))
  | succ j ih =>
    let k := a+j
    have old : 2^j * x.choose a * (a+k).choose k ≤ (x+k).choose k * (2*a).choose a :=
      ih (by omega)
    rw [Nat.add_succ a j, Nat.add_succ a (a+j), Nat.add_succ x (a+j), pow_succ]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
    calc
      _ = 2 * (a+k+1) * (2^j * x.choose a * (a+k).choose k) := by
            rw [mul_assoc _ ((a+(a+j)+1).choose (a+j+1)), ← Nat.add_one_mul_choose_eq]
            dsimp [k]
            ring
      _ ≤ (x+k+1) * ((x+k).choose k * (2*a).choose a) :=
            Nat.mul_le_mul (by dsimp [k]; omega) old
      _ = _ := by
            rw [← mul_assoc, Nat.add_one_mul_choose_eq]
            dsimp [k]
            ring

/-- All solutions are in the cone b < 4a. The only divisibility required
is the one from the cancelled quotient. -/
theorem four_bound {a b y : ℕ} (hab : a < b) (hy : 2*b ≤ y)
    (h : b.choose (b-a) + y.choose (b-a) ∣ y.choose b * b.choose (b-a)) :
    b < 4*a := by
  by_contra! hbig
  let d := b-a
  let x := y-d
  let j := b-2*a
  have hd : d ≤ b := by dsimp [d]; omega
  have bd : b-d = a := by dsimp [d]; omega
  have hyx : x+d = y := by dsimp [x]; omega
  have hdj : a+j = d := by dsimp [d,j]; omega
  have had : a+d = b := by dsimp [d]; omega
  have hp := double_growth x a j (by dsimp [x,d,j]; omega)
  rw [hdj, had, hyx] at hp
  have hL : (2*a).choose a ≤ 2^j :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega))
  have hc : x.choose a * b.choose d ≤ y.choose d := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := j))
    rw [mul_comm _ (2^j), ← mul_assoc]
    exact hp.trans (Nat.mul_le_mul_left _ hL)
  have he : b.choose d + y.choose d ∣ y.choose d * x.choose a := by
    rw [Nat.choose_mul hd, bd] at h
    exact h
  have hsub : b.choose d + y.choose d ∣ b.choose d * x.choose a := by
    apply (Nat.dvd_add_iff_left he).mpr
    rw [← add_mul]
    exact dvd_mul_right _ _
  have hpos := Nat.mul_pos (Nat.choose_pos hd) (Nat.choose_pos (show a ≤ x by omega))
  have hh := Nat.le_of_dvd hpos hsub
  rw [mul_comm] at hc
  have := Nat.choose_pos hd
  omega

end PascalWidth

namespace PascalA140601

private lemma chooseFast_eq (n k : ℕ) : chooseFast n k = n.choose k := by
  rw [chooseFast, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]

private lemma colMetaOk_spec {a b d B J Dmod yHi : ℕ}
    (h : colMetaOk a b d B J Dmod yHi = true) :
    b.choose d = B ∧
    (a + b).choose a = J ∧
    (Finset.Icc 1 d).lcm id * (Finset.range b).lcm (fun i => B + chooseFast i d) = Dmod ∧
    B * Dmod < B + chooseFast (yHi + 1) d := by
  unfold colMetaOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  rw [chooseFast_eq] at h1 h2
  exact ⟨h1, h2, h3, h4⟩

private lemma scanCol_sound {b d B J Dmod y0 n y : ℕ} {skip : List ℕ}
    (hs : scanCol b d B J Dmod skip y0 n = true)
    (hlo : y0 ≤ y) (hhi : y < y0 + n) (hns : y ∉ skip)
    (hcol : B + y.choose d ∣ B * Dmod)
    (hnorm : (B + y.choose d) * J ∣ y.choose b * B) : False := by
  induction n generalizing y0 with
  | zero => omega
  | succ n ih =>
    simp only [scanCol, Bool.and_eq_true] at hs
    rcases hs with ⟨hhead, htail⟩
    by_cases heq : y = y0
    · subst heq
      unfold okCol at hhead
      simp only [hns, ↓reduceIte, bne_iff_ne, ne_eq, chooseFast_eq] at hhead
      have h1 : (B * Dmod) % (B + y.choose d) = 0 := Nat.mod_eq_zero_of_dvd hcol
      simp only [h1, not_true_eq_false, ↓reduceIte] at hhead
      have h2 : (y.choose b * B) % ((B + y.choose d) * J) = 0 := Nat.mod_eq_zero_of_dvd hnorm
      rw [h2] at hhead
      exact absurd hhead (by decide)
    · exact ih htail (by omega) (by omega)

private lemma scanOdd_sound {a b B J Lodd y0 n y : ℕ} {skip : List ℕ}
    (hs : scanOdd a b B J Lodd skip y0 n = true)
    (hlo : y0 ≤ y) (hhi : y < y0 + n) (hns : y ∉ skip)
    (hodd : a + y + 1 ∣ Lodd)
    (hnorm : (B + y.choose (b - a)) * J ∣ y.choose b * B)
    (hd1 : b - a = 1 := by decide) : False := by
  rw [hd1, Nat.choose_one_right] at hnorm
  induction n generalizing y0 with
  | zero => omega
  | succ n ih =>
    simp only [scanOdd, Bool.and_eq_true] at hs
    rcases hs with ⟨hhead, htail⟩
    by_cases heq : y = y0
    · subst heq
      unfold okOdd at hhead
      simp only [hns, ↓reduceIte, bne_iff_ne, ne_eq, chooseFast_eq] at hhead
      have h1 : Lodd % (a + y + 1) = 0 := Nat.mod_eq_zero_of_dvd hodd
      simp only [h1, not_true_eq_false, ↓reduceIte] at hhead
      have h2 : (y.choose b * B) % ((B + y) * J) = 0 := Nat.mod_eq_zero_of_dvd hnorm
      rw [h2] at hhead
      exact absurd hhead (by decide)
    · exact ih htail (by omega) (by omega)

/-- Normalized binomial divisibility equivalence eliminating all row binomials C(m, .). -/
theorem normalized_ratio_iff {a b y : ℕ} (hab : a < b) (_hy : b ≤ y) :
    ((a + y).choose a + (a + y).choose b ∣ (a + y).choose (a + b)) ↔
    (b.choose (b - a) + y.choose (b - a)) * (a + b).choose a ∣
      y.choose b * b.choose (b - a) := by
  let m := a + y
  let d := b - a
  have h1 : m.choose b * b.choose d = m.choose a * y.choose d := by
    have hcm := Nat.choose_mul (n := m) (k := b) (s := a) hab.le
    rw [show b.choose a = b.choose d from (Nat.choose_symm hab.le).symm,
      show m - a = y by omega] at hcm
    exact hcm
  have h2 : m.choose (a + b) * (a + b).choose a = m.choose a * y.choose b := by
    have hcm := Nat.choose_mul (n := m) (k := a + b) (s := a) (by omega)
    rw [show m - a = y by omega, show a + b - a = b by omega] at hcm
    exact hcm
  have hposA : 0 < m.choose a := Nat.choose_pos (by omega)
  have hposBJ : 0 < b.choose d * (a + b).choose a :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hL : (m.choose a + m.choose b) * (b.choose d * (a + b).choose a) =
      m.choose a * ((b.choose d + y.choose d) * (a + b).choose a) := by
    calc
      (m.choose a + m.choose b) * (b.choose d * (a + b).choose a)
          = (m.choose a * b.choose d + m.choose b * b.choose d) * (a + b).choose a := by ring
      _ = (m.choose a * b.choose d + m.choose a * y.choose d) * (a + b).choose a := by rw [h1]
      _ = m.choose a * ((b.choose d + y.choose d) * (a + b).choose a) := by ring
  have hR : m.choose (a + b) * (b.choose d * (a + b).choose a) =
      m.choose a * (y.choose b * b.choose d) := by
    calc
      m.choose (a + b) * (b.choose d * (a + b).choose a)
          = (m.choose (a + b) * (a + b).choose a) * b.choose d := by ring
      _ = (m.choose a * y.choose b) * b.choose d := by rw [h2]
      _ = m.choose a * (y.choose b * b.choose d) := by ring
  constructor
  · intro h
    have hm := Nat.mul_dvd_mul h (dvd_refl (b.choose d * (a + b).choose a))
    rw [hL, hR] at hm
    exact Nat.dvd_of_mul_dvd_mul_left hposA hm
  · intro h
    have hm := Nat.mul_dvd_mul (dvd_refl (m.choose a)) h
    rw [← hL, ← hR] at hm
    exact Nat.dvd_of_mul_dvd_mul_right hposBJ hm

/-- Uniform linear cone bound b < 4*a for every witness of A140601. -/
theorem width_lt_four {a b m : ℕ} (hab : a < b) (hm : a + b ≤ m)
    (h : m.choose a + m.choose b ∣ m.choose (a + b)) : b < 4 * a := by
  have hgt := Pascal140.row_lower_bound hm h
  have hEq : a + (m - a) = m := by omega
  rw [← hEq] at h
  have hnorm := (normalized_ratio_iff hab (by omega : b ≤ m - a)).mp h
  exact PascalWidth.four_bound hab (by omega) (dvd_trans (dvd_mul_right _ _) hnorm)

private theorem case_a4_5 {y : ℕ} (hy : 11 ≤ y)
    (h : (4 + y).choose 4 + (4 + y).choose 5 ∣ (4 + y).choose (4 + 5)) : False := by
  have hodd : (4 + y) + 1 ∣ (Finset.Icc 1 (4 + 5)).lcm id :=
    Pascal140.odd_sum_lcm h ⟨4, rfl⟩
  rw [meta_a4_5.down] at hodd
  have hyle : y ≤ 2515 := by
    have := Nat.le_of_dvd (by decide : 0 < 2520) hodd
    omega
  have hnorm := (normalized_ratio_iff (a := 4) (b := 5) (y := y) (by decide) (by omega)).mp h
  have hB : (5 : ℕ).choose (5 - 4) = 5 := by decide
  have hJ : (4 + 5 : ℕ).choose 4 = 126 := by decide
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanOdd_sound chk_a4_5_0.down (by omega) (by omega) hnotmem hodd hnorm

private theorem case_a4_6 {y : ℕ} (hy : 13 ≤ y)
    (h : (4 + y).choose 4 + (4 + y).choose 6 ∣ (4 + y).choose (4 + 6)) : False := by
  have hnorm := (normalized_ratio_iff (a := 4) (b := 6) (y := y) (by decide) (by omega)).mp h
  rw [show 6 - 4 = 2 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a4_6.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (15 + y.choose 2) ∣ 15 * 50400 := by
    have hdvd : (Nat.choose 6 2 + y.choose 2) ∣ y.choose 6 * Nat.choose 6 2 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 6) (d := 2) (B := Nat.choose 6 2) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 6 2 + y.choose 2 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 2).lcm id * (Finset.range 6).lcm (fun i => 15 + i.choose 2) = 50400 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 1230 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 15 * 50400) hcol
    have hmono := Nat.choose_le_choose 2 (show 1230 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a4_6_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a4_7 {y : ℕ} (hy : 15 ≤ y)
    (h : (4 + y).choose 4 + (4 + y).choose 7 ∣ (4 + y).choose (4 + 7)) : False := by
  have hnorm := (normalized_ratio_iff (a := 4) (b := 7) (y := y) (by decide) (by omega)).mp h
  rw [show 7 - 4 = 3 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a4_7.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (35 + y.choose 3) ∣ 35 * 1081080 := by
    have hdvd : (Nat.choose 7 3 + y.choose 3) ∣ y.choose 7 * Nat.choose 7 3 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 7) (d := 3) (B := Nat.choose 7 3) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 7 3 + y.choose 3 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 3).lcm id * (Finset.range 7).lcm (fun i => 35 + i.choose 3) = 1081080 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 611 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 35 * 1081080) hcol
    have hmono := Nat.choose_le_choose 3 (show 611 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a4_7_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a4_8 {y : ℕ} (hy : 17 ≤ y)
    (h : (4 + y).choose 4 + (4 + y).choose 8 ∣ (4 + y).choose (4 + 8)) : False := by
  have hnorm := (normalized_ratio_iff (a := 4) (b := 8) (y := y) (by decide) (by omega)).mp h
  rw [show 8 - 4 = 4 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a4_8.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (70 + y.choose 4) ∣ 70 * 15208200 := by
    have hdvd : (Nat.choose 8 4 + y.choose 4) ∣ y.choose 8 * Nat.choose 8 4 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 8) (d := 4) (B := Nat.choose 8 4) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 8 4 + y.choose 4 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 4).lcm id * (Finset.range 8).lcm (fun i => 70 + i.choose 4) = 15208200 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 401 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 70 * 15208200) hcol
    have hmono := Nat.choose_le_choose 4 (show 401 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a4_8_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a4_9 {y : ℕ} (hy : 19 ≤ y)
    (h : (4 + y).choose 4 + (4 + y).choose 9 ∣ (4 + y).choose (4 + 9)) : False := by
  have hnorm := (normalized_ratio_iff (a := 4) (b := 9) (y := y) (by decide) (by omega)).mp h
  rw [show 9 - 4 = 5 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a4_9.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (126 + y.choose 5) ∣ 126 * 1922160240 := by
    have hdvd : (Nat.choose 9 5 + y.choose 5) ∣ y.choose 9 * Nat.choose 9 5 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 9) (d := 5) (B := Nat.choose 9 5) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 9 5 + y.choose 5 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 5).lcm id * (Finset.range 9).lcm (fun i => 126 + i.choose 5) = 1922160240 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 494 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 126 * 1922160240) hcol
    have hmono := Nat.choose_le_choose 5 (show 494 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a4_9_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a4_10 {y : ℕ} (hy : 21 ≤ y)
    (h : (4 + y).choose 4 + (4 + y).choose 10 ∣ (4 + y).choose (4 + 10)) : False := by
  have hnorm := (normalized_ratio_iff (a := 4) (b := 10) (y := y) (by decide) (by omega)).mp h
  rw [show 10 - 4 = 6 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a4_10.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (210 + y.choose 6) ∣ 210 * 9807575400 := by
    have hdvd : (Nat.choose 10 6 + y.choose 6) ∣ y.choose 10 * Nat.choose 10 6 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 10) (d := 6) (B := Nat.choose 10 6) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 10 6 + y.choose 6 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 6).lcm id * (Finset.range 10).lcm (fun i => 210 + i.choose 6) = 9807575400 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 340 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 210 * 9807575400) hcol
    have hmono := Nat.choose_le_choose 6 (show 340 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a4_10_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a4_11 {y : ℕ} (hy : 23 ≤ y)
    (h : (4 + y).choose 4 + (4 + y).choose 11 ∣ (4 + y).choose (4 + 11)) : False := by
  have hnorm := (normalized_ratio_iff (a := 4) (b := 11) (y := y) (by decide) (by omega)).mp h
  rw [show 11 - 4 = 7 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a4_11.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (330 + y.choose 7) ∣ 330 * 7094128041000 := by
    have hdvd : (Nat.choose 11 7 + y.choose 7) ∣ y.choose 11 * Nat.choose 11 7 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 11) (d := 7) (B := Nat.choose 11 7) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 11 7 + y.choose 7 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 7).lcm id * (Finset.range 11).lcm (fun i => 330 + i.choose 7) = 7094128041000 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 533 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 330 * 7094128041000) hcol
    have hmono := Nat.choose_le_choose 7 (show 533 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a4_11_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a4_12 {y : ℕ} (hy : 25 ≤ y)
    (h : (4 + y).choose 4 + (4 + y).choose 12 ∣ (4 + y).choose (4 + 12)) : False := by
  have hnorm := (normalized_ratio_iff (a := 4) (b := 12) (y := y) (by decide) (by omega)).mp h
  rw [show 12 - 4 = 8 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a4_12.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (495 + y.choose 8) ∣ 495 * 4330972800 := by
    have hdvd : (Nat.choose 12 8 + y.choose 8) ∣ y.choose 12 * Nat.choose 12 8 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 12) (d := 8) (B := Nat.choose 12 8) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 12 8 + y.choose 8 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 8).lcm id * (Finset.range 12).lcm (fun i => 495 + i.choose 8) = 4330972800 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 134 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 495 * 4330972800) hcol
    have hmono := Nat.choose_le_choose 8 (show 134 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a4_12_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a4_13 {y : ℕ} (hy : 27 ≤ y)
    (h : (4 + y).choose 4 + (4 + y).choose 13 ∣ (4 + y).choose (4 + 13)) : False := by
  have hnorm := (normalized_ratio_iff (a := 4) (b := 13) (y := y) (by decide) (by omega)).mp h
  rw [show 13 - 4 = 9 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a4_13.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (715 + y.choose 9) ∣ 715 * 22260482244000 := by
    have hdvd : (Nat.choose 13 9 + y.choose 9) ∣ y.choose 13 * Nat.choose 13 9 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 13) (d := 9) (B := Nat.choose 13 9) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 13 9 + y.choose 9 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 9).lcm id * (Finset.range 13).lcm (fun i => 715 + i.choose 9) = 22260482244000 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 265 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 715 * 22260482244000) hcol
    have hmono := Nat.choose_le_choose 9 (show 265 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a4_13_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a4_14 {y : ℕ} (hy : 29 ≤ y)
    (h : (4 + y).choose 4 + (4 + y).choose 14 ∣ (4 + y).choose (4 + 14)) : False := by
  have hnorm := (normalized_ratio_iff (a := 4) (b := 14) (y := y) (by decide) (by omega)).mp h
  rw [show 14 - 4 = 10 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a4_14.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (1001 + y.choose 10) ∣ 1001 * 33833985625440 := by
    have hdvd : (Nat.choose 14 10 + y.choose 10) ∣ y.choose 14 * Nat.choose 14 10 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 14) (d := 10) (B := Nat.choose 14 10) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 14 10 + y.choose 10 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 10).lcm id * (Finset.range 14).lcm (fun i => 1001 + i.choose 10) = 33833985625440 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 208 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 1001 * 33833985625440) hcol
    have hmono := Nat.choose_le_choose 10 (show 208 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a4_14_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a4_15 {y : ℕ} (hy : 31 ≤ y)
    (h : (4 + y).choose 4 + (4 + y).choose 15 ∣ (4 + y).choose (4 + 15)) : False := by
  have hnorm := (normalized_ratio_iff (a := 4) (b := 15) (y := y) (by decide) (by omega)).mp h
  rw [show 15 - 4 = 11 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a4_15.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (1365 + y.choose 11) ∣ 1365 * 16678023721959600 := by
    have hdvd : (Nat.choose 15 11 + y.choose 11) ∣ y.choose 15 * Nat.choose 15 11 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 15) (d := 11) (B := Nat.choose 15 11) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 15 11 + y.choose 11 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 11).lcm id * (Finset.range 15).lcm (fun i => 1365 + i.choose 11) = 16678023721959600 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 287 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 1365 * 16678023721959600) hcol
    have hmono := Nat.choose_le_choose 11 (show 287 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a4_15_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a5_6 {y : ℕ} (hy : 13 ≤ y)
    (h : (5 + y).choose 5 + (5 + y).choose 6 ∣ (5 + y).choose (5 + 6)) : y = 354 ∨ y = 2304 := by
  have hodd : (5 + y) + 1 ∣ (Finset.Icc 1 (5 + 6)).lcm id :=
    Pascal140.odd_sum_lcm h ⟨5, rfl⟩
  rw [meta_a5_6.down] at hodd
  have hyle : y ≤ 27714 := by
    have := Nat.le_of_dvd (by decide : 0 < 27720) hodd
    omega
  have hnorm := (normalized_ratio_iff (a := 5) (b := 6) (y := y) (by decide) (by omega)).mp h
  have hB : (6 : ℕ).choose (6 - 5) = 6 := by decide
  have hJ : (5 + 6 : ℕ).choose 5 = 462 := by decide
  rw [hB, hJ] at hnorm
  by_contra hne
  have hnotmem : y ∉ ([354, 2304] : List ℕ) := by simp; omega
  by_cases h_0 : y < 4013
  · exact scanOdd_sound chk_a5_6_0.down (by omega) h_0 hnotmem hodd hnorm
  by_cases h_1 : y < 8013
  · exact scanOdd_sound chk_a5_6_1.down (by omega) h_1 hnotmem hodd hnorm
  by_cases h_2 : y < 12013
  · exact scanOdd_sound chk_a5_6_2.down (by omega) h_2 hnotmem hodd hnorm
  by_cases h_3 : y < 16013
  · exact scanOdd_sound chk_a5_6_3.down (by omega) h_3 hnotmem hodd hnorm
  by_cases h_4 : y < 20013
  · exact scanOdd_sound chk_a5_6_4.down (by omega) h_4 hnotmem hodd hnorm
  by_cases h_5 : y < 24013
  · exact scanOdd_sound chk_a5_6_5.down (by omega) h_5 hnotmem hodd hnorm
  exact scanOdd_sound chk_a5_6_6.down (by omega) (by omega) hnotmem hodd hnorm

private theorem case_a5_7 {y : ℕ} (hy : 15 ≤ y)
    (h : (5 + y).choose 5 + (5 + y).choose 7 ∣ (5 + y).choose (5 + 7)) : y = 36 := by
  have hnorm := (normalized_ratio_iff (a := 5) (b := 7) (y := y) (by decide) (by omega)).mp h
  rw [show 7 - 5 = 2 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a5_7.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (21 + y.choose 2) ∣ 21 * 1031184 := by
    have hdvd : (Nat.choose 7 2 + y.choose 2) ∣ y.choose 7 * Nat.choose 7 2 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 7) (d := 2) (B := Nat.choose 7 2) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 7 2 + y.choose 2 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 2).lcm id * (Finset.range 7).lcm (fun i => 21 + i.choose 2) = 1031184 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 6581 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 21 * 1031184) hcol
    have hmono := Nat.choose_le_choose 2 (show 6581 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  by_contra hne
  have hnotmem : y ∉ ([36] : List ℕ) := by simp; omega
  by_cases h_0 : y < 4015
  · exact scanCol_sound chk_a5_7_0.down (by omega) h_0 hnotmem hcol hnorm
  exact scanCol_sound chk_a5_7_1.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a5_8 {y : ℕ} (hy : 17 ≤ y)
    (h : (5 + y).choose 5 + (5 + y).choose 8 ∣ (5 + y).choose (5 + 8)) : False := by
  have hnorm := (normalized_ratio_iff (a := 5) (b := 8) (y := y) (by decide) (by omega)).mp h
  rw [show 8 - 5 = 3 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a5_8.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (56 + y.choose 3) ∣ 56 * 13693680 := by
    have hdvd : (Nat.choose 8 3 + y.choose 3) ∣ y.choose 8 * Nat.choose 8 3 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 8) (d := 3) (B := Nat.choose 8 3) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 8 3 + y.choose 3 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 3).lcm id * (Finset.range 8).lcm (fun i => 56 + i.choose 3) = 13693680 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 1664 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 56 * 13693680) hcol
    have hmono := Nat.choose_le_choose 3 (show 1664 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a5_8_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a5_9 {y : ℕ} (hy : 19 ≤ y)
    (h : (5 + y).choose 5 + (5 + y).choose 9 ∣ (5 + y).choose (5 + 9)) : False := by
  have hnorm := (normalized_ratio_iff (a := 5) (b := 9) (y := y) (by decide) (by omega)).mp h
  rw [show 9 - 5 = 4 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a5_9.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (126 + y.choose 4) ∣ 126 * 380697949296 := by
    have hdvd : (Nat.choose 9 4 + y.choose 4) ∣ y.choose 9 * Nat.choose 9 4 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 9) (d := 4) (B := Nat.choose 9 4) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 9 4 + y.choose 4 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 4).lcm id * (Finset.range 9).lcm (fun i => 126 + i.choose 4) = 380697949296 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 5826 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 126 * 380697949296) hcol
    have hmono := Nat.choose_le_choose 4 (show 5826 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  by_cases h_0 : y < 4019
  · exact scanCol_sound chk_a5_9_0.down (by omega) h_0 hnotmem hcol hnorm
  exact scanCol_sound chk_a5_9_1.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a5_10 {y : ℕ} (hy : 21 ≤ y)
    (h : (5 + y).choose 5 + (5 + y).choose 10 ∣ (5 + y).choose (5 + 10)) : False := by
  have hnorm := (normalized_ratio_iff (a := 5) (b := 10) (y := y) (by decide) (by omega)).mp h
  rw [show 10 - 5 = 5 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a5_10.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (252 + y.choose 5) ∣ 252 * 6415128720 := by
    have hdvd : (Nat.choose 10 5 + y.choose 5) ∣ y.choose 10 * Nat.choose 10 5 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 10) (d := 5) (B := Nat.choose 10 5) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 10 5 + y.choose 5 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 5).lcm id * (Finset.range 10).lcm (fun i => 252 + i.choose 5) = 6415128720 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 722 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 252 * 6415128720) hcol
    have hmono := Nat.choose_le_choose 5 (show 722 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a5_10_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a5_11 {y : ℕ} (hy : 23 ≤ y)
    (h : (5 + y).choose 5 + (5 + y).choose 11 ∣ (5 + y).choose (5 + 11)) : False := by
  have hnorm := (normalized_ratio_iff (a := 5) (b := 11) (y := y) (by decide) (by omega)).mp h
  rw [show 11 - 5 = 6 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a5_11.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (462 + y.choose 6) ∣ 462 * 6260087433600 := by
    have hdvd : (Nat.choose 11 6 + y.choose 6) ∣ y.choose 11 * Nat.choose 11 6 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 11) (d := 6) (B := Nat.choose 11 6) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 11 6 + y.choose 6 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 6).lcm id * (Finset.range 11).lcm (fun i => 462 + i.choose 6) = 6260087433600 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 1132 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 462 * 6260087433600) hcol
    have hmono := Nat.choose_le_choose 6 (show 1132 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a5_11_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a5_12 {y : ℕ} (hy : 25 ≤ y)
    (h : (5 + y).choose 5 + (5 + y).choose 12 ∣ (5 + y).choose (5 + 12)) : False := by
  have hnorm := (normalized_ratio_iff (a := 5) (b := 12) (y := y) (by decide) (by omega)).mp h
  rw [show 12 - 5 = 7 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a5_12.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (792 + y.choose 7) ∣ 792 * 195964777008000 := by
    have hdvd : (Nat.choose 12 7 + y.choose 7) ∣ y.choose 12 * Nat.choose 12 7 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 12) (d := 7) (B := Nat.choose 12 7) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 12 7 + y.choose 7 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 7).lcm id * (Finset.range 12).lcm (fun i => 792 + i.choose 7) = 195964777008000 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 968 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 792 * 195964777008000) hcol
    have hmono := Nat.choose_le_choose 7 (show 968 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a5_12_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a5_13 {y : ℕ} (hy : 27 ≤ y)
    (h : (5 + y).choose 5 + (5 + y).choose 13 ∣ (5 + y).choose (5 + 13)) : False := by
  have hnorm := (normalized_ratio_iff (a := 5) (b := 13) (y := y) (by decide) (by omega)).mp h
  rw [show 13 - 5 = 8 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a5_13.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (1287 + y.choose 8) ∣ 1287 * 10200949799040 := by
    have hdvd : (Nat.choose 13 8 + y.choose 8) ∣ y.choose 13 * Nat.choose 13 8 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 13) (d := 8) (B := Nat.choose 13 8) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 13 8 + y.choose 8 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 8).lcm id * (Finset.range 13).lcm (fun i => 1287 + i.choose 8) = 10200949799040 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 392 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 1287 * 10200949799040) hcol
    have hmono := Nat.choose_le_choose 8 (show 392 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a5_13_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a5_14 {y : ℕ} (hy : 29 ≤ y)
    (h : (5 + y).choose 5 + (5 + y).choose 14 ∣ (5 + y).choose (5 + 14)) : False := by
  have hnorm := (normalized_ratio_iff (a := 5) (b := 14) (y := y) (by decide) (by omega)).mp h
  rw [show 14 - 5 = 9 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a5_14.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (2002 + y.choose 9) ∣ 2002 * 3648044482026104160 := by
    have hdvd : (Nat.choose 14 9 + y.choose 9) ∣ y.choose 14 * Nat.choose 14 9 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 14) (d := 9) (B := Nat.choose 14 9) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 14 9 + y.choose 9 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 9).lcm id * (Finset.range 14).lcm (fun i => 2002 + i.choose 9) = 3648044482026104160 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 1118 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 2002 * 3648044482026104160) hcol
    have hmono := Nat.choose_le_choose 9 (show 1118 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a5_14_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a5_15 {y : ℕ} (hy : 31 ≤ y)
    (h : (5 + y).choose 5 + (5 + y).choose 15 ∣ (5 + y).choose (5 + 15)) : False := by
  have hnorm := (normalized_ratio_iff (a := 5) (b := 15) (y := y) (by decide) (by omega)).mp h
  rw [show 15 - 5 = 10 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a5_15.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (3003 + y.choose 10) ∣ 3003 * 6661731937180320 := by
    have hdvd : (Nat.choose 15 10 + y.choose 10) ∣ y.choose 15 * Nat.choose 15 10 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 15) (d := 10) (B := Nat.choose 15 10) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 15 10 + y.choose 10 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 10).lcm id * (Finset.range 15).lcm (fun i => 3003 + i.choose 10) = 6661731937180320 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 390 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 3003 * 6661731937180320) hcol
    have hmono := Nat.choose_le_choose 10 (show 390 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a5_15_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a5_16 {y : ℕ} (hy : 33 ≤ y)
    (h : (5 + y).choose 5 + (5 + y).choose 16 ∣ (5 + y).choose (5 + 16)) : False := by
  have hnorm := (normalized_ratio_iff (a := 5) (b := 16) (y := y) (by decide) (by omega)).mp h
  rw [show 16 - 5 = 11 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a5_16.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (4368 + y.choose 11) ∣ 4368 * 1001537033748451200 := by
    have hdvd : (Nat.choose 16 11 + y.choose 11) ∣ y.choose 16 * Nat.choose 16 11 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 16) (d := 11) (B := Nat.choose 16 11) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 16 11 + y.choose 11 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 11).lcm id * (Finset.range 16).lcm (fun i => 4368 + i.choose 11) = 1001537033748451200 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 460 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 4368 * 1001537033748451200) hcol
    have hmono := Nat.choose_le_choose 11 (show 460 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a5_16_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a5_17 {y : ℕ} (hy : 35 ≤ y)
    (h : (5 + y).choose 5 + (5 + y).choose 17 ∣ (5 + y).choose (5 + 17)) : False := by
  have hnorm := (normalized_ratio_iff (a := 5) (b := 17) (y := y) (by decide) (by omega)).mp h
  rw [show 17 - 5 = 12 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a5_17.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (6188 + y.choose 12) ∣ 6188 * 6234972106963279680 := by
    have hdvd : (Nat.choose 17 12 + y.choose 12) ∣ y.choose 17 * Nat.choose 17 12 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 17) (d := 12) (B := Nat.choose 17 12) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 17 12 + y.choose 12 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 12).lcm id * (Finset.range 17).lcm (fun i => 6188 + i.choose 12) = 6234972106963279680 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 408 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 6188 * 6234972106963279680) hcol
    have hmono := Nat.choose_le_choose 12 (show 408 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a5_17_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a5_18 {y : ℕ} (hy : 37 ≤ y)
    (h : (5 + y).choose 5 + (5 + y).choose 18 ∣ (5 + y).choose (5 + 18)) : False := by
  have hnorm := (normalized_ratio_iff (a := 5) (b := 18) (y := y) (by decide) (by omega)).mp h
  rw [show 18 - 5 = 13 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a5_18.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (8568 + y.choose 13) ∣ 8568 * 25111470513553222518720 := by
    have hdvd : (Nat.choose 18 13 + y.choose 13) ∣ y.choose 18 * Nat.choose 18 13 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 18) (d := 13) (B := Nat.choose 18 13) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 18 13 + y.choose 13 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 13).lcm id * (Finset.range 18).lcm (fun i => 8568 + i.choose 13) = 25111470513553222518720 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 607 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 8568 * 25111470513553222518720) hcol
    have hmono := Nat.choose_le_choose 13 (show 607 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a5_18_0.down (by omega) (by omega) hnotmem hcol hnorm

private theorem case_a5_19 {y : ℕ} (hy : 39 ≤ y)
    (h : (5 + y).choose 5 + (5 + y).choose 19 ∣ (5 + y).choose (5 + 19)) : False := by
  have hnorm := (normalized_ratio_iff (a := 5) (b := 19) (y := y) (by decide) (by omega)).mp h
  rw [show 19 - 5 = 14 by decide] at hnorm
  have hmeta := colMetaOk_spec meta_a5_19.down
  rcases hmeta with ⟨hB, hJ, hD, hceil⟩
  have hcol : (11628 + y.choose 14) ∣ 11628 * 804266765776363603633920 := by
    have hdvd : (Nat.choose 19 14 + y.choose 14) ∣ y.choose 19 * Nat.choose 19 14 :=
      dvd_trans (dvd_mul_right _ _) hnorm
    have hc := PascalOffsets.column_lcm (y := y) (b := 19) (d := 14) (B := Nat.choose 19 14) (by omega) (by rw [hB]; decide) hdvd
    have hred := (PascalOffsets.reduce_dvd (show 0 < Nat.choose 19 14 + y.choose 14 by rw [hB]; omega)).mp hc
    rw [hB] at hred
    have hD' : (Finset.Icc 1 14).lcm id * (Finset.range 19).lcm (fun i => 11628 + i.choose 14) = 804266765776363603633920 := by
      simpa only [chooseFast_eq] using hD
    rw [hD', mul_comm] at hred
    exact hred
  have hyle : y ≤ 608 := by
    by_contra! hgt
    have hle := Nat.le_of_dvd (by decide : 0 < 11628 * 804266765776363603633920) hcol
    have hmono := Nat.choose_le_choose 14 (show 608 + 1 ≤ y by omega)
    rw [chooseFast_eq] at hceil
    omega
  rw [hB, hJ] at hnorm
  have hnotmem : y ∉ ([] : List ℕ) := by simp
  exact scanCol_sound chk_a5_19_0.down (by omega) (by omega) hnotmem hcol hnorm

/-- Column a = 4 admits no solutions at all. -/
theorem no_column_four {b m : ℕ} (hb : 4 < b) (hm : 4 + b ≤ m)
    (h : m.choose 4 + m.choose b ∣ m.choose (4 + b)) : False := by
  have hb4 : b < 16 := width_lt_four hb hm h
  have hgt := Pascal140.row_lower_bound hm h
  have hm_eq : 4 + (m - 4) = m := by omega
  rw [← hm_eq] at h
  have hy : 2 * b + 1 ≤ m - 4 := by omega
  interval_cases b
  · exact case_a4_5 hy h
  · exact case_a4_6 hy h
  · exact case_a4_7 hy h
  · exact case_a4_8 hy h
  · exact case_a4_9 hy h
  · exact case_a4_10 hy h
  · exact case_a4_11 hy h
  · exact case_a4_12 hy h
  · exact case_a4_13 hy h
  · exact case_a4_14 hy h
  · exact case_a4_15 hy h

/-- Column a = 5 admits exactly three solutions: (5, 7, 41), (5, 6, 359), and (5, 6, 2309). -/
theorem classify_column_five {b m : ℕ} (hb : 5 < b) (hm : 5 + b ≤ m)
    (h : m.choose 5 + m.choose b ∣ m.choose (5 + b)) :
    (b = 7 ∧ m = 41) ∨ (b = 6 ∧ m = 359) ∨ (b = 6 ∧ m = 2309) := by
  have hb4 : b < 20 := width_lt_four hb hm h
  have hgt := Pascal140.row_lower_bound hm h
  have hm_eq : 5 + (m - 5) = m := by omega
  rw [← hm_eq] at h
  have hy : 2 * b + 1 ≤ m - 5 := by omega
  interval_cases b
  · rcases case_a5_6 hy h with h1 | h2
    · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · exact Or.inr (Or.inr ⟨rfl, by omega⟩)
  · have h1 := case_a5_7 hy h
    exact Or.inl ⟨rfl, by omega⟩
  · exact False.elim (case_a5_8 hy h)
  · exact False.elim (case_a5_9 hy h)
  · exact False.elim (case_a5_10 hy h)
  · exact False.elim (case_a5_11 hy h)
  · exact False.elim (case_a5_12 hy h)
  · exact False.elim (case_a5_13 hy h)
  · exact False.elim (case_a5_14 hy h)
  · exact False.elim (case_a5_15 hy h)
  · exact False.elim (case_a5_16 hy h)
  · exact False.elim (case_a5_17 hy h)
  · exact False.elim (case_a5_18 hy h)
  · exact False.elim (case_a5_19 hy h)

/-- Complete classification of all witnesses with smaller column a <= 5. -/
theorem classify_le_five {a b m : ℕ} (ha : a ≤ 5) (hab : a < b) (hm : a + b ≤ m) :
    (m.choose a + m.choose b ∣ m.choose (a + b)) ↔
      (a = 3 ∧ b = 5 ∧ m = 19) ∨ (a = 3 ∧ b = 4 ∧ m = 104) ∨
      (a = 5 ∧ b = 7 ∧ m = 41) ∨ (a = 5 ∧ b = 6 ∧ m = 359) ∨
      (a = 5 ∧ b = 6 ∧ m = 2309) := by
  constructor
  · intro h
    by_cases ha3 : a ≤ 3
    · rcases Pascal140.classify_small ha3 hab hm h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · have ha45 : a = 4 ∨ a = 5 := by omega
      rcases ha45 with rfl | rfl
      · exact False.elim (no_column_four hab hm h)
      · rcases classify_column_five hab hm h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact (Pascal140.small_columns_iff (by decide) (by decide) (by decide)).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact (Pascal140.small_columns_iff (by decide) (by decide) (by decide)).mpr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    · rw [show (41 : ℕ) = 5 + 36 by decide]
      exact (normalized_ratio_iff (a := 5) (b := 7) (y := 36) (by decide) (by decide)).mpr
        (Nat.dvd_of_mod_eq_zero (by simp only [← chooseFast_eq]; decide +kernel))
    · rw [show (359 : ℕ) = 5 + 354 by decide]
      exact (normalized_ratio_iff (a := 5) (b := 6) (y := 354) (by decide) (by decide)).mpr
        (Nat.dvd_of_mod_eq_zero (by simp only [← chooseFast_eq]; decide +kernel))
    · rw [show (2309 : ℕ) = 5 + 2304 by decide]
      exact (normalized_ratio_iff (a := 5) (b := 6) (y := 2304) (by decide) (by decide)).mpr
        (Nat.dvd_of_mod_eq_zero (by simp only [← chooseFast_eq]; decide +kernel))

end PascalA140601

namespace OMA.R_oeis_a140601_R1_H2_R1

/-- Exact fixed-offset LCM-GCD characterization and uniform cone bound b < 4*a,
eliminating all row binomials C(m, .). -/
def H1 : Prop :=
  ∀ a b y : ℕ, a < b → 2 * b < y →
    (((a + y).choose a + (a + y).choose b ∣ (a + y).choose (a + b)) ↔
      b < 4 * a ∧
      (b.choose (b - a) + y.choose (b - a)) /
        Nat.gcd (b.choose (b - a) + y.choose (b - a)) (b.choose (b - a)) ∣
        (Finset.Icc 1 (b - a)).lcm id *
          (Finset.range b).lcm (fun i => b.choose (b - a) + i.choose (b - a)) ∧
      ((b.choose (b - a) + y.choose (b - a)) * (a + b).choose a) /
        Nat.gcd ((b.choose (b - a) + y.choose (b - a)) * (a + b).choose a) (b.choose (b - a)) ∣
        (Finset.range b).lcm (fun i =>
          Nat.gcd ((y - i) / Nat.gcd (y - i) (b * (b - 1).choose i))
            (((Finset.Icc 1 (b - a)).lcm id * (a + b).choose a) *
              (b.choose (b - a) + i.choose (b - a)))))

/-- Infinitely many fixed-offset LCM-GCD witnesses inside the cone a < b < 4*a,
with no row binomials and no local factorial stabilization parameter. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ a b y : ℕ, K < a ∧ a < b ∧ b < 4 * a ∧ 2 * b < y ∧
    (b.choose (b - a) + y.choose (b - a)) /
      Nat.gcd (b.choose (b - a) + y.choose (b - a)) (b.choose (b - a)) ∣
      (Finset.Icc 1 (b - a)).lcm id *
        (Finset.range b).lcm (fun i => b.choose (b - a) + i.choose (b - a)) ∧
    ((b.choose (b - a) + y.choose (b - a)) * (a + b).choose a) /
      Nat.gcd ((b.choose (b - a) + y.choose (b - a)) * (a + b).choose a) (b.choose (b - a)) ∣
      (Finset.range b).lcm (fun i =>
        Nat.gcd ((y - i) / Nat.gcd (y - i) (b * (b - 1).choose i))
          (((Finset.Icc 1 (b - a)).lcm id * (a + b).choose a) *
            (b.choose (b - a) + i.choose (b - a))))

theorem main : H1 → H2 → OMA.R_oeis_a140601_R1.H2 := by
  intro h₁ h₂
  apply OMA.R_oeis_a140601_R1.infinitude_iff_stabilization.mp
  apply Set.infinite_iff_exists_gt.mpr
  intro K
  obtain ⟨a, b, y, hKa, hab, hb4, hy, hcol, hsieve⟩ := h₂ K
  have hdiv := (h₁ a b y hab hy).mpr ⟨hb4, hcol, hsieve⟩
  exact ⟨a + y, ⟨a, b, hab.ne, by omega, hdiv⟩, by omega⟩

/-- Proof of H1 combining the Lagrange-interpolation LCM identity, uniform cone bound,
and fixed-offset LCM sieve. -/
theorem fixed_offset_iff : H1 := by
  intro a b y hab hy
  have hB : 0 < b.choose (b - a) := Nat.choose_pos (by omega)
  have hJ : 0 < (a + b).choose a := Nat.choose_pos (by omega)
  constructor
  · intro h
    have hnorm := (PascalA140601.normalized_ratio_iff hab (by omega)).mp h
    have hdvd : b.choose (b - a) + y.choose (b - a) ∣ y.choose b * b.choose (b - a) :=
      dvd_trans (dvd_mul_right _ _) hnorm
    refine ⟨PascalWidth.four_bound hab (by omega) hdvd,
      PascalOffsets.column_lcm (by omega) hB hdvd,
      (PascalOffsets.sieve_iff (by omega) hB hJ).mp hnorm⟩
  · rintro ⟨_, _, hsieve⟩
    exact (PascalA140601.normalized_ratio_iff hab (by omega)).mpr
      ((PascalOffsets.sieve_iff (by omega) hB hJ).mpr hsieve)

/-- Exact logical equivalence with upstream R1.H2: zero loss of generality. -/
theorem exact_equivalence : OMA.R_oeis_a140601_R1.H2 ↔ H2 := by
  constructor
  · intro hH2 K
    have hinf := OMA.R_oeis_a140601_R1.infinitude_iff_stabilization.mpr hH2
    obtain ⟨a, b, m, hKa, hab, hm, hw⟩ := Pascal140.large_small_column hinf K
    have hgt := Pascal140.row_lower_bound hm hw
    have hm_eq : a + (m - a) = m := by omega
    rw [← hm_eq] at hw
    have hy : 2 * b < m - a := by omega
    obtain ⟨hb4, hcol, hsieve⟩ := (fixed_offset_iff a b (m - a) hab hy).mp hw
    exact ⟨a, b, m - a, hKa, hab, hb4, hy, hcol, hsieve⟩
  · exact main fixed_offset_iff

end OMA.R_oeis_a140601_R1_H2_R1
