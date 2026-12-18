import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H2_R1
import Mathlib
-- Credit: original proof HV4-610fa74c (drafted with ChatGPT); Lean repair: Codex gpt-6.2-astra; repair advice applied: 3690108d (Claude Code claude-opus-5-5), 498595c0 (Codex gpt-6.2-sol)
/-!
# Crystal pairs with a large odd multiplier

Vieta descent and a growth bound reduce the H4 hypotheses to three recurrence
families. Divisibility and integer rounding exclude all three.
-/

namespace CrystalsLarge.CrystalsVieta

def Crystal (P x y : ℤ) : Prop :=
  (x + y) ^ 2 = P * ((x + 1) * (y + 1))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem first_pair {P y : ℤ} (hy : 1 ≤ y) (h : Crystal P 1 y) :
    y = 2 * P - 1 := by
  unfold Crystal at h
  have hz : (y + 1) * (y + 1 - 2 * P) = 0 := by nlinarith [h]
  have he : y + 1 - 2 * P = 0 :=
    (mul_eq_zero.mp hz).resolve_left (by omega)
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem vieta {P x y : ℤ} (hx : 2 ≤ x) (hxy : x ≤ y)
    (h : Crystal P x y) :
    ∃ w : ℤ, 1 ≤ w ∧ w < x ∧ Crystal P w x ∧
      w + y + 2 * x = P * (x + 1) ∧
      (y + 1) * (w + 1) = (x - 1) ^ 2 := by
  let w : ℤ := P * (x + 1) - 2 * x - y
  have hsum : w + y + 2 * x = P * (x + 1) := by dsimp [w]; ring
  have hprod : (y + 1) * (w + 1) = (x - 1) ^ 2 := by
    dsimp [w]
    unfold Crystal at h
    nlinarith [h]
  have hw0 : 0 ≤ w := by
    by_contra hn
    have hwn : w + 1 ≤ 0 := by omega
    have hnonpos : (y + 1) * (w + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hwn
    nlinarith [hprod, sq_nonneg (x - 2)]
  have hnew : Crystal P w x := by
    unfold Crystal at h ⊢
    have hs0 : w + y + 2 * x - P * (x + 1) = 0 := by omega
    calc
      (w + x) ^ 2 = P * ((w + 1) * (x + 1)) +
          ((x + y) ^ 2 - P * ((x + 1) * (y + 1))) +
          (w - y) * (w + y + 2 * x - P * (x + 1)) := by ring
      _ = P * ((w + 1) * (x + 1)) := by rw [h, hs0]; ring
  have hw1 : 1 ≤ w := by
    by_contra hn
    have hw : w = 0 := by omega
    have he : x ^ 2 = P * (x + 1) := by
      simpa [Crystal, hw] using hnew
    have hPx : P < x := by
      by_contra hnPx
      have hle : x ≤ P := by omega
      have hp := mul_le_mul_of_nonneg_right hle (show 0 ≤ x + 1 by omega)
      nlinarith [he]
    have hle : P ≤ x - 1 := by omega
    have hp := mul_le_mul_of_nonneg_right hle (show 0 ≤ x + 1 by omega)
    nlinarith [he]
  have hwx : w < x := by
    by_contra hn
    have hp : (x + 1) * (x + 1) ≤ (y + 1) * (w + 1) :=
      mul_le_mul (by omega) (by omega) (by omega) (by omega)
    nlinarith [hprod]
  exact ⟨w, hw1, hwx, hnew, hsum, hprod⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem small_coordinate_bound {P x y : ℤ} (hx : 2 ≤ x)
    (hxy : x ≤ y) (h : Crystal P x y) :
    2 * (y + 1) ≤ (x - 1) ^ 2 := by
  obtain ⟨w, hw, _, _, _, hp⟩ := vieta hx hxy h
  have hmul := mul_nonneg (show 0 ≤ y + 1 by omega) (show 0 ≤ w - 1 by omega)
  nlinarith [hp]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem witnesses_aux (P : ℤ) (_hP : 5 ≤ P) :
    ∀ n : ℕ, ∀ x y : ℤ, x.toNat = n → 1 ≤ x → x ≤ y → Crystal P x y →
      ∃ u v t : ℤ, x = 2 * u + 1 ∧ y = 2 * v + 1 ∧ x + y = 2 * P * t := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hn hx hxy heq
    by_cases hx1 : x = 1
    · have hy : y = 2 * P - 1 := first_pair (by omega) (hx1 ▸ heq)
      refine ⟨0, P - 1, 1, ?_, ?_, ?_⟩ <;> omega
    · have hx2 : 2 ≤ x := by omega
      obtain ⟨w, hw, hwx, hnew, hsum, _⟩ := vieta hx2 hxy heq
      have hlt : w.toNat < n := by omega
      obtain ⟨u, v, t, hu, hv, ht⟩ := ih w.toNat hlt w x rfl hw (by omega) hnew
      have hPv := congrArg (fun z : ℤ => P * z) hv
      refine ⟨v, P * (v + 1 - t) - v - 1, v + 1 - t, hv, ?_, ?_⟩
      · nlinarith [hsum, hu, hv, ht, hPv]
      · nlinarith [hsum, hv, ht, hPv]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem witnesses {P x y : ℤ} (hP : 5 ≤ P) (hx : 1 ≤ x)
    (hxy : x ≤ y) (h : Crystal P x y) :
    ∃ u v t : ℤ, x = 2 * u + 1 ∧ y = 2 * v + 1 ∧ x + y = 2 * P * t :=
  witnesses_aux P hP x.toNat x y rfl hx hxy h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem odd_and_sum_dvd {P x y : ℤ} (hP : 5 ≤ P) (hx : 1 ≤ x)
    (hxy : x ≤ y) (h : Crystal P x y) :
    Odd x ∧ Odd y ∧ 2 * P ∣ x + y := by
  obtain ⟨u, v, t, hu, hv, ht⟩ := witnesses hP hx hxy h
  refine ⟨?_, ?_, ⟨t, ht⟩⟩
  · exact ⟨u, by omega⟩
  · exact ⟨v, by omega⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem odd_product_quotient {P x y : ℤ} (hP : 5 ≤ P) (hx : 2 ≤ x)
    (hxy : x ≤ y) (h : Crystal P x y) :
    ∃ r : ℤ, 1 ≤ r ∧ Odd r ∧ P * (r + 1) = x + y ∧
      r * (x + y) = x * y + 1 ∧ x < 2 * r ∧ r < x := by
  obtain ⟨u, v, t, hu, hv, ht⟩ := witnesses hP (by omega) hxy h
  have htpos : 1 ≤ t := by
    by_contra hn
    have hmul : 2 * P * t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  let r : ℤ := 2 * t - 1
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hodd : Odd r := by
    refine ⟨t - 1, ?_⟩
    dsimp [r]
    ring
  have hsum : P * (r + 1) = x + y := by dsimp [r]; nlinarith [ht]
  have hprod : r * (x + y) = x * y + 1 := by
    have hmul := congrArg (fun z : ℤ => z * (x + y)) ht
    have hzero : P * (r * (x + y) - (x * y + 1)) = 0 := by
      dsimp [r]
      unfold Crystal at h
      nlinarith [h, hmul]
    have hz := (mul_eq_zero.mp hzero).resolve_left (show P ≠ 0 by omega)
    omega
  have hupper : r < x := by
    by_contra hn
    have hmul := mul_nonneg (show 0 ≤ r - x by omega) (show 0 ≤ x + y by omega)
    nlinarith [hprod, sq_nonneg (x - 2)]
  have hlower : x < 2 * r := by
    by_contra hn
    have hmul := mul_nonneg (show 0 ≤ x - 2 * r by omega) (show 0 ≤ x + y by omega)
    have hxyprod := mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ y - x by omega)
    nlinarith [hprod]
  exact ⟨r, hr, hodd, hsum, hprod, hlower, hupper⟩

def S1 (P : ℤ) : ℤ := 2 * P - 1
def S2 (P : ℤ) : ℤ := 2 * (P - 1) ^ 2 - 1
def S3 (P : ℤ) : ℤ := 2 * P * (P - 2) ^ 2 - 1
def S4 (P : ℤ) : ℤ := 2 * (P ^ 2 - 3 * P + 1) ^ 2 - 1
def Growth (P : ℤ) : ℤ := 2 * P * (P - 3) ^ 3 - 1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem growth_le_S4 {P : ℤ} (hP : 5 ≤ P) : Growth P ≤ S4 P := by
  have hz : 0 ≤ P - 5 := by omega
  have h2 : 0 ≤ (P - 5) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (P - 5) ^ 3 := pow_nonneg hz 3
  have hid : S4 P - Growth P =
      2 * (3 * (P - 5) ^ 3 + 29 * (P - 5) ^ 2 + 86 * (P - 5) + 81) := by
    unfold S4 Growth
    ring
  nlinarith [hid]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem families_aux (P : ℤ) (hP : 5 ≤ P) :
    ∀ n : ℕ, ∀ x y : ℤ, x.toNat = n → 1 ≤ x → x ≤ y → Crystal P x y →
      (x = 1 ∧ y = S1 P) ∨
      (x = S1 P ∧ y = S2 P) ∨
      (x = S2 P ∧ y = S3 P) ∨
      (x = S3 P ∧ y = S4 P) ∨ Growth P ≤ x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hn hx hxy heq
    by_cases hx1 : x = 1
    · left
      exact ⟨hx1, first_pair (by omega) (hx1 ▸ heq)⟩
    · obtain ⟨w, hw, hwx, hnew, hsum, _⟩ := vieta (by omega) hxy heq
      have hlt : w.toNat < n := by omega
      rcases ih w.toNat hlt w x rfl hw (by omega) hnew with
        h0 | h1 | h2 | h3 | hlarge
      · right; left
        refine ⟨h0.2, ?_⟩
        rw [h0.1, h0.2] at hsum
        unfold S1 at hsum
        unfold S2
        nlinarith [hsum]
      · right; right; left
        refine ⟨h1.2, ?_⟩
        rw [h1.1, h1.2] at hsum
        unfold S1 S2 at hsum
        unfold S3
        nlinarith [hsum]
      · right; right; right; left
        refine ⟨h2.2, ?_⟩
        rw [h2.1, h2.2] at hsum
        unfold S2 S3 at hsum
        unfold S4
        nlinarith [hsum]
      · right; right; right; right
        rw [h3.2]
        exact growth_le_S4 hP
      · right; right; right; right
        omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem three_families_or_large {P x y : ℤ} (hP : 5 ≤ P) (hx : 2 ≤ x)
    (hxy : x ≤ y) (h : Crystal P x y) :
    (x = 2 * P - 1 ∧ y = 2 * (P - 1) ^ 2 - 1) ∨
    (x = 2 * (P - 1) ^ 2 - 1 ∧ y = 2 * P * (P - 2) ^ 2 - 1) ∨
    (x = 2 * P * (P - 2) ^ 2 - 1 ∧
      y = 2 * (P ^ 2 - 3 * P + 1) ^ 2 - 1) ∨
    2 * P * (P - 3) ^ 3 - 1 ≤ x := by
  have hall := families_aux P hP x.toNat x y rfl (by omega) hxy h
  rcases hall with h0 | h1 | h2 | h3 | hlarge
  · omega
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr hlarge))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem growth_exceeds_cutoff {m P : ℤ} (hm : 3 ≤ m) (hP : m + 2 ≤ P) :
    (m ^ 2 - 1) ^ 2 < 2 * P * (P - 3) ^ 3 - 1 := by
  have hm0 : 0 ≤ m - 1 := by omega
  have hP0 : 0 ≤ P - 3 := by omega
  have hmon : 2 * (m + 2) * (m - 1) ^ 3 ≤ 2 * P * (P - 3) ^ 3 := by
    have hbase : m - 1 ≤ P - 3 := by omega
    have hcube := pow_le_pow_left₀ hm0 hbase 3
    calc
      2 * (m + 2) * (m - 1) ^ 3 ≤ 2 * (m + 2) * (P - 3) ^ 3 :=
        mul_le_mul_of_nonneg_left hcube (by omega)
      _ ≤ 2 * P * (P - 3) ^ 3 :=
        mul_le_mul_of_nonneg_right (by omega) (pow_nonneg hP0 3)
  have hz : 0 ≤ m - 3 := by omega
  have h2 : 0 ≤ (m - 3) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (m - 3) ^ 3 := pow_nonneg hz 3
  have h4 : 0 ≤ (m - 3) ^ 4 := pow_nonneg hz 4
  have hid : 2 * (m + 2) * (m - 1) ^ 3 - 1 - (m ^ 2 - 1) ^ 2 =
      (m - 3) ^ 4 + 10 * (m - 3) ^ 3 + 32 * (m - 3) ^ 2 +
        40 * (m - 3) + 15 := by ring
  nlinarith [hid]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem three_families_of_cutoff {m P x y : ℤ} (hm : 3 ≤ m) (hP : m + 2 ≤ P)
    (hx : 2 ≤ x) (hxy : x ≤ y) (h : Crystal P x y)
    (hcut : x < (m ^ 2 - 1) ^ 2) :
    (x = 2 * P - 1 ∧ y = 2 * (P - 1) ^ 2 - 1) ∨
    (x = 2 * (P - 1) ^ 2 - 1 ∧ y = 2 * P * (P - 2) ^ 2 - 1) ∨
    (x = 2 * P * (P - 2) ^ 2 - 1 ∧
      y = 2 * (P ^ 2 - 3 * P + 1) ^ 2 - 1) := by
  rcases three_families_or_large (by omega : 5 ≤ P) hx hxy h with
    h1 | h2 | h3 | hlarge
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)
  · have hgap := growth_exceeds_cutoff hm hP
    omega

end CrystalsLarge.CrystalsVieta

namespace CrystalsLarge.CrystalsFamily2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem keyIdentity
    {m v a c r s j : ℤ}
    (hb : m * c = (v - 1) * a - v)
    (hr : r = a - 2 * v)
    (hleft : m * r - s = (2 * j) * a)
    (hright : m * s - r = (2 * j) * c) :
    (m * (m ^ 2 - 1) - 2 * j * (m ^ 2 + v - 1)) * a =
      2 * v * (m * (m ^ 2 - 1) - j) := by
  have hcross :
      m * (m ^ 2 - 1) * r = 2 * j * (m ^ 2 * a + m * c) := by
    linear_combination (m ^ 2) * hleft + m * hright
  rw [hr, hb] at hcross
  linear_combination hcross

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem algebraImpossible
    {m v a j : ℤ}
    (hm : 3 ≤ m)
    (hv : m + 2 ≤ v)
    (ha : a = 2 * v ^ 2 - 1)
    (hj : 0 < j)
    (hjm : 2 * j < m)
    (hkey :
      (m * (m ^ 2 - 1) - 2 * j * (m ^ 2 + v - 1)) * a =
        2 * v * (m * (m ^ 2 - 1) - j)) : False := by
  let D : ℤ := m ^ 2 - 1
  let L : ℤ := m * D - j
  let K : ℤ := m * D - 2 * j * (m ^ 2 + v - 1)
  let z : ℤ := v * K - L

  have hmpos : 0 < m := by omega
  have hvpos : 0 < v := by omega
  have hvone : 1 ≤ v := by omega
  have hvsq : 1 ≤ v ^ 2 := by
    nlinarith only [hvone, sq_nonneg (v - 1)]
  have hapos : 0 < a := by nlinarith only [ha, hvsq]
  have hDge : 1 ≤ D := by
    dsimp [D]
    nlinarith only [hm, sq_nonneg (m - 1)]
  have hDpos : 0 < D := by omega
  have hmD : m ≤ m * D := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hDge (le_of_lt hmpos))
  have hjlt : j < m := by omega
  have hLpos : 0 < L := by
    dsimp [L]
    linarith only [hmD, hjlt]
  have hKa : K * a = 2 * v * L := by
    simpa only [K, L, D] using hkey

  have haz : a * z = L := by
    dsimp only [z]
    linear_combination v * hKa - L * ha
  have hzpos : 0 < z := by
    by_contra hn
    have hzle : z ≤ 0 := le_of_not_gt hn
    have hnonpos : a * z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hapos) hzle
    linarith only [haz, hLpos, hnonpos]
  have hKz : K = 2 * v * z := by
    have hproduct : a * (K - 2 * v * z) = 0 := by
      linear_combination hKa - 2 * v * haz
    have hzero : K - 2 * v * z = 0 :=
      (mul_eq_zero.mp hproduct).resolve_left (ne_of_gt hapos)
    linarith only [hzero]
  have haL : a * z + j = m * D := by
    calc
      a * z + j = L + j := by rw [haz]
      _ = m * D := by dsimp [L]; ring
  have hzrel : z * (a - 2 * v) = j * (2 * m ^ 2 + 2 * v - 3) := by
    have hKz' : m * D - 2 * j * (m ^ 2 + v - 1) = 2 * v * z := by
      simpa only [K] using hKz
    linear_combination haL + hKz'

  have hfirst : 0 < v - 1 - m := by omega
  have hsecond : 0 < v - 1 + m := by omega
  have hgap : 0 < (a - 2 * v) - (2 * m ^ 2 + 2 * v - 3) := by
    nlinarith only [ha, mul_pos hfirst hsecond]
  have hCpos : 0 < 2 * m ^ 2 + 2 * v - 3 := by
    nlinarith only [hvone, hv, hm, sq_nonneg m]
  have hrpos : 0 < a - 2 * v := by
    linarith only [hgap, hCpos]
  have hzj : z < j := by
    by_contra hn
    have hjz : j ≤ z := le_of_not_gt hn
    have hmul : j * (a - 2 * v) ≤ z * (a - 2 * v) :=
      mul_le_mul_of_nonneg_right hjz (le_of_lt hrpos)
    rw [hzrel] at hmul
    nlinarith only [hmul, mul_pos hj hgap]

  have hlinear : 2 * (j + z) * v = (m - 2 * j) * D := by
    have haL' : a * z + j = m * (m ^ 2 - 1) := by
      simpa only [D] using haL
    dsimp only [D]
    linear_combination haL' - hzrel
  have hquadratic : 2 * z * v ^ 2 + (j - z) = m * D := by
    linear_combination haL - z * ha

  let k : ℤ := m - 2 * j
  let w : ℤ := j + z
  let ell : ℤ := j - z
  let y : ℤ := m * w - k * z * v
  have hkpos : 0 < k := by dsimp only [k]; omega
  have hellpos : 0 < ell := by dsimp only [ell]; omega
  have htwo_v : 0 < 2 * v := by omega
  have hlinear' : 2 * w * v = k * D := by
    simpa only [w, k] using hlinear
  have hquadratic' : 2 * z * v ^ 2 + ell = m * D := by
    simpa only [ell] using hquadratic
  have hyproduct : k * ell = 2 * v * y := by
    dsimp only [y]
    linear_combination k * hquadratic' - m * hlinear'
  have hypos : 0 < y := by
    by_contra hn
    have hyle : y ≤ 0 := le_of_not_gt hn
    have hnonpos : (2 * v) * y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt htwo_v) hyle
    have hpositive : 0 < k * ell := mul_pos hkpos hellpos
    linarith only [hyproduct, hpositive, hnonpos]
  have hynorm : y * D = w * ell := by
    have hproduct : (2 * v) * (y * D - w * ell) = 0 := by
      linear_combination (-ell) * hlinear' - D * hyproduct
    have hzero : y * D - w * ell = 0 :=
      (mul_eq_zero.mp hproduct).resolve_left (ne_of_gt htwo_v)
    linarith only [hzero]
  have hwell : w * ell = j ^ 2 - z ^ 2 := by
    dsimp only [w, ell]
    ring

  have hjupper : j ≤ m - 1 := by omega
  have hsum_nonneg : 0 ≤ (m - 1) + j := by omega
  have hjsq : j ^ 2 ≤ (m - 1) ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hjupper) hsum_nonneg
    nlinarith only [hprod]
  have hDgap : (m - 1) ^ 2 < D := by
    dsimp only [D]
    nlinarith only [hm]
  have hupper : w * ell < D := by
    nlinarith only [hwell, hjsq, hDgap, sq_nonneg z]
  have hyone : 1 ≤ y := by omega
  have hlower : D ≤ y * D := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hyone (le_of_lt hDpos))
  rw [hynorm] at hlower
  linarith only [hlower, hupper]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem crossFactorImpossible
    {m v a c r s j : ℤ}
    (hm : 3 ≤ m)
    (hv : m + 2 ≤ v)
    (ha : a = 2 * v ^ 2 - 1)
    (hj : 0 < j)
    (hjm : 2 * j < m)
    (hb : m * c = (v - 1) * a - v)
    (hr : r = a - 2 * v)
    (hleft : m * r - s = (2 * j) * a)
    (hright : m * s - r = (2 * j) * c) : False := by
  exact algebraImpossible hm hv ha hj hjm (keyIdentity hb hr hleft hright)

end CrystalsLarge.CrystalsFamily2

namespace CrystalsLarge.CrystalsGlobal

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem quotientOrder
    {a c m p q : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hm : 1 ≤ m) (hac : a ≤ c)
    (hp : (a + m*c)^2 = p*((a+1)*(m*c+1)))
    (hq : (c + m*a)^2 = q*((c+1)*(m*a+1))) : q ≤ p := by
  let S := a + m*c
  let T := c + m*a
  let N := m*a*c
  have hm0 : 0 ≤ m := by omega
  have hmpos : 0 < m := by omega
  have hS : 0 < S := by dsimp [S]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hST : 0 ≤ S-T := by
    dsimp [S,T]
    nlinarith only [mul_nonneg (show 0 ≤ m-1 by omega) (sub_nonneg.mpr hac)]
  have hA : 0 < N+S+1 := by omega
  have hB : 0 < N+T+1 := by omega
  have hp' : S^2 = p*(N+S+1) := by
    dsimp [S,N]
    nlinarith only [hp]
  have hq' : T^2 = q*(N+T+1) := by
    dsimp [T,N]
    nlinarith only [hq]
  have hid : (p-q)*(N+S+1)*(N+T+1) =
      (S-T)*((S+T)*(N+1)+S*T) := by
    linear_combination -(N+T+1)*hp' + (N+S+1)*hq'
  have hright : 0 ≤ (S-T)*((S+T)*(N+1)+S*T) := by positivity
  by_contra hn
  have hneg : p-q < 0 := by omega
  have hleft : (p-q)*(N+S+1)*(N+T+1) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hA) hB
  linarith only [hid,hright,hleft]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem firstCoordinateLower
    {a c m : ℤ} (hm : 3 ≤ m) (ha : 3 ≤ a) (hac : a < c)
    (haodd : Odd a) (hcodd : Odd c)
    (hsmall : 2*(m*c+1) ≤ (a-1)^2) : 2*m+5 ≤ a := by
  rcases haodd with ⟨u,hu⟩
  rcases hcodd with ⟨v,hv⟩
  have hca : a+2 ≤ c := by omega
  by_contra hn
  have hupper : a ≤ 2*m+3 := by omega
  have ht := mul_nonneg (sub_nonneg.mpr hupper) (show 0 ≤ a+1 by omega)
  have hcprod := mul_nonneg (show 0 ≤ m by omega) (sub_nonneg.mpr hca)
  nlinarith only [hm,hsmall,ht,hcprod]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem quotientBounds
    {a c m p q : ℤ} (hm : 3 ≤ m) (ha : 2*m+5 ≤ a)
    (hac : a ≤ c) (hcm : c ≤ m*a)
    (hp : (a+m*c)^2 = p*((a+1)*(m*c+1)))
    (hq : (c+m*a)^2 = q*((c+1)*(m*a+1))) :
    m+2 ≤ p ∧ q ≤ m+2 := by
  have ha0 : 0 < a := by omega
  have hc0 : 0 < c := by omega
  have hm0 : 0 < m := by omega
  have hd1 : 0 < (a+1)*(m*c+1) := by positivity
  have hd2 : 0 < (c+1)*(m*a+1) := by positivity
  have hma : m*a ≤ m*c := mul_le_mul_of_nonneg_left hac (le_of_lt hm0)
  have ha2 : 2 ≤ a := by omega
  have hbase : 0 < a^2-(m+1)*a-1 := by
    nlinarith only [ha2,
      mul_nonneg (le_of_lt ha0) (show 0 ≤ a-m-2 by omega)]
  have hinc : 0 ≤ (m*c-m*a)*((m*c-m*a)+(m+1)*(a-1)) := by
    apply mul_nonneg (sub_nonneg.mpr hma)
    exact add_nonneg (sub_nonneg.mpr hma)
      (mul_nonneg (by omega : 0 ≤ m+1) (by omega : 0 ≤ a-1))
  have hpositive : 0 < (a+m*c)^2-(m+1)*((a+1)*(m*c+1)) := by
    have hh := mul_pos (show 0 < m+1 by omega) hbase
    nlinarith only [hh,hinc]
  have hplow : m+2 ≤ p := by
    by_contra hn
    have hle : p ≤ m+1 := by omega
    have hh := mul_nonneg (sub_nonneg.mpr hle) (le_of_lt hd1)
    nlinarith only [hp,hpositive,hh]
  have hcsq : c^2 ≤ m*a*c := by
    nlinarith only [mul_nonneg (le_of_lt hc0) (sub_nonneg.mpr hcm)]
  have hasq : m^2*a^2 ≤ m*(m*a*c) := by
    nlinarith only [mul_nonneg (show 0 ≤ m^2*a by positivity) (sub_nonneg.mpr hac)]
  have hquad : (c+m*a)^2 ≤ (m+3)*(m*a*c) := by
    nlinarith only [hcsq,hasq]
  have hstrict : (c+m*a)^2 < (m+3)*((c+1)*(m*a+1)) := by
    have hh : 0 < (m+3)*(c+m*a+1) := by positivity
    nlinarith only [hquad,hh]
  have hqup : q ≤ m+2 := by
    by_contra hn
    have hle : m+3 ≤ q := by omega
    have hh := mul_nonneg (sub_nonneg.mpr hle) (le_of_lt hd2)
    nlinarith only [hq,hstrict,hh]
  exact ⟨hplow,hqup⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem crossWitness
    {a c m r s : ℤ} (hcop : IsCoprime a c)
    (hbalance : r*(a+m*c) = s*(c+m*a)) :
    ∃ e : ℤ, m*r-s=e*a ∧ m*s-r=e*c := by
  have hc : a*(m*s-r)=c*(m*r-s) := by
    linear_combination -hbalance
  rcases hcop with ⟨u,v,hbez⟩
  refine ⟨u*(m*r-s)+v*(m*s-r), ?_, ?_⟩
  · linear_combination -(m*r-s)*hbez-v*hc
  · linear_combination -(m*s-r)*hbez+u*hc

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem crossEven
    {a m r s e : ℤ} (hm : Odd m) (ha : Odd a)
    (hr : Odd r) (hs : Odd s) (h : m*r-s=e*a) : Even e := by
  rcases hm with ⟨M,hM⟩
  rcases ha with ⟨A,hA⟩
  rcases hr with ⟨R,hR⟩
  rcases hs with ⟨S,hS⟩
  refine ⟨2*M*R+M+R-S-e*A, ?_⟩
  rw [hM,hA,hR,hS] at h
  linear_combination -h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem crossIdentities
    {a c m p q r s e : ℤ}
    (hleft : m*r-s=e*a) (hright : m*s-r=e*c)
    (hp : p*(r+1)=a+m*c) (hq : q*(s+1)=c+m*a) :
    e*p*(r+1)=(m^2-1)*s ∧ e*q*(s+1)=(m^2-1)*r := by
  constructor
  · linear_combination e*hp-hleft-m*hright
  · linear_combination e*hq-m*hleft-hright

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem crossQuadratic
    {a c m r s e : ℤ}
    (hleft : m*r-s=e*a) (hright : m*s-r=e*c)
    (hprod : r*(a+m*c)=m*a*c+1) :
    m^2*(r^2+s^2)=(2*m+(m-e)*(m^2-1))*r*s+e^2 := by
  have hsum : e*(a+m*c)=(m^2-1)*s := by
    linear_combination -hleft-m*hright
  have hN : e*(m*a*c+1)=(m^2-1)*r*s := by
    linear_combination -e*hprod+r*hsum
  have hmul : (m*r-s)*(m*s-r)=e^2*a*c := by
    linear_combination (m*s-r)*hleft+(e*a)*hright
  linear_combination -e*hN-m*hmul

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem crossRange
    {a c m r s e : ℤ} (hm : 3 ≤ m) (ha : 2*m+5 ≤ a)
    (hac : a ≤ c) (hr : 0 < r) (_hs : 0 < s)
    (hmeven : Odd m) (heeven : Even e)
    (hleft : m*r-s=e*a) (hright : m*s-r=e*c)
    (_hprod : r*(a+m*c)=m*a*c+1)
    (hprod' : s*(c+m*a)=m*a*c+1) : 2 ≤ e ∧ e ≤ m-3 := by
  let D : ℤ := m^2-1
  let S : ℤ := a+m*c
  let T : ℤ := c+m*a
  let N : ℤ := m*a*c+1
  have hm0 : 0 < m := by omega
  have ha0 : 0 < a := by omega
  have hc0 : 0 < c := by omega
  have hD : 0 < D := by dsimp [D]; nlinarith only [hm,sq_nonneg (m-1)]
  have hS : 0 < S := by dsimp [S]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have heT : e*T=D*r := by
    dsimp [T,D]
    linear_combination -m*hleft-hright
  have he0 : 0 < e := by
    by_contra hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (le_of_lt hT)
    have hpos := mul_pos hD hr
    linarith only [heT,hh,hpos]
  have heS : e*S=D*s := by
    dsimp [S,D]
    linear_combination -hleft-m*hright
  have heST : e*S*T=D*N := by
    have hsT : s*T=N := by simpa only [T,N] using hprod'
    linear_combination T*heS+D*hsT
  have haclarge : m+2 < a*c := by
    have hh := mul_nonneg (le_of_lt ha0) (sub_nonneg.mpr hac)
    have hh' := mul_nonneg (le_of_lt ha0) (show 0 ≤ a-1 by omega)
    nlinarith only [hh,hh',ha,hm]
  have hgap : 0 < S*T-(m+2)*N := by
    dsimp [S,T,N]
    nlinarith only [haclarge,mul_nonneg (le_of_lt hm0) (sq_nonneg (a-c))]
  have heD : e*(m+2) < D := by
    by_contra hn
    have hh := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) (le_of_lt hN)
    have hh' := mul_pos he0 hgap
    nlinarith only [heST,hh,hh']
  have heless : e < m-1 := by
    by_contra hn
    have hh := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) (show 0 ≤ m+2 by omega)
    dsimp [D] at heD
    nlinarith only [hh,heD,hm]
  rcases heeven with ⟨j,hj⟩
  rcases hmeven with ⟨M,hM⟩
  constructor <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem uniformCutoff
    {a c m p q r s e : ℤ} (hm : 3 ≤ m) (hmodd : Odd m)
    (heeven : Even e) (_ha : 0 < a) (hac : a ≤ c)
    (hr : 0 < r) (hs : 0 < s) (har : a < 2*r) (hcs : c < 2*s)
    (hp : e*p*(r+1)=(m^2-1)*s)
    (hq : e*q*(s+1)=(m^2-1)*r) : a < (m^2-1)^2 := by
  let D : ℤ := m^2-1
  let delta : ℤ := D^2-e^2*p*q
  let W : ℤ := (r+1)*(s+1)
  let U : ℤ := r+s+1
  have hD : 0 < D := by dsimp [D]; nlinarith only [hm,sq_nonneg (m-1)]
  have hW : 0 < W := by dsimp [W]; positivity
  have hU : 0 < U := by dsimp [U]; omega
  have hmul : e^2*p*q*(r+1)*(s+1)=D^2*r*s := by
    dsimp [D]
    linear_combination (e*q*(s+1))*hp+((m^2-1)*s)*hq
  have hid : delta*W=D^2*U := by
    dsimp [delta,W,U]
    linear_combination -hmul
  have hdpos : 0 < delta := by
    by_contra hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (le_of_lt hW)
    have hpos : 0 < D^2*U := by positivity
    linarith only [hid,hh,hpos]
  rcases hmodd with ⟨M,hM⟩
  rcases heeven with ⟨j,hj⟩
  have hfour : ∃ z : ℤ, delta=4*z := by
    refine ⟨(2*M*(M+1))^2-j^2*p*q, ?_⟩
    dsimp [delta,D]
    rw [hM,hj]
    ring
  rcases hfour with ⟨z,hz⟩
  have hdge : 4 ≤ delta := by omega
  have has : a < 2*s := lt_of_le_of_lt hac hcs
  have hbound : a*U < 4*W := by
    have hh := mul_pos (sub_pos.mpr has) hr
    have hh' := mul_pos (sub_pos.mpr har) hs
    dsimp [U,W]
    nlinarith only [hh,hh',har,hr,hs]
  by_contra hn
  have hlarge : D^2 ≤ a := by simpa only [D] using le_of_not_gt hn
  have hh := mul_nonneg (sub_nonneg.mpr hdge) (le_of_lt hW)
  have hh' := mul_nonneg (sub_nonneg.mpr hlarge) (le_of_lt hU)
  nlinarith only [hid,hbound,hh,hh']

end CrystalsLarge.CrystalsGlobal

namespace CrystalsLarge.CrystalsAnalysis

noncomputable def correction (e D A alpha r s : ℝ) : ℝ :=
  (D / e) * ((A - 1) * (r + s) + A - alpha) /
    ((r + 1) * (s + 1))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem sumCorrection
    {p q r s e D A alpha : ℝ}
    (he : e ≠ 0) (hr : r + 1 ≠ 0) (hs : s + 1 ≠ 0)
    (hp : e * p * (r + 1) = D * s)
    (hq : e * q * (s + 1) = D * r)
    (hquad : r ^ 2 + s ^ 2 = A * (r * s) + alpha) :
    p + q = D * A / e - correction e D A alpha r s := by
  have hp' : p = D * s / (e * (r + 1)) := by
    apply (eq_div_iff (mul_ne_zero he hr)).2
    nlinarith only [hp]
  have hq' : q = D * r / (e * (s + 1)) := by
    apply (eq_div_iff (mul_ne_zero he hs)).2
    nlinarith only [hq]
  rw [hp', hq']
  unfold correction
  field_simp [he, hr, hs]
  linear_combination D * hquad

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem centerIdentity
    {m e k : ℝ} (hm : m ≠ 0) (he : e ≠ 0)
    (heq : e = m - k) :
    (m ^ 2 - 1) * ((2 * m + k * (m ^ 2 - 1)) / m ^ 2) / e =
      (k * m + k ^ 2 + 2) + (k ^ 3 - 2 / m + k / m ^ 2) / e := by
  rw [heq] at he ⊢
  field_simp [hm, he]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem normalizeQuadratic
    {m e k r s : ℝ} (hm : m ≠ 0)
    (hquad : m ^ 2 * (r ^ 2 + s ^ 2) =
      (2 * m + k * (m ^ 2 - 1)) * (r * s) + e ^ 2) :
    r ^ 2 + s ^ 2 =
      ((2 * m + k * (m ^ 2 - 1)) / m ^ 2) * (r * s) + e ^ 2 / m ^ 2 := by
  field_simp [hm]
  nlinarith only [hquad]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem coupledSumIdentity
    {m e k p q r s : ℝ}
    (hm : m ≠ 0) (he : e ≠ 0) (heq : e = m - k)
    (hr : r + 1 ≠ 0) (hs : s + 1 ≠ 0)
    (hp : e * p * (r + 1) = (m ^ 2 - 1) * s)
    (hq : e * q * (s + 1) = (m ^ 2 - 1) * r)
    (hquad : m ^ 2 * (r ^ 2 + s ^ 2) =
      (2 * m + k * (m ^ 2 - 1)) * (r * s) + e ^ 2) :
    p + q = (k * m + k ^ 2 + 2) +
        (k ^ 3 - 2 / m + k / m ^ 2) / e -
        correction e (m ^ 2 - 1)
          ((2 * m + k * (m ^ 2 - 1)) / m ^ 2) (e ^ 2 / m ^ 2) r s := by
  have hh := sumCorrection he hr hs hp hq (normalizeQuadratic hm hquad)
  rw [centerIdentity hm he heq] at hh
  exact hh

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem sumReciprocalIdentity
    {p q r s e D A alpha : ℝ}
    (he : e ≠ 0) (hr0 : r ≠ 0) (hs0 : s ≠ 0)
    (hp : e * p * (r + 1) = D * s)
    (hq : e * q * (s + 1) = D * r)
    (hquad : r ^ 2 + s ^ 2 = A * (r * s) + alpha) :
    p + q + p / r + q / s = D * A / e + D * alpha / (e * r * s) := by
  have hp' : p * (r + 1) = D * s / e := by
    apply (eq_div_iff he).2
    nlinarith only [hp]
  have hq' : q * (s + 1) = D * r / e := by
    apply (eq_div_iff he).2
    nlinarith only [hq]
  have hrat : s / r + r / s = A + alpha / (r * s) := by
    field_simp [hr0, hs0]
    nlinarith only [hquad]
  calc
    p + q + p / r + q / s = p * (r + 1) / r + q * (s + 1) / s := by
      field_simp [hr0, hs0]
      ring
    _ = (D * s / e) / r + (D * r / e) / s := by rw [hp', hq']
    _ = (D / e) * (s / r + r / s) := by ring
    _ = (D / e) * (A + alpha / (r * s)) := by rw [hrat]
    _ = D * A / e + D * alpha / (e * r * s) := by
      field_simp [he, hr0, hs0]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem alternativeCorrectionIdentity
    {m e k p q r s : ℝ}
    (hm : m ≠ 0) (he : e ≠ 0)
    (hr0 : r ≠ 0) (hs0 : s ≠ 0)
    (hr : r + 1 ≠ 0) (hs : s + 1 ≠ 0)
    (hp : e * p * (r + 1) = (m ^ 2 - 1) * s)
    (hq : e * q * (s + 1) = (m ^ 2 - 1) * r)
    (hquad : m ^ 2 * (r ^ 2 + s ^ 2) =
      (2 * m + k * (m ^ 2 - 1)) * (r * s) + e ^ 2) :
    correction e (m ^ 2 - 1)
      ((2 * m + k * (m ^ 2 - 1)) / m ^ 2) (e ^ 2 / m ^ 2) r s =
      p / r + q / s - (m ^ 2 - 1) * e / (m ^ 2 * r * s) := by
  let D : ℝ := m ^ 2 - 1
  let A : ℝ := (2 * m + k * (m ^ 2 - 1)) / m ^ 2
  let alpha : ℝ := e ^ 2 / m ^ 2
  have hqdr : r ^ 2 + s ^ 2 = A * (r * s) + alpha :=
    normalizeQuadratic hm hquad
  have hsum2 : p + q + p / r + q / s = D * A / e + D * alpha / (e * r * s) := by
    exact sumReciprocalIdentity he hr0 hs0 hp hq hqdr
  have hsum1 : p + q = D * A / e - correction e D A alpha r s :=
    sumCorrection he hr hs hp hq hqdr
  have hterm : D * alpha / (e * r * s) = (m ^ 2 - 1) * e / (m ^ 2 * r * s) := by
    dsimp only [D, alpha]
    field_simp [hm, he, hr0, hs0]
  change correction e D A alpha r s = _
  rw [hterm] at hsum2
  linarith only [hsum1, hsum2]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem correctionBounds
    {a c r s e D A alpha : ℝ}
    (ha : 0 < a) (hac : a ≤ c)
    (hr : a / 2 < r) (hs : c / 2 < s)
    (he : 0 < e) (hD : 0 < D)
    (hA : 1 < A) (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) :
    0 < correction e D A alpha r s ∧
      correction e D A alpha r s < 4 * (D * A / e) / a := by
  have hr0 : 0 < r := by linarith only [ha, hr]
  have hs0 : 0 < s := by linarith only [ha, hac, hs]
  have hr1 : 0 < r + 1 := by linarith only [hr0]
  have hs1 : 0 < s + 1 := by linarith only [hs0]
  have hW : 0 < (r + 1) * (s + 1) := mul_pos hr1 hs1
  have hA0 : 0 < A := by linarith only [hA]
  have hU : 0 < r + s := add_pos hr0 hs0
  have hnum : 0 < (A - 1) * (r + s) + A - alpha := by
    have hprod : 0 < (A - 1) * (r + s) :=
      mul_pos (sub_pos.mpr hA) hU
    linarith only [hprod, hA, halpha1]
  have hfirst : 0 < correction e D A alpha r s := by
    unfold correction
    exact div_pos (mul_pos (div_pos hD he) hnum) hW
  have hfrac :
      ((A - 1) * (r + s) + A - alpha) /
        ((r + 1) * (s + 1)) <
        A * (1 / (r + 1) + 1 / (s + 1)) := by
    apply (div_lt_iff₀ hW).2
    have hclear :
        A * (1 / (r + 1) + 1 / (s + 1)) *
          ((r + 1) * (s + 1)) = A * (r + s + 2) := by
      field_simp [ne_of_gt hr1, ne_of_gt hs1]
      ring
    rw [hclear]
    nlinarith only [hU, hA0, halpha0]
  have hrr : 1 / (r + 1) < 2 / a := by
    apply (div_lt_div_iff₀ hr1 ha).2
    linarith only [hr]
  have hss : 1 / (s + 1) < 2 / a := by
    apply (div_lt_div_iff₀ hs1 ha).2
    linarith only [hs, hac]
  have hrecips : 1 / (r + 1) + 1 / (s + 1) < 4 / a := by
    calc
      1 / (r + 1) + 1 / (s + 1) < 2 / a + 2 / a := add_lt_add hrr hss
      _ = 4 / a := by rw [← add_div, show (2 : ℝ) + 2 = 4 by norm_num]
  have ht : 0 < D * A / e := div_pos (mul_pos hD hA0) he
  refine ⟨hfirst, ?_⟩
  calc
    correction e D A alpha r s =
        (D / e) * (((A - 1) * (r + s) + A - alpha) /
          ((r + 1) * (s + 1))) := by unfold correction; ring
    _ < (D / e) * (A * (1 / (r + 1) + 1 / (s + 1))) :=
      mul_lt_mul_of_pos_left hfrac (div_pos hD he)
    _ = (D * A / e) * (1 / (r + 1) + 1 / (s + 1)) := by ring
    _ < (D * A / e) * (4 / a) := mul_lt_mul_of_pos_left hrecips ht
    _ = 4 * (D * A / e) / a := by ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem secondQuotientBound
    {m a c p q : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hc : 0 < c)
    (hcma : c ≤ m * a) (hp : 2 * m + 3 < p)
    (hslope : (p - 3) * a < m * c) (hq : 0 < q)
    (heq : (c + m * a) ^ 2 = q * ((c + 1) * (m * a + 1))) :
    q < m / 2 + 3 := by
  have hlow : 2 * m * a < (p - 3) * a := by
    exact mul_lt_mul_of_pos_right (by linarith only [hp]) ha
  have hc2 : 2 * a < c := by
    apply (mul_lt_mul_iff_right₀ hm).mp
    nlinarith only [hlow, hslope]
  have hc_sq : c ^ 2 ≤ m * a * c := by
    have hh := mul_le_mul_of_nonneg_right hcma (le_of_lt hc)
    nlinarith only [hh]
  have hma2 : 0 < m ^ 2 * a := mul_pos (sq_pos_of_pos hm) ha
  have hma_sq : 2 * (m * a) ^ 2 < m ^ 2 * a * c := by
    have hh := mul_lt_mul_of_pos_left hc2 hma2
    nlinarith only [hh]
  have hnum : 2 * (c + m * a) ^ 2 < (m + 6) * (c * m * a) := by
    nlinarith only [hc_sq, hma_sq]
  have hden : c * m * a < (c + 1) * (m * a + 1) := by
    nlinarith only [hc, mul_pos hm ha]
  have hqmul := mul_lt_mul_of_pos_left hden hq
  have hcompare : (2 * q) * (c * m * a) < (m + 6) * (c * m * a) := by
    nlinarith only [hqmul, heq, hnum]
  have hq2 : 2 * q < m + 6 :=
    (mul_lt_mul_iff_left₀ (mul_pos (mul_pos hc hm) ha)).mp hcompare
  linarith only [hq2]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem thirdFamilySlope
    {p a b : ℝ} (hp : 5 ≤ p)
    (ha : a = 2 * p * (p - 2) ^ 2 - 1)
    (hb : b = 2 * (p ^ 2 - 3 * p + 1) ^ 2 - 1) :
    (p - 3) * a < b := by
  have hp2 : 0 < p - 2 := by linarith only [hp]
  have hp0 : 0 < p := by linarith only [hp]
  have hp3 : 0 < p - 3 := by linarith only [hp]
  have hpoly : 0 < 2 * p * (p - 2) * (p - 3) := by
    exact mul_pos (mul_pos (mul_pos (by norm_num) hp0) hp2) hp3
  rw [ha, hb]
  nlinarith only [hpoly, hp]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem noIntegerInUnitInterval
    {z : ℤ} (hz0 : (0 : ℝ) < (z : ℝ)) (hz1 : (z : ℝ) < 1) : False := by
  have hz0' : 0 < z := by exact_mod_cast hz0
  have hz1' : z < 1 := by exact_mod_cast hz1
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem thirdFamilyRounding
    {m e k p q a c t F eps : ℝ} {z : ℤ}
    (hm : 33 ≤ m) (he : 2 ≤ e) (heq : e = m - k) (hk : 3 ≤ k)
    (hp : m + 2 ≤ p) (hq : q ≤ m + 2) (hq0 : 0 < q)
    (ha : a = 2 * p * (p - 2) ^ 2 - 1)
    (hc : 0 < c) (hcma : c ≤ m * a)
    (hslope : (p - 3) * a < m * c)
    (hsecond : (c + m * a) ^ 2 = q * ((c + 1) * (m * a + 1)))
    (haD : a + 1 ≤ (m ^ 2 - 1) ^ 2)
    (ht : t = (m ^ 2 - 1) * ((2 * m + k * (m ^ 2 - 1)) / m ^ 2) / e)
    (hF : F = (k ^ 3 - 2 / m + k / m ^ 2) / e)
    (heps0 : 0 < eps) (heps : eps < 4 * t / a)
    (hsum : p + q = (k * m + k ^ 2 + 2) + F - eps)
    (hz : (z : ℝ) = p + q - (k * m + k ^ 2 + 2)) : False := by
  have hm0 : 0 < m := by linarith only [hm]
  have he0 : 0 < e := by linarith only [he]
  have hk0 : 0 < k := by linarith only [hk]
  have hp0 : 0 < p := by linarith only [hm, hp]
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm0
  have hm3 : 0 < m ^ 3 := pow_pos hm0 3
  have hkupper : k ≤ m - 2 := by linarith only [heq, he]
  have hem : e < m := by linarith only [heq, hk]

  have hD0 : 0 < m ^ 2 - 1 := by nlinarith only [hm, sq_nonneg (m - 1)]
  have hDlt : m ^ 2 - 1 < m ^ 2 := by linarith
  have hksq : 9 ≤ k ^ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hk) (by linarith only [hk] : 0 ≤ k + 3)
    nlinarith only [hh]
  have hkcube : 27 ≤ k ^ 3 := by
    have hh : 0 ≤ (k - 3) * (k ^ 2 + 3 * k + 9) := by
      apply mul_nonneg (sub_nonneg.mpr hk)
      positivity
    nlinarith only [hh]

  let A : ℝ := (2 * m + k * (m ^ 2 - 1)) / m ^ 2
  have hA0 : 0 < A := by
    dsimp only [A]
    exact div_pos (add_pos (by linarith only [hm0]) (mul_pos hk0 hD0)) hm2
  have hAm : A < m := by
    dsimp only [A]
    apply (div_lt_iff₀ hm2).2
    have hh := mul_le_mul_of_nonneg_right hkupper (le_of_lt hD0)
    have hgap : 0 < 2 * m ^ 2 - m - 2 := by
      nlinarith only [hm, sq_nonneg (m - 1)]
    nlinarith only [hh, hgap]
  have ht' : t = (m ^ 2 - 1) * A / e := by simpa only [A] using ht
  have ht0 : 0 < t := by rw [ht']; exact div_pos (mul_pos hD0 hA0) he0
  have het : e * t = (m ^ 2 - 1) * A := by
    rw [ht']
    field_simp [ne_of_gt he0]
  have hDA : (m ^ 2 - 1) * A < m ^ 3 := by
    have hh1 := mul_lt_mul_of_pos_right hDlt hA0
    have hh2 := mul_lt_mul_of_pos_left hAm hm2
    nlinarith only [hh1, hh2]
  have ht2 : 2 * t < m ^ 3 := by
    have hh := mul_nonneg (sub_nonneg.mpr he) (le_of_lt ht0)
    nlinarith only [hh, het, hDA]

  have hpm2 : m ≤ p - 2 := by linarith only [hp]
  have hpminus : 0 < p - 2 := by linarith only [hp, hm]
  have hpsq : m ^ 2 ≤ (p - 2) ^ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hpm2)
      (le_of_lt (add_pos hpminus hm0))
    nlinarith only [hh]
  have hprod1 := mul_le_mul_of_nonneg_left hpsq (le_of_lt hp0)
  have hprod2 := mul_le_mul_of_nonneg_right hp (le_of_lt hm2)
  have habig : 2 * m ^ 3 < a := by
    nlinarith only [ha, hprod1, hprod2, hm, sq_nonneg (m - 1)]
  have ha0 : 0 < a := lt_trans (by positivity) habig
  have heps1 : eps < 1 := by
    have hh : 4 * t / a < 1 := by
      apply (div_lt_iff₀ ha0).2
      nlinarith only [ht2, habig]
    exact lt_trans heps hh

  have htwoinv : 2 / m < 1 := by
    apply (div_lt_iff₀ hm0).2
    linarith only [hm]
  have hkfrac : 0 < k / m ^ 2 := div_pos hk0 hm2
  have hnum26 : 26 < k ^ 3 - 2 / m + k / m ^ 2 := by
    linarith only [hkcube, htwoinv, hkfrac]
  have hF0 : 0 < F := by
    rw [hF]
    exact div_pos (by linarith only [hnum26]) he0
  have hzminus : (-1 : ℝ) < (z : ℝ) := by
    linarith only [hz, hsum, hF0, heps1]
  have hzminus' : (-1 : ℤ) < z := by exact_mod_cast hzminus
  have hz0 : (0 : ℝ) ≤ (z : ℝ) := by
    have hzi : 0 ≤ z := by omega
    exact_mod_cast hzi
  have hsumLower : k * m + k ^ 2 + 2 ≤ p + q := by
    linarith only [hz, hz0]
  have hpLower : (k - 1) * m + k ^ 2 ≤ p := by
    nlinarith only [hsumLower, hq]
  have hp2m : 2 * m + 9 ≤ p := by
    have hh := mul_nonneg (sub_nonneg.mpr hk) (le_of_lt hm0)
    nlinarith only [hpLower, hksq, hh]

  have hqRefined : q < m / 2 + 3 :=
    secondQuotientBound hm0 ha0 hc hcma (by linarith only [hp2m])
      hslope hq0 hsecond
  let x : ℝ := (k - 1 / 2) * m
  have hx0 : 0 < x := by
    dsimp only [x]
    exact mul_pos (by linarith only [hk]) hm0
  have hpx : x < p := by
    dsimp only [x]
    nlinarith only [hsumLower, hqRefined, hksq]
  have hpmx : x < p - 2 := by
    dsimp only [x]
    nlinarith only [hsumLower, hqRefined, hksq]
  have hxsq : x ^ 2 < (p - 2) ^ 2 := by
    have hh := mul_pos (sub_pos.mpr hpmx) (add_pos hpminus hx0)
    nlinarith only [hh]
  have hxcube : x ^ 3 < p * (p - 2) ^ 2 := by
    have hh1 := mul_lt_mul_of_pos_left hxsq hx0
    have hh2 := mul_lt_mul_of_pos_right hpx (sq_pos_of_pos hpminus)
    nlinarith only [hh1, hh2]
  have hDfour : (m ^ 2 - 1) ^ 2 < m ^ 4 := by
    have hh := mul_pos (sub_pos.mpr hDlt) (add_pos hm2 hD0)
    nlinarith only [hh]
  have hxcubeBound : 2 * x ^ 3 < m ^ 4 := by
    nlinarith only [hxcube, ha, haD, hDfour]
  have hmcube : 2 * (k - 1 / 2) ^ 3 < m := by
    apply (mul_lt_mul_iff_left₀ hm3).mp
    dsimp only [x] at hxcubeBound
    nlinarith only [hxcubeBound]
  have hkGrowth : k ^ 3 + k < 2 * (k - 1 / 2) ^ 3 := by
    have hh := mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hk)
    nlinarith only [hh, hk]
  have hecube : k ^ 3 < e := by
    linarith only [hmcube, hkGrowth, heq]

  have hfracSmall : k / m ^ 2 < 2 / m := by
    apply (div_lt_div_iff₀ hm2 hm0).2
    have hh := mul_pos hm0 (by linarith only [hkupper, hm0] : 0 < 2 * m - k)
    nlinarith only [hh]
  have hF1 : F < 1 := by
    rw [hF]
    apply (div_lt_iff₀ he0).2
    linarith only [hfracSmall, hecube]
  have htCenter : t = (k * m + k ^ 2 + 2) + F := by
    rw [ht, hF]
    exact centerIdentity (ne_of_gt hm0) (ne_of_gt he0) heq
  have hksqUpper : k ^ 2 ≤ (m - 2) ^ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hkupper)
      (by linarith only [hm, hk] : 0 ≤ m - 2 + k)
    nlinarith only [hh]
  have hkmUpper := mul_le_mul_of_nonneg_right hkupper (le_of_lt hm0)
  have htSmall : t < 2 * m ^ 2 := by
    nlinarith only [htCenter, hF1, hksqUpper, hkmUpper, hm]
  have hepsSmall : eps < 4 / m := by
    have hh : 4 * t / a < 4 / m := by
      apply (div_lt_div_iff₀ ha0 hm0).2
      have htm := mul_lt_mul_of_pos_right htSmall hm0
      nlinarith only [htm, habig]
    exact lt_trans heps hh
  have heF : e * F = k ^ 3 - 2 / m + k / m ^ 2 := by
    rw [hF]
    field_simp [ne_of_gt he0]
  have hFLarge : 4 / m < F := by
    apply (div_lt_iff₀ hm0).2
    have hh := mul_pos (sub_pos.mpr hem) hF0
    nlinarith only [hh, heF, hnum26]
  have hepsF : eps < F := lt_trans hepsSmall hFLarge
  have hzpos : (0 : ℝ) < (z : ℝ) := by
    linarith only [hz, hsum, hepsF]
  have hzone : (z : ℝ) < 1 := by
    linarith only [hz, hsum, hF1, heps0]
  exact noIntegerInUnitInterval hzpos hzone

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem thirdFamilyImpossible
    {m e k p q a c r s : ℝ} {z : ℤ}
    (hm : 33 ≤ m) (he : 2 ≤ e) (heq : e = m - k) (hk : 3 ≤ k)
    (hp : m + 2 ≤ p) (hq : q ≤ m + 2) (hq5 : 5 ≤ q)
    (ha : a = 2 * p * (p - 2) ^ 2 - 1)
    (hb : m * c = 2 * (p ^ 2 - 3 * p + 1) ^ 2 - 1)
    (hac : a ≤ c) (hcma : c ≤ m * a)
    (hr : a / 2 < r) (hs : c / 2 < s)
    (haD : a + 1 ≤ (m ^ 2 - 1) ^ 2)
    (hcrossp : e * p * (r + 1) = (m ^ 2 - 1) * s)
    (hcrossq : e * q * (s + 1) = (m ^ 2 - 1) * r)
    (hquad : m ^ 2 * (r ^ 2 + s ^ 2) =
      (2 * m + k * (m ^ 2 - 1)) * (r * s) + e ^ 2)
    (hsecond : (c + m * a) ^ 2 = q * ((c + 1) * (m * a + 1)))
    (hz : (z : ℝ) = p + q - (k * m + k ^ 2 + 2)) : False := by
  have hm0 : 0 < m := by linarith only [hm]
  have he0 : 0 < e := by linarith only [he]
  have hk0 : 0 < k := by linarith only [hk]
  have hp5 : 5 ≤ p := by linarith only [hm, hp]
  have hp0 : 0 < p := by linarith only [hp5]
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm0
  have hpsq : 9 ≤ (p - 2) ^ 2 := by
    nlinarith only [hp5, sq_nonneg (p - 5)]
  have hpprod := mul_le_mul_of_nonneg_left hpsq (le_of_lt hp0)
  have ha0 : 0 < a := by nlinarith only [ha, hpprod, hp5]
  have hc0 : 0 < c := lt_of_lt_of_le ha0 hac
  have hr0 : 0 < r := by linarith only [hr, ha0]
  have hs0 : 0 < s := by linarith only [hs, hc0]
  have hr1 : r + 1 ≠ 0 := ne_of_gt (by linarith only [hr0])
  have hs1 : s + 1 ≠ 0 := ne_of_gt (by linarith only [hs0])
  have hkupper : k ≤ m - 2 := by linarith only [he, heq]
  have hem : e < m := by linarith only [heq, hk]
  have hD0 : 0 < m ^ 2 - 1 := by nlinarith only [hm, sq_nonneg (m - 1)]
  let A : ℝ := (2 * m + k * (m ^ 2 - 1)) / m ^ 2
  let alpha : ℝ := e ^ 2 / m ^ 2
  let t : ℝ := (m ^ 2 - 1) * A / e
  let F : ℝ := (k ^ 3 - 2 / m + k / m ^ 2) / e
  let eps : ℝ := correction e (m ^ 2 - 1) A alpha r s
  have hAk : k < A := by
    dsimp only [A]
    apply (lt_div_iff₀ hm2).2
    nlinarith only [hkupper, hm]
  have hA1 : 1 < A := by linarith only [hAk, hk]
  have halpha0 : 0 ≤ alpha := by
    dsimp only [alpha]
    exact div_nonneg (sq_nonneg e) (le_of_lt hm2)
  have halpha1 : alpha < 1 := by
    dsimp only [alpha]
    apply (div_lt_iff₀ hm2).2
    have hh := mul_pos (sub_pos.mpr hem) (add_pos hm0 he0)
    nlinarith only [hh]
  have heps := correctionBounds ha0 hac hr hs he0 hD0 hA1 halpha0 halpha1
  have hsum : p + q = (k * m + k ^ 2 + 2) + F - eps :=
    coupledSumIdentity (ne_of_gt hm0) (ne_of_gt he0) heq hr1 hs1
      hcrossp hcrossq hquad
  have hslope : (p - 3) * a < m * c := thirdFamilySlope hp5 ha hb
  exact thirdFamilyRounding hm he heq hk hp hq (by linarith only [hq5])
    ha hc0 hcma hslope hsecond haD rfl rfl heps.1 heps.2 hsum hz

end CrystalsLarge.CrystalsAnalysis

namespace CrystalsLarge.CrystalsN1

noncomputable def delta (m k : ℝ) : ℝ := 2 / m - k / m ^ 2
noncomputable def epsilon (m e q r s D : ℝ) : ℝ :=
  1 / 2 + 3 / (2 * r) + q / s - D * e / (m ^ 2 * r * s)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem rootBounds {m e k r D : ℝ} (hm : 33 ≤ m) (he : 2 ≤ e)
    (hk : 3 ≤ k) (hmrel : m = e + k) (hD : D = m ^ 2 - 1)
    (hr : 2 * m + 3 ≤ r)
    (hQ : e * r ^ 2 + (4 * e - 2 * D * k) * r + e * (4 * D + 3) = 0) :
    (2 * k - 1) * D < e * r ∧ e * r < 2 * D * k := by
  have he0 : 0 < e := by linarith
  have hr0 : 0 < r := by linarith
  have hk0 : 0 < k := by linarith
  have hD3 : 3 < D := by nlinarith [sq_nonneg (m - 33)]
  have hD0 : 0 < D := by linarith
  have hupper : e * r < 2 * D * k := by
    by_contra hn
    have hmul := mul_nonneg (show 0 ≤ e * r - 2 * D * k by linarith) hr0.le
    have hconst : 0 < e * (4 * D + 3) := mul_pos he0 (by linarith)
    have her : 0 < e * r := mul_pos he0 hr0
    nlinarith [hQ]
  let b : ℝ := 4 * e - 2 * D * k
  let C : ℝ := e ^ 2 * (4 * D + 3)
  let u : ℝ := e * r
  let R : ℝ := (2 * k - 1) * D
  let W : ℝ := (2 * k - 5) * e ^ 2 +
    (2 * k - 1) * (2 * k - 4) * e + (2 * k - 1) * (k ^ 2 - 1)
  have hu : 0 < u := by dsimp [u]; positivity
  have hfu : u ^ 2 + b * u + C = 0 := by
    have hh := congrArg (fun z : ℝ => e * z) hQ
    dsimp [u, b, C]
    nlinarith [hh]
  have hrr : 4 * D + 3 < r ^ 2 := by
    have hp := mul_nonneg (show 0 ≤ r - (2 * m + 3) by linarith)
      (show 0 ≤ r + (2 * m + 3) by linarith)
    nlinarith [hD]
  have huC : C < u ^ 2 := by
    have hp := mul_pos (sq_pos_of_pos he0) (show 0 < r ^ 2 - (4 * D + 3) by linarith)
    dsimp [u, C]
    nlinarith [hp]
  have hderiv : 0 < 2 * u + b := by
    by_contra hn
    have hp := mul_nonpos_of_nonneg_of_nonpos hu.le (show 2 * u + b ≤ 0 by linarith)
    nlinarith [hfu, huC]
  have hK1 : 0 ≤ 2 * k - 6 := by linarith
  have hK2 : 0 ≤ 2 * k - 1 := by linarith
  have hK3 : 0 ≤ 2 * k - 4 := by linarith
  have hk2 : 0 ≤ k ^ 2 - 1 := by nlinarith [sq_nonneg (k - 3)]
  have hW : e ^ 2 ≤ W := by
    have hp : 0 ≤ (2 * k - 6) * e ^ 2 +
        (2 * k - 1) * (2 * k - 4) * e + (2 * k - 1) * (k ^ 2 - 1) := by
      positivity
    dsimp [W]
    nlinarith [hp]
  have hWD : 3 * e ^ 2 < W * D := by
    calc
      3 * e ^ 2 < e ^ 2 * D := by
        have hp := mul_pos (sq_pos_of_pos he0) (show 0 < D - 3 by linarith)
        nlinarith [hp]
      _ ≤ W * D := mul_le_mul_of_nonneg_right hW hD0.le
  have hRidentity : R ^ 2 + b * R + C = -W * D + 3 * e ^ 2 := by
    dsimp [R, b, C, W]
    rw [hD, hmrel]
    ring
  have hfR : R ^ 2 + b * R + C < 0 := by linarith [hRidentity, hWD]
  have hRu : R < u := by
    by_contra hn
    have hRu : 0 ≤ R - u := by linarith
    have hsum : 0 ≤ R + u + b := by linarith
    have hp := mul_nonneg hRu hsum
    nlinarith [hfu, hfR]
  exact ⟨hRu, hupper⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem coefficientCertificate {k : ℝ} (hk : 3 ≤ k) :
    338 * k ^ 3 * (2 * k - 1) ≤ 270 * (2 * k ^ 2 - k - 2) ^ 2 := by
  have hu : 0 ≤ k - 3 := by linarith
  have hf : 0 ≤ 202 * k ^ 3 + 235 * k ^ 2 - 240 * k - 180 := by
    have hid : 202 * k ^ 3 + 235 * k ^ 2 - 240 * k - 180 =
        202 * (k - 3) ^ 3 + 2053 * (k - 3) ^ 2 + 6624 * (k - 3) + 6669 := by ring
    have hp : 0 ≤ 202 * (k - 3) ^ 3 + 2053 * (k - 3) ^ 2 +
        6624 * (k - 3) + 6669 := by positivity
    linarith
  have hp := mul_nonneg hu hf
  have hid : 270 * (2 * k ^ 2 - k - 2) ^ 2 - 338 * k ^ 3 * (2 * k - 1) =
      2 * (k - 3) * (202 * k ^ 3 + 235 * k ^ 2 - 240 * k - 180) := by ring
  nlinarith [hid]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem upperRatios {m e k q r s D : ℝ} (hm : 33 ≤ m) (he : 2 ≤ e)
    (hk : 3 ≤ k) (hmrel : m = e + k) (hD : D = m ^ 2 - 1)
    (hr : 0 < r) (hs : 0 < s) (hsrel : s = k * r - 2 * e)
    (hq : e * q * (s + 1) = D * r)
    (hlower : (2 * k - 1) * D < e * r) :
    3 * e / (2 * r) < 3 / 10 ∧
    e * q / s < e * (2 * k - 1) / (2 * k ^ 2 - k - 2) ^ 2 := by
  have he0 : 0 < e := by linarith
  have hk0 : 0 < k := by linarith
  have hD0 : 0 < D := by nlinarith [sq_nonneg (m - 33)]
  have hDe : e ^ 2 < D := by
    have hp : 0 ≤ e * (k - 3) := mul_nonneg he0.le (by linarith)
    have hp2 : 0 ≤ (k - 3) ^ 2 := sq_nonneg _
    rw [hmrel] at hD
    nlinarith [hD]
  let K : ℝ := 2 * k - 1
  let U : ℝ := 2 * k ^ 2 - k - 2
  have hK : 0 < K := by dsimp [K]; linarith
  have hU : 0 < U := by dsimp [U]; nlinarith [sq_nonneg (k - 3)]
  have hre : K * e < r := by
    have hp := mul_lt_mul_of_pos_left hDe hK
    have hpre : e * (K * e) < e * r := by dsimp [K] at *; nlinarith
    exact (mul_lt_mul_iff_right₀ he0).mp hpre
  have hr5e : 5 * e < r := by
    have hp := mul_nonneg (show 0 ≤ k - 3 by linarith) he0.le
    dsimp [K] at hre
    nlinarith
  have hsmall : 3 * e / (2 * r) < 3 / 10 := by
    apply (div_lt_iff₀ (show 0 < 2 * r by positivity)).2
    nlinarith [hr5e]
  have hUs : U * r < K * s := by
    dsimp [K, U] at *
    rw [hsrel]
    nlinarith [hre]
  have hUs2 : (U * r) ^ 2 < (K * s) ^ 2 := by
    have hp := mul_pos (show 0 < K * s - U * r by linarith)
      (show 0 < K * s + U * r by positivity)
    nlinarith [hp]
  have hstep1 : K * D * r * U ^ 2 < e * r ^ 2 * U ^ 2 := by
    have hp := mul_lt_mul_of_pos_right hlower (show 0 < r * U ^ 2 by positivity)
    dsimp [K]
    nlinarith [hp]
  have hstep2 : e * r ^ 2 * U ^ 2 < e * K ^ 2 * s ^ 2 := by
    have hp := mul_lt_mul_of_pos_left hUs2 he0
    nlinarith [hp]
  have hstep3 : D * r * U ^ 2 < e * K * s ^ 2 := by
    have hp : K * (D * r * U ^ 2) < K * (e * K * s ^ 2) := by
      nlinarith [hstep1, hstep2]
    exact (mul_lt_mul_iff_right₀ hK).mp hp
  have hstep4 : D * r * U ^ 2 < e * K * (s * (s + 1)) := by
    have hp : 0 < e * K * s := by positivity
    nlinarith [hstep3]
  have hqmul := congrArg (fun z : ℝ => z * U ^ 2) hq
  have hcross : e * q * U ^ 2 < e * K * s := by
    have hp : (e * q * U ^ 2) * (s + 1) < (e * K * s) * (s + 1) := by
      nlinarith [hstep4, hqmul]
    exact (mul_lt_mul_iff_left₀ (show 0 < s + 1 by linarith)).mp hp
  have hlarge : e * q / s < e * K / U ^ 2 := by
    apply (div_lt_div_iff₀ hs (sq_pos_of_pos hU)).2
    nlinarith [hcross]
  exact ⟨hsmall, hlarge⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem deltaBounds {m e k : ℝ} (hm : 33 ≤ m) (he : 2 ≤ e)
    (hk : 3 ≤ k) (hmrel : m = e + k) :
    0 < delta m k ∧ delta m k < 2 / 33 := by
  have hm0 : 0 < m := by linarith
  have hk0 : 0 < k := by linarith
  have hid : delta m k = (2 * m - k) / m ^ 2 := by
    unfold delta
    field_simp [ne_of_gt hm0]
  have hd0 : 0 < delta m k := by
    rw [hid]
    apply div_pos
    · linarith
    · positivity
  have hd2 : delta m k < 2 / m := by
    have hp : 0 < k / m ^ 2 := div_pos hk0 (sq_pos_of_pos hm0)
    unfold delta
    linarith
  have hm33 : 2 / m ≤ 2 / 33 := by
    apply (div_le_div_iff₀ hm0 (by norm_num : (0 : ℝ) < 33)).2
    linarith
  exact ⟨hd0, lt_of_lt_of_le hd2 hm33⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem epsilonBounds {m e k q r s D : ℝ} (hm : 33 ≤ m) (he : 2 ≤ e)
    (hk : 3 ≤ k) (hmrel : m = e + k) (hD : D = m ^ 2 - 1)
    (hr : 2 * m + 3 ≤ r) (hs : 2 * (r + 2) < s)
    (hq0 : 5 ≤ q) (hq : q ≤ m + 2) :
    1 / 2 < epsilon m e q r s D ∧ epsilon m e q r s D < 1 := by
  have hm0 : 0 < m := by linarith
  have he0 : 0 < e := by linarith
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have hqpos : 0 < q := by linarith
  have hD0 : 0 < D := by nlinarith [sq_nonneg (m - 33)]
  have hDm : D < m ^ 2 := by linarith
  have hes : e < s := by linarith
  have hDe : D * e < m ^ 2 * s := by
    calc
      D * e < m ^ 2 * e := mul_lt_mul_of_pos_right hDm he0
      _ < m ^ 2 * s := mul_lt_mul_of_pos_left hes (sq_pos_of_pos hm0)
  have hterm : D * e / (m ^ 2 * r * s) < 1 / r := by
    apply (div_lt_div_iff₀ (show 0 < m ^ 2 * r * s by positivity) hr0).2
    have hp := mul_lt_mul_of_pos_right hDe hr0
    nlinarith [hp]
  have h13 : 1 / r < 3 / (2 * r) := by
    apply (div_lt_div_iff₀ hr0 (show 0 < 2 * r by positivity)).2
    linarith
  have hqs0 : 0 < q / s := div_pos hqpos hs0
  have hlow : 1 / 2 < epsilon m e q r s D := by
    unfold epsilon
    linarith
  have hqs : q / s < 1 / 4 := by
    apply (div_lt_iff₀ hs0).2
    linarith
  have h3r : 3 / (2 * r) < 1 / 4 := by
    apply (div_lt_iff₀ (show 0 < 2 * r by positivity)).2
    linarith
  have hterm0 : 0 < D * e / (m ^ 2 * r * s) := by positivity
  have hupp : epsilon m e q r s D < 1 := by
    unfold epsilon
    linarith
  exact ⟨hlow, hupp⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem remainderLower {m e r s D : ℝ} (hm : 0 < m) (he : 0 < e)
    (hr : 0 < r) (hs : 2 * e < s) (hD : D < m ^ 2) :
    e / r < 3 * e / (2 * r) - D * e ^ 2 / (m ^ 2 * r * s) := by
  have hs0 : 0 < s := by linarith
  have hcross0 : 2 * D * e < m ^ 2 * s := by
    calc
      2 * D * e < 2 * m ^ 2 * e := by
        have hp := mul_lt_mul_of_pos_right hD he
        nlinarith
      _ < m ^ 2 * s := by
        have hp := mul_lt_mul_of_pos_left hs (sq_pos_of_pos hm)
        nlinarith
  have hterm : D * e ^ 2 / (m ^ 2 * r * s) < e / (2 * r) := by
    apply (div_lt_div_iff₀ (show 0 < m ^ 2 * r * s by positivity)
      (show 0 < 2 * r by positivity)).2
    have hp := mul_lt_mul_of_pos_right hcross0 (show 0 < e * r by positivity)
    nlinarith [hp]
  have hid : 3 * e / (2 * r) - e / (2 * r) = e / r := by
    field_simp [ne_of_gt hr]
    ring
  linarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem twoRoundings {m e k q r s D : ℝ} {L H : ℤ}
    (hm : 0 < m) (he : 0 < e) (hk : 3 ≤ k) (hr : 0 < r) (hs : 0 < s)
    (hD : 0 < D) (hd : 0 < delta m k ∧ delta m k < 2 / 33)
    (heps : 1 / 2 < epsilon m e q r s D ∧ epsilon m e q r s D < 1)
    (hratios : 3 * e / (2 * r) < 3 / 10 ∧
      e * q / s < e * (2 * k - 1) / (2 * k ^ 2 - k - 2) ^ 2)
    (hL : (L : ℝ) = (k ^ 3 - delta m k) / e - epsilon m e q r s D)
    (hH : (H : ℝ) = k ^ 3 - e * (L : ℝ) - e / 2) :
    L = 0 ∧ H = 1 ∧ e = 2 * (k ^ 3 - 1) := by
  have hk0 : 0 < k := by linarith
  have hK : 0 < 2 * k - 1 := by linarith
  have hU : 0 < 2 * k ^ 2 - k - 2 := by nlinarith [sq_nonneg (k - 3)]
  have hU2 : 0 < (2 * k ^ 2 - k - 2) ^ 2 := sq_pos_of_pos hU
  have hcube : 27 ≤ k ^ 3 := by
    have hp := mul_nonneg (show 0 ≤ k - 3 by linarith)
      (show 0 ≤ k ^ 2 + 3 * k + 9 by positivity)
    nlinarith [hp]
  have hF : 0 < (k ^ 3 - delta m k) / e :=
    div_pos (by linarith [hd.2]) he
  have hLgt : (-1 : ℝ) < (L : ℝ) := by linarith [hL, heps.2]
  have hLgtZ : (-1 : ℤ) < L := by exact_mod_cast hLgt
  have hLZ : 0 ≤ L := by omega
  have hLR : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLZ
  have hLmul : e * (L : ℝ) = k ^ 3 - delta m k - e * epsilon m e q r s D := by
    rw [hL]
    field_simp [ne_of_gt he]
  have hecube : e < 2 * k ^ 3 := by
    have hp := mul_nonneg he.le hLR
    have hep := mul_pos he (show 0 < epsilon m e q r s D - 1 / 2 by linarith [heps.1])
    nlinarith [hLmul, hd.1]
  have hHidentity : (H : ℝ) = e * (epsilon m e q r s D - 1 / 2) + delta m k := by
    nlinarith [hH, hLmul]
  have hHexpand : (H : ℝ) = 3 * e / (2 * r) + e * q / s -
      D * e ^ 2 / (m ^ 2 * r * s) + delta m k := by
    rw [hHidentity]
    unfold epsilon
    ring
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    have hp := mul_pos he (show 0 < epsilon m e q r s D - 1 / 2 by linarith [heps.1])
    linarith [hHidentity, hd.1]
  have hcert := coefficientCertificate hk
  have hbound : e * (2 * k - 1) / (2 * k ^ 2 - k - 2) ^ 2 < 270 / 169 := by
    apply (div_lt_iff₀ hU2).2
    have hp := mul_lt_mul_of_pos_right hecube hK
    nlinarith [hcert, hp]
  have hnegative : 0 < D * e ^ 2 / (m ^ 2 * r * s) := by positivity
  have hHlt2 : (H : ℝ) < 2 := by
    linarith [hHexpand, hratios.1, hratios.2, hbound, hd.2]
  have hHposZ : (0 : ℤ) < H := by exact_mod_cast hHpos
  have hHlt2Z : H < (2 : ℤ) := by exact_mod_cast hHlt2
  have hHone : H = 1 := by omega
  have hHoneR : (H : ℝ) = 1 := by exact_mod_cast hHone
  have hLnot : ¬ 1 ≤ L := by
    intro hL1
    have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hep := mul_nonneg he.le (show 0 ≤ (L : ℝ) - 1 by linarith)
    have hethird : 3 * e < 2 * k ^ 3 := by nlinarith [hH, hHoneR, hep]
    have hbound90 : e * (2 * k - 1) / (2 * k ^ 2 - k - 2) ^ 2 < 90 / 169 := by
      apply (div_lt_iff₀ hU2).2
      have hp := mul_lt_mul_of_pos_right hethird hK
      nlinarith [hcert, hp]
    have hHlt1 : (H : ℝ) < 1 := by
      linarith [hHexpand, hratios.1, hratios.2, hbound90, hd.2]
    linarith
  have hLzero : L = 0 := by omega
  have hLzeroR : (L : ℝ) = 0 := by exact_mod_cast hLzero
  refine ⟨hLzero, hHone, ?_⟩
  have hh := hH
  rw [hLzeroR] at hh
  nlinarith [hh, hHoneR]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem finalRatios {m e k q r s D : ℝ} (hm : 33 ≤ m) (he : 2 ≤ e)
    (hk : 3 ≤ k) (hmrel : m = e + k) (hD : D = m ^ 2 - 1)
    (hr : 0 < r) (hs : 2 * e < s) (hsrel : s = k * r - 2 * e)
    (hq : e * q * (s + 1) = D * r) (hupper : e * r < 2 * D * k)
    (heexact : e = 2 * (k ^ 3 - 1)) :
    1 - 1 / k ^ 3 < e * q / s ∧
    1 / k ^ 3 < 3 * e / (2 * r) - D * e ^ 2 / (m ^ 2 * r * s) := by
  have hm0 : 0 < m := by linarith
  have he0 : 0 < e := by linarith
  have hk0 : 0 < k := by linarith
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s + 1 := by linarith
  have hD0 : 0 < D := by nlinarith [sq_nonneg (m - 33)]
  have hDm : D < m ^ 2 := by linarith
  have hsr : s < k * r := by linarith [hsrel]
  have hs1r : s + 1 < k * r := by linarith [hsrel]
  have hss : s * (s + 1) < (k * r) ^ 2 := by
    calc
      s * (s + 1) < (k * r) * (s + 1) := mul_lt_mul_of_pos_right hsr hs1
      _ < (k * r) * (k * r) := mul_lt_mul_of_pos_left hs1r (mul_pos hk0 hr)
      _ = (k * r) ^ 2 := by ring
  have hqratio : e * q / s = D * r / (s * (s + 1)) := by
    rw [← hq]
    field_simp [ne_of_gt hs0, ne_of_gt hs1]
  have hfirst : D / (k ^ 2 * r) < e * q / s := by
    rw [hqratio]
    apply (div_lt_div_iff₀ (show 0 < k ^ 2 * r by positivity)
      (show 0 < s * (s + 1) by positivity)).2
    have hp := mul_lt_mul_of_pos_left hss hD0
    nlinarith [hp]
  have hsecond : e / (2 * k ^ 3) < D / (k ^ 2 * r) := by
    apply (div_lt_div_iff₀ (show 0 < 2 * k ^ 3 by positivity)
      (show 0 < k ^ 2 * r by positivity)).2
    have hp := mul_lt_mul_of_pos_right hupper (sq_pos_of_pos hk0)
    nlinarith [hp]
  have hratioValue : e / (2 * k ^ 3) = 1 - 1 / k ^ 3 := by
    rw [heexact]
    field_simp [ne_of_gt hk0]
  have hqfinal : 1 - 1 / k ^ 3 < e * q / s := by
    rw [← hratioValue]
    exact lt_trans hsecond hfirst
  have hk2 : 8 < k ^ 2 := by nlinarith [sq_nonneg (k - 3)]
  have hcube9 : 9 * k ≤ k ^ 3 := by
    have hp := mul_nonneg hk0.le (show 0 ≤ k ^ 2 - 9 by nlinarith [sq_nonneg (k - 3)])
    nlinarith [hp]
  have hke : k < e := by nlinarith [heexact, hcube9]
  have hm2e : m < 2 * e := by linarith
  have hD4 : D < 4 * e ^ 2 := by
    have hp := mul_pos (show 0 < 2 * e - m by linarith)
      (show 0 < 2 * e + m by positivity)
    nlinarith [hp, hD]
  have hsmall1 : e ^ 2 / (2 * D * k) < e / r := by
    apply (div_lt_div_iff₀ (show 0 < 2 * D * k by positivity) hr).2
    have hp := mul_lt_mul_of_pos_left hupper he0
    nlinarith [hp]
  have hsmall2 : 1 / (8 * k) < e ^ 2 / (2 * D * k) := by
    apply (div_lt_div_iff₀ (show 0 < 8 * k by positivity)
      (show 0 < 2 * D * k by positivity)).2
    have hp := mul_lt_mul_of_pos_right hD4 (show 0 < 2 * k by positivity)
    nlinarith [hp]
  have hsmall3 : 1 / k ^ 3 < 1 / (8 * k) := by
    apply (div_lt_div_iff₀ (show 0 < k ^ 3 by positivity)
      (show 0 < 8 * k by positivity)).2
    have hp := mul_pos (show 0 < k ^ 2 - 8 by linarith) hk0
    nlinarith [hp]
  have hremaining := remainderLower hm0 he0 hr hs hDm
  exact ⟨hqfinal, lt_trans hsmall3 (lt_trans hsmall2 (lt_trans hsmall1 hremaining))⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem n1Impossible {m e k q r s D : ℝ} {L H : ℤ}
    (hm : 33 ≤ m) (he : 2 ≤ e) (hk : 3 ≤ k)
    (hmrel : m = e + k) (hD : D = m ^ 2 - 1)
    (hr : 2 * m + 3 ≤ r) (hs : 2 * (r + 2) < s)
    (hq0 : 5 ≤ q) (hqbound : q ≤ m + 2)
    (hsrel : s = k * r - 2 * e)
    (hpcross : e * (r + 3) * (r + 1) = 2 * D * s)
    (hqcross : e * q * (s + 1) = D * r)
    (hL : (L : ℝ) = (k ^ 3 - delta m k) / e - epsilon m e q r s D)
    (hH : (H : ℝ) = k ^ 3 - e * (L : ℝ) - e / 2) : False := by
  have hm0 : 0 < m := by linarith
  have he0 : 0 < e := by linarith
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have hD0 : 0 < D := by nlinarith [sq_nonneg (m - 33)]
  have hs2e : 2 * e < s := by linarith
  have hQ : e * r ^ 2 + (4 * e - 2 * D * k) * r + e * (4 * D + 3) = 0 := by
    have hp := hpcross
    rw [hsrel] at hp
    nlinarith [hp]
  obtain ⟨hrootLower, hrootUpper⟩ := rootBounds hm he hk hmrel hD hr hQ
  have hd := deltaBounds hm he hk hmrel
  have heps := epsilonBounds hm he hk hmrel hD hr hs hq0 hqbound
  have hratios := upperRatios hm he hk hmrel hD hr0 hs0 hsrel hqcross hrootLower
  obtain ⟨hLzero, hHone, heexact⟩ :=
    twoRoundings hm0 he0 hk hr0 hs0 hD0 hd heps hratios hL hH
  have hfinal := finalRatios hm he hk hmrel hD hr0 hs2e hsrel hqcross hrootUpper heexact
  have hLmul : e * (L : ℝ) = k ^ 3 - delta m k - e * epsilon m e q r s D := by
    rw [hL]
    field_simp [ne_of_gt he0]
  have hHidentity : (H : ℝ) = e * (epsilon m e q r s D - 1 / 2) + delta m k := by
    nlinarith [hH, hLmul]
  have hHexpand : (H : ℝ) = 3 * e / (2 * r) + e * q / s -
      D * e ^ 2 / (m ^ 2 * r * s) + delta m k := by
    rw [hHidentity]
    unfold epsilon
    ring
  have hHoneR : (H : ℝ) = 1 := by exact_mod_cast hHone
  linarith [hfinal.1, hfinal.2, hd.1, hHexpand]

end CrystalsLarge.CrystalsN1

namespace CrystalsLarge.CrystalsAssembly

open CrystalsLarge.CrystalsVieta CrystalsLarge.CrystalsGlobal

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem firstFamilyIntegerImpossible
    {m e k p q r s : ℤ}
    (hm : 33 ≤ m) (he : 2 ≤ e) (hk : 3 ≤ k)
    (hmrel : m=e+k) (heven : Even e)
    (hr : 2*m+3 ≤ r) (hs : 2*(r+2) < s)
    (hq5 : 5 ≤ q) (hqup : q ≤ m+2)
    (hsrel : s=k*r-2*e) (hpr : r+3=2*p)
    (hcrossp : e*p*(r+1)=(m^2-1)*s)
    (hcrossq : e*q*(s+1)=(m^2-1)*r)
    (hquad : m^2*(r^2+s^2)=(2*m+k*(m^2-1))*(r*s)+e^2) : False := by
  have hmR : (33:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have heR : (2:ℝ) ≤ (e:ℝ) := by exact_mod_cast he
  have hkR : (3:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hmrelR : (m:ℝ)=(e:ℝ)+(k:ℝ) := by exact_mod_cast hmrel
  have hm0 : (0:ℝ) < (m:ℝ) := by linarith only [hmR]
  have he0 : (0:ℝ) < (e:ℝ) := by linarith only [heR]
  have hrR : 2*(m:ℝ)+3 ≤ (r:ℝ) := by exact_mod_cast hr
  have hsR : 2*((r:ℝ)+2) < (s:ℝ) := by exact_mod_cast hs
  have hr0 : (0:ℝ) < (r:ℝ) := by linarith only [hmR,hrR]
  have hs0 : (0:ℝ) < (s:ℝ) := by linarith only [hsR,hr0]
  have hr1 : (r:ℝ)+1 ≠ 0 := ne_of_gt (by linarith only [hr0])
  have hs1 : (s:ℝ)+1 ≠ 0 := ne_of_gt (by linarith only [hs0])
  have heqR : (e:ℝ)=(m:ℝ)-(k:ℝ) := by linarith only [hmrelR]
  have hcpR : (e:ℝ)*(p:ℝ)*((r:ℝ)+1)=((m:ℝ)^2-1)*(s:ℝ) := by
    exact_mod_cast hcrossp
  have hcqR : (e:ℝ)*(q:ℝ)*((s:ℝ)+1)=((m:ℝ)^2-1)*(r:ℝ) := by
    exact_mod_cast hcrossq
  have hquadR : (m:ℝ)^2*((r:ℝ)^2+(s:ℝ)^2)=
      (2*(m:ℝ)+(k:ℝ)*((m:ℝ)^2-1))*((r:ℝ)*(s:ℝ))+(e:ℝ)^2 := by
    exact_mod_cast hquad
  have hsumR := CrystalsLarge.CrystalsAnalysis.coupledSumIdentity
    (ne_of_gt hm0) (ne_of_gt he0) heqR hr1 hs1 hcpR hcqR hquadR
  have hcor := CrystalsLarge.CrystalsAnalysis.alternativeCorrectionIdentity
    (ne_of_gt hm0) (ne_of_gt he0) (ne_of_gt hr0) (ne_of_gt hs0)
    hr1 hs1 hcpR hcqR hquadR
  have hprR : (r:ℝ)+3=2*(p:ℝ) := by exact_mod_cast hpr
  have hratio : (p:ℝ)/(r:ℝ)=1/2+3/(2*(r:ℝ)) := by
    field_simp [ne_of_gt hr0]
    nlinarith only [hprR]
  rw [hcor,hratio] at hsumR
  let L : ℤ := p+q-(k*m+k^2+2)
  have hLcast : (L:ℝ)=(p:ℝ)+(q:ℝ)-((k:ℝ)*(m:ℝ)+(k:ℝ)^2+2) := by
    dsimp [L]
    push_cast
    ring
  have hL : (L:ℝ)=((k:ℝ)^3-CrystalsLarge.CrystalsN1.delta (m:ℝ) (k:ℝ))/(e:ℝ)-
      CrystalsLarge.CrystalsN1.epsilon (m:ℝ) (e:ℝ) (q:ℝ) (r:ℝ) (s:ℝ) ((m:ℝ)^2-1) := by
    rw [hLcast]
    unfold CrystalsLarge.CrystalsN1.delta CrystalsLarge.CrystalsN1.epsilon
    linear_combination hsumR
  rcases heven with ⟨j,hj⟩
  let H : ℤ := k^3-e*L-j
  have hejR : (e:ℝ)=2*(j:ℝ) := by exact_mod_cast (show e=2*j by omega)
  have hH : (H:ℝ)=(k:ℝ)^3-(e:ℝ)*(L:ℝ)-(e:ℝ)/2 := by
    dsimp [H]
    push_cast
    nlinarith only [hejR]
  have hpcrossR : (e:ℝ)*((r:ℝ)+3)*((r:ℝ)+1)=2*((m:ℝ)^2-1)*(s:ℝ) := by
    rw [hprR]
    nlinarith only [hcpR]
  exact CrystalsLarge.CrystalsN1.n1Impossible hmR heR hkR hmrelR rfl hrR hsR
    (by exact_mod_cast hq5) (by exact_mod_cast hqup) (by exact_mod_cast hsrel)
    hpcrossR hcqR hL hH

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem thirdFamilyIntegerImpossible
    {a c m p q r s e k : ℤ}
    (hm : 33 ≤ m) (he : 2 ≤ e) (heq : e=m-k) (hk : 3 ≤ k)
    (hp : m+2 ≤ p) (hq : q ≤ m+2) (hq5 : 5 ≤ q)
    (ha : a=2*p*(p-2)^2-1)
    (hb : m*c=2*(p^2-3*p+1)^2-1)
    (hac : a ≤ c) (hcma : c ≤ m*a)
    (hr : a < 2*r) (hs : c < 2*s)
    (haD : a+1 ≤ (m^2-1)^2)
    (hcrossp : e*p*(r+1)=(m^2-1)*s)
    (hcrossq : e*q*(s+1)=(m^2-1)*r)
    (hquad : m^2*(r^2+s^2)=(2*m+k*(m^2-1))*(r*s)+e^2)
    (hsecond : (c+m*a)^2=q*((c+1)*(m*a+1))) : False := by
  apply CrystalsLarge.CrystalsAnalysis.thirdFamilyImpossible
    (m:=(m:ℝ)) (e:=(e:ℝ)) (k:=(k:ℝ)) (p:=(p:ℝ)) (q:=(q:ℝ))
    (a:=(a:ℝ)) (c:=(c:ℝ)) (r:=(r:ℝ)) (s:=(s:ℝ))
    (z:=p+q-(k*m+k^2+2))
  · exact_mod_cast hm
  · exact_mod_cast he
  · exact_mod_cast heq
  · exact_mod_cast hk
  · exact_mod_cast hp
  · exact_mod_cast hq
  · exact_mod_cast hq5
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast hac
  · exact_mod_cast hcma
  · have hh : (a:ℝ) < 2*(r:ℝ) := by exact_mod_cast hr
    linarith only [hh]
  · have hh : (c:ℝ) < 2*(s:ℝ) := by exact_mod_cast hs
    linarith only [hh]
  · exact_mod_cast haD
  · exact_mod_cast hcrossp
  · exact_mod_cast hcrossq
  · exact_mod_cast hquad
  · exact_mod_cast hsecond
  · push_cast
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem integersImpossible
    {a c m p q : ℤ} (hm : 33 ≤ m) (hmOdd : Odd m)
    (hcop : IsCoprime a c) (hac : a < c) (hcm : c ≤ m*a)
    (ha : 3 ≤ a) (hc : 5 ≤ c)
    (hp : (a+m*c)^2=p*((a+1)*(m*c+1)))
    (hq : (c+m*a)^2=q*((c+1)*(m*a+1))) (hq5 : 5 ≤ q) : False := by
  have hm3 : 3 ≤ m := by omega
  have ha0 : 0 < a := by omega
  have hc0 : 0 < c := by omega
  have hm0 : 0 < m := by omega
  have hqp : q ≤ p := quotientOrder ha0 hc0 (by omega) (le_of_lt hac) hp hq
  have hp5 : 5 ≤ p := le_trans hq5 hqp
  have hamc : a ≤ m*c := by
    have hh := mul_nonneg (show 0 ≤ m-1 by omega) (le_of_lt hc0)
    nlinarith only [hh,hac]
  have hcrystalp : Crystal p a (m*c) := hp
  have hcrystalq : Crystal q c (m*a) := hq
  have hao := (odd_and_sum_dvd hp5 (by omega) hamc hcrystalp).1
  have hco := (odd_and_sum_dvd hq5 (by omega) hcm hcrystalq).1
  have hsmall := small_coordinate_bound (by omega : 2 ≤ a) hamc hcrystalp
  have halower : 2*m+5 ≤ a := firstCoordinateLower hm3 ha hac hao hco hsmall
  obtain ⟨hplower,hqupper⟩ := quotientBounds hm3 halower (le_of_lt hac) hcm hp hq
  obtain ⟨r,hr1,hro,hpr,hrN,har,hra⟩ :=
    odd_product_quotient hp5 (by omega : 2 ≤ a) hamc hcrystalp
  obtain ⟨s,hs1,hso,hqs,hsN,hcs,hsc⟩ :=
    odd_product_quotient hq5 (by omega : 2 ≤ c) hcm hcrystalq
  have hrN' : r*(a+m*c)=m*a*c+1 := by nlinarith only [hrN]
  have hsN' : s*(c+m*a)=m*a*c+1 := by nlinarith only [hsN]
  have hbalance : r*(a+m*c)=s*(c+m*a) := by linarith only [hrN',hsN']
  obtain ⟨e,hleft,hright⟩ := crossWitness hcop hbalance
  have heEven : Even e := crossEven hmOdd hao hro hso hleft
  obtain ⟨he2,heupper⟩ := crossRange hm3 halower (le_of_lt hac)
    (by omega : 0 < r) (by omega : 0 < s) hmOdd heEven hleft hright hrN' hsN'
  obtain ⟨hcrossp,hcrossq⟩ := crossIdentities hleft hright hpr hqs
  have hquad := crossQuadratic hleft hright hrN'
  have hcut : a < (m^2-1)^2 := uniformCutoff hm3 hmOdd heEven ha0
    (le_of_lt hac) (by omega : 0 < r) (by omega : 0 < s) har hcs hcrossp hcrossq
  have hcut1 : a+1 ≤ (m^2-1)^2 := by omega
  let k : ℤ := m-e
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hmrel : m=e+k := by dsimp [k]; ring
  have heq : e=m-k := by dsimp [k]; ring
  have hquad' : m^2*(r^2+s^2)=(2*m+k*(m^2-1))*(r*s)+e^2 := by
    simpa only [k,mul_assoc] using hquad
  rcases three_families_of_cutoff hm3 hplower (by omega : 2 ≤ a) hamc hcrystalp hcut with
    hfirst | hmiddle | hthird
  · obtain ⟨hfa,hfb⟩ := hfirst
    have hrpoly : p*(r-(a-2))=0 := by
      have hh := hpr
      rw [hfa,hfb] at hh
      rw [hfa]
      nlinarith only [hh]
    have hrform : r=a-2 := by
      have hh := (mul_eq_zero.mp hrpoly).resolve_left (show p ≠ 0 by omega)
      omega
    have hrbound : 2*m+3 ≤ r := by omega
    have hsrel : s=k*r-2*e := by
      dsimp [k]
      linear_combination -hleft+e*hrform
    have hsform : s=k*a-2*m := by
      dsimp [k]
      linear_combination -hleft+m*hrform
    have hsbound : 2*(r+2) < s := by
      have hh := mul_nonneg (sub_nonneg.mpr hk) (le_of_lt ha0)
      nlinarith only [hh,hsform,halower,hrform]
    have hpr3 : r+3=2*p := by omega
    exact firstFamilyIntegerImpossible hm he2 hk hmrel heEven hrbound hsbound hq5 hqupper
      hsrel hpr3 hcrossp hcrossq hquad'
  · obtain ⟨hfa,hfb⟩ := hmiddle
    let v : ℤ := p-1
    have hv0 : 0 < v := by dsimp [v]; omega
    have hav : a=2*v^2-1 := by simpa only [v] using hfa
    have hbv : m*c=(v-1)*a-v := by
      rw [hfa,hfb]
      dsimp [v]
      ring
    have hrpoly : p*(r-(a-2*v))=0 := by
      have hh := hpr
      rw [hfa,hfb] at hh
      rw [hfa]
      dsimp [v]
      nlinarith only [hh]
    have hrform : r=a-2*v := by
      have hh := (mul_eq_zero.mp hrpoly).resolve_left (show p ≠ 0 by omega)
      omega
    have hvbound : m+2 ≤ v := by
      by_contra hn
      have hvle : v ≤ m+1 := by omega
      have hh := mul_nonneg (show 0 ≤ m-(v-1) by omega) (le_of_lt ha0)
      have hma := mul_le_mul_of_nonneg_left (le_of_lt hac) (le_of_lt hm0)
      nlinarith only [hh,hma,hbv,hv0]
    rcases heEven with ⟨j,hj⟩
    have hej : e=2*j := by omega
    exact CrystalsLarge.CrystalsFamily2.crossFactorImpossible hm3 hvbound hav
      (by omega : 0 < j) (by omega : 2*j < m) hbv hrform
      (by simpa only [hej] using hleft) (by simpa only [hej] using hright)
  · obtain ⟨hfa,hfb⟩ := hthird
    exact thirdFamilyIntegerImpossible hm he2 heq hk hplower hqupper hq5 hfa hfb
      (le_of_lt hac) hcm har hcs hcut1 hcrossp hcrossq hquad' hq

end CrystalsLarge.CrystalsAssembly

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro a c m p q hm hmodd hcop hac hcm ha hc hp hq hq5
  exfalso
  have hac' : a < c := by
    by_contra hn
    have heq : c=a := by omega
    subst c
    have hone : a=1 := by simpa only [Nat.Coprime,Nat.gcd_self] using hcop
    omega
  apply CrystalsLarge.CrystalsAssembly.integersImpossible
    (a:=(a:ℤ)) (c:=(c:ℤ)) (m:=(m:ℤ)) (p:=(p:ℤ)) (q:=(q:ℤ))
  · exact_mod_cast hm
  · rcases hmodd with ⟨t,ht⟩
    refine ⟨(t:ℤ), ?_⟩
    exact_mod_cast ht
  · exact Nat.isCoprime_iff_coprime.mpr hcop
  · exact_mod_cast hac'
  · exact_mod_cast hcm
  · exact_mod_cast ha
  · exact_mod_cast hc
  · exact_mod_cast hp
  · exact_mod_cast hq
  · exact_mod_cast hq5
