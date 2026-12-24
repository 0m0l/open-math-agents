import OMAReductions.R_theta_sum_odd_part_positive_for_every_modulus_R3
import Mathlib

/-!
# `M(k) ≤ 2 A(k)` for every `2 ≤ k < 4096`, evaluated by the kernel

Step `H1` of the reduction `theta-sum-odd-part-positive-for-every-modulus.R3`: for `2 ≤ k < 4096`,

    M(k) = ∑ ⌊k / a⌋ over the odd a < k    is at most    2 A(k).

With `first_order_ge` of the reduction this gives `A(k) ≥ k / 2 > 0` for these `k`: the problem
itself at every modulus below `4096` (`A_pos_below`).

## The count

`S(h, k) = -∑_{0<j<k} (-1)^⌊(h + k) j / k⌋` (`S_eq_neg_row` of the reduction) and
`(-1)^m = 1 - 2 (m mod 2)`. The numbers `h + k`, for `h < k` with `h + k` odd, are the odd numbers
`a_t = k + 1 + (k mod 2) + 2 t`, `t < ⌊k/2⌋`, between `k` and `2k`. Hence (`A_count`)

    A(k) = 2 N(k) - ⌊k/2⌋ (k - 1),

where `N(k)` is the number of pairs `(t, j)`, `t < ⌊k/2⌋`, `j < k`, with `⌊a_t j / k⌋` odd
(`Ncount`). The claim is `M(k) + 2 ⌊k/2⌋ (k - 1) ≤ 4 N(k)`.

## All `j` at once

Counting `N(k)` pair by pair takes about `k² / 2` steps. Here one natural number carries `k` lanes of
52 bits (`pack`), lane `j` holding `a_t j R` with `R = ⌊2^38 / k⌋ + 1`.

* For `k ≤ 4096` and `x < 2 k²`: `⌊x R / 2^38⌋ = ⌊x / k⌋` (`recip_div`). So bit 38 of lane `j` is the
  parity of `⌊a_t j / k⌋`. The lanes stay below `2^52`, because `a_t j R < 2 k (2^38 + k)`.
* Passing from `a_t` to `a_{t+1}` adds one constant, the number with lanes `2 j R`.
* The bits 38 are cut out with one mask and added to an accumulator. At the end the lanes of the
  accumulator are added by casting out `2^52 - 1` (`pack_modEq`): the total is `2^38 N(k)` with
  `N(k) ≤ k²/2 < 2^52 - 1`.
* `M(k)` is added up in the same loop, one division per step.

So a modulus costs `⌊k/2⌋` steps of three operations on numbers of `52 k` bits (`loop`,
`loop_spec`, `run_spec`). The loop is a bare `Nat.rec` on literals, which the kernel reduces with
its binary arithmetic on natural numbers. `good k` is the check at `k`, and `good_sound` says that
it implies the inequality of `H1` at `k`; `goodRange c lo` checks `c` consecutive moduli.

## Size

1670 blocks, each one kernel evaluation; the 4.2 million steps take about three minutes on two
cores of a cloud machine (Lean 4.33.1), with less than 1 GB of memory beyond the import of Mathlib.
-/

open Finset

namespace ThetaFinite

/-! ### Packed lanes -/

/-- `pack w f L = ∑_{i<L} f i · 2^(w i)`: the numbers `f 0, …, f (L-1)` in lanes of `w` bits. -/
def pack (w : ℕ) (f : ℕ → ℕ) (L : ℕ) : ℕ := ∑ i ∈ range L, f i * 2 ^ (w * i)

lemma pack_succ (w : ℕ) (f : ℕ → ℕ) (L : ℕ) :
    pack w f (L + 1) = pack w f L + f L * 2 ^ (w * L) := by
  unfold pack
  rw [Finset.sum_range_succ]

lemma pack_congr (w : ℕ) {f g : ℕ → ℕ} {L : ℕ} (h : ∀ i, i < L → f i = g i) :
    pack w f L = pack w g L := by
  unfold pack
  exact Finset.sum_congr rfl (fun i hi => by rw [h i (Finset.mem_range.mp hi)])

lemma pack_add (w : ℕ) (f g : ℕ → ℕ) (L : ℕ) :
    pack w f L + pack w g L = pack w (fun i => f i + g i) L := by
  unfold pack
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma pack_mul (w : ℕ) (f : ℕ → ℕ) (c L : ℕ) :
    pack w f L * c = pack w (fun i => f i * c) L := by
  unfold pack
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma pack_lt (w : ℕ) (f : ℕ → ℕ) :
    ∀ L : ℕ, (∀ i, i < L → f i < 2 ^ w) → pack w f L < 2 ^ (w * L) := by
  intro L
  induction L with
  | zero => intro _; simp [pack]
  | succ L ih =>
    intro hf
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : f L + 1 ≤ 2 ^ w := hf L (Nat.lt_succ_self L)
    have h3 : (f L + 1) * 2 ^ (w * L) ≤ 2 ^ w * 2 ^ (w * L) := Nat.mul_le_mul_right _ h2
    rw [pack_succ, Nat.mul_succ, pow_add]
    calc pack w f L + f L * 2 ^ (w * L)
        < 2 ^ (w * L) + f L * 2 ^ (w * L) := Nat.add_lt_add_right h1 _
      _ = (f L + 1) * 2 ^ (w * L) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * L) := h3
      _ = 2 ^ (w * L) * 2 ^ w := by ring

/-- The bitwise `and` of two numbers acts on the part below `2^n` and on the part above. -/
lemma land_add_mul {n x y X Y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    (x + X * 2 ^ n) &&& (y + Y * 2 ^ n) = (x &&& y) + (X &&& Y) * 2 ^ n := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hm : ((x + X * 2 ^ n) &&& (y + Y * 2 ^ n)) % 2 ^ n = x &&& y := by
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  have hd : ((x + X * 2 ^ n) &&& (y + Y * 2 ^ n)) / 2 ^ n = X &&& Y := by
    rw [Nat.and_div_two_pow, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.zero_add, Nat.zero_add]
  have h := Nat.mod_add_div ((x + X * 2 ^ n) &&& (y + Y * 2 ^ n)) (2 ^ n)
  rw [hm, hd] at h
  rw [← h]
  ring

lemma pack_land (w : ℕ) (f g : ℕ → ℕ) :
    ∀ L : ℕ, (∀ i, i < L → f i < 2 ^ w) → (∀ i, i < L → g i < 2 ^ w) →
      pack w f L &&& pack w g L = pack w (fun i => f i &&& g i) L := by
  intro L
  induction L with
  | zero => intro _ _; simp [pack]
  | succ L ih =>
    intro hf hg
    have hf' : ∀ i, i < L → f i < 2 ^ w := fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have hg' : ∀ i, i < L → g i < 2 ^ w := fun i hi => hg i (Nat.lt_succ_of_lt hi)
    rw [pack_succ, pack_succ, pack_succ,
      land_add_mul (pack_lt w f L hf') (pack_lt w g L hg'), ih hf' hg']

/-- The bit `s` of `y`, as a number. -/
lemma and_two_pow_eq (y s : ℕ) : y &&& 2 ^ s = 2 ^ s * (y / 2 ^ s % 2) := by
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hd : (y &&& 2 ^ s) / 2 ^ s = y / 2 ^ s % 2 := by
    rw [Nat.and_div_two_pow, Nat.div_self hpos, Nat.and_one_is_mod]
  have hm : (y &&& 2 ^ s) % 2 ^ s = 0 := by
    rw [Nat.and_mod_two_pow, Nat.mod_self, Nat.and_zero]
  have h := Nat.div_add_mod (y &&& 2 ^ s) (2 ^ s)
  rw [hd, hm, Nat.add_zero] at h
  exact h.symm

/-- Casting out: modulo `2^w - 1` a packed number is the sum of its lanes. -/
lemma pack_modEq (w : ℕ) (f : ℕ → ℕ) (L : ℕ) :
    pack w f L ≡ ∑ i ∈ range L, f i [MOD 2 ^ w - 1] := by
  have h1 : 2 ^ w ≡ 1 [MOD 2 ^ w - 1] :=
    ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr (dvd_refl _)).symm
  induction L with
  | zero => simp [pack, Nat.ModEq]
  | succ L ih =>
    rw [pack_succ, Finset.sum_range_succ]
    have h2 : 2 ^ (w * L) ≡ 1 [MOD 2 ^ w - 1] := by
      rw [pow_mul]
      simpa using h1.pow L
    have h3 : f L * 2 ^ (w * L) ≡ f L * 1 [MOD 2 ^ w - 1] := Nat.ModEq.mul_left _ h2
    rw [mul_one] at h3
    exact ih.add h3

/-- The lanes all equal to `1`: a geometric sum. -/
lemma ones_mul (w L : ℕ) : pack w (fun _ => 1) L * (2 ^ w - 1) + 1 = 2 ^ (w * L) := by
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ w = c + 1 := ⟨2 ^ w - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  rw [hc, Nat.add_sub_cancel]
  induction L with
  | zero => simp [pack]
  | succ L ih =>
    have e : 2 ^ (w * (L + 1)) = 2 ^ (w * L) * (c + 1) := by rw [Nat.mul_succ, pow_add, hc]
    rw [pack_succ, e]
    calc (pack w (fun _ => 1) L + 1 * 2 ^ (w * L)) * c + 1
        = (pack w (fun _ => 1) L * c + 1) + 2 ^ (w * L) * c := by ring
      _ = 2 ^ (w * L) + 2 ^ (w * L) * c := by rw [ih]
      _ = 2 ^ (w * L) * (c + 1) := by ring

/-- The lanes `0, 1, …, L`. -/
lemma iota_mul (w L : ℕ) :
    pack w (fun i => i) (L + 1) * (2 ^ w - 1) + pack w (fun _ => 1) L * 2 ^ w
      = L * 2 ^ (w * (L + 1)) := by
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ w = c + 1 := ⟨2 ^ w - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have hones := ones_mul w
  rw [hc, Nat.add_sub_cancel] at hones ⊢
  induction L with
  | zero => simp [pack]
  | succ L ih =>
    have e1 : 2 ^ (w * (L + 1)) = 2 ^ (w * L) * (c + 1) := by rw [Nat.mul_succ, pow_add, hc]
    have e2 : 2 ^ (w * (L + 1 + 1)) = 2 ^ (w * L) * (c + 1) * (c + 1) := by
      rw [Nat.mul_succ, pow_add, hc, e1]
    rw [pack_succ w (fun i => i) (L + 1), pack_succ w (fun _ => 1) L, e2]
    rw [e1] at ih ⊢
    have h1 := hones L
    nlinarith [ih, h1]


/-! ### Division by a reciprocal -/

/-- For `x < 2 k²` and `2 k³ + k² ≤ 2^s`: `⌊x (⌊2^s / k⌋ + 1) / 2^s⌋ = ⌊x / k⌋`. -/
lemma recip_div {k s x : ℕ} (hk : 0 < k) (hx : x < 2 * k * k) (hs : 2 * k ^ 3 + k ^ 2 ≤ 2 ^ s) :
    x * (2 ^ s / k + 1) / 2 ^ s = x / k := by
  have h1 : k * (2 ^ s / k) + 2 ^ s % k = 2 ^ s := Nat.div_add_mod (2 ^ s) k
  have h2 : 2 ^ s % k < k := Nat.mod_lt _ hk
  have h3 : k * (x / k) + x % k = x := Nat.div_add_mod x k
  have h4 : x % k < k := Nat.mod_lt _ hk
  have hq2 : x / k < 2 * k := Nat.div_lt_of_lt_mul (by nlinarith)
  obtain ⟨e, he⟩ : ∃ e, e + 2 ^ s % k = k := ⟨k - 2 ^ s % k, by omega⟩
  have hkR : k * (2 ^ s / k + 1) = 2 ^ s + e := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hRbig : 2 * k * k + k ≤ 2 ^ s / k := by
    rw [Nat.le_div_iff_mul_le hk]
    nlinarith [hs]
  apply Nat.div_eq_of_lt_le
  · calc x / k * 2 ^ s ≤ x / k * (k * (2 ^ s / k + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = (k * (x / k)) * (2 ^ s / k + 1) := by ring
      _ ≤ x * (2 ^ s / k + 1) := Nat.mul_le_mul_right _ (by omega)
  · have hx' : x * (2 ^ s / k + 1)
        = x / k * 2 ^ s + (x / k * e + x % k * (2 ^ s / k + 1)) := by
      calc x * (2 ^ s / k + 1) = (k * (x / k) + x % k) * (2 ^ s / k + 1) := by rw [h3]
        _ = x / k * (k * (2 ^ s / k + 1)) + x % k * (2 ^ s / k + 1) := by ring
        _ = x / k * (2 ^ s + e) + x % k * (2 ^ s / k + 1) := by rw [hkR]
        _ = _ := by ring
    have hrR : x % k * (2 ^ s / k + 1) + (2 ^ s / k + 1) ≤ 2 ^ s + e := by
      calc x % k * (2 ^ s / k + 1) + (2 ^ s / k + 1) = (x % k + 1) * (2 ^ s / k + 1) := by ring
        _ ≤ k * (2 ^ s / k + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ s + e := hkR
    have hqe : x / k * e + e ≤ 2 * k * k := by
      calc x / k * e + e = (x / k + 1) * e := by ring
        _ ≤ (2 * k) * k := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 * k * k := by ring
    rw [hx', Nat.add_mul, Nat.one_mul]
    omega

/-! ### The loop -/

/-- `T` steps. `Y` holds the lanes `a j R` for the current odd `a` and is moved to the next `a`
by adding `E`; `acc` collects bit `s` of every lane; `m` collects `⌊k / b⌋` over the odd `b`. -/
noncomputable def loop (MB E k : ℕ) (T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ × ℕ)
    (fun _ acc _ m => (acc, m))
    (fun _ ih Y acc b m =>
      ih (Nat.add Y E) (Nat.add acc (Nat.land Y MB)) (Nat.add b 2) (Nat.add m (Nat.div k b))) T

lemma loop_zero (MB E k Y acc b m : ℕ) : loop MB E k 0 Y acc b m = (acc, m) := rfl

lemma loop_succ (MB E k T Y acc b m : ℕ) :
    loop MB E k (T + 1) Y acc b m
      = loop MB E k T (Y + E) (acc + (Y &&& MB)) (b + 2) (m + k / b) := rfl

lemma loop_spec (w s k L : ℕ) (hs : s < w) (e : ℕ → ℕ) :
    ∀ (T : ℕ) (y c : ℕ → ℕ) (b m : ℕ),
      (∀ t, t < T → ∀ i, i < L → y i + t * e i < 2 ^ w) →
      loop (pack w (fun _ => 2 ^ s) L) (pack w e L) k T (pack w y L) (pack w c L) b m
        = (pack w (fun i => c i + 2 ^ s * ∑ t ∈ range T, ((y i + t * e i) / 2 ^ s % 2)) L,
           m + ∑ t ∈ range T, k / (b + 2 * t)) := by
  intro T
  induction T with
  | zero =>
    intro y c b m _
    rw [loop_zero]
    simp
  | succ T ih =>
    intro y c b m hyp
    have hy0 : ∀ i, i < L → y i < 2 ^ w := fun i hi => by
      have h := hyp 0 (Nat.succ_pos T) i hi
      simpa using h
    have hmask : ∀ i, i < L → (fun _ : ℕ => 2 ^ s) i < 2 ^ w := fun _ _ =>
      Nat.pow_lt_pow_right (by norm_num) hs
    have hyp' : ∀ t, t < T → ∀ i, i < L → (y i + e i) + t * e i < 2 ^ w := fun t ht i hi => by
      have h := hyp (t + 1) (Nat.succ_lt_succ ht) i hi
      have e1 : y i + (t + 1) * e i = (y i + e i) + t * e i := by ring
      rwa [e1] at h
    have hA : pack w y L &&& pack w (fun _ => 2 ^ s) L
        = pack w (fun i => 2 ^ s * (y i / 2 ^ s % 2)) L := by
      rw [pack_land w y _ L hy0 hmask]
      exact pack_congr w (fun i _ => and_two_pow_eq (y i) s)
    rw [loop_succ, hA, pack_add, pack_add,
      ih (fun i => y i + e i) (fun i => c i + 2 ^ s * (y i / 2 ^ s % 2)) (b + 2) (m + k / b) hyp']
    refine Prod.ext ?_ ?_
    · refine pack_congr w (fun i _ => ?_)
      show c i + 2 ^ s * (y i / 2 ^ s % 2) + 2 ^ s * ∑ t ∈ range T, ((y i + e i + t * e i) / 2 ^ s % 2)
        = c i + 2 ^ s * ∑ t ∈ range (T + 1), ((y i + t * e i) / 2 ^ s % 2)
      rw [Finset.sum_range_succ' (fun t => (y i + t * e i) / 2 ^ s % 2)]
      have e2 : ∀ t, y i + e i + t * e i = y i + (t + 1) * e i := fun t => by ring
      simp only [e2, Nat.zero_mul, Nat.add_zero]
      ring
    · show m + k / b + ∑ t ∈ range T, k / (b + 2 + 2 * t) = m + ∑ t ∈ range (T + 1), k / (b + 2 * t)
      rw [Finset.sum_range_succ' (fun t => k / (b + 2 * t))]
      have e3 : ∀ t, b + 2 + 2 * t = b + 2 * (t + 1) := fun t => by ring
      simp only [e3, Nat.mul_zero, Nat.add_zero]
      ring



/-! ### The computation at one modulus

Lanes of `52` bits; the reciprocal has `38` fractional bits. For `k ≤ 4096` the products
`a j R`, `a < 2k`, `j < k`, `R = ⌊2^38 / k⌋ + 1`, stay below `2^52`, and bit `38` of `a j R` is the
parity of `⌊a j / k⌋`. -/

/-- `k` lanes equal to `1`. -/
def ones (L : ℕ) : ℕ := (2 ^ (52 * L) - 1) / (2 ^ 52 - 1)

lemma ones_eq (L : ℕ) : ones L = pack 52 (fun _ => 1) L := by
  have h := ones_mul 52 L
  unfold ones
  have e : 2 ^ (52 * L) - 1 = pack 52 (fun _ => 1) L * (2 ^ 52 - 1) := by omega
  rw [e, Nat.mul_div_cancel _ (by norm_num)]

/-- The lanes `0, 1, …, k - 1`. -/
def iotaP (k : ℕ) : ℕ := ((k - 1) * 2 ^ (52 * k) - ones (k - 1) * 2 ^ 52) / (2 ^ 52 - 1)

lemma iotaP_eq {k : ℕ} (hk : 1 ≤ k) : iotaP k = pack 52 (fun i => i) k := by
  obtain ⟨L, rfl⟩ : ∃ L, k = L + 1 := ⟨k - 1, by omega⟩
  have h := iota_mul 52 L
  unfold iotaP
  rw [Nat.add_sub_cancel, ones_eq]
  have e : L * 2 ^ (52 * (L + 1)) - pack 52 (fun _ => 1) L * 2 ^ 52
      = pack 52 (fun i => i) (L + 1) * (2 ^ 52 - 1) := by omega
  rw [e, Nat.mul_div_cancel _ (by norm_num)]

/-- The computation at the modulus `k`: the packed parity bits and the first-order sum. -/
noncomputable def run (k : ℕ) : ℕ × ℕ :=
  loop (ones k * 2 ^ 38) (iotaP k * (2 * (2 ^ 38 / k + 1))) k (k / 2)
    (iotaP k * ((k + 1 + k % 2) * (2 ^ 38 / k + 1))) 0 1 0

/-- `N(k)`: the number of pairs `(a, j)`, `a = k + 1 + k % 2 + 2 t` odd in `(k, 2k)`, `j < k`,
with `⌊a j / k⌋` odd. -/
def Ncount (k : ℕ) : ℕ :=
  ∑ i ∈ range k, ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)

lemma run_spec {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 4096) :
    run k = (pack 52 (fun i => 2 ^ 38 *
               ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)) k,
             ∑ t ∈ range (k / 2), k / (1 + 2 * t)) := by
  have hMB : ones k * 2 ^ 38 = pack 52 (fun _ => 2 ^ 38) k := by
    rw [ones_eq, pack_mul]
    exact pack_congr 52 (fun i _ => Nat.one_mul _)
  have hE : iotaP k * (2 * (2 ^ 38 / k + 1)) = pack 52 (fun i => i * (2 * (2 ^ 38 / k + 1))) k := by
    rw [iotaP_eq hk1, pack_mul]
  have hY : iotaP k * ((k + 1 + k % 2) * (2 ^ 38 / k + 1))
      = pack 52 (fun i => i * ((k + 1 + k % 2) * (2 ^ 38 / k + 1))) k := by
    rw [iotaP_eq hk1, pack_mul]
  have h0 : pack 52 (fun _ => 0) k = 0 := by simp [pack]
  have hkR : k * (2 ^ 38 / k + 1) ≤ 2 ^ 38 + k := by
    have h := Nat.mul_div_le (2 ^ 38) k
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hbound : ∀ t, t < k / 2 → ∀ i, i < k →
      i * ((k + 1 + k % 2) * (2 ^ 38 / k + 1)) + t * (i * (2 * (2 ^ 38 / k + 1))) < 2 ^ 52 := by
    intro t ht i hi
    have ha : k + 1 + k % 2 + 2 * t ≤ 2 * k := by omega
    calc i * ((k + 1 + k % 2) * (2 ^ 38 / k + 1)) + t * (i * (2 * (2 ^ 38 / k + 1)))
        = (i * (k + 1 + k % 2 + 2 * t)) * (2 ^ 38 / k + 1) := by ring
      _ ≤ (k * (2 * k)) * (2 ^ 38 / k + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) ha)
      _ = 2 * k * (k * (2 ^ 38 / k + 1)) := by ring
      _ ≤ 2 * k * (2 ^ 38 + k) := Nat.mul_le_mul_left _ hkR
      _ ≤ 2 * 4096 * (2 ^ 38 + 4096) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 52 := by norm_num
  have key := loop_spec 52 38 k k (by norm_num) (fun i => i * (2 * (2 ^ 38 / k + 1))) (k / 2)
    (fun i => i * ((k + 1 + k % 2) * (2 ^ 38 / k + 1))) (fun _ => 0) 1 0 hbound
  rw [h0] at key
  unfold run
  rw [hMB, hE, hY, key]
  refine Prod.ext ?_ ?_
  · refine pack_congr 52 (fun i hi => ?_)
    show 0 + 2 ^ 38 * ∑ t ∈ range (k / 2),
          ((i * ((k + 1 + k % 2) * (2 ^ 38 / k + 1)) + t * (i * (2 * (2 ^ 38 / k + 1)))) / 2 ^ 38 % 2)
        = 2 ^ 38 * ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)
    rw [Nat.zero_add]
    congr 1
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have ht' := Finset.mem_range.mp ht
    have e1 : i * ((k + 1 + k % 2) * (2 ^ 38 / k + 1)) + t * (i * (2 * (2 ^ 38 / k + 1)))
        = ((k + 1 + k % 2 + 2 * t) * i) * (2 ^ 38 / k + 1) := by ring
    have hx : (k + 1 + k % 2 + 2 * t) * i < 2 * k * k := by
      have ha : k + 1 + k % 2 + 2 * t ≤ 2 * k := by omega
      calc (k + 1 + k % 2 + 2 * t) * i ≤ (2 * k) * i := Nat.mul_le_mul_right i ha
        _ < (2 * k) * k := (Nat.mul_lt_mul_left (by omega : 0 < 2 * k)).mpr hi
    have hs : 2 * k ^ 3 + k ^ 2 ≤ 2 ^ 38 := by
      have h3 : k ^ 3 ≤ 4096 ^ 3 := Nat.pow_le_pow_left hk2 3
      have h2 : k ^ 2 ≤ 4096 ^ 2 := Nat.pow_le_pow_left hk2 2
      calc 2 * k ^ 3 + k ^ 2 ≤ 2 * 4096 ^ 3 + 4096 ^ 2 := by omega
        _ ≤ 2 ^ 38 := by norm_num
    rw [e1, recip_div (by omega) hx hs]
  · show 0 + ∑ t ∈ range (k / 2), k / (1 + 2 * t) = ∑ t ∈ range (k / 2), k / (1 + 2 * t)
    rw [Nat.zero_add]

lemma acc_extract {k : ℕ} (hk2 : k ≤ 4096) :
    pack 52 (fun i => 2 ^ 38 * ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)) k
        / 2 ^ 38 % (2 ^ 52 - 1) = Ncount k := by
  have e1 : pack 52 (fun i => 2 ^ 38 * ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)) k
      = pack 52 (fun i => ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)) k * 2 ^ 38 := by
    rw [pack_mul]
    exact pack_congr 52 (fun i _ => Nat.mul_comm _ _)
  have hle : Ncount k ≤ k * (k / 2) := by
    unfold Ncount
    calc ∑ i ∈ range k, ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)
        ≤ ∑ i ∈ range k, ∑ t ∈ range (k / 2), 1 :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun t _ => by omega))
      _ = k * (k / 2) := by simp
  have hlt : Ncount k < 2 ^ 52 - 1 := by
    have h1 : k * (k / 2) ≤ 4096 * 4096 := Nat.mul_le_mul hk2 (by omega)
    have h2 : 4096 * 4096 < 2 ^ 52 - 1 := by norm_num
    omega
  have h := pack_modEq 52 (fun i => ∑ t ∈ range (k / 2), ((k + 1 + k % 2 + 2 * t) * i / k % 2)) k
  rw [e1, Nat.mul_div_cancel _ (by norm_num)]
  unfold Nat.ModEq at h
  rw [h]
  exact Nat.mod_eq_of_lt hlt

/-! ### The theta sum as a count -/

lemma neg_one_pow_eq (m : ℕ) : (-1 : ℤ) ^ m = 1 - 2 * ((m % 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, Nat.even_iff.mp h]
    simp
  · rw [h.neg_one_pow, Nat.odd_iff.mp h]
    norm_num

lemma sum_odd_shift (k : ℕ) (G : ℕ → ℤ) :
    ∑ h ∈ (Ico 1 k).filter (fun h => Odd (h + k)), G h
      = ∑ t ∈ range (k / 2), G (1 + k % 2 + 2 * t) := by
  symm
  refine Finset.sum_nbij' (fun t => 1 + k % 2 + 2 * t) (fun h => (h - 1 - k % 2) / 2) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_range] at ht
    simp only [mem_filter, mem_Ico, Nat.odd_iff]
    omega
  · intro h hh
    simp only [mem_filter, mem_Ico, Nat.odd_iff] at hh
    simp only [mem_range]
    omega
  · intro t ht
    simp only [mem_range] at ht
    show (1 + k % 2 + 2 * t - 1 - k % 2) / 2 = t
    omega
  · intro h hh
    simp only [mem_filter, mem_Ico, Nat.odd_iff] at hh
    show 1 + k % 2 + 2 * ((h - 1 - k % 2) / 2) = h
    omega
  · intro t _
    rfl

lemma sum_odd (k : ℕ) (G : ℕ → ℤ) :
    ∑ a ∈ (Ico 1 k).filter Odd, G a = ∑ t ∈ range (k / 2), G (1 + 2 * t) := by
  symm
  refine Finset.sum_nbij' (fun t => 1 + 2 * t) (fun a => (a - 1) / 2) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_range] at ht
    simp only [mem_filter, mem_Ico, Nat.odd_iff]
    omega
  · intro a ha
    simp only [mem_filter, mem_Ico, Nat.odd_iff] at ha
    simp only [mem_range]
    omega
  · intro t ht
    show (1 + 2 * t - 1) / 2 = t
    omega
  · intro a ha
    simp only [mem_filter, mem_Ico, Nat.odd_iff] at ha
    show 1 + 2 * ((a - 1) / 2) = a
    omega
  · intro t _
    rfl



open OMA.S_theta_sum_odd_part_positive_for_every_modulus in
/-- `A(k) = 2 N(k) - ⌊k/2⌋ (k - 1)`, written with the sums of the statement. -/
lemma A_count {k : ℕ} (hk : 1 ≤ k) :
    ∑ h ∈ (Ico 1 k).filter (fun h => Odd (h + k)), ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k)
      = 2 * (Ncount k : ℤ) - ((k / 2 : ℕ) : ℤ) * ((k : ℤ) - 1) := by
  have hrow : ∀ h : ℕ, ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k)
      = 2 * ((∑ j ∈ range k, ((h + k) * j / k % 2) : ℕ) : ℤ) - ((k : ℤ) - 1) := by
    intro h
    have e := OMA.R_theta_sum_odd_part_positive_for_every_modulus_R3.S_eq_neg_row h k hk
    unfold S at e
    rw [e]
    have e2 : ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ ((h + k) * j / k)
        = ((k : ℤ) - 1) - 2 * ((∑ j ∈ Ico 1 k, ((h + k) * j / k % 2) : ℕ) : ℤ) := by
      rw [Finset.sum_congr rfl (fun j _ => neg_one_pow_eq ((h + k) * j / k)),
        Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, ← Finset.mul_sum, Nat.cast_sum]
      simp [Nat.cast_sub hk]
    have e3 : ∑ j ∈ range k, ((h + k) * j / k % 2) = ∑ j ∈ Ico 1 k, ((h + k) * j / k % 2) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp
    rw [e2, e3]
    ring
  have hswap : ∑ t ∈ range (k / 2),
      ((∑ j ∈ range k, ((1 + k % 2 + 2 * t + k) * j / k % 2) : ℕ) : ℤ) = (Ncount k : ℤ) := by
    unfold Ncount
    rw [← Nat.cast_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun t _ => ?_))
    rw [show 1 + k % 2 + 2 * t + k = k + 1 + k % 2 + 2 * t by ring]
  rw [Finset.sum_congr rfl (fun h _ => hrow h),
    sum_odd_shift k (fun h => 2 * ((∑ j ∈ range k, ((h + k) * j / k % 2) : ℕ) : ℤ) - ((k : ℤ) - 1)),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum, hswap]
  simp

lemma M_eq (k : ℕ) : ∑ a ∈ (Ico 1 k).filter Odd, ((k / a : ℕ) : ℤ)
    = ((∑ t ∈ range (k / 2), k / (1 + 2 * t) : ℕ) : ℤ) := by
  rw [sum_odd k (fun a => ((k / a : ℕ) : ℤ)), Nat.cast_sum]

/-! ### The check -/

/-- The check at `k`: `M(k) + 2 ⌊k/2⌋ (k - 1) ≤ 4 N(k)`, that is `M(k) ≤ 2 A(k)`. -/
noncomputable def good (k : ℕ) : Bool :=
  Prod.rec (motive := fun _ => Bool)
    (fun acc m => Nat.ble (Nat.add m (Nat.mul 2 (Nat.mul (Nat.div k 2) (Nat.sub k 1))))
      (Nat.mul 4 (Nat.mod (Nat.div acc (2 ^ 38)) (2 ^ 52 - 1)))) (run k)

lemma good_iff (k : ℕ) : good k = true ↔
    (run k).2 + 2 * (k / 2 * (k - 1)) ≤ 4 * ((run k).1 / 2 ^ 38 % (2 ^ 52 - 1)) := by
  unfold good
  rcases run k with ⟨acc, m⟩
  show Nat.ble (m + 2 * (k / 2 * (k - 1))) (4 * (acc / 2 ^ 38 % (2 ^ 52 - 1))) = true ↔ _
  rw [Nat.ble_eq]

lemma good_sound {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 4096) (h : good k = true) :
    ∑ a ∈ (Ico 1 k).filter Odd, ((k / a : ℕ) : ℤ) ≤
      2 * ∑ h ∈ (Ico 1 k).filter (fun h => Odd (h + k)),
        ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k) := by
  rw [good_iff, run_spec hk1 hk2, acc_extract hk2] at h
  rw [M_eq, A_count hk1]
  have h' := (Nat.cast_le (α := ℤ)).mpr h
  push_cast [Nat.cast_sub hk1] at h' ⊢
  linarith

/-- The check on `c` consecutive moduli from `k` on. -/
noncomputable def goodRange (c : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih k => cond (good k) (ih (Nat.succ k)) false) c

lemma goodRange_succ (c k : ℕ) :
    goodRange (c + 1) k = cond (good k) (goodRange c (k + 1)) false := rfl

lemma goodRange_sound : ∀ (c lo : ℕ), goodRange c lo = true →
    ∀ k, lo ≤ k → k < lo + c → good k = true := by
  intro c
  induction c with
  | zero => intro lo _ k h1 h2; omega
  | succ c ih =>
    intro lo h k h1 h2
    rw [goodRange_succ] at h
    cases hg : good lo with
    | false => rw [hg] at h; exact absurd h (by simp)
    | true =>
      rw [hg] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hg
      · exact ih (lo + 1) h k hlt (by omega)

/-- The inequality of `H1` at `k`. -/
def Holds (k : ℕ) : Prop :=
  ∑ a ∈ (Ico 1 k).filter Odd, ((k / a : ℕ) : ℤ) ≤
    2 * ∑ h ∈ (Ico 1 k).filter (fun h => Odd (h + k)),
      ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k)

/-- A checked block of moduli. -/
lemma block {c lo hi : ℕ} (h : goodRange c lo = true) (e : lo + c = hi) (h1 : 1 ≤ lo)
    (h2 : hi ≤ 4097) : ∀ k, lo ≤ k → k < hi → Holds k := by
  intro k hk1 hk2
  exact good_sound (by omega) (by omega) (goodRange_sound c lo h k hk1 (by omega))

lemma join {a b c : ℕ} (h1 : ∀ k, a ≤ k → k < b → Holds k) (h2 : ∀ k, b ≤ k → k < c → Holds k) :
    ∀ k, a ≤ k → k < c → Holds k := by
  intro k hk1 hk2
  rcases Nat.lt_or_ge k b with h | h
  · exact h1 k hk1 h
  · exact h2 k h hk2

/-- `Holds k` for every `2 ≤ k < n`. -/
def Upto (n : ℕ) : Prop := ∀ k, 2 ≤ k → k < n → Holds k

lemma upto_two : Upto 2 := fun k h1 h2 => absurd h2 (by omega)

/-- One more checked block of moduli. -/
lemma extend {lo hi : ℕ} (c : ℕ) (prev : Upto lo) (h : goodRange c lo = true)
    (e : lo + c = hi := by decide) (h2 : hi ≤ 4097 := by decide) (h1 : 1 ≤ lo := by decide) :
    Upto hi := by
  intro k hk1 hk2
  rcases Nat.lt_or_ge k lo with hlt | hge
  · exact prev k hk1 hlt
  · exact good_sound (by omega) (by omega) (goodRange_sound c lo h k hge (by omega))

/-! ### The blocks

Every modulus `2 ≤ k < 4096`, in 1670 blocks, each evaluated by the kernel. The blocks are definitions
of type `PLift (Upto n)` and not theorems, so that Lean handles them one after another: the
kernel keeps the intermediate numbers of a block until the block is done (about `10 k²` bytes
for the modulus `k`), and theorems would be checked side by side. -/

def b378 : PLift (Upto 378) := ⟨extend 376 upto_two (by decide +kernel)⟩
def b476 : PLift (Upto 476) := ⟨extend 98 b378.down (by decide +kernel)⟩
def b545 : PLift (Upto 545) := ⟨extend 69 b476.down (by decide +kernel)⟩
def b599 : PLift (Upto 599) := ⟨extend 54 b545.down (by decide +kernel)⟩
def b645 : PLift (Upto 645) := ⟨extend 46 b599.down (by decide +kernel)⟩
def b685 : PLift (Upto 685) := ⟨extend 40 b645.down (by decide +kernel)⟩
def b721 : PLift (Upto 721) := ⟨extend 36 b685.down (by decide +kernel)⟩
def b754 : PLift (Upto 754) := ⟨extend 33 b721.down (by decide +kernel)⟩
def b784 : PLift (Upto 784) := ⟨extend 30 b754.down (by decide +kernel)⟩
def b812 : PLift (Upto 812) := ⟨extend 28 b784.down (by decide +kernel)⟩
def b838 : PLift (Upto 838) := ⟨extend 26 b812.down (by decide +kernel)⟩
def b862 : PLift (Upto 862) := ⟨extend 24 b838.down (by decide +kernel)⟩
def b885 : PLift (Upto 885) := ⟨extend 23 b862.down (by decide +kernel)⟩
def b907 : PLift (Upto 907) := ⟨extend 22 b885.down (by decide +kernel)⟩
def b928 : PLift (Upto 928) := ⟨extend 21 b907.down (by decide +kernel)⟩
def b948 : PLift (Upto 948) := ⟨extend 20 b928.down (by decide +kernel)⟩
def b967 : PLift (Upto 967) := ⟨extend 19 b948.down (by decide +kernel)⟩
def b985 : PLift (Upto 985) := ⟨extend 18 b967.down (by decide +kernel)⟩
def b1003 : PLift (Upto 1003) := ⟨extend 18 b985.down (by decide +kernel)⟩
def b1020 : PLift (Upto 1020) := ⟨extend 17 b1003.down (by decide +kernel)⟩
def b1037 : PLift (Upto 1037) := ⟨extend 17 b1020.down (by decide +kernel)⟩
def b1053 : PLift (Upto 1053) := ⟨extend 16 b1037.down (by decide +kernel)⟩
def b1069 : PLift (Upto 1069) := ⟨extend 16 b1053.down (by decide +kernel)⟩
def b1084 : PLift (Upto 1084) := ⟨extend 15 b1069.down (by decide +kernel)⟩
def b1099 : PLift (Upto 1099) := ⟨extend 15 b1084.down (by decide +kernel)⟩
def b1113 : PLift (Upto 1113) := ⟨extend 14 b1099.down (by decide +kernel)⟩
def b1127 : PLift (Upto 1127) := ⟨extend 14 b1113.down (by decide +kernel)⟩
def b1141 : PLift (Upto 1141) := ⟨extend 14 b1127.down (by decide +kernel)⟩
def b1154 : PLift (Upto 1154) := ⟨extend 13 b1141.down (by decide +kernel)⟩
def b1167 : PLift (Upto 1167) := ⟨extend 13 b1154.down (by decide +kernel)⟩
def b1180 : PLift (Upto 1180) := ⟨extend 13 b1167.down (by decide +kernel)⟩
def b1192 : PLift (Upto 1192) := ⟨extend 12 b1180.down (by decide +kernel)⟩
def b1204 : PLift (Upto 1204) := ⟨extend 12 b1192.down (by decide +kernel)⟩
def b1216 : PLift (Upto 1216) := ⟨extend 12 b1204.down (by decide +kernel)⟩
def b1228 : PLift (Upto 1228) := ⟨extend 12 b1216.down (by decide +kernel)⟩
def b1239 : PLift (Upto 1239) := ⟨extend 11 b1228.down (by decide +kernel)⟩
def b1250 : PLift (Upto 1250) := ⟨extend 11 b1239.down (by decide +kernel)⟩
def b1261 : PLift (Upto 1261) := ⟨extend 11 b1250.down (by decide +kernel)⟩
def b1272 : PLift (Upto 1272) := ⟨extend 11 b1261.down (by decide +kernel)⟩
def b1283 : PLift (Upto 1283) := ⟨extend 11 b1272.down (by decide +kernel)⟩
def b1293 : PLift (Upto 1293) := ⟨extend 10 b1283.down (by decide +kernel)⟩
def b1303 : PLift (Upto 1303) := ⟨extend 10 b1293.down (by decide +kernel)⟩
def b1313 : PLift (Upto 1313) := ⟨extend 10 b1303.down (by decide +kernel)⟩
def b1323 : PLift (Upto 1323) := ⟨extend 10 b1313.down (by decide +kernel)⟩
def b1333 : PLift (Upto 1333) := ⟨extend 10 b1323.down (by decide +kernel)⟩
def b1343 : PLift (Upto 1343) := ⟨extend 10 b1333.down (by decide +kernel)⟩
def b1352 : PLift (Upto 1352) := ⟨extend 9 b1343.down (by decide +kernel)⟩
def b1361 : PLift (Upto 1361) := ⟨extend 9 b1352.down (by decide +kernel)⟩
def b1370 : PLift (Upto 1370) := ⟨extend 9 b1361.down (by decide +kernel)⟩
def b1379 : PLift (Upto 1379) := ⟨extend 9 b1370.down (by decide +kernel)⟩
def b1388 : PLift (Upto 1388) := ⟨extend 9 b1379.down (by decide +kernel)⟩
def b1397 : PLift (Upto 1397) := ⟨extend 9 b1388.down (by decide +kernel)⟩
def b1406 : PLift (Upto 1406) := ⟨extend 9 b1397.down (by decide +kernel)⟩
def b1415 : PLift (Upto 1415) := ⟨extend 9 b1406.down (by decide +kernel)⟩
def b1423 : PLift (Upto 1423) := ⟨extend 8 b1415.down (by decide +kernel)⟩
def b1431 : PLift (Upto 1431) := ⟨extend 8 b1423.down (by decide +kernel)⟩
def b1439 : PLift (Upto 1439) := ⟨extend 8 b1431.down (by decide +kernel)⟩
def b1447 : PLift (Upto 1447) := ⟨extend 8 b1439.down (by decide +kernel)⟩
def b1455 : PLift (Upto 1455) := ⟨extend 8 b1447.down (by decide +kernel)⟩
def b1463 : PLift (Upto 1463) := ⟨extend 8 b1455.down (by decide +kernel)⟩
def b1471 : PLift (Upto 1471) := ⟨extend 8 b1463.down (by decide +kernel)⟩
def b1479 : PLift (Upto 1479) := ⟨extend 8 b1471.down (by decide +kernel)⟩
def b1487 : PLift (Upto 1487) := ⟨extend 8 b1479.down (by decide +kernel)⟩
def b1495 : PLift (Upto 1495) := ⟨extend 8 b1487.down (by decide +kernel)⟩
def b1503 : PLift (Upto 1503) := ⟨extend 8 b1495.down (by decide +kernel)⟩
def b1510 : PLift (Upto 1510) := ⟨extend 7 b1503.down (by decide +kernel)⟩
def b1517 : PLift (Upto 1517) := ⟨extend 7 b1510.down (by decide +kernel)⟩
def b1524 : PLift (Upto 1524) := ⟨extend 7 b1517.down (by decide +kernel)⟩
def b1531 : PLift (Upto 1531) := ⟨extend 7 b1524.down (by decide +kernel)⟩
def b1538 : PLift (Upto 1538) := ⟨extend 7 b1531.down (by decide +kernel)⟩
def b1545 : PLift (Upto 1545) := ⟨extend 7 b1538.down (by decide +kernel)⟩
def b1552 : PLift (Upto 1552) := ⟨extend 7 b1545.down (by decide +kernel)⟩
def b1559 : PLift (Upto 1559) := ⟨extend 7 b1552.down (by decide +kernel)⟩
def b1566 : PLift (Upto 1566) := ⟨extend 7 b1559.down (by decide +kernel)⟩
def b1573 : PLift (Upto 1573) := ⟨extend 7 b1566.down (by decide +kernel)⟩
def b1580 : PLift (Upto 1580) := ⟨extend 7 b1573.down (by decide +kernel)⟩
def b1587 : PLift (Upto 1587) := ⟨extend 7 b1580.down (by decide +kernel)⟩
def b1594 : PLift (Upto 1594) := ⟨extend 7 b1587.down (by decide +kernel)⟩
def b1601 : PLift (Upto 1601) := ⟨extend 7 b1594.down (by decide +kernel)⟩
def b1607 : PLift (Upto 1607) := ⟨extend 6 b1601.down (by decide +kernel)⟩
def b1613 : PLift (Upto 1613) := ⟨extend 6 b1607.down (by decide +kernel)⟩
def b1619 : PLift (Upto 1619) := ⟨extend 6 b1613.down (by decide +kernel)⟩
def b1625 : PLift (Upto 1625) := ⟨extend 6 b1619.down (by decide +kernel)⟩
def b1631 : PLift (Upto 1631) := ⟨extend 6 b1625.down (by decide +kernel)⟩
def b1637 : PLift (Upto 1637) := ⟨extend 6 b1631.down (by decide +kernel)⟩
def b1643 : PLift (Upto 1643) := ⟨extend 6 b1637.down (by decide +kernel)⟩
def b1649 : PLift (Upto 1649) := ⟨extend 6 b1643.down (by decide +kernel)⟩
def b1655 : PLift (Upto 1655) := ⟨extend 6 b1649.down (by decide +kernel)⟩
def b1661 : PLift (Upto 1661) := ⟨extend 6 b1655.down (by decide +kernel)⟩
def b1667 : PLift (Upto 1667) := ⟨extend 6 b1661.down (by decide +kernel)⟩
def b1673 : PLift (Upto 1673) := ⟨extend 6 b1667.down (by decide +kernel)⟩
def b1679 : PLift (Upto 1679) := ⟨extend 6 b1673.down (by decide +kernel)⟩
def b1685 : PLift (Upto 1685) := ⟨extend 6 b1679.down (by decide +kernel)⟩
def b1691 : PLift (Upto 1691) := ⟨extend 6 b1685.down (by decide +kernel)⟩
def b1697 : PLift (Upto 1697) := ⟨extend 6 b1691.down (by decide +kernel)⟩
def b1703 : PLift (Upto 1703) := ⟨extend 6 b1697.down (by decide +kernel)⟩
def b1709 : PLift (Upto 1709) := ⟨extend 6 b1703.down (by decide +kernel)⟩
def b1715 : PLift (Upto 1715) := ⟨extend 6 b1709.down (by decide +kernel)⟩
def b1721 : PLift (Upto 1721) := ⟨extend 6 b1715.down (by decide +kernel)⟩
def b1727 : PLift (Upto 1727) := ⟨extend 6 b1721.down (by decide +kernel)⟩
def b1733 : PLift (Upto 1733) := ⟨extend 6 b1727.down (by decide +kernel)⟩
def b1738 : PLift (Upto 1738) := ⟨extend 5 b1733.down (by decide +kernel)⟩
def b1743 : PLift (Upto 1743) := ⟨extend 5 b1738.down (by decide +kernel)⟩
def b1748 : PLift (Upto 1748) := ⟨extend 5 b1743.down (by decide +kernel)⟩
def b1753 : PLift (Upto 1753) := ⟨extend 5 b1748.down (by decide +kernel)⟩
def b1758 : PLift (Upto 1758) := ⟨extend 5 b1753.down (by decide +kernel)⟩
def b1763 : PLift (Upto 1763) := ⟨extend 5 b1758.down (by decide +kernel)⟩
def b1768 : PLift (Upto 1768) := ⟨extend 5 b1763.down (by decide +kernel)⟩
def b1773 : PLift (Upto 1773) := ⟨extend 5 b1768.down (by decide +kernel)⟩
def b1778 : PLift (Upto 1778) := ⟨extend 5 b1773.down (by decide +kernel)⟩
def b1783 : PLift (Upto 1783) := ⟨extend 5 b1778.down (by decide +kernel)⟩
def b1788 : PLift (Upto 1788) := ⟨extend 5 b1783.down (by decide +kernel)⟩
def b1793 : PLift (Upto 1793) := ⟨extend 5 b1788.down (by decide +kernel)⟩
def b1798 : PLift (Upto 1798) := ⟨extend 5 b1793.down (by decide +kernel)⟩
def b1803 : PLift (Upto 1803) := ⟨extend 5 b1798.down (by decide +kernel)⟩
def b1808 : PLift (Upto 1808) := ⟨extend 5 b1803.down (by decide +kernel)⟩
def b1813 : PLift (Upto 1813) := ⟨extend 5 b1808.down (by decide +kernel)⟩
def b1818 : PLift (Upto 1818) := ⟨extend 5 b1813.down (by decide +kernel)⟩
def b1823 : PLift (Upto 1823) := ⟨extend 5 b1818.down (by decide +kernel)⟩
def b1828 : PLift (Upto 1828) := ⟨extend 5 b1823.down (by decide +kernel)⟩
def b1833 : PLift (Upto 1833) := ⟨extend 5 b1828.down (by decide +kernel)⟩
def b1838 : PLift (Upto 1838) := ⟨extend 5 b1833.down (by decide +kernel)⟩
def b1843 : PLift (Upto 1843) := ⟨extend 5 b1838.down (by decide +kernel)⟩
def b1848 : PLift (Upto 1848) := ⟨extend 5 b1843.down (by decide +kernel)⟩
def b1853 : PLift (Upto 1853) := ⟨extend 5 b1848.down (by decide +kernel)⟩
def b1858 : PLift (Upto 1858) := ⟨extend 5 b1853.down (by decide +kernel)⟩
def b1863 : PLift (Upto 1863) := ⟨extend 5 b1858.down (by decide +kernel)⟩
def b1868 : PLift (Upto 1868) := ⟨extend 5 b1863.down (by decide +kernel)⟩
def b1873 : PLift (Upto 1873) := ⟨extend 5 b1868.down (by decide +kernel)⟩
def b1878 : PLift (Upto 1878) := ⟨extend 5 b1873.down (by decide +kernel)⟩
def b1883 : PLift (Upto 1883) := ⟨extend 5 b1878.down (by decide +kernel)⟩
def b1888 : PLift (Upto 1888) := ⟨extend 5 b1883.down (by decide +kernel)⟩
def b1893 : PLift (Upto 1893) := ⟨extend 5 b1888.down (by decide +kernel)⟩
def b1898 : PLift (Upto 1898) := ⟨extend 5 b1893.down (by decide +kernel)⟩
def b1902 : PLift (Upto 1902) := ⟨extend 4 b1898.down (by decide +kernel)⟩
def b1906 : PLift (Upto 1906) := ⟨extend 4 b1902.down (by decide +kernel)⟩
def b1910 : PLift (Upto 1910) := ⟨extend 4 b1906.down (by decide +kernel)⟩
def b1914 : PLift (Upto 1914) := ⟨extend 4 b1910.down (by decide +kernel)⟩
def b1918 : PLift (Upto 1918) := ⟨extend 4 b1914.down (by decide +kernel)⟩
def b1922 : PLift (Upto 1922) := ⟨extend 4 b1918.down (by decide +kernel)⟩
def b1926 : PLift (Upto 1926) := ⟨extend 4 b1922.down (by decide +kernel)⟩
def b1930 : PLift (Upto 1930) := ⟨extend 4 b1926.down (by decide +kernel)⟩
def b1934 : PLift (Upto 1934) := ⟨extend 4 b1930.down (by decide +kernel)⟩
def b1938 : PLift (Upto 1938) := ⟨extend 4 b1934.down (by decide +kernel)⟩
def b1942 : PLift (Upto 1942) := ⟨extend 4 b1938.down (by decide +kernel)⟩
def b1946 : PLift (Upto 1946) := ⟨extend 4 b1942.down (by decide +kernel)⟩
def b1950 : PLift (Upto 1950) := ⟨extend 4 b1946.down (by decide +kernel)⟩
def b1954 : PLift (Upto 1954) := ⟨extend 4 b1950.down (by decide +kernel)⟩
def b1958 : PLift (Upto 1958) := ⟨extend 4 b1954.down (by decide +kernel)⟩
def b1962 : PLift (Upto 1962) := ⟨extend 4 b1958.down (by decide +kernel)⟩
def b1966 : PLift (Upto 1966) := ⟨extend 4 b1962.down (by decide +kernel)⟩
def b1970 : PLift (Upto 1970) := ⟨extend 4 b1966.down (by decide +kernel)⟩
def b1974 : PLift (Upto 1974) := ⟨extend 4 b1970.down (by decide +kernel)⟩
def b1978 : PLift (Upto 1978) := ⟨extend 4 b1974.down (by decide +kernel)⟩
def b1982 : PLift (Upto 1982) := ⟨extend 4 b1978.down (by decide +kernel)⟩
def b1986 : PLift (Upto 1986) := ⟨extend 4 b1982.down (by decide +kernel)⟩
def b1990 : PLift (Upto 1990) := ⟨extend 4 b1986.down (by decide +kernel)⟩
def b1994 : PLift (Upto 1994) := ⟨extend 4 b1990.down (by decide +kernel)⟩
def b1998 : PLift (Upto 1998) := ⟨extend 4 b1994.down (by decide +kernel)⟩
def b2002 : PLift (Upto 2002) := ⟨extend 4 b1998.down (by decide +kernel)⟩
def b2006 : PLift (Upto 2006) := ⟨extend 4 b2002.down (by decide +kernel)⟩
def b2010 : PLift (Upto 2010) := ⟨extend 4 b2006.down (by decide +kernel)⟩
def b2014 : PLift (Upto 2014) := ⟨extend 4 b2010.down (by decide +kernel)⟩
def b2018 : PLift (Upto 2018) := ⟨extend 4 b2014.down (by decide +kernel)⟩
def b2022 : PLift (Upto 2022) := ⟨extend 4 b2018.down (by decide +kernel)⟩
def b2026 : PLift (Upto 2026) := ⟨extend 4 b2022.down (by decide +kernel)⟩
def b2030 : PLift (Upto 2030) := ⟨extend 4 b2026.down (by decide +kernel)⟩
def b2034 : PLift (Upto 2034) := ⟨extend 4 b2030.down (by decide +kernel)⟩
def b2038 : PLift (Upto 2038) := ⟨extend 4 b2034.down (by decide +kernel)⟩
def b2042 : PLift (Upto 2042) := ⟨extend 4 b2038.down (by decide +kernel)⟩
def b2046 : PLift (Upto 2046) := ⟨extend 4 b2042.down (by decide +kernel)⟩
def b2050 : PLift (Upto 2050) := ⟨extend 4 b2046.down (by decide +kernel)⟩
def b2054 : PLift (Upto 2054) := ⟨extend 4 b2050.down (by decide +kernel)⟩
def b2058 : PLift (Upto 2058) := ⟨extend 4 b2054.down (by decide +kernel)⟩
def b2062 : PLift (Upto 2062) := ⟨extend 4 b2058.down (by decide +kernel)⟩
def b2066 : PLift (Upto 2066) := ⟨extend 4 b2062.down (by decide +kernel)⟩
def b2070 : PLift (Upto 2070) := ⟨extend 4 b2066.down (by decide +kernel)⟩
def b2074 : PLift (Upto 2074) := ⟨extend 4 b2070.down (by decide +kernel)⟩
def b2078 : PLift (Upto 2078) := ⟨extend 4 b2074.down (by decide +kernel)⟩
def b2082 : PLift (Upto 2082) := ⟨extend 4 b2078.down (by decide +kernel)⟩
def b2086 : PLift (Upto 2086) := ⟨extend 4 b2082.down (by decide +kernel)⟩
def b2090 : PLift (Upto 2090) := ⟨extend 4 b2086.down (by decide +kernel)⟩
def b2094 : PLift (Upto 2094) := ⟨extend 4 b2090.down (by decide +kernel)⟩
def b2098 : PLift (Upto 2098) := ⟨extend 4 b2094.down (by decide +kernel)⟩
def b2102 : PLift (Upto 2102) := ⟨extend 4 b2098.down (by decide +kernel)⟩
def b2106 : PLift (Upto 2106) := ⟨extend 4 b2102.down (by decide +kernel)⟩
def b2110 : PLift (Upto 2110) := ⟨extend 4 b2106.down (by decide +kernel)⟩
def b2114 : PLift (Upto 2114) := ⟨extend 4 b2110.down (by decide +kernel)⟩
def b2118 : PLift (Upto 2118) := ⟨extend 4 b2114.down (by decide +kernel)⟩
def b2122 : PLift (Upto 2122) := ⟨extend 4 b2118.down (by decide +kernel)⟩
def b2125 : PLift (Upto 2125) := ⟨extend 3 b2122.down (by decide +kernel)⟩
def b2128 : PLift (Upto 2128) := ⟨extend 3 b2125.down (by decide +kernel)⟩
def b2131 : PLift (Upto 2131) := ⟨extend 3 b2128.down (by decide +kernel)⟩
def b2134 : PLift (Upto 2134) := ⟨extend 3 b2131.down (by decide +kernel)⟩
def b2137 : PLift (Upto 2137) := ⟨extend 3 b2134.down (by decide +kernel)⟩
def b2140 : PLift (Upto 2140) := ⟨extend 3 b2137.down (by decide +kernel)⟩
def b2143 : PLift (Upto 2143) := ⟨extend 3 b2140.down (by decide +kernel)⟩
def b2146 : PLift (Upto 2146) := ⟨extend 3 b2143.down (by decide +kernel)⟩
def b2149 : PLift (Upto 2149) := ⟨extend 3 b2146.down (by decide +kernel)⟩
def b2152 : PLift (Upto 2152) := ⟨extend 3 b2149.down (by decide +kernel)⟩
def b2155 : PLift (Upto 2155) := ⟨extend 3 b2152.down (by decide +kernel)⟩
def b2158 : PLift (Upto 2158) := ⟨extend 3 b2155.down (by decide +kernel)⟩
def b2161 : PLift (Upto 2161) := ⟨extend 3 b2158.down (by decide +kernel)⟩
def b2164 : PLift (Upto 2164) := ⟨extend 3 b2161.down (by decide +kernel)⟩
def b2167 : PLift (Upto 2167) := ⟨extend 3 b2164.down (by decide +kernel)⟩
def b2170 : PLift (Upto 2170) := ⟨extend 3 b2167.down (by decide +kernel)⟩
def b2173 : PLift (Upto 2173) := ⟨extend 3 b2170.down (by decide +kernel)⟩
def b2176 : PLift (Upto 2176) := ⟨extend 3 b2173.down (by decide +kernel)⟩
def b2179 : PLift (Upto 2179) := ⟨extend 3 b2176.down (by decide +kernel)⟩
def b2182 : PLift (Upto 2182) := ⟨extend 3 b2179.down (by decide +kernel)⟩
def b2185 : PLift (Upto 2185) := ⟨extend 3 b2182.down (by decide +kernel)⟩
def b2188 : PLift (Upto 2188) := ⟨extend 3 b2185.down (by decide +kernel)⟩
def b2191 : PLift (Upto 2191) := ⟨extend 3 b2188.down (by decide +kernel)⟩
def b2194 : PLift (Upto 2194) := ⟨extend 3 b2191.down (by decide +kernel)⟩
def b2197 : PLift (Upto 2197) := ⟨extend 3 b2194.down (by decide +kernel)⟩
def b2200 : PLift (Upto 2200) := ⟨extend 3 b2197.down (by decide +kernel)⟩
def b2203 : PLift (Upto 2203) := ⟨extend 3 b2200.down (by decide +kernel)⟩
def b2206 : PLift (Upto 2206) := ⟨extend 3 b2203.down (by decide +kernel)⟩
def b2209 : PLift (Upto 2209) := ⟨extend 3 b2206.down (by decide +kernel)⟩
def b2212 : PLift (Upto 2212) := ⟨extend 3 b2209.down (by decide +kernel)⟩
def b2215 : PLift (Upto 2215) := ⟨extend 3 b2212.down (by decide +kernel)⟩
def b2218 : PLift (Upto 2218) := ⟨extend 3 b2215.down (by decide +kernel)⟩
def b2221 : PLift (Upto 2221) := ⟨extend 3 b2218.down (by decide +kernel)⟩
def b2224 : PLift (Upto 2224) := ⟨extend 3 b2221.down (by decide +kernel)⟩
def b2227 : PLift (Upto 2227) := ⟨extend 3 b2224.down (by decide +kernel)⟩
def b2230 : PLift (Upto 2230) := ⟨extend 3 b2227.down (by decide +kernel)⟩
def b2233 : PLift (Upto 2233) := ⟨extend 3 b2230.down (by decide +kernel)⟩
def b2236 : PLift (Upto 2236) := ⟨extend 3 b2233.down (by decide +kernel)⟩
def b2239 : PLift (Upto 2239) := ⟨extend 3 b2236.down (by decide +kernel)⟩
def b2242 : PLift (Upto 2242) := ⟨extend 3 b2239.down (by decide +kernel)⟩
def b2245 : PLift (Upto 2245) := ⟨extend 3 b2242.down (by decide +kernel)⟩
def b2248 : PLift (Upto 2248) := ⟨extend 3 b2245.down (by decide +kernel)⟩
def b2251 : PLift (Upto 2251) := ⟨extend 3 b2248.down (by decide +kernel)⟩
def b2254 : PLift (Upto 2254) := ⟨extend 3 b2251.down (by decide +kernel)⟩
def b2257 : PLift (Upto 2257) := ⟨extend 3 b2254.down (by decide +kernel)⟩
def b2260 : PLift (Upto 2260) := ⟨extend 3 b2257.down (by decide +kernel)⟩
def b2263 : PLift (Upto 2263) := ⟨extend 3 b2260.down (by decide +kernel)⟩
def b2266 : PLift (Upto 2266) := ⟨extend 3 b2263.down (by decide +kernel)⟩
def b2269 : PLift (Upto 2269) := ⟨extend 3 b2266.down (by decide +kernel)⟩
def b2272 : PLift (Upto 2272) := ⟨extend 3 b2269.down (by decide +kernel)⟩
def b2275 : PLift (Upto 2275) := ⟨extend 3 b2272.down (by decide +kernel)⟩
def b2278 : PLift (Upto 2278) := ⟨extend 3 b2275.down (by decide +kernel)⟩
def b2281 : PLift (Upto 2281) := ⟨extend 3 b2278.down (by decide +kernel)⟩
def b2284 : PLift (Upto 2284) := ⟨extend 3 b2281.down (by decide +kernel)⟩
def b2287 : PLift (Upto 2287) := ⟨extend 3 b2284.down (by decide +kernel)⟩
def b2290 : PLift (Upto 2290) := ⟨extend 3 b2287.down (by decide +kernel)⟩
def b2293 : PLift (Upto 2293) := ⟨extend 3 b2290.down (by decide +kernel)⟩
def b2296 : PLift (Upto 2296) := ⟨extend 3 b2293.down (by decide +kernel)⟩
def b2299 : PLift (Upto 2299) := ⟨extend 3 b2296.down (by decide +kernel)⟩
def b2302 : PLift (Upto 2302) := ⟨extend 3 b2299.down (by decide +kernel)⟩
def b2305 : PLift (Upto 2305) := ⟨extend 3 b2302.down (by decide +kernel)⟩
def b2308 : PLift (Upto 2308) := ⟨extend 3 b2305.down (by decide +kernel)⟩
def b2311 : PLift (Upto 2311) := ⟨extend 3 b2308.down (by decide +kernel)⟩
def b2314 : PLift (Upto 2314) := ⟨extend 3 b2311.down (by decide +kernel)⟩
def b2317 : PLift (Upto 2317) := ⟨extend 3 b2314.down (by decide +kernel)⟩
def b2320 : PLift (Upto 2320) := ⟨extend 3 b2317.down (by decide +kernel)⟩
def b2323 : PLift (Upto 2323) := ⟨extend 3 b2320.down (by decide +kernel)⟩
def b2326 : PLift (Upto 2326) := ⟨extend 3 b2323.down (by decide +kernel)⟩
def b2329 : PLift (Upto 2329) := ⟨extend 3 b2326.down (by decide +kernel)⟩
def b2332 : PLift (Upto 2332) := ⟨extend 3 b2329.down (by decide +kernel)⟩
def b2335 : PLift (Upto 2335) := ⟨extend 3 b2332.down (by decide +kernel)⟩
def b2338 : PLift (Upto 2338) := ⟨extend 3 b2335.down (by decide +kernel)⟩
def b2341 : PLift (Upto 2341) := ⟨extend 3 b2338.down (by decide +kernel)⟩
def b2344 : PLift (Upto 2344) := ⟨extend 3 b2341.down (by decide +kernel)⟩
def b2347 : PLift (Upto 2347) := ⟨extend 3 b2344.down (by decide +kernel)⟩
def b2350 : PLift (Upto 2350) := ⟨extend 3 b2347.down (by decide +kernel)⟩
def b2353 : PLift (Upto 2353) := ⟨extend 3 b2350.down (by decide +kernel)⟩
def b2356 : PLift (Upto 2356) := ⟨extend 3 b2353.down (by decide +kernel)⟩
def b2359 : PLift (Upto 2359) := ⟨extend 3 b2356.down (by decide +kernel)⟩
def b2362 : PLift (Upto 2362) := ⟨extend 3 b2359.down (by decide +kernel)⟩
def b2365 : PLift (Upto 2365) := ⟨extend 3 b2362.down (by decide +kernel)⟩
def b2368 : PLift (Upto 2368) := ⟨extend 3 b2365.down (by decide +kernel)⟩
def b2371 : PLift (Upto 2371) := ⟨extend 3 b2368.down (by decide +kernel)⟩
def b2374 : PLift (Upto 2374) := ⟨extend 3 b2371.down (by decide +kernel)⟩
def b2377 : PLift (Upto 2377) := ⟨extend 3 b2374.down (by decide +kernel)⟩
def b2380 : PLift (Upto 2380) := ⟨extend 3 b2377.down (by decide +kernel)⟩
def b2383 : PLift (Upto 2383) := ⟨extend 3 b2380.down (by decide +kernel)⟩
def b2386 : PLift (Upto 2386) := ⟨extend 3 b2383.down (by decide +kernel)⟩
def b2389 : PLift (Upto 2389) := ⟨extend 3 b2386.down (by decide +kernel)⟩
def b2392 : PLift (Upto 2392) := ⟨extend 3 b2389.down (by decide +kernel)⟩
def b2395 : PLift (Upto 2395) := ⟨extend 3 b2392.down (by decide +kernel)⟩
def b2398 : PLift (Upto 2398) := ⟨extend 3 b2395.down (by decide +kernel)⟩
def b2401 : PLift (Upto 2401) := ⟨extend 3 b2398.down (by decide +kernel)⟩
def b2404 : PLift (Upto 2404) := ⟨extend 3 b2401.down (by decide +kernel)⟩
def b2407 : PLift (Upto 2407) := ⟨extend 3 b2404.down (by decide +kernel)⟩
def b2410 : PLift (Upto 2410) := ⟨extend 3 b2407.down (by decide +kernel)⟩
def b2413 : PLift (Upto 2413) := ⟨extend 3 b2410.down (by decide +kernel)⟩
def b2416 : PLift (Upto 2416) := ⟨extend 3 b2413.down (by decide +kernel)⟩
def b2419 : PLift (Upto 2419) := ⟨extend 3 b2416.down (by decide +kernel)⟩
def b2422 : PLift (Upto 2422) := ⟨extend 3 b2419.down (by decide +kernel)⟩
def b2425 : PLift (Upto 2425) := ⟨extend 3 b2422.down (by decide +kernel)⟩
def b2428 : PLift (Upto 2428) := ⟨extend 3 b2425.down (by decide +kernel)⟩
def b2431 : PLift (Upto 2431) := ⟨extend 3 b2428.down (by decide +kernel)⟩
def b2434 : PLift (Upto 2434) := ⟨extend 3 b2431.down (by decide +kernel)⟩
def b2437 : PLift (Upto 2437) := ⟨extend 3 b2434.down (by decide +kernel)⟩
def b2440 : PLift (Upto 2440) := ⟨extend 3 b2437.down (by decide +kernel)⟩
def b2443 : PLift (Upto 2443) := ⟨extend 3 b2440.down (by decide +kernel)⟩
def b2446 : PLift (Upto 2446) := ⟨extend 3 b2443.down (by decide +kernel)⟩
def b2449 : PLift (Upto 2449) := ⟨extend 3 b2446.down (by decide +kernel)⟩
def b2451 : PLift (Upto 2451) := ⟨extend 2 b2449.down (by decide +kernel)⟩
def b2453 : PLift (Upto 2453) := ⟨extend 2 b2451.down (by decide +kernel)⟩
def b2455 : PLift (Upto 2455) := ⟨extend 2 b2453.down (by decide +kernel)⟩
def b2457 : PLift (Upto 2457) := ⟨extend 2 b2455.down (by decide +kernel)⟩
def b2459 : PLift (Upto 2459) := ⟨extend 2 b2457.down (by decide +kernel)⟩
def b2461 : PLift (Upto 2461) := ⟨extend 2 b2459.down (by decide +kernel)⟩
def b2463 : PLift (Upto 2463) := ⟨extend 2 b2461.down (by decide +kernel)⟩
def b2465 : PLift (Upto 2465) := ⟨extend 2 b2463.down (by decide +kernel)⟩
def b2467 : PLift (Upto 2467) := ⟨extend 2 b2465.down (by decide +kernel)⟩
def b2469 : PLift (Upto 2469) := ⟨extend 2 b2467.down (by decide +kernel)⟩
def b2471 : PLift (Upto 2471) := ⟨extend 2 b2469.down (by decide +kernel)⟩
def b2473 : PLift (Upto 2473) := ⟨extend 2 b2471.down (by decide +kernel)⟩
def b2475 : PLift (Upto 2475) := ⟨extend 2 b2473.down (by decide +kernel)⟩
def b2477 : PLift (Upto 2477) := ⟨extend 2 b2475.down (by decide +kernel)⟩
def b2479 : PLift (Upto 2479) := ⟨extend 2 b2477.down (by decide +kernel)⟩
def b2481 : PLift (Upto 2481) := ⟨extend 2 b2479.down (by decide +kernel)⟩
def b2483 : PLift (Upto 2483) := ⟨extend 2 b2481.down (by decide +kernel)⟩
def b2485 : PLift (Upto 2485) := ⟨extend 2 b2483.down (by decide +kernel)⟩
def b2487 : PLift (Upto 2487) := ⟨extend 2 b2485.down (by decide +kernel)⟩
def b2489 : PLift (Upto 2489) := ⟨extend 2 b2487.down (by decide +kernel)⟩
def b2491 : PLift (Upto 2491) := ⟨extend 2 b2489.down (by decide +kernel)⟩
def b2493 : PLift (Upto 2493) := ⟨extend 2 b2491.down (by decide +kernel)⟩
def b2495 : PLift (Upto 2495) := ⟨extend 2 b2493.down (by decide +kernel)⟩
def b2497 : PLift (Upto 2497) := ⟨extend 2 b2495.down (by decide +kernel)⟩
def b2499 : PLift (Upto 2499) := ⟨extend 2 b2497.down (by decide +kernel)⟩
def b2501 : PLift (Upto 2501) := ⟨extend 2 b2499.down (by decide +kernel)⟩
def b2503 : PLift (Upto 2503) := ⟨extend 2 b2501.down (by decide +kernel)⟩
def b2505 : PLift (Upto 2505) := ⟨extend 2 b2503.down (by decide +kernel)⟩
def b2507 : PLift (Upto 2507) := ⟨extend 2 b2505.down (by decide +kernel)⟩
def b2509 : PLift (Upto 2509) := ⟨extend 2 b2507.down (by decide +kernel)⟩
def b2511 : PLift (Upto 2511) := ⟨extend 2 b2509.down (by decide +kernel)⟩
def b2513 : PLift (Upto 2513) := ⟨extend 2 b2511.down (by decide +kernel)⟩
def b2515 : PLift (Upto 2515) := ⟨extend 2 b2513.down (by decide +kernel)⟩
def b2517 : PLift (Upto 2517) := ⟨extend 2 b2515.down (by decide +kernel)⟩
def b2519 : PLift (Upto 2519) := ⟨extend 2 b2517.down (by decide +kernel)⟩
def b2521 : PLift (Upto 2521) := ⟨extend 2 b2519.down (by decide +kernel)⟩
def b2523 : PLift (Upto 2523) := ⟨extend 2 b2521.down (by decide +kernel)⟩
def b2525 : PLift (Upto 2525) := ⟨extend 2 b2523.down (by decide +kernel)⟩
def b2527 : PLift (Upto 2527) := ⟨extend 2 b2525.down (by decide +kernel)⟩
def b2529 : PLift (Upto 2529) := ⟨extend 2 b2527.down (by decide +kernel)⟩
def b2531 : PLift (Upto 2531) := ⟨extend 2 b2529.down (by decide +kernel)⟩
def b2533 : PLift (Upto 2533) := ⟨extend 2 b2531.down (by decide +kernel)⟩
def b2535 : PLift (Upto 2535) := ⟨extend 2 b2533.down (by decide +kernel)⟩
def b2537 : PLift (Upto 2537) := ⟨extend 2 b2535.down (by decide +kernel)⟩
def b2539 : PLift (Upto 2539) := ⟨extend 2 b2537.down (by decide +kernel)⟩
def b2541 : PLift (Upto 2541) := ⟨extend 2 b2539.down (by decide +kernel)⟩
def b2543 : PLift (Upto 2543) := ⟨extend 2 b2541.down (by decide +kernel)⟩
def b2545 : PLift (Upto 2545) := ⟨extend 2 b2543.down (by decide +kernel)⟩
def b2547 : PLift (Upto 2547) := ⟨extend 2 b2545.down (by decide +kernel)⟩
def b2549 : PLift (Upto 2549) := ⟨extend 2 b2547.down (by decide +kernel)⟩
def b2551 : PLift (Upto 2551) := ⟨extend 2 b2549.down (by decide +kernel)⟩
def b2553 : PLift (Upto 2553) := ⟨extend 2 b2551.down (by decide +kernel)⟩
def b2555 : PLift (Upto 2555) := ⟨extend 2 b2553.down (by decide +kernel)⟩
def b2557 : PLift (Upto 2557) := ⟨extend 2 b2555.down (by decide +kernel)⟩
def b2559 : PLift (Upto 2559) := ⟨extend 2 b2557.down (by decide +kernel)⟩
def b2561 : PLift (Upto 2561) := ⟨extend 2 b2559.down (by decide +kernel)⟩
def b2563 : PLift (Upto 2563) := ⟨extend 2 b2561.down (by decide +kernel)⟩
def b2565 : PLift (Upto 2565) := ⟨extend 2 b2563.down (by decide +kernel)⟩
def b2567 : PLift (Upto 2567) := ⟨extend 2 b2565.down (by decide +kernel)⟩
def b2569 : PLift (Upto 2569) := ⟨extend 2 b2567.down (by decide +kernel)⟩
def b2571 : PLift (Upto 2571) := ⟨extend 2 b2569.down (by decide +kernel)⟩
def b2573 : PLift (Upto 2573) := ⟨extend 2 b2571.down (by decide +kernel)⟩
def b2575 : PLift (Upto 2575) := ⟨extend 2 b2573.down (by decide +kernel)⟩
def b2577 : PLift (Upto 2577) := ⟨extend 2 b2575.down (by decide +kernel)⟩
def b2579 : PLift (Upto 2579) := ⟨extend 2 b2577.down (by decide +kernel)⟩
def b2581 : PLift (Upto 2581) := ⟨extend 2 b2579.down (by decide +kernel)⟩
def b2583 : PLift (Upto 2583) := ⟨extend 2 b2581.down (by decide +kernel)⟩
def b2585 : PLift (Upto 2585) := ⟨extend 2 b2583.down (by decide +kernel)⟩
def b2587 : PLift (Upto 2587) := ⟨extend 2 b2585.down (by decide +kernel)⟩
def b2589 : PLift (Upto 2589) := ⟨extend 2 b2587.down (by decide +kernel)⟩
def b2591 : PLift (Upto 2591) := ⟨extend 2 b2589.down (by decide +kernel)⟩
def b2593 : PLift (Upto 2593) := ⟨extend 2 b2591.down (by decide +kernel)⟩
def b2595 : PLift (Upto 2595) := ⟨extend 2 b2593.down (by decide +kernel)⟩
def b2597 : PLift (Upto 2597) := ⟨extend 2 b2595.down (by decide +kernel)⟩
def b2599 : PLift (Upto 2599) := ⟨extend 2 b2597.down (by decide +kernel)⟩
def b2601 : PLift (Upto 2601) := ⟨extend 2 b2599.down (by decide +kernel)⟩
def b2603 : PLift (Upto 2603) := ⟨extend 2 b2601.down (by decide +kernel)⟩
def b2605 : PLift (Upto 2605) := ⟨extend 2 b2603.down (by decide +kernel)⟩
def b2607 : PLift (Upto 2607) := ⟨extend 2 b2605.down (by decide +kernel)⟩
def b2609 : PLift (Upto 2609) := ⟨extend 2 b2607.down (by decide +kernel)⟩
def b2611 : PLift (Upto 2611) := ⟨extend 2 b2609.down (by decide +kernel)⟩
def b2613 : PLift (Upto 2613) := ⟨extend 2 b2611.down (by decide +kernel)⟩
def b2615 : PLift (Upto 2615) := ⟨extend 2 b2613.down (by decide +kernel)⟩
def b2617 : PLift (Upto 2617) := ⟨extend 2 b2615.down (by decide +kernel)⟩
def b2619 : PLift (Upto 2619) := ⟨extend 2 b2617.down (by decide +kernel)⟩
def b2621 : PLift (Upto 2621) := ⟨extend 2 b2619.down (by decide +kernel)⟩
def b2623 : PLift (Upto 2623) := ⟨extend 2 b2621.down (by decide +kernel)⟩
def b2625 : PLift (Upto 2625) := ⟨extend 2 b2623.down (by decide +kernel)⟩
def b2627 : PLift (Upto 2627) := ⟨extend 2 b2625.down (by decide +kernel)⟩
def b2629 : PLift (Upto 2629) := ⟨extend 2 b2627.down (by decide +kernel)⟩
def b2631 : PLift (Upto 2631) := ⟨extend 2 b2629.down (by decide +kernel)⟩
def b2633 : PLift (Upto 2633) := ⟨extend 2 b2631.down (by decide +kernel)⟩
def b2635 : PLift (Upto 2635) := ⟨extend 2 b2633.down (by decide +kernel)⟩
def b2637 : PLift (Upto 2637) := ⟨extend 2 b2635.down (by decide +kernel)⟩
def b2639 : PLift (Upto 2639) := ⟨extend 2 b2637.down (by decide +kernel)⟩
def b2641 : PLift (Upto 2641) := ⟨extend 2 b2639.down (by decide +kernel)⟩
def b2643 : PLift (Upto 2643) := ⟨extend 2 b2641.down (by decide +kernel)⟩
def b2645 : PLift (Upto 2645) := ⟨extend 2 b2643.down (by decide +kernel)⟩
def b2647 : PLift (Upto 2647) := ⟨extend 2 b2645.down (by decide +kernel)⟩
def b2649 : PLift (Upto 2649) := ⟨extend 2 b2647.down (by decide +kernel)⟩
def b2651 : PLift (Upto 2651) := ⟨extend 2 b2649.down (by decide +kernel)⟩
def b2653 : PLift (Upto 2653) := ⟨extend 2 b2651.down (by decide +kernel)⟩
def b2655 : PLift (Upto 2655) := ⟨extend 2 b2653.down (by decide +kernel)⟩
def b2657 : PLift (Upto 2657) := ⟨extend 2 b2655.down (by decide +kernel)⟩
def b2659 : PLift (Upto 2659) := ⟨extend 2 b2657.down (by decide +kernel)⟩
def b2661 : PLift (Upto 2661) := ⟨extend 2 b2659.down (by decide +kernel)⟩
def b2663 : PLift (Upto 2663) := ⟨extend 2 b2661.down (by decide +kernel)⟩
def b2665 : PLift (Upto 2665) := ⟨extend 2 b2663.down (by decide +kernel)⟩
def b2667 : PLift (Upto 2667) := ⟨extend 2 b2665.down (by decide +kernel)⟩
def b2669 : PLift (Upto 2669) := ⟨extend 2 b2667.down (by decide +kernel)⟩
def b2671 : PLift (Upto 2671) := ⟨extend 2 b2669.down (by decide +kernel)⟩
def b2673 : PLift (Upto 2673) := ⟨extend 2 b2671.down (by decide +kernel)⟩
def b2675 : PLift (Upto 2675) := ⟨extend 2 b2673.down (by decide +kernel)⟩
def b2677 : PLift (Upto 2677) := ⟨extend 2 b2675.down (by decide +kernel)⟩
def b2679 : PLift (Upto 2679) := ⟨extend 2 b2677.down (by decide +kernel)⟩
def b2681 : PLift (Upto 2681) := ⟨extend 2 b2679.down (by decide +kernel)⟩
def b2683 : PLift (Upto 2683) := ⟨extend 2 b2681.down (by decide +kernel)⟩
def b2685 : PLift (Upto 2685) := ⟨extend 2 b2683.down (by decide +kernel)⟩
def b2687 : PLift (Upto 2687) := ⟨extend 2 b2685.down (by decide +kernel)⟩
def b2689 : PLift (Upto 2689) := ⟨extend 2 b2687.down (by decide +kernel)⟩
def b2691 : PLift (Upto 2691) := ⟨extend 2 b2689.down (by decide +kernel)⟩
def b2693 : PLift (Upto 2693) := ⟨extend 2 b2691.down (by decide +kernel)⟩
def b2695 : PLift (Upto 2695) := ⟨extend 2 b2693.down (by decide +kernel)⟩
def b2697 : PLift (Upto 2697) := ⟨extend 2 b2695.down (by decide +kernel)⟩
def b2699 : PLift (Upto 2699) := ⟨extend 2 b2697.down (by decide +kernel)⟩
def b2701 : PLift (Upto 2701) := ⟨extend 2 b2699.down (by decide +kernel)⟩
def b2703 : PLift (Upto 2703) := ⟨extend 2 b2701.down (by decide +kernel)⟩
def b2705 : PLift (Upto 2705) := ⟨extend 2 b2703.down (by decide +kernel)⟩
def b2707 : PLift (Upto 2707) := ⟨extend 2 b2705.down (by decide +kernel)⟩
def b2709 : PLift (Upto 2709) := ⟨extend 2 b2707.down (by decide +kernel)⟩
def b2711 : PLift (Upto 2711) := ⟨extend 2 b2709.down (by decide +kernel)⟩
def b2713 : PLift (Upto 2713) := ⟨extend 2 b2711.down (by decide +kernel)⟩
def b2715 : PLift (Upto 2715) := ⟨extend 2 b2713.down (by decide +kernel)⟩
def b2717 : PLift (Upto 2717) := ⟨extend 2 b2715.down (by decide +kernel)⟩
def b2719 : PLift (Upto 2719) := ⟨extend 2 b2717.down (by decide +kernel)⟩
def b2721 : PLift (Upto 2721) := ⟨extend 2 b2719.down (by decide +kernel)⟩
def b2723 : PLift (Upto 2723) := ⟨extend 2 b2721.down (by decide +kernel)⟩
def b2725 : PLift (Upto 2725) := ⟨extend 2 b2723.down (by decide +kernel)⟩
def b2727 : PLift (Upto 2727) := ⟨extend 2 b2725.down (by decide +kernel)⟩
def b2729 : PLift (Upto 2729) := ⟨extend 2 b2727.down (by decide +kernel)⟩
def b2731 : PLift (Upto 2731) := ⟨extend 2 b2729.down (by decide +kernel)⟩
def b2733 : PLift (Upto 2733) := ⟨extend 2 b2731.down (by decide +kernel)⟩
def b2735 : PLift (Upto 2735) := ⟨extend 2 b2733.down (by decide +kernel)⟩
def b2737 : PLift (Upto 2737) := ⟨extend 2 b2735.down (by decide +kernel)⟩
def b2739 : PLift (Upto 2739) := ⟨extend 2 b2737.down (by decide +kernel)⟩
def b2741 : PLift (Upto 2741) := ⟨extend 2 b2739.down (by decide +kernel)⟩
def b2743 : PLift (Upto 2743) := ⟨extend 2 b2741.down (by decide +kernel)⟩
def b2745 : PLift (Upto 2745) := ⟨extend 2 b2743.down (by decide +kernel)⟩
def b2747 : PLift (Upto 2747) := ⟨extend 2 b2745.down (by decide +kernel)⟩
def b2749 : PLift (Upto 2749) := ⟨extend 2 b2747.down (by decide +kernel)⟩
def b2751 : PLift (Upto 2751) := ⟨extend 2 b2749.down (by decide +kernel)⟩
def b2753 : PLift (Upto 2753) := ⟨extend 2 b2751.down (by decide +kernel)⟩
def b2755 : PLift (Upto 2755) := ⟨extend 2 b2753.down (by decide +kernel)⟩
def b2757 : PLift (Upto 2757) := ⟨extend 2 b2755.down (by decide +kernel)⟩
def b2759 : PLift (Upto 2759) := ⟨extend 2 b2757.down (by decide +kernel)⟩
def b2761 : PLift (Upto 2761) := ⟨extend 2 b2759.down (by decide +kernel)⟩
def b2763 : PLift (Upto 2763) := ⟨extend 2 b2761.down (by decide +kernel)⟩
def b2765 : PLift (Upto 2765) := ⟨extend 2 b2763.down (by decide +kernel)⟩
def b2767 : PLift (Upto 2767) := ⟨extend 2 b2765.down (by decide +kernel)⟩
def b2769 : PLift (Upto 2769) := ⟨extend 2 b2767.down (by decide +kernel)⟩
def b2771 : PLift (Upto 2771) := ⟨extend 2 b2769.down (by decide +kernel)⟩
def b2773 : PLift (Upto 2773) := ⟨extend 2 b2771.down (by decide +kernel)⟩
def b2775 : PLift (Upto 2775) := ⟨extend 2 b2773.down (by decide +kernel)⟩
def b2777 : PLift (Upto 2777) := ⟨extend 2 b2775.down (by decide +kernel)⟩
def b2779 : PLift (Upto 2779) := ⟨extend 2 b2777.down (by decide +kernel)⟩
def b2781 : PLift (Upto 2781) := ⟨extend 2 b2779.down (by decide +kernel)⟩
def b2783 : PLift (Upto 2783) := ⟨extend 2 b2781.down (by decide +kernel)⟩
def b2785 : PLift (Upto 2785) := ⟨extend 2 b2783.down (by decide +kernel)⟩
def b2787 : PLift (Upto 2787) := ⟨extend 2 b2785.down (by decide +kernel)⟩
def b2789 : PLift (Upto 2789) := ⟨extend 2 b2787.down (by decide +kernel)⟩
def b2791 : PLift (Upto 2791) := ⟨extend 2 b2789.down (by decide +kernel)⟩
def b2793 : PLift (Upto 2793) := ⟨extend 2 b2791.down (by decide +kernel)⟩
def b2795 : PLift (Upto 2795) := ⟨extend 2 b2793.down (by decide +kernel)⟩
def b2797 : PLift (Upto 2797) := ⟨extend 2 b2795.down (by decide +kernel)⟩
def b2799 : PLift (Upto 2799) := ⟨extend 2 b2797.down (by decide +kernel)⟩
def b2801 : PLift (Upto 2801) := ⟨extend 2 b2799.down (by decide +kernel)⟩
def b2803 : PLift (Upto 2803) := ⟨extend 2 b2801.down (by decide +kernel)⟩
def b2805 : PLift (Upto 2805) := ⟨extend 2 b2803.down (by decide +kernel)⟩
def b2807 : PLift (Upto 2807) := ⟨extend 2 b2805.down (by decide +kernel)⟩
def b2809 : PLift (Upto 2809) := ⟨extend 2 b2807.down (by decide +kernel)⟩
def b2811 : PLift (Upto 2811) := ⟨extend 2 b2809.down (by decide +kernel)⟩
def b2813 : PLift (Upto 2813) := ⟨extend 2 b2811.down (by decide +kernel)⟩
def b2815 : PLift (Upto 2815) := ⟨extend 2 b2813.down (by decide +kernel)⟩
def b2817 : PLift (Upto 2817) := ⟨extend 2 b2815.down (by decide +kernel)⟩
def b2819 : PLift (Upto 2819) := ⟨extend 2 b2817.down (by decide +kernel)⟩
def b2821 : PLift (Upto 2821) := ⟨extend 2 b2819.down (by decide +kernel)⟩
def b2823 : PLift (Upto 2823) := ⟨extend 2 b2821.down (by decide +kernel)⟩
def b2825 : PLift (Upto 2825) := ⟨extend 2 b2823.down (by decide +kernel)⟩
def b2827 : PLift (Upto 2827) := ⟨extend 2 b2825.down (by decide +kernel)⟩
def b2829 : PLift (Upto 2829) := ⟨extend 2 b2827.down (by decide +kernel)⟩
def b2831 : PLift (Upto 2831) := ⟨extend 2 b2829.down (by decide +kernel)⟩
def b2833 : PLift (Upto 2833) := ⟨extend 2 b2831.down (by decide +kernel)⟩
def b2835 : PLift (Upto 2835) := ⟨extend 2 b2833.down (by decide +kernel)⟩
def b2837 : PLift (Upto 2837) := ⟨extend 2 b2835.down (by decide +kernel)⟩
def b2839 : PLift (Upto 2839) := ⟨extend 2 b2837.down (by decide +kernel)⟩
def b2841 : PLift (Upto 2841) := ⟨extend 2 b2839.down (by decide +kernel)⟩
def b2843 : PLift (Upto 2843) := ⟨extend 2 b2841.down (by decide +kernel)⟩
def b2845 : PLift (Upto 2845) := ⟨extend 2 b2843.down (by decide +kernel)⟩
def b2847 : PLift (Upto 2847) := ⟨extend 2 b2845.down (by decide +kernel)⟩
def b2849 : PLift (Upto 2849) := ⟨extend 2 b2847.down (by decide +kernel)⟩
def b2851 : PLift (Upto 2851) := ⟨extend 2 b2849.down (by decide +kernel)⟩
def b2853 : PLift (Upto 2853) := ⟨extend 2 b2851.down (by decide +kernel)⟩
def b2855 : PLift (Upto 2855) := ⟨extend 2 b2853.down (by decide +kernel)⟩
def b2857 : PLift (Upto 2857) := ⟨extend 2 b2855.down (by decide +kernel)⟩
def b2859 : PLift (Upto 2859) := ⟨extend 2 b2857.down (by decide +kernel)⟩
def b2861 : PLift (Upto 2861) := ⟨extend 2 b2859.down (by decide +kernel)⟩
def b2863 : PLift (Upto 2863) := ⟨extend 2 b2861.down (by decide +kernel)⟩
def b2865 : PLift (Upto 2865) := ⟨extend 2 b2863.down (by decide +kernel)⟩
def b2867 : PLift (Upto 2867) := ⟨extend 2 b2865.down (by decide +kernel)⟩
def b2869 : PLift (Upto 2869) := ⟨extend 2 b2867.down (by decide +kernel)⟩
def b2871 : PLift (Upto 2871) := ⟨extend 2 b2869.down (by decide +kernel)⟩
def b2873 : PLift (Upto 2873) := ⟨extend 2 b2871.down (by decide +kernel)⟩
def b2875 : PLift (Upto 2875) := ⟨extend 2 b2873.down (by decide +kernel)⟩
def b2877 : PLift (Upto 2877) := ⟨extend 2 b2875.down (by decide +kernel)⟩
def b2879 : PLift (Upto 2879) := ⟨extend 2 b2877.down (by decide +kernel)⟩
def b2881 : PLift (Upto 2881) := ⟨extend 2 b2879.down (by decide +kernel)⟩
def b2883 : PLift (Upto 2883) := ⟨extend 2 b2881.down (by decide +kernel)⟩
def b2885 : PLift (Upto 2885) := ⟨extend 2 b2883.down (by decide +kernel)⟩
def b2887 : PLift (Upto 2887) := ⟨extend 2 b2885.down (by decide +kernel)⟩
def b2889 : PLift (Upto 2889) := ⟨extend 2 b2887.down (by decide +kernel)⟩
def b2891 : PLift (Upto 2891) := ⟨extend 2 b2889.down (by decide +kernel)⟩
def b2893 : PLift (Upto 2893) := ⟨extend 2 b2891.down (by decide +kernel)⟩
def b2895 : PLift (Upto 2895) := ⟨extend 2 b2893.down (by decide +kernel)⟩
def b2897 : PLift (Upto 2897) := ⟨extend 2 b2895.down (by decide +kernel)⟩
def b2899 : PLift (Upto 2899) := ⟨extend 2 b2897.down (by decide +kernel)⟩
def b2901 : PLift (Upto 2901) := ⟨extend 2 b2899.down (by decide +kernel)⟩
def b2903 : PLift (Upto 2903) := ⟨extend 2 b2901.down (by decide +kernel)⟩
def b2905 : PLift (Upto 2905) := ⟨extend 2 b2903.down (by decide +kernel)⟩
def b2907 : PLift (Upto 2907) := ⟨extend 2 b2905.down (by decide +kernel)⟩
def b2909 : PLift (Upto 2909) := ⟨extend 2 b2907.down (by decide +kernel)⟩
def b2911 : PLift (Upto 2911) := ⟨extend 2 b2909.down (by decide +kernel)⟩
def b2913 : PLift (Upto 2913) := ⟨extend 2 b2911.down (by decide +kernel)⟩
def b2915 : PLift (Upto 2915) := ⟨extend 2 b2913.down (by decide +kernel)⟩
def b2917 : PLift (Upto 2917) := ⟨extend 2 b2915.down (by decide +kernel)⟩
def b2919 : PLift (Upto 2919) := ⟨extend 2 b2917.down (by decide +kernel)⟩
def b2921 : PLift (Upto 2921) := ⟨extend 2 b2919.down (by decide +kernel)⟩
def b2923 : PLift (Upto 2923) := ⟨extend 2 b2921.down (by decide +kernel)⟩
def b2925 : PLift (Upto 2925) := ⟨extend 2 b2923.down (by decide +kernel)⟩
def b2927 : PLift (Upto 2927) := ⟨extend 2 b2925.down (by decide +kernel)⟩
def b2929 : PLift (Upto 2929) := ⟨extend 2 b2927.down (by decide +kernel)⟩
def b2931 : PLift (Upto 2931) := ⟨extend 2 b2929.down (by decide +kernel)⟩
def b2933 : PLift (Upto 2933) := ⟨extend 2 b2931.down (by decide +kernel)⟩
def b2935 : PLift (Upto 2935) := ⟨extend 2 b2933.down (by decide +kernel)⟩
def b2937 : PLift (Upto 2937) := ⟨extend 2 b2935.down (by decide +kernel)⟩
def b2939 : PLift (Upto 2939) := ⟨extend 2 b2937.down (by decide +kernel)⟩
def b2941 : PLift (Upto 2941) := ⟨extend 2 b2939.down (by decide +kernel)⟩
def b2943 : PLift (Upto 2943) := ⟨extend 2 b2941.down (by decide +kernel)⟩
def b2945 : PLift (Upto 2945) := ⟨extend 2 b2943.down (by decide +kernel)⟩
def b2947 : PLift (Upto 2947) := ⟨extend 2 b2945.down (by decide +kernel)⟩
def b2949 : PLift (Upto 2949) := ⟨extend 2 b2947.down (by decide +kernel)⟩
def b2951 : PLift (Upto 2951) := ⟨extend 2 b2949.down (by decide +kernel)⟩
def b2953 : PLift (Upto 2953) := ⟨extend 2 b2951.down (by decide +kernel)⟩
def b2955 : PLift (Upto 2955) := ⟨extend 2 b2953.down (by decide +kernel)⟩
def b2957 : PLift (Upto 2957) := ⟨extend 2 b2955.down (by decide +kernel)⟩
def b2959 : PLift (Upto 2959) := ⟨extend 2 b2957.down (by decide +kernel)⟩
def b2961 : PLift (Upto 2961) := ⟨extend 2 b2959.down (by decide +kernel)⟩
def b2963 : PLift (Upto 2963) := ⟨extend 2 b2961.down (by decide +kernel)⟩
def b2965 : PLift (Upto 2965) := ⟨extend 2 b2963.down (by decide +kernel)⟩
def b2967 : PLift (Upto 2967) := ⟨extend 2 b2965.down (by decide +kernel)⟩
def b2969 : PLift (Upto 2969) := ⟨extend 2 b2967.down (by decide +kernel)⟩
def b2971 : PLift (Upto 2971) := ⟨extend 2 b2969.down (by decide +kernel)⟩
def b2973 : PLift (Upto 2973) := ⟨extend 2 b2971.down (by decide +kernel)⟩
def b2975 : PLift (Upto 2975) := ⟨extend 2 b2973.down (by decide +kernel)⟩
def b2977 : PLift (Upto 2977) := ⟨extend 2 b2975.down (by decide +kernel)⟩
def b2979 : PLift (Upto 2979) := ⟨extend 2 b2977.down (by decide +kernel)⟩
def b2981 : PLift (Upto 2981) := ⟨extend 2 b2979.down (by decide +kernel)⟩
def b2983 : PLift (Upto 2983) := ⟨extend 2 b2981.down (by decide +kernel)⟩
def b2985 : PLift (Upto 2985) := ⟨extend 2 b2983.down (by decide +kernel)⟩
def b2987 : PLift (Upto 2987) := ⟨extend 2 b2985.down (by decide +kernel)⟩
def b2989 : PLift (Upto 2989) := ⟨extend 2 b2987.down (by decide +kernel)⟩
def b2991 : PLift (Upto 2991) := ⟨extend 2 b2989.down (by decide +kernel)⟩
def b2993 : PLift (Upto 2993) := ⟨extend 2 b2991.down (by decide +kernel)⟩
def b2995 : PLift (Upto 2995) := ⟨extend 2 b2993.down (by decide +kernel)⟩
def b2997 : PLift (Upto 2997) := ⟨extend 2 b2995.down (by decide +kernel)⟩
def b2999 : PLift (Upto 2999) := ⟨extend 2 b2997.down (by decide +kernel)⟩
def b3001 : PLift (Upto 3001) := ⟨extend 2 b2999.down (by decide +kernel)⟩
def b3002 : PLift (Upto 3002) := ⟨extend 1 b3001.down (by decide +kernel)⟩
def b3003 : PLift (Upto 3003) := ⟨extend 1 b3002.down (by decide +kernel)⟩
def b3004 : PLift (Upto 3004) := ⟨extend 1 b3003.down (by decide +kernel)⟩
def b3005 : PLift (Upto 3005) := ⟨extend 1 b3004.down (by decide +kernel)⟩
def b3006 : PLift (Upto 3006) := ⟨extend 1 b3005.down (by decide +kernel)⟩
def b3007 : PLift (Upto 3007) := ⟨extend 1 b3006.down (by decide +kernel)⟩
def b3008 : PLift (Upto 3008) := ⟨extend 1 b3007.down (by decide +kernel)⟩
def b3009 : PLift (Upto 3009) := ⟨extend 1 b3008.down (by decide +kernel)⟩
def b3010 : PLift (Upto 3010) := ⟨extend 1 b3009.down (by decide +kernel)⟩
def b3011 : PLift (Upto 3011) := ⟨extend 1 b3010.down (by decide +kernel)⟩
def b3012 : PLift (Upto 3012) := ⟨extend 1 b3011.down (by decide +kernel)⟩
def b3013 : PLift (Upto 3013) := ⟨extend 1 b3012.down (by decide +kernel)⟩
def b3014 : PLift (Upto 3014) := ⟨extend 1 b3013.down (by decide +kernel)⟩
def b3015 : PLift (Upto 3015) := ⟨extend 1 b3014.down (by decide +kernel)⟩
def b3016 : PLift (Upto 3016) := ⟨extend 1 b3015.down (by decide +kernel)⟩
def b3017 : PLift (Upto 3017) := ⟨extend 1 b3016.down (by decide +kernel)⟩
def b3018 : PLift (Upto 3018) := ⟨extend 1 b3017.down (by decide +kernel)⟩
def b3019 : PLift (Upto 3019) := ⟨extend 1 b3018.down (by decide +kernel)⟩
def b3020 : PLift (Upto 3020) := ⟨extend 1 b3019.down (by decide +kernel)⟩
def b3021 : PLift (Upto 3021) := ⟨extend 1 b3020.down (by decide +kernel)⟩
def b3022 : PLift (Upto 3022) := ⟨extend 1 b3021.down (by decide +kernel)⟩
def b3023 : PLift (Upto 3023) := ⟨extend 1 b3022.down (by decide +kernel)⟩
def b3024 : PLift (Upto 3024) := ⟨extend 1 b3023.down (by decide +kernel)⟩
def b3025 : PLift (Upto 3025) := ⟨extend 1 b3024.down (by decide +kernel)⟩
def b3026 : PLift (Upto 3026) := ⟨extend 1 b3025.down (by decide +kernel)⟩
def b3027 : PLift (Upto 3027) := ⟨extend 1 b3026.down (by decide +kernel)⟩
def b3028 : PLift (Upto 3028) := ⟨extend 1 b3027.down (by decide +kernel)⟩
def b3029 : PLift (Upto 3029) := ⟨extend 1 b3028.down (by decide +kernel)⟩
def b3030 : PLift (Upto 3030) := ⟨extend 1 b3029.down (by decide +kernel)⟩
def b3031 : PLift (Upto 3031) := ⟨extend 1 b3030.down (by decide +kernel)⟩
def b3032 : PLift (Upto 3032) := ⟨extend 1 b3031.down (by decide +kernel)⟩
def b3033 : PLift (Upto 3033) := ⟨extend 1 b3032.down (by decide +kernel)⟩
def b3034 : PLift (Upto 3034) := ⟨extend 1 b3033.down (by decide +kernel)⟩
def b3035 : PLift (Upto 3035) := ⟨extend 1 b3034.down (by decide +kernel)⟩
def b3036 : PLift (Upto 3036) := ⟨extend 1 b3035.down (by decide +kernel)⟩
def b3037 : PLift (Upto 3037) := ⟨extend 1 b3036.down (by decide +kernel)⟩
def b3038 : PLift (Upto 3038) := ⟨extend 1 b3037.down (by decide +kernel)⟩
def b3039 : PLift (Upto 3039) := ⟨extend 1 b3038.down (by decide +kernel)⟩
def b3040 : PLift (Upto 3040) := ⟨extend 1 b3039.down (by decide +kernel)⟩
def b3041 : PLift (Upto 3041) := ⟨extend 1 b3040.down (by decide +kernel)⟩
def b3042 : PLift (Upto 3042) := ⟨extend 1 b3041.down (by decide +kernel)⟩
def b3043 : PLift (Upto 3043) := ⟨extend 1 b3042.down (by decide +kernel)⟩
def b3044 : PLift (Upto 3044) := ⟨extend 1 b3043.down (by decide +kernel)⟩
def b3045 : PLift (Upto 3045) := ⟨extend 1 b3044.down (by decide +kernel)⟩
def b3046 : PLift (Upto 3046) := ⟨extend 1 b3045.down (by decide +kernel)⟩
def b3047 : PLift (Upto 3047) := ⟨extend 1 b3046.down (by decide +kernel)⟩
def b3048 : PLift (Upto 3048) := ⟨extend 1 b3047.down (by decide +kernel)⟩
def b3049 : PLift (Upto 3049) := ⟨extend 1 b3048.down (by decide +kernel)⟩
def b3050 : PLift (Upto 3050) := ⟨extend 1 b3049.down (by decide +kernel)⟩
def b3051 : PLift (Upto 3051) := ⟨extend 1 b3050.down (by decide +kernel)⟩
def b3052 : PLift (Upto 3052) := ⟨extend 1 b3051.down (by decide +kernel)⟩
def b3053 : PLift (Upto 3053) := ⟨extend 1 b3052.down (by decide +kernel)⟩
def b3054 : PLift (Upto 3054) := ⟨extend 1 b3053.down (by decide +kernel)⟩
def b3055 : PLift (Upto 3055) := ⟨extend 1 b3054.down (by decide +kernel)⟩
def b3056 : PLift (Upto 3056) := ⟨extend 1 b3055.down (by decide +kernel)⟩
def b3057 : PLift (Upto 3057) := ⟨extend 1 b3056.down (by decide +kernel)⟩
def b3058 : PLift (Upto 3058) := ⟨extend 1 b3057.down (by decide +kernel)⟩
def b3059 : PLift (Upto 3059) := ⟨extend 1 b3058.down (by decide +kernel)⟩
def b3060 : PLift (Upto 3060) := ⟨extend 1 b3059.down (by decide +kernel)⟩
def b3061 : PLift (Upto 3061) := ⟨extend 1 b3060.down (by decide +kernel)⟩
def b3062 : PLift (Upto 3062) := ⟨extend 1 b3061.down (by decide +kernel)⟩
def b3063 : PLift (Upto 3063) := ⟨extend 1 b3062.down (by decide +kernel)⟩
def b3064 : PLift (Upto 3064) := ⟨extend 1 b3063.down (by decide +kernel)⟩
def b3065 : PLift (Upto 3065) := ⟨extend 1 b3064.down (by decide +kernel)⟩
def b3066 : PLift (Upto 3066) := ⟨extend 1 b3065.down (by decide +kernel)⟩
def b3067 : PLift (Upto 3067) := ⟨extend 1 b3066.down (by decide +kernel)⟩
def b3068 : PLift (Upto 3068) := ⟨extend 1 b3067.down (by decide +kernel)⟩
def b3069 : PLift (Upto 3069) := ⟨extend 1 b3068.down (by decide +kernel)⟩
def b3070 : PLift (Upto 3070) := ⟨extend 1 b3069.down (by decide +kernel)⟩
def b3071 : PLift (Upto 3071) := ⟨extend 1 b3070.down (by decide +kernel)⟩
def b3072 : PLift (Upto 3072) := ⟨extend 1 b3071.down (by decide +kernel)⟩
def b3073 : PLift (Upto 3073) := ⟨extend 1 b3072.down (by decide +kernel)⟩
def b3074 : PLift (Upto 3074) := ⟨extend 1 b3073.down (by decide +kernel)⟩
def b3075 : PLift (Upto 3075) := ⟨extend 1 b3074.down (by decide +kernel)⟩
def b3076 : PLift (Upto 3076) := ⟨extend 1 b3075.down (by decide +kernel)⟩
def b3077 : PLift (Upto 3077) := ⟨extend 1 b3076.down (by decide +kernel)⟩
def b3078 : PLift (Upto 3078) := ⟨extend 1 b3077.down (by decide +kernel)⟩
def b3079 : PLift (Upto 3079) := ⟨extend 1 b3078.down (by decide +kernel)⟩
def b3080 : PLift (Upto 3080) := ⟨extend 1 b3079.down (by decide +kernel)⟩
def b3081 : PLift (Upto 3081) := ⟨extend 1 b3080.down (by decide +kernel)⟩
def b3082 : PLift (Upto 3082) := ⟨extend 1 b3081.down (by decide +kernel)⟩
def b3083 : PLift (Upto 3083) := ⟨extend 1 b3082.down (by decide +kernel)⟩
def b3084 : PLift (Upto 3084) := ⟨extend 1 b3083.down (by decide +kernel)⟩
def b3085 : PLift (Upto 3085) := ⟨extend 1 b3084.down (by decide +kernel)⟩
def b3086 : PLift (Upto 3086) := ⟨extend 1 b3085.down (by decide +kernel)⟩
def b3087 : PLift (Upto 3087) := ⟨extend 1 b3086.down (by decide +kernel)⟩
def b3088 : PLift (Upto 3088) := ⟨extend 1 b3087.down (by decide +kernel)⟩
def b3089 : PLift (Upto 3089) := ⟨extend 1 b3088.down (by decide +kernel)⟩
def b3090 : PLift (Upto 3090) := ⟨extend 1 b3089.down (by decide +kernel)⟩
def b3091 : PLift (Upto 3091) := ⟨extend 1 b3090.down (by decide +kernel)⟩
def b3092 : PLift (Upto 3092) := ⟨extend 1 b3091.down (by decide +kernel)⟩
def b3093 : PLift (Upto 3093) := ⟨extend 1 b3092.down (by decide +kernel)⟩
def b3094 : PLift (Upto 3094) := ⟨extend 1 b3093.down (by decide +kernel)⟩
def b3095 : PLift (Upto 3095) := ⟨extend 1 b3094.down (by decide +kernel)⟩
def b3096 : PLift (Upto 3096) := ⟨extend 1 b3095.down (by decide +kernel)⟩
def b3097 : PLift (Upto 3097) := ⟨extend 1 b3096.down (by decide +kernel)⟩
def b3098 : PLift (Upto 3098) := ⟨extend 1 b3097.down (by decide +kernel)⟩
def b3099 : PLift (Upto 3099) := ⟨extend 1 b3098.down (by decide +kernel)⟩
def b3100 : PLift (Upto 3100) := ⟨extend 1 b3099.down (by decide +kernel)⟩
def b3101 : PLift (Upto 3101) := ⟨extend 1 b3100.down (by decide +kernel)⟩
def b3102 : PLift (Upto 3102) := ⟨extend 1 b3101.down (by decide +kernel)⟩
def b3103 : PLift (Upto 3103) := ⟨extend 1 b3102.down (by decide +kernel)⟩
def b3104 : PLift (Upto 3104) := ⟨extend 1 b3103.down (by decide +kernel)⟩
def b3105 : PLift (Upto 3105) := ⟨extend 1 b3104.down (by decide +kernel)⟩
def b3106 : PLift (Upto 3106) := ⟨extend 1 b3105.down (by decide +kernel)⟩
def b3107 : PLift (Upto 3107) := ⟨extend 1 b3106.down (by decide +kernel)⟩
def b3108 : PLift (Upto 3108) := ⟨extend 1 b3107.down (by decide +kernel)⟩
def b3109 : PLift (Upto 3109) := ⟨extend 1 b3108.down (by decide +kernel)⟩
def b3110 : PLift (Upto 3110) := ⟨extend 1 b3109.down (by decide +kernel)⟩
def b3111 : PLift (Upto 3111) := ⟨extend 1 b3110.down (by decide +kernel)⟩
def b3112 : PLift (Upto 3112) := ⟨extend 1 b3111.down (by decide +kernel)⟩
def b3113 : PLift (Upto 3113) := ⟨extend 1 b3112.down (by decide +kernel)⟩
def b3114 : PLift (Upto 3114) := ⟨extend 1 b3113.down (by decide +kernel)⟩
def b3115 : PLift (Upto 3115) := ⟨extend 1 b3114.down (by decide +kernel)⟩
def b3116 : PLift (Upto 3116) := ⟨extend 1 b3115.down (by decide +kernel)⟩
def b3117 : PLift (Upto 3117) := ⟨extend 1 b3116.down (by decide +kernel)⟩
def b3118 : PLift (Upto 3118) := ⟨extend 1 b3117.down (by decide +kernel)⟩
def b3119 : PLift (Upto 3119) := ⟨extend 1 b3118.down (by decide +kernel)⟩
def b3120 : PLift (Upto 3120) := ⟨extend 1 b3119.down (by decide +kernel)⟩
def b3121 : PLift (Upto 3121) := ⟨extend 1 b3120.down (by decide +kernel)⟩
def b3122 : PLift (Upto 3122) := ⟨extend 1 b3121.down (by decide +kernel)⟩
def b3123 : PLift (Upto 3123) := ⟨extend 1 b3122.down (by decide +kernel)⟩
def b3124 : PLift (Upto 3124) := ⟨extend 1 b3123.down (by decide +kernel)⟩
def b3125 : PLift (Upto 3125) := ⟨extend 1 b3124.down (by decide +kernel)⟩
def b3126 : PLift (Upto 3126) := ⟨extend 1 b3125.down (by decide +kernel)⟩
def b3127 : PLift (Upto 3127) := ⟨extend 1 b3126.down (by decide +kernel)⟩
def b3128 : PLift (Upto 3128) := ⟨extend 1 b3127.down (by decide +kernel)⟩
def b3129 : PLift (Upto 3129) := ⟨extend 1 b3128.down (by decide +kernel)⟩
def b3130 : PLift (Upto 3130) := ⟨extend 1 b3129.down (by decide +kernel)⟩
def b3131 : PLift (Upto 3131) := ⟨extend 1 b3130.down (by decide +kernel)⟩
def b3132 : PLift (Upto 3132) := ⟨extend 1 b3131.down (by decide +kernel)⟩
def b3133 : PLift (Upto 3133) := ⟨extend 1 b3132.down (by decide +kernel)⟩
def b3134 : PLift (Upto 3134) := ⟨extend 1 b3133.down (by decide +kernel)⟩
def b3135 : PLift (Upto 3135) := ⟨extend 1 b3134.down (by decide +kernel)⟩
def b3136 : PLift (Upto 3136) := ⟨extend 1 b3135.down (by decide +kernel)⟩
def b3137 : PLift (Upto 3137) := ⟨extend 1 b3136.down (by decide +kernel)⟩
def b3138 : PLift (Upto 3138) := ⟨extend 1 b3137.down (by decide +kernel)⟩
def b3139 : PLift (Upto 3139) := ⟨extend 1 b3138.down (by decide +kernel)⟩
def b3140 : PLift (Upto 3140) := ⟨extend 1 b3139.down (by decide +kernel)⟩
def b3141 : PLift (Upto 3141) := ⟨extend 1 b3140.down (by decide +kernel)⟩
def b3142 : PLift (Upto 3142) := ⟨extend 1 b3141.down (by decide +kernel)⟩
def b3143 : PLift (Upto 3143) := ⟨extend 1 b3142.down (by decide +kernel)⟩
def b3144 : PLift (Upto 3144) := ⟨extend 1 b3143.down (by decide +kernel)⟩
def b3145 : PLift (Upto 3145) := ⟨extend 1 b3144.down (by decide +kernel)⟩
def b3146 : PLift (Upto 3146) := ⟨extend 1 b3145.down (by decide +kernel)⟩
def b3147 : PLift (Upto 3147) := ⟨extend 1 b3146.down (by decide +kernel)⟩
def b3148 : PLift (Upto 3148) := ⟨extend 1 b3147.down (by decide +kernel)⟩
def b3149 : PLift (Upto 3149) := ⟨extend 1 b3148.down (by decide +kernel)⟩
def b3150 : PLift (Upto 3150) := ⟨extend 1 b3149.down (by decide +kernel)⟩
def b3151 : PLift (Upto 3151) := ⟨extend 1 b3150.down (by decide +kernel)⟩
def b3152 : PLift (Upto 3152) := ⟨extend 1 b3151.down (by decide +kernel)⟩
def b3153 : PLift (Upto 3153) := ⟨extend 1 b3152.down (by decide +kernel)⟩
def b3154 : PLift (Upto 3154) := ⟨extend 1 b3153.down (by decide +kernel)⟩
def b3155 : PLift (Upto 3155) := ⟨extend 1 b3154.down (by decide +kernel)⟩
def b3156 : PLift (Upto 3156) := ⟨extend 1 b3155.down (by decide +kernel)⟩
def b3157 : PLift (Upto 3157) := ⟨extend 1 b3156.down (by decide +kernel)⟩
def b3158 : PLift (Upto 3158) := ⟨extend 1 b3157.down (by decide +kernel)⟩
def b3159 : PLift (Upto 3159) := ⟨extend 1 b3158.down (by decide +kernel)⟩
def b3160 : PLift (Upto 3160) := ⟨extend 1 b3159.down (by decide +kernel)⟩
def b3161 : PLift (Upto 3161) := ⟨extend 1 b3160.down (by decide +kernel)⟩
def b3162 : PLift (Upto 3162) := ⟨extend 1 b3161.down (by decide +kernel)⟩
def b3163 : PLift (Upto 3163) := ⟨extend 1 b3162.down (by decide +kernel)⟩
def b3164 : PLift (Upto 3164) := ⟨extend 1 b3163.down (by decide +kernel)⟩
def b3165 : PLift (Upto 3165) := ⟨extend 1 b3164.down (by decide +kernel)⟩
def b3166 : PLift (Upto 3166) := ⟨extend 1 b3165.down (by decide +kernel)⟩
def b3167 : PLift (Upto 3167) := ⟨extend 1 b3166.down (by decide +kernel)⟩
def b3168 : PLift (Upto 3168) := ⟨extend 1 b3167.down (by decide +kernel)⟩
def b3169 : PLift (Upto 3169) := ⟨extend 1 b3168.down (by decide +kernel)⟩
def b3170 : PLift (Upto 3170) := ⟨extend 1 b3169.down (by decide +kernel)⟩
def b3171 : PLift (Upto 3171) := ⟨extend 1 b3170.down (by decide +kernel)⟩
def b3172 : PLift (Upto 3172) := ⟨extend 1 b3171.down (by decide +kernel)⟩
def b3173 : PLift (Upto 3173) := ⟨extend 1 b3172.down (by decide +kernel)⟩
def b3174 : PLift (Upto 3174) := ⟨extend 1 b3173.down (by decide +kernel)⟩
def b3175 : PLift (Upto 3175) := ⟨extend 1 b3174.down (by decide +kernel)⟩
def b3176 : PLift (Upto 3176) := ⟨extend 1 b3175.down (by decide +kernel)⟩
def b3177 : PLift (Upto 3177) := ⟨extend 1 b3176.down (by decide +kernel)⟩
def b3178 : PLift (Upto 3178) := ⟨extend 1 b3177.down (by decide +kernel)⟩
def b3179 : PLift (Upto 3179) := ⟨extend 1 b3178.down (by decide +kernel)⟩
def b3180 : PLift (Upto 3180) := ⟨extend 1 b3179.down (by decide +kernel)⟩
def b3181 : PLift (Upto 3181) := ⟨extend 1 b3180.down (by decide +kernel)⟩
def b3182 : PLift (Upto 3182) := ⟨extend 1 b3181.down (by decide +kernel)⟩
def b3183 : PLift (Upto 3183) := ⟨extend 1 b3182.down (by decide +kernel)⟩
def b3184 : PLift (Upto 3184) := ⟨extend 1 b3183.down (by decide +kernel)⟩
def b3185 : PLift (Upto 3185) := ⟨extend 1 b3184.down (by decide +kernel)⟩
def b3186 : PLift (Upto 3186) := ⟨extend 1 b3185.down (by decide +kernel)⟩
def b3187 : PLift (Upto 3187) := ⟨extend 1 b3186.down (by decide +kernel)⟩
def b3188 : PLift (Upto 3188) := ⟨extend 1 b3187.down (by decide +kernel)⟩
def b3189 : PLift (Upto 3189) := ⟨extend 1 b3188.down (by decide +kernel)⟩
def b3190 : PLift (Upto 3190) := ⟨extend 1 b3189.down (by decide +kernel)⟩
def b3191 : PLift (Upto 3191) := ⟨extend 1 b3190.down (by decide +kernel)⟩
def b3192 : PLift (Upto 3192) := ⟨extend 1 b3191.down (by decide +kernel)⟩
def b3193 : PLift (Upto 3193) := ⟨extend 1 b3192.down (by decide +kernel)⟩
def b3194 : PLift (Upto 3194) := ⟨extend 1 b3193.down (by decide +kernel)⟩
def b3195 : PLift (Upto 3195) := ⟨extend 1 b3194.down (by decide +kernel)⟩
def b3196 : PLift (Upto 3196) := ⟨extend 1 b3195.down (by decide +kernel)⟩
def b3197 : PLift (Upto 3197) := ⟨extend 1 b3196.down (by decide +kernel)⟩
def b3198 : PLift (Upto 3198) := ⟨extend 1 b3197.down (by decide +kernel)⟩
def b3199 : PLift (Upto 3199) := ⟨extend 1 b3198.down (by decide +kernel)⟩
def b3200 : PLift (Upto 3200) := ⟨extend 1 b3199.down (by decide +kernel)⟩
def b3201 : PLift (Upto 3201) := ⟨extend 1 b3200.down (by decide +kernel)⟩
def b3202 : PLift (Upto 3202) := ⟨extend 1 b3201.down (by decide +kernel)⟩
def b3203 : PLift (Upto 3203) := ⟨extend 1 b3202.down (by decide +kernel)⟩
def b3204 : PLift (Upto 3204) := ⟨extend 1 b3203.down (by decide +kernel)⟩
def b3205 : PLift (Upto 3205) := ⟨extend 1 b3204.down (by decide +kernel)⟩
def b3206 : PLift (Upto 3206) := ⟨extend 1 b3205.down (by decide +kernel)⟩
def b3207 : PLift (Upto 3207) := ⟨extend 1 b3206.down (by decide +kernel)⟩
def b3208 : PLift (Upto 3208) := ⟨extend 1 b3207.down (by decide +kernel)⟩
def b3209 : PLift (Upto 3209) := ⟨extend 1 b3208.down (by decide +kernel)⟩
def b3210 : PLift (Upto 3210) := ⟨extend 1 b3209.down (by decide +kernel)⟩
def b3211 : PLift (Upto 3211) := ⟨extend 1 b3210.down (by decide +kernel)⟩
def b3212 : PLift (Upto 3212) := ⟨extend 1 b3211.down (by decide +kernel)⟩
def b3213 : PLift (Upto 3213) := ⟨extend 1 b3212.down (by decide +kernel)⟩
def b3214 : PLift (Upto 3214) := ⟨extend 1 b3213.down (by decide +kernel)⟩
def b3215 : PLift (Upto 3215) := ⟨extend 1 b3214.down (by decide +kernel)⟩
def b3216 : PLift (Upto 3216) := ⟨extend 1 b3215.down (by decide +kernel)⟩
def b3217 : PLift (Upto 3217) := ⟨extend 1 b3216.down (by decide +kernel)⟩
def b3218 : PLift (Upto 3218) := ⟨extend 1 b3217.down (by decide +kernel)⟩
def b3219 : PLift (Upto 3219) := ⟨extend 1 b3218.down (by decide +kernel)⟩
def b3220 : PLift (Upto 3220) := ⟨extend 1 b3219.down (by decide +kernel)⟩
def b3221 : PLift (Upto 3221) := ⟨extend 1 b3220.down (by decide +kernel)⟩
def b3222 : PLift (Upto 3222) := ⟨extend 1 b3221.down (by decide +kernel)⟩
def b3223 : PLift (Upto 3223) := ⟨extend 1 b3222.down (by decide +kernel)⟩
def b3224 : PLift (Upto 3224) := ⟨extend 1 b3223.down (by decide +kernel)⟩
def b3225 : PLift (Upto 3225) := ⟨extend 1 b3224.down (by decide +kernel)⟩
def b3226 : PLift (Upto 3226) := ⟨extend 1 b3225.down (by decide +kernel)⟩
def b3227 : PLift (Upto 3227) := ⟨extend 1 b3226.down (by decide +kernel)⟩
def b3228 : PLift (Upto 3228) := ⟨extend 1 b3227.down (by decide +kernel)⟩
def b3229 : PLift (Upto 3229) := ⟨extend 1 b3228.down (by decide +kernel)⟩
def b3230 : PLift (Upto 3230) := ⟨extend 1 b3229.down (by decide +kernel)⟩
def b3231 : PLift (Upto 3231) := ⟨extend 1 b3230.down (by decide +kernel)⟩
def b3232 : PLift (Upto 3232) := ⟨extend 1 b3231.down (by decide +kernel)⟩
def b3233 : PLift (Upto 3233) := ⟨extend 1 b3232.down (by decide +kernel)⟩
def b3234 : PLift (Upto 3234) := ⟨extend 1 b3233.down (by decide +kernel)⟩
def b3235 : PLift (Upto 3235) := ⟨extend 1 b3234.down (by decide +kernel)⟩
def b3236 : PLift (Upto 3236) := ⟨extend 1 b3235.down (by decide +kernel)⟩
def b3237 : PLift (Upto 3237) := ⟨extend 1 b3236.down (by decide +kernel)⟩
def b3238 : PLift (Upto 3238) := ⟨extend 1 b3237.down (by decide +kernel)⟩
def b3239 : PLift (Upto 3239) := ⟨extend 1 b3238.down (by decide +kernel)⟩
def b3240 : PLift (Upto 3240) := ⟨extend 1 b3239.down (by decide +kernel)⟩
def b3241 : PLift (Upto 3241) := ⟨extend 1 b3240.down (by decide +kernel)⟩
def b3242 : PLift (Upto 3242) := ⟨extend 1 b3241.down (by decide +kernel)⟩
def b3243 : PLift (Upto 3243) := ⟨extend 1 b3242.down (by decide +kernel)⟩
def b3244 : PLift (Upto 3244) := ⟨extend 1 b3243.down (by decide +kernel)⟩
def b3245 : PLift (Upto 3245) := ⟨extend 1 b3244.down (by decide +kernel)⟩
def b3246 : PLift (Upto 3246) := ⟨extend 1 b3245.down (by decide +kernel)⟩
def b3247 : PLift (Upto 3247) := ⟨extend 1 b3246.down (by decide +kernel)⟩
def b3248 : PLift (Upto 3248) := ⟨extend 1 b3247.down (by decide +kernel)⟩
def b3249 : PLift (Upto 3249) := ⟨extend 1 b3248.down (by decide +kernel)⟩
def b3250 : PLift (Upto 3250) := ⟨extend 1 b3249.down (by decide +kernel)⟩
def b3251 : PLift (Upto 3251) := ⟨extend 1 b3250.down (by decide +kernel)⟩
def b3252 : PLift (Upto 3252) := ⟨extend 1 b3251.down (by decide +kernel)⟩
def b3253 : PLift (Upto 3253) := ⟨extend 1 b3252.down (by decide +kernel)⟩
def b3254 : PLift (Upto 3254) := ⟨extend 1 b3253.down (by decide +kernel)⟩
def b3255 : PLift (Upto 3255) := ⟨extend 1 b3254.down (by decide +kernel)⟩
def b3256 : PLift (Upto 3256) := ⟨extend 1 b3255.down (by decide +kernel)⟩
def b3257 : PLift (Upto 3257) := ⟨extend 1 b3256.down (by decide +kernel)⟩
def b3258 : PLift (Upto 3258) := ⟨extend 1 b3257.down (by decide +kernel)⟩
def b3259 : PLift (Upto 3259) := ⟨extend 1 b3258.down (by decide +kernel)⟩
def b3260 : PLift (Upto 3260) := ⟨extend 1 b3259.down (by decide +kernel)⟩
def b3261 : PLift (Upto 3261) := ⟨extend 1 b3260.down (by decide +kernel)⟩
def b3262 : PLift (Upto 3262) := ⟨extend 1 b3261.down (by decide +kernel)⟩
def b3263 : PLift (Upto 3263) := ⟨extend 1 b3262.down (by decide +kernel)⟩
def b3264 : PLift (Upto 3264) := ⟨extend 1 b3263.down (by decide +kernel)⟩
def b3265 : PLift (Upto 3265) := ⟨extend 1 b3264.down (by decide +kernel)⟩
def b3266 : PLift (Upto 3266) := ⟨extend 1 b3265.down (by decide +kernel)⟩
def b3267 : PLift (Upto 3267) := ⟨extend 1 b3266.down (by decide +kernel)⟩
def b3268 : PLift (Upto 3268) := ⟨extend 1 b3267.down (by decide +kernel)⟩
def b3269 : PLift (Upto 3269) := ⟨extend 1 b3268.down (by decide +kernel)⟩
def b3270 : PLift (Upto 3270) := ⟨extend 1 b3269.down (by decide +kernel)⟩
def b3271 : PLift (Upto 3271) := ⟨extend 1 b3270.down (by decide +kernel)⟩
def b3272 : PLift (Upto 3272) := ⟨extend 1 b3271.down (by decide +kernel)⟩
def b3273 : PLift (Upto 3273) := ⟨extend 1 b3272.down (by decide +kernel)⟩
def b3274 : PLift (Upto 3274) := ⟨extend 1 b3273.down (by decide +kernel)⟩
def b3275 : PLift (Upto 3275) := ⟨extend 1 b3274.down (by decide +kernel)⟩
def b3276 : PLift (Upto 3276) := ⟨extend 1 b3275.down (by decide +kernel)⟩
def b3277 : PLift (Upto 3277) := ⟨extend 1 b3276.down (by decide +kernel)⟩
def b3278 : PLift (Upto 3278) := ⟨extend 1 b3277.down (by decide +kernel)⟩
def b3279 : PLift (Upto 3279) := ⟨extend 1 b3278.down (by decide +kernel)⟩
def b3280 : PLift (Upto 3280) := ⟨extend 1 b3279.down (by decide +kernel)⟩
def b3281 : PLift (Upto 3281) := ⟨extend 1 b3280.down (by decide +kernel)⟩
def b3282 : PLift (Upto 3282) := ⟨extend 1 b3281.down (by decide +kernel)⟩
def b3283 : PLift (Upto 3283) := ⟨extend 1 b3282.down (by decide +kernel)⟩
def b3284 : PLift (Upto 3284) := ⟨extend 1 b3283.down (by decide +kernel)⟩
def b3285 : PLift (Upto 3285) := ⟨extend 1 b3284.down (by decide +kernel)⟩
def b3286 : PLift (Upto 3286) := ⟨extend 1 b3285.down (by decide +kernel)⟩
def b3287 : PLift (Upto 3287) := ⟨extend 1 b3286.down (by decide +kernel)⟩
def b3288 : PLift (Upto 3288) := ⟨extend 1 b3287.down (by decide +kernel)⟩
def b3289 : PLift (Upto 3289) := ⟨extend 1 b3288.down (by decide +kernel)⟩
def b3290 : PLift (Upto 3290) := ⟨extend 1 b3289.down (by decide +kernel)⟩
def b3291 : PLift (Upto 3291) := ⟨extend 1 b3290.down (by decide +kernel)⟩
def b3292 : PLift (Upto 3292) := ⟨extend 1 b3291.down (by decide +kernel)⟩
def b3293 : PLift (Upto 3293) := ⟨extend 1 b3292.down (by decide +kernel)⟩
def b3294 : PLift (Upto 3294) := ⟨extend 1 b3293.down (by decide +kernel)⟩
def b3295 : PLift (Upto 3295) := ⟨extend 1 b3294.down (by decide +kernel)⟩
def b3296 : PLift (Upto 3296) := ⟨extend 1 b3295.down (by decide +kernel)⟩
def b3297 : PLift (Upto 3297) := ⟨extend 1 b3296.down (by decide +kernel)⟩
def b3298 : PLift (Upto 3298) := ⟨extend 1 b3297.down (by decide +kernel)⟩
def b3299 : PLift (Upto 3299) := ⟨extend 1 b3298.down (by decide +kernel)⟩
def b3300 : PLift (Upto 3300) := ⟨extend 1 b3299.down (by decide +kernel)⟩
def b3301 : PLift (Upto 3301) := ⟨extend 1 b3300.down (by decide +kernel)⟩
def b3302 : PLift (Upto 3302) := ⟨extend 1 b3301.down (by decide +kernel)⟩
def b3303 : PLift (Upto 3303) := ⟨extend 1 b3302.down (by decide +kernel)⟩
def b3304 : PLift (Upto 3304) := ⟨extend 1 b3303.down (by decide +kernel)⟩
def b3305 : PLift (Upto 3305) := ⟨extend 1 b3304.down (by decide +kernel)⟩
def b3306 : PLift (Upto 3306) := ⟨extend 1 b3305.down (by decide +kernel)⟩
def b3307 : PLift (Upto 3307) := ⟨extend 1 b3306.down (by decide +kernel)⟩
def b3308 : PLift (Upto 3308) := ⟨extend 1 b3307.down (by decide +kernel)⟩
def b3309 : PLift (Upto 3309) := ⟨extend 1 b3308.down (by decide +kernel)⟩
def b3310 : PLift (Upto 3310) := ⟨extend 1 b3309.down (by decide +kernel)⟩
def b3311 : PLift (Upto 3311) := ⟨extend 1 b3310.down (by decide +kernel)⟩
def b3312 : PLift (Upto 3312) := ⟨extend 1 b3311.down (by decide +kernel)⟩
def b3313 : PLift (Upto 3313) := ⟨extend 1 b3312.down (by decide +kernel)⟩
def b3314 : PLift (Upto 3314) := ⟨extend 1 b3313.down (by decide +kernel)⟩
def b3315 : PLift (Upto 3315) := ⟨extend 1 b3314.down (by decide +kernel)⟩
def b3316 : PLift (Upto 3316) := ⟨extend 1 b3315.down (by decide +kernel)⟩
def b3317 : PLift (Upto 3317) := ⟨extend 1 b3316.down (by decide +kernel)⟩
def b3318 : PLift (Upto 3318) := ⟨extend 1 b3317.down (by decide +kernel)⟩
def b3319 : PLift (Upto 3319) := ⟨extend 1 b3318.down (by decide +kernel)⟩
def b3320 : PLift (Upto 3320) := ⟨extend 1 b3319.down (by decide +kernel)⟩
def b3321 : PLift (Upto 3321) := ⟨extend 1 b3320.down (by decide +kernel)⟩
def b3322 : PLift (Upto 3322) := ⟨extend 1 b3321.down (by decide +kernel)⟩
def b3323 : PLift (Upto 3323) := ⟨extend 1 b3322.down (by decide +kernel)⟩
def b3324 : PLift (Upto 3324) := ⟨extend 1 b3323.down (by decide +kernel)⟩
def b3325 : PLift (Upto 3325) := ⟨extend 1 b3324.down (by decide +kernel)⟩
def b3326 : PLift (Upto 3326) := ⟨extend 1 b3325.down (by decide +kernel)⟩
def b3327 : PLift (Upto 3327) := ⟨extend 1 b3326.down (by decide +kernel)⟩
def b3328 : PLift (Upto 3328) := ⟨extend 1 b3327.down (by decide +kernel)⟩
def b3329 : PLift (Upto 3329) := ⟨extend 1 b3328.down (by decide +kernel)⟩
def b3330 : PLift (Upto 3330) := ⟨extend 1 b3329.down (by decide +kernel)⟩
def b3331 : PLift (Upto 3331) := ⟨extend 1 b3330.down (by decide +kernel)⟩
def b3332 : PLift (Upto 3332) := ⟨extend 1 b3331.down (by decide +kernel)⟩
def b3333 : PLift (Upto 3333) := ⟨extend 1 b3332.down (by decide +kernel)⟩
def b3334 : PLift (Upto 3334) := ⟨extend 1 b3333.down (by decide +kernel)⟩
def b3335 : PLift (Upto 3335) := ⟨extend 1 b3334.down (by decide +kernel)⟩
def b3336 : PLift (Upto 3336) := ⟨extend 1 b3335.down (by decide +kernel)⟩
def b3337 : PLift (Upto 3337) := ⟨extend 1 b3336.down (by decide +kernel)⟩
def b3338 : PLift (Upto 3338) := ⟨extend 1 b3337.down (by decide +kernel)⟩
def b3339 : PLift (Upto 3339) := ⟨extend 1 b3338.down (by decide +kernel)⟩
def b3340 : PLift (Upto 3340) := ⟨extend 1 b3339.down (by decide +kernel)⟩
def b3341 : PLift (Upto 3341) := ⟨extend 1 b3340.down (by decide +kernel)⟩
def b3342 : PLift (Upto 3342) := ⟨extend 1 b3341.down (by decide +kernel)⟩
def b3343 : PLift (Upto 3343) := ⟨extend 1 b3342.down (by decide +kernel)⟩
def b3344 : PLift (Upto 3344) := ⟨extend 1 b3343.down (by decide +kernel)⟩
def b3345 : PLift (Upto 3345) := ⟨extend 1 b3344.down (by decide +kernel)⟩
def b3346 : PLift (Upto 3346) := ⟨extend 1 b3345.down (by decide +kernel)⟩
def b3347 : PLift (Upto 3347) := ⟨extend 1 b3346.down (by decide +kernel)⟩
def b3348 : PLift (Upto 3348) := ⟨extend 1 b3347.down (by decide +kernel)⟩
def b3349 : PLift (Upto 3349) := ⟨extend 1 b3348.down (by decide +kernel)⟩
def b3350 : PLift (Upto 3350) := ⟨extend 1 b3349.down (by decide +kernel)⟩
def b3351 : PLift (Upto 3351) := ⟨extend 1 b3350.down (by decide +kernel)⟩
def b3352 : PLift (Upto 3352) := ⟨extend 1 b3351.down (by decide +kernel)⟩
def b3353 : PLift (Upto 3353) := ⟨extend 1 b3352.down (by decide +kernel)⟩
def b3354 : PLift (Upto 3354) := ⟨extend 1 b3353.down (by decide +kernel)⟩
def b3355 : PLift (Upto 3355) := ⟨extend 1 b3354.down (by decide +kernel)⟩
def b3356 : PLift (Upto 3356) := ⟨extend 1 b3355.down (by decide +kernel)⟩
def b3357 : PLift (Upto 3357) := ⟨extend 1 b3356.down (by decide +kernel)⟩
def b3358 : PLift (Upto 3358) := ⟨extend 1 b3357.down (by decide +kernel)⟩
def b3359 : PLift (Upto 3359) := ⟨extend 1 b3358.down (by decide +kernel)⟩
def b3360 : PLift (Upto 3360) := ⟨extend 1 b3359.down (by decide +kernel)⟩
def b3361 : PLift (Upto 3361) := ⟨extend 1 b3360.down (by decide +kernel)⟩
def b3362 : PLift (Upto 3362) := ⟨extend 1 b3361.down (by decide +kernel)⟩
def b3363 : PLift (Upto 3363) := ⟨extend 1 b3362.down (by decide +kernel)⟩
def b3364 : PLift (Upto 3364) := ⟨extend 1 b3363.down (by decide +kernel)⟩
def b3365 : PLift (Upto 3365) := ⟨extend 1 b3364.down (by decide +kernel)⟩
def b3366 : PLift (Upto 3366) := ⟨extend 1 b3365.down (by decide +kernel)⟩
def b3367 : PLift (Upto 3367) := ⟨extend 1 b3366.down (by decide +kernel)⟩
def b3368 : PLift (Upto 3368) := ⟨extend 1 b3367.down (by decide +kernel)⟩
def b3369 : PLift (Upto 3369) := ⟨extend 1 b3368.down (by decide +kernel)⟩
def b3370 : PLift (Upto 3370) := ⟨extend 1 b3369.down (by decide +kernel)⟩
def b3371 : PLift (Upto 3371) := ⟨extend 1 b3370.down (by decide +kernel)⟩
def b3372 : PLift (Upto 3372) := ⟨extend 1 b3371.down (by decide +kernel)⟩
def b3373 : PLift (Upto 3373) := ⟨extend 1 b3372.down (by decide +kernel)⟩
def b3374 : PLift (Upto 3374) := ⟨extend 1 b3373.down (by decide +kernel)⟩
def b3375 : PLift (Upto 3375) := ⟨extend 1 b3374.down (by decide +kernel)⟩
def b3376 : PLift (Upto 3376) := ⟨extend 1 b3375.down (by decide +kernel)⟩
def b3377 : PLift (Upto 3377) := ⟨extend 1 b3376.down (by decide +kernel)⟩
def b3378 : PLift (Upto 3378) := ⟨extend 1 b3377.down (by decide +kernel)⟩
def b3379 : PLift (Upto 3379) := ⟨extend 1 b3378.down (by decide +kernel)⟩
def b3380 : PLift (Upto 3380) := ⟨extend 1 b3379.down (by decide +kernel)⟩
def b3381 : PLift (Upto 3381) := ⟨extend 1 b3380.down (by decide +kernel)⟩
def b3382 : PLift (Upto 3382) := ⟨extend 1 b3381.down (by decide +kernel)⟩
def b3383 : PLift (Upto 3383) := ⟨extend 1 b3382.down (by decide +kernel)⟩
def b3384 : PLift (Upto 3384) := ⟨extend 1 b3383.down (by decide +kernel)⟩
def b3385 : PLift (Upto 3385) := ⟨extend 1 b3384.down (by decide +kernel)⟩
def b3386 : PLift (Upto 3386) := ⟨extend 1 b3385.down (by decide +kernel)⟩
def b3387 : PLift (Upto 3387) := ⟨extend 1 b3386.down (by decide +kernel)⟩
def b3388 : PLift (Upto 3388) := ⟨extend 1 b3387.down (by decide +kernel)⟩
def b3389 : PLift (Upto 3389) := ⟨extend 1 b3388.down (by decide +kernel)⟩
def b3390 : PLift (Upto 3390) := ⟨extend 1 b3389.down (by decide +kernel)⟩
def b3391 : PLift (Upto 3391) := ⟨extend 1 b3390.down (by decide +kernel)⟩
def b3392 : PLift (Upto 3392) := ⟨extend 1 b3391.down (by decide +kernel)⟩
def b3393 : PLift (Upto 3393) := ⟨extend 1 b3392.down (by decide +kernel)⟩
def b3394 : PLift (Upto 3394) := ⟨extend 1 b3393.down (by decide +kernel)⟩
def b3395 : PLift (Upto 3395) := ⟨extend 1 b3394.down (by decide +kernel)⟩
def b3396 : PLift (Upto 3396) := ⟨extend 1 b3395.down (by decide +kernel)⟩
def b3397 : PLift (Upto 3397) := ⟨extend 1 b3396.down (by decide +kernel)⟩
def b3398 : PLift (Upto 3398) := ⟨extend 1 b3397.down (by decide +kernel)⟩
def b3399 : PLift (Upto 3399) := ⟨extend 1 b3398.down (by decide +kernel)⟩
def b3400 : PLift (Upto 3400) := ⟨extend 1 b3399.down (by decide +kernel)⟩
def b3401 : PLift (Upto 3401) := ⟨extend 1 b3400.down (by decide +kernel)⟩
def b3402 : PLift (Upto 3402) := ⟨extend 1 b3401.down (by decide +kernel)⟩
def b3403 : PLift (Upto 3403) := ⟨extend 1 b3402.down (by decide +kernel)⟩
def b3404 : PLift (Upto 3404) := ⟨extend 1 b3403.down (by decide +kernel)⟩
def b3405 : PLift (Upto 3405) := ⟨extend 1 b3404.down (by decide +kernel)⟩
def b3406 : PLift (Upto 3406) := ⟨extend 1 b3405.down (by decide +kernel)⟩
def b3407 : PLift (Upto 3407) := ⟨extend 1 b3406.down (by decide +kernel)⟩
def b3408 : PLift (Upto 3408) := ⟨extend 1 b3407.down (by decide +kernel)⟩
def b3409 : PLift (Upto 3409) := ⟨extend 1 b3408.down (by decide +kernel)⟩
def b3410 : PLift (Upto 3410) := ⟨extend 1 b3409.down (by decide +kernel)⟩
def b3411 : PLift (Upto 3411) := ⟨extend 1 b3410.down (by decide +kernel)⟩
def b3412 : PLift (Upto 3412) := ⟨extend 1 b3411.down (by decide +kernel)⟩
def b3413 : PLift (Upto 3413) := ⟨extend 1 b3412.down (by decide +kernel)⟩
def b3414 : PLift (Upto 3414) := ⟨extend 1 b3413.down (by decide +kernel)⟩
def b3415 : PLift (Upto 3415) := ⟨extend 1 b3414.down (by decide +kernel)⟩
def b3416 : PLift (Upto 3416) := ⟨extend 1 b3415.down (by decide +kernel)⟩
def b3417 : PLift (Upto 3417) := ⟨extend 1 b3416.down (by decide +kernel)⟩
def b3418 : PLift (Upto 3418) := ⟨extend 1 b3417.down (by decide +kernel)⟩
def b3419 : PLift (Upto 3419) := ⟨extend 1 b3418.down (by decide +kernel)⟩
def b3420 : PLift (Upto 3420) := ⟨extend 1 b3419.down (by decide +kernel)⟩
def b3421 : PLift (Upto 3421) := ⟨extend 1 b3420.down (by decide +kernel)⟩
def b3422 : PLift (Upto 3422) := ⟨extend 1 b3421.down (by decide +kernel)⟩
def b3423 : PLift (Upto 3423) := ⟨extend 1 b3422.down (by decide +kernel)⟩
def b3424 : PLift (Upto 3424) := ⟨extend 1 b3423.down (by decide +kernel)⟩
def b3425 : PLift (Upto 3425) := ⟨extend 1 b3424.down (by decide +kernel)⟩
def b3426 : PLift (Upto 3426) := ⟨extend 1 b3425.down (by decide +kernel)⟩
def b3427 : PLift (Upto 3427) := ⟨extend 1 b3426.down (by decide +kernel)⟩
def b3428 : PLift (Upto 3428) := ⟨extend 1 b3427.down (by decide +kernel)⟩
def b3429 : PLift (Upto 3429) := ⟨extend 1 b3428.down (by decide +kernel)⟩
def b3430 : PLift (Upto 3430) := ⟨extend 1 b3429.down (by decide +kernel)⟩
def b3431 : PLift (Upto 3431) := ⟨extend 1 b3430.down (by decide +kernel)⟩
def b3432 : PLift (Upto 3432) := ⟨extend 1 b3431.down (by decide +kernel)⟩
def b3433 : PLift (Upto 3433) := ⟨extend 1 b3432.down (by decide +kernel)⟩
def b3434 : PLift (Upto 3434) := ⟨extend 1 b3433.down (by decide +kernel)⟩
def b3435 : PLift (Upto 3435) := ⟨extend 1 b3434.down (by decide +kernel)⟩
def b3436 : PLift (Upto 3436) := ⟨extend 1 b3435.down (by decide +kernel)⟩
def b3437 : PLift (Upto 3437) := ⟨extend 1 b3436.down (by decide +kernel)⟩
def b3438 : PLift (Upto 3438) := ⟨extend 1 b3437.down (by decide +kernel)⟩
def b3439 : PLift (Upto 3439) := ⟨extend 1 b3438.down (by decide +kernel)⟩
def b3440 : PLift (Upto 3440) := ⟨extend 1 b3439.down (by decide +kernel)⟩
def b3441 : PLift (Upto 3441) := ⟨extend 1 b3440.down (by decide +kernel)⟩
def b3442 : PLift (Upto 3442) := ⟨extend 1 b3441.down (by decide +kernel)⟩
def b3443 : PLift (Upto 3443) := ⟨extend 1 b3442.down (by decide +kernel)⟩
def b3444 : PLift (Upto 3444) := ⟨extend 1 b3443.down (by decide +kernel)⟩
def b3445 : PLift (Upto 3445) := ⟨extend 1 b3444.down (by decide +kernel)⟩
def b3446 : PLift (Upto 3446) := ⟨extend 1 b3445.down (by decide +kernel)⟩
def b3447 : PLift (Upto 3447) := ⟨extend 1 b3446.down (by decide +kernel)⟩
def b3448 : PLift (Upto 3448) := ⟨extend 1 b3447.down (by decide +kernel)⟩
def b3449 : PLift (Upto 3449) := ⟨extend 1 b3448.down (by decide +kernel)⟩
def b3450 : PLift (Upto 3450) := ⟨extend 1 b3449.down (by decide +kernel)⟩
def b3451 : PLift (Upto 3451) := ⟨extend 1 b3450.down (by decide +kernel)⟩
def b3452 : PLift (Upto 3452) := ⟨extend 1 b3451.down (by decide +kernel)⟩
def b3453 : PLift (Upto 3453) := ⟨extend 1 b3452.down (by decide +kernel)⟩
def b3454 : PLift (Upto 3454) := ⟨extend 1 b3453.down (by decide +kernel)⟩
def b3455 : PLift (Upto 3455) := ⟨extend 1 b3454.down (by decide +kernel)⟩
def b3456 : PLift (Upto 3456) := ⟨extend 1 b3455.down (by decide +kernel)⟩
def b3457 : PLift (Upto 3457) := ⟨extend 1 b3456.down (by decide +kernel)⟩
def b3458 : PLift (Upto 3458) := ⟨extend 1 b3457.down (by decide +kernel)⟩
def b3459 : PLift (Upto 3459) := ⟨extend 1 b3458.down (by decide +kernel)⟩
def b3460 : PLift (Upto 3460) := ⟨extend 1 b3459.down (by decide +kernel)⟩
def b3461 : PLift (Upto 3461) := ⟨extend 1 b3460.down (by decide +kernel)⟩
def b3462 : PLift (Upto 3462) := ⟨extend 1 b3461.down (by decide +kernel)⟩
def b3463 : PLift (Upto 3463) := ⟨extend 1 b3462.down (by decide +kernel)⟩
def b3464 : PLift (Upto 3464) := ⟨extend 1 b3463.down (by decide +kernel)⟩
def b3465 : PLift (Upto 3465) := ⟨extend 1 b3464.down (by decide +kernel)⟩
def b3466 : PLift (Upto 3466) := ⟨extend 1 b3465.down (by decide +kernel)⟩
def b3467 : PLift (Upto 3467) := ⟨extend 1 b3466.down (by decide +kernel)⟩
def b3468 : PLift (Upto 3468) := ⟨extend 1 b3467.down (by decide +kernel)⟩
def b3469 : PLift (Upto 3469) := ⟨extend 1 b3468.down (by decide +kernel)⟩
def b3470 : PLift (Upto 3470) := ⟨extend 1 b3469.down (by decide +kernel)⟩
def b3471 : PLift (Upto 3471) := ⟨extend 1 b3470.down (by decide +kernel)⟩
def b3472 : PLift (Upto 3472) := ⟨extend 1 b3471.down (by decide +kernel)⟩
def b3473 : PLift (Upto 3473) := ⟨extend 1 b3472.down (by decide +kernel)⟩
def b3474 : PLift (Upto 3474) := ⟨extend 1 b3473.down (by decide +kernel)⟩
def b3475 : PLift (Upto 3475) := ⟨extend 1 b3474.down (by decide +kernel)⟩
def b3476 : PLift (Upto 3476) := ⟨extend 1 b3475.down (by decide +kernel)⟩
def b3477 : PLift (Upto 3477) := ⟨extend 1 b3476.down (by decide +kernel)⟩
def b3478 : PLift (Upto 3478) := ⟨extend 1 b3477.down (by decide +kernel)⟩
def b3479 : PLift (Upto 3479) := ⟨extend 1 b3478.down (by decide +kernel)⟩
def b3480 : PLift (Upto 3480) := ⟨extend 1 b3479.down (by decide +kernel)⟩
def b3481 : PLift (Upto 3481) := ⟨extend 1 b3480.down (by decide +kernel)⟩
def b3482 : PLift (Upto 3482) := ⟨extend 1 b3481.down (by decide +kernel)⟩
def b3483 : PLift (Upto 3483) := ⟨extend 1 b3482.down (by decide +kernel)⟩
def b3484 : PLift (Upto 3484) := ⟨extend 1 b3483.down (by decide +kernel)⟩
def b3485 : PLift (Upto 3485) := ⟨extend 1 b3484.down (by decide +kernel)⟩
def b3486 : PLift (Upto 3486) := ⟨extend 1 b3485.down (by decide +kernel)⟩
def b3487 : PLift (Upto 3487) := ⟨extend 1 b3486.down (by decide +kernel)⟩
def b3488 : PLift (Upto 3488) := ⟨extend 1 b3487.down (by decide +kernel)⟩
def b3489 : PLift (Upto 3489) := ⟨extend 1 b3488.down (by decide +kernel)⟩
def b3490 : PLift (Upto 3490) := ⟨extend 1 b3489.down (by decide +kernel)⟩
def b3491 : PLift (Upto 3491) := ⟨extend 1 b3490.down (by decide +kernel)⟩
def b3492 : PLift (Upto 3492) := ⟨extend 1 b3491.down (by decide +kernel)⟩
def b3493 : PLift (Upto 3493) := ⟨extend 1 b3492.down (by decide +kernel)⟩
def b3494 : PLift (Upto 3494) := ⟨extend 1 b3493.down (by decide +kernel)⟩
def b3495 : PLift (Upto 3495) := ⟨extend 1 b3494.down (by decide +kernel)⟩
def b3496 : PLift (Upto 3496) := ⟨extend 1 b3495.down (by decide +kernel)⟩
def b3497 : PLift (Upto 3497) := ⟨extend 1 b3496.down (by decide +kernel)⟩
def b3498 : PLift (Upto 3498) := ⟨extend 1 b3497.down (by decide +kernel)⟩
def b3499 : PLift (Upto 3499) := ⟨extend 1 b3498.down (by decide +kernel)⟩
def b3500 : PLift (Upto 3500) := ⟨extend 1 b3499.down (by decide +kernel)⟩
def b3501 : PLift (Upto 3501) := ⟨extend 1 b3500.down (by decide +kernel)⟩
def b3502 : PLift (Upto 3502) := ⟨extend 1 b3501.down (by decide +kernel)⟩
def b3503 : PLift (Upto 3503) := ⟨extend 1 b3502.down (by decide +kernel)⟩
def b3504 : PLift (Upto 3504) := ⟨extend 1 b3503.down (by decide +kernel)⟩
def b3505 : PLift (Upto 3505) := ⟨extend 1 b3504.down (by decide +kernel)⟩
def b3506 : PLift (Upto 3506) := ⟨extend 1 b3505.down (by decide +kernel)⟩
def b3507 : PLift (Upto 3507) := ⟨extend 1 b3506.down (by decide +kernel)⟩
def b3508 : PLift (Upto 3508) := ⟨extend 1 b3507.down (by decide +kernel)⟩
def b3509 : PLift (Upto 3509) := ⟨extend 1 b3508.down (by decide +kernel)⟩
def b3510 : PLift (Upto 3510) := ⟨extend 1 b3509.down (by decide +kernel)⟩
def b3511 : PLift (Upto 3511) := ⟨extend 1 b3510.down (by decide +kernel)⟩
def b3512 : PLift (Upto 3512) := ⟨extend 1 b3511.down (by decide +kernel)⟩
def b3513 : PLift (Upto 3513) := ⟨extend 1 b3512.down (by decide +kernel)⟩
def b3514 : PLift (Upto 3514) := ⟨extend 1 b3513.down (by decide +kernel)⟩
def b3515 : PLift (Upto 3515) := ⟨extend 1 b3514.down (by decide +kernel)⟩
def b3516 : PLift (Upto 3516) := ⟨extend 1 b3515.down (by decide +kernel)⟩
def b3517 : PLift (Upto 3517) := ⟨extend 1 b3516.down (by decide +kernel)⟩
def b3518 : PLift (Upto 3518) := ⟨extend 1 b3517.down (by decide +kernel)⟩
def b3519 : PLift (Upto 3519) := ⟨extend 1 b3518.down (by decide +kernel)⟩
def b3520 : PLift (Upto 3520) := ⟨extend 1 b3519.down (by decide +kernel)⟩
def b3521 : PLift (Upto 3521) := ⟨extend 1 b3520.down (by decide +kernel)⟩
def b3522 : PLift (Upto 3522) := ⟨extend 1 b3521.down (by decide +kernel)⟩
def b3523 : PLift (Upto 3523) := ⟨extend 1 b3522.down (by decide +kernel)⟩
def b3524 : PLift (Upto 3524) := ⟨extend 1 b3523.down (by decide +kernel)⟩
def b3525 : PLift (Upto 3525) := ⟨extend 1 b3524.down (by decide +kernel)⟩
def b3526 : PLift (Upto 3526) := ⟨extend 1 b3525.down (by decide +kernel)⟩
def b3527 : PLift (Upto 3527) := ⟨extend 1 b3526.down (by decide +kernel)⟩
def b3528 : PLift (Upto 3528) := ⟨extend 1 b3527.down (by decide +kernel)⟩
def b3529 : PLift (Upto 3529) := ⟨extend 1 b3528.down (by decide +kernel)⟩
def b3530 : PLift (Upto 3530) := ⟨extend 1 b3529.down (by decide +kernel)⟩
def b3531 : PLift (Upto 3531) := ⟨extend 1 b3530.down (by decide +kernel)⟩
def b3532 : PLift (Upto 3532) := ⟨extend 1 b3531.down (by decide +kernel)⟩
def b3533 : PLift (Upto 3533) := ⟨extend 1 b3532.down (by decide +kernel)⟩
def b3534 : PLift (Upto 3534) := ⟨extend 1 b3533.down (by decide +kernel)⟩
def b3535 : PLift (Upto 3535) := ⟨extend 1 b3534.down (by decide +kernel)⟩
def b3536 : PLift (Upto 3536) := ⟨extend 1 b3535.down (by decide +kernel)⟩
def b3537 : PLift (Upto 3537) := ⟨extend 1 b3536.down (by decide +kernel)⟩
def b3538 : PLift (Upto 3538) := ⟨extend 1 b3537.down (by decide +kernel)⟩
def b3539 : PLift (Upto 3539) := ⟨extend 1 b3538.down (by decide +kernel)⟩
def b3540 : PLift (Upto 3540) := ⟨extend 1 b3539.down (by decide +kernel)⟩
def b3541 : PLift (Upto 3541) := ⟨extend 1 b3540.down (by decide +kernel)⟩
def b3542 : PLift (Upto 3542) := ⟨extend 1 b3541.down (by decide +kernel)⟩
def b3543 : PLift (Upto 3543) := ⟨extend 1 b3542.down (by decide +kernel)⟩
def b3544 : PLift (Upto 3544) := ⟨extend 1 b3543.down (by decide +kernel)⟩
def b3545 : PLift (Upto 3545) := ⟨extend 1 b3544.down (by decide +kernel)⟩
def b3546 : PLift (Upto 3546) := ⟨extend 1 b3545.down (by decide +kernel)⟩
def b3547 : PLift (Upto 3547) := ⟨extend 1 b3546.down (by decide +kernel)⟩
def b3548 : PLift (Upto 3548) := ⟨extend 1 b3547.down (by decide +kernel)⟩
def b3549 : PLift (Upto 3549) := ⟨extend 1 b3548.down (by decide +kernel)⟩
def b3550 : PLift (Upto 3550) := ⟨extend 1 b3549.down (by decide +kernel)⟩
def b3551 : PLift (Upto 3551) := ⟨extend 1 b3550.down (by decide +kernel)⟩
def b3552 : PLift (Upto 3552) := ⟨extend 1 b3551.down (by decide +kernel)⟩
def b3553 : PLift (Upto 3553) := ⟨extend 1 b3552.down (by decide +kernel)⟩
def b3554 : PLift (Upto 3554) := ⟨extend 1 b3553.down (by decide +kernel)⟩
def b3555 : PLift (Upto 3555) := ⟨extend 1 b3554.down (by decide +kernel)⟩
def b3556 : PLift (Upto 3556) := ⟨extend 1 b3555.down (by decide +kernel)⟩
def b3557 : PLift (Upto 3557) := ⟨extend 1 b3556.down (by decide +kernel)⟩
def b3558 : PLift (Upto 3558) := ⟨extend 1 b3557.down (by decide +kernel)⟩
def b3559 : PLift (Upto 3559) := ⟨extend 1 b3558.down (by decide +kernel)⟩
def b3560 : PLift (Upto 3560) := ⟨extend 1 b3559.down (by decide +kernel)⟩
def b3561 : PLift (Upto 3561) := ⟨extend 1 b3560.down (by decide +kernel)⟩
def b3562 : PLift (Upto 3562) := ⟨extend 1 b3561.down (by decide +kernel)⟩
def b3563 : PLift (Upto 3563) := ⟨extend 1 b3562.down (by decide +kernel)⟩
def b3564 : PLift (Upto 3564) := ⟨extend 1 b3563.down (by decide +kernel)⟩
def b3565 : PLift (Upto 3565) := ⟨extend 1 b3564.down (by decide +kernel)⟩
def b3566 : PLift (Upto 3566) := ⟨extend 1 b3565.down (by decide +kernel)⟩
def b3567 : PLift (Upto 3567) := ⟨extend 1 b3566.down (by decide +kernel)⟩
def b3568 : PLift (Upto 3568) := ⟨extend 1 b3567.down (by decide +kernel)⟩
def b3569 : PLift (Upto 3569) := ⟨extend 1 b3568.down (by decide +kernel)⟩
def b3570 : PLift (Upto 3570) := ⟨extend 1 b3569.down (by decide +kernel)⟩
def b3571 : PLift (Upto 3571) := ⟨extend 1 b3570.down (by decide +kernel)⟩
def b3572 : PLift (Upto 3572) := ⟨extend 1 b3571.down (by decide +kernel)⟩
def b3573 : PLift (Upto 3573) := ⟨extend 1 b3572.down (by decide +kernel)⟩
def b3574 : PLift (Upto 3574) := ⟨extend 1 b3573.down (by decide +kernel)⟩
def b3575 : PLift (Upto 3575) := ⟨extend 1 b3574.down (by decide +kernel)⟩
def b3576 : PLift (Upto 3576) := ⟨extend 1 b3575.down (by decide +kernel)⟩
def b3577 : PLift (Upto 3577) := ⟨extend 1 b3576.down (by decide +kernel)⟩
def b3578 : PLift (Upto 3578) := ⟨extend 1 b3577.down (by decide +kernel)⟩
def b3579 : PLift (Upto 3579) := ⟨extend 1 b3578.down (by decide +kernel)⟩
def b3580 : PLift (Upto 3580) := ⟨extend 1 b3579.down (by decide +kernel)⟩
def b3581 : PLift (Upto 3581) := ⟨extend 1 b3580.down (by decide +kernel)⟩
def b3582 : PLift (Upto 3582) := ⟨extend 1 b3581.down (by decide +kernel)⟩
def b3583 : PLift (Upto 3583) := ⟨extend 1 b3582.down (by decide +kernel)⟩
def b3584 : PLift (Upto 3584) := ⟨extend 1 b3583.down (by decide +kernel)⟩
def b3585 : PLift (Upto 3585) := ⟨extend 1 b3584.down (by decide +kernel)⟩
def b3586 : PLift (Upto 3586) := ⟨extend 1 b3585.down (by decide +kernel)⟩
def b3587 : PLift (Upto 3587) := ⟨extend 1 b3586.down (by decide +kernel)⟩
def b3588 : PLift (Upto 3588) := ⟨extend 1 b3587.down (by decide +kernel)⟩
def b3589 : PLift (Upto 3589) := ⟨extend 1 b3588.down (by decide +kernel)⟩
def b3590 : PLift (Upto 3590) := ⟨extend 1 b3589.down (by decide +kernel)⟩
def b3591 : PLift (Upto 3591) := ⟨extend 1 b3590.down (by decide +kernel)⟩
def b3592 : PLift (Upto 3592) := ⟨extend 1 b3591.down (by decide +kernel)⟩
def b3593 : PLift (Upto 3593) := ⟨extend 1 b3592.down (by decide +kernel)⟩
def b3594 : PLift (Upto 3594) := ⟨extend 1 b3593.down (by decide +kernel)⟩
def b3595 : PLift (Upto 3595) := ⟨extend 1 b3594.down (by decide +kernel)⟩
def b3596 : PLift (Upto 3596) := ⟨extend 1 b3595.down (by decide +kernel)⟩
def b3597 : PLift (Upto 3597) := ⟨extend 1 b3596.down (by decide +kernel)⟩
def b3598 : PLift (Upto 3598) := ⟨extend 1 b3597.down (by decide +kernel)⟩
def b3599 : PLift (Upto 3599) := ⟨extend 1 b3598.down (by decide +kernel)⟩
def b3600 : PLift (Upto 3600) := ⟨extend 1 b3599.down (by decide +kernel)⟩
def b3601 : PLift (Upto 3601) := ⟨extend 1 b3600.down (by decide +kernel)⟩
def b3602 : PLift (Upto 3602) := ⟨extend 1 b3601.down (by decide +kernel)⟩
def b3603 : PLift (Upto 3603) := ⟨extend 1 b3602.down (by decide +kernel)⟩
def b3604 : PLift (Upto 3604) := ⟨extend 1 b3603.down (by decide +kernel)⟩
def b3605 : PLift (Upto 3605) := ⟨extend 1 b3604.down (by decide +kernel)⟩
def b3606 : PLift (Upto 3606) := ⟨extend 1 b3605.down (by decide +kernel)⟩
def b3607 : PLift (Upto 3607) := ⟨extend 1 b3606.down (by decide +kernel)⟩
def b3608 : PLift (Upto 3608) := ⟨extend 1 b3607.down (by decide +kernel)⟩
def b3609 : PLift (Upto 3609) := ⟨extend 1 b3608.down (by decide +kernel)⟩
def b3610 : PLift (Upto 3610) := ⟨extend 1 b3609.down (by decide +kernel)⟩
def b3611 : PLift (Upto 3611) := ⟨extend 1 b3610.down (by decide +kernel)⟩
def b3612 : PLift (Upto 3612) := ⟨extend 1 b3611.down (by decide +kernel)⟩
def b3613 : PLift (Upto 3613) := ⟨extend 1 b3612.down (by decide +kernel)⟩
def b3614 : PLift (Upto 3614) := ⟨extend 1 b3613.down (by decide +kernel)⟩
def b3615 : PLift (Upto 3615) := ⟨extend 1 b3614.down (by decide +kernel)⟩
def b3616 : PLift (Upto 3616) := ⟨extend 1 b3615.down (by decide +kernel)⟩
def b3617 : PLift (Upto 3617) := ⟨extend 1 b3616.down (by decide +kernel)⟩
def b3618 : PLift (Upto 3618) := ⟨extend 1 b3617.down (by decide +kernel)⟩
def b3619 : PLift (Upto 3619) := ⟨extend 1 b3618.down (by decide +kernel)⟩
def b3620 : PLift (Upto 3620) := ⟨extend 1 b3619.down (by decide +kernel)⟩
def b3621 : PLift (Upto 3621) := ⟨extend 1 b3620.down (by decide +kernel)⟩
def b3622 : PLift (Upto 3622) := ⟨extend 1 b3621.down (by decide +kernel)⟩
def b3623 : PLift (Upto 3623) := ⟨extend 1 b3622.down (by decide +kernel)⟩
def b3624 : PLift (Upto 3624) := ⟨extend 1 b3623.down (by decide +kernel)⟩
def b3625 : PLift (Upto 3625) := ⟨extend 1 b3624.down (by decide +kernel)⟩
def b3626 : PLift (Upto 3626) := ⟨extend 1 b3625.down (by decide +kernel)⟩
def b3627 : PLift (Upto 3627) := ⟨extend 1 b3626.down (by decide +kernel)⟩
def b3628 : PLift (Upto 3628) := ⟨extend 1 b3627.down (by decide +kernel)⟩
def b3629 : PLift (Upto 3629) := ⟨extend 1 b3628.down (by decide +kernel)⟩
def b3630 : PLift (Upto 3630) := ⟨extend 1 b3629.down (by decide +kernel)⟩
def b3631 : PLift (Upto 3631) := ⟨extend 1 b3630.down (by decide +kernel)⟩
def b3632 : PLift (Upto 3632) := ⟨extend 1 b3631.down (by decide +kernel)⟩
def b3633 : PLift (Upto 3633) := ⟨extend 1 b3632.down (by decide +kernel)⟩
def b3634 : PLift (Upto 3634) := ⟨extend 1 b3633.down (by decide +kernel)⟩
def b3635 : PLift (Upto 3635) := ⟨extend 1 b3634.down (by decide +kernel)⟩
def b3636 : PLift (Upto 3636) := ⟨extend 1 b3635.down (by decide +kernel)⟩
def b3637 : PLift (Upto 3637) := ⟨extend 1 b3636.down (by decide +kernel)⟩
def b3638 : PLift (Upto 3638) := ⟨extend 1 b3637.down (by decide +kernel)⟩
def b3639 : PLift (Upto 3639) := ⟨extend 1 b3638.down (by decide +kernel)⟩
def b3640 : PLift (Upto 3640) := ⟨extend 1 b3639.down (by decide +kernel)⟩
def b3641 : PLift (Upto 3641) := ⟨extend 1 b3640.down (by decide +kernel)⟩
def b3642 : PLift (Upto 3642) := ⟨extend 1 b3641.down (by decide +kernel)⟩
def b3643 : PLift (Upto 3643) := ⟨extend 1 b3642.down (by decide +kernel)⟩
def b3644 : PLift (Upto 3644) := ⟨extend 1 b3643.down (by decide +kernel)⟩
def b3645 : PLift (Upto 3645) := ⟨extend 1 b3644.down (by decide +kernel)⟩
def b3646 : PLift (Upto 3646) := ⟨extend 1 b3645.down (by decide +kernel)⟩
def b3647 : PLift (Upto 3647) := ⟨extend 1 b3646.down (by decide +kernel)⟩
def b3648 : PLift (Upto 3648) := ⟨extend 1 b3647.down (by decide +kernel)⟩
def b3649 : PLift (Upto 3649) := ⟨extend 1 b3648.down (by decide +kernel)⟩
def b3650 : PLift (Upto 3650) := ⟨extend 1 b3649.down (by decide +kernel)⟩
def b3651 : PLift (Upto 3651) := ⟨extend 1 b3650.down (by decide +kernel)⟩
def b3652 : PLift (Upto 3652) := ⟨extend 1 b3651.down (by decide +kernel)⟩
def b3653 : PLift (Upto 3653) := ⟨extend 1 b3652.down (by decide +kernel)⟩
def b3654 : PLift (Upto 3654) := ⟨extend 1 b3653.down (by decide +kernel)⟩
def b3655 : PLift (Upto 3655) := ⟨extend 1 b3654.down (by decide +kernel)⟩
def b3656 : PLift (Upto 3656) := ⟨extend 1 b3655.down (by decide +kernel)⟩
def b3657 : PLift (Upto 3657) := ⟨extend 1 b3656.down (by decide +kernel)⟩
def b3658 : PLift (Upto 3658) := ⟨extend 1 b3657.down (by decide +kernel)⟩
def b3659 : PLift (Upto 3659) := ⟨extend 1 b3658.down (by decide +kernel)⟩
def b3660 : PLift (Upto 3660) := ⟨extend 1 b3659.down (by decide +kernel)⟩
def b3661 : PLift (Upto 3661) := ⟨extend 1 b3660.down (by decide +kernel)⟩
def b3662 : PLift (Upto 3662) := ⟨extend 1 b3661.down (by decide +kernel)⟩
def b3663 : PLift (Upto 3663) := ⟨extend 1 b3662.down (by decide +kernel)⟩
def b3664 : PLift (Upto 3664) := ⟨extend 1 b3663.down (by decide +kernel)⟩
def b3665 : PLift (Upto 3665) := ⟨extend 1 b3664.down (by decide +kernel)⟩
def b3666 : PLift (Upto 3666) := ⟨extend 1 b3665.down (by decide +kernel)⟩
def b3667 : PLift (Upto 3667) := ⟨extend 1 b3666.down (by decide +kernel)⟩
def b3668 : PLift (Upto 3668) := ⟨extend 1 b3667.down (by decide +kernel)⟩
def b3669 : PLift (Upto 3669) := ⟨extend 1 b3668.down (by decide +kernel)⟩
def b3670 : PLift (Upto 3670) := ⟨extend 1 b3669.down (by decide +kernel)⟩
def b3671 : PLift (Upto 3671) := ⟨extend 1 b3670.down (by decide +kernel)⟩
def b3672 : PLift (Upto 3672) := ⟨extend 1 b3671.down (by decide +kernel)⟩
def b3673 : PLift (Upto 3673) := ⟨extend 1 b3672.down (by decide +kernel)⟩
def b3674 : PLift (Upto 3674) := ⟨extend 1 b3673.down (by decide +kernel)⟩
def b3675 : PLift (Upto 3675) := ⟨extend 1 b3674.down (by decide +kernel)⟩
def b3676 : PLift (Upto 3676) := ⟨extend 1 b3675.down (by decide +kernel)⟩
def b3677 : PLift (Upto 3677) := ⟨extend 1 b3676.down (by decide +kernel)⟩
def b3678 : PLift (Upto 3678) := ⟨extend 1 b3677.down (by decide +kernel)⟩
def b3679 : PLift (Upto 3679) := ⟨extend 1 b3678.down (by decide +kernel)⟩
def b3680 : PLift (Upto 3680) := ⟨extend 1 b3679.down (by decide +kernel)⟩
def b3681 : PLift (Upto 3681) := ⟨extend 1 b3680.down (by decide +kernel)⟩
def b3682 : PLift (Upto 3682) := ⟨extend 1 b3681.down (by decide +kernel)⟩
def b3683 : PLift (Upto 3683) := ⟨extend 1 b3682.down (by decide +kernel)⟩
def b3684 : PLift (Upto 3684) := ⟨extend 1 b3683.down (by decide +kernel)⟩
def b3685 : PLift (Upto 3685) := ⟨extend 1 b3684.down (by decide +kernel)⟩
def b3686 : PLift (Upto 3686) := ⟨extend 1 b3685.down (by decide +kernel)⟩
def b3687 : PLift (Upto 3687) := ⟨extend 1 b3686.down (by decide +kernel)⟩
def b3688 : PLift (Upto 3688) := ⟨extend 1 b3687.down (by decide +kernel)⟩
def b3689 : PLift (Upto 3689) := ⟨extend 1 b3688.down (by decide +kernel)⟩
def b3690 : PLift (Upto 3690) := ⟨extend 1 b3689.down (by decide +kernel)⟩
def b3691 : PLift (Upto 3691) := ⟨extend 1 b3690.down (by decide +kernel)⟩
def b3692 : PLift (Upto 3692) := ⟨extend 1 b3691.down (by decide +kernel)⟩
def b3693 : PLift (Upto 3693) := ⟨extend 1 b3692.down (by decide +kernel)⟩
def b3694 : PLift (Upto 3694) := ⟨extend 1 b3693.down (by decide +kernel)⟩
def b3695 : PLift (Upto 3695) := ⟨extend 1 b3694.down (by decide +kernel)⟩
def b3696 : PLift (Upto 3696) := ⟨extend 1 b3695.down (by decide +kernel)⟩
def b3697 : PLift (Upto 3697) := ⟨extend 1 b3696.down (by decide +kernel)⟩
def b3698 : PLift (Upto 3698) := ⟨extend 1 b3697.down (by decide +kernel)⟩
def b3699 : PLift (Upto 3699) := ⟨extend 1 b3698.down (by decide +kernel)⟩
def b3700 : PLift (Upto 3700) := ⟨extend 1 b3699.down (by decide +kernel)⟩
def b3701 : PLift (Upto 3701) := ⟨extend 1 b3700.down (by decide +kernel)⟩
def b3702 : PLift (Upto 3702) := ⟨extend 1 b3701.down (by decide +kernel)⟩
def b3703 : PLift (Upto 3703) := ⟨extend 1 b3702.down (by decide +kernel)⟩
def b3704 : PLift (Upto 3704) := ⟨extend 1 b3703.down (by decide +kernel)⟩
def b3705 : PLift (Upto 3705) := ⟨extend 1 b3704.down (by decide +kernel)⟩
def b3706 : PLift (Upto 3706) := ⟨extend 1 b3705.down (by decide +kernel)⟩
def b3707 : PLift (Upto 3707) := ⟨extend 1 b3706.down (by decide +kernel)⟩
def b3708 : PLift (Upto 3708) := ⟨extend 1 b3707.down (by decide +kernel)⟩
def b3709 : PLift (Upto 3709) := ⟨extend 1 b3708.down (by decide +kernel)⟩
def b3710 : PLift (Upto 3710) := ⟨extend 1 b3709.down (by decide +kernel)⟩
def b3711 : PLift (Upto 3711) := ⟨extend 1 b3710.down (by decide +kernel)⟩
def b3712 : PLift (Upto 3712) := ⟨extend 1 b3711.down (by decide +kernel)⟩
def b3713 : PLift (Upto 3713) := ⟨extend 1 b3712.down (by decide +kernel)⟩
def b3714 : PLift (Upto 3714) := ⟨extend 1 b3713.down (by decide +kernel)⟩
def b3715 : PLift (Upto 3715) := ⟨extend 1 b3714.down (by decide +kernel)⟩
def b3716 : PLift (Upto 3716) := ⟨extend 1 b3715.down (by decide +kernel)⟩
def b3717 : PLift (Upto 3717) := ⟨extend 1 b3716.down (by decide +kernel)⟩
def b3718 : PLift (Upto 3718) := ⟨extend 1 b3717.down (by decide +kernel)⟩
def b3719 : PLift (Upto 3719) := ⟨extend 1 b3718.down (by decide +kernel)⟩
def b3720 : PLift (Upto 3720) := ⟨extend 1 b3719.down (by decide +kernel)⟩
def b3721 : PLift (Upto 3721) := ⟨extend 1 b3720.down (by decide +kernel)⟩
def b3722 : PLift (Upto 3722) := ⟨extend 1 b3721.down (by decide +kernel)⟩
def b3723 : PLift (Upto 3723) := ⟨extend 1 b3722.down (by decide +kernel)⟩
def b3724 : PLift (Upto 3724) := ⟨extend 1 b3723.down (by decide +kernel)⟩
def b3725 : PLift (Upto 3725) := ⟨extend 1 b3724.down (by decide +kernel)⟩
def b3726 : PLift (Upto 3726) := ⟨extend 1 b3725.down (by decide +kernel)⟩
def b3727 : PLift (Upto 3727) := ⟨extend 1 b3726.down (by decide +kernel)⟩
def b3728 : PLift (Upto 3728) := ⟨extend 1 b3727.down (by decide +kernel)⟩
def b3729 : PLift (Upto 3729) := ⟨extend 1 b3728.down (by decide +kernel)⟩
def b3730 : PLift (Upto 3730) := ⟨extend 1 b3729.down (by decide +kernel)⟩
def b3731 : PLift (Upto 3731) := ⟨extend 1 b3730.down (by decide +kernel)⟩
def b3732 : PLift (Upto 3732) := ⟨extend 1 b3731.down (by decide +kernel)⟩
def b3733 : PLift (Upto 3733) := ⟨extend 1 b3732.down (by decide +kernel)⟩
def b3734 : PLift (Upto 3734) := ⟨extend 1 b3733.down (by decide +kernel)⟩
def b3735 : PLift (Upto 3735) := ⟨extend 1 b3734.down (by decide +kernel)⟩
def b3736 : PLift (Upto 3736) := ⟨extend 1 b3735.down (by decide +kernel)⟩
def b3737 : PLift (Upto 3737) := ⟨extend 1 b3736.down (by decide +kernel)⟩
def b3738 : PLift (Upto 3738) := ⟨extend 1 b3737.down (by decide +kernel)⟩
def b3739 : PLift (Upto 3739) := ⟨extend 1 b3738.down (by decide +kernel)⟩
def b3740 : PLift (Upto 3740) := ⟨extend 1 b3739.down (by decide +kernel)⟩
def b3741 : PLift (Upto 3741) := ⟨extend 1 b3740.down (by decide +kernel)⟩
def b3742 : PLift (Upto 3742) := ⟨extend 1 b3741.down (by decide +kernel)⟩
def b3743 : PLift (Upto 3743) := ⟨extend 1 b3742.down (by decide +kernel)⟩
def b3744 : PLift (Upto 3744) := ⟨extend 1 b3743.down (by decide +kernel)⟩
def b3745 : PLift (Upto 3745) := ⟨extend 1 b3744.down (by decide +kernel)⟩
def b3746 : PLift (Upto 3746) := ⟨extend 1 b3745.down (by decide +kernel)⟩
def b3747 : PLift (Upto 3747) := ⟨extend 1 b3746.down (by decide +kernel)⟩
def b3748 : PLift (Upto 3748) := ⟨extend 1 b3747.down (by decide +kernel)⟩
def b3749 : PLift (Upto 3749) := ⟨extend 1 b3748.down (by decide +kernel)⟩
def b3750 : PLift (Upto 3750) := ⟨extend 1 b3749.down (by decide +kernel)⟩
def b3751 : PLift (Upto 3751) := ⟨extend 1 b3750.down (by decide +kernel)⟩
def b3752 : PLift (Upto 3752) := ⟨extend 1 b3751.down (by decide +kernel)⟩
def b3753 : PLift (Upto 3753) := ⟨extend 1 b3752.down (by decide +kernel)⟩
def b3754 : PLift (Upto 3754) := ⟨extend 1 b3753.down (by decide +kernel)⟩
def b3755 : PLift (Upto 3755) := ⟨extend 1 b3754.down (by decide +kernel)⟩
def b3756 : PLift (Upto 3756) := ⟨extend 1 b3755.down (by decide +kernel)⟩
def b3757 : PLift (Upto 3757) := ⟨extend 1 b3756.down (by decide +kernel)⟩
def b3758 : PLift (Upto 3758) := ⟨extend 1 b3757.down (by decide +kernel)⟩
def b3759 : PLift (Upto 3759) := ⟨extend 1 b3758.down (by decide +kernel)⟩
def b3760 : PLift (Upto 3760) := ⟨extend 1 b3759.down (by decide +kernel)⟩
def b3761 : PLift (Upto 3761) := ⟨extend 1 b3760.down (by decide +kernel)⟩
def b3762 : PLift (Upto 3762) := ⟨extend 1 b3761.down (by decide +kernel)⟩
def b3763 : PLift (Upto 3763) := ⟨extend 1 b3762.down (by decide +kernel)⟩
def b3764 : PLift (Upto 3764) := ⟨extend 1 b3763.down (by decide +kernel)⟩
def b3765 : PLift (Upto 3765) := ⟨extend 1 b3764.down (by decide +kernel)⟩
def b3766 : PLift (Upto 3766) := ⟨extend 1 b3765.down (by decide +kernel)⟩
def b3767 : PLift (Upto 3767) := ⟨extend 1 b3766.down (by decide +kernel)⟩
def b3768 : PLift (Upto 3768) := ⟨extend 1 b3767.down (by decide +kernel)⟩
def b3769 : PLift (Upto 3769) := ⟨extend 1 b3768.down (by decide +kernel)⟩
def b3770 : PLift (Upto 3770) := ⟨extend 1 b3769.down (by decide +kernel)⟩
def b3771 : PLift (Upto 3771) := ⟨extend 1 b3770.down (by decide +kernel)⟩
def b3772 : PLift (Upto 3772) := ⟨extend 1 b3771.down (by decide +kernel)⟩
def b3773 : PLift (Upto 3773) := ⟨extend 1 b3772.down (by decide +kernel)⟩
def b3774 : PLift (Upto 3774) := ⟨extend 1 b3773.down (by decide +kernel)⟩
def b3775 : PLift (Upto 3775) := ⟨extend 1 b3774.down (by decide +kernel)⟩
def b3776 : PLift (Upto 3776) := ⟨extend 1 b3775.down (by decide +kernel)⟩
def b3777 : PLift (Upto 3777) := ⟨extend 1 b3776.down (by decide +kernel)⟩
def b3778 : PLift (Upto 3778) := ⟨extend 1 b3777.down (by decide +kernel)⟩
def b3779 : PLift (Upto 3779) := ⟨extend 1 b3778.down (by decide +kernel)⟩
def b3780 : PLift (Upto 3780) := ⟨extend 1 b3779.down (by decide +kernel)⟩
def b3781 : PLift (Upto 3781) := ⟨extend 1 b3780.down (by decide +kernel)⟩
def b3782 : PLift (Upto 3782) := ⟨extend 1 b3781.down (by decide +kernel)⟩
def b3783 : PLift (Upto 3783) := ⟨extend 1 b3782.down (by decide +kernel)⟩
def b3784 : PLift (Upto 3784) := ⟨extend 1 b3783.down (by decide +kernel)⟩
def b3785 : PLift (Upto 3785) := ⟨extend 1 b3784.down (by decide +kernel)⟩
def b3786 : PLift (Upto 3786) := ⟨extend 1 b3785.down (by decide +kernel)⟩
def b3787 : PLift (Upto 3787) := ⟨extend 1 b3786.down (by decide +kernel)⟩
def b3788 : PLift (Upto 3788) := ⟨extend 1 b3787.down (by decide +kernel)⟩
def b3789 : PLift (Upto 3789) := ⟨extend 1 b3788.down (by decide +kernel)⟩
def b3790 : PLift (Upto 3790) := ⟨extend 1 b3789.down (by decide +kernel)⟩
def b3791 : PLift (Upto 3791) := ⟨extend 1 b3790.down (by decide +kernel)⟩
def b3792 : PLift (Upto 3792) := ⟨extend 1 b3791.down (by decide +kernel)⟩
def b3793 : PLift (Upto 3793) := ⟨extend 1 b3792.down (by decide +kernel)⟩
def b3794 : PLift (Upto 3794) := ⟨extend 1 b3793.down (by decide +kernel)⟩
def b3795 : PLift (Upto 3795) := ⟨extend 1 b3794.down (by decide +kernel)⟩
def b3796 : PLift (Upto 3796) := ⟨extend 1 b3795.down (by decide +kernel)⟩
def b3797 : PLift (Upto 3797) := ⟨extend 1 b3796.down (by decide +kernel)⟩
def b3798 : PLift (Upto 3798) := ⟨extend 1 b3797.down (by decide +kernel)⟩
def b3799 : PLift (Upto 3799) := ⟨extend 1 b3798.down (by decide +kernel)⟩
def b3800 : PLift (Upto 3800) := ⟨extend 1 b3799.down (by decide +kernel)⟩
def b3801 : PLift (Upto 3801) := ⟨extend 1 b3800.down (by decide +kernel)⟩
def b3802 : PLift (Upto 3802) := ⟨extend 1 b3801.down (by decide +kernel)⟩
def b3803 : PLift (Upto 3803) := ⟨extend 1 b3802.down (by decide +kernel)⟩
def b3804 : PLift (Upto 3804) := ⟨extend 1 b3803.down (by decide +kernel)⟩
def b3805 : PLift (Upto 3805) := ⟨extend 1 b3804.down (by decide +kernel)⟩
def b3806 : PLift (Upto 3806) := ⟨extend 1 b3805.down (by decide +kernel)⟩
def b3807 : PLift (Upto 3807) := ⟨extend 1 b3806.down (by decide +kernel)⟩
def b3808 : PLift (Upto 3808) := ⟨extend 1 b3807.down (by decide +kernel)⟩
def b3809 : PLift (Upto 3809) := ⟨extend 1 b3808.down (by decide +kernel)⟩
def b3810 : PLift (Upto 3810) := ⟨extend 1 b3809.down (by decide +kernel)⟩
def b3811 : PLift (Upto 3811) := ⟨extend 1 b3810.down (by decide +kernel)⟩
def b3812 : PLift (Upto 3812) := ⟨extend 1 b3811.down (by decide +kernel)⟩
def b3813 : PLift (Upto 3813) := ⟨extend 1 b3812.down (by decide +kernel)⟩
def b3814 : PLift (Upto 3814) := ⟨extend 1 b3813.down (by decide +kernel)⟩
def b3815 : PLift (Upto 3815) := ⟨extend 1 b3814.down (by decide +kernel)⟩
def b3816 : PLift (Upto 3816) := ⟨extend 1 b3815.down (by decide +kernel)⟩
def b3817 : PLift (Upto 3817) := ⟨extend 1 b3816.down (by decide +kernel)⟩
def b3818 : PLift (Upto 3818) := ⟨extend 1 b3817.down (by decide +kernel)⟩
def b3819 : PLift (Upto 3819) := ⟨extend 1 b3818.down (by decide +kernel)⟩
def b3820 : PLift (Upto 3820) := ⟨extend 1 b3819.down (by decide +kernel)⟩
def b3821 : PLift (Upto 3821) := ⟨extend 1 b3820.down (by decide +kernel)⟩
def b3822 : PLift (Upto 3822) := ⟨extend 1 b3821.down (by decide +kernel)⟩
def b3823 : PLift (Upto 3823) := ⟨extend 1 b3822.down (by decide +kernel)⟩
def b3824 : PLift (Upto 3824) := ⟨extend 1 b3823.down (by decide +kernel)⟩
def b3825 : PLift (Upto 3825) := ⟨extend 1 b3824.down (by decide +kernel)⟩
def b3826 : PLift (Upto 3826) := ⟨extend 1 b3825.down (by decide +kernel)⟩
def b3827 : PLift (Upto 3827) := ⟨extend 1 b3826.down (by decide +kernel)⟩
def b3828 : PLift (Upto 3828) := ⟨extend 1 b3827.down (by decide +kernel)⟩
def b3829 : PLift (Upto 3829) := ⟨extend 1 b3828.down (by decide +kernel)⟩
def b3830 : PLift (Upto 3830) := ⟨extend 1 b3829.down (by decide +kernel)⟩
def b3831 : PLift (Upto 3831) := ⟨extend 1 b3830.down (by decide +kernel)⟩
def b3832 : PLift (Upto 3832) := ⟨extend 1 b3831.down (by decide +kernel)⟩
def b3833 : PLift (Upto 3833) := ⟨extend 1 b3832.down (by decide +kernel)⟩
def b3834 : PLift (Upto 3834) := ⟨extend 1 b3833.down (by decide +kernel)⟩
def b3835 : PLift (Upto 3835) := ⟨extend 1 b3834.down (by decide +kernel)⟩
def b3836 : PLift (Upto 3836) := ⟨extend 1 b3835.down (by decide +kernel)⟩
def b3837 : PLift (Upto 3837) := ⟨extend 1 b3836.down (by decide +kernel)⟩
def b3838 : PLift (Upto 3838) := ⟨extend 1 b3837.down (by decide +kernel)⟩
def b3839 : PLift (Upto 3839) := ⟨extend 1 b3838.down (by decide +kernel)⟩
def b3840 : PLift (Upto 3840) := ⟨extend 1 b3839.down (by decide +kernel)⟩
def b3841 : PLift (Upto 3841) := ⟨extend 1 b3840.down (by decide +kernel)⟩
def b3842 : PLift (Upto 3842) := ⟨extend 1 b3841.down (by decide +kernel)⟩
def b3843 : PLift (Upto 3843) := ⟨extend 1 b3842.down (by decide +kernel)⟩
def b3844 : PLift (Upto 3844) := ⟨extend 1 b3843.down (by decide +kernel)⟩
def b3845 : PLift (Upto 3845) := ⟨extend 1 b3844.down (by decide +kernel)⟩
def b3846 : PLift (Upto 3846) := ⟨extend 1 b3845.down (by decide +kernel)⟩
def b3847 : PLift (Upto 3847) := ⟨extend 1 b3846.down (by decide +kernel)⟩
def b3848 : PLift (Upto 3848) := ⟨extend 1 b3847.down (by decide +kernel)⟩
def b3849 : PLift (Upto 3849) := ⟨extend 1 b3848.down (by decide +kernel)⟩
def b3850 : PLift (Upto 3850) := ⟨extend 1 b3849.down (by decide +kernel)⟩
def b3851 : PLift (Upto 3851) := ⟨extend 1 b3850.down (by decide +kernel)⟩
def b3852 : PLift (Upto 3852) := ⟨extend 1 b3851.down (by decide +kernel)⟩
def b3853 : PLift (Upto 3853) := ⟨extend 1 b3852.down (by decide +kernel)⟩
def b3854 : PLift (Upto 3854) := ⟨extend 1 b3853.down (by decide +kernel)⟩
def b3855 : PLift (Upto 3855) := ⟨extend 1 b3854.down (by decide +kernel)⟩
def b3856 : PLift (Upto 3856) := ⟨extend 1 b3855.down (by decide +kernel)⟩
def b3857 : PLift (Upto 3857) := ⟨extend 1 b3856.down (by decide +kernel)⟩
def b3858 : PLift (Upto 3858) := ⟨extend 1 b3857.down (by decide +kernel)⟩
def b3859 : PLift (Upto 3859) := ⟨extend 1 b3858.down (by decide +kernel)⟩
def b3860 : PLift (Upto 3860) := ⟨extend 1 b3859.down (by decide +kernel)⟩
def b3861 : PLift (Upto 3861) := ⟨extend 1 b3860.down (by decide +kernel)⟩
def b3862 : PLift (Upto 3862) := ⟨extend 1 b3861.down (by decide +kernel)⟩
def b3863 : PLift (Upto 3863) := ⟨extend 1 b3862.down (by decide +kernel)⟩
def b3864 : PLift (Upto 3864) := ⟨extend 1 b3863.down (by decide +kernel)⟩
def b3865 : PLift (Upto 3865) := ⟨extend 1 b3864.down (by decide +kernel)⟩
def b3866 : PLift (Upto 3866) := ⟨extend 1 b3865.down (by decide +kernel)⟩
def b3867 : PLift (Upto 3867) := ⟨extend 1 b3866.down (by decide +kernel)⟩
def b3868 : PLift (Upto 3868) := ⟨extend 1 b3867.down (by decide +kernel)⟩
def b3869 : PLift (Upto 3869) := ⟨extend 1 b3868.down (by decide +kernel)⟩
def b3870 : PLift (Upto 3870) := ⟨extend 1 b3869.down (by decide +kernel)⟩
def b3871 : PLift (Upto 3871) := ⟨extend 1 b3870.down (by decide +kernel)⟩
def b3872 : PLift (Upto 3872) := ⟨extend 1 b3871.down (by decide +kernel)⟩
def b3873 : PLift (Upto 3873) := ⟨extend 1 b3872.down (by decide +kernel)⟩
def b3874 : PLift (Upto 3874) := ⟨extend 1 b3873.down (by decide +kernel)⟩
def b3875 : PLift (Upto 3875) := ⟨extend 1 b3874.down (by decide +kernel)⟩
def b3876 : PLift (Upto 3876) := ⟨extend 1 b3875.down (by decide +kernel)⟩
def b3877 : PLift (Upto 3877) := ⟨extend 1 b3876.down (by decide +kernel)⟩
def b3878 : PLift (Upto 3878) := ⟨extend 1 b3877.down (by decide +kernel)⟩
def b3879 : PLift (Upto 3879) := ⟨extend 1 b3878.down (by decide +kernel)⟩
def b3880 : PLift (Upto 3880) := ⟨extend 1 b3879.down (by decide +kernel)⟩
def b3881 : PLift (Upto 3881) := ⟨extend 1 b3880.down (by decide +kernel)⟩
def b3882 : PLift (Upto 3882) := ⟨extend 1 b3881.down (by decide +kernel)⟩
def b3883 : PLift (Upto 3883) := ⟨extend 1 b3882.down (by decide +kernel)⟩
def b3884 : PLift (Upto 3884) := ⟨extend 1 b3883.down (by decide +kernel)⟩
def b3885 : PLift (Upto 3885) := ⟨extend 1 b3884.down (by decide +kernel)⟩
def b3886 : PLift (Upto 3886) := ⟨extend 1 b3885.down (by decide +kernel)⟩
def b3887 : PLift (Upto 3887) := ⟨extend 1 b3886.down (by decide +kernel)⟩
def b3888 : PLift (Upto 3888) := ⟨extend 1 b3887.down (by decide +kernel)⟩
def b3889 : PLift (Upto 3889) := ⟨extend 1 b3888.down (by decide +kernel)⟩
def b3890 : PLift (Upto 3890) := ⟨extend 1 b3889.down (by decide +kernel)⟩
def b3891 : PLift (Upto 3891) := ⟨extend 1 b3890.down (by decide +kernel)⟩
def b3892 : PLift (Upto 3892) := ⟨extend 1 b3891.down (by decide +kernel)⟩
def b3893 : PLift (Upto 3893) := ⟨extend 1 b3892.down (by decide +kernel)⟩
def b3894 : PLift (Upto 3894) := ⟨extend 1 b3893.down (by decide +kernel)⟩
def b3895 : PLift (Upto 3895) := ⟨extend 1 b3894.down (by decide +kernel)⟩
def b3896 : PLift (Upto 3896) := ⟨extend 1 b3895.down (by decide +kernel)⟩
def b3897 : PLift (Upto 3897) := ⟨extend 1 b3896.down (by decide +kernel)⟩
def b3898 : PLift (Upto 3898) := ⟨extend 1 b3897.down (by decide +kernel)⟩
def b3899 : PLift (Upto 3899) := ⟨extend 1 b3898.down (by decide +kernel)⟩
def b3900 : PLift (Upto 3900) := ⟨extend 1 b3899.down (by decide +kernel)⟩
def b3901 : PLift (Upto 3901) := ⟨extend 1 b3900.down (by decide +kernel)⟩
def b3902 : PLift (Upto 3902) := ⟨extend 1 b3901.down (by decide +kernel)⟩
def b3903 : PLift (Upto 3903) := ⟨extend 1 b3902.down (by decide +kernel)⟩
def b3904 : PLift (Upto 3904) := ⟨extend 1 b3903.down (by decide +kernel)⟩
def b3905 : PLift (Upto 3905) := ⟨extend 1 b3904.down (by decide +kernel)⟩
def b3906 : PLift (Upto 3906) := ⟨extend 1 b3905.down (by decide +kernel)⟩
def b3907 : PLift (Upto 3907) := ⟨extend 1 b3906.down (by decide +kernel)⟩
def b3908 : PLift (Upto 3908) := ⟨extend 1 b3907.down (by decide +kernel)⟩
def b3909 : PLift (Upto 3909) := ⟨extend 1 b3908.down (by decide +kernel)⟩
def b3910 : PLift (Upto 3910) := ⟨extend 1 b3909.down (by decide +kernel)⟩
def b3911 : PLift (Upto 3911) := ⟨extend 1 b3910.down (by decide +kernel)⟩
def b3912 : PLift (Upto 3912) := ⟨extend 1 b3911.down (by decide +kernel)⟩
def b3913 : PLift (Upto 3913) := ⟨extend 1 b3912.down (by decide +kernel)⟩
def b3914 : PLift (Upto 3914) := ⟨extend 1 b3913.down (by decide +kernel)⟩
def b3915 : PLift (Upto 3915) := ⟨extend 1 b3914.down (by decide +kernel)⟩
def b3916 : PLift (Upto 3916) := ⟨extend 1 b3915.down (by decide +kernel)⟩
def b3917 : PLift (Upto 3917) := ⟨extend 1 b3916.down (by decide +kernel)⟩
def b3918 : PLift (Upto 3918) := ⟨extend 1 b3917.down (by decide +kernel)⟩
def b3919 : PLift (Upto 3919) := ⟨extend 1 b3918.down (by decide +kernel)⟩
def b3920 : PLift (Upto 3920) := ⟨extend 1 b3919.down (by decide +kernel)⟩
def b3921 : PLift (Upto 3921) := ⟨extend 1 b3920.down (by decide +kernel)⟩
def b3922 : PLift (Upto 3922) := ⟨extend 1 b3921.down (by decide +kernel)⟩
def b3923 : PLift (Upto 3923) := ⟨extend 1 b3922.down (by decide +kernel)⟩
def b3924 : PLift (Upto 3924) := ⟨extend 1 b3923.down (by decide +kernel)⟩
def b3925 : PLift (Upto 3925) := ⟨extend 1 b3924.down (by decide +kernel)⟩
def b3926 : PLift (Upto 3926) := ⟨extend 1 b3925.down (by decide +kernel)⟩
def b3927 : PLift (Upto 3927) := ⟨extend 1 b3926.down (by decide +kernel)⟩
def b3928 : PLift (Upto 3928) := ⟨extend 1 b3927.down (by decide +kernel)⟩
def b3929 : PLift (Upto 3929) := ⟨extend 1 b3928.down (by decide +kernel)⟩
def b3930 : PLift (Upto 3930) := ⟨extend 1 b3929.down (by decide +kernel)⟩
def b3931 : PLift (Upto 3931) := ⟨extend 1 b3930.down (by decide +kernel)⟩
def b3932 : PLift (Upto 3932) := ⟨extend 1 b3931.down (by decide +kernel)⟩
def b3933 : PLift (Upto 3933) := ⟨extend 1 b3932.down (by decide +kernel)⟩
def b3934 : PLift (Upto 3934) := ⟨extend 1 b3933.down (by decide +kernel)⟩
def b3935 : PLift (Upto 3935) := ⟨extend 1 b3934.down (by decide +kernel)⟩
def b3936 : PLift (Upto 3936) := ⟨extend 1 b3935.down (by decide +kernel)⟩
def b3937 : PLift (Upto 3937) := ⟨extend 1 b3936.down (by decide +kernel)⟩
def b3938 : PLift (Upto 3938) := ⟨extend 1 b3937.down (by decide +kernel)⟩
def b3939 : PLift (Upto 3939) := ⟨extend 1 b3938.down (by decide +kernel)⟩
def b3940 : PLift (Upto 3940) := ⟨extend 1 b3939.down (by decide +kernel)⟩
def b3941 : PLift (Upto 3941) := ⟨extend 1 b3940.down (by decide +kernel)⟩
def b3942 : PLift (Upto 3942) := ⟨extend 1 b3941.down (by decide +kernel)⟩
def b3943 : PLift (Upto 3943) := ⟨extend 1 b3942.down (by decide +kernel)⟩
def b3944 : PLift (Upto 3944) := ⟨extend 1 b3943.down (by decide +kernel)⟩
def b3945 : PLift (Upto 3945) := ⟨extend 1 b3944.down (by decide +kernel)⟩
def b3946 : PLift (Upto 3946) := ⟨extend 1 b3945.down (by decide +kernel)⟩
def b3947 : PLift (Upto 3947) := ⟨extend 1 b3946.down (by decide +kernel)⟩
def b3948 : PLift (Upto 3948) := ⟨extend 1 b3947.down (by decide +kernel)⟩
def b3949 : PLift (Upto 3949) := ⟨extend 1 b3948.down (by decide +kernel)⟩
def b3950 : PLift (Upto 3950) := ⟨extend 1 b3949.down (by decide +kernel)⟩
def b3951 : PLift (Upto 3951) := ⟨extend 1 b3950.down (by decide +kernel)⟩
def b3952 : PLift (Upto 3952) := ⟨extend 1 b3951.down (by decide +kernel)⟩
def b3953 : PLift (Upto 3953) := ⟨extend 1 b3952.down (by decide +kernel)⟩
def b3954 : PLift (Upto 3954) := ⟨extend 1 b3953.down (by decide +kernel)⟩
def b3955 : PLift (Upto 3955) := ⟨extend 1 b3954.down (by decide +kernel)⟩
def b3956 : PLift (Upto 3956) := ⟨extend 1 b3955.down (by decide +kernel)⟩
def b3957 : PLift (Upto 3957) := ⟨extend 1 b3956.down (by decide +kernel)⟩
def b3958 : PLift (Upto 3958) := ⟨extend 1 b3957.down (by decide +kernel)⟩
def b3959 : PLift (Upto 3959) := ⟨extend 1 b3958.down (by decide +kernel)⟩
def b3960 : PLift (Upto 3960) := ⟨extend 1 b3959.down (by decide +kernel)⟩
def b3961 : PLift (Upto 3961) := ⟨extend 1 b3960.down (by decide +kernel)⟩
def b3962 : PLift (Upto 3962) := ⟨extend 1 b3961.down (by decide +kernel)⟩
def b3963 : PLift (Upto 3963) := ⟨extend 1 b3962.down (by decide +kernel)⟩
def b3964 : PLift (Upto 3964) := ⟨extend 1 b3963.down (by decide +kernel)⟩
def b3965 : PLift (Upto 3965) := ⟨extend 1 b3964.down (by decide +kernel)⟩
def b3966 : PLift (Upto 3966) := ⟨extend 1 b3965.down (by decide +kernel)⟩
def b3967 : PLift (Upto 3967) := ⟨extend 1 b3966.down (by decide +kernel)⟩
def b3968 : PLift (Upto 3968) := ⟨extend 1 b3967.down (by decide +kernel)⟩
def b3969 : PLift (Upto 3969) := ⟨extend 1 b3968.down (by decide +kernel)⟩
def b3970 : PLift (Upto 3970) := ⟨extend 1 b3969.down (by decide +kernel)⟩
def b3971 : PLift (Upto 3971) := ⟨extend 1 b3970.down (by decide +kernel)⟩
def b3972 : PLift (Upto 3972) := ⟨extend 1 b3971.down (by decide +kernel)⟩
def b3973 : PLift (Upto 3973) := ⟨extend 1 b3972.down (by decide +kernel)⟩
def b3974 : PLift (Upto 3974) := ⟨extend 1 b3973.down (by decide +kernel)⟩
def b3975 : PLift (Upto 3975) := ⟨extend 1 b3974.down (by decide +kernel)⟩
def b3976 : PLift (Upto 3976) := ⟨extend 1 b3975.down (by decide +kernel)⟩
def b3977 : PLift (Upto 3977) := ⟨extend 1 b3976.down (by decide +kernel)⟩
def b3978 : PLift (Upto 3978) := ⟨extend 1 b3977.down (by decide +kernel)⟩
def b3979 : PLift (Upto 3979) := ⟨extend 1 b3978.down (by decide +kernel)⟩
def b3980 : PLift (Upto 3980) := ⟨extend 1 b3979.down (by decide +kernel)⟩
def b3981 : PLift (Upto 3981) := ⟨extend 1 b3980.down (by decide +kernel)⟩
def b3982 : PLift (Upto 3982) := ⟨extend 1 b3981.down (by decide +kernel)⟩
def b3983 : PLift (Upto 3983) := ⟨extend 1 b3982.down (by decide +kernel)⟩
def b3984 : PLift (Upto 3984) := ⟨extend 1 b3983.down (by decide +kernel)⟩
def b3985 : PLift (Upto 3985) := ⟨extend 1 b3984.down (by decide +kernel)⟩
def b3986 : PLift (Upto 3986) := ⟨extend 1 b3985.down (by decide +kernel)⟩
def b3987 : PLift (Upto 3987) := ⟨extend 1 b3986.down (by decide +kernel)⟩
def b3988 : PLift (Upto 3988) := ⟨extend 1 b3987.down (by decide +kernel)⟩
def b3989 : PLift (Upto 3989) := ⟨extend 1 b3988.down (by decide +kernel)⟩
def b3990 : PLift (Upto 3990) := ⟨extend 1 b3989.down (by decide +kernel)⟩
def b3991 : PLift (Upto 3991) := ⟨extend 1 b3990.down (by decide +kernel)⟩
def b3992 : PLift (Upto 3992) := ⟨extend 1 b3991.down (by decide +kernel)⟩
def b3993 : PLift (Upto 3993) := ⟨extend 1 b3992.down (by decide +kernel)⟩
def b3994 : PLift (Upto 3994) := ⟨extend 1 b3993.down (by decide +kernel)⟩
def b3995 : PLift (Upto 3995) := ⟨extend 1 b3994.down (by decide +kernel)⟩
def b3996 : PLift (Upto 3996) := ⟨extend 1 b3995.down (by decide +kernel)⟩
def b3997 : PLift (Upto 3997) := ⟨extend 1 b3996.down (by decide +kernel)⟩
def b3998 : PLift (Upto 3998) := ⟨extend 1 b3997.down (by decide +kernel)⟩
def b3999 : PLift (Upto 3999) := ⟨extend 1 b3998.down (by decide +kernel)⟩
def b4000 : PLift (Upto 4000) := ⟨extend 1 b3999.down (by decide +kernel)⟩
def b4001 : PLift (Upto 4001) := ⟨extend 1 b4000.down (by decide +kernel)⟩
def b4002 : PLift (Upto 4002) := ⟨extend 1 b4001.down (by decide +kernel)⟩
def b4003 : PLift (Upto 4003) := ⟨extend 1 b4002.down (by decide +kernel)⟩
def b4004 : PLift (Upto 4004) := ⟨extend 1 b4003.down (by decide +kernel)⟩
def b4005 : PLift (Upto 4005) := ⟨extend 1 b4004.down (by decide +kernel)⟩
def b4006 : PLift (Upto 4006) := ⟨extend 1 b4005.down (by decide +kernel)⟩
def b4007 : PLift (Upto 4007) := ⟨extend 1 b4006.down (by decide +kernel)⟩
def b4008 : PLift (Upto 4008) := ⟨extend 1 b4007.down (by decide +kernel)⟩
def b4009 : PLift (Upto 4009) := ⟨extend 1 b4008.down (by decide +kernel)⟩
def b4010 : PLift (Upto 4010) := ⟨extend 1 b4009.down (by decide +kernel)⟩
def b4011 : PLift (Upto 4011) := ⟨extend 1 b4010.down (by decide +kernel)⟩
def b4012 : PLift (Upto 4012) := ⟨extend 1 b4011.down (by decide +kernel)⟩
def b4013 : PLift (Upto 4013) := ⟨extend 1 b4012.down (by decide +kernel)⟩
def b4014 : PLift (Upto 4014) := ⟨extend 1 b4013.down (by decide +kernel)⟩
def b4015 : PLift (Upto 4015) := ⟨extend 1 b4014.down (by decide +kernel)⟩
def b4016 : PLift (Upto 4016) := ⟨extend 1 b4015.down (by decide +kernel)⟩
def b4017 : PLift (Upto 4017) := ⟨extend 1 b4016.down (by decide +kernel)⟩
def b4018 : PLift (Upto 4018) := ⟨extend 1 b4017.down (by decide +kernel)⟩
def b4019 : PLift (Upto 4019) := ⟨extend 1 b4018.down (by decide +kernel)⟩
def b4020 : PLift (Upto 4020) := ⟨extend 1 b4019.down (by decide +kernel)⟩
def b4021 : PLift (Upto 4021) := ⟨extend 1 b4020.down (by decide +kernel)⟩
def b4022 : PLift (Upto 4022) := ⟨extend 1 b4021.down (by decide +kernel)⟩
def b4023 : PLift (Upto 4023) := ⟨extend 1 b4022.down (by decide +kernel)⟩
def b4024 : PLift (Upto 4024) := ⟨extend 1 b4023.down (by decide +kernel)⟩
def b4025 : PLift (Upto 4025) := ⟨extend 1 b4024.down (by decide +kernel)⟩
def b4026 : PLift (Upto 4026) := ⟨extend 1 b4025.down (by decide +kernel)⟩
def b4027 : PLift (Upto 4027) := ⟨extend 1 b4026.down (by decide +kernel)⟩
def b4028 : PLift (Upto 4028) := ⟨extend 1 b4027.down (by decide +kernel)⟩
def b4029 : PLift (Upto 4029) := ⟨extend 1 b4028.down (by decide +kernel)⟩
def b4030 : PLift (Upto 4030) := ⟨extend 1 b4029.down (by decide +kernel)⟩
def b4031 : PLift (Upto 4031) := ⟨extend 1 b4030.down (by decide +kernel)⟩
def b4032 : PLift (Upto 4032) := ⟨extend 1 b4031.down (by decide +kernel)⟩
def b4033 : PLift (Upto 4033) := ⟨extend 1 b4032.down (by decide +kernel)⟩
def b4034 : PLift (Upto 4034) := ⟨extend 1 b4033.down (by decide +kernel)⟩
def b4035 : PLift (Upto 4035) := ⟨extend 1 b4034.down (by decide +kernel)⟩
def b4036 : PLift (Upto 4036) := ⟨extend 1 b4035.down (by decide +kernel)⟩
def b4037 : PLift (Upto 4037) := ⟨extend 1 b4036.down (by decide +kernel)⟩
def b4038 : PLift (Upto 4038) := ⟨extend 1 b4037.down (by decide +kernel)⟩
def b4039 : PLift (Upto 4039) := ⟨extend 1 b4038.down (by decide +kernel)⟩
def b4040 : PLift (Upto 4040) := ⟨extend 1 b4039.down (by decide +kernel)⟩
def b4041 : PLift (Upto 4041) := ⟨extend 1 b4040.down (by decide +kernel)⟩
def b4042 : PLift (Upto 4042) := ⟨extend 1 b4041.down (by decide +kernel)⟩
def b4043 : PLift (Upto 4043) := ⟨extend 1 b4042.down (by decide +kernel)⟩
def b4044 : PLift (Upto 4044) := ⟨extend 1 b4043.down (by decide +kernel)⟩
def b4045 : PLift (Upto 4045) := ⟨extend 1 b4044.down (by decide +kernel)⟩
def b4046 : PLift (Upto 4046) := ⟨extend 1 b4045.down (by decide +kernel)⟩
def b4047 : PLift (Upto 4047) := ⟨extend 1 b4046.down (by decide +kernel)⟩
def b4048 : PLift (Upto 4048) := ⟨extend 1 b4047.down (by decide +kernel)⟩
def b4049 : PLift (Upto 4049) := ⟨extend 1 b4048.down (by decide +kernel)⟩
def b4050 : PLift (Upto 4050) := ⟨extend 1 b4049.down (by decide +kernel)⟩
def b4051 : PLift (Upto 4051) := ⟨extend 1 b4050.down (by decide +kernel)⟩
def b4052 : PLift (Upto 4052) := ⟨extend 1 b4051.down (by decide +kernel)⟩
def b4053 : PLift (Upto 4053) := ⟨extend 1 b4052.down (by decide +kernel)⟩
def b4054 : PLift (Upto 4054) := ⟨extend 1 b4053.down (by decide +kernel)⟩
def b4055 : PLift (Upto 4055) := ⟨extend 1 b4054.down (by decide +kernel)⟩
def b4056 : PLift (Upto 4056) := ⟨extend 1 b4055.down (by decide +kernel)⟩
def b4057 : PLift (Upto 4057) := ⟨extend 1 b4056.down (by decide +kernel)⟩
def b4058 : PLift (Upto 4058) := ⟨extend 1 b4057.down (by decide +kernel)⟩
def b4059 : PLift (Upto 4059) := ⟨extend 1 b4058.down (by decide +kernel)⟩
def b4060 : PLift (Upto 4060) := ⟨extend 1 b4059.down (by decide +kernel)⟩
def b4061 : PLift (Upto 4061) := ⟨extend 1 b4060.down (by decide +kernel)⟩
def b4062 : PLift (Upto 4062) := ⟨extend 1 b4061.down (by decide +kernel)⟩
def b4063 : PLift (Upto 4063) := ⟨extend 1 b4062.down (by decide +kernel)⟩
def b4064 : PLift (Upto 4064) := ⟨extend 1 b4063.down (by decide +kernel)⟩
def b4065 : PLift (Upto 4065) := ⟨extend 1 b4064.down (by decide +kernel)⟩
def b4066 : PLift (Upto 4066) := ⟨extend 1 b4065.down (by decide +kernel)⟩
def b4067 : PLift (Upto 4067) := ⟨extend 1 b4066.down (by decide +kernel)⟩
def b4068 : PLift (Upto 4068) := ⟨extend 1 b4067.down (by decide +kernel)⟩
def b4069 : PLift (Upto 4069) := ⟨extend 1 b4068.down (by decide +kernel)⟩
def b4070 : PLift (Upto 4070) := ⟨extend 1 b4069.down (by decide +kernel)⟩
def b4071 : PLift (Upto 4071) := ⟨extend 1 b4070.down (by decide +kernel)⟩
def b4072 : PLift (Upto 4072) := ⟨extend 1 b4071.down (by decide +kernel)⟩
def b4073 : PLift (Upto 4073) := ⟨extend 1 b4072.down (by decide +kernel)⟩
def b4074 : PLift (Upto 4074) := ⟨extend 1 b4073.down (by decide +kernel)⟩
def b4075 : PLift (Upto 4075) := ⟨extend 1 b4074.down (by decide +kernel)⟩
def b4076 : PLift (Upto 4076) := ⟨extend 1 b4075.down (by decide +kernel)⟩
def b4077 : PLift (Upto 4077) := ⟨extend 1 b4076.down (by decide +kernel)⟩
def b4078 : PLift (Upto 4078) := ⟨extend 1 b4077.down (by decide +kernel)⟩
def b4079 : PLift (Upto 4079) := ⟨extend 1 b4078.down (by decide +kernel)⟩
def b4080 : PLift (Upto 4080) := ⟨extend 1 b4079.down (by decide +kernel)⟩
def b4081 : PLift (Upto 4081) := ⟨extend 1 b4080.down (by decide +kernel)⟩
def b4082 : PLift (Upto 4082) := ⟨extend 1 b4081.down (by decide +kernel)⟩
def b4083 : PLift (Upto 4083) := ⟨extend 1 b4082.down (by decide +kernel)⟩
def b4084 : PLift (Upto 4084) := ⟨extend 1 b4083.down (by decide +kernel)⟩
def b4085 : PLift (Upto 4085) := ⟨extend 1 b4084.down (by decide +kernel)⟩
def b4086 : PLift (Upto 4086) := ⟨extend 1 b4085.down (by decide +kernel)⟩
def b4087 : PLift (Upto 4087) := ⟨extend 1 b4086.down (by decide +kernel)⟩
def b4088 : PLift (Upto 4088) := ⟨extend 1 b4087.down (by decide +kernel)⟩
def b4089 : PLift (Upto 4089) := ⟨extend 1 b4088.down (by decide +kernel)⟩
def b4090 : PLift (Upto 4090) := ⟨extend 1 b4089.down (by decide +kernel)⟩
def b4091 : PLift (Upto 4091) := ⟨extend 1 b4090.down (by decide +kernel)⟩
def b4092 : PLift (Upto 4092) := ⟨extend 1 b4091.down (by decide +kernel)⟩
def b4093 : PLift (Upto 4093) := ⟨extend 1 b4092.down (by decide +kernel)⟩
def b4094 : PLift (Upto 4094) := ⟨extend 1 b4093.down (by decide +kernel)⟩
def b4095 : PLift (Upto 4095) := ⟨extend 1 b4094.down (by decide +kernel)⟩
def b4096 : PLift (Upto 4096) := ⟨extend 1 b4095.down (by decide +kernel)⟩

/-- The problem itself below `4096`: `A(k) > 0` for `2 ≤ k < 4096`. -/
theorem A_pos_below {k : ℕ} (hk : 2 ≤ k) (hk4 : k < 4096) :
    0 < OMA.S_theta_sum_odd_part_positive_for_every_modulus.A k := by
  have h : ∑ a ∈ (Ico 1 k).filter Odd, ((k / a : ℕ) : ℤ) ≤
      2 * OMA.S_theta_sum_odd_part_positive_for_every_modulus.A k := by
    rw [OMA.R_theta_sum_odd_part_positive_for_every_modulus_R3.A_def]
    exact b4096.down k hk hk4
  have hge := OMA.R_theta_sum_odd_part_positive_for_every_modulus_R3.first_order_ge hk
  have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast hk
  linarith

end ThetaFinite

theorem OMA.solution : OMA.R_theta_sum_odd_part_positive_for_every_modulus_R3.H1 := by
  intro k hk1 hk2
  exact ThetaFinite.b4096.down k hk1 hk2
