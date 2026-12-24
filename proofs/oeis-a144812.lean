import OMAStatements.S_oeis_a144812
import Mathlib

-- Credit: @Cameron-Lyons
/-!
# OEIS A144812. Simultaneous ideal digital means

We prove unconditional infinitude through base eight. The main intermediate
result is DM.eventually_balanced. On every sufficiently large common window
it finds an integer with six separately balanced binary position classes
and the four exact digit sums in bases 3, 5, 6 and 7.

Reikku Kulon posed the question. We thank @flash631 for the length windows
and binary position classes in desk note 1619530, and @mariebks for the
earlier reduction and the separate finite witness check. For context on
the problem for two bases see Drmota and Spiegelhofer, arXiv:2501.00850.
This proof uses finite sums and elementary estimates throughout.

The Fourier argument needs both cancellation and a positive central term.
Averaging shifts isolates the low digits. Two applications of Cauchy-Schwarz
on the CRT coordinates isolate base six, even though its period overlaps
the binary and ternary periods. Pairs of strings which give the same exit
carries but different phases give uniform contraction. At small frequencies
we separate digit blocks by short gaps. Product means of two digits in
different bases can be large at comparable scales only when the period
ratio lies near one of finitely many rationals. Such pairs are sparse.
Taylor expansion and telescoping now give a positive central term. A finite
grid accounts for resonances, and character orthogonality extracts a solution.
-/

/- 1. Common intervals and the ten digit statistics -/

namespace DM
open Finset Filter
noncomputable section

abbrev Ang := Fin 10 → ℝ
abbrev Len := ℕ → ℕ

def bases : Finset ℕ := {2,3,5,6,7}

def ix (b i : ℕ) : Fin 10 :=
  if b = 2 then ⟨i % 6, by omega⟩ else
  if b = 3 then 6 else if b = 5 then 7 else if b = 6 then 8 else 9

def dig (b i n : ℕ) : ℕ := n / b ^ i % b

def cent (b i n : ℕ) : ℝ := (dig b i n : ℝ) - ((b : ℝ) - 1) / 2

def T (m : ℕ) : ℕ := 2 ^ (12 * m - 2)

structure Fit (m : ℕ) (L : Len) : Prop where
  pos : 1 ≤ m
  bin : L 2 = 12*m
  even : ∀ b ∈ bases, Even (L b)
  size : ∀ b ∈ bases, L b ≤ 12*m+1
  high : ∀ b ∈ bases, 3 * T m ≤ b ^ L b
  low : ∀ b ∈ bases, b ^ L b ≤ 6 * T m
  digits : ∀ b ∈ bases, ∀ n : ℕ, 2 * T m ≤ n → n < 3 * T m → (Nat.digits b n).length = L b

def Y (L : Len) (n : ℕ) (j : Fin 10) : ℤ :=
  ∑ b ∈ bases, ∑ i ∈ range (L b),
    if ix b i = j then 2 * (dig b i n : ℤ) - ((b : ℤ) - 1) else 0

def dot (L : Len) (w : Ang) (n : ℕ) : ℝ :=
  ∑ b ∈ bases, ∑ i ∈ range (L b), w (ix b i) * cent b i n

def e (x : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I)

def rav (N : ℕ) (f : ℕ → ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ n ∈ range N, f n

def cav (N : ℕ) (f : ℕ → ℂ) : ℂ := (N : ℂ)⁻¹ * ∑ n ∈ range N, f n

def phi (m : ℕ) (L : Len) (w : Ang) : ℂ :=
  cav (T m) fun n => e (dot L w (2 * T m + n))

def nd (x : ℝ) : ℝ := |x - (round x : ℝ)|

def defct (w : Ang) (b i : ℕ) : ℝ := nd (w (ix b (i+1)) - (b : ℝ) * w (ix b i))

def Resonant (w : Ang) : Prop := ∀ b ∈ bases, ∀ i : ℕ, i < 6 → defct w b i = 0

def Decay : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ L : Len, Fit m L →
  ∀ (w : Ang) (b : ℕ), b ∈ bases → ∀ i : ℕ, i < 6 →
    ‖phi m L w‖ ≤ C * Real.exp (-(c * (m : ℝ) * defct w b i ^ 2))

def Near (m : ℕ) (M : ℝ) (w : Ang) : Prop :=
  ∀ j, |w j| * Real.sqrt (m : ℝ) ≤ M

def Central : Prop :=
  ∀ M : ℝ, 0 < M → ∃ d : ℝ, 0 < d ∧ ∀ᶠ m : ℕ in atTop, ∀ L : Len, Fit m L →
  ∀ w : Ang, Near m M w → d ≤ (phi m L w).re

abbrev RIndex := Fin 10 → Fin 2520
abbrev ZVec := Fin 10 → ℤ

def rho (r : RIndex) : Ang := fun j => (r j : ℕ) / (1260 : ℝ)

def shift (m : ℕ) (t : ZVec) : Ang := fun j => (t j : ℝ) / (2520 * (m : ℝ))

def grid (m : ℕ) : Finset ZVec :=
  Fintype.piFinset fun _ => Ico (-(m : ℤ)) (m : ℤ)

def GridPos (m : ℕ) (L : Len) : Prop :=
  0 < ∑ r : RIndex, ∑ t ∈ grid m, (phi m L (rho r + shift m t)).re

def GridDecay : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ L : Len, Fit m L →
  ∀ (r : RIndex) (t : ZVec), t ∈ grid m → ∀ j : Fin 10,
    ‖phi m L (rho r + shift m t)‖ ≤ C * Real.exp (-(c * (t j : ℝ)^2 / (m : ℝ)))

def GridNear : Prop :=
  ∀ M ε : ℝ, 0 < M → 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ L : Len, Fit m L →
  ∀ (r : RIndex) (w : Ang), Near m M w → -ε ≤ (phi m L (rho r + w)).re

def height (k b : ℕ) : ℕ :=
  if b = 2 then 6*k else if b = 3 then 3*k else if b = 5 then 2*k else k

def R (k : ℕ) : ℕ := 6^k

def Q (k : ℕ) : ℕ := (2^(6*k)) * (3^(3*k)) * (5^(2*k)) * (7^k)

def wave (b l : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℂ :=
  e (∑ i ∈ range l, a i * (dig b i n : ℝ))

def dif (h : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ := f (n+h) * star (f n)

def part (k : ℕ) (w : Ang) (b : ℕ) : ℕ → ℂ :=
  wave b (height k b) (fun i => w (ix b i))

def lowprod (k : ℕ) (w : Ang) (n : ℕ) : ℂ :=
  ∏ b ∈ bases, part k w b n

def corr (k : ℕ) (w : Ang) (h : ℕ) : ℂ :=
  cav (Q k) (dif h (lowprod k w))

def avgCorr (k : ℕ) (w : Ang) : ℝ :=
  rav (R k) fun h => ‖corr k w h‖

def CorrDecay : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ (w : Ang) (b : ℕ),
  b ∈ bases → ∀ i : ℕ, i < 6 →
    avgCorr k w ≤ C * Real.exp (-(c * (k : ℝ) * defct w b i ^ 2))

end
end DM

/- 2. Simultaneous length windows and grouping in powers of two -/

namespace DM.DNum
open Finset

lemma base_bounds {b : ℕ} (hb : b ∈ bases) : 2 ≤ b ∧ b ≤ 7 := by
  simp [bases] at hb
  omega

lemma full_power {m : ℕ} (hm : 1 ≤ m) : 2 ^ (12 * m) = 4 * T m := by
  unfold T
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show 2 + (12 * m - 2) = 12 * m by omega]

lemma length_of_power {b l n : ℕ} (hb : 1 < b) (hn : 0 < n)
    (lo : b ^ l ≤ b * n) (hi : n < b ^ l) : (Nat.digits b n).length = l := by
  apply le_antisymm
  · rw [Nat.length_digits b n hb hn.ne']
    exact Nat.log_lt_of_lt_pow hn.ne' hi
  · apply Nat.le_of_lt_succ
    apply (Nat.pow_lt_pow_iff_right hb).1
    rw [pow_succ']
    exact lo.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_base_pow_length_digits hb) (by omega))

-- Round down to an even exponent, then sort the remaining ratios into thirds.
def expo (b i : ℕ) := 2 * Nat.log (b^2) (2 ^ (12 * i))

lemma expo_two (i : ℕ) : expo 2 i = 12 * i := by
  have he : (2 : ℕ) ^ (12 * i) = (2^2) ^ (6 * i) := by
    rw [← pow_mul, show 2 * (6 * i) = 12 * i by omega]
  unfold expo
  rw [he, Nat.log_pow (by decide)]
  omega

lemma expo_bounds {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    b ^ expo b i ≤ 2 ^ (12 * i) ∧ 2 ^ (12 * i) < b^2 * b ^ expo b i := by
  unfold expo
  rw [pow_mul]
  refine ⟨Nat.pow_log_le_self _ (by positivity), ?_⟩
  rw [← pow_succ']
  exact Nat.lt_pow_succ_log_self (Nat.one_lt_pow (by decide) hb) _

def box (i : ℕ) (b : ↥bases) : Fin 147 :=
  ⟨3 * 2 ^ (12 * i) / b.val ^ expo b.val i, by
    obtain ⟨hl, hu⟩ := base_bounds b.property
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (show 0 < b.val by omega))).2
    refine (Nat.mul_lt_mul_of_pos_left (expo_bounds hl i).2 (by decide : 0 < 3)).trans_le ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hu 2))⟩

lemma repeat_color {α : Type} [Finite α] (c : ℕ → α) (K : ℕ) :
    ∃ i j, i + K < j ∧ c i = c j := by
  have hd : ∀ i j : ℕ, i < j → i * (K + 1) + K < j * (K + 1) := by
    intro i j hij
    have h := Nat.mul_le_mul_right (K + 1) hij
    rw [Nat.succ_mul] at h
    omega
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => c (i * (K + 1))
  rcases lt_or_gt_of_ne hne with hl | hg
  · exact ⟨_, _, hd i j hl, he⟩
  · exact ⟨_, _, hd j i hg, he.symm⟩

-- The two ratios are at least one and differ by less than a third.
lemma box_bound {i j b : ℕ} (hb : b ∈ bases) (h : box i = box j) :
    3 * 2 ^ (12 * j) * b ^ expo b i ≤ 4 * 2 ^ (12 * i) * b ^ expo b j := by
  have hc : 3 * 2 ^ (12 * i) / b ^ expo b i = 3 * 2 ^ (12 * j) / b ^ expo b j :=
    congrArg Fin.val (congrFun h ⟨b, hb⟩)
  have hb' := (base_bounds hb).1
  have hu : 3 * 2 ^ (12 * j) ≤ (3 * 2 ^ (12 * i) / b ^ expo b i + 1) * b ^ expo b j := by
    rw [hc, add_mul, one_mul]
    exact (Nat.lt_div_mul_add (Nat.pow_pos (show 0 < b by omega))).le
  have hl : (3 * 2 ^ (12 * i) / b ^ expo b i + 1) * b ^ expo b i ≤ 4 * 2 ^ (12 * i) := by
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self (3 * 2 ^ (12 * i)) (b ^ expo b i)
    have := (expo_bounds hb' i).1
    omega
  refine (Nat.mul_le_mul_right _ hu).trans ?_
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ hl

lemma fit_of_bounds {m : ℕ} {L : Len} (hm : 1 ≤ m) (hbin : L 2 = 12 * m)
    (heven : ∀ b ∈ bases, Even (L b))
    (hp : ∀ b ∈ bases, 3 * 2 ^ (12 * m) ≤ 4 * b ^ L b ∧
      3 * b ^ L b ≤ 4 * 2 ^ (12 * m)) : Fit m L := by
  have ht := full_power hm
  refine ⟨hm, hbin, heven, ?_, ?_, ?_, ?_⟩
  · intro b hb
    apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).1
    refine (Nat.pow_le_pow_left (base_bounds hb).1 _).trans ?_
    rw [pow_succ]
    have := (hp b hb).2
    omega
  · intro b hb
    have := (hp b hb).1
    omega
  · intro b hb
    have := (hp b hb).2
    omega
  · intro b hb n lo hi
    obtain ⟨h₁, h₂⟩ := hp b hb
    have hbase := (base_bounds hb).1
    apply length_of_power hbase (by omega) _ (by omega)
    by_cases h : b = 2
    · subst b
      rw [hbin]
      omega
    · exact le_trans (by omega : b ^ L b ≤ 3 * n) (Nat.mul_le_mul_right n (by omega))

-- Subtract the indices and exponents of a repeated color to obtain the window.
theorem windows : ∀ K : ℕ, ∃ m : ℕ, K < m ∧ ∃ L : Len, Fit m L := by
  intro K
  obtain ⟨i, j, hij, h⟩ := repeat_color box K
  let m := j - i
  let L : Len := fun b => expo b j - expo b i
  have hm : K < m := by unfold m; omega
  have hex : ∀ b, expo b i ≤ expo b j := fun b =>
    Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 12 (by omega))))
  refine ⟨m, hm, L, fit_of_bounds (by omega) ?_ ?_ ?_⟩
  · simp only [L, m, expo_two, Nat.mul_sub]
  · intro b _
    exact (Nat.even_sub (hex b)).2 (iff_of_true (even_two.mul_right _) (even_two.mul_right _))
  · intro b hb
    have h₂ : 2 ^ (12 * m) * 2 ^ (12 * i) = 2 ^ (12 * j) := by
      rw [← pow_add, ← Nat.mul_add, show m + i = j by unfold m; omega]
    have hb' : b ^ L b * b ^ expo b i = b ^ expo b j := Nat.pow_sub_mul_pow b (hex b)
    have hpos : 0 < 2 ^ (12 * i) * b ^ expo b i := by
      have := (base_bounds hb).1
      positivity
    have h₁ := box_bound hb h
    have h₃ := box_bound hb h.symm
    rw [← h₂, ← hb'] at h₁ h₃
    constructor
    · apply Nat.le_of_mul_le_mul_right _ hpos
      convert h₁ using 1 <;> ac_rfl
    · apply Nat.le_of_mul_le_mul_right _ hpos
      convert h₃ using 1 <;> ac_rfl

-- Decode the common base of all terms in a component of Y.
def baseOf (j : Fin 10) : ℕ :=
  if j.val < 6 then 2 else if j.val = 6 then 3 else if j.val = 7 then 5 else
  if j.val = 8 then 6 else 7

lemma baseOf_ix {b : ℕ} (hb : b ∈ bases) (i : ℕ) : baseOf (ix b i) = b := by
  simp [bases] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · simp [ix, baseOf, Nat.mod_lt i (by decide : 0 < 6)]
  all_goals norm_num [ix, baseOf]

lemma weigh_base {L : Len} {n b : ℕ} (h : ∀ j, Y L n j = 0)
    (hb : b ∈ bases) (w : Fin 10 → ℤ) :
    ∑ i ∈ range (L b), w (ix b i) * (2 * (dig b i n : ℤ) - ((b : ℤ) - 1)) = 0 := by
  let v : Fin 10 → ℤ := fun j => if baseOf j = b then w j else 0
  have hv : ∑ j, v j * Y L n j = 0 := by simp [h]
  simp only [Y, mul_sum, mul_ite, mul_zero] at hv
  rw [sum_comm, sum_eq_single_of_mem b hb] at hv
  · rw [sum_comm] at hv
    simpa [v, baseOf_ix hb] using hv
  · intro c hc hne
    rw [sum_comm]
    simp [v, baseOf_ix hc, hne]

lemma sum_dig {b n l : ℕ} (hb : 1 < b) (hlen : (Nat.digits b n).length = l) :
    ∑ i ∈ range l, dig b i n = (Nat.digits b n).sum := by
  induction l generalizing n with
  | zero =>
    simp [List.length_eq_zero_iff.mp hlen]
  | succ l ih =>
    have hn : n ≠ 0 := by intro he; simp [he] at hlen
    rw [Nat.digits_eq_cons_digits_div hb hn, List.length_cons, Nat.succ.injEq] at hlen
    rw [Nat.digits_eq_cons_digits_div hb hn, List.sum_cons, sum_range_succ',
      add_comm, ← ih hlen]
    simp [dig, pow_succ', Nat.div_div_eq_div_mul]

lemma balance_of_sum {b n l : ℕ} (hb : 1 < b) (hlen : (Nat.digits b n).length = l)
    (hs : ∑ i ∈ range l, (2 * (dig b i n : ℤ) - ((b : ℤ) - 1)) = 0) :
    2 * (Nat.digits b n).sum = (b - 1) * (Nat.digits b n).length := by
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    ← Nat.cast_sum, sum_dig hb hlen] at hs
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b),
    Nat.cast_one, hlen]
  exact (sub_eq_zero.mp hs).trans (mul_comm _ _)

lemma block (x a : ℕ) :
    ∑ i ∈ range a, (2 : ℤ)^i * (2 * (dig 2 i x : ℤ) - 1) =
      2 * (↑(x % 2^a) : ℤ) - ((2 : ℤ)^a - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ih, pow_succ, Nat.mod_mul]
    unfold dig
    push_cast
    ring

-- A block of a bits, weighted by powers of two, gives one base-2^a digit.
lemma fold_blocks (n a t : ℕ) :
    ∑ i ∈ range (a * t), (2 : ℤ)^(i % a) * (2 * (dig 2 i n : ℤ) - 1) =
      ∑ k ∈ range t, (2 * (dig (2^a) k n : ℤ) - ((↑(2^a : ℕ) : ℤ) - 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    apply congrArg (_ + ·)
    convert block (n / (2^a)^t) a using 1
    · refine sum_congr rfl ?_
      intro i hi
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hi)]
      simp only [dig, Nat.div_div_eq_div_mul, pow_add, pow_mul]
    · simp [dig]

lemma binary_power {m : ℕ} {L : Len} (hf : Fit m L) {n : ℕ}
    (lo : 2 * T m ≤ n) (hi : n < 3 * T m) (h : ∀ j, Y L n j = 0)
    {a t : ℕ} (ha : 0 < a) (hd : a ∣ 6) (ht : a * t = 12 * m) :
    2 * (Nat.digits (2^a) n).sum = (2^a - 1) * (Nat.digits (2^a) n).length := by
  have hb := Nat.one_lt_pow ha.ne' (show 1 < 2 by decide)
  have he : (2^a)^t = 4 * T m := by rw [← pow_mul, ht, full_power hf.pos]
  have hlen : (Nat.digits (2^a) n).length = t := by
    apply length_of_power hb (by omega)
    · rw [he]
      exact le_trans (by omega : 4 * T m ≤ 2 * n) (Nat.mul_le_mul_right n hb)
    · rw [he]
      omega
  apply balance_of_sum hb hlen
  rw [← fold_blocks]
  -- Since a divides six, each binary coordinate has a constant weight.
  have hw := weigh_base h (show 2 ∈ bases by decide) (fun j => 2^(j.val % a))
  simpa [ix, hf.bin, ht, Nat.mod_mod_of_dvd _ hd] using hw

theorem balance {m : ℕ} {L : Len} (hf : Fit m L) {n : ℕ}
    (lo : 2 * T m ≤ n) (hi : n < 3 * T m) (h : ∀ j, Y L n j = 0) :
    0 < n ∧ ∀ b : ℕ, 2 ≤ b → b ≤ 8 →
      2 * (Nat.digits b n).sum = (b - 1) * (Nat.digits b n).length := by
  refine ⟨by omega, ?_⟩
  intro b hb hu
  by_cases hmem : b ∈ bases
  · apply balance_of_sum hb (hf.digits b hmem n lo hi)
    simpa using weigh_base h hmem (fun _ => 1)
  · simp [bases] at hmem
    rcases (show b = 4 ∨ b = 8 by omega) with rfl | rfl
    · exact binary_power hf lo hi h (a := 2) (t := 6 * m) (by decide) (by decide) (by omega)
    · exact binary_power hf lo hi h (a := 3) (t := 4 * m) (by decide) (by decide) (by omega)

end DM.DNum

/- 3. Detection by finite character sums -/

namespace DM.DInv
open Finset
noncomputable section

lemma dot_eq (L : Len) (n : ℕ) (w : Ang) :
    dot L w n = ∑ j, w j * (Y L n j : ℝ) / 2 := by
  unfold dot Y
  simp only [Int.cast_sum, mul_sum, sum_div]
  rw [sum_comm (s := univ) (t := bases)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun i _ => ?_
  simp only [Int.cast_ite, Int.cast_zero, mul_ite_zero, ite_div, zero_div, sum_ite_eq,
    mem_univ, if_true, cent, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_one]
  ring

lemma Y_bound {m : ℕ} {L : Len} (hf : Fit m L) (n : ℕ) (j : Fin 10) :
    |Y L n j| < 5040 * (m : ℤ) := by
  have hcard : bases.card = 5 := by decide
  calc
    |Y L n j| ≤ bases.card • ((12 * (m : ℤ) + 1) * 6) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ ?_)
      intro b hb
      have hb' : 1 ≤ b ∧ b ≤ 7 := by
        simp only [bases, mem_insert, mem_singleton] at hb
        omega
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply le_trans (sum_le_card_nsmul _ _ (6 : ℤ) ?_)
      · rw [nsmul_eq_mul, card_range]
        have := hf.size b hb
        omega
      · intro i _
        have hd : dig b i n < b := Nat.mod_lt _ hb'.1
        split <;> exact abs_le.mpr (by omega)
    _ < 5040 * (m : ℤ) := by
      rw [hcard, nsmul_eq_mul]
      have := hf.pos
      omega

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

private lemma e_eq_one (x : ℝ) : e x = 1 ↔ ∃ z : ℤ, x = z := by
  have hn : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  unfold e
  rw [show 2 * (Real.pi : ℂ) * x * Complex.I =
    (x : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_eq_one_iff]
  simp only [mul_left_inj' hn, ← Complex.ofReal_intCast, Complex.ofReal_inj]

-- Multiplication by e x - 1 turns the shifted progression into a telescoping sum.
private lemma geom (a x : ℝ) (n : ℕ) (hx : e x ≠ 1) (hn : e (↑n * x) = 1) :
    ∑ k ∈ range n, e ((a + k) * x) = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hx)
  rw [sum_mul]
  refine Eq.trans ?_ ((sum_range_sub (fun k => e ((a + ↑k) * x)) n).trans ?_)
  · refine sum_congr rfl fun k _ => ?_
    rw [mul_sub, mul_one, ← e_add, Nat.cast_add, Nat.cast_one, ← add_assoc, add_mul (a + k),
      one_mul]
  · rw [Nat.cast_zero, add_zero, add_mul, e_add, hn, mul_one, sub_self]

-- Either the 2520 coarse frequencies cancel, or the 2m shifts do.
private lemma coord {m : ℕ} {y : ℤ} (hm : 1 ≤ m) (hy : y ≠ 0)
    (hb : |y| < 5040 * (m : ℤ)) :
    (∑ r : Fin 2520, e ((r.val : ℝ) * ((y : ℝ) / 2520))) *
      (∑ t ∈ Ico (-(m : ℤ)) m, e ((t : ℝ) * ((y : ℝ) / (5040 * (m : ℝ))))) = 0 := by
  by_cases h : e ((y : ℝ) / 2520) = 1
  · apply mul_eq_zero_of_right
    let x := (y : ℝ) / (5040 * (m : ℝ))
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hp : 0 < 5040 * (m : ℝ) := by positivity
    have hx : e x ≠ 1 := by
      intro he
      obtain ⟨z, hz⟩ := (e_eq_one x).mp he
      have hn : x ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hy) hp.ne'
      have hs : |x| < 1 := by
        unfold x
        rw [abs_div, abs_of_pos hp, div_lt_one hp]
        exact_mod_cast hb
      rw [hz] at hn hs
      have hge : (1 : ℝ) ≤ |(z : ℝ)| := by
        exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.mp hn)
      exact hs.not_ge hge
    have hn : e (↑(2 * m) * x) = 1 := by
      rw [show ↑(2 * m) * x = (y : ℝ) / 2520 by
        unfold x
        push_cast
        field_simp
        ring]
      exact h
    refine Eq.trans ?_ (geom (-(m : ℝ)) x (2 * m) hx hn)
    symm
    refine sum_nbij' (fun k => (k : ℤ) - m) (fun t => (t + m).toNat) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_range, mem_Ico]
      omega
    · simp only [mem_range, mem_Ico]
      omega
    · omega
    · simp only [mem_Ico]
      omega
    · intro k _
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_add_neg, add_comm]
  · apply mul_eq_zero_of_left
    have hn : e (↑(2520 : ℕ) * ((y : ℝ) / 2520)) = 1 := by
      apply (e_eq_one _).mpr
      exact ⟨y, by push_cast; ring⟩
    simpa only [zero_add, sum_range] using geom 0 _ 2520 h hn

private lemma e_sum (f : Fin 10 → ℝ) : e (∑ j, f j) = ∏ j, e (f j) := by
  unfold e
  rw [Complex.ofReal_sum, mul_sum, sum_mul, Complex.exp_sum]

private lemma cancel_grid {m : ℕ} {L : Len} (hf : Fit m L) (n : ℕ) (j : Fin 10)
    (hj : Y L n j ≠ 0) :
    (∑ r : RIndex, ∑ t ∈ grid m, e (dot L (rho r + shift m t) n)) = 0 := by
  -- Factoring the two sums keeps all ten coordinates independent.
  let f := fun (k : Fin 10) (r : Fin 2520) => e ((r.val : ℝ) * ((Y L n k : ℝ) / 2520))
  let g := fun (k : Fin 10) (t : ℤ) => e ((t : ℝ) * ((Y L n k : ℝ) / (5040 * (m : ℝ))))
  calc
    _ = ∑ r : RIndex, ∑ t ∈ grid m, (∏ k, f k (r k)) * ∏ k, g k (t k) := by
      refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
      rw [dot_eq, e_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun k _ => ?_
      dsimp only [f, g, Pi.add_apply, rho, shift]
      rw [← e_add]
      apply congrArg e
      ring
    _ = ∏ k, ((∑ r, f k r) * ∑ t ∈ Ico (-(m : ℤ)) m, g k t) := by
      rw [prod_mul_distrib, Fintype.prod_sum f, prod_univ_sum _ g, sum_mul_sum]
      rfl
    _ = 0 := prod_eq_zero (mem_univ j) (coord hf.pos hj (Y_bound hf n j))

/-- A positive real grid sum forces at least one simultaneous zero of the digit errors. -/
theorem detect {m : ℕ} {L : Len} (hf : Fit m L) (h : GridPos m L) :
    ∃ n : ℕ, 2 * T m ≤ n ∧ n < 3 * T m ∧ ∀ j, Y L n j = 0 := by
  by_contra hn
  push Not at hn
  have hz : (∑ r : RIndex, ∑ t ∈ grid m, phi m L (rho r + shift m t)) = 0 := by
    unfold phi cav
    simp only [← mul_sum]
    apply mul_eq_zero_of_right
    conv_lhs =>
      enter [2, r]
      rw [sum_comm]
    rw [sum_comm]
    refine sum_eq_zero fun n hmem => ?_
    have := mem_range.mp hmem
    obtain ⟨j, hj⟩ := hn (2 * T m + n) (by omega) (by omega)
    exact cancel_grid hf _ j hj
  have hr := congrArg Complex.re hz
  simp only [Complex.re_sum, Complex.zero_re] at hr
  exact (ne_of_gt h) hr

end
end DM.DInv

/- 4. Low digit correlation bounds -/

namespace DM
open Finset Filter
noncomputable section

def cut (k b : ℕ) : ℕ := if b = 2 ∨ b = 3 then k else 0

def singleAvg (k : ℕ) (w : Ang) (b : ℕ) : ℝ :=
  rav (R k) fun h => rav (b ^ cut k b) fun r =>
    ‖cav (b ^ (height k b - cut k b)) fun z =>
      dif h (part k w b) (r + b ^ cut k b * z)‖

def doubleAvg (k : ℕ) (w : Ang) : ℝ :=
  rav (2^k) fun u => rav (3^k) fun v =>
    ‖cav (R k) (dif (3^k * u) (dif (2^k * v) (part k w 6)))‖ ^ 2

def SingleCRT : Prop :=
  ∀ k : ℕ, ∀ w : Ang, ∀ b ∈ bases, b ≠ 6 → avgCorr k w ≤ singleAvg k w b

def DoubleCRT : Prop :=
  ∀ k : ℕ, ∀ w : Ang, avgCorr k w ^ 4 ≤ doubleAvg k w

def SingleDecay : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ (w : Ang) (b : ℕ),
  b ∈ bases → b ≠ 6 → ∀ i : ℕ, i < 6 →
    singleAvg k w b ≤ C * Real.exp (-(c * (k : ℝ) * defct w b i ^ 2))

def DoubleDecay : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ w : Ang, ∀ i : ℕ, i < 6 →
    doubleAvg k w ≤ C * Real.exp (-(c * (k : ℝ) * defct w 6 i ^ 2))

end
end DM

/- 5. Isolating a single prime base -/

namespace DM.DPrime
open Finset
noncomputable section

lemma cav_split (A B : ℕ) (f : ℕ → ℂ) :
    cav (A * B) f = cav A fun r => cav B fun z => f (r + A * z) := by
  have hs : ∑ n ∈ range (A * B), f n =
      ∑ z ∈ range B, ∑ r ∈ range A, f (r + A * z) := by
    induction B with
    | zero => simp
    | succ B ih =>
      rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
      simp only [add_comm]
  unfold cav
  rw [hs, sum_comm, Nat.cast_mul, mul_inv, mul_assoc, mul_sum]

lemma norm_cav_le {N : ℕ} {f : ℕ → ℂ} {g : ℕ → ℝ}
    (h : ∀ i, ‖f i‖ ≤ g i) : ‖cav N f‖ ≤ rav N g := by
  rw [cav, rav, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (sum_le_sum fun i _ => h i)) (by positivity)

lemma norm_cav_le_const {N : ℕ} (hN : 0 < N) {f : ℕ → ℂ} {c : ℝ}
    (h : ∀ i, ‖f i‖ ≤ c) : ‖cav N f‖ ≤ c := by
  refine (norm_cav_le (g := fun _ => c) h).trans_eq ?_
  rw [rav, sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

lemma affine_cav {Z U : ℕ} (hZ : 0 < Z) (hc : Nat.Coprime Z U)
    (y : ℕ) (f : ℕ → ℂ) :
    (cav Z fun z => f ((y + U * z) % Z)) = cav Z f := by
  let p := fun z => (y + U * z) % Z
  have hm : Set.MapsTo p (range Z) (range Z) := fun _ _ => mem_range.mpr (Nat.mod_lt _ hZ)
  have hi : Set.InjOn p (range Z) := by
    intro a ha b hb he
    have he' : y + U * a ≡ y + U * b [MOD Z] := he
    exact (Nat.ModEq.cancel_left_of_coprime hc (he'.add_left_cancel' y)).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  unfold cav
  congr 1
  exact sum_nbij p (fun _ h => hm h) hi (surjOn_of_injOn_of_card_le p hm hi le_rfl)
    (fun _ _ => rfl)

-- Write n = r + B * (y + U * z). Varying z fixes g and permutes the high digits of f.
lemma isolate {B U Z : ℕ} (hU : 0 < U) (hZ : 0 < Z) (hc : Nat.Coprime Z U)
    (f g : ℕ → ℂ)
    (hf : ∀ {m n}, m ≡ n [MOD B * Z] → f m = f n)
    (hg : ∀ {m n}, m ≡ n [MOD B * U] → g m = g n)
    (hn : ∀ n, ‖g n‖ = 1) :
    ‖cav (B * (U * Z)) (fun n => f n * g n)‖ ≤
      rav B fun r => ‖cav Z fun z => f (r + B * z)‖ := by
  rw [cav_split]
  apply norm_cav_le
  intro r
  rw [cav_split]
  apply norm_cav_le_const hU
  intro y
  have hp (z : ℕ) :
      f (r + B * (y + U * z)) * g (r + B * (y + U * z)) =
      f (r + B * ((y + U * z) % Z)) * g (r + B * y) := by
    rw [hf (((Nat.mod_modEq _ Z).symm.mul_left' B).add_left r)]
    congr 1
    apply hg
    rw [mul_add, ← mul_assoc, ← add_assoc]
    exact Nat.add_mul_mod_self_left _ _ _
  simp only [hp]
  rw [cav, ← sum_mul, ← mul_assoc, ← cav,
    affine_cav hZ hc y (fun z => f (r + B * z)), norm_mul, hn, mul_one]

lemma factors (k b : ℕ) (hb : b ∈ bases) (hn : b ≠ 6) :
    0 < b ∧ cut k b ≤ height k b ∧
    ∃ U : ℕ, 0 < U ∧ Nat.Coprime (b ^ (height k b - cut k b)) U ∧
      Q k = b ^ cut k b * (U * b ^ (height k b - cut k b)) ∧
      ∀ c ∈ bases.erase b, c ^ height k c ∣ b ^ cut k b * U := by
  -- Each modulus at level k is the kth power of its level-one value.
  have one : ∀ b ∈ bases, b ≠ 6 →
      let u := Q 1 / b ^ height 1 b
      0 < b ∧ cut 1 b ≤ height 1 b ∧ 0 < u ∧
        Nat.Coprime (b ^ (height 1 b - cut 1 b)) u ∧
        Q 1 = b ^ cut 1 b * (u * b ^ (height 1 b - cut 1 b)) ∧
        ∀ c ∈ bases.erase b, c ^ height 1 c ∣ b ^ cut 1 b * u := by decide
  obtain ⟨hb', hl, hu, hc, hq, hd⟩ := one b hb hn
  have hheight (c : ℕ) : height k c = height 1 c * k := by
    unfold height
    split_ifs <;> simp
  have hcut : cut k b = cut 1 b * k := by
    unfold cut
    split_ifs <;> simp
  have hQ : Q k = Q 1 ^ k := by simp only [Q, mul_pow, ← pow_mul, mul_one, pow_one]
  rw [hheight, hcut, ← Nat.sub_mul, pow_mul, pow_mul, hQ, hq, mul_pow, mul_pow]
  refine ⟨hb', Nat.mul_le_mul_right k hl, (Q 1 / b ^ height 1 b) ^ k,
    pow_pos hu k, hc.pow k k, rfl, ?_⟩
  intro c h
  rw [hheight, pow_mul, ← mul_pow]
  exact pow_dvd_pow_of_dvd (hd c h) k

lemma part_mod {k b m n : ℕ} (w : Ang) (h : m ≡ n [MOD b ^ height k b]) :
    part k w b m = part k w b n := by
  unfold part wave
  congr 1
  apply sum_congr rfl
  intro i hi
  have h' : m ≡ n [MOD b ^ i * b] := h.of_dvd (by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow _ (mem_range.mp hi))
  have hd : dig b i m = dig b i n := by
    simpa only [dig, Nat.mod_mul_right_div_self] using congrArg (· / b ^ i) h'
  rw [hd]

lemma dif_mod {k b m n : ℕ} (w : Ang) (d : ℕ) (h : m ≡ n [MOD b ^ height k b]) :
    dif d (part k w b) m = dif d (part k w b) n := by
  rw [dif, dif, part_mod w (h.add_right d), part_mod w h]

lemma dif_norm (k b n d : ℕ) (w : Ang) :
    ‖dif d (part k w b) n‖ = 1 := by
  simp [dif, part, wave, e, Complex.norm_exp]

theorem bound : SingleCRT := by
  intro k w b hb hn
  obtain ⟨hb', hl, U, hu, hc, hq, hd⟩ := factors k b hb hn
  unfold avgCorr singleAvg rav
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
  intro d _
  let F (c n : ℕ) := dif d (part k w c) n
  let G (n : ℕ) := ∏ c ∈ bases.erase b, F c n
  have hprod : dif d (lowprod k w) = fun n => F b n * G n := by
    funext n
    rw [show F b n * G n = ∏ c ∈ bases, F c n from mul_prod_erase bases (fun c => F c n) hb]
    simp only [F, dif, lowprod, star_prod, prod_mul_distrib]
  rw [corr, hprod, hq]
  apply isolate hu (pow_pos hb' _) hc
  · intro m n hm
    rw [← pow_add, Nat.add_sub_of_le hl] at hm
    exact dif_mod w d hm
  · intro m n hm
    exact prod_congr rfl fun c h => dif_mod w d (hm.of_dvd (hd c h))
  · intro n
    simp only [G, F, norm_prod, dif_norm, prod_const_one]

end
end DM.DPrime

/- 6. Two Cauchy-Schwarz steps for the base-six factor -/

namespace DM.DBox
open Finset Function
noncomputable section

/- Finite averages and translations. -/

variable {N M A B : ℕ}

theorem period_dvd {α : Type} {f : ℕ → α} (hf : Periodic f N) (h : N ∣ M) :
    Periodic f M := by
  obtain ⟨d, rfl⟩ := h
  simpa only [nsmul_eq_mul, Nat.cast_id, mul_comm d] using hf.nsmul d

theorem period_mod {α : Type} {f : ℕ → α} (hf : Periodic f N) (t : ℕ) :
    f t = f (t % N) := by
  simpa only [Nat.mod_add_div] using period_dvd hf (dvd_mul_right N (t/N)) (t%N)

section
variable {K : Type} [Field K]

def av (N : ℕ) (f : ℕ → K) := (N : K)⁻¹ * ∑ n ∈ range N, f n

theorem av_const [CharZero K] (hN : 0 < N) (x : K) : av N (fun _ => x) = x := by
  rw [av, sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]

theorem av_congr {f g : ℕ → K} (h : ∀ t, f t = g t) : av N f = av N g :=
  congrArg _ (funext h)

theorem av_comm (M N : ℕ) (f : ℕ → ℕ → K) :
    av M (fun m => av N (f m)) = av N (fun n => av M (fun m => f m n)) := by
  simp only [av, ← mul_sum]
  rw [sum_comm, mul_left_comm]

theorem av_shift {f : ℕ → K} (hf : Periodic f N) (a : ℕ) :
    av N (fun n => f (n+a)) = av N f := by
  have e := sum_range_add f a N
  rw [Nat.add_comm a N, sum_range_add] at e
  have p (n : ℕ) : f (N+n) = f n := by rw [add_comm]; exact hf n
  simp_rw [p, add_comm a] at e
  rw [add_comm] at e
  exact congrArg ((N : K)⁻¹ * ·) (add_left_cancel e.symm)

theorem av_periods [CharZero K] (hM : 0 < M) (hN : 0 < N) {f : ℕ → K}
    (hm : Periodic f M) (hn : Periodic f N) : av M f = av N f := by
  have e := av_comm M N (fun m n => f (m+n))
  have p (m : ℕ) : av N (fun n => f (m+n)) = av N f := by
    simp_rw [add_comm m]
    exact av_shift hn m
  simp_rw [p, av_shift hm, av_const hM, av_const hN] at e
  exact e.symm

/- A complete average over a longer period repeats the shorter average.
Multiplication by a unit modulo N then permutes its N summands. -/
theorem av_project [CharZero K] (hM : 0 < M) (hN : 0 < N) (hNM : N ∣ M)
    (hd : N.Coprime B) {f : ℕ → K} (hf : Periodic f (A*N)) :
    av M (fun t => f (A*B*t)) = av N (fun t => f (A*t)) := by
  let g (t : ℕ) := f (A*t)
  have hg : Periodic g N := by
    intro t
    unfold g
    rw [mul_add]
    exact hf _
  have hg' : Periodic (fun t => g (B*t)) N := by
    intro t
    simp only [mul_add]
    exact period_dvd hg (dvd_mul_left N B) _
  have inj : Set.InjOn (fun t => B*t%N) ↑(range N) := by
    intro x hx y hy hxy
    exact (Nat.ModEq.cancel_left_of_coprime hd hxy).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have im : (range N).image (fun t => B*t%N) = range N := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨t, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hN)
    · rw [card_image_of_injOn inj]
  simp_rw [mul_assoc]
  change av M (fun t => g (B*t)) = av N g
  rw [av_periods hM hN (period_dvd hg' hNM) hg', av, av]
  conv_rhs => rw [← im, sum_image inj]
  exact congrArg ((N : K)⁻¹ * ·) (sum_congr rfl fun t _ => period_mod hg (B*t))

end

theorem av_mono {f g : ℕ → ℝ} (h : ∀ t, f t ≤ g t) : av N f ≤ av N g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => h t) (by positivity)

theorem av_sq (hN : 0 < N) (f : ℕ → ℝ) :
    av N f ^ 2 ≤ av N (fun n => f n ^ 2) := by
  unfold av
  rw [mul_pow]
  have h : (N : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ (N : ℝ)⁻¹ ^ 2 * ((#(range N) : ℝ) * ∑ i ∈ range N, f i ^ 2) :=
      mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg _)
    _ = _ := by rw [card_range, sq, mul_assoc, inv_mul_cancel_left₀ h]

theorem av_four (hN : 0 < N) (f : ℕ → ℝ) :
    av N f ^ 4 ≤ av N (fun n => f n ^ 4) := by
  simp_rw [show 4 = 2 * 2 from rfl, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (av_sq hN f) 2).trans (av_sq hN _)

theorem av_norm_sq (hN : 0 < N) (f : ℕ → ℂ) :
    ‖av N f‖ ^ 2 ≤ av N (fun n => ‖f n‖ ^ 2) := by
  have h : ‖av N f‖ ≤ av N (fun n => ‖f n‖) := by
    rw [av, norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (av_sq hN _)

theorem av_re (N : ℕ) (f : ℕ → ℂ) :
    av N (fun n => (f n).re) = (av N f).re := by
  simp only [av, inv_mul_eq_div, Complex.div_natCast_re, Complex.re_sum]

theorem av_mul (N : ℕ) (f : ℕ → ℂ) (c : ℂ) :
    av N (fun n => f n * c) = av N f * c := by
  simp only [av, ← sum_mul, mul_assoc]

theorem av_star (N : ℕ) (f : ℕ → ℂ) : av N (fun n => star (f n)) = star (av N f) := by
  rw [av, av, star_mul, star_inv₀, star_natCast, star_sum, mul_comm]

theorem mul_star (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℝ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/- Average translates along the subgroup generated by A. -/

variable {f : ℕ → ℂ}

theorem dif_period (hf : Periodic f N) (a : ℕ) : Periodic (dif a f) N :=
  (hf.add_const a).mul (hf.comp star)

def sm (N A : ℕ) (f : ℕ → ℂ) (x : ℕ) := av N fun t => f (x + A*t)

theorem av_sm (hN : 0 < N) (hf : Periodic f N) (A : ℕ) :
    av N (sm N A f) = av N f := by
  unfold sm
  rw [av_comm]
  simp_rw [av_shift hf, av_const hN]

theorem sm_shift (hf : Periodic f N) (A x u : ℕ) :
    sm N A f (x+A*u) = sm N A f x := by
  have hp : Periodic (fun t => f (x+A*t)) N := by
    intro t
    simp only [mul_add, ← add_assoc]
    exact period_dvd hf (dvd_mul_left N A) _
  have h := av_shift hp u
  simp only [sm, mul_add, add_comm (A*u), add_assoc] at h ⊢
  exact h

/- For g = sm N A f the mean of g * star f equals that of g * star g,
since g is unchanged by all the shifts used to average f. -/
theorem diff_bound (hN : 0 < N) (hf : Periodic f N) (A : ℕ) :
    ‖av N f‖ ^ 2 ≤ av N (fun t => (av N (dif (A*t) f)).re) := by
  let g := sm N A f
  let F (x : ℕ) := g x * star (f x)
  have hg : Periodic g N := by
    intro x
    apply av_congr
    intro t
    rw [add_right_comm x N, hf _]
  have hF : Periodic F N := hg.mul (hf.comp star)
  have h1 (x : ℕ) : sm N A F x = (‖g x‖ ^ 2 : ℝ) := by
    change av N (fun t => g (x+A*t) * star (f (x+A*t))) = _
    have h (t : ℕ) : g (x+A*t) = g x := sm_shift hf A x t
    simp_rw [h, mul_comm (g x), av_mul, av_star]
    rw [mul_comm]
    exact mul_star (g x)
  have h2 : av N (fun t => av N (dif (A*t) f)) = av N F := by
    rw [av_comm]
    apply av_congr
    intro x
    simp only [dif, av_mul]
    rfl
  rw [av_re, h2, ← av_sm hN hF A, ← av_re]
  simp_rw [h1, Complex.ofReal_re]
  rw [← av_sm hN hf A]
  exact av_norm_sq hN g

theorem box_bound (hN : 0 < N) (hf : Periodic f N) (A B : ℕ) :
    ‖av N f‖ ^ 4 ≤ av N (fun u => av N (fun v =>
      (av N (dif (B*v) (dif (A*u) f))).re)) := by
  rw [show 4 = 2 * 2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (diff_bound hN hf A) 2).trans ?_
  refine (av_sq hN _).trans (av_mono fun u => ?_)
  refine le_trans ?_ (diff_bound hN (dif_period hf (A*u)) B)
  rw [sq_le_sq, abs_of_nonneg (norm_nonneg _)]
  exact Complex.abs_re_le_norm _

theorem dif_mean (hM : 0 < M) (hN : 0 < N) (hNM : N ∣ M) (hf : Periodic f N) :
    av N (fun h => (av M (dif h f)).re) = ‖av N f‖ ^ 2 := by
  have h1 (x : ℕ) : av N (fun h => dif h f x) = av N f * star (f x) := by
    simp only [dif, av_mul, add_comm x, av_shift hf]
  rw [av_re, av_comm]
  simp_rw [h1, mul_comm (av N f), av_mul, av_star, av_periods hM hN (period_dvd hf hNM) hf]
  rw [mul_comm, mul_star, Complex.ofReal_re]

/- Multiplicative differences commute and remove a periodic unit phase. -/

theorem dif_comm (a b : ℕ) (f : ℕ → ℂ) : dif a (dif b f) = dif b (dif a f) := by
  funext x
  simp only [dif, star_mul, star_star]
  rw [add_right_comm x a b]
  ring

theorem dif_mul (a : ℕ) (f g : ℕ → ℂ) : dif a (f * g) = dif a f * dif a g := by
  funext x
  simp only [dif, Pi.mul_apply, star_mul]
  ac_rfl

theorem dif_unit (hf : Periodic f A) (h : ∀ x, ‖f x‖ = 1) : dif A f = 1 := by
  funext x
  rw [dif, hf x, mul_star, h]
  simp

theorem dif_one (a : ℕ) : dif a (1 : ℕ → ℂ) = 1 := by
  funext x
  simp [dif]

theorem dif_arg (hf : Periodic f N) : Periodic (fun h => dif h f) N := by
  intro h
  funext x
  simp only [dif, ← add_assoc, hf _]

variable {k b : ℕ} {w : Ang}

theorem part_per (hb : 0 < b) (h : b ^ height k b ∣ N) :
    Periodic (part k w b) N := by
  apply period_dvd _ h
  intro x
  unfold part wave
  apply congrArg e
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨t, ht⟩ := Nat.pow_dvd_pow b (show i+1 ≤ height k b from mem_range.mp hi)
  unfold dig
  rw [ht, pow_succ, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos hb i),
    Nat.add_mul_mod_self_left]

theorem part_unit (k : ℕ) (w : Ang) (b x : ℕ) : ‖part k w b x‖ = 1 := by
  simp [part, wave, e, Complex.norm_exp]

theorem lowprod_eq (k : ℕ) (w : Ang) :
    lowprod k w = part k w 2 * (part k w 3 * (part k w 5 * (part k w 6 * part k w 7))) := by
  funext x
  simp [lowprod, bases]

theorem q_pow (k : ℕ) : Q k = 302400 ^ k := by
  simp only [Q, pow_mul, ← mul_pow]
  rfl

theorem rq (k : ℕ) : R k ∣ Q k := by
  rw [q_pow]
  exact pow_dvd_pow_of_dvd (by decide : 6 ∣ 302400) _

theorem p6 (k : ℕ) (w : Ang) : Periodic (part k w 6) (R k) :=
  part_per (by decide) (by rfl)

theorem pQ (k : ℕ) (w : Ang) : Periodic (lowprod k w) (Q k) := by
  rw [lowprod_eq]
  refine Periodic.mul ?_ (Periodic.mul ?_ (Periodic.mul ?_ (Periodic.mul
    (period_dvd (p6 k w) (rq k)) ?_)))
  all_goals
    apply part_per (by decide)
    norm_num only [height, q_pow, pow_mul, if_true, if_false]
    exact pow_dvd_pow_of_dvd (by decide) _

/- These are the products of the moduli for bases 3, 5, 7 and 2, 5, 7,
factored to exhibit their images modulo 6^k. -/
def U (k : ℕ) := 3^k * 1575^k
def V (k : ℕ) := 2^k * 5600^k

theorem corners (k : ℕ) (w : Ang) (u v h : ℕ) :
    dif (V k*v) (dif (U k*u) (dif h (lowprod k w))) =
      dif h (dif (U k*u) (dif (V k*v) (part k w 6))) := by
  have h2 : dif (V k*v) (part k w 2) = 1 := by
    refine dif_unit (part_per (by decide) (dvd_mul_of_dvd_left ?_ _)) (part_unit _ _ _)
    change 2^(6*k) ∣ 2^k * 5600^k
    rw [pow_mul, ← mul_pow]
    exact pow_dvd_pow_of_dvd (by decide) _
  have hu (b : ℕ) (hb : 0 < b) (hd : b ^ height k b ∣ U k) :
      dif (U k*u) (part k w b) = 1 :=
    dif_unit (part_per hb (dvd_mul_of_dvd_left hd _)) (part_unit _ _ _)
  have h3 := hu 3 (by decide) (by
    change 3^(3*k) ∣ 3^k * 1575^k
    rw [pow_mul, ← mul_pow]
    exact pow_dvd_pow_of_dvd (by decide) _)
  have h5 := hu 5 (by decide) (by
    change 5^(2*k) ∣ 3^k * 1575^k
    rw [pow_mul, ← mul_pow]
    exact pow_dvd_pow_of_dvd (by decide) _)
  have h7 := hu 7 (by decide) (by
    change 7^k ∣ 3^k * 1575^k
    rw [← mul_pow]
    exact pow_dvd_pow_of_dvd (by decide) _)
  rw [dif_comm (U k*u) h, dif_comm (V k*v) h, lowprod_eq]
  simp only [dif_mul (U k*u), dif_mul (V k*v), h3, h5, h7, one_mul, mul_one]
  rw [dif_comm (V k*v) (U k*u) (part k w 2), h2, dif_one, one_mul,
    dif_comm (V k*v) (U k*u)]

/- On base 6 the two subgroups project onto the multiples of 3^k and 2^k. -/

def square (k : ℕ) (w : Ang) (a b : ℕ) :=
  ‖av (R k) (dif a (dif b (part k w 6)))‖ ^ 2

theorem projected (k : ℕ) (w : Ang) :
    av (Q k) (fun u => av (Q k) (fun v => square k w (U k*u) (V k*v))) = doubleAvg k w := by
  have hQ : 0 < Q k := by unfold Q; positivity
  have pu : Periodic (fun a => av (Q k) (fun v => square k w a (V k*v))) (3^k * 2^k) := by
    rw [← mul_pow]
    change Periodic _ (R k)
    intro a
    refine av_congr fun v => ?_
    have e : dif (a+R k) (dif (V k*v) (part k w 6)) =
        dif a (dif (V k*v) (part k w 6)) := dif_arg (dif_period (p6 k w) _) a
    rw [square, e]
    rfl
  have pv (a : ℕ) : Periodic (square k w a) (2^k * 3^k) := by
    rw [← mul_pow]
    change Periodic _ (R k)
    intro b
    have e : dif (b+R k) (part k w 6) = dif b (part k w 6) := dif_arg (p6 k w) b
    rw [square, e]
    rfl
  have h2 : 2^k ∣ Q k := (pow_dvd_pow_of_dvd (by decide : 2 ∣ 6) k).trans (rq k)
  have h3 : 3^k ∣ Q k := (pow_dvd_pow_of_dvd (by decide : 3 ∣ 6) k).trans (rq k)
  have c2 := Nat.Coprime.pow k k (by decide : Nat.Coprime 2 1575)
  have c3 := Nat.Coprime.pow k k (by decide : Nat.Coprime 3 5600)
  refine (av_project hQ (by positivity) h2 c2 pu).trans (av_congr fun u => ?_)
  exact av_project hQ (by positivity) h3 c3 (pv (3^k*u))

theorem bound : DoubleCRT := by
  intro k w
  have hQ : 0 < Q k := by unfold Q; positivity
  have hR : 0 < R k := by unfold R; positivity
  have point (h : ℕ) := box_bound hQ (dif_period (pQ k w) h) (U k) (V k)
  refine (av_four hR (fun h => ‖corr k w h‖)).trans ((av_mono point).trans ?_)
  apply le_of_eq
  rw [av_comm]
  refine Eq.trans ?_ (projected k w)
  refine av_congr fun u => ?_
  rw [av_comm]
  refine av_congr fun v => ?_
  simp_rw [corners]
  exact dif_mean hQ hR (rq k) (dif_period (dif_period (p6 k w) _) _)

end
end DM.DBox

/- 7. Contraction from two strings and a common carry -/

namespace DM.DSingle
open Finset Filter
noncomputable section

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, show 2 * (Real.pi : ℂ) * x = ↑(2 * Real.pi * x) by push_cast; rfl,
    Complex.norm_exp_ofReal_mul_I]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

lemma e_sub (x y : ℝ) : e (x - y) = e x * star (e y) := by
  rw [sub_eq_add_neg, e_add]
  simp [e, ← Complex.exp_conj, map_ofNat]

lemma pair_gain (x : ℝ) : ‖1 + e x‖ ≤ 2 - 4 * nd x ^ 2 := by
  have hp := Real.pi_pos
  have h : |2 * Real.pi * (x - (round x : ℝ))| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [mul_le_mul_of_nonneg_left (abs_sub_round x) hp.le]
  have hc : (e x).re ≤ 1 - 8 * nd x ^ 2 := by
    rw [e, show 2 * (Real.pi : ℂ) * x = ↑(2 * Real.pi * x) by push_cast; rfl,
      Complex.exp_ofReal_mul_I_re, ← Real.cos_sub_int_mul_two_pi _ (round x),
      show 2 * Real.pi * x - (round x : ℝ) * (2 * Real.pi) =
        2 * Real.pi * (x - (round x : ℝ)) by ring]
    refine (Real.cos_le_one_sub_mul_cos_sq h).trans_eq ?_
    rw [nd, sq_abs]
    field_simp
    ring
  have hs : ‖1 + e x‖ ^ 2 = 1 + 1 + 2 * (e x).re := by
    rw [Complex.sq_norm, Complex.normSq_add]
    simp [Complex.normSq_eq_norm_sq, norm_e]
  linarith [sq_nonneg (2 - ‖1 + e x‖)]

lemma norm_cav {N : ℕ} (f : ℕ → ℂ) :
    ‖cav N f‖ = (N : ℝ)⁻¹ * ‖∑ i ∈ range N, f i‖ := by
  rw [cav, norm_mul, norm_inv, Complex.norm_natCast]

lemma norm_cav_le {N : ℕ} {f : ℕ → ℂ} {M : ℝ} (hN : 0 < N)
    (hf : ∀ i < N, ‖f i‖ ≤ M) : ‖cav N f‖ ≤ M := by
  rw [norm_cav]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le (n := fun _ => M)
    (range N) (fun i hi => hf i (mem_range.mp hi))) (by positivity : 0 ≤ (N : ℝ)⁻¹)).trans_eq ?_
  simp [nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity : (N : ℝ) ≠ 0)]

lemma norm_cav_pair {N : ℕ} {f : ℕ → ℂ} {M x : ℝ} {u v : ℕ}
    (hf : ∀ i < N, ‖f i‖ ≤ M) (hu : u < N) (hv : v < N) (hne : v ≠ u)
    (he : f v = e x * f u) :
    ‖cav N f‖ ≤ M - 4 * nd x ^ 2 / (N : ℝ) * M := by
  have h2 : 2 ≤ N := by omega
  have hu' := mem_range.mpr hu
  have hv' := mem_erase.mpr ⟨hne, mem_range.mpr hv⟩
  have hp : ‖f v + f u‖ ≤ (2 - 4 * nd x ^ 2) * M := by
    rw [he, add_comm, ← one_add_mul, norm_mul]
    exact mul_le_mul (pair_gain x) (hf u hu) (norm_nonneg _) ((norm_nonneg _).trans (pair_gain x))
  have hr : ‖∑ i ∈ ((range N).erase u).erase v, f i‖ ≤ ((N : ℝ) - 2) * M := by
    refine (norm_sum_le_of_le (n := fun _ => M) _ (fun i hi =>
      hf i (mem_range.mp (mem_of_mem_erase (mem_of_mem_erase hi))))).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hv', card_erase_of_mem hu', card_range,
      Nat.sub_sub, Nat.cast_sub h2]
    norm_num
  rw [norm_cav, ← sum_erase_add _ _ hu', ← sum_erase_add _ _ hv', add_assoc]
  have hN : 0 < (N : ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hr hp))
    (inv_nonneg.mpr hN.le)).trans_eq ?_
  field_simp
  ring

lemma sum_rect {A : Type*} [AddCommMonoid A] (N Q : ℕ) (f : ℕ → A) :
    ∑ i ∈ range (N * Q), f i = ∑ t ∈ range Q, ∑ r ∈ range N, f (r + N * t) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    simp [Nat.add_comm]

lemma cav_rect (N Q : ℕ) (f : ℕ → ℂ) :
    cav (N * Q) f = cav N fun r => cav Q fun t => f (r + N * t) := by
  simp only [cav, sum_rect N Q, Nat.cast_mul, mul_inv, ← mul_sum]
  rw [sum_comm]
  ring

lemma rav_rect (N Q : ℕ) (f : ℕ → ℝ) :
    rav (N * Q) f = rav Q fun t => rav N fun r => f (r + N * t) := by
  simp only [rav, sum_rect N Q, Nat.cast_mul, mul_inv, ← mul_sum]
  ring

end
end DM.DSingle

/- 8. Cancellation for the single-shift averages -/

namespace DM.DSingle
open Finset Filter
noncomputable section

/- The phase starting at digit a, and its single-shift average. -/
def S (b : ℕ) (w : Ang) (a l n : ℕ) : ℝ :=
  ∑ j ∈ range l, w (ix b (a + j)) * (dig b j n : ℝ)

def F (b : ℕ) (w : Ang) (a l d z : ℕ) : ℂ :=
  e (S b w a l (z + d) - S b w a l z)

def H (b : ℕ) (w : Ang) (a l d : ℕ) : ℂ :=
  cav (b ^ l) (F b w a l d)

/- The incoming carry is either zero or one. Take the larger of the two norms. -/
def M (b : ℕ) (w : Ang) (a l d : ℕ) : ℝ :=
  max ‖H b w a l d‖ ‖H b w a l (d + 1)‖

variable {b : ℕ} {w : Ang} {a l s c r t d i : ℕ}

lemma S_block (b : ℕ) (w : Ang) (a s l n : ℕ) :
    S b w a (s + l) n = S b w a s n + S b w (a + s) l (n / b ^ s) := by
  simp only [S, sum_range_add, dig, Nat.add_assoc, Nat.div_div_eq_div_mul, pow_add]

lemma S_shift (b : ℕ) (w : Ang) (a s n t : ℕ) :
    S b w a s (n + b ^ s * t) = S b w a s n := by
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨k, hk⟩ : b ^ j * b ∣ b ^ s := by
    rw [← pow_succ]
    exact pow_dvd_pow b (mem_range.mp hj)
  rw [dig, dig, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self n, hk,
    Nat.mul_assoc (b ^ j * b), Nat.add_mul_mod_self_left]

lemma S_low (w : Ang) (a l : ℕ) (hd : d < b) :
    S b w a (l + 1) d = w (ix b a) * (d : ℝ) := by
  rw [Nat.add_comm l, S_block, pow_one, Nat.div_eq_of_lt hd]
  simp [S, dig, Nat.mod_eq_of_lt hd]

lemma S_digit (w : Ang) (a : ℕ) (hs : s < l) (hc : c < b ^ s) (hd : d < b) :
    S b w a l (c + b ^ s * d) = S b w a l c + w (ix b (a + s)) * (d : ℝ) := by
  obtain ⟨j, rfl⟩ : ∃ j, l = s + (j + 1) := ⟨l - s - 1, by omega⟩
  rw [S_block, S_shift, Nat.add_mul_div_left _ _ (by omega : 0 < b ^ s),
    Nat.div_eq_of_lt hc, Nat.zero_add, S_low w _ _ hd, S_block, Nat.div_eq_of_lt hc]
  simp [S, dig]

lemma F_block (w : Ang) (a l d z : ℕ) (hr : r < b ^ s) :
    F b w a (s + l) d (r + b ^ s * z) =
      F b w a s d r * F b w (a + s) l ((r + d) / b ^ s) z := by
  have hp : 0 < b ^ s := by omega
  rw [F, F, F, show r + b ^ s * z + d = r + d + b ^ s * z by omega, S_block,
    S_block, S_shift, S_shift, Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hr, Nat.zero_add, Nat.add_comm ((r + d) / b ^ s), ← e_add]
  congr 1
  ring

lemma inner (w : Ang) (a l d : ℕ) (hr : r < b ^ s) :
    (cav (b ^ l) fun z => F b w a (s + l) d (r + b ^ s * z)) =
      F b w a s d r * H b w (a + s) l ((r + d) / b ^ s) := by
  simp only [F_block _ _ _ _ _ hr, H, cav, ← mul_sum]
  ring

lemma H_step (w : Ang) (a s l d t : ℕ) (hb : 1 < b) :
    H b w a (s + l) (d + b ^ s * t) = cav (b ^ s) fun z =>
      F b w a s d z * H b w (a + s) l (t + (z + d) / b ^ s) := by
  rw [H, pow_add, cav_rect]
  refine congrArg (fun x => (↑(b ^ s) : ℂ)⁻¹ * x) (sum_congr rfl fun z hz => ?_)
  dsimp only
  rw [inner w a l _ (mem_range.mp hz), ← Nat.add_assoc, Nat.add_mul_div_left _ _ (by positivity),
      Nat.add_comm _ t, F, F, ← Nat.add_assoc, S_shift]

lemma M_bound (w : Ang) (a l d : ℕ) (hb : 1 < b) :
    M b w a l d ≤ 1 := by
  have h (t : ℕ) : ‖H b w a l t‖ ≤ 1 :=
    norm_cav_le (by positivity : 0 < b ^ l) fun _ _ => (norm_e _).le
  exact max_le (h d) (h (d + 1))

lemma M_nn (b : ℕ) (w : Ang) (a l d : ℕ) : 0 ≤ M b w a l d :=
  (norm_nonneg _).trans (le_max_left _ _)

lemma carry (w : Ang) (a l d : ℕ) (hc : c ≤ 1) :
    ‖H b w a l (d + c)‖ ≤ M b w a l d := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

/- Two strings giving the same outgoing carry and a prescribed phase difference. -/
lemma F_pair (w : Ang) (a : ℕ) (hb : 1 < b) (hs : 0 < s) (hl : s + 1 < 8)
    (hc : c ≤ 1) :
    F b w a 8 (b ^ s + c) (b ^ s * (b - 1)) =
      e (w (ix b (a + s + 1)) - (b : ℝ) * w (ix b (a + s))) *
        F b w a 8 (b ^ s + c) 0 := by
  have h : c < b ^ s := lt_of_le_of_lt hc (one_lt_pow₀ hb hs.ne')
  have h' : c < b ^ (s + 1) := lt_of_le_of_lt hc (one_lt_pow₀ hb (by omega))
  have h1 := S_digit w a (by omega : s < 8) h hb
  have h2 := S_digit w a (by omega : s < 8) (by positivity : 0 < b ^ s)
    (by omega : b - 1 < b)
  have h3 := S_digit w a hl h' hb
  rw [mul_one] at h1 h3
  rw [zero_add] at h2
  have he : b ^ s * (b - 1) + (b ^ s + c) = c + b ^ (s + 1) := by
    rw [← Nat.add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hb.le,
      pow_succ, add_comm]
  rw [F, F, he, Nat.zero_add, Nat.add_comm (b ^ s) c, h3, h2, h1, ← e_add,
    Nat.cast_sub hb.le, Nat.add_assoc a s 1]
  push_cast
  congr 1
  ring

/- Positions 1 through 6 in each eight-digit block cover every binary weight. -/
lemma choose_s (b a i : ℕ) (hi : i < 6) :
    ∃ s : ℕ, 0 < s ∧ s + 1 < 8 ∧ ix b (a + s) = ix b i ∧
      ix b (a + s + 1) = ix b (i + 1) := by
  refine ⟨(i + 11 - a % 6) % 6 + 1, by omega, by omega, ?_, ?_⟩
  all_goals
    by_cases hb : b = 2
    · simp [ix, hb, Fin.ext_iff]
      omega
    · simp [ix, hb]

lemma step_carry (w : Ang) (a l t : ℕ) (hb : 1 < b) (hs : 0 < s)
    (hl : s + 1 < 8) (hr : r < b ^ 8) (hc : c ≤ 1) :
    ‖H b w a (8 + l) (r + b ^ 8 * t + c)‖ ≤ M b w (a + 8) l t -
      if r = b ^ s then 4 * defct w b (a + s) ^ 2 / (↑(b ^ 8) : ℝ) * M b w (a + 8) l t
      else 0 := by
  rw [show r + b ^ 8 * t + c = r + c + b ^ 8 * t by omega, H_step _ _ _ _ _ _ hb]
  let f := fun z => F b w a 8 (r + c) z * H b w (a + 8) l (t + (z + (r + c)) / b ^ 8)
  have hf (z : ℕ) (hz : z < b ^ 8) : ‖f z‖ ≤ M b w (a + 8) l t := by
    dsimp only [f]
    rw [norm_mul, F, norm_e, one_mul]
    apply carry
    have : (z + (r + c)) / b ^ 8 < 2 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    omega
  by_cases he : r = b ^ s
  · subst r
    rw [if_pos rfl, defct]
    have hp : 0 < b ^ s * (b - 1) := Nat.mul_pos (by positivity) (by omega)
    have hn : b ^ s * (b - 1) + (b ^ s + c) < b ^ 8 := by
      rw [← Nat.add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hb.le,
        ← pow_succ]
      have hu : 1 < b ^ (s + 1) := one_lt_pow₀ hb (by omega)
      have hv : b ^ (s + 1) * b ≤ b ^ 8 := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by omega) hl
      nlinarith
    refine norm_cav_pair hf (u := 0) (v := b ^ s * (b - 1)) (by omega) (by omega)
      hp.ne' ?_
    rw [Nat.div_eq_of_lt hn, Nat.div_eq_of_lt (by omega : 0 + (b ^ s + c) < b ^ 8),
      F_pair _ _ hb hs hl hc, mul_assoc]
  · rw [if_neg he, sub_zero]
    exact norm_cav_le (by positivity) hf

lemma rav_mono {N : ℕ} {f g : ℕ → ℝ} (h : ∀ i < N, f i ≤ g i) :
    rav N f ≤ rav N g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => h i (mem_range.mp hi)) (by positivity)

lemma rav_le {N : ℕ} {f : ℕ → ℝ} {B : ℝ} (hN : 0 < N) (h : ∀ i < N, f i ≤ B) :
    rav N f ≤ B := by
  refine (rav_mono (g := fun _ => B) h).trans_eq ?_
  simp [rav, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity : (N : ℝ) ≠ 0)]

lemma rav_mul_le {N : ℕ} {f g : ℕ → ℝ} {B C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i < N, f i ≤ C * g i) (hg : rav N g ≤ B) :
    rav N f ≤ C * B := by
  refine (rav_mono (g := fun i => C * g i) hf).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hg hC)
  simp only [rav, ← mul_sum]
  ring

lemma rav_loss {N D : ℕ} {B : ℝ} (x : ℝ) (hB : 0 ≤ B) (hD : D < N) :
    rav N (fun r => B - if r = D then 4 * x ^ 2 / (N : ℝ) * B else 0) ≤
      Real.exp (-(4 * x ^ 2 / (N : ℝ) ^ 2)) * B := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hB)
  rw [rav, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    sum_ite_eq' _ _ (fun _ => 4 * x ^ 2 / (N : ℝ) * B), if_pos (mem_range.mpr hD)]
  field_simp
  ring

lemma block (w : Ang) (a l t : ℕ) (hb : 1 < b) (hi : i < 6) :
    rav (b ^ 8) (fun r => M b w a (8 + l) (r + b ^ 8 * t)) ≤
      Real.exp (-(4 * defct w b i ^ 2 / (↑(b ^ 8) : ℝ) ^ 2)) * M b w (a + 8) l t := by
  obtain ⟨s, hs, hl, h1, h2⟩ := choose_s b a i hi
  have hD : b ^ s < b ^ 8 := pow_lt_pow_right₀ hb (by omega)
  refine le_trans ?_ (rav_loss (defct w b i) (M_nn b w (a + 8) l t) hD)
  apply rav_mono
  intro r hr
  have hd : defct w b i = defct w b (a + s) := by rw [defct, defct, h1, h2]
  rw [hd]
  have hz := step_carry w a l t hb hs hl hr (Nat.zero_le 1)
  rw [Nat.add_zero] at hz
  exact max_le hz (step_carry w a l t hb hs hl hr (le_refl 1))

/- Average over j complete blocks of shift digits with any fixed higher shift t. -/
lemma iterate (w : Ang) (a l t j : ℕ) (hb : 1 < b) (hi : i < 6) :
    rav (b ^ (8 * j)) (fun d => M b w a (8 * j + l) (d + b ^ (8 * j) * t)) ≤
      Real.exp (-(4 * defct w b i ^ 2 / (↑(b ^ 8) : ℝ) ^ 2)) ^ j := by
  induction j generalizing a t with
  | zero =>
    rw [pow_zero]
    exact rav_le (by positivity) fun _ _ => M_bound _ _ _ _ hb
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm _ 8, pow_add, Nat.add_assoc, rav_rect, pow_succ' (Real.exp _)]
    refine rav_mul_le (Real.exp_pos _).le ?_ (ih (a + 8) t)
    intro u _
    simpa only [Nat.add_assoc, Nat.mul_assoc, Nat.mul_add] using
      block w a (8 * j + l) (u + b ^ (8 * j) * t) hb hi

/- Cover the actual shift range by complete blocks, with loss at most two. -/
lemma rav_cover {N P : ℕ} {f : ℕ → ℝ} {B : ℝ}
    (hN : 0 < N) (hP : N ≤ P) (hf : ∀ h, 0 ≤ f h) (hB : 0 ≤ B)
    (ht : ∀ t, rav N (fun r => f (r + N * t)) ≤ B) : rav P f ≤ 2 * B := by
  let Q := P / N + 1
  have hQ : 0 < Q := Nat.succ_pos _
  have h1 : P ≤ N * Q := by
    dsimp [Q]
    rw [Nat.mul_add, Nat.mul_one]
    exact (Nat.div_add_mod P N).symm.le.trans (Nat.add_le_add_left (Nat.mod_lt P hN).le _)
  have h2 : N * Q ≤ P * 2 := by
    dsimp [Q]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_two]
    exact Nat.add_le_add (Nat.mul_div_le _ _) hP
  have h : rav (N * Q) f ≤ B := by
    rw [rav_rect]
    exact rav_le hQ fun t _ => ht t
  have hp : 0 < P := hN.trans_le hP
  rw [rav, inv_mul_le_iff₀ (by positivity)] at h ⊢
  refine (sum_le_sum_of_subset_of_nonneg (range_mono h1) fun i _ _ => hf i).trans (h.trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hB

def A (k : ℕ) (w : Ang) (b h : ℕ) : ℝ :=
  rav (b ^ cut k b) fun r =>
    ‖cav (b ^ (height k b - cut k b)) fun z =>
      dif h (part k w b) (r + b ^ cut k b * z)‖

lemma low (k : ℕ) (w : Ang) (d : ℕ) (hb : 1 < b) (ha : cut k b ≤ height k b)
    (hu : r < b ^ cut k b) :
    A k w b (r + b ^ cut k b * d) ≤ M b w (cut k b) (height k b - cut k b) d := by
  have he (h : ℕ) : dif h (part k w b) = F b w 0 (cut k b + (height k b - cut k b)) h := by
    rw [Nat.add_sub_of_le ha]
    funext z
    simp [dif, part, wave, F, S, e_sub]
  apply rav_le (by positivity)
  intro u hu'
  rw [he, inner _ _ _ _ hu', norm_mul, F, norm_e, one_mul,
    Nat.zero_add, ← Nat.add_assoc, Nat.add_mul_div_left _ _ (by positivity), Nat.add_comm _ d]
  apply carry
  have : (u + r) / b ^ cut k b < 2 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  omega

lemma avg (k j : ℕ) (w : Ang) (hb : 1 < b) (hi : i < 6)
    (hl : cut k b + 8 * j ≤ height k b) (hR : b ^ cut k b * b ^ (8 * j) ≤ R k) :
    singleAvg k w b ≤ 2 * Real.exp (-(4 * defct w b i ^ 2 / (↑(b ^ 8) : ℝ) ^ 2)) ^ j := by
  change rav (R k) (A k w b) ≤ _
  refine rav_cover (by positivity) hR (fun h => ?_) (by positivity) ?_
  · unfold A rav
    positivity
  intro t
  rw [rav_rect]
  have h := iterate w (cut k b) (height k b - cut k b - 8 * j) t j hb hi
  rw [Nat.add_sub_of_le (by omega : 8 * j ≤ height k b - cut k b)] at h
  refine le_trans (rav_mono fun d _ => ?_) h
  apply rav_le (by positivity)
  intro u hu
  simpa only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using
    low k w (d + b ^ (8 * j) * t) hb (by omega) hu

lemma sizes (k : ℕ) (hb : b ∈ bases) :
    1 < b ∧ b ≤ 7 ∧ cut k b + 8 * (k / 24) ≤ height k b ∧
      b ^ cut k b * b ^ (8 * (k / 24)) ≤ R k := by
  simp [bases] at hb
  have ht : b ^ (8 * (k / 24)) ≤ 2 ^ k := by
    refine (Nat.pow_le_pow_left (by omega : b ≤ 2 ^ 3) _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : b ^ cut k b ≤ 3 ^ k := by
    unfold cut
    split
    · exact Nat.pow_le_pow_left (by omega) _
    · rw [pow_zero]
      exact Nat.succ_le_of_lt (by positivity)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · unfold cut height
    split_ifs <;> omega
  · rw [R, show (6 : ℕ) = 3 * 2 by decide, mul_pow]
    exact Nat.mul_le_mul h1 ht

lemma rate {j k : ℕ} {N B : ℝ} (hN : 0 < N) (hb : N ≤ B) (hk : k ≤ 48 * j) (x : ℝ) :
    Real.exp (-(4 * x ^ 2 / N ^ 2)) ^ j ≤
      Real.exp (-(1 / (12 * B ^ 2) * (k : ℝ) * x ^ 2)) := by
  have hp := hN.trans_le hb
  rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
  calc
    _ ≤ 1 / (12 * B ^ 2) * (48 * (j : ℝ)) * x ^ 2 := by gcongr; exact_mod_cast hk
    _ = (j : ℝ) * (4 * x ^ 2 / B ^ 2) := by ring
    _ ≤ _ := by gcongr

theorem decay : SingleDecay := by
  refine ⟨2, 1 / (12 * (7 ^ 8 : ℝ) ^ 2), by norm_num, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 48] with k hk w b hb _ i hi
  obtain ⟨hb', h7, hl, hR⟩ := sizes k hb
  refine (avg k _ w hb' hi hl hR).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply rate (by positivity) _ (by omega)
  exact_mod_cast Nat.pow_le_pow_left h7 8

end
end DM.DSingle

/- 9. Two shifts with constrained residues in base six -/

namespace DM.DDouble
open Finset Filter
open DSingle (norm_e e_add e_sub norm_cav_pair norm_cav_le cav_rect rav_rect)
noncomputable section

-- Split a base-six digit sum at the first three digits.
def ds (k n : ℕ) : ℕ := ∑ i ∈ range k, dig 6 i n

lemma ds_three (n : ℕ) : ds 3 n = n % 6 + n / 6 % 6 + n / 36 % 6 := by
  norm_num [ds, sum_range_succ, dig]

lemma ds_split (k x z : ℕ) : ds (k + 3) (x + 216 * z) =
    ds 3 x + ds k (x / 216 + z) := by
  rw [ds, add_comm k, sum_range_add]
  congr 1
  · change ds 3 _ = ds 3 _
    rw [ds_three, ds_three]
    have h6 : (x + 216 * z) / 6 = x / 6 + 36 * z := by omega
    have h36 : (x + 216 * z) / 36 = x / 36 + 6 * z := by omega
    rw [h6, h36]
    rw [show 216 * z = 6 * (36 * z) by ring, show 36 * z = 6 * (6 * z) by ring]
    simp only [Nat.add_mul_mod_self_left]
  · refine sum_congr rfl fun i _ => ?_
    rw [dig, dig, pow_add, ← Nat.div_div_eq_div_mul]
    change (x + 216 * z) / 216 / 6 ^ i % 6 = _
    rw [Nat.add_mul_div_left _ _ (by decide)]

-- The three carries into the shifted arguments are a, b, c.
def box (t : ℝ) (k u v a b c z : ℕ) : ℂ :=
  e (t * ((ds k (z + u + v + c) : ℝ) - ds k (z + u + a) - ds k (z + v + b) + ds k z))

lemma box_eq (k u v : ℕ) (w : Ang) :
    dif u (dif v (part k w 6)) = box (w 8) k u v 0 0 0 := by
  have hw (n : ℕ) : part k w 6 n = e (w 8 * ds k n) := by
    simp [part, wave, ds, height, ix, mul_sum]
  funext z
  simp only [dif, hw, ← e_sub, box, Nat.add_zero]
  congr 1
  ring

-- In each shift the allowed middle digit starts at 1, the other two at 0.
def pat (p u : ℕ) : Prop :=
  u % 6 < p ∧ 1 ≤ u / 6 % 6 ∧ u / 6 % 6 ≤ p ∧ u / 36 < p

lemma pat_repr {p n : ℕ} (h : pat p n) :
    ∃ x y z : ℕ, n = x + 6 * (y + 6 * z) ∧ x < p ∧ 1 ≤ y ∧ y ≤ p ∧ z < p := by
  refine ⟨n % 6, n / 6 % 6, n / 36, ?_, h⟩
  rw [show 36 = 6 * 6 by decide, ← Nat.div_div_eq_div_mul, Nat.mod_add_div, Nat.mod_add_div]

lemma ds_of_digits (x y z : ℕ) (hx : x < 6) (hy : y < 6) (hz : z < 6)
    {n : ℕ} (h : n = x + 6 * (y + 6 * z)) : ds 3 n = x + y + z := by
  rw [ds_three, h, show 36 = 6 * 6 by decide, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide : 0 < 6),
    Nat.div_eq_of_lt hx, zero_add, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by decide : 0 < 6), Nat.div_eq_of_lt hy, zero_add,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz]

-- With middle digit 6 - (y + Y) only the joint shift carries from the middle
-- to the top digit. Each of the three shifted strings still fits in the block.
lemma good_digits {u v a b c : ℕ} (hu : pat 3 u) (hv : pat 2 v)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 2) :
    ∃ s : ℕ, s < 216 ∧ s ≠ 0 ∧ s + u + a < 216 ∧ s + v + b < 216 ∧
      s + u + v + c < 216 ∧
      ds 3 (s + u + v + c) + ds 3 s + ds 3 (u + a) + ds 3 (v + b) + 5 =
      ds 3 (u + v + c) + ds 3 0 + ds 3 (s + u + a) + ds 3 (s + v + b) := by
  obtain ⟨x, y, z, rfl, hx, hy, hy', hz⟩ := pat_repr hu
  obtain ⟨X, Y, Z, rfl, hX, hY, hY', hZ⟩ := pat_repr hv
  let d := 6 - (y + Y)
  have hd : d + y + Y = 6 := by omega
  refine ⟨6 * d, by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [ds_of_digits (x + X + c) 0 (z + Z + 1),
      ds_of_digits 0 d 0,
      ds_of_digits (x + a) y z,
      ds_of_digits (X + b) Y Z,
      ds_of_digits (x + X + c) (y + Y) (z + Z),
      ds_of_digits 0 0 0,
      ds_of_digits (x + a) (d + y) z,
      ds_of_digits (X + b) (d + Y) Z] <;> omega

-- Average over the higher digits after fixing the bottom three digits r.
def chunk (t : ℝ) (k u v a b c r : ℕ) : ℂ :=
  cav (6 ^ k) fun z => box t (k + 3) u v a b c (r + 216 * z)

lemma chunk_eq {t : ℝ} {k u v a b c r : ℕ} (hr : r < 216) :
    chunk t k u v a b c r =
      box t 3 (u % 216) (v % 216) a b c r *
      cav (6 ^ k) (box t k (u / 216) (v / 216) ((r + u % 216 + a) / 216)
        ((r + v % 216 + b) / 216) ((r + u % 216 + v % 216 + c) / 216)) := by
  rw [chunk, cav, cav, mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [box, box, box, ← e_add,
    show r + 216 * z + u + v + c =
      (r + u % 216 + v % 216 + c) + 216 * (z + u / 216 + v / 216) by omega,
    show r + 216 * z + u + a = (r + u % 216 + a) + 216 * (z + u / 216) by omega,
    show r + 216 * z + v + b = (r + v % 216 + b) + 216 * (z + v / 216) by omega,
    ds_split, ds_split, ds_split, ds_split, Nat.div_eq_of_lt hr, zero_add,
    Nat.add_comm ((r + u % 216 + a) / 216), Nat.add_comm ((r + v % 216 + b) / 216),
    Nat.add_comm ((r + u % 216 + v % 216 + c) / 216)]
  congr 1
  push_cast
  ring

lemma chunk_pair (t : ℝ) (k : ℕ) {u v a b c : ℕ}
    (hu : pat 3 (u % 216)) (hv : pat 2 (v % 216))
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 2) :
    ∃ s : ℕ, s < 216 ∧ s ≠ 0 ∧
      chunk t k u v a b c s = e (t - 6 * t) * chunk t k u v a b c 0 := by
  obtain ⟨s, hs, hp, h1, h2, h3, hd⟩ := good_digits hu hv ha hb hc
  refine ⟨s, hs, hp, ?_⟩
  rw [chunk_eq hs, chunk_eq (by decide : 0 < 216),
    Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.div_eq_of_lt h3]
  simp only [zero_add]
  rw [Nat.div_eq_of_lt (by omega : u % 216 + a < 216),
    Nat.div_eq_of_lt (by omega : v % 216 + b < 216),
    Nat.div_eq_of_lt (by omega : u % 216 + v % 216 + c < 216), ← mul_assoc]
  congr 1
  rw [box, box, ← e_add]
  simp only [zero_add]
  congr 1
  replace hd := congrArg (fun n : ℕ => (n : ℝ)) hd
  push_cast at hd
  linear_combination t * hd

open scoped Classical in
def gain (t : ℝ) (u v : ℕ) : ℝ :=
  if pat 3 u ∧ pat 2 v then 1 - 4 * nd (t - 6 * t) ^ 2 / 216 else 1

-- Product of contraction factors over the first j blocks.
def bound (t : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | j + 1, u, v => gain t (u % 216) (v % 216) * bound t j (u / 216) (v / 216)

lemma box_le_one {t : ℝ} {k u v a b c : ℕ} :
    ‖cav (6 ^ k) (box t k u v a b c)‖ ≤ 1 :=
  norm_cav_le (by positivity) fun _ _ => (norm_e _).le

lemma box_bound {t : ℝ} {j k u v a b c : ℕ} (hk : 3 * j ≤ k)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 2) :
    ‖cav (6 ^ k) (box t k u v a b c)‖ ≤ bound t j u v := by
  induction j generalizing k u v a b c with
  | zero => exact box_le_one
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 3 := ⟨k - 3, by omega⟩
    rw [pow_add, Nat.mul_comm (6 ^ k), cav_rect, bound, gain]
    have h (r : ℕ) (hr : r < 216) :
        ‖chunk t k u v a b c r‖ ≤ bound t j (u / 216) (v / 216) := by
      rw [chunk_eq hr, norm_mul, box, norm_e, one_mul]
      apply ih <;> omega
    split
    · next hg =>
      obtain ⟨s, hs, hp, he⟩ := chunk_pair t k hg.1 hg.2 ha hb hc
      refine (norm_cav_pair h (by decide) hs hp he).trans_eq ?_
      push_cast
      ring
    · rw [one_mul]
      exact norm_cav_le (by decide) h

-- Adding a multiple of A with step coprime to B visits every lift modulo A * B.
lemma lift_residue {A B L : ℕ} (hA : 0 < A) (hB : 0 < B) (hL : B.Coprime L)
    (x : ℕ) (j : Fin B) :
    ∃ i < B, (x + A * L * i) % (A * B) = x % A + A * j.val := by
  let f : Fin B → Fin B := fun i => ⟨(x / A + L * i.val) % B, Nat.mod_lt _ hB⟩
  have hinj : Function.Injective f := by
    intro i i' he
    have h : x / A + L * i.val ≡ x / A + L * i'.val [MOD B] := congrArg Fin.val he
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hL (h.add_left_cancel' _)).eq_of_lt_of_lt
      i.isLt i'.isLt)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj j
  refine ⟨i, i.isLt, ?_⟩
  rw [← Nat.mod_add_div ((x + A * L * i.val) % (A * B)) A, Nat.mod_mul_right_mod,
    Nat.mod_mul_right_div_self, mul_assoc A, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ hA, show (x / A + L * i.val) % B = j.val from congrArg Fin.val hi]

lemma choose_pat {p b : ℕ} (hp : 0 < p) (hb : 0 < b) (hcop : b.Coprime p)
    (hpb : p ^ 3 * b = 216)
    (hpat : ∀ x : Fin (p ^ 3), ∃ j : Fin b, pat p (x.val + p ^ 3 * j.val))
    (k x : ℕ) : ∃ i < b, pat p ((x + p ^ (k + 3) * i) % 216) := by
  have h : 0 < p ^ 3 := by positivity
  obtain ⟨j, hj⟩ := hpat ⟨x % (p ^ 3), Nat.mod_lt _ h⟩
  obtain ⟨i, hi, he⟩ := lift_residue h hb (hcop.pow_right k) x j
  refine ⟨i, hi, ?_⟩
  rw [← hpb, add_comm k, pow_add, he]
  exact hj

-- There are 27 and 8 possible residue classes to check, respectively.
lemma choose_u (k x : ℕ) : ∃ i < 8, pat 3 ((x + 3 ^ (k + 3) * i) % 216) :=
  choose_pat (by decide) (by decide) (by decide) (by decide) (by unfold pat; decide) k x

lemma choose_v (k y : ℕ) : ∃ j < 27, pat 2 ((y + 2 ^ (k + 3) * j) % 216) :=
  choose_pat (by decide) (by decide) (by decide) (by decide) (by unfold pat; decide) k y

lemma rav_mono {n : ℕ} {f g : ℕ → ℝ} (h : ∀ i < n, f i ≤ g i) : rav n f ≤ rav n g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => h i (mem_range.mp hi)) (by positivity)

lemma rav_const {n : ℕ} (hn : 0 < n) (x : ℝ) : rav n (fun _ => x) = x := by
  simp [rav, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity : (n : ℝ) ≠ 0)]

lemma rav_drop {n i : ℕ} {f : ℕ → ℝ} {d : ℝ} (hi : i < n)
    (h : ∀ j < n, f j ≤ 1) (hd : f i ≤ 1 - d) :
    rav n f ≤ 1 - d / n := by
  have hn : 0 < n := by omega
  have hi' := mem_range.mpr hi
  have hs : ∑ j ∈ (range n).erase i, f j ≤ (n : ℝ) - 1 := by
    refine (sum_le_sum fun j hj => h j (mem_range.mp (mem_of_mem_erase hj))).trans_eq ?_
    rw [sum_const, card_erase_of_mem hi', card_range, nsmul_eq_mul, Nat.cast_sub hn]
    simp
  rw [rav, ← add_sum_erase _ _ hi']
  apply (inv_mul_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr
  refine (add_le_add hd hs).trans_eq ?_
  field_simp
  ring

lemma rav_comm (m n : ℕ) (f : ℕ → ℕ → ℝ) :
    rav m (fun i => rav n (fun j => f i j)) = rav n (fun j => rav m (fun i => f i j)) := by
  simp only [rav, ← mul_sum]
  rw [sum_comm]
  ring

lemma rav_split (a m : ℕ) (f : ℕ → ℝ) :
    rav (a * m) f = rav a (fun i => rav m (fun u => f (i + a * u))) := by
  rw [rav_rect, rav_comm]

lemma rav_split₂ (a b m n : ℕ) (f : ℕ → ℕ → ℝ) :
    rav (a * m) (fun u => rav (b * n) (fun v => f u v)) =
      rav a (fun i => rav b (fun j => rav m (fun u => rav n (fun v =>
        f (i + a * u) (j + b * v))))) := by
  rw [rav_split]
  simp only [rav_split b n]
  congr 1
  funext i
  rw [rav_comm]

lemma rav_mul (n : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    rav n (fun i => x * f i) = x * rav n f := by
  rw [rav, rav, ← mul_sum, mul_left_comm]

lemma gain_le (t : ℝ) (u v : ℕ) : gain t u v ≤ 1 := by
  unfold gain
  split
  · exact sub_le_self _ (by positivity)
  · exact le_rfl

lemma gain_nonneg (t : ℝ) (u v : ℕ) : 0 ≤ gain t u v := by
  unfold gain
  split
  · linarith [(norm_nonneg _).trans (DSingle.pair_gain (t - 6 * t))]
  · exact zero_le_one

def factor (t : ℝ) := 1 - 4 * nd (t - 6 * t) ^ 2 / 216 / 27 / 8

-- At least one of the 8 × 27 low index pairs supplies the contraction.
lemma mean_gain (t : ℝ) (k x y : ℕ) :
    rav 8 (fun i => rav 27 (fun j =>
      gain t ((x + 3 ^ (k + 3) * i) % 216) ((y + 2 ^ (k + 3) * j) % 216))) ≤ factor t := by
  obtain ⟨i, hi, hu⟩ := choose_u k x
  obtain ⟨j, hj, hv⟩ := choose_v k y
  unfold factor
  apply rav_drop hi
  · intro r _
    exact (rav_mono fun _ _ => gain_le _ _ _).trans_eq (rav_const (by decide) _)
  apply rav_drop hj (fun _ _ => gain_le _ _ _)
  rw [gain, if_pos ⟨hu, hv⟩]

lemma factor_nonneg (t : ℝ) : 0 ≤ factor t := by
  unfold factor
  linarith [(norm_nonneg _).trans (DSingle.pair_gain (t - 6 * t))]

lemma split_indices (k : ℕ) (f : ℕ → ℕ → ℝ) :
    rav (2 ^ (k + 3)) (fun u => rav (3 ^ (k + 3)) (fun v => f u v)) =
      rav 8 (fun i => rav 27 (fun l => rav (2 ^ k) (fun u => rav (3 ^ k) (fun v =>
        f (i + 8 * u) (l + 27 * v))))) := by
  rw [add_comm k, pow_add, pow_add]
  exact rav_split₂ _ _ _ _ _

lemma bound_step (t : ℝ) (j k x y i l u v : ℕ) :
    bound t (j + 1) (x + 3 ^ (k + 3) * (i + 8 * u)) (y + 2 ^ (k + 3) * (l + 27 * v)) =
      gain t ((x + 3 ^ (k + 3) * i) % 216) ((y + 2 ^ (k + 3) * l) % 216) *
      bound t j ((x + 3 ^ (k + 3) * i) / 216 + 3 ^ k * u)
        ((y + 2 ^ (k + 3) * l) / 216 + 2 ^ k * v) := by
  rw [show x + 3 ^ (k + 3) * (i + 8 * u) = x + 3 ^ (k + 3) * i + 216 * (3 ^ k * u)
        by rw [pow_add]; ring,
      show y + 2 ^ (k + 3) * (l + 27 * v) = y + 2 ^ (k + 3) * l + 216 * (2 ^ k * v)
        by rw [pow_add]; ring,
      bound, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_div_left _ _ (by decide)]

-- The offsets may depend arbitrarily on the exposed lower shift indices.
lemma mean_bound (t : ℝ) (j k x y : ℕ) (hk : 3 * j ≤ k) :
    rav (2 ^ k) (fun u => rav (3 ^ k) (fun v =>
      bound t j (x + 3 ^ k * u) (y + 2 ^ k * v))) ≤ factor t ^ j := by
  induction j generalizing k x y with
  | zero =>
    simp only [bound, rav_const (by positivity : 0 < 3 ^ k),
      rav_const (by positivity : 0 < 2 ^ k), pow_zero, le_refl]
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 3 := ⟨k - 3, by omega⟩
    rw [split_indices, pow_succ (factor t)]
    simp only [bound_step, rav_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mean_gain t k x y)
      (pow_nonneg (factor_nonneg t) j))
    simp only [← rav_mul _ (factor t ^ j)]
    apply rav_mono
    intro i _
    apply rav_mono
    intro l _
    rw [mul_comm (factor t ^ j)]
    exact mul_le_mul_of_nonneg_left (ih _ _ _ (by omega)) (gain_nonneg _ _ _)

lemma double_bound (k j : ℕ) (w : Ang) (hk : 3 * j ≤ k) :
    doubleAvg k w ≤ factor (w 8) ^ j := by
  refine le_trans ?_ (mean_bound (w 8) j k 0 0 hk)
  unfold doubleAvg R
  apply rav_mono
  intro u _
  apply rav_mono
  intro v _
  rw [zero_add, zero_add, box_eq, sq]
  exact (mul_le_of_le_one_right (norm_nonneg _) box_le_one).trans
    (box_bound hk (by decide) (by decide) (by decide))

theorem decay : DoubleDecay := by
  refine ⟨1, 1 / 46656, zero_lt_one, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 6] with k hk
  intro w i _
  have hdef : defct w 6 i = nd (w 8 - 6 * w 8) := by norm_num [defct, ix]
  rw [one_mul, hdef]
  let d := nd (w 8 - 6 * w 8)
  have h : (k : ℝ) ≤ 4 * ((k / 3 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ 4 * (k / 3) by omega)
  refine (double_bound k (k / 3) w (Nat.mul_div_le _ _)).trans ?_
  calc
    factor (w 8) ^ (k / 3) ≤ Real.exp (-(d ^ 2 / 11664)) ^ (k / 3) := by
      apply pow_le_pow_left₀ (factor_nonneg _)
      refine le_trans ?_ (Real.add_one_le_exp _)
      dsimp [factor, d]
      exact le_of_eq (by ring)
    _ = Real.exp (((k / 3 : ℕ) : ℝ) * -(d ^ 2 / 11664)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(1 / 46656 * (k : ℝ) * d ^ 2)) := by
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_right h (sq_nonneg d)]

end
end DM.DDouble

/- 10. Lifting complete-period estimates to the original interval -/

namespace DM.DShift
open Finset Filter
noncomputable section

lemma q_pow (k : ℕ) : Q k = 302400 ^ k := by
  simp only [Q, pow_mul, ← mul_pow]
  norm_num

lemma q_pos (k : ℕ) : 0 < Q k := by rw [q_pow]; positivity

lemma r_pos (k : ℕ) : 0 < R k := by unfold R; positivity

lemma r_le_Q (k : ℕ) : R k ≤ Q k := by
  rw [q_pow]
  exact Nat.pow_le_pow_left (by decide : 6 ≤ 302400) k

lemma moduli {b : ℕ} (hb : b ∈ bases) (k : ℕ) :
    1 < b ∧ R k ≤ b ^ height k b ∧ b ^ height k b ∣ Q k := by
  have hh : height k b = height 1 b * k := by unfold height; split_ifs <;> simp
  rw [hh, pow_mul, q_pow]
  refine ⟨?_, Nat.pow_le_pow_left ?_ k, pow_dvd_pow_of_dvd ?_ k⟩
  all_goals
    simp [bases] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide

lemma q_le_T {m : ℕ} (hm : 1 ≤ m) : Q (m/4) ≤ T m := by
  rw [q_pow]
  calc
    _ ≤ (2 ^ 19) ^ (m/4) := Nat.pow_le_pow_left (by decide) _
    _ ≤ T m := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

lemma low_period (k : ℕ) (w : Ang) : Function.Periodic (lowprod k w) (Q k) := by
  intro n
  unfold lowprod
  refine prod_congr rfl fun b hb => ?_
  unfold part wave
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have ⟨hb', _, hd⟩ := moduli hb k
  obtain ⟨d, hd⟩ := (Nat.pow_dvd_pow b (mem_range.mp hi)).trans hd
  rw [dig, dig, hd, pow_succ, mul_assoc, Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_mod_self_left]

lemma e_unit (x : ℝ) : ‖e x‖ = 1 := by
  simpa [e] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma low_unit (k : ℕ) (w : Ang) (n : ℕ) : ‖lowprod k w n‖ = 1 := by
  simp [lowprod, norm_prod, part, wave, e_unit]

lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp [e, mul_add, add_mul, Complex.exp_add]

-- The increase of this sum counts all crossings of the five truncation moduli.
def turns (k x : ℕ) : ℕ := ∑ b ∈ bases, x / b ^ height k b

lemma mono_turns (k : ℕ) : Monotone (turns k) :=
  fun _ _ h => sum_le_sum fun _ _ => Nat.div_le_div_right h

lemma same_high {m k x y : ℕ} {L : Len} (hL : Fit m L) (ht : Q k ≤ T m)
    (hxy : x ≤ y) (h : turns k x = turns k y) (w : Ang) :
    e (dot L w y) * lowprod k w x = e (dot L w x) * lowprod k w y := by
  have hlo (n : ℕ) : lowprod k w n = e (∑ b ∈ bases,
      ∑ i ∈ range (height k b), w (ix b i) * (dig b i n : ℝ)) := by
    simp only [lowprod, part, wave, e, Complex.ofReal_sum, mul_sum, sum_mul, Complex.exp_sum]
  rw [hlo, hlo, ← e_add, ← e_add]
  congr 1
  apply sub_eq_sub_iff_add_eq_add.mp
  apply sub_eq_sub_iff_sub_eq_sub.mpr
  simp only [dot, ← sum_sub_distrib]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hb', _, hd⟩ := moduli hb k
  have he : height k b ≤ L b := (Nat.pow_le_pow_iff_right hb').mp
    ((Nat.le_of_dvd (q_pos k) hd).trans (ht.trans (by have := hL.high b hb; omega)))
  symm
  refine sum_subset_zero_on_sdiff (range_subset_range.mpr he) ?_ ?_
  · intro i hi
    have hq : x / b ^ height k b = y / b ^ height k b :=
      (sum_eq_sum_iff_of_le (s := bases) (f := fun b => x / b ^ height k b)
        (g := fun b => y / b ^ height k b) fun _ _ => Nat.div_le_div_right hxy).mp h b hb
    have hle : height k b ≤ i := le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hi).2)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hle
    simp only [cent, dig, pow_add, ← Nat.div_div_eq_div_mul, hq, sub_self]
  · intro i _
    unfold cent
    ring

lemma sum_unit {f : ℕ → ℂ} (hf : ∀ x, ‖f x‖ = 1) (H : ℕ) :
    ‖∑ x ∈ range H, f x‖ ≤ H := by
  simpa [hf] using norm_sum_le (range H) f

-- On a window without a crossing the omitted phase is constant.
lemma window {m k : ℕ} {L : Len} (hL : Fit m L) (ht : Q k ≤ T m)
    (w : Ang) (x H : ℕ) :
    ‖∑ h ∈ range H, e (dot L w (x+h))‖ ≤ ‖∑ h ∈ range H, lowprod k w (x+h)‖ +
      (H : ℝ) * ((turns k (x+H) : ℝ) - turns k x) := by
  rcases (mono_turns k (Nat.le_add_right x H)).eq_or_lt with he | hl
  · have ha : (∑ h ∈ range H, e (dot L w (x+h))) * lowprod k w x =
        e (dot L w x) * ∑ h ∈ range H, lowprod k w (x+h) := by
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun h hh => same_high hL ht (Nat.le_add_right x h) ?_ w
      exact le_antisymm (mono_turns _ (Nat.le_add_right x h)) ((mono_turns _
        (Nat.add_le_add_left (mem_range.mp hh).le x)).trans he.ge)
    simpa only [he, norm_mul, low_unit, e_unit, one_mul, mul_one, sub_self, mul_zero, add_zero]
      using (congrArg norm ha).le
  · have h1 : (turns k x : ℝ) + 1 ≤ turns k (x+H) := by exact_mod_cast hl
    refine (sum_unit (f := fun h => e (dot L w (x+h))) (fun _ => e_unit _) H).trans ?_
    exact le_add_of_nonneg_of_le (norm_nonneg _) (le_mul_of_one_le_right (by positivity)
      (by linarith only [h1]))

lemma turns_bound {k n x : ℕ} (hx : x ≤ 4*n) :
    (turns k x : ℝ) ≤ 20 * n / R k := by
  have hr : (0 : ℝ) < R k := by exact_mod_cast r_pos k
  rw [turns, Nat.cast_sum]
  calc
    _ ≤ ∑ _b ∈ bases, 4 * (n : ℝ) / R k := by
      refine sum_le_sum fun b hb => Nat.cast_div_le.trans ?_
      exact div_le_div₀ (by positivity) (by exact_mod_cast hx) hr
        (by exact_mod_cast (moduli hb k).2.1)
    _ = _ := by rw [sum_const, nsmul_eq_mul, show bases.card = 5 by decide]; push_cast; ring

lemma endpoints {A : Type} [AddCommGroup A] (f : ℕ → A) (N d : ℕ) :
    (∑ n ∈ range N, f (d+n)) - ∑ n ∈ range N, f n =
    (∑ n ∈ range d, f (N+n)) - ∑ n ∈ range d, f n := by
  rw [sub_eq_sub_iff_add_eq_add, add_comm, ← sum_range_add, add_comm _ (∑ n ∈ range N, f n),
    ← sum_range_add, Nat.add_comm]

lemma full_period {A : Type} [AddCommGroup A] {P : ℕ} {f : ℕ → A}
    (hp : Function.Periodic f P) (x : ℕ) :
    ∑ n ∈ range P, f (x+n) = ∑ n ∈ range P, f n := by
  apply sub_eq_zero.mp
  rw [endpoints]
  simp only [Nat.add_comm P, hp _, sub_self]

lemma periods {P : ℕ} {f : ℕ → ℝ} (hp : Function.Periodic f P) (x t : ℕ) :
    ∑ n ∈ range (t*P), f (x+n) = (t : ℝ) * ∑ n ∈ range P, f n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    simp only [← Nat.add_assoc, full_period hp]

-- Enlarge to a whole number of periods, at a cost of at most a factor of two.
lemma cover {P N : ℕ} (hP : 0 < P) (hN : P ≤ N) {f : ℕ → ℝ}
    (hp : Function.Periodic f P) (hn : ∀ n, 0 ≤ f n) (x : ℕ) {B : ℝ}
    (hb : 0 ≤ B) (hs : ∑ n ∈ range P, f n ≤ (P : ℝ) * B) :
    ∑ n ∈ range N, f (x+n) ≤ 2 * (N : ℝ) * B := by
  have hu : N ≤ (N/P+1) * P := by rw [Nat.succ_mul]; exact (Nat.lt_div_mul_add hP).le
  have hl : (N/P+1) * P ≤ 2*N := by rw [Nat.succ_mul]; have := Nat.div_mul_le_self N P; omega
  refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hu)
    (fun i _ _ => hn (x+i))).trans ?_
  rw [periods hp]
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hb

lemma corr_sum (k : ℕ) (w : Ang) :
    (R k : ℝ) * avgCorr k w = ∑ h ∈ range (R k), ‖corr k w h‖ := by
  unfold avgCorr rav
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (r_pos k).ne'), one_mul]

lemma diagonal (k : ℕ) (w : Ang) : 1 ≤ (R k : ℝ) * avgCorr k w := by
  have h0 (n : ℕ) : dif 0 (lowprod k w) n = 1 := by
    simp [dif, Complex.mul_conj, Complex.normSq_eq_norm_sq, low_unit]
  have hq : (Q k : ℂ) ≠ 0 := by exact_mod_cast (q_pos k).ne'
  have hz : ‖corr k w 0‖ = 1 := by simp [corr, cav, h0, hq]
  rw [corr_sum]
  exact hz.ge.trans (single_le_sum (fun _ _ => norm_nonneg _) (mem_range.mpr (r_pos k)))

def row (k : ℕ) (w : Ang) (a b : ℕ) : ℝ :=
  ‖∑ n ∈ range (Q k), lowprod k w (n+a) * star (lowprod k w (n+b))‖

lemma row_symm (k : ℕ) (w : Ang) (a b : ℕ) : row k w a b = row k w b a := by
  unfold row
  rw [← norm_star, star_sum]
  simp only [star_mul, star_star]

lemma row_add (k : ℕ) (w : Ang) (a d : ℕ) :
    row k w (a+d) a = (Q k : ℝ) * ‖corr k w d‖ := by
  have hp : Function.Periodic (dif d (lowprod k w)) (Q k) := by
    intro n
    simp only [dif, Nat.add_right_comm n (Q k) d, low_period k w _]
  have hq : (Q k : ℝ) ≠ 0 := by exact_mod_cast (q_pos k).ne'
  rw [corr, cav, norm_mul, norm_inv, Complex.norm_natCast, ← mul_assoc, mul_inv_cancel₀ hq,
    one_mul, ← full_period hp a]
  simp only [row, dif, Nat.add_comm a, Nat.add_assoc]

-- Each absolute shift difference occurs at most twice in a fixed row.
lemma row_sum {k H a : ℕ} (hH : H ≤ R k) (ha : a < H) (w : Ang) :
    ∑ b ∈ range H, row k w a b ≤ 2 * ∑ d ∈ range (R k), (Q k : ℝ) * ‖corr k w d‖ := by
  rw [← sum_range_add_sum_Ico _ ha.le, sum_Ico_eq_sum_range, ← sum_range_reflect _ a, two_mul]
  refine add_le_add ?_ ?_
  · calc
      _ = ∑ j ∈ range a, (Q k : ℝ) * ‖corr k w (j+1)‖ := by
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        rw [← row_add k w (a-1-j), show a-1-j+(j+1) = a by omega]
      _ ≤ ∑ d ∈ range (a+1), (Q k : ℝ) * ‖corr k w d‖ := by
        rw [sum_range_succ']
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (ha.trans_le hH))
        (fun _ _ _ => by positivity)
  · simp_rw [fun j => row_symm k w a (a+j), row_add]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
      (fun _ _ _ => by positivity)

def block (k : ℕ) (w : Ang) (H n : ℕ) : ℂ :=
  ∑ h ∈ range H, lowprod k w (n+h)

lemma period_energy {k H : ℕ} (hH : H ≤ R k) (w : Ang) :
    ∑ n ∈ range (Q k), ‖block k w H n‖ ^ 2 ≤
      (Q k : ℝ) * (2 * H * ((R k : ℝ) * avgCorr k w)) := by
  have hs (n : ℕ) : ((‖block k w H n‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ range H, ∑ b ∈ range H, lowprod k w (n+a) * star (lowprod k w (n+b)) := by
    rw [Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def]
    rw [block, star_sum, sum_mul]
    simp only [mul_sum]
  calc
    _ = ‖((∑ n ∈ range (Q k), ‖block k w H n‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ ∑ a ∈ range H, ∑ b ∈ range H, row k w a b := by
      rw [Complex.ofReal_sum]
      simp_rw [hs]
      rw [sum_comm]
      refine norm_sum_le_of_le _ fun a _ => ?_
      rw [sum_comm]
      exact norm_sum_le _ _
    _ ≤ ∑ _a ∈ range H, 2 * ∑ d ∈ range (R k), (Q k : ℝ) * ‖corr k w d‖ :=
      sum_le_sum fun _ ha => row_sum hH (mem_range.mp ha) w
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum, corr_sum]
      ring

lemma energy {k H N : ℕ} (hH : H ≤ R k) (hN : Q k ≤ N) (w : Ang) (x : ℕ) :
    (∑ n ∈ range N, ‖block k w H (x+n)‖) ^ 2 ≤
      4 * (N : ℝ)^2 * H * ((R k : ℝ) * avgCorr k w) := by
  have hp : Function.Periodic (fun n => ‖block k w H n‖ ^ 2) (Q k) := by
    intro n
    simp only [block, Nat.add_right_comm n (Q k), low_period k w _]
  have h0 : 0 ≤ (R k : ℝ) * avgCorr k w := zero_le_one.trans (diagonal k w)
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [card_range]
  refine (mul_le_mul_of_nonneg_left (cover (q_pos k) hN hp (fun _ => sq_nonneg _) x
    (by positivity) (period_energy hH w)) (Nat.cast_nonneg N)).trans ?_
  exact le_of_eq (by ring)

lemma smooth {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (N H : ℕ) :
    (H : ℝ) * ‖∑ n ∈ range N, f n‖ ≤
      (∑ n ∈ range N, ‖∑ h ∈ range H, f (n+h)‖) + 2 * (H : ℝ)^2 := by
  let S := ∑ h ∈ range H, ∑ n ∈ range N, f (h+n)
  calc
    _ = ‖∑ _h ∈ range H, ∑ n ∈ range N, f n‖ := by
      rw [sum_const, card_range, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
    _ ≤ ‖S‖ + ‖S - ∑ _h ∈ range H, ∑ n ∈ range N, f n‖ :=
      norm_le_norm_add_norm_sub _ _
    _ ≤ _ := by
      unfold S
      refine add_le_add ?_ ?_
      · rw [sum_comm]
        refine norm_sum_le_of_le _ fun n _ => ?_
        simp only [Nat.add_comm _ n, le_refl]
      · rw [← sum_sub_distrib]
        calc
          _ ≤ ∑ _h ∈ range H, 2 * (H : ℝ) := by
            refine norm_sum_le_of_le _ fun h hh => ?_
            rw [endpoints]
            have hj : (h : ℝ) ≤ H := by exact_mod_cast (mem_range.mp hh).le
            refine (norm_sub_le _ _).trans ?_
            rw [two_mul]
            exact add_le_add ((sum_unit (f := fun i => f (N+i)) (fun i => hf _) h).trans hj)
              ((sum_unit hf h).trans hj)
          _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

-- Telescope the total crossing count to two intervals of length H.
lemma changes {N H : ℕ} (k : ℕ) (hH : H ≤ N) :
    ∑ n ∈ range N, ((turns k (2*N+n+H) : ℝ) - turns k (2*N+n)) ≤
    (H : ℝ) * (20 * N / R k) := by
  let J (x : ℕ) : ℝ := turns k (2*N+x)
  calc
    _ = ∑ h ∈ range H, (J (N+h) - J h) := by
      rw [sum_sub_distrib, sum_sub_distrib, ← endpoints]
      simp only [J, ← Nat.add_assoc, Nat.add_right_comm (2*N) H]
    _ ≤ ∑ _h ∈ range H, 20 * (N : ℝ) / R k := by
      refine sum_le_sum fun h hh => (sub_le_self _ (Nat.cast_nonneg _)).trans ?_
      have := mem_range.mp hh
      exact turns_bound (by omega)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

lemma shifted {m k H : ℕ} {L : Len} (hL : Fit m L) (ht : Q k ≤ T m)
    (hH : H ≤ R k) (w : Ang) :
    (H : ℝ) * ‖∑ n ∈ range (T m), e (dot L w (2*T m+n))‖ ≤
    (∑ n ∈ range (T m), ‖block k w H (2*T m+n)‖) +
      (H : ℝ) * (H * (20 * T m / R k)) + 2 * (H : ℝ)^2 := by
  have hs := smooth (f := fun n => e (dot L w (2*T m+n))) (fun _ => e_unit _) (T m) H
  simp only [← Nat.add_assoc] at hs
  refine hs.trans (add_le_add ?_ le_rfl)
  refine (sum_le_sum (s := range (T m)) (fun n _ => window hL ht w (2*T m+n) H)).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (changes k (hH.trans ((r_le_Q k).trans ht))) (Nat.cast_nonneg H))

lemma estimate {m k H : ℕ} {L : Len} (hL : Fit m L) (ht : Q k ≤ T m) (w : Ang)
    {X : ℝ} (hX : 0 ≤ X) (hp : 0 < H) (hH : H ≤ R k)
    (hx : (H : ℝ) ≤ R k * X) (ha : (R k : ℝ) * avgCorr k w ≤ H * X^2) :
    ‖phi m L w‖ ≤ 24 * X := by
  have hR : (0 : ℝ) < R k := by exact_mod_cast r_pos k
  have hT : (0 : ℝ) < T m := by exact_mod_cast (q_pos k).trans_le ht
  have hsum : ∑ n ∈ range (T m), ‖block k w H (2*T m+n)‖ ≤ 2 * T m * H * X := by
    refine le_of_sq_le_sq ((energy hH ht w (2*T m)).trans ?_) (by positivity)
    exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans (le_of_eq (by ring))
  have hsmall : (H : ℝ) ≤ T m * X :=
    hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (r_le_Q k).trans ht) hX)
  have hcarry : (H : ℝ) * (20 * T m / R k) ≤ 20 * T m * X := by
    rw [← mul_div_assoc, div_le_iff₀ hR]
    exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans (le_of_eq (by ring))
  rw [phi, cav, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hT]
  apply le_of_mul_le_mul_left _ (show 0 < (H : ℝ) by positivity)
  refine (shifted hL ht hH w).trans ?_
  linarith only [hsum, mul_le_mul_of_nonneg_left hcarry (Nat.cast_nonneg H),
    mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg H)]

-- The diagonal term absorbs the rounding cost of the averaging length.
lemma length_choice {k : ℕ} {w : Ang} {C D : ℝ} (hc : 0 < C) (hd : 0 < D)
    (hd1 : D ≤ 1) (ha : avgCorr k w ≤ C * D^4) :
    ∃ H : ℕ, 0 < H ∧ H ≤ R k ∧ (H : ℝ) ≤ R k * ((C+1)*D) ∧
      (R k : ℝ) * avgCorr k w ≤ H * ((C+1)*D)^2 := by
  have hr : (0 : ℝ) < R k := by exact_mod_cast r_pos k
  have hd2 : D^2 ≤ D := by rw [sq]; exact mul_le_of_le_one_right hd.le hd1
  have hd4 : D^4 ≤ D := by
    rw [show D^4 = D^2 * D^2 by ring]
    exact (mul_le_of_le_one_right (sq_nonneg D) (hd2.trans hd1)).trans hd2
  have h1 : 1 ≤ (R k : ℝ) * (C*D) := (diagonal k w).trans
    (mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hd4 hc.le)) hr.le)
  refine ⟨⌈(R k : ℝ) * D^2⌉₊, Nat.ceil_pos.mpr (by positivity), Nat.ceil_le.mpr
    (mul_le_of_le_one_right hr.le (hd2.trans hd1)), ?_, ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left hd2 hr.le) h1).trans (le_of_eq (by ring))
  · calc
      _ ≤ (R k : ℝ) * (C * D^4) := mul_le_mul_of_nonneg_left ha hr.le
      _ = ((R k : ℝ) * D^2) * (C * D^2) := by ring
      _ ≤ (⌈(R k : ℝ) * D^2⌉₊ : ℝ) * ((C+1)^2 * D^2) := by
        gcongr
        · exact Nat.le_ceil _
        · nlinarith [sq_nonneg C]
      _ = _ := by rw [mul_pow]

theorem lift : CorrDecay → Decay := by
  rintro ⟨C, c, hC, hc, h⟩
  refine ⟨24 * (C+1), c/32, by positivity, by positivity, ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (4*K+8)] with m hm
  intro L hL w b hb i hi
  let k := m / 4
  let d := defct w b i
  let D := Real.exp (-(c * k * d^2) / 4)
  have hd : 0 < D := Real.exp_pos _
  have hd1 : D ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
  have ha : avgCorr k w ≤ C * D^4 := by
    have he : D ^ 4 = Real.exp (-(c * k * d^2)) := by
      unfold D
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [he]
    exact hK k (by unfold k; omega) w b hb i hi
  obtain ⟨H, hp, hH, hx, hA⟩ := length_choice hC hd hd1 ha
  refine (estimate hL (q_le_T hL.pos) w (by positivity) hp hH hx hA).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hmk : (m : ℝ) ≤ 8*k := by exact_mod_cast (show m ≤ 8*k by unfold k; omega)
  change -(c * k * d^2) / 4 ≤ -(c/32 * m * d^2)
  linarith only [mul_le_mul_of_nonneg_left hmk (show 0 ≤ c * d^2 by positivity)]

end
end DM.DShift

/- 11. From carry defects to decay on the grid -/

namespace DM.DGrid
open Finset Filter

lemma nd_sum (x y : ℝ) : nd (x+y) ≤ nd x + nd y := by
  refine (round_le _ (round x + round y)).trans ?_
  rw [Int.cast_add, add_sub_add_comm]
  exact abs_add_le _ _

lemma nd_mul (n : ℕ) (x : ℝ) : nd (n*x) ≤ n * nd x := by
  refine (round_le _ (n * round x)).trans ?_
  rw [Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul, Nat.abs_cast]
  exact le_rfl

lemma nd_flip (x y : ℝ) : nd (x-y) ≤ nd (y-x) := by
  apply (round_le _ (-(round (y-x)))).trans
  rw [Int.cast_neg, show x-y - -(round (y-x):ℝ) = -(y-x - (round (y-x):ℝ)) by ring, abs_neg]
  exact le_rfl

lemma bin {w : Ang} {D : ℝ} (hd : ∀ i : ℕ, i < 6 → defct w 2 i ≤ D) (i : ℕ) :
    nd (1260 * w (ix 2 i)) ≤ 1260 * D := by
  have hr (k : ℕ) : nd (2^k * w (ix 2 i) - w (ix 2 (i+k))) ≤ (2^k-1) * D := by
    induction k with
    | zero => simp [nd]
    | succ k ih =>
      have ht := hd ((i+k) % 6) (Nat.mod_lt _ (by decide))
      have ht' : nd (w (ix 2 (i+k+1)) - 2 * w (ix 2 (i+k))) ≤ D := by
        simpa [defct,ix,Nat.mod_add_mod] using ht
      rw [show 2^(k+1) * w (ix 2 i) - w (ix 2 (i+(k+1))) =
        2 * (2^k * w (ix 2 i) - w (ix 2 (i+k))) +
          (2*w (ix 2 (i+k)) - w (ix 2 (i+k+1))) by rw [pow_succ, ← Nat.add_assoc]; ring]
      apply (nd_sum _ _).trans
      have hm := nd_mul 2 (2^k * w (ix 2 i) - w (ix 2 (i+k)))
      norm_num at hm
      linarith [le_trans (nd_flip _ _) ht', show (2:ℝ)^(k+1) * D = 2^k * 2 * D by rw [pow_succ]]
  have hm := nd_mul 20 (2^6 * w (ix 2 i) - w (ix 2 (i+6)))
  simp only [show ix 2 (i+6) = ix 2 i by simp [ix], Nat.cast_ofNat] at hm
  rw [show 20 * ((2:ℝ)^6 * w (ix 2 i) - w (ix 2 i)) = 1260 * w (ix 2 i) by ring] at hm
  have he := hr 6
  rw [show ix 2 (i+6) = ix 2 i by simp [ix]] at he
  linarith

lemma digit {w : Ang} {D : ℝ} (hh : ∀ b ∈ bases, ∀ i : ℕ, i < 6 → defct w b i ≤ D)
    (j : Fin 10) : nd (1260 * w j) ≤ 1260 * D := by
  by_cases hj : j.val < 6
  · have he : ix 2 j.val = j := by simp [ix, Nat.mod_eq_of_lt hj]
    simpa only [he] using bin (hh 2 (by decide)) j.val
  have hn : ∃ b ∈ bases, ∃ q : ℕ, q ≤ 1260 ∧ q * (b-1) = 1260 ∧ ix b 0 = j ∧ ix b 1 = j := by
    rcases (show j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨3, by decide, 630, by decide⟩
    · exact ⟨5, by decide, 315, by decide⟩
    · exact ⟨6, by decide, 252, by decide⟩
    · exact ⟨7, by decide, 210, by decide⟩
  obtain ⟨b,hb,q,hq,he,h0,h1⟩ := hn
  have hl := hh b hb 0 (by decide)
  rw [defct,Nat.zero_add,h0,h1] at hl
  have hb' : 1 ≤ b := by simp [bases] at hb; omega
  have he' : (q:ℝ)*(b-1:ℝ) = 1260 := by exact_mod_cast he
  have hi := nd_mul q (b * w j - w j)
  rw [show (q:ℝ) * (b * w j - w j) = 1260 * w j by rw [← he']; ring] at hi
  exact hi.trans (mul_le_mul (by exact_mod_cast hq) ((nd_flip _ _).trans hl) (abs_nonneg _)
    (by norm_num))

lemma axis {m : ℕ} (hm : 0 < m) (r : RIndex) {t : ZVec} (ht : t ∈ grid m) (j : Fin 10) :
    nd (1260 * (rho r + shift m t) j) = |(t j:ℝ)| / (2*m) := by
  have hm' : (0:ℝ) < m := by positivity
  have he : 1260 * (rho r + shift m t) j = (t j:ℝ)/(2*m) + ((r j).val:ℝ) := by
    simp only [Pi.add_apply, rho, shift]
    field_simp
    ring
  simp only [grid, Fintype.mem_piFinset, mem_Ico] at ht
  have hr : round ((t j:ℝ)/(2*m)) = 0 := by
    rw [round_eq_zero_iff, Set.mem_Ico, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor
    · linarith [show -(m:ℝ) ≤ t j by exact_mod_cast (ht j).1]
    · linarith [show (t j:ℝ) < m by exact_mod_cast (ht j).2]
  rw [he, nd, round_add_natCast, hr, zero_add, Int.cast_natCast, add_sub_cancel_right,
    abs_div, abs_of_pos (by positivity : (0:ℝ) < 2*m)]

theorem grid_decay : Decay → GridDecay := by
  rintro ⟨C,c,hC,hc,h⟩
  refine ⟨C,c/2520^2,hC,by positivity,?_⟩
  filter_upwards [h] with m hu L hf r t ht j
  let S := bases ×ˢ range 6
  let w := rho r + shift m t
  have hs : S.Nonempty := ⟨(2,0), by decide⟩
  obtain ⟨⟨b,i⟩,hmem,hmax⟩ := exists_max_image S (fun p => defct w p.1 p.2) hs
  obtain ⟨hb,hi⟩ := mem_product.mp hmem
  have hn : ∀ b' ∈ bases, ∀ i' : ℕ, i' < 6 → defct w b' i' ≤ defct w b i :=
    fun b' hb' i' hi' => hmax (b',i') (mem_product.mpr ⟨hb',mem_range.mpr hi'⟩)
  have hd := digit hn j
  rw [axis hf.pos r ht j, div_le_iff₀ (by have := hf.pos; positivity)] at hd
  have hs' := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hs'
  apply (hu L hf w b hb i (mem_range.mp hi)).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Real.exp_le_exp, neg_le_neg_iff]
  have hm : 0 < (m:ℝ) := by exact_mod_cast hf.pos
  field_simp
  nlinarith

end DM.DGrid

/- 12. Resonances and translation by one -/

namespace DM.DRes
open Finset Filter
noncomputable section

lemma phase_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

lemma phase_int (z : ℤ) : e z = 1 := by
  unfold e
  rw [Complex.ofReal_intCast, ← Complex.exp_int_mul_two_pi_mul_I z]
  congr 1
  ring

lemma phase_nat (x : ℝ) (n : ℕ) : e (x * n) = e x ^ n := by
  unfold e
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma phase_norm (x : ℝ) : ‖e x‖ = 1 := by
  simpa only [e, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma dot_add (L : Len) (s w : Ang) (n : ℕ) :
    dot L (s+w) n = dot L s n + dot L w n := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

-- The resonance equations hold at every digit, by periodicity.
def carry (s : Ang) (b i : ℕ) : ℤ :=
  round (s (ix b (i+1)) - (b : ℝ) * s (ix b i))

lemma carry_eq {s : Ang} (hs : Resonant s) {b : ℕ} (hb : b ∈ bases) (i : ℕ) :
    (carry s b i : ℝ) = s (ix b (i+1)) - (b : ℝ) * s (ix b i) := by
  have h := hs b hb (i % 6) (Nat.mod_lt _ (by decide))
  have h₀ : ix b (i % 6) = ix b i := by simp [ix]
  have h₁ : ix b (i % 6 + 1) = ix b (i+1) := by simp [ix, Nat.mod_add_mod]
  simp only [defct, nd, h₀, h₁, abs_eq_zero, sub_eq_zero] at h
  exact h.symm

lemma digit_eq (b i n : ℕ) :
    (dig b i n : ℝ) = ↑(n / b^i) - (b : ℝ) * ↑(n / b^(i+1)) := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, eq_sub_iff_add_eq]
  unfold dig
  exact_mod_cast Nat.mod_add_div _ _

-- Summation by parts leaves an integer combination of successive quotients.
lemma digit_sum {s : Ang} (hs : Resonant s) {b : ℕ} (hb : b ∈ bases) {n l : ℕ}
    (hn : n < b^l) :
    ∑ i ∈ range l, s (ix b i) * (dig b i n : ℝ) =
      s (ix b 0) * n +
        ((∑ i ∈ range l, carry s b i * (↑(n / b^(i+1)) : ℤ) : ℤ) : ℝ) := by
  rw [← sub_eq_iff_eq_add, Int.cast_sum, ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range l,
        (s (ix b i) * (↑(n / b^i) : ℝ) - s (ix b (i+1)) * ↑(n / b^(i+1))) := by
      apply sum_congr rfl
      intro i _
      rw [Int.cast_mul, Int.cast_natCast, carry_eq hs hb, digit_eq]
      ring
    _ = _ := by
      rw [sum_range_sub' (fun i => s (ix b i) * (↑(n / b^i) : ℝ))]
      simp [Nat.div_eq_of_lt hn]

lemma half_period {m : ℕ} {L : Len} (hL : Fit m L) (b i : ℕ) :
    ix b (L b / 2 + i) = ix b i := by
  by_cases h : b = 2
  · subst b
    have hdiv : L 2 / 2 = 6 * m := by rw [hL.bin]; omega
    rw [hdiv, Nat.add_comm]
    simp [ix]
  · simp [ix, h]

-- Two identical halves remove the halves in the centering. The remaining
-- linear term telescopes around one period.
lemma center_sum {m : ℕ} {L : Len} (hL : Fit m L) {s : Ang} (hs : Resonant s)
    {b : ℕ} (hb : b ∈ bases) :
    ∑ i ∈ range (L b), s (ix b i) * (((b : ℝ) - 1) / 2) =
      -((∑ i ∈ range (L b / 2), carry s b i : ℤ) : ℝ) := by
  let l := L b / 2
  have hl : L b = l + l := by
    rw [← two_mul]
    exact (Nat.two_mul_div_two_of_even (hL.even b hb)).symm
  have hper (i : ℕ) : ix b (l + i) = ix b i := half_period hL b i
  have hzero : ix b l = ix b 0 := by simpa only [Nat.add_zero] using hper 0
  change _ = -((∑ i ∈ range l, carry s b i : ℤ) : ℝ)
  rw [hl, sum_range_add, eq_neg_iff_add_eq_zero, Int.cast_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ i ∈ range l, (s (ix b (i+1)) - s (ix b i)) := by
      apply sum_congr rfl
      intro i _
      rw [hper, carry_eq hs hb]
      ring
    _ = 0 := by
      rw [sum_range_sub (fun i => s (ix b i)), hzero, sub_self]

def freq (s : Ang) : ℝ := ∑ b ∈ bases, s (ix b 0)

lemma resonance {m : ℕ} {L : Len} (hL : Fit m L) {s : Ang} (hs : Resonant s)
    {n : ℕ} (hn : n < 3 * T m) : e (dot L s n) = e (freq s) ^ n := by
  let z (b : ℕ) := (∑ i ∈ range (L b), carry s b i * (↑(n / b^(i+1)) : ℤ)) +
    ∑ i ∈ range (L b / 2), carry s b i
  have hd : dot L s n = freq s * n + ((∑ b ∈ bases, z b : ℤ) : ℝ) := by
    unfold dot freq
    rw [sum_mul, Int.cast_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    simp only [cent, mul_sub, sum_sub_distrib, z, Int.cast_add]
    rw [digit_sum hs hb (hn.trans_le (hL.high b hb)), center_sum hL hs hb]
    ring
  rw [hd, phase_add, phase_nat, phase_int, mul_one]

lemma phase_lip (x y : ℝ) : ‖e x - e y‖ ≤ 4 * Real.pi * |x - y| := by
  have he : e x - e y = (e (x - y) - 1) * e y := by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul]
  rw [he, norm_mul, phase_norm, mul_one]
  let z := 2 * (Real.pi : ℂ) * ((x - y : ℝ) : ℂ) * Complex.I
  have hz : ‖z‖ = 2 * Real.pi * |x - y| := by
    simp [z, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  by_cases h : ‖z‖ ≤ 1
  · have hi := Complex.norm_exp_sub_one_le h
    rw [hz] at hi
    exact hi.trans (by linarith)
  · have hi := norm_sub_le (e (x - y)) 1
    rw [phase_norm, norm_one] at hi
    rw [hz] at h
    linarith

lemma base_bounds {b : ℕ} (hb : b ∈ bases) : 2 ≤ b ∧ b ≤ 7 := by
  simp [bases] at hb
  omega

-- A digit can change only when the quotient at its position increases.
lemma digit_step {b : ℕ} (hb : b ∈ bases) (i n : ℕ) :
    |cent b i (n+1) - cent b i n| ≤
      (b : ℝ) * ((↑((n+1) / b^i) : ℝ) - ↑(n / b^i)) := by
  unfold cent
  rw [sub_sub_sub_cancel_right]
  rcases eq_or_lt_of_le (Nat.div_le_div_right (c := b^i) (Nat.le_succ n)) with h | h
  · simp [dig, h]
  have hd (k : ℕ) : (dig b i k : ℝ) ≤ b := by
    exact_mod_cast (Nat.mod_lt (k / b^i) (by have := (base_bounds hb).1; omega : 0 < b)).le
  have hh : (1 : ℝ) ≤ (↑((n+1) / b^i) : ℝ) - ↑(n / b^i) := by
    rw [le_sub_iff_add_le']
    exact_mod_cast h
  apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg b) hh)
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans (hd _),
    (sub_le_self _ (Nat.cast_nonneg _)).trans (hd _)⟩

lemma digit_variation {b : ℕ} (hb : b ∈ bases) (N i : ℕ) :
    ∑ k ∈ range N, |cent b i (2*N+k+1) - cent b i (2*N+k)| ≤
      21 * (N : ℝ) * (1/2 : ℝ)^i := by
  let q (k : ℕ) : ℝ := ↑((2*N+k) / b^i)
  obtain ⟨hl, hu⟩ := base_bounds hb
  have hq : q N ≤ (↑(3*N) : ℝ) / ↑(2^i : ℕ) := by
    unfold q
    rw [show 2*N + N = 3*N by omega]
    apply Nat.cast_div_le.trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_left hl i)
  calc
    _ ≤ ∑ k ∈ range N, (b : ℝ) * (q (k+1) - q k) := by
      apply sum_le_sum
      intro k _
      simpa only [q, ← Nat.add_assoc] using digit_step hb i (2*N+k)
    _ = (b : ℝ) * (q N - q 0) := by rw [← mul_sum, sum_range_sub]
    _ ≤ 7 * ((↑(3*N) : ℝ) / ↑(2^i : ℕ)) := by
      have hq₀ : 0 ≤ q 0 := Nat.cast_nonneg _
      apply (mul_le_mul_of_nonneg_left ((sub_le_self _ hq₀).trans hq)
        (Nat.cast_nonneg b)).trans
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity)
    _ = _ := by
      push_cast
      rw [one_div, inv_pow]
      ring

lemma sum_abs_sum_le {N : ℕ} {s : Finset ℕ} {f : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : ∀ a ∈ s, ∑ k ∈ range N, |f k a| ≤ B a) :
    ∑ k ∈ range N, |∑ a ∈ s, f k a| ≤ ∑ a ∈ s, B a := by
  calc
    _ ≤ ∑ k ∈ range N, ∑ a ∈ s, |f k a| := sum_le_sum fun _ _ =>
      abs_sum_le_sum_abs _ _
    _ ≤ _ := by rw [sum_comm]; exact sum_le_sum h

lemma dot_variation {w : Ang} {δ : ℝ} (hδ : 0 ≤ δ) (hw : ∀ j, |w j| ≤ δ)
    (N : ℕ) (L : Len) :
    ∑ k ∈ range N, |dot L w (2*N+k+1) - dot L w (2*N+k)| ≤
      210 * δ * N := by
  simp only [dot, ← sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ _b ∈ bases, 42 * δ * (N : ℝ) := by
      apply sum_abs_sum_le
      intro b hb
      calc
        _ ≤ ∑ i ∈ range (L b), δ * (21 * (N : ℝ) * (1/2 : ℝ)^i) := by
          apply sum_abs_sum_le
          intro i _
          simp only [abs_mul, ← mul_sum]
          exact mul_le_mul (hw _) (digit_variation hb N i)
            (sum_nonneg fun _ _ => abs_nonneg _) hδ
        _ ≤ _ := by
          rw [← mul_sum, ← mul_sum]
          have hg : ∑ i ∈ range (L b), (1/2 : ℝ)^i ≤ 2 := by
            rw [range_eq_Ico]
            apply (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans
            norm_num
          calc
            _ ≤ δ * (21 * (N : ℝ) * 2) := by gcongr
            _ = _ := by ring
    _ = _ := by
      have hc : bases.card = 5 := by decide
      rw [sum_const, hc, nsmul_eq_mul]
      norm_num
      ring

-- The twisted summand also makes sense just beyond the interval.
def twist (L : Len) (s w : Ang) (n : ℕ) : ℂ :=
  e (freq s) ^ n * e (dot L w n)

lemma phi_twist {m : ℕ} {L : Len} (hL : Fit m L) {s : Ang} (hs : Resonant s)
    (w : Ang) :
    phi m L (s + w) = cav (T m) fun k => twist L s w (2 * T m + k) := by
  unfold phi cav
  congr 1
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  dsimp only [twist]
  rw [dot_add, phase_add, resonance hL hs (by omega)]

lemma shift_sum (z : ℕ → ℂ) (hz : ∀ k, ‖z k‖ = 1) (u : ℂ) (N : ℕ) :
    ‖u - 1‖ * ‖∑ k ∈ range N, z k‖ ≤
      2 + ∑ k ∈ range N, ‖z (k+1) - u * z k‖ := by
  have he : (u - 1) * (∑ k ∈ range N, z k) =
      z N - z 0 - ∑ k ∈ range N, (z (k+1) - u * z k) := by
    rw [← sum_range_sub z N, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [← norm_mul, he]
  apply (norm_sub_le _ _).trans
  exact add_le_add ((norm_sub_le _ _).trans (by rw [hz, hz]; norm_num))
    (norm_sum_le _ _)

lemma twist_step (L : Len) (s w : Ang) (n : ℕ) :
    ‖twist L s w (n+1) - e (freq s) * twist L s w n‖ ≤
      4 * Real.pi * |dot L w (n+1) - dot L w n| := by
  unfold twist
  rw [pow_succ', ← mul_assoc, ← mul_sub, norm_mul, norm_mul, norm_pow,
    phase_norm, one_pow, one_mul, one_mul]
  exact phase_lip _ _

lemma translate {m : ℕ} {L : Len} (hL : Fit m L) {s : Ang} (hs : Resonant s)
    {w : Ang} {δ : ℝ} (hδ : 0 ≤ δ) (hw : ∀ j, |w j| ≤ δ) :
    ‖e (freq s) - 1‖ * ‖phi m L (s + w)‖ ≤
      2 / (T m : ℝ) + (4 * Real.pi * 210) * δ := by
  let z (k : ℕ) := twist L s w (2 * T m + k)
  have hz (k : ℕ) : ‖z k‖ = 1 := by
    simp only [z, twist, norm_mul, norm_pow, phase_norm, one_pow, one_mul]
  have ht : 0 < (T m : ℝ) := by unfold T; positivity
  calc
    _ = (‖e (freq s) - 1‖ * ‖∑ k ∈ range (T m), z k‖) / (T m : ℝ) := by
      rw [phi_twist hL hs, cav, norm_mul, norm_inv, Complex.norm_natCast]
      dsimp only [z]
      ring
    _ ≤ (2 + 4 * Real.pi * (210 * δ * T m)) / (T m : ℝ) := by
      apply div_le_div_of_nonneg_right _ ht.le
      apply (shift_sum z hz _ _).trans
      apply add_le_add le_rfl
      apply le_trans _ (mul_le_mul_of_nonneg_left (dot_variation hδ hw (T m) L)
        (by positivity : 0 ≤ 4 * Real.pi))
      rw [mul_sum]
      apply sum_le_sum
      intro k _
      simpa only [z, ← Nat.add_assoc] using twist_step L s w (2 * T m + k)
    _ = _ := by
      rw [add_div, ← mul_assoc, mul_div_cancel_right₀ _ ht.ne']
      ring

lemma shift_bound {m : ℕ} (hm : 0 < m) {M : ℝ} {w : Ang} (hw : Near m M w) :
    ∀ j, |w j| ≤ M / Real.sqrt (m : ℝ) := fun j =>
  (le_div_iff₀ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hm))).mpr (hw j)

lemma shift_limit (M : ℝ) :
    Tendsto (fun m : ℕ => M / Real.sqrt (m : ℝ)) atTop (nhds 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop M

lemma length_limit : Tendsto (fun m : ℕ => (T m : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro m
  apply Nat.cast_le.mpr
  have h : 12*m-2 < 2^(12*m-2) := Nat.lt_two_pow_self
  unfold T
  omega

lemma small_re {z : ℂ} {ε : ℝ} (h : ‖z‖ ≤ ε) : -ε ≤ z.re :=
  neg_le.mp ((neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans h))

lemma resonant_near (hc : Central) {s : Ang} (hs : Resonant s)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ L : Len, Fit m L →
      ∀ w : Ang, Near m M w → -ε ≤ (phi m L (s + w)).re := by
  by_cases he : e (freq s) = 1
  · obtain ⟨d, hd, hh⟩ := hc M hM
    filter_upwards [hh] with m hm L hL w hw
    rw [phi_twist hL hs]
    simpa only [twist, he, one_pow, one_mul, phi] using
      ((neg_nonpos.mpr hε.le).trans (hd.le.trans (hm L hL w hw)))
  have hp : 0 < ‖e (freq s) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have ht : Tendsto (fun m : ℕ => 2 / (T m : ℝ) +
      (4 * Real.pi * 210) * (M / Real.sqrt (m : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using (length_limit.const_div_atTop 2).add
      ((shift_limit M).const_mul (4 * Real.pi * 210))
  filter_upwards [ht.eventually_le_const (mul_pos hp hε)] with m hm L hL w hw
  apply small_re
  exact le_of_mul_le_mul_left
    ((translate hL hs (by positivity) (shift_bound hL.pos hw)).trans hm) hp

-- Compare the old defect with the new one using the new nearest integer.
lemma defct_change (s w : Ang) (b i : ℕ) {δ : ℝ} (hw : ∀ j, |w j| ≤ δ) :
    defct s b i ≤ defct (s + w) b i + (δ + b * δ) := by
  let x := s (ix b (i+1)) - (b : ℝ) * s (ix b i)
  let y := w (ix b (i+1)) - (b : ℝ) * w (ix b i)
  have hxy : (s+w) (ix b (i+1)) - (b : ℝ) * (s+w) (ix b i) = x + y := by
    dsimp only [x, y, Pi.add_apply]
    ring
  have hy : |y| ≤ δ + b * δ := by
    apply (abs_sub _ _).trans
    rw [abs_mul, Nat.abs_cast]
    exact add_le_add (hw _) (mul_le_mul_of_nonneg_left (hw _) (Nat.cast_nonneg _))
  unfold defct nd
  rw [hxy]
  apply (round_le x (round (x+y))).trans
  rw [show x - (round (x+y) : ℝ) = x+y - (round (x+y) : ℝ) - y by ring]
  exact (abs_sub _ _).trans (add_le_add le_rfl hy)

lemma nonresonant_near (hd : Decay) {s : Ang} (hs : ¬ Resonant s)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ L : Len, Fit m L →
      ∀ w : Ang, Near m M w → -ε ≤ (phi m L (s + w)).re := by
  unfold Resonant at hs
  push Not at hs
  obtain ⟨b, hb, i, hi, h⟩ := hs
  have hp : 0 < defct s b i / 2 :=
    half_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h))
  have ht : Tendsto (fun m : ℕ => M / Real.sqrt (m : ℝ) +
      b * (M / Real.sqrt (m : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using (shift_limit M).add
      ((shift_limit M).const_mul (b : ℝ))
  obtain ⟨C, c, hC, hc, hdecay⟩ := hd
  have ht' : Tendsto (fun m : ℕ => c * (m : ℝ) * (defct s b i / 2)^2)
      atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc).atTop_mul_const (pow_pos hp _)
  have hg : Tendsto (fun m : ℕ =>
      C * Real.exp (-(c * (m : ℝ) * (defct s b i / 2)^2))) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht').const_mul C
  filter_upwards [hdecay, ht.eventually_le_const hp, hg.eventually_le_const hε]
    with m hm hδ hg' L hL w hw
  have hl : defct s b i / 2 ≤ defct (s+w) b i := by
    linarith only [hδ, defct_change s w b i (shift_bound hL.pos hw)]
  apply small_re
  apply (hm L hL _ b hb i hi).trans
  apply le_trans _ hg'
  gcongr

theorem near : Central → Decay → GridNear := by
  intro hc hd M ε hM hε
  have h : ∀ᶠ m : ℕ in atTop, ∀ r : RIndex, ∀ L : Len, Fit m L →
      ∀ w : Ang, Near m M w → -ε ≤ (phi m L (rho r + w)).re := by
    rw [eventually_all]
    intro r
    by_cases hs : Resonant (rho r)
    · exact resonant_near hc hs hM hε
    · exact nonresonant_near hd hs M hε
  filter_upwards [h] with m hm L hL r w hw
  exact hm r L hL w hw

end
end DM.DRes

/- 13. The central box dominates the Gaussian tail -/

namespace DM.DTail
open Finset Filter
noncomputable section

lemma mem_grid {n : ℕ} {t : ZVec} :
    t ∈ grid n ↔ ∀ j, -(n : ℤ) ≤ t j ∧ t j < (n : ℤ) := by
  simp only [grid, Fintype.mem_piFinset, mem_Ico]

lemma grid_mono : Monotone grid := by
  intro a b hab t ht
  rw [mem_grid] at ht ⊢
  intro j
  have := ht j
  omega

lemma grid_card (n : ℕ) : (#(grid n) : ℝ) = (2 * (n : ℝ)) ^ 10 := by
  have h : # (Ico (-(n : ℤ)) (n : ℤ)) = n + n := by rw [Int.card_Ico]; omega
  simp [grid, Fintype.card_piFinset, h, two_mul]

lemma grid_scale (k n : ℕ) :
    (#(grid (k * n)) : ℝ) = (#(grid n) : ℝ) * (k : ℝ) ^ 10 := by
  rw [grid_card, grid_card, Nat.cast_mul, ← mul_pow, mul_comm (k : ℝ), mul_assoc]

lemma near_box {m n k : ℕ} (hm : 0 < m)
    (hn : (n : ℝ) ≤ 2520 * Real.sqrt m) {t : ZVec} (ht : t ∈ grid (k * n)) :
    Near m k (shift m t) := by
  intro j
  obtain ⟨h₁, h₂⟩ := mem_grid.mp ht j
  have htj : |(t j : ℝ)| ≤ (k : ℝ) * n := by
    exact_mod_cast abs_le.mpr ⟨h₁, h₂.le⟩
  rw [shift, abs_div, abs_of_pos (by positivity : 0 < 2520 * (m : ℝ)),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (k * (2520 * Real.sqrt m)) * Real.sqrt m :=
      mul_le_mul_of_nonneg_right
        (htj.trans (mul_le_mul_of_nonneg_left hn (by positivity))) (by positivity)
    _ = _ := by rw [mul_assoc, mul_assoc, Real.mul_self_sqrt (by positivity)]

lemma far_box {m n k : ℕ} (hm : 0 < m) (hn : Real.sqrt m ≤ (n : ℝ))
    (hk : 2 ≤ k) {t : ZVec} (ht : t ∉ grid (k * n)) :
    ∃ j, (k : ℝ) + 1 ≤ (t j : ℝ) ^ 2 / m := by
  rw [mem_grid] at ht
  push Not at ht
  obtain ⟨j, hj⟩ := ht
  have htj : (k : ℝ) * n ≤ |(t j : ℝ)| := by
    have : ((k * n : ℕ) : ℤ) ≤ |t j| := by rw [le_abs]; omega
    exact_mod_cast this
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨j, (le_div_iff₀ (by positivity)).mpr ?_⟩
  calc
    _ ≤ (k : ℝ) ^ 2 * m := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = ((k : ℝ) * Real.sqrt m) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ ≤ |(t j : ℝ)| ^ 2 := pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left hn (by positivity)).trans htj) 2
    _ = _ := sq_abs _

-- On shell k ≥ 2, Gaussian decay implies exponential decay at k + 1.
def weight (c : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ 10 * Real.exp (-c * ((k : ℝ) + 1))

lemma cutoff {c a : ℝ} (B : ℝ) (hc : 0 < c) (ha : 0 < a) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ m : ℕ, ∑ k ∈ Ico M m, B * weight c k < a := by
  have hs : Summable (fun k => B * weight c k) := by
    apply Summable.mul_left
    unfold weight
    simpa using
      (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul 10 hc)
  obtain ⟨s, hs⟩ := summable_iff_vanishing.mp hs _ (Iio_mem_nhds ha)
  refine ⟨s.sup id + 2, by omega, fun m => hs (Ico _ m) ?_⟩
  rw [Finset.disjoint_left]
  intro k hk hks
  have hk' := (mem_Ico.mp hk).1
  have : k ≤ s.sup id := le_sup (f := id) hks
  omega

-- Telescope over nested cubes, always restricting to shifts on the original grid.
lemma shell_bound {m n M : ℕ} (hn : 0 < n) (hm : M ≤ m)
    {f : ZVec → ℝ} {B c : ℝ} (hB : 0 ≤ B)
    (hfar : ∀ k ≥ M, ∀ t ∈ grid m, t ∉ grid (k * n) →
      -(B * Real.exp (-c * ((k : ℝ) + 1))) ≤ f t) :
    -(#(grid n) : ℝ) * (∑ k ∈ Ico M m, B * weight c k) ≤
      (∑ t ∈ grid m, f t) - ∑ t ∈ grid (M * n) ∩ grid m, f t := by
  let S (k : ℕ) := grid (k * n) ∩ grid m
  let F (k : ℕ) := ∑ t ∈ S k, f t
  have hend : F m = ∑ t ∈ grid m, f t := by
    have he : S m = grid m := inter_eq_right.mpr (grid_mono (Nat.le_mul_of_pos_right _ hn))
    unfold F
    rw [he]
  rw [← hend, mul_sum]
  change _ ≤ F m - F M
  rw [← sum_Ico_sub F hm]
  apply sum_le_sum
  intro k hk
  have hsub : S k ⊆ S (k + 1) :=
    inter_subset_inter (grid_mono (Nat.mul_le_mul_right _ (Nat.le_succ k))) (fun _ h => h)
  have hsize : (#(S (k + 1) \ S k) : ℝ) ≤ #(grid ((k + 1) * n)) :=
    Nat.cast_le.mpr (card_le_card (sdiff_subset.trans inter_subset_left))
  let E := B * Real.exp (-c * ((k : ℝ) + 1))
  unfold F
  rw [← sum_sdiff_eq_sub hsub]
  calc
    _ = (#(grid ((k + 1) * n)) : ℝ) * (-E) := by
      rw [grid_scale, Nat.cast_add, Nat.cast_one]
      unfold weight E
      ring
    _ ≤ (#(S (k + 1) \ S k) : ℝ) * (-E) :=
      mul_le_mul_of_nonpos_right hsize (neg_nonpos.mpr (by unfold E; positivity))
    _ = ∑ _ ∈ S (k + 1) \ S k, -E := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro t ht
      obtain ⟨ht₁, ht₂⟩ := mem_sdiff.mp ht
      have htm := (mem_inter.mp ht₁).2
      exact hfar k (mem_Ico.mp hk).1 t htm (fun h => ht₂ (mem_inter.mpr ⟨h, htm⟩))

lemma sum_pos_of_boxes {m n M : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hM : 0 < M)
    (hm : M ≤ m) {f : ZVec → ℝ} {d a B c : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hmain : ∀ t ∈ grid n, d ≤ f t + a)
    (hnear : ∀ t ∈ grid (M * n), 0 ≤ f t + a)
    (hfar : ∀ k ≥ M, ∀ t ∈ grid m, t ∉ grid (k * n) →
      -(B * Real.exp (-c * ((k : ℝ) + 1))) ≤ f t)
    (hbudget : (M : ℝ) ^ 10 * a + (∑ k ∈ Ico M m, B * weight c k) < d) :
    0 < ∑ t ∈ grid m, f t := by
  have hs : grid n ⊆ grid (M * n) ∩ grid m :=
    subset_inter (grid_mono (Nat.le_mul_of_pos_left _ hM)) (grid_mono hnm)
  have core : (#(grid n) : ℝ) * d ≤
      (∑ t ∈ grid (M * n) ∩ grid m, f t) + (#(grid n) : ℝ) * ((M : ℝ) ^ 10 * a) := by
    calc
      _ = ∑ _ ∈ grid n, d := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ grid n, (f t + a) := sum_le_sum hmain
      _ ≤ ∑ t ∈ grid (M * n) ∩ grid m, (f t + a) :=
        sum_le_sum_of_subset_of_nonneg hs (fun t ht _ => hnear t (mem_inter.mp ht).1)
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_assoc, ← grid_scale]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_left)) ha)
  have tail := shell_bound hn hm hB hfar
  have vol : 0 < (#(grid n) : ℝ) := by rw [grid_card]; positivity
  have gain := mul_lt_mul_of_pos_left hbudget vol
  rw [mul_add] at gain
  rw [neg_mul] at tail
  linarith only [core, tail, gain]

lemma lift_lower {α : Type*} [Fintype α] (f : α → ℝ) {a : ℝ} (h : ∀ i, -a ≤ f i) :
    0 ≤ (∑ i, f i) + (Fintype.card α : ℝ) * a ∧
    ∀ i, f i + a ≤ (∑ j, f j) + (Fintype.card α : ℝ) * a := by
  have hpos : ∀ i ∈ (univ : Finset α), 0 ≤ f i + a :=
    fun i _ => neg_le_iff_add_nonneg.mp (h i)
  have he : (∑ i, f i) + (Fintype.card α : ℝ) * a = ∑ i, (f i + a) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ]
  rw [he]
  exact ⟨sum_nonneg hpos, fun i => single_le_sum hpos (mem_univ i)⟩

lemma re_lower {m n k : ℕ} (hm : 0 < m) (hn : Real.sqrt m ≤ (n : ℝ)) (hk : 2 ≤ k)
    {t : ZVec} (ht : t ∉ grid (k * n)) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) {z : ℂ}
    (h : ∀ j, ‖z‖ ≤ C * Real.exp (-(c * (t j : ℝ) ^ 2 / m))) :
    -(C * Real.exp (-c * ((k : ℝ) + 1))) ≤ z.re := by
  obtain ⟨j, hj⟩ := far_box hm hn hk ht
  apply neg_le.mpr
  refine ((neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans (h j))).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  rw [mul_div_assoc, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hj hc.le)

theorem positive : Central → GridNear → GridDecay →
    ∀ᶠ m : ℕ in atTop, ∀ L : Len, Fit m L → GridPos m L := by
  intro Hcentral Hnear Hdecay
  obtain ⟨d, hd, cen⟩ := Hcentral 1 zero_lt_one
  obtain ⟨C, c, hC, hc, dec⟩ := Hdecay
  let N : ℝ := Fintype.card RIndex
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨M, hM, hcut⟩ := cutoff (N * C) hc (half_pos hd)
  have hMpos : 0 < M := by omega
  let ε := d / 2 / ((M : ℝ) ^ 10 * N)
  have hε : 0 < ε := by positivity
  specialize Hnear M ε (by positivity) hε
  filter_upwards [cen, Hnear, dec, eventually_ge_atTop M] with m hcen hnear hdec hMm
  intro L hL
  have hm : 0 < m := hL.pos
  have hmr : 1 ≤ (m : ℝ) := by exact_mod_cast hL.pos
  let n := ⌈Real.sqrt m⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hnm : n ≤ m :=
    Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  have hlo : Real.sqrt m ≤ (n : ℝ) := Nat.le_ceil _
  have hhi : (n : ℝ) ≤ 2520 * Real.sqrt m := by
    refine (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans ?_
    linarith only [Real.one_le_sqrt.mpr hmr]
  let f (t : ZVec) (r : RIndex) := (phi m L (rho r + shift m t)).re
  have inside : ∀ t ∈ grid (M * n), ∀ r, -ε ≤ f t r :=
    fun t ht r => hnear L hL r _ (near_box hm hhi ht)
  have main : ∀ t ∈ grid n, d ≤ (∑ r, f t r) + N * ε := by
    intro t ht
    have ht' := grid_mono (Nat.le_mul_of_pos_left n hMpos) ht
    refine le_trans ?_ ((lift_lower (f t) (inside t ht')).2 0)
    have hzero : rho (0 : RIndex) = 0 := by ext j; simp [rho]
    unfold f
    rw [hzero, zero_add]
    refine le_add_of_le_of_nonneg (hcen L hL _ ?_) hε.le
    have ht₁ : t ∈ grid (1 * n) := by simpa using ht
    simpa only [Nat.cast_one] using near_box hm hhi ht₁
  unfold GridPos
  rw [sum_comm]
  refine sum_pos_of_boxes hn hnm hMpos hMm (f := fun t => ∑ r, f t r)
    (a := N * ε) (B := N * C) (c := c) (by positivity) (by positivity) main
    (fun t ht => (lift_lower (f t) (inside t ht)).1) ?_ ?_
  · intro k hk t ht hout
    rw [mul_assoc, neg_le_iff_add_nonneg]
    exact (lift_lower (f t) (fun r =>
      re_lower hm hlo (hM.trans hk) hout hC hc (hdec L hL r t ht))).1
  · have he : (M : ℝ) ^ 10 * (N * ε) = d / 2 := by
      unfold ε
      rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
    rw [he]
    linarith only [hcut m]

end
end DM.DTail

/- 14. Digit blocks and the moment estimates used below -/

namespace DM
open Finset Filter
noncomputable section

abbrev Digit := ℕ × ℕ
abbrev Digits := Finset Digit

def digs (L : Len) : Digits :=
  bases.biUnion fun b => (range (L b)).image fun i => (b,i)

def per (d : Digit) : ℕ := d.1 ^ (d.2 + 1)

def xc (d : Digit) (n : ℕ) : ℝ := cent d.1 d.2 n

def wt (w : Ang) (d : Digit) : ℝ := w (ix d.1 d.2)

def valD (D : Digits) (w : Ang) (n : ℕ) : ℝ :=
  ∑ d ∈ D, wt w d * xc d n

def varD (d : Digit) : ℝ := rav d.1 fun i => ((i : ℝ) - ((d.1 : ℝ)-1)/2)^2

def varB (D : Digits) (w : Ang) : ℝ := ∑ d ∈ D, wt w d ^ 2 * varD d

def phB (m : ℕ) (D : Digits) (w : Ang) : ℂ :=
  cav (T m) fun n => e (valD D w (2*T m+n))

def moment (d f : Digit) (W a : ℕ) : ℝ :=
  rav W fun n => xc d (a+n) * xc f (a+n)

def separated (d f : Digit) (F : ℕ) : Prop :=
  d.2 + F ≤ f.2 ∨ f.2 + F ≤ d.2

def Strong (d f : Digit) (H : ℕ) (ε : ℝ) : Prop :=
  ∃ W a : ℕ, H * max (per d) (per f) ≤ W ∧ ε < |moment d f W a|

def NearRat : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∃ H : ℕ,
    ∀ d f : Digit, d.1 ∈ bases → f.1 ∈ bases →
    Strong d f H ε → ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ nd ((q:ℝ) * per d / per f) < δ

def Sparse : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ F : ℕ, ∃ H : ℕ,
    ∃ cl : Digit → Digit → ℕ, ∀ d f : Digit, d.1 ∈ bases → f.1 ∈ bases → d.1 ≠ f.1 →
      per d ≤ per f → per f ≤ A * per d → Strong d f H ε →
      cl d f < K ∧ ∀ d' f' : Digit, d'.1 = d.1 → f'.1 = f.1 →
        per d' ≤ per f' → per f' ≤ A * per d' → Strong d' f' H ε →
        cl d f = cl d' f' → (d = d' ∧ f = f') ∨ separated d d' F

def Far : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ d f : Digit, d.1 ∈ bases → f.1 ∈ bases → per d ≤ per f →
    ∀ W a : ℕ, 0 < W →
    |moment d f W a| ≤ C * ((per d : ℝ) / per f + (per d : ℝ) / W)

def Cross : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℕ in atTop, ∀ m : ℕ, s^8 ≤ m → m ≤ 256*s^8 →
    ∀ L : Len, Fit m L → ∃ E : Digit → Digit → ℝ,
      (∀ d f, 0 ≤ E d f) ∧
      (∑ d ∈ digs L, ∑ f ∈ digs L, E d f) ≤ ε * m ∧
      ∀ d ∈ digs L, ∀ f ∈ digs L, d.1 ≠ f.1 → ∀ W a : ℕ,
        2^s * max (per d) (per f) ≤ W → |moment d f W a| ≤ E d f

def SingleMom : Prop :=
  (∀ d : Digit, d.1 ∈ bases → ∀ n : ℕ, |xc d n| ≤ 7) ∧
  (∀ d : Digit, d.1 ∈ bases → 0 ≤ varD d ∧ varD d ≤ 49) ∧
  (∀ d : Digit, d.1 ∈ bases → ∀ W a : ℕ, 0 < W →
    |rav W (fun n => xc d (a+n))| ≤ 100 * (per d : ℝ) / W) ∧
  (∀ d f : Digit, d.1 ∈ bases → d.1 = f.1 → ∀ W a : ℕ, 0 < W →
    |moment d f W a - (if d = f then varD d else 0)| ≤
      1000 * (max (per d) (per f) : ℕ) / (W : ℝ)) ∧
  (∀ d f : Digit, d.1 ∈ bases → d.1 = f.1 → ∀ N : ℕ, max (per d) (per f) ∣ N →
    0 < N → moment d f N 0 = if d = f then varD d else 0)

structure Layout (m : ℕ) (L : Len) (s : ℕ) where
  k : ℕ
  B : ℕ → Digits
  W : ℕ → ℕ
  lower : s^8 ≤ m
  upper : m ≤ 256*s^8
  count : k ≤ 13*m
  sub : ∀ i < k, B i ⊆ digs L
  disj : ∀ i < k, ∀ j < k, i ≠ j → Disjoint (B i) (B j)
  card : ∀ i < k, (B i).card ≤ 5*s^2
  lost : (digs L \ (range k).biUnion B).card ≤ 100000*s^7
  pos : ∀ i < k, 0 < W i
  high : ∀ i < k, 2^s * W i ≤ T m
  low : ∀ i < k, ∀ d ∈ B i, 2^s * per d ≤ W i
  gap : ∀ i < k, ∀ j < k, i < j → ∀ d ∈ B j, 2^s * W i ≤ per d

def Arrange : Prop :=
  ∀ S : ℕ, ∀ᶠ m : ℕ in atTop, ∀ L : Len, Fit m L → ∃ s : ℕ, S ≤ s ∧ Nonempty (Layout m L s)

def phaseAvg (D : Digits) (w : Ang) (W a : ℕ) : ℂ :=
  cav W fun n => e (valD D w (a+n))

def LocalMom : Prop :=
  ∀ M ε : ℝ, 0 < M → 0 < ε → ∀ᶠ s : ℕ in atTop,
  ∀ m : ℕ, ∀ L : Len, Fit m L → ∀ p : Layout m L s, ∀ w : Ang, Near m M w →
    ∃ E : ℕ → ℝ, (∀ i < p.k, 0 ≤ E i) ∧ (∑ i ∈ range p.k, E i) ≤ ε ∧
      (∀ i < p.k, ∀ a : ℕ,
        |rav (p.W i) (fun n => valD (p.B i) w (a+n))| +
        |rav (p.W i) (fun n => valD (p.B i) w (a+n)^2) - varB (p.B i) w| ≤ E i)

def Discard : Prop :=
  ∀ M ε : ℝ, 0 < M → 0 < ε → ∀ᶠ s : ℕ in atTop,
  ∀ m : ℕ, ∀ L : Len, Fit m L → ∀ p : Layout m L s, ∀ w : Ang, Near m M w →
    ‖phi m L w - phB m ((range p.k).biUnion p.B) w‖ ≤ ε

def blockFactor (D : Digits) (w : Ang) : ℝ :=
  1 - 2 * Real.pi ^ 2 * varB D w

def Taylor : Prop :=
  ∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℕ in atTop,
  ∀ m : ℕ, ∀ L : Len, Fit m L → ∀ p : Layout m L s, ∀ w : Ang, Near m M w →
    (∀ i < p.k, 0 ≤ blockFactor (p.B i) w ∧ blockFactor (p.B i) w ≤ 1) ∧
    δ ≤ ∏ i ∈ range p.k, blockFactor (p.B i) w ∧
    ∃ E : ℕ → ℝ, (∀ i < p.k, 0 ≤ E i) ∧ (∑ i ∈ range p.k, E i) ≤ ε ∧
      (∀ i < p.k, ∀ a : ℕ, ‖phaseAvg (p.B i) w (p.W i) a - (blockFactor (p.B i) w : ℂ)‖ ≤ E i)

def Telescope : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℕ in atTop,
  ∀ m : ℕ, ∀ L : Len, Fit m L → ∀ p : Layout m L s, ∀ w : Ang,
  (∀ i < p.k, 0 ≤ blockFactor (p.B i) w ∧ blockFactor (p.B i) w ≤ 1) →
  ∀ E : ℕ → ℝ, (∀ i < p.k, 0 ≤ E i) → (∑ i ∈ range p.k, E i) ≤ ε →
  (∀ i < p.k, ∀ a : ℕ, ‖phaseAvg (p.B i) w (p.W i) a - (blockFactor (p.B i) w : ℂ)‖ ≤ E i) →
  ‖phB m ((range p.k).biUnion p.B) w -
    ((∏ i ∈ range p.k, blockFactor (p.B i) w : ℝ) : ℂ)‖ ≤ 2*ε

end
end DM

/- 15. Size and weight estimates -/

namespace DM
open Finset Filter
noncomputable section

lemma b_bounds {b : ℕ} (h : b ∈ bases) : 2 ≤ b ∧ b ≤ 7 := by
  simp [bases] at h
  omega

lemma per_pos {d : Digit} (h : d.1 ∈ bases) : 0 < per d :=
  pow_pos (by have := b_bounds h; omega) _

lemma mem_digs {L : Len} {d : Digit} : d ∈ digs L ↔ d.1 ∈ bases ∧ d.2 < L d.1 := by
  rcases d with ⟨b,i⟩
  simp [digs]

lemma card_digs {m : ℕ} {L : Len} (hf : Fit m L) : (digs L).card ≤ 65*m := by
  unfold digs
  apply le_trans card_biUnion_le
  apply le_trans (b := ∑ _b ∈ bases, (12*m+1))
  · exact sum_le_sum fun b hb => card_image_le.trans ((card_range _).le.trans (hf.size b hb))
  · rw [sum_const, show bases.card = 5 by decide, smul_eq_mul]
    have := hf.pos
    omega

lemma wt_bd {m : ℕ} {L : Len} (hf : Fit m L) {M : ℝ} {w : Ang}
    (hw : Near m M w) (d : Digit) : |wt w d| ≤ M / Real.sqrt m := by
  have hm := hf.pos
  exact (le_div_iff₀ (by positivity : 0 < Real.sqrt m)).mpr (hw _)

lemma wt_sq_bd {m : ℕ} {L : Len} (hf : Fit m L) {M : ℝ} {w : Ang}
    (hw : Near m M w) (d : Digit) : wt w d ^ 2 ≤ M^2 / (m:ℝ) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (wt_bd hf hw d) 2
  rwa [sq_abs, div_pow, Real.sq_sqrt (by positivity)] at h

lemma poly_small (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, (s:ℝ)^k / 2^s ≤ ε := by
  exact ((tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds he)).mono fun _ h => le_of_lt h

end
end DM

/- 16. A partition with small gaps and a small omitted set -/

namespace DM.DLayout
open Finset Filter

def level (d : Digit) := Nat.log 2 (per d - 1)

lemma bounds {d : Digit} (hd : d.1 ∈ bases) :
    2 ^ level d < per d ∧ per d ≤ 2 ^ (level d + 1) := by
  have hp : 1 < per d := Nat.one_lt_pow (Nat.succ_ne_zero _) (b_bounds hd).1
  unfold level
  have := Nat.pow_log_le_self 2 (show per d - 1 ≠ 0 by omega)
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (per d - 1)
  omega

lemma strict {b : ℕ} (hb : b ∈ bases) : StrictMono fun i => level (b,i) := by
  intro i j hij
  have hi := (bounds (d := (b,i)) hb).1
  have hj := (bounds (d := (b,j)) hb).2
  have hb2 := (b_bounds hb).1
  have h : 2 * per (b,i) ≤ per (b,j) := by
    refine (Nat.mul_le_mul_right (per (b,i)) hb2).trans ?_
    change b * b^(i+1) ≤ b^(j+1)
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hij)
  by_contra! hle
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  rw [pow_succ] at hj
  omega

lemma card_bound {D : Digits} (I : Finset ℕ)
    (h : ∀ d ∈ D, d.1 ∈ bases ∧ level d ∈ I) : D.card ≤ 5 * I.card := by
  rw [← show bases.card = 5 by decide, ← card_product]
  refine card_le_card_of_injOn (fun d => (d.1, level d)) (fun d hd => mem_product.mpr (h d hd)) ?_
  rintro ⟨b,i⟩ hi ⟨c,j⟩ hj he
  obtain ⟨hbc, he⟩ := Prod.mk.inj he
  change b = c at hbc
  subst c
  exact congrArg (fun n => (b,n)) ((strict (h _ hi).1).injective he)

lemma level_lt {m : ℕ} {L : Len} (hf : Fit m L) {d : Digit} (hd : d ∈ digs L) :
    level d < 12*m - 2 + 3 := by
  obtain ⟨hb, hi⟩ := mem_digs.mp hd
  have h := (bounds hb).1
  have hp : per d ≤ 6 * 2^(12*m - 2) :=
    (Nat.pow_le_pow_right (by have := (b_bounds hb).1; omega : 0 < d.1) hi).trans (hf.low _ hb)
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add, show (2:ℕ)^3 = 8 by decide]
  omega

lemma loss {s N : ℕ} (hs : 0 < s) (hN : N ≤ 3072*s^8) :
    5 * (N + 3 - N / (s^2+2*s) * s^2) ≤ 100000*s^7 := by
  let k := N / (s^2+2*s)
  change 5 * (N + 3 - k*s^2) ≤ 100000*s^7
  have hks : k*s ≤ 3072*s^7 := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [mul_assoc, ← sq, mul_assoc, ← pow_succ]
    exact ((Nat.mul_le_mul_left k (Nat.le_add_right _ (2*s))).trans
      (Nat.div_mul_le_self N (s^2+2*s))).trans hN
  have hr : N < k*(s^2+2*s)+(s^2+2*s) := Nat.lt_div_mul_add (by positivity)
  rw [mul_add, mul_left_comm k 2] at hr
  have := Nat.pow_le_pow_right hs (by decide : 2 ≤ 7)
  have := Nat.le_self_pow (by decide : 7 ≠ 0) s
  omega

theorem arrange : Arrange := by
  intro S
  filter_upwards [eventually_ge_atTop (S^8)] with m hm
  intro L hf
  let s := Nat.nthRoot 8 m
  have hs : 0 < s := (Nat.le_nthRoot_iff (by decide : 8 ≠ 0)).mpr (by simpa using hf.pos)
  have hu : m ≤ 256*s^8 := by
    refine (Nat.lt_pow_nthRoot_add_one (by decide : 8 ≠ 0) m).le.trans ?_
    calc
      (s+1)^8 ≤ (2*s)^8 := Nat.pow_le_pow_left (by omega) _
      _ = 256*s^8 := by rw [mul_pow]; rfl
  let N := 12*m - 2
  let r := s^2 + 2*s
  let k := N / r
  let A := fun i => Ico (i*r) (i*r+s^2)
  let B := fun i => (digs L).filter fun d => level d ∈ A i
  let W := fun i => 2^(i*r+s^2+s)
  have hcap : k*r ≤ N := Nat.div_mul_le_self N r
  have step {i j : ℕ} (h : i < j) : i*r+s^2+2*s ≤ j*r := by
    rw [add_assoc, show s^2 + 2*s = r from rfl, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right r h
  have hw (i : ℕ) : 2^s * W i = 2^(i*r+s^2+2*s) := by
    dsimp [W]
    rw [← pow_add]
    congr 1
    omega
  have dis {i j : ℕ} (h : i ≠ j) : Disjoint (A i) (A j) := by
    refine disjoint_left.mpr fun x hi hj => ?_
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    obtain ⟨h3,h4⟩ := mem_Ico.mp hj
    rcases lt_or_gt_of_ne h with h|h <;> have := step h <;> omega
  have ca (i : ℕ) : (A i).card = s^2 := by simp [A, Nat.card_Ico]
  refine ⟨s, (Nat.le_nthRoot_iff (by decide : 8 ≠ 0)).mpr hm, ⟨{
    k := k
    B := B
    W := W
    lower := Nat.pow_nthRoot_le (Or.inl (by decide))
    upper := hu
    count := (Nat.div_le_self N r).trans (by unfold N; omega)
    sub := fun i _ => filter_subset _ _
    disj := ?_
    card := ?_
    lost := ?_
    pos := fun i _ => Nat.two_pow_pos _
    high := ?_
    low := ?_
    gap := ?_
  }⟩⟩
  · intro i _ j _ h
    exact disjoint_left.mpr fun d hi hj =>
      disjoint_left.mp (dis h) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · intro i _
    rw [← ca i]
    apply card_bound
    intro d hd
    obtain ⟨hd,hx⟩ := mem_filter.mp hd
    exact ⟨(mem_digs.mp hd).1,hx⟩
  · have sub : (range k).biUnion A ⊆ range (N+3) := by
      intro x hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      have := (step (mem_range.mp hi)).trans hcap
      have := (mem_Ico.mp hx).2
      exact mem_range.mpr (by omega)
    refine (card_bound (range (N+3) \ (range k).biUnion A) ?_).trans ?_
    · intro d hd
      obtain ⟨hd,hm⟩ := mem_sdiff.mp hd
      refine ⟨(mem_digs.mp hd).1, mem_sdiff.mpr ⟨mem_range.mpr (level_lt hf hd), ?_⟩⟩
      intro hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      exact hm (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hd,hx⟩⟩)
    · rw [card_sdiff_of_subset sub, card_range, card_biUnion (fun _ _ _ _ h => dis h)]
      simp only [ca, sum_const, card_range, smul_eq_mul]
      exact loss hs (show N ≤ 3072*s^8 by unfold N; omega)
  · intro i hi
    rw [hw]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) ((step hi).trans hcap)
  · intro i _ d hd
    obtain ⟨hd,hx⟩ := mem_filter.mp hd
    have h := (bounds (mem_digs.mp hd).1).2
    dsimp [W]
    rw [add_comm (i*r+s^2), pow_add]
    exact Nat.mul_le_mul_left _ (h.trans (Nat.pow_le_pow_right (by decide) (mem_Ico.mp hx).2))
  · intro i _ j _ hij d hd
    obtain ⟨hd,hx⟩ := mem_filter.mp hd
    rw [hw]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) ((step hij).trans (mem_Ico.mp hx).1)).trans
      (bounds (mem_digs.mp hd).1).1.le

end DM.DLayout

/- 17. Means and orthogonality in one base -/

namespace DM.DOrtho
open Finset Function
noncomputable section

def ctr (b j : ℕ) : ℝ := (j : ℝ) - ((b : ℝ) - 1) / 2

lemma bpos {b : ℕ} (h : b ∈ bases) : 0 < b := by
  have := b_bounds h
  omega

lemma ctr_abs {b j : ℕ} (h : b ∈ bases) (hj : j < b) : |ctr b j| ≤ 7 := by
  have hb : (b : ℝ) ≤ 7 := by exact_mod_cast (b_bounds h).2
  have hj' : (j : ℝ) < b := by exact_mod_cast hj
  unfold ctr
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]

lemma xc_abs {d : Digit} (h : d.1 ∈ bases) (n : ℕ) : |xc d n| ≤ 7 :=
  ctr_abs h (Nat.mod_lt _ (bpos h))

lemma var_bd {d : Digit} (h : d.1 ∈ bases) : 0 ≤ varD d ∧ varD d ≤ 49 := by
  unfold varD rav
  constructor
  · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  · rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr (bpos h))]
    have ht (j) (hj : j ∈ range d.1) : ctr d.1 j ^ 2 ≤ 49 := by
      have t := pow_le_pow_left₀ (abs_nonneg _) (ctr_abs h (mem_range.mp hj)) 2
      norm_num [sq_abs] at t
      exact t
    simpa only [ctr, card_range, nsmul_eq_mul] using sum_le_card_nsmul _ _ _ ht

lemma ctr_sum {b : ℕ} (hb : 0 < b) : ∑ j ∈ range b, ctr b j = 0 := by
  have t := congrArg (Nat.cast (R := ℝ)) (sum_range_id_mul_two b)
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_sub hb, Nat.cast_one, Nat.cast_ofNat] at t
  simp only [ctr, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  linarith

lemma periodic {b i : ℕ} (hb : 0 < b) : Periodic (xc (b,i)) (per (b,i)) := by
  intro n
  simp only [per, xc, cent, dig, pow_succ, Nat.add_mul_div_left _ _ (Nat.pow_pos hb),
    Nat.add_mod_right]

lemma longer {f : ℕ → ℝ} {p q : ℕ} (h : Periodic f p) (hd : p ∣ q) : Periodic f q := by
  obtain ⟨k, rfl⟩ := hd
  simpa only [smul_eq_mul, mul_comm k] using h.nsmul k

lemma blocks (f : ℕ → ℝ) (q k : ℕ) :
    ∑ n ∈ range (q*k), f n = ∑ j ∈ range k, ∑ r ∈ range q, f (q*j+r) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ k]

-- The lower digits repeat on every block where the upper digit is constant.
lemma factor {b i : ℕ} (hb : 0 < b) (F : ℝ → ℝ) {g : ℕ → ℝ} (hg : Periodic g (b^i)) :
    ∑ n ∈ range (per (b,i)), F (xc (b,i) n) * g n =
      (∑ j ∈ range b, F (ctr b j)) * ∑ r ∈ range (b^i), g r := by
  simp only [per, pow_succ, blocks, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have ht := hg.nsmul j r
  rw [smul_eq_mul, mul_comm j, add_comm] at ht
  rw [ht]
  simp only [xc, cent, dig, ctr, Nat.mul_add_div (Nat.pow_pos hb),
    Nat.div_eq_of_lt (mem_range.mp hr), add_zero, Nat.mod_eq_of_lt (mem_range.mp hj)]

lemma pair_sum {b : ℕ} (hb : 0 < b) (i j : ℕ) :
    ∑ n ∈ range (max (per (b,i)) (per (b,j))), xc (b,i) n * xc (b,j) n =
      (max (per (b,i)) (per (b,j)) : ℕ) * (if (b,i) = (b,j) then varD (b,i) else 0) := by
  have off (r s : ℕ) (h : r < s) :
      ∑ n ∈ range (per (b,s)), xc (b,s) n * xc (b,r) n = 0 := by
    simpa only [id_eq, ctr_sum hb, zero_mul] using
      factor (i := s) hb id (longer (periodic (i := r) hb) (pow_dvd_pow b h))
  have mono {r s : ℕ} (h : r ≤ s) : per (b,r) ≤ per (b,s) :=
    Nat.pow_le_pow_right hb (Nat.succ_le_succ h)
  rcases lt_trichotomy i j with h | rfl | h
  · rw [max_eq_right (mono h.le)]
    simpa [h.ne, mul_comm] using off i j h
  · rw [max_self, if_pos rfl]
    have ht := factor (i := i) hb (fun x => x^2) (g := fun _ => 1) (fun _ => rfl)
    simp only [mul_one, sum_const, card_range, nsmul_eq_mul] at ht
    simp_rw [← sq, ht]
    simp only [per, pow_succ, Nat.cast_mul, varD, rav, ctr]
    rw [mul_assoc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hb.ne'), mul_comm]
  · rw [max_eq_left (mono h.le)]
    simpa [h.ne'] using off j i h

-- A centered periodic sequence has a periodic prefix sum.
lemma rem_sum {p : ℕ} {f : ℕ → ℝ} (hp : Periodic f p)
    (hz : ∑ n ∈ range p, f n = 0) (a W : ℕ) :
    ∑ n ∈ range W, f (a+n) = ∑ n ∈ range (W%p), f (a+n) := by
  have hs : Periodic (fun k => ∑ n ∈ range k, f n) p := by
    intro k
    dsimp only
    rw [add_comm k, sum_range_add, hz, zero_add]
    exact sum_congr rfl fun n _ => by rw [add_comm, hp]
  have h := hs.nsmul (W/p) (a + W%p)
  rw [smul_eq_mul, add_assoc, Nat.mod_add_div', sum_range_add, sum_range_add] at h
  exact add_left_cancel h

lemma estimate {p W : ℕ} {f : ℕ → ℝ} {u C : ℝ} (hp : Periodic f p)
    (hs : ∑ n ∈ range p, f n = (p : ℝ) * u) (hb : ∀ n, |f n - u| ≤ C)
    (a : ℕ) (hw : 0 < W) :
    |rav W (fun n => f (a+n)) - u| ≤ C * (W%p : ℕ) / (W : ℝ) := by
  have hf : Periodic (fun n => f n - u) p := hp.comp (· - u)
  have hz : ∑ n ∈ range p, (f n - u) = 0 := by
    rw [sum_sub_distrib, hs, sum_const, card_range, nsmul_eq_mul, sub_self]
  have hw' : (0 : ℝ) < W := Nat.cast_pos.mpr hw
  rw [rav, inv_mul_eq_div, div_sub' hw'.ne', abs_div, abs_of_pos hw']
  apply div_le_div_of_nonneg_right _ hw'.le
  rw [show (W : ℝ) * u = ∑ _ ∈ range W, u by rw [sum_const, card_range, nsmul_eq_mul],
    ← sum_sub_distrib, rem_sum hf hz]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [card_range, nsmul_eq_mul, mul_comm C] using
    sum_le_card_nsmul (range (W%p)) (fun n => |f (a+n) - u|) C (fun _ _ => hb _)

lemma pair_estimate (d f : Digit) (hd : d.1 ∈ bases) (he : d.1 = f.1)
    (W a : ℕ) (hw : 0 < W) :
    |moment d f W a - (if d = f then varD d else 0)| ≤
      1000 * (W % max (per d) (per f) : ℕ) / (W : ℝ) := by
  have hf : f.1 ∈ bases := he ▸ hd
  have hs (n : ℕ) : |xc d n * xc f n - (if d = f then varD d else 0)| ≤ 1000 := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have hm := mul_le_mul (xc_abs hd n) (xc_abs hf n) (abs_nonneg _) (by norm_num)
    have hv : |if d = f then varD d else 0| ≤ 49 := by
      split
      · rw [abs_of_nonneg (var_bd hd).1]
        exact (var_bd hd).2
      · norm_num
    exact (add_le_add hm hv).trans (by norm_num)
  obtain ⟨b,i⟩ := d
  obtain ⟨c,j⟩ := f
  change b = c at he
  subst c
  have hb := bpos hd
  have hp : Periodic (fun n => xc (b,i) n * xc (b,j) n) (max (per (b,i)) (per (b,j))) := by
    have hm : Monotone (fun k : ℕ => b ^ k) := fun _ _ => Nat.pow_le_pow_right hb
    rw [show max (per (b,i)) (per (b,j)) = b ^ max (i+1) (j+1) from hm.map_max.symm]
    exact (longer (periodic (i := i) hb) (pow_dvd_pow b (le_max_left ..))).mul
      (longer (periodic (i := j) hb) (pow_dvd_pow b (le_max_right ..)))
  exact estimate hp (pair_sum hb i j) hs a hw

theorem bound : SingleMom := by
  refine ⟨fun _ h => xc_abs h, fun _ h => var_bd h, ?_, ?_, ?_⟩
  · rintro ⟨b,i⟩ h W a hw
    have hb := bpos h
    have hz : ∑ n ∈ range (per (b,i)), xc (b,i) n = (per (b,i) : ℝ) * 0 := by
      simpa only [id_eq, mul_one, ctr_sum hb, zero_mul, mul_zero] using
        factor (i := i) hb id (g := fun _ => 1) (fun _ => rfl)
    have hu (n : ℕ) : |xc (b,i) n - 0| ≤ 100 := by
      rw [sub_zero]
      exact (xc_abs h n).trans (by norm_num)
    have ha := estimate (periodic hb) hz hu a hw
    rw [sub_zero] at ha
    apply ha.trans
    gcongr
    exact (Nat.mod_lt _ (per_pos h)).le
  · intro d f hd he W a hw
    apply (pair_estimate d f hd he W a hw).trans
    gcongr
    exact (Nat.mod_lt _ (lt_of_lt_of_le (per_pos hd) (le_max_left ..))).le
  · intro d f hd he N hN hn
    simpa only [Nat.mod_eq_zero_of_dvd hN, Nat.cast_zero, mul_zero, zero_div,
      abs_nonpos_iff, sub_eq_zero] using pair_estimate d f hd he N 0 hn

end
end DM.DOrtho

/- 18. Summation by parts for well-separated periods -/

namespace DM.DFar
open Finset

lemma variation {f : Digit} (hf : f.1 ∈ bases) (W a : ℕ) :
    ∑ k ∈ range W, |xc f (a+(k+1)) - xc f (a+k)| ≤
      49 * ((W:ℝ) / per f) + 7 := by
  let b := f.1
  let u := b ^ f.2
  let q (k : ℕ) : ℝ := ↑((a+k)/u)
  have hb : 0 < b := by have := b_bounds hf; unfold b; omega
  have hu : 0 < u := pow_pos hb _
  have hq : q W - q 0 ≤ (W : ℝ)/u + 1 := by
    have h1 : (↑((a+W)/u):ℝ) ≤ ↑(a+W)/(u:ℝ) := Nat.cast_div_le
    have h2 : (a : ℝ)/u ≤ ↑(a/u) + 1 := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < u)).2
      exact_mod_cast (show a ≤ (a/u+1)*u by rw [add_mul,one_mul]; exact (Nat.lt_div_mul_add hu).le)
    push_cast at h1
    rw [add_div] at h1
    simp only [q, add_zero]
    linarith
  have hu' : (W:ℝ)/u = b * ((W:ℝ) / per f) := by
    have hp : per f = u * b := pow_succ _ _
    rw [hp, Nat.cast_mul]
    field_simp
  calc
    _ ≤ ∑ k ∈ range W, (b : ℝ) * (q (k+1) - q k) := by
      apply sum_le_sum
      intro k _
      simpa only [xc, b, q, u, ← Nat.add_assoc] using DRes.digit_step hf f.2 (a+k)
    _ = (b:ℝ) * (q W - q 0) := by rw [← mul_sum, sum_range_sub]
    _ ≤ 7 * ((W:ℝ)/u + 1) :=
      mul_le_mul (by exact_mod_cast (b_bounds hf).2) hq
        (by apply sub_nonneg.mpr; unfold q; exact_mod_cast Nat.div_le_div_right (show a+0 ≤ a+W by omega)) (by norm_num)
    _ ≤ _ := by
      rw [hu']
      have h := mul_le_mul_of_nonneg_right (show (b:ℝ) ≤ 7 by exact_mod_cast (b_bounds hf).2)
        (by positivity : 0 ≤ (W:ℝ) / per f)
      linarith

theorem bound : SingleMom → Far := by
  intro hm
  refine ⟨5000, by norm_num, ?_⟩
  intro d f hd hf _ W a hW
  let S (j : ℕ) : ℝ := ∑ k ∈ range j, xc d (a+k)
  let g (j : ℕ) : ℝ := xc f (a+j)
  have hu (j : ℕ) : |S j| ≤ 100 * (per d:ℝ) := by
    rcases eq_or_ne j 0 with h | h
    · simp [S,h]
    have h1 := hm.2.2.1 d hd j a (Nat.pos_of_ne_zero h)
    rw [rav, inv_mul_eq_div, abs_div, Nat.abs_cast] at h1
    exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < j)).mp h1
  have he :
      (∑ k ∈ range W, xc d (a+k) * xc f (a+k)) =
        S W * g W - ∑ k ∈ range W, S (k+1)*(g (k+1)-g k) := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    have hs := sum_range_sub (fun j => S j * g j) W
    rw [show S 0 = 0 by simp [S], zero_mul, sub_zero] at hs
    rw [← hs]
    refine sum_congr rfl fun k _ => ?_
    simp only [S, g, sum_range_succ]
    ring
  rw [moment, rav, inv_mul_eq_div, abs_div, Nat.abs_cast, he]
  have hq : (0:ℝ) < per f := by exact_mod_cast per_pos hf
  have hw : (0:ℝ) < W := by positivity
  apply (div_le_iff₀ hw).mpr
  calc
    _ ≤ |S W * g W| + ∑ k ∈ range W, |S (k+1)*(g (k+1)-g k)| :=
      (abs_sub _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
    _ ≤ 100 * (per d:ℝ) * 7 + 100 * (per d:ℝ) *
        ∑ k ∈ range W, |g (k+1)-g k| := by
      rw [abs_mul, mul_sum]
      refine add_le_add (mul_le_mul (hu W) (hm.1 f hf _) (abs_nonneg _) (by positivity)) ?_
      exact sum_le_sum fun k _ => by rw [abs_mul]; gcongr; exact hu _
    _ ≤ 100 * (per d:ℝ) * 7 + 100 * (per d:ℝ) * (49 * ((W:ℝ) / per f) + 7) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (variation hf W a) (by positivity))
    _ ≤ _ := by
      field_simp
      nlinarith [show (0:ℝ) ≤ per d * (per f:ℝ) by positivity,
        show (0:ℝ) ≤ per d * (W:ℝ) by positivity]

end DM.DFar

/- 19. Large correlations force rational approximation -/

namespace DM.DRat
open Finset
noncomputable section

-- Shifting the argument of a sum costs just the two end intervals.
lemma ends (g : ℕ → ℝ) (W k : ℕ) :
    ∑ n ∈ range W, (g (k+n) - g n) = ∑ n ∈ range k, (g (W+n) - g n) := by
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_range_add_sub_sum_range,
    ← sum_range_add_sub_sum_range, Nat.add_comm k W]
  ring

lemma abs_sum {N : ℕ} (g : ℕ → ℝ) {B : ℝ} (h : ∀ n < N, |g n| ≤ B) :
    |∑ n ∈ range N, g n| ≤ N * B := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa using sum_le_sum (s := range N) fun n hn => h n (mem_range.mp hn)

lemma digit_eq (d : Digit) {x y : ℕ} (h : x ≡ y [MOD per d]) : xc d x = xc d y := by
  unfold xc cent dig
  unfold per Nat.ModEq at h
  rw [pow_succ] at h
  rw [← Nat.mod_mul_right_div_self, h, Nat.mod_mul_right_div_self]

def C (d f : Digit) (W a v : ℕ) : ℝ :=
  ∑ n ∈ range W, xc d (a+n) * xc f (a+n+v)

variable (sm : SingleMom) {d f : Digit} (hd : d.1 ∈ bases) (hf : f.1 ∈ bases)

include sm hd hf in
lemma total (W a L : ℕ) (hL : 0 < L) :
    |∑ v ∈ range L, C d f W a v| ≤ W * (700 * (per f : ℝ)) := by
  unfold C
  rw [sum_comm]
  apply abs_sum
  intro n _
  rw [← mul_sum, abs_mul]
  have h := sm.2.2.1 f hf L (a+n) hL
  rw [rav, ← div_eq_inv_mul, abs_div, Nat.abs_cast] at h
  have hl : 0 < (L : ℝ) := by positivity
  have hb := (div_le_div_iff_of_pos_right hl).mp h
  calc
    _ ≤ 7 * (100 * (per f : ℝ)) := mul_le_mul (sm.1 d hd _) hb (abs_nonneg _) (by norm_num)
    _ = _ := by ring

include sm hd hf in
lemma translate (W a k u v : ℕ) (hk : per d ∣ k) (hv : k + u ≡ v [MOD per f]) :
    |C d f W a v - C d f W a u| ≤ (k : ℝ) * 98 := by
  let g := fun n => xc d (a+n) * xc f (a+n+u)
  have hb (n : ℕ) : |g n| ≤ 49 := by
    dsimp [g]
    rw [abs_mul]
    exact (mul_le_mul (sm.1 d hd _) (sm.1 f hf _) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have he (n : ℕ) : g (k+n) = xc d (a+n) * xc f (a+n+v) := by
    dsimp [g]
    rw [show a+(k+n) = a+n+k by omega, Nat.add_assoc (a+n) k u,
      digit_eq d ((Nat.modEq_zero_iff_dvd.mpr hk).add_left (a+n)),
      digit_eq f (hv.add_left (a+n)), Nat.add_zero]
  change |(∑ n ∈ range W, xc d (a+n) * xc f (a+n+v)) - ∑ n ∈ range W, g n| ≤ _
  simp_rw [← he]
  rw [← sum_sub_distrib, ends]
  apply abs_sum
  exact fun n _ => (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans (by norm_num))

-- The number of crossed boundaries is a difference of integer quotients.
lemma crossings (a B W v : ℕ) (hB : 0 < B) :
    let g := fun n => (((a+n)/B : ℕ) : ℝ)
    (B : ℝ) * ∑ n ∈ range W, (g (v+n) - g n) ≤ (v : ℝ) * (W + B) := by
  intro g
  rw [ends, mul_sum]
  have h (x : ℕ) :
      (B : ℝ) * (↑((x+W)/B) - (↑(x/B) : ℝ)) ≤ (W : ℝ) + B := by
    rw [mul_sub, sub_le_iff_le_add]
    have h₁ := Nat.mul_div_le (x+W) B
    have h₂ := Nat.mod_add_div x B
    have h₃ := Nat.mod_lt x hB
    exact_mod_cast (by omega : B*((x+W)/B) ≤ W+B+B*(x/B))
  have hh (n : ℕ) : (B : ℝ) * (g (W+n) - g n) ≤ (W : ℝ) + B := by
    dsimp [g]
    rw [show a+(W+n) = a+n+W by omega]
    exact h _
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum (s := range v) fun n _ => hh n

include sm hd hf in
lemma short (W a K v : ℕ) (hw : per f ≤ W) (hv : K * v ≤ per f) :
    (K : ℝ) * |C d f W a v - C d f W a 0| ≤ 1372 * (W : ℝ) := by
  let B := f.1 ^ f.2
  let g := fun n => (((a+n)/B : ℕ) : ℝ)
  obtain ⟨h₂,h₇⟩ := b_bounds hf
  have hB : 0 < B := pow_pos (by omega) _
  have hu : per f = B * f.1 := pow_succ _ _
  have hbw : (B : ℝ) ≤ W := by
    exact_mod_cast (Nat.le_mul_of_pos_right B (show 0 < f.1 by omega)).trans (hu ▸ hw)
  have hkv : (K : ℝ) * v ≤ 7 * B := by
    rw [hu, Nat.mul_comm B] at hv
    exact_mod_cast hv.trans (Nat.mul_le_mul_right B h₇)
  have h : |C d f W a v - C d f W a 0| ≤ 98 * ∑ n ∈ range W, (g (v+n) - g n) := by
    unfold C
    rw [← sum_sub_distrib, mul_sum]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro n _
    rw [Nat.add_zero, ← mul_sub, abs_mul]
    dsimp [g]
    rw [show a+(v+n) = a+n+v by omega]
    rcases (Nat.div_le_div_right (c := B) (Nat.le_add_right (a+n) v)).eq_or_lt with e | e
    · have eq : xc f (a+n+v) = xc f (a+n) := by
        unfold xc cent dig
        rw [← e]
      simp [eq, ← e]
    · have he : (1 : ℝ) ≤ (↑((a+n+v)/B) : ℝ) - ↑((a+n)/B) := by
        rw [le_sub_iff_add_le]
        exact_mod_cast (by omega : 1+(a+n)/B ≤ (a+n+v)/B)
      refine (mul_le_mul (sm.1 d hd _) ((abs_sub _ _).trans
        (add_le_add (sm.1 f hf _) (sm.1 f hf _))) (abs_nonneg _) (by norm_num)).trans ?_
      linarith only [he]
  apply le_of_mul_le_mul_left _ ((Nat.cast_pos (α := ℝ)).mpr hB)
  calc
    _ ≤ (B : ℝ) * (K * (98 * ∑ n ∈ range W, (g (v+n) - g n))) := by gcongr
    _ = 98 * K * (B * ∑ n ∈ range W, (g (v+n) - g n)) := by ring
    _ ≤ 98 * K * ((v : ℝ) * (W + B)) := by
      exact mul_le_mul_of_nonneg_left (crossings a B W v hB) (by positivity)
    _ = 98 * ((K : ℝ) * v) * (W + B) := by ring
    _ ≤ 98 * (7 * (B : ℝ)) * (W + W) := by gcongr
    _ = _ := by ring

-- Choose the unsigned displacement of the nearest multiple of U.
lemma step (x U : ℕ) (hu : 0 < U) :
    ∃ s : ℕ, (s : ℝ) = nd ((x : ℝ) / U) * U ∧
      (x ≡ s [MOD U] ∨ x+s ≡ 0 [MOD U]) := by
  let z := round ((x : ℝ) / U)
  let b := (x : ℤ) - U*z
  refine ⟨b.natAbs, ?_, ?_⟩
  · have hb : (b : ℝ) = ((x : ℝ) / U - z) * U := by
      dsimp only [b]
      push_cast
      field_simp
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs, hb, abs_mul, Nat.abs_cast]
    rfl
  · rcases Int.natAbs_eq b with h | h
    · left
      refine Nat.modEq_iff_dvd.mpr ⟨-z, ?_⟩
      rw [← h]
      unfold b
      ring
    · right
      refine Nat.modEq_iff_dvd.mpr ⟨-z, ?_⟩
      rw [Nat.cast_zero, Nat.cast_add]
      change (x : ℤ) - U*z = -(b.natAbs : ℤ) at h
      linear_combination -h

lemma approx (P U K : ℕ) (hu : 0 < U) (hk : 0 < K) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ ∃ s : ℕ, (s : ℝ) = nd ((q:ℝ) * P / U) * U ∧
      K*s ≤ U ∧ (q*P ≡ s [MOD U] ∨ q*P+s ≡ 0 [MOD U]) := by
  obtain ⟨q,hq,hqk,h⟩ := Real.exists_nat_abs_mul_sub_round_le ((P:ℝ) / U) hk
  rw [← mul_div_assoc] at h
  obtain ⟨s,hs,hm⟩ := step (q*P) U hu
  rw [Nat.cast_mul] at hs
  refine ⟨q,hq,hqk,s,hs,?_,hm⟩
  have h₁ := (le_div_iff₀ (by positivity : (0:ℝ) < K+1)).mp h
  have h₂ : nd ((q:ℝ) * P / U) * K ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans h₁
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, hs, ← mul_assoc, mul_comm (K:ℝ)]
  exact mul_le_of_le_one_left (by positivity) h₂

-- For v = t*s + r, translating by t*q periods removes t*s in either orientation.
include sm hd hf in
lemma drift {K A W q s : ℕ} (a : ℕ) (hq : q ≤ K) (hw : per f ≤ W)
    (hw' : K*(A*K)*per d ≤ W) (hs : K*s ≤ per f)
    (hm : q*per d ≡ s [MOD per f] ∨ q*per d+s ≡ 0 [MOD per f])
    (v : ℕ) (hv : v < A*s) :
    (K : ℝ) * |C d f W a v - C d f W a 0| ≤ 1470 * (W : ℝ) := by
  have hsp : 0 < s := Nat.pos_of_mul_pos_left ((Nat.zero_le v).trans_lt hv)
  let t := v/s
  let r := v%s
  let k := t*(q*per d)
  have ht : t < A := (Nat.div_lt_iff_lt_mul hsp).mpr hv
  have hk : per d ∣ k := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hkw : K*k ≤ W := by
    apply le_trans _ hw'
    dsimp only [k]
    rw [← Nat.mul_assoc t, ← Nat.mul_assoc K]
    gcongr
  have e : t*s+r = v := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have h : |C d f W a v - C d f W a r| ≤ (k : ℝ) * 98 := by
    rcases hm with h | h
    · apply translate sm hd hf W a k r v hk
      simpa only [e] using (h.mul_left t).add_right r
    · rw [abs_sub_comm]
      apply translate sm hd hf W a k v r hk
      have h' := (h.mul_left t).add_right r
      rw [Nat.mul_add, Nat.add_assoc, e, Nat.mul_zero, Nat.zero_add] at h'
      exact h'
  have h₁ := short sm hd hf W a K r hw ((Nat.mul_le_mul_left K (Nat.mod_lt v hsp).le).trans hs)
  have h₂ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) K)
  have h₃ := mul_le_mul_of_nonneg_left (abs_sub_le (C d f W a v) (C d f W a r)
    (C d f W a 0)) (Nat.cast_nonneg (α := ℝ) K)
  have h₄ : (K:ℝ)*k ≤ W := by exact_mod_cast hkw
  linarith only [h₁, h₂, h₃, h₄]

lemma average (g : ℕ → ℝ) {K U W : ℕ} (hL : 0 < K*U)
    (h₁ : ∀ v < K*U, (K : ℝ) * |g v - g 0| ≤ 1470 * (W : ℝ))
    (h₂ : |∑ v ∈ range (K*U), g v| ≤ W * (700 * (U : ℝ))) :
    (K : ℝ) * |g 0| ≤ 2170 * (W : ℝ) := by
  have h := abs_sum (N := K*U) (fun v => (K : ℝ) * (g 0 - g v))
    (B := 1470 * W) fun v hv => by rw [abs_mul, Nat.abs_cast, abs_sub_comm]; exact h₁ v hv
  rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, abs_mul, Nat.abs_cast] at h
  have ht := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (↑(K*U) * g 0)
    (∑ v ∈ range (K*U), g v)) (Nat.cast_nonneg (α := ℝ) K)
  rw [abs_mul, Nat.abs_cast] at ht
  apply le_of_mul_le_mul_left _ ((Nat.cast_pos (α := ℝ)).mpr hL)
  rw [Nat.cast_mul] at h ht ⊢
  linarith only [h, ht, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) K)]

theorem bound : SingleMom → NearRat := by
  intro sm ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (2170 / ε)
  have hk : 0 < (K : ℝ) := lt_trans (by positivity) hK
  have hke := (div_lt_iff₀ he).mp hK
  refine ⟨K, fun δ hδ => ?_⟩
  obtain ⟨A,hA⟩ := exists_nat_gt ((K:ℝ) / δ)
  have hka := (div_lt_iff₀ hδ).mp hA
  refine ⟨K*(A*K)+1, ?_⟩
  rintro d f hd hf ⟨W,a,hw,hm⟩
  have hu := per_pos hf
  have hw₁ : per f ≤ W := le_trans (le_max_right _ _)
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hw)
  have hw₂ : K*(A*K)*per d ≤ W :=
    (Nat.mul_le_mul (Nat.le_succ _) (le_max_left _ _)).trans hw
  obtain ⟨q,hq,hqk,s,hs,hks,hmod⟩ := approx (per d) (per f) K hu (Nat.cast_pos.mp hk)
  refine ⟨q,hq,hqk,?_⟩
  by_contra! h
  -- If s ≥ δU then drift controls every shift in K full periods of length U.
  have hL : K*per f ≤ A*s := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_mul, hs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hka.le.trans (mul_le_mul_of_nonneg_left h (by positivity))) (by positivity)
  have hpos := Nat.mul_pos (Nat.cast_pos.mp hk) hu
  have hb := average (C d f W a) hpos
    (fun v hv => drift sm hd hf a hqk hw₁ hw₂ hks hmod v (hv.trans_le hL))
    (total sm hd hf W a _ hpos)
  have hp : 0 < (W : ℝ) := Nat.cast_pos.mpr (hu.trans_le hw₁)
  rw [moment, rav, ← div_eq_inv_mul, abs_div, Nat.abs_cast] at hm
  have hm' : ε * W < |C d f W a 0| := by
    simpa only [C, Nat.add_zero] using (lt_div_iff₀ hp).mp hm
  apply (not_lt_of_ge hb)
  calc
    _ < (K:ℝ) * ε * W := mul_lt_mul_of_pos_right hke hp
    _ = (K:ℝ) * (ε * W) := mul_assoc ..
    _ < _ := mul_lt_mul_of_pos_left hm' hk

end
end DM.DRat

/- 20. Multiplicative independence and sparse exceptional pairs -/

namespace DM.DSparse
open Finset
noncomputable section

lemma independent {b c r t : ℕ} (hb : b ∈ bases) (hc : c ∈ bases)
    (hd : b ≠ c) (eq : b^r = c^t) : r = 0 ∧ t = 0 := by
  have hs : ∀ i ∈ bases, ∀ j ∈ bases, i ≠ j →
      ∃ p ∈ bases, Nat.Prime p ∧ ((p ∣ i ∧ ¬ p ∣ j) ∨ (p ∣ j ∧ ¬ p ∣ i)) := by decide
  obtain ⟨p, _, hp, he⟩ := hs b hb c hc hd
  have h1 := b_bounds hb
  have h2 := b_bounds hc
  by_cases hr : r = 0
  · rw [hr, pow_zero, eq_comm, Nat.pow_eq_one] at eq
    omega
  by_cases ht : t = 0
  · rw [ht, pow_zero, Nat.pow_eq_one] at eq
    omega
  rcases he with ⟨hi,hj⟩ | ⟨hj,hi⟩
  · exact (hj (hp.dvd_of_dvd_pow (eq ▸ hi.trans (dvd_pow_self b hr) : p ∣ c^t))).elim
  · exact (hi (hp.dvd_of_dvd_pow (eq.symm ▸ hj.trans (dvd_pow_self c ht) : p ∣ b^r))).elim

def ratio (d f : Digit) : ℝ := (per d : ℝ) / per f

lemma range_ratio {d f : Digit} {A : ℕ} (hd : d.1 ∈ bases) (hf : f.1 ∈ bases)
    (hle : per d ≤ per f) (ha : per f ≤ A * per d) :
    0 < ratio d f ∧ ratio d f ≤ 1 ∧ 1 ≤ A * ratio d f := by
  have hp : (0:ℝ) < per d := by exact_mod_cast per_pos hd
  have hq : (0:ℝ) < per f := by exact_mod_cast per_pos hf
  unfold ratio
  refine ⟨by positivity, (div_le_one hq).mpr (by exact_mod_cast hle), ?_⟩
  rw [← mul_div_assoc, le_div_iff₀ hq, one_mul]
  exact_mod_cast ha

lemma power_gap {x y : ℝ} {a b : ℕ} (hy : 0 < y) (h : (a:ℝ) * x = b * y)
    (gap : a * |x-y| < y) : a = b := by
  have hg : |(b : ℝ) - a| < 1 := by
    apply lt_of_mul_lt_mul_right _ hy.le
    rw [one_mul, ← abs_of_pos hy, ← abs_mul, sub_mul, ← h, ← mul_sub, abs_mul,
      Nat.abs_cast, abs_of_pos hy]
    exact gap
  rw [abs_lt] at hg
  have h1 : a < b+1 := by exact_mod_cast (show (a:ℝ) < b+1 by linarith)
  have h2 : b < a+1 := by exact_mod_cast (show (b:ℝ) < a+1 by linarith)
  omega

lemma per_cmp {d g : Digit} (hg : g.1 = d.1) (hi : d.2 ≤ g.2) :
    (per g : ℝ) = (d.1:ℝ)^(g.2-d.2) * per d := by
  simp only [per, hg, Nat.cast_pow, ← pow_add, show g.2-d.2+(d.2+1) = g.2+1 by omega]

lemma rigid {d f g l : Digit} {F : ℕ} (hd : d.1 ∈ bases) (hf : f.1 ∈ bases)
    (hne : d.1 ≠ f.1) (hg : g.1 = d.1) (hl : l.1 = f.1)
    (hi : d.2 ≤ g.2) (hi' : g.2 ≤ d.2 + F)
    (hgap : (7:ℝ)^F * |ratio d f-ratio g l| < min (ratio d f) (ratio g l)) :
    d = g ∧ f = l := by
  have hf' : (0:ℝ) < per f := by exact_mod_cast per_pos hf
  have hl' : (0:ℝ) < per l := by exact_mod_cast per_pos (show l.1 ∈ bases by rwa [hl])
  have hd' : (0:ℝ) < per d := by exact_mod_cast per_pos hd
  have hg' : (0:ℝ) < per g := by exact_mod_cast per_pos (show g.1 ∈ bases by rwa [hg])
  have hr := per_cmp hg hi
  have hu : (d.1:ℝ)^(g.2-d.2) ≤ 7^F :=
    (pow_le_pow_left₀ (by positivity) (show (d.1 : ℝ) ≤ 7 by exact_mod_cast (b_bounds hd).2) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rcases le_or_gt f.2 l.2 with hj | hj
  · have ht := per_cmp hl hj
    have he : d.1^(g.2-d.2) = f.1^(l.2-f.2) := by
      apply power_gap (x := ratio d f) (y := ratio g l) (by unfold ratio; positivity)
      · rw [Nat.cast_pow, Nat.cast_pow, ratio, ratio]
        field_simp
        rw [hr, ht]
        ring
      · rw [Nat.cast_pow]
        exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans_lt (lt_min_iff.mp hgap).2
    obtain ⟨h1,h2⟩ := independent hd hf hne he
    exact ⟨Prod.ext hg.symm (by omega), Prod.ext hl.symm (by omega)⟩
  · have ht := per_cmp hl.symm hj.le
    rw [hl] at ht
    have he : (1:ℕ) = d.1^(g.2-d.2) * f.1^(f.2-l.2) := by
      apply power_gap (x := ratio g l) (y := ratio d f) (by unfold ratio; positivity)
      · rw [Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ratio, ratio]
        field_simp
        rw [hr, ht]
        ring
      · rw [Nat.cast_one, one_mul, abs_sub_comm]
        exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 7))).trans_lt
          (lt_min_iff.mp hgap).1
    have he' := Nat.eq_one_of_dvd_one (show f.1^(f.2-l.2) ∣ 1 by
      rw [he]
      exact dvd_mul_left _ _)
    have := Nat.one_lt_pow (show f.2-l.2 ≠ 0 by omega) (b_bounds hf).1
    omega

def label (q : ℕ) (x : ℝ) := Nat.pair q (round (q*x)).toNat

lemma round_bd {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (q : ℕ) :
    0 ≤ round (q*x) ∧ (round (q*x)).toNat ≤ q := by
  have hg := abs_le.mp (abs_sub_round (q*x))
  have ha : (0:ℝ) ≤ q*x := by positivity
  have hb := mul_le_of_le_one_right (Nat.cast_nonneg q) hx'
  have h1 : (-1:ℤ) < round (q*x) := by
    exact_mod_cast (show (-1:ℝ) < round (q*x) by linarith)
  have h2 : round (q*x) < (q:ℤ)+1 := by
    exact_mod_cast (show (round (q*x):ℝ) < (q:ℝ)+1 by linarith)
  omega

lemma label_gap {x y : ℝ} {q r A F : ℕ} (ha : 1 ≤ A) (h1 : 0 < q)
    (hx : 0 < x) (hx' : x ≤ 1) (hl : 1 ≤ A*x)
    (hy : 0 < y) (hy' : y ≤ 1) (hl' : 1 ≤ A*y)
    (hδ : nd (q*x) < 1 / (2*A*7^F))
    (hδ' : nd (r*y) < 1 / (2*A*7^F))
    (h : label q x = label r y) :
    (7:ℝ)^F * |x-y| < min x y := by
  obtain ⟨rfl, ht⟩ := Nat.pair_eq_pair.mp h
  have he := congrArg Int.ofNat ht
  change ((round (q*x)).toNat:ℤ) = ((round (q*y)).toNat:ℤ) at he
  rw [Int.toNat_of_nonneg (round_bd hx hx' q).1, Int.toNat_of_nonneg (round_bd hy hy' q).1] at he
  unfold nd at hδ hδ'
  rw [← he,abs_sub_comm] at hδ'
  have he1 := (abs_sub_le _ _ _).trans_lt (add_lt_add hδ hδ')
  rw [← mul_sub, abs_mul, Nat.abs_cast] at he1
  have he2 := (le_mul_of_one_le_left (abs_nonneg _) (show (1:ℝ) ≤ q by exact_mod_cast h1)).trans_lt he1
  apply lt_min
  all_goals
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ A)
    refine lt_of_lt_of_le ?_ (by assumption : (1:ℝ) ≤ _)
    field_simp at he2
    linarith

-- Color the exceptional pairs by a rational they approximate. Two in
-- one color and in one short exponent run would have to coincide.
theorem bound : NearRat → Sparse := by
  classical
  intro near A ha ε hε
  obtain ⟨K, hK⟩ := near ε hε
  refine ⟨Nat.pair (K+1) (K+1), fun F => ?_⟩
  let δ : ℝ := 1 / (2*A*7^F)
  obtain ⟨H, hH⟩ := hK δ (by unfold δ; positivity)
  have hr : ∀ d f : Digit, ∃ q : ℕ, d.1 ∈ bases → f.1 ∈ bases → Strong d f H ε →
      0 < q ∧ q ≤ K ∧ nd (q * ratio d f) < δ := by
    intro d f
    by_cases ht : d.1 ∈ bases ∧ f.1 ∈ bases ∧ Strong d f H ε
    · obtain ⟨q, h1, h2, h3⟩ := hH d f ht.1 ht.2.1 ht.2.2
      exact ⟨q, fun _ _ _ => ⟨h1,h2,by rwa [ratio, ← mul_div_assoc]⟩⟩
    · exact ⟨0, fun u v w => (ht ⟨u,v,w⟩).elim⟩
  choose q hq using hr
  refine ⟨H, fun d f => label (q d f) (ratio d f), ?_⟩
  intro d f hd hf hne hlo hhi hstrong
  obtain ⟨hx,hx',hx''⟩ := range_ratio hd hf hlo hhi
  obtain ⟨h1,h2,h3⟩ := hq d f hd hf hstrong
  constructor
  · exact (Nat.pair_lt_pair_left _ (Nat.lt_succ_of_le h2)).trans
      (Nat.pair_lt_pair_right _ (Nat.lt_succ_of_le ((round_bd hx hx' _).2.trans h2)))
  intro g l hg hl hlo' hhi' h' hc
  have hg' : g.1 ∈ bases := hg ▸ hd
  have hl' : l.1 ∈ bases := hl ▸ hf
  obtain ⟨hy,hy',hy''⟩ := range_ratio hg' hl' hlo' hhi'
  have ht := label_gap ha h1 hx hx' hx'' hy hy' hy'' h3 (hq g l hg' hl' h').2.2 hc
  by_cases hs : separated d g F
  · exact Or.inr hs
  left
  unfold separated at hs
  rcases le_total d.2 g.2 with hi | hi
  · exact rigid hd hf hne hg hl hi (by omega) ht
  · rw [abs_sub_comm, min_comm] at ht
    obtain ⟨h4,h5⟩ := rigid hg' hl' (by rwa [hg,hl]) hg.symm hl.symm hi (by omega) ht
    exact ⟨h4.symm,h5.symm⟩

end
end DM.DSparse

/- 21. Total contribution of mixed covariances -/

namespace DM.DCross
open Finset Filter
open scoped Classical
noncomputable section

/-- The normalized tail above any period threshold has bounded mass. -/
def tail (t : ℕ) (f : Digit) : ℝ :=
  if t ≤ per f then (t : ℝ) / per f else 0

lemma tail_nn (t : ℕ) (f : Digit) : 0 ≤ tail t f := by
  unfold tail
  split <;> positivity

lemma geometric {b : ℕ} (hb : b ∈ bases) (t : ℕ) (I : Finset ℕ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ I, (t : ℝ) ≤ r * per (b,i)) :
    (∑ i ∈ I, (t : ℝ) / per (b,i)) ≤ 2 * r := by
  induction I using induction_on_min generalizing r with
  | empty => simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr
  | insert i I hi ih =>
    have h₀ := h i (mem_insert_self _ _)
    have hp : 0 < per (b,i) := per_pos hb
    rw [sum_insert (fun he => lt_irrefl i (hi i he))]
    have h₁ : (t:ℝ) / per (b,i) ≤ r := (div_le_iff₀ (by positivity)).mpr h₀
    have h₂ := ih (r := r/2) (by positivity) (by
      intro j hj
      have hbj : 2 * per (b,i) ≤ per (b,j) := by
        have hb' := (b_bounds hb).1
        change 2 * b^(i+1) ≤ b^(j+1)
        refine (Nat.mul_le_mul_right _ hb').trans ?_
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (hi j hj))
      have hh : (2:ℝ) * per (b,i) ≤ per (b,j) := by exact_mod_cast hbj
      linarith only [h₀, mul_le_mul_of_nonneg_left hh hr])
    linarith only [h₁, h₂]

lemma tail_sum (L : Len) (t : ℕ) : (∑ f ∈ digs L, tail t f) ≤ 10 := by
  unfold digs
  rw [sum_biUnion (by
    intro b _ c _ hbc
    refine disjoint_left.mpr ?_
    simp only [mem_image]
    rintro x ⟨i,_,rfl⟩ ⟨j,_,he⟩
    exact hbc (congrArg Prod.fst he.symm))]
  apply le_trans (b := ∑ _b ∈ bases, (2:ℝ))
  · apply sum_le_sum
    intro b hb
    rw [sum_image (by intro i _ j _ e; exact congrArg Prod.snd e)]
    simp only [tail, ← sum_filter]
    simpa only [mul_one] using geometric hb t
      ((range (L b)).filter fun i => t ≤ per (b,i)) zero_le_one (by
        intro i hi
        rw [one_mul]
        exact_mod_cast (mem_filter.mp hi).2)
  · norm_num [sum_const, show bases.card = 5 by decide]

def bad (A H : ℕ) (η : ℝ) (d f : Digit) : Prop :=
  d.1 ≠ f.1 ∧ per d ≤ per f ∧ per f ≤ A * per d ∧ Strong d f H η

def spike (A H : ℕ) (η : ℝ) (d f : Digit) : ℝ := if bad A H η d f then 49 else 0

/-- Pack strong pairs by their bases, class, and the block of the lower exponent. -/
lemma exceptions (hsp : Sparse) {A : ℕ} (hA : 1 ≤ A) {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) :
    ∃ H F : ℕ, ∀ m : ℕ, F ≤ m → ∀ L : Len, Fit m L →
      (∑ d ∈ digs L, ∑ f ∈ digs L, spike A H η d f) ≤ θ * m := by
  obtain ⟨K,hK⟩ := hsp A hA η hη
  obtain ⟨F,hF⟩ := exists_nat_gt (49 * 25 * 13 * (K:ℝ) / θ)
  have hFp : 0 < F := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hF)
  obtain ⟨H,cl,hcl⟩ := hK F
  refine ⟨H,F,?_⟩
  intro m hm L hf
  let S := (digs L ×ˢ digs L).filter fun p => bad A H η p.1 p.2
  let B := 12*m/F+1
  have pack : S.card ≤ 5 * (5 * (K * B)) := by
    suffices S.card ≤ (bases ×ˢ bases ×ˢ range K ×ˢ range B).card by
      simpa only [card_product, card_range, show bases.card = 5 by decide] using this
    refine card_le_card_of_injOn
      (fun p => (p.1.1, p.2.1, cl p.1 p.2, p.1.2/F)) ?_ ?_
    · rintro ⟨d,f⟩ hp
      obtain ⟨hdf, hne, h₁, h₂, hs⟩ := mem_filter.mp hp
      obtain ⟨hd,hi⟩ := mem_digs.mp (mem_product.mp hdf).1
      have hb := (mem_digs.mp (mem_product.mp hdf).2).1
      have hd' : d.2 ≤ 12*m := Nat.le_of_lt_succ (hi.trans_le (hf.size _ hd))
      exact mem_product.mpr ⟨hd, mem_product.mpr ⟨hb, mem_product.mpr
        ⟨mem_range.mpr (hcl d f hd hb hne h₁ h₂ hs).1,
          mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hd'))⟩⟩⟩
    · rintro ⟨d,f⟩ hp ⟨u,v⟩ hq he
      obtain ⟨hdf, hne, h₁, h₂, hs⟩ := mem_filter.mp hp
      obtain ⟨_, _, h₃, h₄, ht⟩ := mem_filter.mp hq
      have hd := (mem_digs.mp (mem_product.mp hdf).1).1
      have hb := (mem_digs.mp (mem_product.mp hdf).2).1
      simp only [Prod.mk.injEq] at he
      obtain ⟨he₁,he₂,hc,heq⟩ := he
      have gap (x y : ℕ) (h : x + F ≤ y) : x/F < y/F := by
        rw [Nat.lt_iff_add_one_le, ← Nat.add_div_right x hFp]
        exact Nat.div_le_div_right h
      rcases (hcl d f hd hb hne h₁ h₂ hs).2 u v he₁.symm he₂.symm h₃ h₄ ht hc with
        ⟨rfl,rfl⟩ | h | h
      · rfl
      · exact False.elim ((gap _ _ h).ne heq)
      · exact False.elim ((gap _ _ h).ne heq.symm)
  have hBF : B * F ≤ 13*m := by
    unfold B
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self (12*m) F
    omega
  have hsum : (∑ d ∈ digs L, ∑ f ∈ digs L, spike A H η d f) = (S.card:ℝ) * 49 := by
    rw [← sum_product']
    simp only [spike, ← sum_filter, sum_const, nsmul_eq_mul, S]
  rw [hsum]
  apply le_of_mul_le_mul_right _ (show 0 < (F:ℝ) by positivity)
  calc
    _ ≤ (5 * (5 * (K * B)) : ℝ) * 49 * F := by gcongr; exact_mod_cast pack
    _ = 49 * 25 * (K:ℝ) * ((B:ℝ) * F) := by ring
    _ ≤ 49 * 25 * (K:ℝ) * (13*m) := mul_le_mul_of_nonneg_left (by exact_mod_cast hBF) (by positivity)
    _ = (49*25*13*(K:ℝ)) * m := by ring
    _ ≤ ((F:ℝ) * θ) * m := mul_le_mul_of_nonneg_right ((div_le_iff₀ hθ).mp hF.le) (by positivity)
    _ = _ := by ring

lemma moment_bound (hsm : SingleMom) {d f : Digit} (hd : d.1 ∈ bases) (hf : f.1 ∈ bases)
    {W : ℕ} (hw : 0 < W) (a : ℕ) : |moment d f W a| ≤ 49 := by
  unfold moment rav
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (W:ℝ)⁻¹), inv_mul_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _n ∈ range W, (49:ℝ))
  · apply sum_le_sum
    intro n _
    rw [abs_mul]
    exact (mul_le_mul (hsm.1 d hd _) (hsm.1 f hf _) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  · simp [nsmul_eq_mul]

/-- Two geometric tails control the weak and distant pairs respectively. -/
def regular (θ C : ℝ) (s A : ℕ) (d f : Digit) : ℝ :=
  θ * (tail (per d) f + tail (A * per d) f) + C / 2^s

lemma regular_sum {θ C : ℝ} (hθ : 0 < θ) (hC : 0 < C) {s m : ℕ}
    (hs : (s:ℝ)^8 / 2^s ≤ θ / (65 * 256 * C)) (hm : m ≤ 256*s^8)
    {L : Len} (hf : Fit m L) (A : ℕ) :
    (∑ d ∈ digs L, ∑ f ∈ digs L, regular θ C s A d f) ≤ 65 * 21 * θ * m := by
  have hc : ((digs L).card : ℝ) ≤ 65 * m := by exact_mod_cast card_digs hf
  have herr : ((digs L).card : ℝ) * (C / 2^s) ≤ θ := by
    calc
      _ ≤ (65 * (256 * (s:ℝ)^8)) * (C / 2^s) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (card_digs hf).trans (Nat.mul_le_mul_left 65 hm)
      _ = ((s:ℝ)^8 / 2^s) * (65 * 256 * C) := by ring
      _ ≤ _ := (le_div_iff₀ (by positivity)).mp hs
  apply le_trans (b := ∑ _d ∈ digs L, 21 * θ)
  · apply sum_le_sum
    intro d _
    simp only [regular, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    linarith only [herr, mul_le_mul_of_nonneg_left
      (add_le_add (tail_sum L (per d)) (tail_sum L (A * per d))) hθ.le]
  · rw [sum_const, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hc hθ.le]

theorem bound : SingleMom → Far → Sparse → Cross := by
  intro hsm hfar hsp ε hε
  obtain ⟨C,hC,hfar⟩ := hfar
  -- Each digit costs at most 21θ, plus a total of θm for exceptions in each order.
  let θ := ε / (2 * (65 * 21 + 1))
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨A,hA⟩ := exists_nat_gt (C / θ)
  have ha : 0 < A := Nat.cast_pos.mp ((div_pos hC hθ).trans hA)
  obtain ⟨H,F,hex⟩ := exceptions hsp ha (show 0 < θ / A by positivity) hθ
  filter_upwards [eventually_ge_atTop F, eventually_ge_atTop H,
    poly_small 8 (show 0 < θ / (65 * 256 * C) by positivity)] with s hsF hsH hs
  intro m hm hM L hf
  let G (d f : Digit) := regular θ C s A d f + spike A H (θ/A) d f
  have hreg (d f : Digit) : 0 ≤ regular θ C s A d f :=
    add_nonneg (mul_nonneg hθ.le (add_nonneg (tail_nn _ _) (tail_nn _ _))) (by positivity)
  have hspike (d f : Digit) : 0 ≤ spike A H (θ/A) d f := by unfold spike; split <;> norm_num
  have hG (d f : Digit) : 0 ≤ G d f := add_nonneg (hreg d f) (hspike d f)
  refine ⟨fun d f => G d f + G f d, fun d f => add_nonneg (hG d f) (hG f d), ?_, ?_⟩
  · have hsum : (∑ d ∈ digs L, ∑ f ∈ digs L, G d f) ≤ 65 * 21 * θ * m + θ * m := by
      simp only [G, sum_add_distrib]
      exact add_le_add (regular_sum hθ hC hs hM hf A)
        (hex m (hsF.trans ((Nat.le_self_pow (by decide : 8 ≠ 0) s).trans hm)) L hf)
    simp only [sum_add_distrib]
    rw [add_comm, sum_comm]
    unfold θ at hsum
    linarith only [hsum]
  · have ordered (d f : Digit) (hd : d.1 ∈ bases) (hb : f.1 ∈ bases) (hne : d.1 ≠ f.1)
        (ho : per d ≤ per f) (W a : ℕ) (hw : 2^s * max (per d) (per f) ≤ W) :
        |moment d f W a| ≤ G d f := by
      have hp := per_pos hb
      have hp' := per_pos hd
      have hwd : 2^s * per d ≤ W := (Nat.mul_le_mul_left _ (le_max_left _ _)).trans hw
      have hw₀ : 0 < W := lt_of_lt_of_le (by positivity) hwd
      by_cases h : per f ≤ A * per d
      · by_cases hS : Strong d f H (θ/A)
        · unfold G spike
          rw [if_pos (show bad A H (θ/A) d f from ⟨hne,ho,h,hS⟩)]
          exact (moment_bound hsm hd hb hw₀ a).trans (le_add_of_nonneg_left (hreg d f))
        have hh : H * max (per d) (per f) ≤ W :=
          (Nat.mul_le_mul_right _ (hsH.trans Nat.lt_two_pow_self.le)).trans hw
        have hwk : |moment d f W a| ≤ θ/A := le_of_not_gt fun e => hS ⟨W,a,hh,e⟩
        apply hwk.trans
        apply le_add_of_le_of_nonneg _ (hspike d f)
        apply le_add_of_le_of_nonneg _ (by positivity)
        apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (tail_nn _ _)) hθ.le)
        rw [tail, if_pos ho, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        have hh' : (per f : ℝ) ≤ A * (per d : ℝ) := by exact_mod_cast h
        linarith only [mul_le_mul_of_nonneg_left hh' hθ.le]
      · apply (hfar d f hd hb ho W a hw₀).trans
        apply le_add_of_le_of_nonneg _ (hspike d f)
        unfold regular
        rw [mul_add]
        apply add_le_add
        · apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (tail_nn _ _)) hθ.le)
          rw [tail, if_pos (le_of_not_ge h), Nat.cast_mul]
          calc
            _ ≤ ((A:ℝ) * θ) * ((per d:ℝ) / per f) :=
              mul_le_mul_of_nonneg_right ((div_le_iff₀ hθ).mp hA.le) (by positivity)
            _ = _ := by ring
        · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          have hw' : (2:ℝ)^s * per d ≤ W := by exact_mod_cast hwd
          linarith only [mul_le_mul_of_nonneg_left hw' hC.le]
    intro d hd f hb hne W a hw
    have hd' := (mem_digs.mp hd).1
    have hb' := (mem_digs.mp hb).1
    rcases le_total (per d) (per f) with ho | ho
    · exact le_add_of_le_of_nonneg (ordered d f hd' hb' hne ho W a hw) (hG f d)
    · rw [show moment d f W a = moment f d W a by simp only [moment, mul_comm]]
      rw [max_comm] at hw
      exact le_add_of_nonneg_of_le (hG d f) (ordered f d hb' hd' hne.symm ho W a hw)

end
end DM.DCross

/- 22. Algebraic expansion of local moments -/

namespace DM.DLocal
open Finset

lemma rav_sum (D : Digits) (W : ℕ) (F : Digit → ℕ → ℝ) :
    rav W (fun n => ∑ d ∈ D, F d n) = ∑ d ∈ D, rav W (F d) := by
  unfold rav
  rw [sum_comm, mul_sum]

lemma rav_mul (W : ℕ) (c : ℝ) (x : ℕ → ℝ) :
    rav W (fun n => c * x n) = c * rav W x := by
  unfold rav
  rw [← mul_sum, mul_left_comm]

lemma first (D : Digits) (w : Ang) (W a : ℕ) :
    rav W (fun n => valD D w (a+n)) =
      ∑ d ∈ D, wt w d * rav W (fun n => xc d (a+n)) := by
  simp only [valD, rav_sum, rav_mul]

lemma second (D : Digits) (w : Ang) (W a : ℕ) :
    rav W (fun n => valD D w (a+n)^2) =
      ∑ d ∈ D, ∑ f ∈ D, wt w d * wt w f * moment d f W a := by
  simp only [valD, sq, sum_mul, mul_sum, rav_sum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun f _ => ?_
  unfold moment
  rw [← rav_mul]
  exact congrArg (rav W) (funext fun n => by rw [mul_comm, mul_mul_mul_comm])

lemma second_sub (D : Digits) (w : Ang) (W a : ℕ) :
    rav W (fun n => valD D w (a+n)^2) - varB D w =
      ∑ d ∈ D, ∑ f ∈ D, wt w d * wt w f *
        (moment d f W a - (if d = f then varD d else 0)) := by
  rw [second]
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun d hd => by simp [hd, sq]

end DM.DLocal

/- 23. Local moment bounds summed over blocks -/

namespace DM.DLocal
open Finset Filter

lemma period_le {s P W : ℕ} {C : ℝ} (hC : 0 ≤ C) (hw : 0 < W) (h : 2^s * P ≤ W) :
    C * (P : ℝ) / W ≤ C / 2^s := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, mul_comm (P : ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) hC

lemma total {s : ℕ} {N m e M ε : ℝ} (hM : 0 < M) (hm : 0 < m) (hn : 0 ≤ N)
    (hN : N ≤ 65 * m) (hu : m ≤ 256 * (s : ℝ)^8)
    (hE : e ≤ ε / 2 / M^2 * m)
    (hs : (s : ℝ)^8 / 2^s ≤ ε / 2 / (256 * 65 * (100 * M + 65 * 1000 * M^2))) :
    M * (N * (100 / 2^s)) + M^2 / m * (N * (N * (1000 / 2^s)) + e) ≤ ε := by
  calc
    _ ≤ M * (65 * m * (100 / 2^s)) +
        M^2 / m * (65 * m * (65 * m * (1000 / 2^s)) + ε / 2 / M^2 * m) := by gcongr
    _ = m * (65 * (100 * M + 65 * 1000 * M^2) / 2^s) + ε / 2 := by field_simp; ring
    _ ≤ 256 * (s : ℝ)^8 * (65 * (100 * M + 65 * 1000 * M^2) / 2^s) + ε / 2 := by gcongr
    _ = (s : ℝ)^8 / 2^s * (256 * 65 * (100 * M + 65 * 1000 * M^2)) + ε / 2 := by ring
    _ ≤ ε := (add_le_add ((le_div_iff₀ (by positivity)).mp hs) le_rfl).trans (add_halves ε).le

theorem bound : SingleMom → Cross → LocalMom := by
  rintro ⟨_, _, hfirst, hsecond, _⟩ hc M ε hM he
  filter_upwards [hc (ε / 2 / M^2) (by positivity),
    poly_small 8 (show 0 < ε / 2 / (256 * 65 * (100 * M + 65 * 1000 * M^2)) by positivity)]
    with s hcross hs m L hf p w hw
  obtain ⟨E, h0, hsum, hpair⟩ := hcross m p.lower p.upper L hf
  -- Extend each row to all digits. Disjoint blocks use each row at most once.
  let R := fun d => M * (100 / 2^s) + M^2 / m * ∑ f ∈ digs L, (1000 / 2^s + E d f)
  have hR : ∀ d, 0 ≤ R d := by
    intro d
    unfold R
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (sum_nonneg fun f _ => add_nonneg (by positivity) (h0 d f)))
  refine ⟨fun i => ∑ d ∈ p.B i, R d, fun _ _ => sum_nonneg (fun d _ => hR d), ?_, ?_⟩
  · rw [← sum_biUnion (fun i hi j hj hij => p.disj i (mem_range.mp hi) j (mem_range.mp hj) hij)]
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (biUnion_subset.mpr fun i hi => p.sub i (mem_range.mp hi)) (fun d _ _ => hR d)) ?_
    simp only [R, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    exact total hM (Nat.cast_pos.mpr hf.pos) (Nat.cast_nonneg _)
      (by exact_mod_cast card_digs hf) (by exact_mod_cast p.upper) hsum hs
  intro i hi a
  rw [first, second_sub]
  refine (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hd' := p.sub i hi hd
  have hb := (mem_digs.mp hd').1
  have hW := p.pos i hi
  unfold R
  apply add_le_add
  · rw [abs_mul]
    refine mul_le_mul ((wt_bd hf hw d).trans (div_le_self hM.le
      (Real.one_le_sqrt.mpr (by exact_mod_cast hf.pos)))) ?_ (abs_nonneg _) hM.le
    exact (hfirst d hb _ a hW).trans (period_le (by positivity) hW (p.low i hi d hd))
  · have hsub := sum_le_sum_of_subset_of_nonneg (p.sub i hi)
      (fun f _ _ => add_nonneg (by positivity : 0 ≤ (1000 : ℝ) / 2^s) (h0 d f))
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ M^2 / m)))
    rw [mul_sum]
    refine sum_le_sum fun f hF => ?_
    rw [abs_mul, abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · calc
        _ ≤ M / Real.sqrt m * (M / Real.sqrt m) := by gcongr <;> exact wt_bd hf hw _
        _ = _ := by rw [← sq, div_pow, Real.sq_sqrt (by positivity)]
    have hlow : 2^s * max (per d) (per f) ≤ p.W i := by
      rw [← Nat.mul_max_mul_left]
      exact max_le (p.low i hi d hd) (p.low i hi f hF)
    by_cases h : d.1 = f.1
    · exact ((hsecond d f hb h _ a hW).trans (period_le (by positivity) hW hlow)).trans
        (le_add_of_nonneg_right (h0 d f))
    · rw [if_neg (ne_of_apply_ne Prod.fst h), sub_zero]
      exact (hpair d hd' f (p.sub i hi hF) h _ a hlow).trans (le_add_of_nonneg_left (by positivity))

end DM.DLocal

/- 24. Taylor remainders and a positive product -/

namespace DM.DTaylor
open Finset Filter
noncomputable section

def lin : ℂ := 2 * (Real.pi : ℂ) * Complex.I
def quad : ℝ := 2 * Real.pi ^ 2

lemma lin_bound (x : ℝ) : ‖lin * x‖ ≤ 8 * |x| := by
  rw [lin, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs, mul_one]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)

lemma quad_bounds : 0 ≤ quad ∧ quad ≤ 32 := by
  unfold quad
  exact ⟨by positivity, by linarith [pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2]⟩

lemma remainder {t x : ℝ} (ht : t ≤ 1/8) (hx : |x| ≤ t) :
    ‖e x - (1 + lin * x - (quad : ℂ) * ↑(x^2))‖ ≤ 512*t*x^2 := by
  have hz : ‖lin * x‖ ≤ 1 := (lin_bound x).trans (by linarith)
  have he : e x = Complex.exp (lin * x) := by
    unfold e lin
    congr 1
    ring
  have hp : ∑ i ∈ range 3, (lin * (x : ℂ))^i / i.factorial =
      1 + lin * x - (quad : ℂ) * ↑(x^2) := by
    norm_num [sum_range_succ, Nat.factorial, lin, quad, mul_pow, Complex.I_sq]
    ring
  rw [he, ← hp]
  refine (Complex.exp_bound hz (by decide : 0 < 3)).trans ?_
  calc
    _ ≤ ‖lin * x‖^3 := mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial])
    _ ≤ (8 * |x|)^3 := pow_le_pow_left₀ (norm_nonneg _) (lin_bound x) _
    _ = 512 * |x| * x^2 := by rw [mul_pow, pow_succ |x| 2, sq_abs]; ring
    _ ≤ _ := by gcongr

lemma average {N : ℕ} (hN : 0 < N) {f : ℕ → ℝ} {t V E : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ 1/8) (hf : ∀ n, |f n| ≤ t)
    (hm : |rav N f| + |rav N (fun n => f n ^ 2) - V| ≤ E) :
    ‖cav N (fun n => e (f n)) - (↑(1 - quad * V) : ℂ)‖ ≤ 512 * (E + t*V) := by
  let g := fun n => e (f n) - (1 + lin * f n - (quad : ℂ) * ↑(f n ^ 2))
  let F := rav N f
  let G := rav N (fun n => f n ^ 2)
  change |F| + |G - V| ≤ E at hm
  have hg : ‖cav N g‖ ≤ 512*t*G := by
    rw [cav, norm_mul, norm_inv, Complex.norm_natCast]
    refine le_trans (b := (N : ℝ)⁻¹ * ∑ n ∈ range N, 512*t*f n^2) ?_ ?_
    · exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (sum_le_sum fun n _ => remainder ht (hf n))) (by positivity)
    · rw [← mul_sum]
      exact (mul_left_comm _ _ _).le
  have hid : cav N (fun n => e (f n)) - (↑(1 - quad * V) : ℂ) =
      cav N g + (lin * F - (quad : ℂ) * ↑(G - V)) := by
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [cav, g, F, G, rav, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum, sum_sub_distrib,
      sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← mul_sum]
    field_simp
    ring
  have hq : ‖(quad : ℂ) * ↑(G - V)‖ ≤ 32 * |G - V| := by
    rw [norm_mul, Complex.norm_of_nonneg quad_bounds.1, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right quad_bounds.2 (abs_nonneg _)
  rw [hid]
  refine (norm_add_le _ _).trans ((add_le_add hg (norm_sub_le_of_le (lin_bound F) hq)).trans ?_)
  have hE : 0 ≤ E := (by positivity : 0 ≤ |F| + |G - V|).trans hm
  have hG : G ≤ V+E := by linarith [le_abs_self (G-V), abs_nonneg F]
  linarith [mul_le_mul_of_nonneg_left hG ht0, mul_le_mul_of_nonneg_right ht hE,
    abs_nonneg F, abs_nonneg (G-V)]

variable {m s : ℕ} {L : Len} {M : ℝ} {w : Ang}

lemma variance (h : SingleMom) (hf : Fit m L) (hw : Near m M w)
    {D : Digits} (hD : D ⊆ digs L) :
    0 ≤ varB D w ∧ varB D w ≤ D.card * (M / Real.sqrt m * 7)^2 := by
  unfold varB
  constructor
  · exact sum_nonneg fun d hd =>
      mul_nonneg (sq_nonneg _) (h.2.1 d (mem_digs.mp (hD hd)).1).1
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun d hd => ?_
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  obtain ⟨hv,hv'⟩ := h.2.1 d (mem_digs.mp (hD hd)).1
  exact mul_le_mul (wt_sq_bd hf hw d) (by linarith) hv (by positivity)

lemma variance_sum (h : SingleMom) (hf : Fit m L) (p : Layout m L s) (hw : Near m M w) :
    (∑ i ∈ range p.k, varB (p.B i) w) ≤ 65 * M^2 * 49 := by
  have hd : (↑(range p.k) : Set ℕ).PairwiseDisjoint p.B :=
    fun i hi j hj hij => p.disj i (mem_range.mp hi) j (mem_range.mp hj) hij
  have hu : (range p.k).biUnion p.B ⊆ digs L :=
    biUnion_subset.mpr fun i hi => p.sub i (mem_range.mp hi)
  have hc : (((range p.k).biUnion p.B).card : ℝ) ≤ 65 * m := by
    exact_mod_cast (card_le_card hu).trans (card_digs hf)
  unfold varB
  rw [← sum_biUnion hd]
  refine (variance h hf hw hu).2.trans ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_)
  have hm : (0 : ℝ) < m := by exact_mod_cast hf.pos
  rw [mul_pow, div_pow, Real.sq_sqrt hm.le]
  field_simp
  exact le_of_eq (by ring)

lemma small (h : SingleMom) (hf : Fit m L) (p : Layout m L s) (hM : 0 < M)
    (hw : Near m M w) (hs : 0 < s) {t : ℝ} (ht : t ≤ 1/8) (hq : 35*M / (s:ℝ)^2 ≤ t)
    (i : ℕ) (hi : i < p.k) :
    (0 ≤ varB (p.B i) w ∧ quad * varB (p.B i) w ≤ 1/2) ∧
      ∀ n, |valD (p.B i) w n| ≤ t := by
  have hms : (s : ℝ)^4 ≤ Real.sqrt m := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [← pow_mul]
    exact_mod_cast p.lower
  have hc : ((p.B i).card : ℝ) * (M / Real.sqrt m * 7) ≤ t := by
    have hc' : ((p.B i).card : ℝ) ≤ 5 * (s : ℝ)^2 := by exact_mod_cast p.card i hi
    calc
      _ ≤ (5 * (s:ℝ)^2) * (M / (s:ℝ)^4 * 7) := by gcongr
      _ = 35 * M / (s:ℝ)^2 := by field_simp; ring
      _ ≤ t := hq
  obtain ⟨h0,hv⟩ := variance h hf hw (p.sub i hi)
  have hv' : varB (p.B i) w ≤ (1/8:ℝ)^2 := by
    have hc2 : ((p.B i).card : ℝ) ≤ ((p.B i).card : ℝ)^2 := by
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (p.B i).card
    refine hv.trans ((mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)).trans ?_)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hc.trans ht) _
  refine ⟨⟨h0, (mul_le_mul quad_bounds.2 hv' h0 (by norm_num)).trans (by norm_num)⟩, ?_⟩
  intro n
  unfold valD
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hc)
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun d hd => ?_
  rw [abs_mul]
  exact mul_le_mul (wt_bd hf hw d) (h.1 d (mem_digs.mp (p.sub i hi hd)).1 n)
    (abs_nonneg _) (by positivity)

lemma factor {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1/2) : Real.exp (-(2*x)) ≤ 1-x := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc
    1 ≤ (1-x) * (2*x+1) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)

theorem bound : SingleMom → LocalMom → Taylor := by
  intro h hm M hM
  let S := 65 * M^2 * 49
  have hS : 0 ≤ S := by unfold S; positivity
  refine ⟨Real.exp (-(2 * (quad * S))), Real.exp_pos _, ?_⟩
  intro ε hε
  let t := min (1/8 : ℝ) (ε / (512 * (1+S)))
  have ht0 : 0 < t := by unfold t; positivity
  have ht : t ≤ 1/8 := min_le_left _ _
  have het : t * (512 * (1+S)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hsmall : ∀ᶠ s : ℕ in atTop, 35*M / (s:ℝ)^2 ≤ t :=
    (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_div_atTop
      (35*M)).eventually_le_const ht0
  filter_upwards [hm M t hM ht0, hsmall, eventually_gt_atTop 0] with s hmom hq hs
  intro m L hf p w hw
  have hv := small h hf p hM hw hs ht hq
  have hsum : (∑ i ∈ range p.k, varB (p.B i) w) ≤ S := variance_sum h hf p hw
  have hx (i) (hi : i < p.k) := mul_nonneg quad_bounds.1 (hv i hi).1.1
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact ⟨sub_nonneg.mpr ((hv i hi).1.2.trans (by norm_num)), sub_le_self _ (hx i hi)⟩
  · calc
      _ ≤ Real.exp (-(2 * (quad * ∑ i ∈ range p.k, varB (p.B i) w))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum quad_bounds.1) (by norm_num)))
      _ ≤ _ := by
        rw [mul_sum, mul_sum, ← sum_neg_distrib, Real.exp_sum]
        refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) ?_
        intro i hi
        exact factor (hx i (mem_range.mp hi)) (hv i (mem_range.mp hi)).1.2
  · obtain ⟨E, hE, hEs, hEm⟩ := hmom m L hf p w hw
    refine ⟨fun i => 512 * (E i + t * varB (p.B i) w), ?_, ?_, ?_⟩
    · intro i hi
      exact mul_nonneg (by norm_num) (add_nonneg (hE _ hi) (mul_nonneg ht0.le (hv i hi).1.1))
    · rw [← mul_sum, sum_add_distrib, ← mul_sum]
      exact (mul_le_mul_of_nonneg_left (add_le_add hEs
        (mul_le_mul_of_nonneg_left hsum ht0.le)) (by norm_num)).trans (by linarith only [het])
    · intro i hi a
      exact average (p.pos i hi) (f := fun n => valD (p.B i) w (a+n)) ht0.le ht
        (fun n => (hv i hi).2 _) (hEm i hi a)

end
end DM.DTaylor

/- 25. Restoring the omitted digits -/

namespace DM.DDrop
open Finset Filter

lemma all_digits (L : Len) (w : Ang) (n : ℕ) : dot L w n = valD (digs L) w n := by
  unfold dot valD digs
  rw [sum_biUnion]
  · refine sum_congr rfl fun b hb => ?_
    rw [sum_image]
    · rfl
    · exact fun i _ j _ h => congrArg Prod.snd h
  · intro b _ c _ h
    apply disjoint_left.mpr
    simp only [mem_image]
    rintro _ ⟨i,_,rfl⟩ ⟨j,_,e⟩
    exact h (congrArg Prod.fst e.symm)

variable {m s : ℕ} {L : Len} {M : ℝ} {w : Ang}

lemma mean_abs {N : ℕ} (f : ℕ → ℝ) {z : ℝ} (hz : 0 < z)
    (h : (∑ n ∈ range N, f n ^ 2) ≤ N*z^2) :
    (∑ n ∈ range N, |f n|) ≤ N*z := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*z)
  rw [mul_sum]
  refine (sum_le_sum (g := fun n => f n^2 + z^2) (fun n _ => ?_)).trans ?_
  · nlinarith [sq_nonneg (|f n| - z), sq_abs (f n)]
  · rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    linarith

lemma one_base (h : SingleMom) (hf : Fit m L) (hw : Near m M w)
    {D : Digits} (hD : D ⊆ digs L) {b : ℕ} (hb : b ∈ bases) (he : ∀ d ∈ D, d.1 = b) :
    (∑ n ∈ range (T m), valD D w (2 * T m + n)^2) ≤
    6 * T m * (D.card * (M / Real.sqrt m * 7)^2) := by
  let N := b ^ L b
  have hn : 0 < N := pow_pos (by have := b_bounds hb; omega) _
  have hper (d : Digit) (hd : d ∈ D) : per d ∣ N := by
    have hi := (mem_digs.mp (hD hd)).2
    rw [per, he d hd]
    rw [he d hd] at hi
    exact Nat.pow_dvd_pow _ hi
  have hav : rav N (fun n => valD D w (0+n)^2) = varB D w := by
    rw [← sub_eq_zero,DLocal.second_sub]
    refine sum_eq_zero fun d hd => sum_eq_zero fun f hF => ?_
    have hdv : max (per d) (per f) ∣ N := by
      rcases max_choice (per d) (per f) with u | u
      · rw [u]; exact hper d hd
      · rw [u]; exact hper f hF
    rw [h.2.2.2.2 d f (by rwa [he d hd]) ((he d hd).trans (he f hF).symm) N hdv hn,
      sub_self, mul_zero]
  simp only [rav, zero_add] at hav
  rw [inv_mul_eq_div, div_eq_iff (by positivity : (N:ℝ) ≠ 0), mul_comm (varB D w)] at hav
  calc
    _ ≤ ∑ n ∈ range (2*T m+T m), valD D w n ^2 := by
      rw [sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ ∑ n ∈ range N, valD D w n ^2 := sum_le_sum_of_subset_of_nonneg
      (range_mono (by have := hf.high b hb; unfold N; omega)) (fun i _ _ => sq_nonneg _)
    _ = (N:ℝ)*varB D w := hav
    _ ≤ _ := mul_le_mul (by exact_mod_cast hf.low b hb) (DTaylor.variance h hf hw hD).2
      (DTaylor.variance h hf hw hD).1 (by positivity)

lemma total (h : SingleMom) (hf : Fit m L) (hw : Near m M w)
    {D : Digits} (hD : D ⊆ digs L) {z : ℝ} (hz : 0 < z)
    (hu : 6 * (D.card * (M / Real.sqrt m * 7)^2) ≤ z^2) :
    (∑ n ∈ range (T m), |valD D w (2*T m+n)|) ≤ 5 * (T m:ℝ) * z := by
  let B (b : ℕ) := D.filter (fun d => d.1 = b)
  have hv (n : ℕ) : valD D w n = ∑ b ∈ bases, valD (B b) w n :=
    (sum_fiberwise_of_maps_to (g := Prod.fst) (fun d hd => (mem_digs.mp (hD hd)).1)
      (fun d => wt w d * xc d n)).symm
  simp_rw [hv]
  apply le_trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
  rw [sum_comm, mul_assoc]
  have he : (5:ℝ) * ((T m:ℝ)*z) = ∑ _ ∈ bases, ((T m:ℝ)*z) := by
    rw [sum_const, show bases.card = 5 by decide, nsmul_eq_mul]; norm_num
  rw [he]
  refine sum_le_sum fun b hb => mean_abs _ hz ?_
  refine (one_base h hf hw ((filter_subset _ D).trans hD) hb (fun d hd => (mem_filter.mp hd).2)).trans ?_
  have hc : ((B b).card:ℝ) ≤ D.card := by exact_mod_cast card_filter_le D (fun d => d.1 = b)
  rw [mul_comm (6:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 6))
    hu) (Nat.cast_nonneg _)

lemma small {z : ℝ} (hz : 0 < z) (hs : (0:ℕ) < s)
    (h : 29400000 * M^2 / z^2 ≤ (s:ℝ)) (hm : s^8 ≤ m)
    {r : ℕ} (hr : r ≤ 100000*s^7) :
    6 * (r * (M / Real.sqrt m * 7)^2) ≤ z^2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from lt_of_lt_of_le (by positivity) hm)
  rw [mul_pow, div_pow, Real.sq_sqrt hm'.le]
  have h1 := (div_le_iff₀ (by positivity : 0 < z^2)).mp h
  have h2 : (r:ℝ) ≤ 100000*(s:ℝ)^7 := by exact_mod_cast hr
  have h3 : (s:ℝ)^8 ≤ m := by exact_mod_cast hm
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (s:ℝ)^7),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg M), mul_le_mul_of_nonneg_right h3 (sq_nonneg z)]

theorem bound : SingleMom → Discard := by
  intro h M ε _ hε
  let z := ε/80
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨S,hS⟩ := exists_nat_gt (29400000 * M^2 / z^2)
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop 1] with s hs hs' m L hf p w hw
  let U := (range p.k).biUnion p.B
  have hU : U ⊆ digs L := biUnion_subset.mpr fun i hi => p.sub i (mem_range.mp hi)
  have ht : 0 < T m := by unfold T; positivity
  have hz' := small hz hs' (hS.le.trans (Nat.cast_le.mpr hs)) p.lower p.lost
  have he := total h hf hw (sdiff_subset (s := digs L) (t := U)) hz hz'
  rw [phi, phB, cav, cav, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity : (0:ℝ) < T m), ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 16)).trans (by unfold z; linarith)))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  refine (DRes.phase_lip _ _).trans ?_
  rw [all_digits, valD, valD, ← sum_sdiff_eq_sub hU]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

end DM.DDrop

/- 26. Removing successive blocks by averaging over short shifts -/

namespace DM.DTel
open Finset Filter
noncomputable section

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simpa [e] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma const_avg {N : ℕ} (hN : 0 < N) (z : ℂ) : cav N (fun _ => z) = z := by
  simp [cav, nsmul_eq_mul, hN.ne']

lemma avg_le {N : ℕ} (hN : 0 < N) {f g : ℕ → ℂ} {C : ℝ}
    (hb : ∀ i < N, ‖f i - g i‖ ≤ C) : ‖cav N f - cav N g‖ ≤ C := by
  rw [cav, cav, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity : (0:ℝ) < N), ← sum_sub_distrib]
  simpa [nsmul_eq_mul] using norm_sum_le_of_le (range N) (f := fun i => f i - g i)
    (n := fun _ => C) fun i hi => hb i (mem_range.mp hi)

lemma slide {A : Type*} [AddCommGroup A] (u : ℕ → A) (N h : ℕ) :
    (∑ n ∈ range N, u (n+h)) - ∑ n ∈ range N, u n =
      ∑ j ∈ range h, (u (N+j) - u j) := by
  rw [sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
  simp_rw [Nat.add_comm _ h]
  rw [add_comm, ← sum_range_add, add_comm (∑ j ∈ range h, u (N+j)),
    ← sum_range_add, Nat.add_comm h N]

-- A monotone function q records the jumps of the higher digits.
lemma shift_le (N h : ℕ) (f g : ℕ → ℂ) (q : ℕ → ℝ) (Q : ℝ)
    (hf : ∀ n, ‖f n‖ = 1) (hg : ∀ n, ‖g n‖ = 1)
    (hv : ∀ n, ‖g (n+h) - g n‖ ≤ 2 * (q (n+h) - q n))
    (hq : ∀ j < h, q (N+j) - q j ≤ Q) :
    ‖cav N (fun n => f n * g n) - cav N (fun n => f (n+h) * g n)‖ ≤
      2 * h * (1+Q) / N := by
  rw [cav, cav, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ range N, f (n+h) * g (n+h)) _).trans
  calc
    _ ≤ (∑ _j ∈ range h, (2:ℝ)) + 2 * ∑ j ∈ range h, (q (N+j) - q j) := by
      apply add_le_add
      · rw [norm_sub_rev, slide (fun n => f n * g n)]
        apply norm_sum_le_of_le
        intro j _
        exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul, hf, hf, hg, hg]; norm_num)
      · rw [← sum_sub_distrib, ← slide, ← sum_sub_distrib, mul_sum]
        apply norm_sum_le_of_le
        intro n _
        rw [← mul_sub, norm_mul, hf, one_mul]
        exact hv n
    _ ≤ (∑ _j ∈ range h, (2:ℝ)) + 2 * ∑ _j ∈ range h, Q := by
      gcongr with j hj
      exact hq j (mem_range.mp hj)
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

def jumps (D : Digits) (n : ℕ) : ℕ := ∑ d ∈ D, n / d.1 ^ d.2

lemma jumps_mono (D : Digits) : Monotone (jumps D) :=
  fun _ _ h => sum_le_sum fun _ _ => Nat.div_le_div_right h

lemma variation (D : Digits) (w : Ang) (n h : ℕ) :
    ‖e (valD D w (n+h)) - e (valD D w n)‖ ≤
      2 * ((jumps D (n+h) : ℝ) - jumps D n) := by
  have hm (d : Digit) (_ : d ∈ D) : n / d.1 ^ d.2 ≤ (n+h) / d.1 ^ d.2 :=
    Nat.div_le_div_right (Nat.le_add_right _ _)
  by_cases hc : ∀ d ∈ D, n / d.1 ^ d.2 = (n+h) / d.1 ^ d.2
  · have he : valD D w n = valD D w (n+h) := by
      apply sum_congr rfl
      intro d hd
      simp only [xc, cent, dig, hc d hd]
    rw [he, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Nat.cast_le.mpr (sum_le_sum hm)))
  · push Not at hc
    obtain ⟨d, hd, hne⟩ := hc
    have hl : jumps D n + 1 ≤ jumps D (n+h) :=
      sum_lt_sum hm ⟨d, hd, lt_of_le_of_ne (hm d hd) hne⟩
    have hl' : (jumps D n : ℝ) + 1 ≤ jumps D (n+h) := by exact_mod_cast hl
    exact (norm_sub_le _ _).trans (by rw [norm_e, norm_e]; linarith)

variable {m s W : ℕ} {L : Len} {D : Digits}

lemma jumps_le (hf : Fit m L) (hd : D ⊆ digs L) (hh : 2^s * W ≤ T m)
    (gap : ∀ d ∈ D, 2^s * W ≤ per d) :
    2^s * W * (1 + jumps D (4*T m)) ≤ 1821 * m * T m := by
  have hj : 2^s * W * jumps D (4*T m) ≤ 65*m * (4*T m*7) := by
    rw [jumps, mul_sum]
    calc
      _ ≤ ∑ _d ∈ D, 4*T m*7 := by
        apply sum_le_sum
        intro d h
        calc
          _ ≤ per d * (4*T m / d.1 ^ d.2) := Nat.mul_le_mul_right _ (gap d h)
          _ = d.1 ^ d.2 * (4*T m / d.1 ^ d.2) * d.1 := by
            rw [per, pow_succ, mul_right_comm]
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_div_le _ _) (b_bounds (mem_digs.mp (hd h)).1).2
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card hd).trans (card_digs hf))
  rw [mul_add, mul_one]
  apply (Nat.add_le_add (hh.trans (Nat.le_mul_of_pos_left (T m) hf.pos)) hj).trans
  exact le_of_eq (by ring)

lemma factor_avg {N : ℕ} (hN : 0 < N) (hW : 0 < W) (f g : ℕ → ℂ)
    {c : ℂ} {E C : ℝ} (hg : ∀ n, ‖g n‖ = 1)
    (hs : ∀ h < W, ‖cav N (fun n => f n * g n) - cav N (fun n => f (n+h) * g n)‖ ≤ C)
    (he : ∀ n, ‖cav W (fun h => f (n+h)) - c‖ ≤ E) :
    ‖cav N (fun n => f n * g n) - c * cav N g‖ ≤ E + C := by
  have swap : cav W (fun h => cav N (fun n => f (n+h) * g n)) =
      cav N (fun n => cav W (fun h => f (n+h)) * g n) := by
    unfold cav
    simp_rw [mul_assoc, sum_mul, ← mul_sum]
    rw [sum_comm, mul_left_comm]
  rw [add_comm]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (cav N (fun n =>
    cav W (fun h => f (n+h)) * g n)) _).trans
  apply add_le_add
  · rw [← swap, ← const_avg hW (cav N (fun n => f n * g n))]
    exact avg_le hW hs
  · have hc : c * cav N g = cav N (fun n => c * g n) := by
      rw [cav, cav, ← mul_sum, mul_left_comm]
    rw [hc]
    apply avg_le hN
    intro n _
    rw [← sub_mul, norm_mul, hg, mul_one]
    exact he n

lemma one_block {B : Digits} (hf : Fit m L) (hp : 0 < W) (hh : 2^s * W ≤ T m)
    (hd : D ⊆ digs L) (disj : Disjoint B D) (gap : ∀ d ∈ D, 2^s * W ≤ per d)
    (w : Ang) {c : ℂ} {E : ℝ} (he : ∀ a, ‖phaseAvg B w W a - c‖ ≤ E) :
    ‖phB m (B ∪ D) w - c * phB m D w‖ ≤ E + 3642 * m / 2^s := by
  let f n := e (valD B w (2*T m+n))
  let g n := e (valD D w (2*T m+n))
  have hT : 0 < T m := by unfold T; positivity
  have hfg : phB m (B ∪ D) w = cav (T m) (fun n => f n * g n) := by
    simp only [phB, f, g, valD, sum_union disj, e, Complex.ofReal_add,
      mul_add, add_mul, Complex.exp_add]
  rw [hfg]
  apply factor_avg hT hp f g (fun _ => norm_e _)
  · intro h hw
    refine (shift_le (T m) h f g (fun n => jumps D (2*T m+n)) (jumps D (4*T m))
      (fun _ => norm_e _) (fun _ => norm_e _) ?_ ?_).trans ?_
    · intro n
      simpa only [g, Nat.add_assoc] using variation D w (2*T m+n) h
    · intro j hj
      have hw' : W ≤ T m := (Nat.le_mul_of_pos_left W (show 0 < 2^s by positivity)).trans hh
      exact (sub_le_self _ (by positivity)).trans (Nat.cast_le.mpr (jumps_mono D (by omega)))
    · have hl : 2^s * h * (1 + jumps D (4*T m)) ≤ 1821 * m * T m :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw.le)).trans (jumps_le hf hd hh gap)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      norm_cast
      linarith only [hl]
  · intro n
    simpa only [phaseAvg, f, Nat.add_assoc] using he (2*T m+n)

lemma product_le (hf : Fit m L) (p : Layout m L s) (w : Ang)
    (hw : ∀ i < p.k, 0 ≤ blockFactor (p.B i) w ∧ blockFactor (p.B i) w ≤ 1)
    (E : ℕ → ℝ) (he : ∀ i < p.k, ∀ a, ‖phaseAvg (p.B i) w (p.W i) a -
      (blockFactor (p.B i) w : ℂ)‖ ≤ E i) (I : Finset ℕ) (hI : I ⊆ range p.k) :
    ‖phB m (I.biUnion p.B) w - ((∏ i ∈ I, blockFactor (p.B i) w : ℝ) : ℂ)‖ ≤
      ∑ i ∈ I, (E i + 3642 * m / 2^s) := by
  induction I using Finset.induction_on_min with
  | empty =>
    have hT : 0 < T m := by unfold T; positivity
    simp [phB, valD, e, const_avg hT]
  | insert i I hmin ih =>
    obtain ⟨hi, hI⟩ := insert_subset_iff.mp hI
    have hi := mem_range.mp hi
    have hk (j) (hj : j ∈ I) := mem_range.mp (hI hj)
    have hd : I.biUnion p.B ⊆ digs L := biUnion_subset.mpr fun j hj => p.sub j (hk j hj)
    have disj : Disjoint (p.B i) (I.biUnion p.B) :=
      (disjoint_biUnion_right ..).mpr fun j hj => p.disj i hi j (hk j hj) (hmin j hj).ne
    have gap : ∀ d ∈ I.biUnion p.B, 2^s * p.W i ≤ per d := by
      intro d hd
      obtain ⟨j, hj, hd⟩ := mem_biUnion.mp hd
      exact p.gap i hi j (hk j hj) (hmin j hj) d hd
    have hs := one_block hf (p.pos i hi) (p.high i hi) hd disj gap w (he i hi)
    have hni : i ∉ I := fun h => lt_irrefl i (hmin i h)
    rw [biUnion_insert, prod_insert hni, sum_insert hni, Complex.ofReal_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hs ?_)
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw i hi).2).trans (ih hI)

theorem bound : Telescope := by
  intro ε hε
  filter_upwards [poly_small 16 (show 0 < ε / (13*3642*256^2) by positivity)] with s hs
  intro m L hf p w hw E _ hsum he
  apply (product_le hf p w hw E he _ (Subset.refl _)).trans
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, two_mul]
  apply add_le_add hsum
  have hm : (m : ℝ) ≤ 256 * (s : ℝ)^8 := by exact_mod_cast p.upper
  have hk : (p.k : ℝ) ≤ 13 * m := by exact_mod_cast p.count
  calc
    _ ≤ (13 * (256 * (s : ℝ)^8)) * (3642 * (256 * (s : ℝ)^8) / 2^s) := by
      gcongr
      exact hk.trans (by gcongr)
    _ = (s:ℝ)^16 / 2^s * (13*3642*256^2) := by ring
    _ ≤ ε := (le_div_iff₀ (by positivity)).mp hs

end
end DM.DTel

/- 27. Combination of the estimates -/

namespace DM
open Filter

lemma correlation : SingleCRT → DoubleCRT → SingleDecay → DoubleDecay → CorrDecay := by
  rintro hs hd ⟨C,c,hC,hc,sc⟩ ⟨D,d,hD,hd',dc⟩
  let F := C+D+1
  let u := min c (d/4)
  have hu : 0 < u := by unfold u; positivity
  have hf : 1 ≤ F := by unfold F; linarith
  refine ⟨F,u,by linarith,hu,?_⟩
  filter_upwards [sc,dc] with k h1 h2 w b hb i hi
  by_cases h : b = 6
  · subst b
    have hs' : D ≤ F^4 := (show D ≤ F by unfold F; linarith).trans
      (le_self_pow₀ hf (by decide))
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by unfold F; positivity)
    refine ((hd k w).trans (h2 w i hi)).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    apply mul_le_mul hs' _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (show u ≤ d/4 from min_le_right _ _)
      (by positivity : 0 ≤ k * defct w 6 i ^ 2)]
  · apply ((hs k w b hb h).trans (h1 w b hb h i hi)).trans
    apply mul_le_mul (show C ≤ F by unfold F; linarith) _ (Real.exp_pos _).le (by linarith)
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    gcongr
    exact min_le_left _ _

lemma central_estimate (ha : Arrange) (ht : Taylor) (hd : Discard) (hs : Telescope) :
    Central := by
  intro M hM
  obtain ⟨δ,hδ,hb⟩ := ht M hM
  let ε := δ/6
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨S,hS⟩ := eventually_atTop.1 (((hb ε he).and (hd M ε hM he)).and (hs ε he))
  refine ⟨δ/2,by positivity,?_⟩
  filter_upwards [ha S] with m hu L hf w hw
  obtain ⟨s,hle,⟨p⟩⟩ := hu L hf
  obtain ⟨⟨h0,h1⟩,h2⟩ := hS s hle
  obtain ⟨h3,h4,E,hE,hE',hf'⟩ := h0 m L hf p w hw
  have hb' := add_le_add (h1 m L hf p w hw) (h2 m L hf p w h3 E hE hE' hf')
  simp only [← dist_eq_norm] at hb'
  replace hb' := (dist_triangle _ _ _).trans hb'
  rw [dist_eq_norm] at hb'
  have hv := (Complex.abs_re_le_norm _).trans hb'
  rw [Complex.sub_re,Complex.ofReal_re, abs_le] at hv
  unfold ε at hv
  linarith

theorem eventually_balanced : ∀ᶠ m : ℕ in atTop, ∀ L : Len, Fit m L →
    ∃ n : ℕ, 2*T m ≤ n ∧ 0 < n ∧ ∀ b : ℕ, 2 ≤ b → b ≤ 8 →
      2*(Nat.digits b n).sum = (b-1)*(Nat.digits b n).length := by
  have hm := DOrtho.bound
  have hx := DCross.bound hm (DFar.bound hm) (DSparse.bound (DRat.bound hm))
  have hc := central_estimate DLayout.arrange (DTaylor.bound hm (DLocal.bound hm hx))
    (DDrop.bound hm) DTel.bound
  have hd := DShift.lift (correlation DPrime.bound DBox.bound DSingle.decay DDouble.decay)
  filter_upwards [DTail.positive hc (DRes.near hc hd) (DGrid.grid_decay hd)] with m h L hf
  obtain ⟨n,lo,hi,hy⟩ := DInv.detect hf (h L hf)
  exact ⟨n,lo,DNum.balance hf lo hi hy⟩

end DM

namespace DM
open OMA.S_oeis_a144812

theorem infinite_balanced : Set.Infinite {n : ℕ | IdealThrough 8 n} := by
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.1 eventually_balanced
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨m,hm,L,hf⟩ := DNum.windows (a+K)
  obtain ⟨n,hn,h⟩ := hK m (by omega) L hf
  refine ⟨n,h,?_⟩
  have hp : 12*m-2 < T m := Nat.lt_two_pow_self
  omega

-- Jason Yuen recorded this witness in OEIS A364714.
-- For the direct finite check see also @mariebks, desk note 903869 and
-- https://github.com/lefttosolve2/open-math-agents/blob/59ac45ad261495841f96808f23e7bdf2d78671c0/proofs/oeis-a144812.R1.H1.lean
set_option maxRecDepth 8192 in
theorem ten : IdealThrough 10 789731071815355740 := by
  refine ⟨by decide, ?_⟩
  intro b hb hB
  interval_cases b <;> decide +kernel

end DM

theorem OMA.solution : type_of% @OMA.S_oeis_a144812.main := by
  intro _
  exact ⟨DM.infinite_balanced, _, DM.ten⟩
