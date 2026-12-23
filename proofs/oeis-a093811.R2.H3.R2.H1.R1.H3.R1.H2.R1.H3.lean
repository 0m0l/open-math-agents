import OMAReductions.R_oeis_a093811_R2_H3_R2_H1_R1_H3_R1_H2_R1

/-! Part of the record at 10^13-4: every positive m below 10^13-4 in the numbers whose last three digits are one of the sixty listed residues has
digitProductSum m < 94*9^11. The numbers are sorted by their last two or three digits (tiers of residues, one 64-bit lane per
residue; this part uses tier T3b). For an interval of leading parts the sum over the cofactors q is bounded segment by segment,
and the certificates below say how fine each segment is cut; the remaining exceptional numbers are bounded from their factorisation,
which the kernel computes. -/
-- Source: the tier tables, the cap functions, the spaced tail bound and their proofs are copied from the merged proof of
-- Source: oeis-a093811.R1.H3.R1.H1.R1.H3 by @huynd2210 (records at 10^k-2, k = 9..12), with 23 more residues moved between two tiers.
-- Credit: @huynd2210
-- Source: the evaluators, partitions, certificate trees and exception bound are those of the proof of oeis-a093811.R2.H3.R2.H1.R1.H2
-- Source: (records for 9 <= K <= 11, agent Claude Code, model claude-opus-5-6); new here: 64-bit lanes, factor lists of exceptional
-- Source: numbers computed in the kernel, the certificates for K = 13.
-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-5)
namespace A093C
open Finset OMA.S_oeis_a093811
theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
noncomputable def cnat (b : Bool) (x y : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) y x b
noncomputable def letNat (v : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.casesOn (Nat.add v 1) (f 0) f
theorem letNat_eq (v : ℕ) (f : ℕ → ℕ) : letNat v f = f v := rfl
def larger (a b : ℕ) : ℕ := Nat.add a (Nat.sub b a)
def smaller (a b : ℕ) : ℕ := Nat.sub a (Nat.sub a b)
theorem larger_eq (a b : ℕ) : larger a b = max a b := by
  change a + (b - a) = max a b; omega
theorem smaller_eq (a b : ℕ) : smaller a b = min a b := by
  change a - (a - b) = min a b; omega
theorem cnat_eq (b : Bool) (x y : ℕ) : cnat b x y = if b = true then x else y := by
  cases b <;> rfl
theorem cnat_beq (a b x y : ℕ) : cnat (Nat.beq a b) x y = if a = b then x else y := by
  by_cases h : a = b
  · rw [if_pos h, show Nat.beq a b = true from Nat.beq_eq.mpr h]; rfl
  · have hf : Nat.beq a b = false := Bool.eq_false_iff.mpr fun p => h (Nat.beq_eq.mp p)
    rw [if_neg h, hf]; rfl
theorem cnat_blt (a b x y : ℕ) : cnat (Nat.blt a b) x y = if a < b then x else y := by
  by_cases h : a < b
  · rw [if_pos h, show Nat.blt a b = true from Nat.blt_eq.mpr h]; rfl
  · have hf : Nat.blt a b = false := Bool.eq_false_iff.mpr fun p => h (Nat.blt_eq.mp p)
    rw [if_neg h, hf]; rfl
def dp (n : ℕ) : ℕ := (Nat.digits 10 n).prod
theorem dp_zero : dp 0 = 1 := rfl
theorem dp_step {n : ℕ} (h : 0 < n) : dp n = n % 10 * dp (n / 10) := by
  simp only [dp, Nat.digits_def' (by decide : 1 < 10) h, List.prod_cons]
theorem dp_le_self {n : ℕ} (h : 0 < n) : dp n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 10
    · simp only [dp, Nat.digits_of_lt 10 n h.ne' small, List.prod_singleton, le_refl]
    have qp : 0 < n / 10 := Nat.div_pos (by omega) (by decide)
    rw [dp_step h]
    have le := Nat.mul_le_mul (by omega : n % 10 ≤ 9) (ih _ (Nat.div_lt_self h (by decide)) qp)
    omega
theorem dp_le_succ (n : ℕ) : dp n ≤ n + 1 := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [dp]
  · exact (dp_le_self (Nat.pos_of_ne_zero h)).trans (Nat.le_succ _)
theorem dp_suffix_bound (n s : ℕ) : dp n ≤ dp (n / 10 ^ s) * 9 ^ s := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    have h : dp n ≤ dp (n / 10) * 9 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [dp]
      rw [dp_step (Nat.pos_of_ne_zero hn), Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    calc
      _ ≤ _ := h.trans (Nat.mul_le_mul_right 9 (ih (n / 10)))
      _ = _ := by rw [Nat.div_div_eq_div_mul, pow_succ' 10, pow_succ 9, Nat.mul_assoc]
theorem dp_same_block {n hi : ℕ} (u : n ≤ hi) (eq : n / 10 = hi / 10) : dp n ≤ dp hi := by
  by_cases z : n = 0
  · subst n
    have lt : hi < 10 := by omega
    by_cases hz : hi = 0
    · simp [hz]
    simp [dp, Nat.digits_of_lt 10 hi hz lt]
    omega
  have pos := Nat.pos_of_ne_zero z
  rw [dp_step pos, dp_step (by omega : 0 < hi), eq]
  exact Nat.mul_le_mul_right _ (by omega)
theorem ub2_level {n lo hi r : ℕ} (hr : 1 ≤ r) (hl : lo ≤ n) (hh : n ≤ hi)
    (hne : lo / 10 ^ r ≠ hi / 10 ^ r) (heq : lo / 10 ^ (r + 1) = hi / 10 ^ (r + 1)) :
    dp n ≤ max (9 ^ (r - 1) * dp (hi / 10 ^ (r - 1))) (9 ^ r * dp (hi / 10 ^ r - 1)) := by
  have hlo_lt : lo / 10 ^ r < hi / 10 ^ r :=
    lt_of_le_of_ne (Nat.div_le_div_right (hl.trans hh)) hne
  have hq_lo : lo / 10 ^ r ≤ n / 10 ^ r := Nat.div_le_div_right hl
  have hq_hi : n / 10 ^ r ≤ hi / 10 ^ r := Nat.div_le_div_right hh
  by_cases htop : n / 10 ^ r = hi / 10 ^ r
  · apply le_trans _ (le_max_left _ _)
    have hdiv : (n / 10 ^ (r - 1)) / 10 = (hi / 10 ^ (r - 1)) / 10 := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel hr, htop]
    have hle := dp_same_block (Nat.div_le_div_right hh) hdiv
    calc
      dp n ≤ dp (n / 10 ^ (r - 1)) * 9 ^ (r - 1) := dp_suffix_bound n (r - 1)
      _ ≤ dp (hi / 10 ^ (r - 1)) * 9 ^ (r - 1) := Nat.mul_le_mul_right _ hle
      _ = 9 ^ (r - 1) * dp (hi / 10 ^ (r - 1)) := Nat.mul_comm _ _
  · apply le_trans _ (le_max_right _ _)
    have hq_le : n / 10 ^ r ≤ hi / 10 ^ r - 1 := by omega
    have hblock : (n / 10 ^ r) / 10 = (hi / 10 ^ r - 1) / 10 := by
      have h1 : (lo / 10 ^ r) / 10 = (hi / 10 ^ r) / 10 := by
        simpa only [Nat.div_div_eq_div_mul, ← pow_succ] using heq
      have h2 : (lo / 10 ^ r) / 10 ≤ (n / 10 ^ r) / 10 := Nat.div_le_div_right hq_lo
      have h3 : (n / 10 ^ r) / 10 ≤ (hi / 10 ^ r - 1) / 10 := Nat.div_le_div_right hq_le
      have h4 : (hi / 10 ^ r - 1) / 10 ≤ (hi / 10 ^ r) / 10 := Nat.div_le_div_right (Nat.sub_le _ _)
      omega
    have hle := dp_same_block hq_le hblock
    calc
      dp n ≤ dp (n / 10 ^ r) * 9 ^ r := dp_suffix_bound n r
      _ ≤ dp (hi / 10 ^ r - 1) * 9 ^ r := Nat.mul_le_mul_right _ hle
      _ = 9 ^ r * dp (hi / 10 ^ r - 1) := Nat.mul_comm _ _
theorem ub2_level_le {hi r : ℕ} (hpos : 0 < hi / 10 ^ r) :
    max (9 ^ (r - 1) * dp (hi / 10 ^ (r - 1))) (9 ^ r * dp (hi / 10 ^ r - 1)) ≤ hi + 1 := by
  have h10 : 10 ^ r ≤ hi := by
    have := (Nat.le_div_iff_mul_le (by positivity : 0 < 10 ^ r)).mp hpos
    simpa using this
  have h9le (k : ℕ) : 9 ^ k ≤ 10 ^ k := Nat.pow_le_pow_left (by decide) k
  apply max_le
  · have hpos' : 0 < hi / 10 ^ (r - 1) := by
      have : 10 ^ (r - 1) ≤ 10 ^ r := Nat.pow_le_pow_right (by decide) (Nat.sub_le r 1)
      exact Nat.div_pos (this.trans h10) (by positivity)
    calc
      9 ^ (r - 1) * dp (hi / 10 ^ (r - 1))
          ≤ 10 ^ (r - 1) * (hi / 10 ^ (r - 1)) := Nat.mul_le_mul (h9le _) (dp_le_self hpos')
      _ ≤ hi := Nat.mul_div_le hi _
      _ ≤ hi + 1 := Nat.le_succ _
  · calc
      9 ^ r * dp (hi / 10 ^ r - 1)
          ≤ 10 ^ r * (hi / 10 ^ r) := by
            apply Nat.mul_le_mul (h9le r)
            have := dp_le_succ (hi / 10 ^ r - 1)
            omega
      _ ≤ hi := Nat.mul_div_le hi _
      _ ≤ hi + 1 := Nat.le_succ _
def lowProduct : ℕ → ℕ → ℕ
  | 0, _ => 1
  | w + 1, n => n % 10 * lowProduct w (n / 10)
theorem split_low_full (w n : ℕ) (long : 0 < w → 10 ^ (w - 1) ≤ n) :
    dp n = lowProduct w n * dp (n / 10 ^ w) := by
  induction w generalizing n with
  | zero => simp [lowProduct]
  | succ w ih =>
    have hn : 10 ^ w ≤ n := by simpa using long (by omega)
    have pos : 0 < n := (by positivity : 0 < (10 : ℕ) ^ w).trans_le hn
    have tail : 0 < w → 10 ^ (w - 1) ≤ n / 10 := by
      intro wp
      obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
      rw [pow_succ] at hn
      simpa using (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr hn
    rw [dp_step pos, lowProduct, ih _ tail, Nat.div_div_eq_div_mul, pow_succ' 10 w, mul_assoc]
theorem low_product_mod (w d : ℕ) : lowProduct w (d % 10 ^ w) = lowProduct w d := by
  induction w generalizing d with
  | zero => simp [lowProduct]
  | succ w ih =>
    rw [lowProduct, lowProduct, pow_succ', Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right ..), ih]
def tabD : ℕ := 0xb66888dde6655443cca214400a22407e1b05a12036090120008ddf86e57a4ecfc2f47e0fc00799b05e944438d82886c0d800655684ed0e384b421c5a0b400511203f0d82d0901b048090003ccd82f4a221c6c1443606c00288901f86c168480d82404800144480fc360b42406c12024000000000000000000000000000a22407e1b05a120360901200090200701805010030080100007e1c062150460e02a0700e0006c180541203c0c0240600c0005a140460f0320a01e0500a00048100380c0280801804008000360c02a0901e0601203006000240801c060140400c02004000120400e0300a020060100200000000000000000000000000008ddf86e57a4ecfc2f47e0fc007e1c062150460e02a0700e0006e58855d263d4c424c620c4005e950498fc348a81f8540a8004ed183d4d22bc8c1a44608c003f0e0310a82307015038070002f4a824c7e1a4540fc2a054001f87018854118380a81c038000fc380c42a08c1c0540e01c000000000000000000000000000799b05e944438d82886c0d8006c180541203c0c0240600c0005e950498fc348a81f8540a800511203f0d82d0901b04809000438f0348b4258781683c07800360c02a0901e0601203006000288901f86c168480d824048001b060150480f03009018030000d8300a824078180480c018000000000000000000000000000655684ed0e384b421c5a0b4005a140460f0320a01e0500a0004ed183d4d22bc8c1a44608c00438f0348b4258781683c07800384c82bc961f46412c32064002d0a023078190500f0280500021c781a45a12c3c0b41e03c00168501183c0c82807814028000b42808c1e0641403c0a014000000000000000000000000000511203f0d82d0901b0480900048100380c02808018040080003f0e0310a8230701503807000360c02a0901e06012030060002d0a023078190500f02805000240801c060140400c020040001b060150480f0300901803000120400e0300a0200601002000090200701805010030080100000000000000000000000000003ccd82f4a221c6c1443606c00360c02a0901e06012030060002f4a824c7e1a4540fc2a05400288901f86c168480d8240480021c781a45a12c3c0b41e03c001b060150480f0300901803000144480fc360b42406c12024000d8300a824078180480c0180006c180541203c0c0240600c000000000000000000000000000288901f86c168480d82404800240801c060140400c020040001f87018854118380a81c038001b060150480f0300901803000168501183c0c8280781402800120400e0300a02006010020000d8300a824078180480c018000902007018050100300801000048100380c0280801804008000000000000000000000000000144480fc360b42406c1202400120400e0300a02006010020000fc380c42a08c1c0540e01c000d8300a824078180480c018000b42808c1e0641403c0a01400090200701805010030080100006c180541203c0c0240600c00048100380c0280801804008000240801c060140400c020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b66888dde6655443cca214400a22407e1b05a12036090120008ddf86e57a4ecfc2f47e0fc00799b05e944438d82886c0d800655684ed0e384b421c5a0b400511203f0d82d0901b048090003ccd82f4a221c6c1443606c00288901f86c168480d82404800144480fc360b42406c12024000000000000000000000000000a22407e1b05a120360901200090200701805010030080100007e1c062150460e02a0700e0006c180541203c0c0240600c0005a140460f0320a01e0500a00048100380c0280801804008000360c02a0901e0601203006000240801c060140400c02004000120400e0300a020060100200000000000000000000000000008ddf86e57a4ecfc2f47e0fc007e1c062150460e02a0700e0006e58855d263d4c424c620c4005e950498fc348a81f8540a8004ed183d4d22bc8c1a44608c003f0e0310a82307015038070002f4a824c7e1a4540fc2a054001f87018854118380a81c038000fc380c42a08c1c0540e01c000000000000000000000000000799b05e944438d82886c0d8006c180541203c0c0240600c0005e950498fc348a81f8540a800511203f0d82d0901b04809000438f0348b4258781683c07800360c02a0901e0601203006000288901f86c168480d824048001b060150480f03009018030000d8300a824078180480c018000000000000000000000000000655684ed0e384b421c5a0b4005a140460f0320a01e0500a0004ed183d4d22bc8c1a44608c00438f0348b4258781683c07800384c82bc961f46412c32064002d0a023078190500f0280500021c781a45a12c3c0b41e03c00168501183c0c82807814028000b42808c1e0641403c0a014000000000000000000000000000511203f0d82d0901b0480900048100380c02808018040080003f0e0310a8230701503807000360c02a0901e06012030060002d0a023078190500f02805000240801c060140400c020040001b060150480f0300901803000120400e0300a0200601002000090200701805010030080100000000000000000000000000003ccd82f4a221c6c1443606c00360c02a0901e06012030060002f4a824c7e1a4540fc2a05400288901f86c168480d8240480021c781a45a12c3c0b41e03c001b060150480f0300901803000144480fc360b42406c12024000d8300a824078180480c0180006c180541203c0c0240600c000000000000000000000000000288901f86c168480d82404800240801c060140400c020040001f87018854118380a81c038001b060150480f0300901803000168501183c0c8280781402800120400e0300a02006010020000d8300a824078180480c018000902007018050100300801000048100380c0280801804008000000000000000000000000000144480fc360b42406c1202400120400e0300a02006010020000fc380c42a08c1c0540e01c000d8300a824078180480c018000b42808c1e0641403c0a01400090200701805010030080100006c180541203c0c0240600c00048100380c0280801804008000240801c060140400c02004000000000000000000000000000144480fc360b42406c1202400120400e0300a02006010020000fc380c42a08c1c0540e01c000d8300a824078180480c018000b42808c1e0641403c0a01400090200701805010030080100006c180541203c0c0240600c00048100380c0280801804008000240801c060140400c02004000240801c060140400c0200401
noncomputable def fN (v : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) (f 0) (fun m _ => f (Nat.succ m)) v
noncomputable def fB (v : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) v
noncomputable def dt (v : ℕ) : ℕ := Nat.mod (Nat.shiftRight tabD (Nat.mul 10 v)) 1024
noncomputable def dtz (n : ℕ) : ℕ := dt (Nat.add 1000 (Nat.mod n 1000))
noncomputable def dstep (F : ℕ → ℕ) (n : ℕ) : ℕ := Nat.mul (dtz n) (F (Nat.div n 1000))
noncomputable def dsel (F : ℕ → ℕ) (n : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ → ℕ) dt (dstep F) (Nat.ble 1000 n) n
noncomputable def dpq (n : ℕ) : ℕ := dsel (dsel (dsel (dsel dp))) n
noncomputable def ubF (w p h : ℕ) : ℕ :=
  fN (Nat.mul w (dpq p)) fun x => Nat.add x (Nat.sub (Nat.mul (Nat.mul 9 w) (dpq (Nat.sub h 1))) x)
noncomputable def ubL (top : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ _ => top)
    (fun _ ih w p l h => Bool.rec (motive := fun _ => ℕ) (ih (Nat.mul 9 w) h (Nat.div l 10) (Nat.div h 10))
        (ubF w p h) (Nat.beq (Nat.div l 10) (Nat.div h 10)))
noncomputable def ub (l h : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (ubL (Nat.succ h) 10 1 h (Nat.div l 10) (Nat.div h 10)) (dpq h) (Nat.beq (Nat.div l 10) (Nat.div h 10))

theorem fN_eq (v : ℕ) (f : ℕ → ℕ) : fN v f = f v := by cases v <;> rfl
theorem fB_eq (v : ℕ) (f : ℕ → Bool) : fB v f = f v := by cases v <;> rfl
theorem dt_lo : ∀ v < 1000, dt v = dp v := by decide +kernel
theorem dt_hi : ∀ v < 1000, dt (Nat.add 1000 v) = lowProduct 3 v := by decide +kernel
theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra c; rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt c)] at h; exact Bool.noConfusion h
theorem beq_false' {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  rintro rfl; rw [Nat.beq_refl] at h; exact Bool.noConfusion h
theorem dsel_eq {F : ℕ → ℕ} (hF : ∀ n, F n = dp n) (n : ℕ) : dsel F n = dp n := by
  unfold dsel
  cases h : Nat.ble 1000 n
  · exact dt_lo n (ble_false h)
  · have hn : 1000 ≤ n := Nat.le_of_ble_eq_true h
    change Nat.mul (dt (Nat.add 1000 (n % 1000))) (F (n / 1000)) = dp n
    rw [hF, dt_hi _ (Nat.mod_lt n (by decide)), nat_mul_eq, split_low_full 3 n (fun _ => by omega)]
    rw [show (1000 : ℕ) = 10 ^ 3 by decide, low_product_mod]
theorem dpq_eq (n : ℕ) : dpq n = dp n :=
  dsel_eq (dsel_eq (dsel_eq (dsel_eq fun _ => rfl))) n
theorem ubF_eq (w p h : ℕ) : ubF w p h = max (w * dp p) (9 * w * dp (h - 1)) := by
  unfold ubF; rw [fN_eq]
  change (w * dpq p) + (9 * w * dpq (h - 1) - w * dpq p) = _
  rw [dpq_eq, dpq_eq]; omega
theorem ubL_spec {n lo hi top : ℕ} (hl : lo ≤ n) (hh : n ≤ hi) (ht : hi + 1 ≤ top) (f r : ℕ)
    (hne : lo / 10 ^ (r + 1) ≠ hi / 10 ^ (r + 1)) :
    dp n ≤ ubL top f (9 ^ r) (hi / 10 ^ r) (lo / 10 ^ (r + 1)) (hi / 10 ^ (r + 1)) ∧
      (top = hi + 1 → ubL top f (9 ^ r) (hi / 10 ^ r) (lo / 10 ^ (r + 1)) (hi / 10 ^ (r + 1)) ≤ hi + 1) := by
  induction f generalizing r with
  | zero => exact ⟨((dp_le_succ n).trans (Nat.add_le_add_right hh 1)).trans ht, fun e => e.le⟩
  | succ f ih =>
    have e1 (x : ℕ) : x / 10 ^ (r + 1) / 10 = x / 10 ^ (r + 1 + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    change dp n ≤ Bool.rec (motive := fun _ => ℕ) (ubL top f (9 * 9 ^ r) (hi / 10 ^ (r + 1))
      (lo / 10 ^ (r + 1) / 10) (hi / 10 ^ (r + 1) / 10)) (ubF (9 ^ r) (hi / 10 ^ r) (hi / 10 ^ (r + 1)))
      (Nat.beq (lo / 10 ^ (r + 1) / 10) (hi / 10 ^ (r + 1) / 10)) ∧ (top = hi + 1 →
      Bool.rec (motive := fun _ => ℕ) (ubL top f (9 * 9 ^ r) (hi / 10 ^ (r + 1))
      (lo / 10 ^ (r + 1) / 10) (hi / 10 ^ (r + 1) / 10)) (ubF (9 ^ r) (hi / 10 ^ r) (hi / 10 ^ (r + 1)))
      (Nat.beq (lo / 10 ^ (r + 1) / 10) (hi / 10 ^ (r + 1) / 10)) ≤ hi + 1)
    rw [e1, e1, ← pow_succ' 9 r]
    cases h : Nat.beq (lo / 10 ^ (r + 1 + 1)) (hi / 10 ^ (r + 1 + 1))
    · exact ih (r + 1) (beq_false' h)
    · have he := Nat.eq_of_beq_eq_true h
      dsimp only
      rw [ubF_eq, ← pow_succ' 9 r]
      refine ⟨ub2_level (r := r + 1) (by omega) hl hh hne he, fun _ => ub2_level_le (r := r + 1) ?_⟩
      have : lo / 10 ^ (r + 1) ≤ hi / 10 ^ (r + 1) := Nat.div_le_div_right (hl.trans hh)
      exact Nat.pos_of_ne_zero fun z => hne (by rw [z] at this ⊢; exact Nat.le_zero.mp this)
theorem ub_spec {n lo hi : ℕ} (hl : lo ≤ n) (hh : n ≤ hi) : dp n ≤ ub lo hi ∧ ub lo hi ≤ hi + 1 := by
  unfold ub
  cases h : Nat.beq (Nat.div lo 10) (Nat.div hi 10)
  · have hne : lo / 10 ^ (0 + 1) ≠ hi / 10 ^ (0 + 1) := by
      rw [zero_add, pow_one]; exact beq_false' h
    have := ubL_spec hl hh le_rfl 10 0 hne
    simp only [pow_zero, Nat.div_one, zero_add, pow_one] at this
    exact ⟨this.1, this.2 trivial⟩
  · have he : lo / 10 = hi / 10 := Nat.eq_of_beq_eq_true h
    dsimp only
    rw [dpq_eq]
    have a : lo / 10 ≤ n / 10 := Nat.div_le_div_right hl
    have b : n / 10 ≤ hi / 10 := Nat.div_le_div_right hh
    exact ⟨dp_same_block hh (by omega), dp_le_succ hi⟩

def lowDigits : ℕ → ℕ
  | 0 => 0
  | k + 1 => lowDigits k + dp (k + 1)
theorem lowDigits_eq (k : ℕ) : lowDigits k = ∑ d ∈ Ico 1 (k + 1), dp d := by
  induction k with
  | zero => simp [lowDigits]
  | succ k ih => rw [lowDigits, ih, sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
def bandTriangle : ℕ → ℕ
  | 0 => 0
  | r + 1 => bandTriangle r + (r + 1)
theorem low_block {a : ℕ} (pos : 0 < a) {b : ℕ} (small : b < 10) :
    lowDigits (10 * a + b) = lowDigits (10 * a - 1) + bandTriangle b * dp a := by
  induction b with
  | zero =>
    rw [Nat.add_zero, show 10 * a = (10 * a - 1) + 1 by omega, lowDigits]
    rw [show 10 * a - 1 + 1 = 10 * a by omega, dp_step (by omega : 0 < 10 * a)]
    simp [bandTriangle]
  | succ b ih =>
    have step : 10 * a + (b + 1) = (10 * a + b) + 1 := by omega
    rw [step, lowDigits, ih (by omega), dp_step (by omega : 0 < 10 * a + b + 1)]
    rw [show (10 * a + b + 1) % 10 = b + 1 by omega, show (10 * a + b + 1) / 10 = a by omega,
      bandTriangle]
    ring
theorem low_nines (a : ℕ) : lowDigits (10 * (a + 1) - 1) = 45 * (1 + lowDigits a) := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    rw [show 10 * (a + 1 + 1) - 1 = 10 * (a + 1) + 9 by omega, low_block (by omega) (by decide),
      ih, show lowDigits (a + 1) = lowDigits a + dp (a + 1) by rfl]
    change 45 * (1 + lowDigits a) + 45 * dp (a + 1) = _
    ring
noncomputable def fastLow : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) lowDigits
    (fun _ prev n =>
      letNat (Nat.div n 10) fun a =>
      letNat (Nat.mod n 10) fun b =>
      cnat (Nat.beq a 0) (bandTriangle b)
        (Nat.add (Nat.mul 45 (Nat.add 1 (prev (Nat.sub a 1))))
          (Nat.mul (bandTriangle b) (dpq a))))
theorem fastLow_succ (k n : ℕ) :
    fastLow (k + 1) n =
      cnat (Nat.beq (Nat.div n 10) 0) (bandTriangle (Nat.mod n 10))
        (Nat.add (Nat.mul 45 (Nat.add 1 (fastLow k (Nat.sub (Nat.div n 10) 1))))
          (Nat.mul (bandTriangle (Nat.mod n 10)) (dpq (Nat.div n 10)))) := by
  unfold fastLow
  dsimp only
  rw [letNat_eq, letNat_eq]
theorem fastLow_eq (k n : ℕ) : fastLow k n = lowDigits n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [fastLow_succ]
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, cnat_beq, dpq_eq, ih]
    by_cases h : n / 10 = 0
    · rw [if_pos h]
      have lt : n < 10 := by omega
      rw [Nat.mod_eq_of_lt lt]
      interval_cases n <;> decide +kernel
    · rw [if_neg h]
      have pos : 0 < n / 10 := by omega
      have e := low_block pos (Nat.mod_lt n (by decide : 0 < 10))
      rw [Nat.div_add_mod] at e
      have nines := low_nines (n / 10 - 1)
      rw [Nat.sub_add_cancel pos] at nines
      rw [e, nines]
theorem quotient_value_inj {n : ℕ} {B : Finset ℕ} (hn : 0 < n) (hd : ∀ q ∈ B, q ∣ n) :
    Set.InjOn (fun q => n / q) ↑B := by
  intro q hq r hr eq
  dsimp only at eq
  have hrp : 0 < n / r :=
    Nat.div_pos (Nat.le_of_dvd hn (hd r hr)) (Nat.pos_of_dvd_of_pos (hd r hr) hn)
  have hqr := Nat.mul_div_cancel' (hd q hq)
  have hrr := Nat.mul_div_cancel' (hd r hr)
  rw [eq] at hqr
  exact Nat.eq_of_mul_eq_mul_right hrp (hqr.trans hrr.symm)
theorem finite_tail_bound {n r : ℕ} (np : 0 < n) (right : n ≤ r) (a : ℕ) (ap : 0 < a) :
    (∑ q ∈ n.divisors with a ≤ q, dp (n / q)) ≤ lowDigits (r / a) := by
  let B := n.divisors.filter (fun q => a ≤ q)
  change (∑ q ∈ B, dp (n / q)) ≤ _
  rw [lowDigits_eq]
  have inj : Set.InjOn (fun q => n / q) ↑B :=
    quotient_value_inj np (fun d hd => Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
  rw [← sum_image inj]
  apply sum_le_sum_of_subset
  intro d hd
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hd
  obtain ⟨dv, ha⟩ := mem_filter.mp hq
  apply mem_Ico.mpr
  constructor
  · exact Nat.div_pos (Nat.le_of_dvd np (Nat.dvd_of_mem_divisors dv)) (Nat.pos_of_mem_divisors dv)
  · exact Nat.lt_succ_of_le ((Nat.div_le_div_right right).trans (Nat.div_le_div_left ha ap))
theorem quotient_gap {n q r w : ℕ} (hn : 0 < n) (hq : q ∣ n) (hr : r ∣ n)
    (hlt : q < r) (hsize : (q * r) * w ≤ n) : n / r + w ≤ n / q := by
  have qp := Nat.pos_of_dvd_of_pos hq hn
  have rp := Nat.pos_of_dvd_of_pos hr hn
  have hleft : (q * r) * (n / r) = q * n := by rw [Nat.mul_assoc, Nat.mul_div_cancel' hr]
  have hright : (q * r) * (n / q) = r * n := by
    rw [Nat.mul_comm q r, Nat.mul_assoc, Nat.mul_div_cancel' hq]
  apply Nat.le_of_mul_le_mul_left (c := q * r) _ (by positivity)
  rw [Nat.mul_add, hleft, hright]
  calc
    _ ≤ q * n + n := Nat.add_le_add_left hsize _
    _ = (q + 1) * n := (Nat.succ_mul q n).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hlt
def gapSum : ℕ → ℕ
  | 1 => 45
  | 2 => 25
  | 3 => 18
  | 4 => 15
  | 5 => 13
  | 6 => 12
  | 7 => 11
  | 8 => 10
  | _ => 9
def bestGapFuel (g0 : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, M =>
    if M = 0 then 0
    else M + if M ≤ g0 then 0 else bestGapFuel g0 fuel (M - g0 - 1)
theorem sum_spaced_le (g0 : ℕ) : ∀ fuel M, M ≤ fuel → ∀ S : Finset ℕ,
    (∀ d ∈ S, d ≤ M) → (∀ a ∈ S, ∀ b ∈ S, a < b → a + (g0 + 1) ≤ b) →
    ∑ d ∈ S, d ≤ bestGapFuel g0 fuel M := by
  intro fuel
  induction fuel with
  | zero =>
    intro M hM S hS _
    have hM0 : M = 0 := by omega
    have h0 : ∀ d ∈ S, d = 0 := fun d hd => by have := hS d hd; omega
    rw [sum_eq_zero h0]; exact Nat.zero_le _
  | succ fuel ih =>
    intro M hM S hS hgap
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    let m := S.max' hne
    have hm : m ∈ S := S.max'_mem hne
    have hmM : m ≤ M := hS m hm
    rw [← Finset.add_sum_erase S _ hm, bestGapFuel]
    by_cases hM0 : M = 0
    · have hm0 : m = 0 := by omega
      have hemp : S.erase m = ∅ := by
        ext x; simp only [mem_erase, notMem_empty, iff_false, not_and]
        intro hne' hx; have := hS x hx; omega
      rw [hemp, sum_empty, hm0]; simp
    · rw [if_neg hM0]
      by_cases hle : M ≤ g0
      · rw [if_pos hle]
        have hemp : S.erase m = ∅ := by
          ext x; simp only [mem_erase, notMem_empty, iff_false, not_and]
          intro hne' hx
          have hxm : x < m := lt_of_le_of_ne (S.le_max' x hx) hne'
          have := hgap x hx m hm hxm
          omega
        rw [hemp, sum_empty]; omega
      · rw [if_neg hle]
        have hbound : ∀ x ∈ S.erase m, x ≤ M - g0 - 1 := by
          intro x hx
          obtain ⟨hne', hxS⟩ := mem_erase.mp hx
          have hxm : x < m := lt_of_le_of_ne (S.le_max' x hxS) hne'
          have := hgap x hxS m hm hxm
          omega
        have hgap' : ∀ a ∈ S.erase m, ∀ b ∈ S.erase m, a < b → a + (g0 + 1) ≤ b :=
          fun a ha b hb => hgap a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
        have hsub := ih (M - g0 - 1) (by omega) (S.erase m) hbound hgap'
        omega
theorem gapSum_max {g : ℕ} (hg1 : 1 ≤ g) (hg9 : g ≤ 9) (S : Finset ℕ)
    (hS : ∀ d ∈ S, d < 10) (hgap : ∀ a ∈ S, ∀ b ∈ S, a < b → a + g ≤ b) :
    ∑ d ∈ S, d ≤ gapSum g := by
  obtain ⟨g0, rfl⟩ : ∃ g0, g = g0 + 1 := ⟨g - 1, by omega⟩
  have h1 := sum_spaced_le g0 9 9 le_rfl S (fun d hd => by have := hS d hd; omega) hgap
  have h2 : bestGapFuel g0 9 9 = gapSum (g0 + 1) := by
    have hg0 : g0 ≤ 8 := by omega
    interval_cases g0 <;> decide
  omega
theorem sum_Icc_dp (v_lo v_hi : ℕ) :
    ∑ v ∈ Icc v_lo v_hi, dp v =
      if v_hi < v_lo then 0
      else if v_lo = 0 then 1 + lowDigits v_hi
      else lowDigits v_hi - lowDigits (v_lo - 1) := by
  by_cases h1 : v_hi < v_lo
  · rw [if_pos h1, Icc_eq_empty (by omega), sum_empty]
  · rw [if_neg h1]
    by_cases h2 : v_lo = 0
    · rw [if_pos h2, h2]
      rw [show Icc 0 v_hi = insert 0 (Ico 1 (v_hi + 1)) by ext x; simp; omega]
      rw [sum_insert (by simp), dp_zero, lowDigits_eq]
    · rw [if_neg h2]
      have hsub : Ico 1 v_lo ⊆ Ico 1 (v_hi + 1) := Ico_subset_Ico_right (by omega)
      have hsdiff : Ico 1 (v_hi + 1) \ Ico 1 v_lo = Icc v_lo v_hi := by ext x; simp; omega
      have htot := sum_sdiff hsub (f := dp)
      have hlo_sum : ∑ x ∈ Ico 1 v_lo, dp x = lowDigits (v_lo - 1) := by
        rw [lowDigits_eq, Nat.sub_add_cancel (by omega)]
      rw [hsdiff, ← lowDigits_eq, hlo_sum] at htot
      omega
theorem spaced_band_bound {n lo_n hi_n a b s g : ℕ}
    (hn : 0 < n) (hl : lo_n ≤ n) (hh : n ≤ hi_n)
    (ha : 0 < a) (hab : a < b) (hg1 : 1 ≤ g) (hg9 : g ≤ 9)
    (hsize : (b - 1) * (b - 1) * (g * 10 ^ s) ≤ lo_n) :
    (∑ q ∈ n.divisors with a ≤ q ∧ q < b, dp (n / q)) ≤
      9 ^ s * gapSum g * (∑ v ∈ Icc (lo_n / ((b - 1) * 10 ^ (s + 1))) (hi_n / (a * 10 ^ (s + 1))), dp v) := by
  let B := n.divisors.filter (fun q => a ≤ q ∧ q < b)
  change (∑ q ∈ B, dp (n / q)) ≤ _
  let u (q : ℕ) := (n / q) / 10 ^ s
  have hdvd : ∀ q ∈ B, q ∣ n := fun q hq => Nat.dvd_of_mem_divisors (mem_filter.mp hq).1
  have hrange : ∀ q ∈ B, a ≤ q ∧ q ≤ b - 1 := fun q hq => by
    have := (mem_filter.mp hq).2; omega
  have hgap_u : ∀ q ∈ B, ∀ r ∈ B, q < r → u r + g ≤ u q := by
    intro q hq r hr hlt
    have hqr : q * r * (g * 10 ^ s) ≤ n := by
      have h1 := (hrange q hq).2; have h2 := (hrange r hr).2
      exact ((Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)).trans hsize).trans hl
    have hgap := quotient_gap hn (hdvd q hq) (hdvd r hr) hlt hqr
    have hdiv := Nat.div_le_div_right (c := 10 ^ s) hgap
    rwa [Nat.add_mul_div_right _ _ (by positivity)] at hdiv
  have hu_pos : ∀ q ∈ B, 0 < u q := by
    intro q hq
    have h1 := (hrange q hq).2
    have hq_le : q * 10 ^ s ≤ n := by
      have hb1 : 1 ≤ b - 1 := by omega
      calc
        q * 10 ^ s ≤ (b - 1) * 1 * (1 * 10 ^ s) := by
          simpa using Nat.mul_le_mul_right (10 ^ s) h1
        _ ≤ (b - 1) * (b - 1) * (g * 10 ^ s) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hb1) (Nat.mul_le_mul_right _ hg1)
        _ ≤ n := hsize.trans hl
    exact Nat.div_pos ((Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos (hdvd q hq) hn)).mpr
      (by simpa [Nat.mul_comm] using hq_le)) (by positivity)
  have hu_inj : Set.InjOn u ↑B := by
    intro q hq r hr heq
    rcases lt_trichotomy q r with h | h | h
    · have := hgap_u q hq r hr h; omega
    · exact h
    · have := hgap_u r hr q hq h; omega
  have h1 : (∑ q ∈ B, dp (n / q)) ≤ 9 ^ s * (∑ q ∈ B, dp (u q)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    rw [Nat.mul_comm]
    exact dp_suffix_bound (n / q) s
  refine h1.trans ?_
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  let I := Icc (lo_n / ((b - 1) * 10 ^ (s + 1))) (hi_n / (a * 10 ^ (s + 1)))
  have hmap : ∀ q ∈ B, u q / 10 ∈ I := by
    intro q hq
    have hq_eq : u q / 10 = n / (q * 10 ^ (s + 1)) := by
      dsimp [u]
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ]
    rw [hq_eq, mem_Icc]
    obtain ⟨hqa, hqb⟩ := hrange q hq
    have hq_pos : 0 < q := lt_of_lt_of_le ha hqa
    constructor
    · exact (Nat.div_le_div_left (Nat.mul_le_mul_right _ hqb) (by positivity)).trans
        (Nat.div_le_div_right hl)
    · exact (Nat.div_le_div_right hh).trans
        (Nat.div_le_div_left (Nat.mul_le_mul_right _ hqa) (by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to hmap, mul_sum]
  apply sum_le_sum
  intro v _
  let F := B.filter (fun q => u q / 10 = v)
  have hF_inj : Set.InjOn (fun q => u q % 10) ↑F := by
    intro q hq r hr heq
    dsimp only at heq
    have hqF := mem_filter.mp hq; have hrF := mem_filter.mp hr
    apply hu_inj hqF.1 hrF.1
    have hqv : u q / 10 = v := hqF.2
    have hrv : u r / 10 = v := hrF.2
    have eq1 : 10 * (u q / 10) + u q % 10 = u q := Nat.div_add_mod (u q) 10
    have eq2 : 10 * (u r / 10) + u r % 10 = u r := Nat.div_add_mod (u r) 10
    omega
  have hF_dp : ∀ q ∈ F, dp (u q) = (u q % 10) * dp v := by
    intro q hq
    obtain ⟨hqB, hqv⟩ := mem_filter.mp hq
    rw [dp_step (hu_pos q hqB), hqv]
  calc
    (∑ q ∈ F, dp (u q)) = (∑ q ∈ F, u q % 10) * dp v := by
      rw [sum_mul]; exact sum_congr rfl hF_dp
    _ = (∑ d ∈ F.image (fun q => u q % 10), d) * dp v := by rw [sum_image hF_inj]
    _ ≤ gapSum g * dp v := by
      apply Nat.mul_le_mul_right
      apply gapSum_max hg1 hg9
      · intro d hd
        obtain ⟨q, _, rfl⟩ := mem_image.mp hd
        exact Nat.mod_lt _ (by decide)
      · intro d1 hd1 d2 hd2 hlt
        obtain ⟨q1, hq1, rfl⟩ := mem_image.mp hd1
        obtain ⟨q2, hq2, rfl⟩ := mem_image.mp hd2
        obtain ⟨hq1B, hq1v⟩ := mem_filter.mp hq1
        obtain ⟨hq2B, hq2v⟩ := mem_filter.mp hq2
        have eq1 : 10 * (u q1 / 10) + u q1 % 10 = u q1 := Nat.div_add_mod (u q1) 10
        have eq2 : 10 * (u q2 / 10) + u q2 % 10 = u q2 := Nat.div_add_mod (u q2) 10
        have hu12 : u q1 < u q2 := by omega
        have hq21 : q2 < q1 := by
          rcases lt_trichotomy q2 q1 with h | rfl | h
          · exact h
          · omega
          · have := hgap_u q1 hq1B q2 hq2B h; omega
        have hgu := hgap_u q2 hq2B q1 hq1B hq21
        omega
noncomputable def newtonStep (m x : ℕ) : ℕ :=
  cnat (Nat.beq x 0) 0 (Nat.div (Nat.add x (Nat.div m x)) 2)
noncomputable def newtonLoop (m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun _ prev x => letNat (newtonStep m x) prev)
noncomputable def isqrtFast (m : ℕ) : ℕ :=
  letNat m fun n =>
  cnat (Nat.beq n 0) 0 <|
  letNat
    (cnat (Nat.blt n 100) 10 <|
     cnat (Nat.blt n 10000) 100 <|
     cnat (Nat.blt n 1000000) 1000 <|
     cnat (Nat.blt n 100000000) 10000 <|
     cnat (Nat.blt n 10000000000) 100000 1000000) fun x0 =>
  letNat (newtonLoop n 7 x0) fun x10 =>
  cnat (Nat.ble (Nat.mul x10 x10) n) x10 (Nat.sub x10 1)
noncomputable def lowRange (v_lo v_hi : ℕ) : ℕ :=
  letNat v_lo fun l => letNat v_hi fun h =>
  cnat (Nat.blt h l) 0 <|
  cnat (Nat.beq l 0) (Nat.add 1 (fastLow 16 h))
    (Nat.sub (fastLow 16 h) (fastLow 16 (Nat.sub l 1)))
theorem lowRange_eq (v_lo v_hi : ℕ) : lowRange v_lo v_hi = ∑ v ∈ Icc v_lo v_hi, dp v := by
  rw [sum_Icc_dp]
  unfold lowRange
  rw [letNat_eq, letNat_eq]
  simp only [nat_add_eq, nat_sub_eq, cnat_blt, cnat_beq, fastLow_eq]
structure SpacedEntry where
  s : ℕ
  g : ℕ
  gp10 : ℕ
  p10s : ℕ
  coef : ℕ
def spacedEntries : List SpacedEntry := [
  ⟨7,9,90000000,100000000,43046721⟩, ⟨7,8,80000000,100000000,47829690⟩, ⟨7,7,70000000,100000000,52612659⟩, ⟨7,6,60000000,100000000,57395628⟩, ⟨7,5,50000000,100000000,62178597⟩, ⟨7,4,40000000,100000000,71744535⟩, ⟨7,3,30000000,100000000,86093442⟩, ⟨7,2,20000000,100000000,119574225⟩, ⟨7,1,10000000,100000000,215233605⟩,
  ⟨6,9,9000000,10000000,4782969⟩, ⟨6,8,8000000,10000000,5314410⟩, ⟨6,7,7000000,10000000,5845851⟩, ⟨6,6,6000000,10000000,6377292⟩, ⟨6,5,5000000,10000000,6908733⟩, ⟨6,4,4000000,10000000,7971615⟩, ⟨6,3,3000000,10000000,9565938⟩, ⟨6,2,2000000,10000000,13286025⟩, ⟨6,1,1000000,10000000,23914845⟩,
  ⟨5,9,900000,1000000,531441⟩, ⟨5,8,800000,1000000,590490⟩, ⟨5,7,700000,1000000,649539⟩, ⟨5,6,600000,1000000,708588⟩, ⟨5,5,500000,1000000,767637⟩, ⟨5,4,400000,1000000,885735⟩, ⟨5,3,300000,1000000,1062882⟩, ⟨5,2,200000,1000000,1476225⟩, ⟨5,1,100000,1000000,2657205⟩,
  ⟨4,9,90000,100000,59049⟩, ⟨4,8,80000,100000,65610⟩, ⟨4,7,70000,100000,72171⟩, ⟨4,6,60000,100000,78732⟩, ⟨4,5,50000,100000,85293⟩, ⟨4,4,40000,100000,98415⟩, ⟨4,3,30000,100000,118098⟩, ⟨4,2,20000,100000,164025⟩, ⟨4,1,10000,100000,295245⟩,
  ⟨3,9,9000,10000,6561⟩, ⟨3,8,8000,10000,7290⟩, ⟨3,7,7000,10000,8019⟩, ⟨3,6,6000,10000,8748⟩, ⟨3,5,5000,10000,9477⟩, ⟨3,4,4000,10000,10935⟩, ⟨3,3,3000,10000,13122⟩, ⟨3,2,2000,10000,18225⟩, ⟨3,1,1000,10000,32805⟩,
  ⟨2,9,900,1000,729⟩, ⟨2,8,800,1000,810⟩, ⟨2,7,700,1000,891⟩, ⟨2,6,600,1000,972⟩, ⟨2,5,500,1000,1053⟩, ⟨2,4,400,1000,1215⟩, ⟨2,3,300,1000,1458⟩, ⟨2,2,200,1000,2025⟩, ⟨2,1,100,1000,3645⟩,
  ⟨1,9,90,100,81⟩, ⟨1,8,80,100,90⟩, ⟨1,7,70,100,99⟩, ⟨1,6,60,100,108⟩, ⟨1,5,50,100,117⟩, ⟨1,4,40,100,135⟩, ⟨1,3,30,100,162⟩, ⟨1,2,20,100,225⟩, ⟨1,1,10,100,405⟩,
  ⟨0,9,9,10,9⟩, ⟨0,8,8,10,10⟩, ⟨0,7,7,10,11⟩, ⟨0,6,6,10,12⟩, ⟨0,5,5,10,13⟩, ⟨0,4,4,10,15⟩, ⟨0,3,3,10,18⟩, ⟨0,2,2,10,25⟩, ⟨0,1,1,10,45⟩
]
noncomputable def spacedLoop (lo_n hi_n : ℕ) : List SpacedEntry → ℕ → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
    (fun a _ acc => Nat.add acc (fastLow 16 (Nat.div hi_n a)))
    (fun e _ prev a a2 acc =>
      cnat (Nat.ble (Nat.mul a2 e.gp10) lo_n)
        (letNat (Nat.div lo_n e.gp10) fun qm =>
         letNat (isqrtFast qm) fun r =>
         letNat (Nat.add r 1) fun b =>
         cnat (Nat.blt a b && Nat.ble (Nat.mul r r) qm)
           (letNat (Nat.add acc (Nat.mul e.coef
              (lowRange (Nat.div lo_n (Nat.mul r e.p10s)) (Nat.div hi_n (Nat.mul a e.p10s))))) fun acc' =>
            letNat (Nat.mul b b) fun b2 =>
            prev b b2 acc')
           (prev a a2 acc))
        (prev a a2 acc))
noncomputable def spacedTail (lo_n hi_n q_start : ℕ) : ℕ :=
  letNat lo_n fun l => letNat hi_n fun h => letNat q_start fun q =>
  letNat (Nat.mul q q) fun q2 =>
  spacedLoop l h spacedEntries q q2 0
theorem spacedLoop_nil (lo_n hi_n a a2 acc : ℕ) :
    spacedLoop lo_n hi_n [] a a2 acc = Nat.add acc (fastLow 16 (Nat.div hi_n a)) := rfl
theorem spacedLoop_cons (lo_n hi_n : ℕ) (e : SpacedEntry) (rest : List SpacedEntry) (a a2 acc : ℕ) :
    spacedLoop lo_n hi_n (e :: rest) a a2 acc =
      cnat (Nat.ble (Nat.mul a2 e.gp10) lo_n)
        (let qm := Nat.div lo_n e.gp10
         let r := isqrtFast qm
         let b := Nat.add r 1
         cnat (Nat.blt a b && Nat.ble (Nat.mul r r) qm)
           (spacedLoop lo_n hi_n rest b (Nat.mul b b)
              (Nat.add acc (Nat.mul e.coef
                (lowRange (Nat.div lo_n (Nat.mul r e.p10s)) (Nat.div hi_n (Nat.mul a e.p10s))))))
           (spacedLoop lo_n hi_n rest a a2 acc))
        (spacedLoop lo_n hi_n rest a a2 acc) := by
  unfold spacedLoop
  dsimp only
  rw [letNat_eq, letNat_eq, letNat_eq, letNat_eq, letNat_eq]
theorem spacedLoop_sound {n lo_n hi_n : ℕ}
    (hn : 0 < n) (hl : lo_n ≤ n) (hh : n ≤ hi_n)
    (ps : List SpacedEntry)
    (hps : ∀ e ∈ ps, 1 ≤ e.g ∧ e.g ≤ 9 ∧ e.gp10 = e.g * 10 ^ e.s ∧
      e.p10s = 10 ^ (e.s + 1) ∧ e.coef = 9 ^ e.s * gapSum e.g) :
    ∀ a a2 acc, 0 < a →
      acc + (∑ q ∈ n.divisors with a ≤ q, dp (n / q)) ≤ spacedLoop lo_n hi_n ps a a2 acc := by
  induction ps with
  | nil =>
    intro a a2 acc ha
    rw [spacedLoop_nil]
    simp only [nat_add_eq, nat_div_eq, fastLow_eq]
    exact Nat.add_le_add_left (finite_tail_bound hn hh a ha) acc
  | cons e rest ih =>
    obtain ⟨hg1, hg9, hgp10, hp10s, hcoef⟩ := hps e (by simp)
    have hrest : ∀ e' ∈ rest, 1 ≤ e'.g ∧ e'.g ≤ 9 ∧ e'.gp10 = e'.g * 10 ^ e'.s ∧
      e'.p10s = 10 ^ (e'.s + 1) ∧ e'.coef = 9 ^ e'.s * gapSum e'.g := fun e' he' => hps e' (by simp [he'])
    intro a a2 acc ha
    rw [spacedLoop_cons]
    dsimp only
    simp only [nat_add_eq, nat_mul_eq, nat_div_eq, cnat_eq]
    by_cases hskip : (a2 * e.gp10).ble lo_n = true
    · rw [if_pos hskip]
      set r := isqrtFast (lo_n / e.gp10)
      by_cases hcond : (a.blt (r + 1) && (r * r).ble (lo_n / e.gp10)) = true
      · rw [if_pos hcond]
        rw [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hcond
        obtain ⟨hab, hsq⟩ := hcond
        have hb : 0 < r + 1 := Nat.succ_pos r
        have hsplit : (∑ q ∈ n.divisors with a ≤ q, dp (n / q)) =
            (∑ q ∈ n.divisors with a ≤ q ∧ q < r + 1, dp (n / q)) +
            (∑ q ∈ n.divisors with r + 1 ≤ q, dp (n / q)) := by
          rw [← sum_union]
          · congr 1; ext q; by_cases hq : q ∈ n.divisors <;> (simp [hq]; try omega)
          · rw [disjoint_left]; intro q h1 h2
            simp only [mem_filter] at h1 h2; omega
        have hsize : (r + 1 - 1) * (r + 1 - 1) * (e.g * 10 ^ e.s) ≤ lo_n := by
          simp only [Nat.add_sub_cancel, ← hgp10]
          exact (Nat.mul_le_mul_right _ hsq).trans (Nat.div_mul_le_self _ _)
        have hband := spaced_band_bound hn hl hh ha hab hg1 hg9 hsize
        simp only [Nat.add_sub_cancel] at hband
        rw [← hp10s, ← hcoef] at hband
        rw [hsplit, ← Nat.add_assoc]
        refine (Nat.add_le_add_right (Nat.add_le_add_left hband acc) _).trans ?_
        rw [← lowRange_eq]
        exact ih hrest (r + 1) ((r + 1) * (r + 1)) _ hb
      · rw [if_neg hcond]
        exact ih hrest a a2 acc ha
    · rw [if_neg hskip]
      exact ih hrest a a2 acc ha
theorem spacedEntries_ok :
    ∀ e ∈ spacedEntries, 1 ≤ e.g ∧ e.g ≤ 9 ∧ e.gp10 = e.g * 10 ^ e.s ∧
      e.p10s = 10 ^ (e.s + 1) ∧ e.coef = 9 ^ e.s * gapSum e.g := by decide
theorem spacedTail_sound {n lo_n hi_n q_start : ℕ}
    (hn : 0 < n) (hl : lo_n ≤ n) (hh : n ≤ hi_n) (hq : 0 < q_start) :
    (∑ q ∈ n.divisors with q_start ≤ q, dp (n / q)) ≤ spacedTail lo_n hi_n q_start := by
  unfold spacedTail
  rw [letNat_eq, letNat_eq, letNat_eq, letNat_eq]
  have := spacedLoop_sound hn hl hh spacedEntries spacedEntries_ok q_start (q_start * q_start) 0 hq
  rw [zero_add] at this
  exact this
def packDigits (B : ℕ) (c : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => c start + B * packDigits B c (start + 1) n
theorem unpack_digit {B : ℕ} (hB : 0 < B) (c : ℕ → ℕ) (j start n : ℕ) (hj : j < n)
    (small : ∀ i < n, c (start + i) < B) : packDigits B c start n / B ^ j % B = c (start + j) := by
  induction j generalizing start n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have h := small 0 (Nat.zero_lt_succ n)
      simp [packDigits, Nat.mod_eq_of_lt (by simpa using h : c start < B)]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h := small 0 (Nat.zero_lt_succ n)
      rw [packDigits, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (by simpa using h : c start < B), zero_add]
      rw [show start + (j + 1) = start + 1 + j by omega]
      exact ih (start + 1) n (by omega) (fun i hi => by
        rw [show start + 1 + i = start + (i + 1) by omega]; exact small _ (by omega))
theorem packDigits_sum (B : ℕ) (c : ℕ → ℕ) (start n : ℕ) :
    packDigits B c start n = ∑ i ∈ range n, c (start + i) * B ^ i := by
  induction n generalizing start with
  | zero => simp [packDigits]
  | succ n ih =>
    rw [packDigits, sum_range_succ', ih, mul_sum]
    simp only [pow_zero, mul_one, Nat.add_zero]
    rw [add_comm (c start)]
    apply congrArg (· + c start)
    apply sum_congr rfl
    intro i _
    rw [show start + 1 + i = start + (i + 1) by omega, pow_succ]; ring
def B48 : ℕ := 0x10000000000000000
theorem B48_eq : B48 = 2 ^ 64 := by decide
structure KnotTier where
  w : ℕ
  R : ℕ
  L : ℕ
  xs : List ℕ
  knot : ℕ → ℕ
  ceilKnot : ℕ → ℕ
  cum : ℕ → ℕ
  cap : ℕ → ℕ → ℕ
def KnotTier.M (T : KnotTier) : ℕ := 10 ^ T.w
def KnotTier.pos (T : KnotTier) (idx : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.div idx T.R) T.M) (T.knot (Nat.mod idx T.R))
def KnotTier.mass (T : KnotTier) (idx : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.div idx T.R) (T.cum T.R)) (T.cum (Nat.mod idx T.R))
def KnotTier.ceilIdx (T : KnotTier) (target : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.div target T.M) T.R) (T.ceilKnot (Nat.mod target T.M))
structure ValidTier (T : KnotTier) : Prop where
  hR : 0 < T.R
  hL : T.xs.length = T.L
  hk0 : T.knot 0 = 0
  hk1 : T.knot 1 = 1
  hkR : T.knot T.R = T.M
  hk_strict : ∀ i < T.R, T.knot i < T.knot (i + 1)
  hk_dbl : ∀ i < T.R, 0 < i → T.knot (i + 1) ≤ 2 * T.knot i
  hceil : ∀ r < T.M, T.ceilKnot r ≤ T.R ∧ r ≤ T.knot (T.ceilKnot r) ∧
    (0 < r → T.knot (T.ceilKnot r) ≤ 2 * r)
  hcap_le : ∀ u < T.M, ∀ j < T.L, T.cap u (T.xs.getD j 0) ≤ 9 ^ T.w
  henv : ∀ u < T.M, ∀ y < T.M, ∀ j < T.L,
    (u * y) % T.M = T.xs.getD j 0 → lowProduct T.w y ≤ T.cap u (T.xs.getD j 0)
  hcum : ∀ i ≤ T.R,
    T.cum i = packDigits B48 (fun j => ∑ u ∈ range (T.knot i), T.cap u (T.xs.getD j 0)) 0 T.L
theorem knot_mono {T : KnotTier} (V : ValidTier T) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ T.R) : T.knot i ≤ T.knot j := by
  induction j with
  | zero =>
    have h0 : i = 0 := by omega
    rw [h0]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (V.hk_strict j (by omega)).le
theorem knot_lt {T : KnotTier} (V : ValidTier T) {i j : ℕ}
    (hij : i < j) (hj : j ≤ T.R) : T.knot i < T.knot j := by
  have h1 := knot_mono V (show i ≤ j - 1 by omega) (by omega)
  have h2 := V.hk_strict (j - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h2
  exact h1.trans_lt h2
theorem pos_eq (T : KnotTier) (idx : ℕ) : T.pos idx = (idx / T.R) * T.M + T.knot (idx % T.R) := rfl
theorem mass_eq (T : KnotTier) (idx : ℕ) : T.mass idx = (idx / T.R) * T.cum T.R + T.cum (idx % T.R) := rfl
theorem ceilIdx_eq (T : KnotTier) (t : ℕ) : T.ceilIdx t = (t / T.M) * T.R + T.ceilKnot (t % T.M) := rfl
theorem pos_strict {T : KnotTier} (V : ValidTier T) {i j : ℕ} (hij : i < j) :
    T.pos i < T.pos j := by
  rw [pos_eq, pos_eq]
  have hM : 0 < T.M := by unfold KnotTier.M; positivity
  rcases lt_or_eq_of_le (Nat.div_le_div_right (c := T.R) hij.le) with hdiv | hdiv
  · have hm : T.knot (i % T.R) < T.M := by
      rw [← V.hkR]; exact knot_lt V (Nat.mod_lt i V.hR) le_rfl
    have h1 : (i / T.R + 1) * T.M ≤ (j / T.R) * T.M := Nat.mul_le_mul_right _ hdiv
    rw [Nat.add_mul, one_mul] at h1
    omega
  · have hmod : i % T.R < j % T.R := by
      have e1 := Nat.div_add_mod i T.R; have e2 := Nat.div_add_mod j T.R
      rw [hdiv] at e1; omega
    have := knot_lt V hmod (Nat.mod_lt j V.hR).le
    rw [hdiv]; omega
theorem pos_mono {T : KnotTier} (V : ValidTier T) {i j : ℕ} (hij : i ≤ j) :
    T.pos i ≤ T.pos j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (pos_strict V hlt).le
theorem pos_one {T : KnotTier} (V : ValidTier T) : T.pos 1 = 1 := by
  rw [pos_eq]
  by_cases hR1 : T.R = 1
  · have hM1 : T.M = 1 := by rw [← V.hkR, hR1, V.hk1]
    rw [hR1, hM1]; simp [V.hk0]
  · have hlt : 1 < T.R := by have := V.hR; omega
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; simp [V.hk1]
theorem pos_ge_1 {T : KnotTier} (V : ValidTier T) {i : ℕ} (hi : 1 ≤ i) : 1 ≤ T.pos i := by
  rw [← pos_one V]; exact pos_mono V hi
theorem pos_succ_le_dbl {T : KnotTier} (V : ValidTier T) {i : ℕ} (hi : 1 ≤ i) :
    T.pos (i + 1) ≤ 2 * T.pos i := by
  rw [pos_eq, pos_eq]
  have hM : 0 < T.M := by unfold KnotTier.M; positivity
  by_cases hwrap : i % T.R + 1 < T.R
  · have heq : i + 1 = T.R * (i / T.R) + (i % T.R + 1) := by
      have := Nat.div_add_mod i T.R; omega
    have hd : (i + 1) / T.R = i / T.R := by
      rw [heq, Nat.mul_add_div V.hR, Nat.div_eq_of_lt hwrap, add_zero]
    have hm : (i + 1) % T.R = i % T.R + 1 := by
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
    rw [hd, hm]
    by_cases hz : i % T.R = 0
    · rw [hz, V.hk0, V.hk1]
      have hdiv_pos : 1 ≤ i / T.R := by
        have hdm := Nat.div_add_mod i T.R
        rw [hz, add_zero] at hdm
        exact Nat.div_pos (by
          by_contra hlt; have : i / T.R = 0 := Nat.div_eq_of_lt (by omega)
          rw [this, mul_zero] at hdm; omega) V.hR
      have hmul : 1 ≤ (i / T.R) * T.M := Nat.mul_pos hdiv_pos hM
      omega
    · have := V.hk_dbl (i % T.R) (Nat.mod_lt i V.hR) (by omega)
      omega
  · have hrm : i % T.R = T.R - 1 := by have := Nat.mod_lt i V.hR; omega
    have heq : i + 1 = T.R * (i / T.R + 1) := by
      have := Nat.div_add_mod i T.R
      have hR1 : 1 ≤ T.R := V.hR
      rw [Nat.mul_add, mul_one]; omega
    have hdiv : (i + 1) / T.R = i / T.R + 1 := by rw [heq, Nat.mul_div_right _ V.hR]
    have hmod : (i + 1) % T.R = 0 := by rw [heq, Nat.mul_mod_right]
    rw [hdiv, hmod, V.hk0, Nat.add_zero, Nat.add_mul, one_mul]
    by_cases hR1 : T.R = 1
    · have hM1 : T.M = 1 := by rw [← V.hkR, hR1, V.hk1]
      rw [hR1, hM1, Nat.div_one]; omega
    · have hR2 : 2 ≤ T.R := by have := V.hR; omega
      have := V.hk_dbl (T.R - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel V.hR, V.hkR] at this
      rw [hrm]; omega
theorem pos_ceilIdx_bounds {T : KnotTier} (V : ValidTier T) {t : ℕ} (ht : 0 < t) :
    t ≤ T.pos (T.ceilIdx t) ∧ T.pos (T.ceilIdx t) ≤ 2 * t := by
  have hM : 0 < T.M := by unfold KnotTier.M; positivity
  obtain ⟨hcR, hcr, hcdbl⟩ := V.hceil (t % T.M) (Nat.mod_lt t hM)
  rw [pos_eq, ceilIdx_eq]
  have hdivmod : (t / T.M) * T.M + t % T.M = t := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod t T.M
  have hmodlt : t % T.M < T.M := Nat.mod_lt t hM
  by_cases htop : T.ceilKnot (t % T.M) = T.R
  · have heq : t / T.M * T.R + T.R = T.R * (t / T.M + 1) := by ring
    have hdiv : (t / T.M * T.R + T.R) / T.R = t / T.M + 1 := by rw [heq, Nat.mul_div_right _ V.hR]
    have hmod : (t / T.M * T.R + T.R) % T.R = 0 := by rw [heq, Nat.mul_mod_right]
    rw [htop, hdiv, hmod, V.hk0, Nat.add_zero, Nat.add_mul, one_mul]
    by_cases hz : t % T.M = 0
    · have h1 : 1 ≤ t / T.M := by
        rw [hz, add_zero] at hdivmod
        by_contra h0
        have h0' : t / T.M = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
        rw [h0', zero_mul] at hdivmod; omega
      have hmul : T.M ≤ (t / T.M) * T.M := Nat.le_mul_of_pos_left T.M h1
      omega
    · have hrem : T.M ≤ 2 * (t % T.M) := by
        have := hcdbl (by omega); rwa [htop, V.hkR] at this
      omega
  · have hlt : T.ceilKnot (t % T.M) < T.R := by omega
    have hdiv : (t / T.M * T.R + T.ceilKnot (t % T.M)) / T.R = t / T.M := by
      rw [Nat.mul_comm (t / T.M), Nat.mul_add_div V.hR, Nat.div_eq_of_lt hlt, add_zero]
    have hmod : (t / T.M * T.R + T.ceilKnot (t % T.M)) % T.R = T.ceilKnot (t % T.M) := by
      rw [Nat.mul_comm (t / T.M), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hdiv, hmod]
    constructor
    · omega
    · by_cases hz : t % T.M = 0
      · have hle : T.knot (T.ceilKnot (t % T.M)) ≤ T.M :=
          (knot_mono V hcR le_rfl).trans V.hkR.le
        have h1 : 1 ≤ t / T.M := by
          rw [hz, add_zero] at hdivmod
          by_contra h0
          have h0' : t / T.M = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
          rw [h0', zero_mul] at hdivmod; omega
        have hmul : T.M ≤ (t / T.M) * T.M := Nat.le_mul_of_pos_left T.M h1
        omega
      · have := hcdbl (by omega)
        omega
theorem period_cap_sum {T : KnotTier} (V : ValidTier T) (j : ℕ) (idx : ℕ) :
    (idx / T.R) * (∑ u ∈ range T.M, T.cap u (T.xs.getD j 0)) +
      (∑ u ∈ range (T.knot (idx % T.R)), T.cap u (T.xs.getD j 0)) =
    ∑ q ∈ range (T.pos idx), T.cap (q % T.M) (T.xs.getD j 0) := by
  have shift (k n : ℕ) (hn : n ≤ T.M) :
      (∑ u ∈ range n, T.cap ((k * T.M + u) % T.M) (T.xs.getD j 0)) =
        ∑ u ∈ range n, T.cap u (T.xs.getD j 0) := by
    apply sum_congr rfl
    intro u hu
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt ((mem_range.mp hu).trans_le hn)]
  have whole (k : ℕ) :
      (∑ q ∈ range (k * T.M), T.cap (q % T.M) (T.xs.getD j 0)) =
        k * ∑ u ∈ range T.M, T.cap u (T.xs.getD j 0) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, sum_range_add, shift k T.M le_rfl, ih, Nat.succ_mul]
  rw [pos_eq, sum_range_add, whole, shift _ _ (by rw [← V.hkR]; exact knot_mono V (Nat.mod_lt idx V.hR).le le_rfl)]
theorem mass_pack {T : KnotTier} (V : ValidTier T) (idx : ℕ) :
    T.mass idx = packDigits B48
      (fun j => ∑ q ∈ range (T.pos idx), T.cap (q % T.M) (T.xs.getD j 0)) 0 T.L := by
  rw [mass_eq, V.hcum T.R le_rfl, V.hcum (idx % T.R) (Nat.mod_lt idx V.hR).le, V.hkR]
  simp only [packDigits_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [zero_add]
  rw [← period_cap_sum V j idx]
  ring
theorem packDigits_sub {B : ℕ} (c1 c2 : ℕ → ℕ) (n : ℕ)
    (hle : ∀ i < n, c1 i ≤ c2 i) :
    packDigits B c2 0 n - packDigits B c1 0 n = packDigits B (fun i => c2 i - c1 i) 0 n := by
  have h : packDigits B c1 0 n + packDigits B (fun i => c2 i - c1 i) 0 n = packDigits B c2 0 n := by
    simp only [packDigits_sum, ← sum_add_distrib, zero_add]
    apply sum_congr rfl
    intro i hi
    rw [← Nat.add_mul, Nat.add_sub_cancel' (hle i (mem_range.mp hi))]
  omega
theorem mass_diff_pack {T : KnotTier} (V : ValidTier T) {ia ib : ℕ} (hle : ia ≤ ib) :
    T.mass ib - T.mass ia = packDigits B48
      (fun j => ∑ q ∈ Ico (T.pos ia) (T.pos ib), T.cap (q % T.M) (T.xs.getD j 0)) 0 T.L := by
  rw [mass_pack V ib, mass_pack V ia]
  have hp := pos_mono V hle
  have hsub (j : ℕ) : (∑ q ∈ range (T.pos ia), T.cap (q % T.M) (T.xs.getD j 0)) ≤
      ∑ q ∈ range (T.pos ib), T.cap (q % T.M) (T.xs.getD j 0) :=
    sum_le_sum_of_subset (Finset.range_mono hp)
  rw [packDigits_sub _ _ _ (fun j _ => hsub j)]
  simp only [packDigits_sum, zero_add]
  apply sum_congr rfl
  intro j _
  congr 1
  have hsplit := sum_Ico_consecutive (fun q => T.cap (q % T.M) (T.xs.getD j 0)) (Nat.zero_le (T.pos ia)) hp
  simp only [Nat.Ico_zero_eq_range] at hsplit
  omega
theorem dyadic_harmonic (hi k : ℕ) : ∑ q ∈ Ico 1 (2 ^ k), hi / q ≤ k * hi := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hle2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
    rw [← sum_Ico_consecutive _ hle hle2]
    have hblk : ∑ q ∈ Ico (2 ^ k) (2 ^ (k + 1)), hi / q ≤ hi := by
      calc
        _ ≤ ∑ _q ∈ Ico (2 ^ k) (2 ^ (k + 1)), hi / 2 ^ k :=
          sum_le_sum fun q hq => Nat.div_le_div_left (mem_Ico.mp hq).1 (by positivity)
        _ = (2 ^ (k + 1) - 2 ^ k) * (hi / 2 ^ k) := by simp
        _ = 2 ^ k * (hi / 2 ^ k) := by rw [pow_succ]; congr 1; omega
        _ ≤ hi := Nat.mul_div_le hi _
    calc
      _ ≤ k * hi + hi := Nat.add_le_add ih hblk
      _ = (k + 1) * hi := by ring
theorem mem_xs_idx {T : KnotTier} (V : ValidTier T) {x : ℕ} (hx : x ∈ T.xs) :
    ∃ j < T.L, x = T.xs.getD j 0 := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  refine ⟨j, by have := V.hL; omega, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl
def dp3 (y : ℕ) : ℕ :=
  Nat.mul (Nat.div y 100) (Nat.mul (Nat.mod (Nat.div y 10) 10) (Nat.mod y 10))
theorem dp3_eq (y : ℕ) (hy : y < 1000) : lowProduct 3 y = dp3 y := by
  simp only [lowProduct, dp3, nat_mul_eq, nat_div_eq, nat_mod_eq, mul_one]
  have h1 : y / 10 / 10 = y / 100 := by omega
  have h2 : y / 100 % 10 = y / 100 := by omega
  rw [h1, h2]; ring
theorem dp3_add500 {y : ℕ} : dp3 y ≤ dp3 (y + 500) := by
  simp only [dp3, nat_mul_eq, nat_div_eq, nat_mod_eq]
  have h1 : (y + 500) / 100 = y / 100 + 5 := by omega
  have h2 : (y + 500) / 10 % 10 = y / 10 % 10 := by omega
  have h3 : (y + 500) % 10 = y % 10 := by omega
  rw [h1, h2, h3]
  exact Nat.mul_le_mul_right _ (by omega)
noncomputable def cap3WithInv (inv1000 inv125 : ℕ → ℕ) (u x : ℕ) : ℕ :=
  cnat (Nat.beq (Nat.mod u 5) 0) 0 <|
  cnat (Nat.beq (Nat.mod u 2) 1)
    (dp3 (Nat.mod (Nat.mul (inv1000 u) x) 1000)) <|
  cnat (Nat.beq (Nat.mod u 4) 2)
    (dp3 (Nat.add (Nat.mod (Nat.mul (inv1000 (Nat.div u 2)) (Nat.div x 2)) 500) 500)) <|
  cnat (Nat.beq (Nat.mod u 8) 4)
    (cnat (Nat.beq (Nat.mod x 4) 0)
      (let y0 := Nat.mod (Nat.mul (inv1000 (Nat.div u 4)) (Nat.div x 4)) 250
       larger (dp3 (Nat.add y0 500)) (dp3 (Nat.add y0 750))) 0)
    (cnat (Nat.beq (Nat.mod x 8) 0)
      (let y0 := Nat.mod (Nat.mul (inv125 (Nat.mod (Nat.div u 8) 125)) (Nat.div x 8)) 125
       larger (larger (dp3 (Nat.add y0 500)) (dp3 (Nat.add y0 625)))
              (larger (dp3 (Nat.add y0 750)) (dp3 (Nat.add y0 875)))) 0)
theorem dp3_le_729 {y : ℕ} (hy : y < 1000) : dp3 y ≤ 729 := by
  simp only [dp3, nat_mul_eq, nat_div_eq, nat_mod_eq]
  have a : y / 100 ≤ 9 := by omega
  have b : y / 10 % 10 ≤ 9 := by omega
  have c : y % 10 ≤ 9 := by omega
  have h1 := Nat.mul_le_mul b c
  have h2 := Nat.mul_le_mul a h1
  omega
theorem cap3WithInv_le (inv1000 inv125 : ℕ → ℕ) (u x : ℕ) :
    cap3WithInv inv1000 inv125 u x ≤ 9 ^ 3 := by
  unfold cap3WithInv
  simp only [nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, cnat_beq, larger_eq]
  by_cases h5 : u % 5 = 0
  · rw [if_pos h5]; omega
  rw [if_neg h5]
  by_cases h2 : u % 2 = 1
  · rw [if_pos h2]; exact dp3_le_729 (Nat.mod_lt _ (by decide))
  rw [if_neg h2]
  by_cases h4 : u % 4 = 2
  · rw [if_pos h4]
    exact dp3_le_729 (by have := Nat.mod_lt (inv1000 (u / 2) * (x / 2)) (by decide : 0 < 500); omega)
  rw [if_neg h4]
  by_cases h8 : u % 8 = 4
  · rw [if_pos h8]
    by_cases hx4 : x % 4 = 0
    · rw [if_pos hx4]
      have hlt := Nat.mod_lt (inv1000 (u / 4) * (x / 4)) (by decide : 0 < 250)
      exact max_le (dp3_le_729 (by omega)) (dp3_le_729 (by omega))
    · rw [if_neg hx4]; omega
  · rw [if_neg h8]
    by_cases hx8 : x % 8 = 0
    · rw [if_pos hx8]
      have hlt := Nat.mod_lt (inv125 (u / 8 % 125) * (x / 8)) (by decide : 0 < 125)
      exact max_le (max_le (dp3_le_729 (by omega)) (dp3_le_729 (by omega)))
                   (max_le (dp3_le_729 (by omega)) (dp3_le_729 (by omega)))
    · rw [if_neg hx8]; omega
theorem mod_mul_cancel_inv {v inv y x m : ℕ}
    (hinv : (v * inv) % m = 1) (hvy : (v * y) % m = x % m) :
    y % m = (inv * x) % m := by
  have h1 : ((inv * v) * y) % m = (inv * x) % m := by
    calc
      ((inv * v) * y) % m = (inv * (v * y)) % m := by rw [Nat.mul_assoc]
      _ = (inv % m * ((v * y) % m)) % m := Nat.mul_mod inv (v * y) m
      _ = (inv % m * (x % m)) % m := by rw [hvy]
      _ = (inv * x) % m := (Nat.mul_mod inv x m).symm
  have h2 : ((inv * v) * y) % m = y % m := by
    rw [Nat.mul_mod, Nat.mul_comm inv v, hinv, one_mul, Nat.mod_mod]
  exact h2.symm.trans h1
theorem cap3WithInv_sound (inv1000 inv125 : ℕ → ℕ)
    (hinv1000 : ∀ v < 1000, v % 2 = 1 → v % 5 ≠ 0 → (v * inv1000 v) % 1000 = 1)
    (hinv125 : ∀ v < 125, v % 5 ≠ 0 → (v * inv125 v) % 125 = 1)
    {u x y : ℕ} (hu : u < 1000) (hy : y < 1000)
    (hx2 : x % 2 = 0) (hx5 : x % 5 ≠ 0) (hxy : (u * y) % 1000 = x) :
    lowProduct 3 y ≤ cap3WithInv inv1000 inv125 u x := by
  rw [dp3_eq y hy]
  unfold cap3WithInv
  simp only [nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, cnat_beq, larger_eq]
  have hx1000 : x < 1000 := by rw [← hxy]; exact Nat.mod_lt _ (by decide)
  by_cases h5 : u % 5 = 0
  · exfalso
    have h1 : (u * y) % 5 = 0 := by rw [Nat.mul_mod, h5, zero_mul, Nat.zero_mod]
    have h2 : ((u * y) % 1000) % 5 = (u * y) % 5 := Nat.mod_mod_of_dvd _ (by decide)
    omega
  rw [if_neg h5]
  by_cases h2 : u % 2 = 1
  · rw [if_pos h2]
    have hi := hinv1000 u hu h2 h5
    have hyeq := mod_mul_cancel_inv hi (hxy.trans (Nat.mod_eq_of_lt hx1000).symm)
    rw [Nat.mod_eq_of_lt hy] at hyeq; rw [hyeq]
  rw [if_neg h2]
  by_cases h4 : u % 4 = 2
  · rw [if_pos h4]
    have hi1000 := hinv1000 (u / 2) (by omega) (by omega) (by omega)
    have hi500 : ((u / 2) * inv1000 (u / 2)) % 500 = 1 := by
      have := Nat.mod_mod_of_dvd ((u / 2) * inv1000 (u / 2)) (show 500 ∣ 1000 by decide)
      omega
    have hvy : ((u / 2) * y) % 500 = (x / 2) % 500 := by
      have hu2 : 2 * (u / 2) = u := by omega
      have h1 : 2 * ((u / 2) * y) = u * y := by rw [← Nat.mul_assoc, hu2]
      have h2 := Nat.mul_mod_mul_left 2 ((u / 2) * y) 500
      rw [h1] at h2; omega
    have hy500 := mod_mul_cancel_inv hi500 hvy
    set y0 := (inv1000 (u / 2) * (x / 2)) % 500
    have hy0_lt : y0 < 500 := Nat.mod_lt _ (by decide)
    have hcases : y = y0 ∨ y = y0 + 500 := by omega
    rcases hcases with rfl | rfl
    · exact dp3_add500
    · exact le_rfl
  rw [if_neg h4]
  by_cases h8 : u % 8 = 4
  · rw [if_pos h8]
    by_cases hx4 : x % 4 = 0
    · rw [if_pos hx4]
      have hi1000 := hinv1000 (u / 4) (by omega) (by omega) (by omega)
      have hi250 : ((u / 4) * inv1000 (u / 4)) % 250 = 1 := by
        have := Nat.mod_mod_of_dvd ((u / 4) * inv1000 (u / 4)) (show 250 ∣ 1000 by decide)
        omega
      have hvy : ((u / 4) * y) % 250 = (x / 4) % 250 := by
        have hu4 : 4 * (u / 4) = u := by omega
        have h1 : 4 * ((u / 4) * y) = u * y := by rw [← Nat.mul_assoc, hu4]
        have h2 := Nat.mul_mod_mul_left 4 ((u / 4) * y) 250
        rw [h1] at h2; omega
      have hy250 := mod_mul_cancel_inv hi250 hvy
      set y0 := (inv1000 (u / 4) * (x / 4)) % 250
      have hy0_lt : y0 < 250 := Nat.mod_lt _ (by decide)
      have hcases : y = y0 ∨ y = y0 + 250 ∨ y = y0 + 500 ∨ y = y0 + 750 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact dp3_add500.trans (le_max_left _ _)
      · exact dp3_add500.trans (by rw [show y0 + 250 + 500 = y0 + 750 by omega]; exact le_max_right _ _)
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exfalso
      have h1 : (u * y) % 4 = 0 := by rw [Nat.mul_mod, show u % 4 = 0 by omega, zero_mul, Nat.zero_mod]
      have h2 : ((u * y) % 1000) % 4 = (u * y) % 4 := Nat.mod_mod_of_dvd _ (by decide)
      omega
  · rw [if_neg h8]
    by_cases hx8 : x % 8 = 0
    · rw [if_pos hx8]
      have hu8 : u % 8 = 0 := by omega
      have hv5 : (u / 8 % 125) % 5 ≠ 0 := by omega
      have hi125_m := hinv125 (u / 8 % 125) (Nat.mod_lt _ (by decide)) hv5
      have hi125 : ((u / 8) * inv125 (u / 8 % 125)) % 125 = 1 := by
        calc
          ((u / 8) * inv125 (u / 8 % 125)) % 125
              = ((u / 8 % 125) * (inv125 (u / 8 % 125) % 125)) % 125 := Nat.mul_mod _ _ _
          _ = ((u / 8 % 125) % 125 * (inv125 (u / 8 % 125) % 125)) % 125 := by rw [Nat.mod_mod]
          _ = ((u / 8 % 125) * inv125 (u / 8 % 125)) % 125 := (Nat.mul_mod _ _ _).symm
          _ = 1 := hi125_m
      have hvy : ((u / 8) * y) % 125 = (x / 8) % 125 := by
        have hu8' : 8 * (u / 8) = u := by omega
        have h1 : 8 * ((u / 8) * y) = u * y := by rw [← Nat.mul_assoc, hu8']
        have h2 := Nat.mul_mod_mul_left 8 ((u / 8) * y) 125
        rw [h1] at h2; omega
      have hy125 := mod_mul_cancel_inv hi125 hvy
      set y0 := (inv125 (u / 8 % 125) * (x / 8)) % 125
      have hy0_lt : y0 < 125 := Nat.mod_lt _ (by decide)
      have hcases : y = y0 ∨ y = y0 + 125 ∨ y = y0 + 250 ∨ y = y0 + 375 ∨
                    y = y0 + 500 ∨ y = y0 + 625 ∨ y = y0 + 750 ∨ y = y0 + 875 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (dp3_add500.trans (le_max_left _ _)).trans (le_max_left _ _)
      · exact (dp3_add500.trans (by rw [show y0 + 125 + 500 = y0 + 625 by omega]; exact le_max_right _ _)).trans (le_max_left _ _)
      · exact (dp3_add500.trans (by rw [show y0 + 250 + 500 = y0 + 750 by omega]; exact le_max_left _ _)).trans (le_max_right _ _)
      · exact (dp3_add500.trans (by rw [show y0 + 375 + 500 = y0 + 875 by omega]; exact le_max_right _ _)).trans (le_max_right _ _)
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    · exfalso
      have h1 : (u * y) % 8 = 0 := by rw [Nat.mul_mod, show u % 8 = 0 by omega, zero_mul, Nat.zero_mod]
      have h2 : ((u * y) % 1000) % 8 = (u * y) % 8 := Nat.mod_mod_of_dvd _ (by decide)
      omega
def sumG1 (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | inv :: rest => Nat.add (dp3 (Nat.mod (Nat.mul inv x) 1000)) (sumG1 x rest)
def sumG2 (x2 : ℕ) : List ℕ → ℕ
  | [] => 0
  | inv :: rest => Nat.add (dp3 (Nat.add (Nat.mod (Nat.mul inv x2) 500) 500)) (sumG2 x2 rest)
def sumG4 (x4 : ℕ) : List ℕ → ℕ
  | [] => 0
  | inv :: rest =>
    let y0 := Nat.mod (Nat.mul inv x4) 250
    Nat.add (larger (dp3 (Nat.add y0 500)) (dp3 (Nat.add y0 750))) (sumG4 x4 rest)
def sumG8 (x8 : ℕ) : List ℕ → ℕ
  | [] => 0
  | inv :: rest =>
    let y0 := Nat.mod (Nat.mul inv x8) 125
    let m1 := larger (dp3 (Nat.add y0 500)) (dp3 (Nat.add y0 625))
    let m2 := larger (dp3 (Nat.add y0 750)) (dp3 (Nat.add y0 875))
    Nat.add (larger m1 m2) (sumG8 x8 rest)
def splitUs (inv1000 inv125 : ℕ → ℕ) : ℕ → ℕ → (List ℕ × List ℕ × List ℕ × List ℕ)
  | 0, _ => ([], [], [], [])
  | d + 1, u =>
    let (l1, l2, l4, l8) := splitUs inv1000 inv125 d (u + 1)
    if u % 5 = 0 then (l1, l2, l4, l8)
    else if u % 2 = 1 then (inv1000 u :: l1, l2, l4, l8)
    else if u % 4 = 2 then (l1, inv1000 (u / 2) :: l2, l4, l8)
    else if u % 8 = 4 then (l1, l2, inv1000 (u / 4) :: l4, l8)
    else (l1, l2, l4, inv125 (u / 8 % 125) :: l8)
noncomputable def sumBlock3X (l1 l2 l4 l8 : List ℕ) (x : ℕ) : ℕ :=
  let s12 := Nat.add (sumG1 x l1) (sumG2 (Nat.div x 2) l2)
  let s4 := cnat (Nat.beq (Nat.mod x 4) 0) (sumG4 (Nat.div x 4) l4) 0
  let s8 := cnat (Nat.beq (Nat.mod x 8) 0) (sumG8 (Nat.div x 8) l8) 0
  Nat.add s12 (Nat.add s4 s8)
theorem sumBlock3X_eq (inv1000 inv125 : ℕ → ℕ) (a b x : ℕ) (hab : a ≤ b) :
    let (l1, l2, l4, l8) := splitUs inv1000 inv125 (b - a) a
    sumBlock3X l1 l2 l4 l8 x = ∑ u ∈ Ico a b, cap3WithInv inv1000 inv125 u x := by
  suffices h : ∀ d a,
      let (l1, l2, l4, l8) := splitUs inv1000 inv125 d a
      sumBlock3X l1 l2 l4 l8 x = ∑ u ∈ Ico a (a + d), cap3WithInv inv1000 inv125 u x by
    have := h (b - a) a
    rwa [Nat.add_sub_cancel' hab] at this
  intro d
  induction d with
  | zero =>
    intro a; simp [splitUs, sumBlock3X, sumG1, sumG2, sumG4, sumG8, cnat_beq]
  | succ d ih =>
    intro a
    rw [show a + (d + 1) = (a + 1) + d by omega, sum_eq_sum_Ico_succ_bot (by omega : a < (a + 1) + d)]
    have hih := ih (a + 1)
    dsimp only [splitUs]
    rcases hsp : splitUs inv1000 inv125 d (a + 1) with ⟨l1, l2, l4, l8⟩
    rw [hsp] at hih
    dsimp only at hih ⊢
    rw [← hih]
    unfold cap3WithInv sumBlock3X
    simp only [nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, cnat_beq]
    by_cases h5 : a % 5 = 0
    · rw [if_pos h5, if_pos h5, zero_add]
    rw [if_neg h5, if_neg h5]
    by_cases h2 : a % 2 = 1
    · rw [if_pos h2, if_pos h2]
      simp only [sumG1, nat_add_eq, nat_mul_eq, nat_mod_eq]; omega
    rw [if_neg h2, if_neg h2]
    by_cases h4 : a % 4 = 2
    · rw [if_pos h4, if_pos h4]
      simp only [sumG2, nat_add_eq, nat_mul_eq, nat_mod_eq]; omega
    rw [if_neg h4, if_neg h4]
    by_cases h8 : a % 8 = 4
    · rw [if_pos h8, if_pos h8]
      by_cases hx4 : x % 4 = 0
      · simp only [hx4, if_true, sumG4, nat_add_eq, nat_mul_eq, nat_mod_eq]; omega
      · simp only [hx4, if_false]; omega
    · rw [if_neg h8, if_neg h8]
      by_cases hx8 : x % 8 = 0
      · simp only [hx8, if_true, sumG8, nat_add_eq, nat_mul_eq, nat_mod_eq]; omega
      · simp only [hx8, if_false]; omega
noncomputable def packList48 (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.add (f x) (Nat.mul B48 (packList48 f xs))
theorem packList48_eq (f : ℕ → ℕ) (xs : List ℕ) :
    packList48 f xs = packDigits B48 (fun j => f (xs.getD j 0)) 0 xs.length := by
  suffices h : ∀ xs start,
      packList48 f xs = packDigits B48 (fun j => f (xs.getD (j - start) 0)) start xs.length by
    simpa using h xs 0
  intro xs
  induction xs with
  | nil => intro start; simp [packList48, packDigits]
  | cons x xs ih =>
    intro start
    simp only [packList48, nat_add_eq, nat_mul_eq, List.length_cons, packDigits]
    have h0 : (x :: xs).getD (start - start) 0 = x := by simp
    rw [h0, ih (start + 1)]
    congr 2
    simp only [packDigits_sum]
    apply sum_congr rfl
    intro i _
    have h1 : (x :: xs).getD (start + 1 + i - start) 0 = xs.getD (start + 1 + i - (start + 1)) 0 := by
      have : start + 1 + i - start = (start + 1 + i - (start + 1)) + 1 := by omega
      rw [this]; rfl
    rw [h1]
noncomputable def checkCum3 (inv1000 inv125 : ℕ → ℕ) (xs : List ℕ) (knot cum : ℕ → ℕ) (R : ℕ) : Bool :=
  Nat.beq (cum 0) 0 &&
  (List.range R).all fun i =>
    let (l1, l2, l4, l8) := splitUs inv1000 inv125 (Nat.sub (knot (i + 1)) (knot i)) (knot i)
    Nat.beq (cum (i + 1)) (Nat.add (cum i) (packList48 (sumBlock3X l1 l2 l4 l8) xs))
theorem checkCum3_sound (inv1000 inv125 : ℕ → ℕ) (xs : List ℕ) (knot cum : ℕ → ℕ) (R : ℕ)
    (hk0 : knot 0 = 0) (hk_mono : ∀ i < R, knot i ≤ knot (i + 1))
    (hpass : checkCum3 inv1000 inv125 xs knot cum R = true) :
    ∀ i ≤ R, cum i = packDigits B48
      (fun j => ∑ u ∈ range (knot i), cap3WithInv inv1000 inv125 u (xs.getD j 0)) 0 xs.length := by
  simp only [checkCum3, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range,
    nat_add_eq, nat_sub_eq] at hpass
  obtain ⟨hc0, hstep⟩ := hpass
  intro i hi
  induction i with
  | zero =>
    rw [hc0, hk0]
    simp [packDigits_sum]
  | succ i ih =>
    have h1 := hstep i (by omega)
    have h2 := ih (by omega)
    have hmono := hk_mono i (by omega)
    rw [h1, h2, packList48_eq]
    simp only [packDigits_sum, ← sum_add_distrib, zero_add]
    apply sum_congr rfl
    intro j _
    rw [← Nat.add_mul]
    congr 1
    have hblk := sumBlock3X_eq inv1000 inv125 (knot i) (knot (i + 1)) (xs.getD j 0) hmono
    rcases hsp : splitUs inv1000 inv125 (knot (i + 1) - knot i) (knot i) with ⟨l1, l2, l4, l8⟩
    rw [hsp] at hblk
    dsimp only at hblk ⊢
    rw [hblk]
    have hsplit := sum_Ico_consecutive (fun u => cap3WithInv inv1000 inv125 u (xs.getD j 0))
      (Nat.zero_le (knot i)) hmono
    simpa only [Nat.Ico_zero_eq_range] using hsplit
inductive Part where
  | nil : Part
  | cons (a c m : ℕ) (t : Part) : Part
noncomputable def fP (v : ℕ) (f : ℕ → Part) : Part := Nat.rec (motive := fun _ => Part) (f 0) (fun m _ => f (Nat.succ m)) v
/-- the steps of the index range from ia to ie, each at most a / g long (or one knot) -/
noncomputable def mkP (T : KnotTier) (g ie : ℕ) : ℕ → ℕ → Part :=
  Nat.rec (motive := fun _ => ℕ → Part) (fun _ => Part.nil)
    (fun _ ih ia => Bool.rec (motive := fun _ => Part) Part.nil
      (fP (T.pos ia) fun a => fP (smaller ie (larger (Nat.succ ia) (T.ceilIdx (Nat.add a (Nat.div a g))))) fun i' =>
        fP (Nat.sub (T.pos i') 1) fun c => fP (Nat.sub (T.mass i') (T.mass ia)) fun m => Part.cons a c m (ih i'))
      (Nat.blt ia ie))
/-- 1, 3, 10, 30, 100, ... -/
noncomputable def bnd (i : ℕ) : ℕ := Nat.mul (Nat.pow 10 (Nat.div i 2)) (Nat.succ (Nat.mul 2 (Nat.mod i 2)))
noncomputable def part (T : KnotTier) (i g : ℕ) : Part :=
  mkP T (Nat.pow 2 (Nat.succ g)) (T.ceilIdx (bnd (Nat.succ i))) 1000000 (T.ceilIdx (bnd i))
noncomputable def sumP (p : Part) : ℕ → ℕ → ℕ → ℕ :=
  Part.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun a c m _ ih lo hi acc => fN (Nat.add acc (Nat.mul (ub (Nat.div lo c) (Nat.div hi a)) m)) (ih lo hi)) p
theorem fP_eq (v : ℕ) (f : ℕ → Part) : fP v f = f v := by cases v <;> rfl
theorem mkP_succ (T : KnotTier) (g ie d ia : ℕ) : mkP T g ie (d + 1) ia = if ia < ie then
    Part.cons (T.pos ia) (T.pos (min ie (max (ia + 1) (T.ceilIdx (T.pos ia + T.pos ia / g)))) - 1)
      (T.mass (min ie (max (ia + 1) (T.ceilIdx (T.pos ia + T.pos ia / g)))) - T.mass ia)
      (mkP T g ie d (min ie (max (ia + 1) (T.ceilIdx (T.pos ia + T.pos ia / g))))) else Part.nil := by
  change Bool.rec (motive := fun _ => Part) Part.nil _ (Nat.blt ia ie) = _
  cases h : Nat.blt ia ie
  · rw [if_neg]
    intro c; rw [Nat.blt_eq.mpr c] at h; exact Bool.noConfusion h
  · rw [if_pos (Nat.blt_eq.mp h)]
    dsimp only
    rw [fP_eq, fP_eq, fP_eq, fP_eq, smaller_eq, larger_eq]
    rfl
theorem sumP_cons (a c m : ℕ) (t : Part) (lo hi acc : ℕ) :
    sumP (Part.cons a c m t) lo hi acc = sumP t lo hi (acc + ub (lo / c) (hi / a) * m) := by
  change fN _ _ = _; rw [fN_eq]; rfl
theorem mkP_spec {T : KnotTier} (V : ValidTier T) {lo hi H g ie : ℕ} (hlh : lo ≤ hi) (hH : hi ≤ H)
    (d ia acc : ℕ) (hia : 1 ≤ ia) (hle : ia ≤ ie) (hfuel : ie - ia ≤ d) :
    ∃ f : ℕ → ℕ, sumP (mkP T g ie d ia) lo hi acc = acc + packDigits B48 f 0 T.L ∧
      (∀ z, lo ≤ z → z ≤ hi → ∀ j < T.L,
        (∑ q ∈ Ico (T.pos ia) (T.pos ie), dp (z / q) * T.cap (q % T.M) (T.xs.getD j 0)) ≤ f j) ∧
      (∀ j < T.L, f j ≤ ∑ q ∈ Ico (T.pos ia) (T.pos ie), (4 * (H / q) + 5) * T.cap (q % T.M) (T.xs.getD j 0)) := by
  have stop (acc : ℕ) (e : ia = ie) : ∃ f : ℕ → ℕ, acc = acc + packDigits B48 f 0 T.L ∧
      (∀ z, lo ≤ z → z ≤ hi → ∀ j < T.L,
        (∑ q ∈ Ico (T.pos ia) (T.pos ie), dp (z / q) * T.cap (q % T.M) (T.xs.getD j 0)) ≤ f j) ∧
      (∀ j < T.L, f j ≤ ∑ q ∈ Ico (T.pos ia) (T.pos ie), (4 * (H / q) + 5) * T.cap (q % T.M) (T.xs.getD j 0)) := by
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · simp only [packDigits_sum, zero_mul, sum_const_zero, add_zero]
    · intro z _ _ j _; rw [e, Ico_self, sum_empty]
    · intro j _; exact Nat.zero_le _
  induction d generalizing ia acc with
  | zero => exact stop acc (by omega)
  | succ d ih =>
    rw [mkP_succ]
    by_cases hlt : ia < ie
    · rw [if_pos hlt, sumP_cons]
      set i' := min ie (max (ia + 1) (T.ceilIdx (T.pos ia + T.pos ia / g))) with hi'
      have hgt : ia < i' := by omega
      have hle' : i' ≤ ie := by omega
      set a := T.pos ia
      set b := T.pos i'
      have ha1 : 1 ≤ a := pos_ge_1 V hia
      have hab : a < b := pos_strict V hgt
      have hbc : b ≤ T.pos ie := pos_mono V hle'
      have hag : a / g ≤ a := Nat.div_le_self a g
      have hb4 : b ≤ 4 * a := by
        have h1 : i' ≤ max (ia + 1) (T.ceilIdx (a + a / g)) := by omega
        have hp := pos_mono V h1
        rcases le_total (ia + 1) (T.ceilIdx (a + a / g)) with h | h
        · rw [max_eq_right h] at hp
          have := (pos_ceilIdx_bounds V (t := a + a / g) (Nat.lt_of_lt_of_le ha1 (Nat.le_add_right _ _))).2
          omega
        · rw [max_eq_left h] at hp
          have := pos_succ_le_dbl V hia
          change b ≤ _ at hp
          change _ ≤ 2 * a at this
          omega
      set wt := ub (lo / (b - 1)) (hi / a)
      have hq0 : lo / (b - 1) ≤ hi / a :=
        (Nat.div_le_div_right hlh).trans (Nat.div_le_div_left (by omega) ha1)
      have hwt : wt ≤ hi / a + 1 := (ub_spec hq0 le_rfl).2
      obtain ⟨frest, hloop, hlow, hup⟩ := ih i' (acc + wt * (T.mass i' - T.mass ia)) (by omega) hle' (by omega)
        (fun acc e => by
          refine ⟨fun _ => 0, ?_, ?_, ?_⟩
          · simp only [packDigits_sum, zero_mul, sum_const_zero, add_zero]
          · intro z _ _ j _; rw [e, Ico_self, sum_empty]
          · intro j _; exact Nat.zero_le _)
      refine ⟨fun j => wt * (∑ q ∈ Ico a b, T.cap (q % T.M) (T.xs.getD j 0)) + frest j, ?_, ?_, ?_⟩
      · rw [hloop, mass_diff_pack V hgt.le, Nat.add_assoc]
        congr 1
        simp only [packDigits_sum, mul_sum, ← sum_add_distrib, zero_add]
        apply sum_congr rfl
        intro j _
        rw [← mul_sum]
        dsimp only [a, b]
        ring
      · intro z hlz hzh j hj
        rw [← sum_Ico_consecutive _ hab.le hbc]
        apply Nat.add_le_add _ (hlow z hlz hzh j hj)
        rw [mul_sum]
        apply sum_le_sum
        intro q hq
        obtain ⟨hqa, hqb⟩ := mem_Ico.mp hq
        apply Nat.mul_le_mul_right
        refine (ub_spec ?_ ?_).1
        · exact (Nat.div_le_div_left (by omega : q ≤ b - 1) (by omega)).trans (Nat.div_le_div_right hlz)
        · exact (Nat.div_le_div_right hzh).trans (Nat.div_le_div_left hqa ha1)
      · intro j hj
        rw [← sum_Ico_consecutive _ hab.le hbc]
        apply Nat.add_le_add _ (hup j hj)
        rw [mul_sum]
        apply sum_le_sum
        intro q hq
        obtain ⟨hqa, hqb⟩ := mem_Ico.mp hq
        apply Nat.mul_le_mul_right
        have hqp : 0 < q := by omega
        have h1 : H < (H / q + 1) * q := by
          have hdm := Nat.div_add_mod H q
          have hml := Nat.mod_lt H hqp
          rw [Nat.add_mul, one_mul, Nat.mul_comm (H / q) q]
          omega
        have h2 : hi < (H / q + 1) * (4 * a) :=
          (hH.trans_lt h1).trans_le (Nat.mul_le_mul_left _ (by omega))
        have h3 : hi / a < 4 * (H / q + 1) := by
          apply (Nat.div_lt_iff_lt_mul ha1).mpr
          simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h2
        omega
    · rw [if_neg hlt]; exact stop acc (by omega)

/-- start of segment i -/
noncomputable def P (T : KnotTier) (i : ℕ) : ℕ := T.pos (T.ceilIdx (bnd i))
def Bnds (T : KnotTier) : Prop := P T 0 = 1 ∧ ∀ i < 12, 1 ≤ T.ceilIdx (bnd i) ∧
  T.ceilIdx (bnd i) ≤ T.ceilIdx (bnd (i + 1)) ∧ T.ceilIdx (bnd (i + 1)) ≤ 1000000
def Inv (T : KnotTier) (lo hi H Q i acc : ℕ) : Prop := P T i ≤ Q ∧ ∃ f : ℕ → ℕ,
  acc = packDigits B48 f 0 T.L ∧
  (∀ z, lo ≤ z → z ≤ hi → ∀ j < T.L,
    (∑ q ∈ Ico (P T i) Q, dp (z / q) * T.cap (q % T.M) (T.xs.getD j 0)) ≤ f j) ∧
  (∀ j < T.L, f j ≤ ∑ q ∈ Ico (P T i) Q, (4 * (H / q) + 5) * T.cap (q % T.M) (T.xs.getD j 0))
theorem Inv.mono {T : KnotTier} {lo hi lo' hi' H Q i acc : ℕ} (h : Inv T lo hi H Q i acc)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : Inv T lo' hi' H Q i acc := by
  obtain ⟨hQ, f, e, hl, hu⟩ := h
  exact ⟨hQ, f, e, fun z a b => hl z (h1.trans a) (b.trans h2), hu⟩
theorem inv_seg {T : KnotTier} (V : ValidTier T) (S : Bnds T) {lo hi H Q i g acc : ℕ} (hi12 : i < 12)
    (hlh : lo ≤ hi) (hH : hi ≤ H) (h : Inv T lo hi H Q (i + 1) acc) :
    Inv T lo hi H Q i (sumP (part T i g) lo hi acc) := by
  obtain ⟨hQ, f, e, hl, hu⟩ := h
  obtain ⟨s1, s2, s3⟩ := S.2 i hi12
  have hP : P T i ≤ P T (i + 1) := pos_mono V s2
  obtain ⟨f', e', hl', hu'⟩ := mkP_spec V (g := Nat.pow 2 (Nat.succ g)) hlh hH 1000000 (T.ceilIdx (bnd i)) acc s1 s2 (by omega)
  refine ⟨hP.trans hQ, fun j => f' j + f j, ?_, ?_, ?_⟩
  · change sumP (mkP T _ (T.ceilIdx (bnd (i + 1))) 1000000 _) lo hi acc = _
    rw [e', e]
    simp only [packDigits_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  · intro z a b j hj
    rw [← sum_Ico_consecutive _ hP hQ]
    exact Nat.add_le_add (hl' z a b j hj) (hl z a b j hj)
  · intro j hj
    rw [← sum_Ico_consecutive _ hP hQ]
    exact Nat.add_le_add (hu' j hj) (hu j hj)

/-! packed lane test -/
theorem lane_bit {L : ℕ} (c : ℕ → ℕ) (hc : ∀ j < L, c j < B48) {j : ℕ} (hj : j < L) :
    (packDigits B48 c 0 L).testBit (64 * j + 63) = decide (2 ^ 63 ≤ c j) := by
  have h := unpack_digit (B := B48) (by decide) c j 0 L hj (by simpa using hc)
  rw [zero_add] at h
  have hB : B48 = 2 ^ 64 := B48_eq
  have h2 : (packDigits B48 c 0 L).testBit (64 * j + 63) = (c j).testBit 63 := by
    rw [← h, hB, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [Nat.add_comm]
  rw [h2]
  have h3 := hc j hj
  rw [hB] at h3
  by_cases h4 : 2 ^ 63 ≤ c j
  · rw [decide_eq_true h4]
    exact Nat.testBit_eq_decide_div_mod_eq ▸ (by
      have : c j / 9223372036854775808 = 1 := by omega
      simp [this])
  · rw [decide_eq_false h4]
    exact Nat.testBit_lt_two_pow (by omega)
def ones (L : ℕ) : ℕ := packDigits B48 (fun _ => 1) 0 L
/-- bit 64 * j + 63 is set when lane j of acc is at least 2^63 - b -/
noncomputable def flags (L b acc : ℕ) : ℕ :=
  Nat.land (Nat.add acc (Nat.mul b (ones L))) (Nat.mul 9223372036854775808 (ones L))
theorem flags_bit {L b : ℕ} (f : ℕ → ℕ) (hf : ∀ j < L, f j < 2 ^ 63) (hb : b ≤ 2 ^ 63) {j : ℕ} (hj : j < L)
    (h : (flags L b (packDigits B48 f 0 L)).testBit (64 * j + 63) = false) : f j + b < 2 ^ 63 := by
  have e1 : packDigits B48 f 0 L + b * ones L = packDigits B48 (fun j => f j + b) 0 L := by
    simp only [ones, packDigits_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 : 9223372036854775808 * ones L = packDigits B48 (fun _ => 2 ^ 63) 0 L := by
    simp only [ones, packDigits_sum, mul_sum]
    exact sum_congr rfl fun i _ => by norm_num
  change (Nat.land (packDigits B48 f 0 L + b * ones L) (9223372036854775808 * ones L)).testBit _ = false at h
  rw [e1, e2] at h
  change ((_ &&& _ : ℕ)).testBit _ = false at h
  rw [Nat.testBit_land, lane_bit _ (fun i hi => by have := hf i hi; rw [B48_eq]; omega) hj,
    lane_bit _ (fun i _ => by rw [B48_eq]; norm_num) hj] at h
  simp at h
  omega
theorem inv_small {T : KnotTier} (V : ValidTier T) {lo hi H Q acc : ℕ} (S : Bnds T)
    (h : Inv T lo hi H Q 0 acc) (hQ : Q ≤ 2 ^ 20) (hroom : 9 ^ T.w * (80 * H + 5 * 2 ^ 20) < 2 ^ 63) :
    ∃ f : ℕ → ℕ, acc = packDigits B48 f 0 T.L ∧ (∀ j < T.L, f j < 2 ^ 63) ∧
      (∀ z, lo ≤ z → z ≤ hi → ∀ j < T.L,
        (∑ q ∈ Ico 1 Q, dp (z / q) * T.cap (q % T.M) (T.xs.getD j 0)) ≤ f j) := by
  obtain ⟨_, f, e, hl, hu⟩ := h
  rw [S.1] at hl hu
  refine ⟨f, e, fun i hiL => ?_, hl⟩
  have hM : 0 < T.M := by unfold KnotTier.M; positivity
  refine ((hu i hiL).trans ?_).trans_lt hroom
  calc
    _ ≤ ∑ q ∈ Ico 1 Q, (4 * (H / q) + 5) * 9 ^ T.w :=
      sum_le_sum fun q _ => Nat.mul_le_mul_left _ (V.hcap_le _ (Nat.mod_lt q hM) i hiL)
    _ ≤ ∑ q ∈ Ico 1 (2 ^ 20), (4 * (H / q) + 5) * 9 ^ T.w :=
      sum_le_sum_of_subset (Ico_subset_Ico le_rfl hQ)
    _ = 9 ^ T.w * (4 * (∑ q ∈ Ico 1 (2 ^ 20), H / q) + ∑ _q ∈ Ico 1 (2 ^ 20), 5) := by
      rw [← sum_mul, Nat.mul_comm, sum_add_distrib, ← mul_sum]
    _ ≤ 9 ^ T.w * (4 * (20 * H) + 5 * 2 ^ 20) := by
      apply Nat.mul_le_mul_left
      apply Nat.add_le_add (Nat.mul_le_mul_left 4 (dyadic_harmonic H 20))
      simp
    _ = 9 ^ T.w * (80 * H + 5 * 2 ^ 20) := by ring
theorem window_bound {T : KnotTier} (V : ValidTier T) {n lo stop Q j : ℕ} (hn : 0 < n) (hj : j < T.L)
    (hx : n % T.M = T.xs.getD j 0) (hlo : lo ≤ n / T.M) (hst : n / T.M < stop) (hQp : 0 < Q)
    (hlong : 10 ^ (T.w - 1) * Q ≤ lo * T.M) :
    digitProductSum n ≤ (∑ q ∈ Ico 1 Q, dp ((n / T.M) / q) * T.cap (q % T.M) (T.xs.getD j 0)) +
      spacedTail (lo * T.M) (stop * T.M - 1) Q := by
  have hM : 0 < T.M := by unfold KnotTier.M; positivity
  have hlow_n : lo * T.M ≤ n := (Nat.mul_le_mul_right _ hlo).trans (Nat.div_mul_le_self n _)
  have htotal : digitProductSum n = ∑ q ∈ n.divisors, dp (n / q) :=
    (Nat.sum_divisorsAntidiagonal (fun d _ => (Nat.digits 10 d).prod)).symm.trans
    (Nat.sum_divisorsAntidiagonal' (fun d _ => (Nat.digits 10 d).prod))
  have hsplit := sum_filter_add_sum_filter_not n.divisors (fun q => q < Q) (fun q => dp (n / q))
  have hnot : (n.divisors.filter fun q => ¬ q < Q) = n.divisors.filter fun q => Q ≤ q := by
    ext q; simp only [mem_filter, not_lt]
  rw [htotal, ← hsplit, hnot]
  apply Nat.add_le_add
  · have hsub : n.divisors.filter (fun q => q < Q) ⊆ Ico 1 Q := by
      intro q hq
      obtain ⟨dv, hlt⟩ := mem_filter.mp hq
      exact mem_Ico.mpr ⟨Nat.pos_of_mem_divisors dv, hlt⟩
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset hsub)
    intro q hq
    obtain ⟨dv, hlt⟩ := mem_filter.mp hq
    have hdvd := Nat.dvd_of_mem_divisors dv
    have hqp := Nat.pos_of_mem_divisors dv
    have hlarge : 10 ^ (T.w - 1) ≤ n / q :=
      (Nat.le_div_iff_mul_le hqp).mpr ((Nat.mul_le_mul_left _ hlt.le).trans (hlong.trans hlow_n))
    rw [split_low_full T.w (n / q) (fun _ => hlarge), Nat.mul_comm (lowProduct T.w _)]
    have heq : (n / q) / 10 ^ T.w = (n / T.M) / q := by
      unfold KnotTier.M; rw [Nat.div_div_eq_div_mul, Nat.mul_comm q, ← Nat.div_div_eq_div_mul]
    rw [heq]
    apply Nat.mul_le_mul_left
    rw [← low_product_mod T.w (n / q)]
    exact V.henv (q % T.M) (Nat.mod_lt q hM) ((n / q) % T.M) (Nat.mod_lt _ hM) j hj (by
      rw [← Nat.mul_mod, Nat.mul_div_cancel' hdvd, hx])
  · have hhi_n' : n ≤ stop * T.M - 1 := by
      have hlt : n < stop * T.M := (Nat.div_lt_iff_lt_mul hM).mp hst
      omega
    exact spacedTail_sound hn hlow_n hhi_n' hQp
noncomputable def band (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl

/-! ## Exceptional n: smooth part times a cofactor with at most three prime factors -/
/-- w times a multiple of every number from 1 to s -/
noncomputable def lcmL : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun w => w)
    (fun m ih w => fN (Nat.mul w (Nat.div (Nat.succ m) (Nat.gcd w (Nat.succ m)))) ih)
theorem lcmL_dvd (s w : ℕ) : w ∣ lcmL s w ∧ ∀ q, 0 < q → q ≤ s → q ∣ lcmL s w := by
  induction s generalizing w with
  | zero => exact ⟨dvd_rfl, fun q h h' => by omega⟩
  | succ s ih =>
    have e : lcmL (s + 1) w = lcmL s (w * ((s + 1) / Nat.gcd w (s + 1))) := by
      change fN _ _ = _; rw [fN_eq]; rfl
    obtain ⟨h1, h2⟩ := ih (w * ((s + 1) / Nat.gcd w (s + 1)))
    rw [e]
    refine ⟨(dvd_mul_right _ _).trans h1, fun q hq hqs => ?_⟩
    rcases Nat.lt_or_ge s q with h | h
    · have hq' : q = s + 1 := by omega
      subst hq'
      refine Dvd.dvd.trans ?_ h1
      nth_rewrite 1 [← Nat.mul_div_cancel' (Nat.gcd_dvd_right w (s + 1))]
      exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_left _ _) _
    · exact h2 q hq h
noncomputable def isP (p : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Nat.beq (Nat.mod (Nat.shiftRight 2891462833508853932 p) 2) 1)
    (band (Nat.blt p 4096) (Nat.beq (Nat.gcd p (lcmL 63 1)) 1)) (Nat.ble 64 p)
theorem isP_small : ∀ p < 64, Nat.beq (Nat.mod (Nat.shiftRight 2891462833508853932 p) 2) 1 = true → p.Prime := by
  decide +kernel
theorem isP_sound {p : ℕ} (h : isP p = true) : p.Prime := by
  unfold isP at h
  cases c : Nat.ble 64 p
  · rw [c] at h; exact isP_small p (ble_false c) h
  · rw [c] at h
    have hp : 64 ≤ p := Nat.le_of_ble_eq_true c
    change band (Nat.blt p 4096) (Nat.beq (Nat.gcd p (lcmL 63 1)) 1) = true at h
    rw [band_eq, Bool.and_eq_true] at h
    have h1 := Nat.blt_eq.mp h.1
    have h2 : Nat.gcd p (lcmL 63 1) = 1 := Nat.eq_of_beq_eq_true h.2
    by_contra np
    have a := Nat.minFac_sq_le_self (by omega : 0 < p) np
    have b : p.minFac < 64 := by nlinarith
    have d := Nat.dvd_gcd (Nat.minFac_dvd p) ((lcmL_dvd 63 1).2 _ (Nat.minFac_pos p) (by omega))
    rw [h2] at d
    exact absurd (Nat.dvd_one.mp d) (Nat.minFac_prime (by omega)).one_lt.ne'
theorem sum_divisors_mul_le (a b : ℕ) (F : ℕ → ℕ) :
    ∑ t ∈ (a * b).divisors, F t ≤ ∑ u ∈ a.divisors, ∑ v ∈ b.divisors, F (u * v) := by
  rw [← sum_product']
  have sub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun x => x.1 * x.2) := by
    intro t ht
    obtain ⟨hd, h0⟩ := Nat.mem_divisors.mp ht
    obtain ⟨u, v, hu, hv, e⟩ := (Nat.dvd_mul).mp hd
    refine mem_image.mpr ⟨(u, v), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ?_⟩, Nat.mem_divisors.mpr ⟨hv, ?_⟩⟩, e⟩
    · rintro rfl; simp at h0
    · rintro rfl; simp at h0
  refine (sum_le_sum_of_subset sub).trans ?_
  calc
    _ ≤ ∑ x ∈ (a.divisors ×ˢ b.divisors).image (fun x => x.1 * x.2),
        ∑ y ∈ (a.divisors ×ˢ b.divisors) with y.1 * y.2 = x, F (y.1 * y.2) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨y, hy, e⟩ := mem_image.mp hx
      have := single_le_sum (f := fun y : ℕ × ℕ => F (y.1 * y.2)) (fun _ _ => Nat.zero_le _)
        (mem_filter.mpr ⟨hy, e⟩ : y ∈ (a.divisors ×ˢ b.divisors).filter fun y => y.1 * y.2 = x)
      rwa [e] at this
    _ = _ := sum_fiberwise_of_maps_to (fun y hy => mem_image_of_mem _ hy) _
theorem card_divisors_le {D : ℕ} (k : ℕ) : ∀ m : ℕ, 0 < m → m < D ^ (k + 1) →
    (∀ q, 1 < q → q < D → ¬ q ∣ m) → m.divisors.card ≤ 2 ^ k := by
  induction k with
  | zero =>
    intro m hm hlt hq
    rcases Nat.lt_or_ge 1 m with h | h
    · exact absurd dvd_rfl (hq m h (by simpa using hlt))
    · rw [show m = 1 by omega]; simp
  | succ k ih =>
    intro m hm hlt hq
    rcases Nat.lt_or_ge 1 m with h | h
    · have pp := Nat.minFac_prime (by omega : m ≠ 1)
      have hD : D ≤ m.minFac := by
        by_contra c
        exact hq _ pp.one_lt (by omega) (Nat.minFac_dvd m)
      have e := Nat.mul_div_cancel' (Nat.minFac_dvd m)
      have hr : 0 < m / m.minFac := Nat.div_pos (Nat.minFac_le hm) pp.pos
      have h1 := ih (m / m.minFac) hr (by
        rw [Nat.div_lt_iff_lt_mul pp.pos]
        refine hlt.trans_le ?_
        rw [pow_succ D (k + 1)]
        exact Nat.mul_le_mul_left _ hD) (fun q a b c => hq q a b (c.trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd m))))
      have h2 := sum_divisors_mul_le m.minFac (m / m.minFac) (fun _ => 1)
      rw [e] at h2
      simp only [sum_const, smul_eq_mul, mul_one] at h2
      have h3 : m.minFac.divisors.card = 2 := by
        rw [pp.divisors]; exact card_pair pp.one_lt.ne
      rw [h3] at h2
      rw [pow_succ]
      omega
    · rw [show m = 1 by omega]; simpa using Nat.one_le_two_pow
theorem cofactor_sum {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hlt : m < 4096 ^ 4)
    (hq : ∀ q, 1 < q → q < 4096 → ¬ q ∣ m) :
    ∑ e ∈ m.divisors, dp (d * e) ≤ dp (d * m) + d * (8 * (m / 4096)) := by
  have hc := card_divisors_le 3 m hm hlt hq
  rw [← Nat.insert_self_properDivisors hm.ne', sum_insert Nat.self_notMem_properDivisors]
  apply Nat.add_le_add_left
  have hc' : m.properDivisors.card ≤ 8 := by
    rw [← Nat.insert_self_properDivisors hm.ne', card_insert_of_notMem Nat.self_notMem_properDivisors] at hc
    omega
  have h1 : ∀ e ∈ m.properDivisors, dp (d * e) ≤ d * (m / 4096) := by
    intro e he
    obtain ⟨hdv, hlt'⟩ := Nat.mem_properDivisors.mp he
    have ep := Nat.pos_of_dvd_of_pos hdv hm
    refine (dp_le_self (Nat.mul_pos hd ep)).trans (Nat.mul_le_mul_left _ ?_)
    rw [Nat.le_div_iff_mul_le (by decide)]
    have e1 := Nat.mul_div_cancel' hdv
    have c1 : 1 < m / e := by
      by_contra c
      have : m / e ≤ 1 := by omega
      have := Nat.mul_le_mul_left e this
      omega
    have c2 : 4096 ≤ m / e := by
      by_contra c
      exact hq _ c1 (by omega) (Nat.div_dvd_of_dvd hdv)
    calc e * 4096 ≤ e * (m / e) := Nat.mul_le_mul_left _ c2
      _ = m := e1
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [smul_eq_mul]
  calc _ ≤ 8 * (d * (m / 4096)) := Nat.mul_le_mul_right _ hc'
    _ = _ := by ring

/-- an entry x stands for the prime power (x / 64) ^ (x % 64) -/
noncomputable def valR (xs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun x _ ih => Nat.mul (Nat.pow (Nat.div x 64) (Nat.mod x 64)) ih) xs
noncomputable def allP (xs : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => band (isP (Nat.div x 64)) ih) xs
theorem allP_sound : ∀ xs : List ℕ, allP xs = true → ∀ x ∈ xs, (x / 64).Prime
  | [], _ => by simp
  | x :: xs, h => by
    change band (isP (x / 64)) (allP xs) = true at h
    rw [band_eq, Bool.and_eq_true] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact isP_sound h.1
    · exact allP_sound xs h.2 y hy
def ES (f : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], d => f d
  | x :: xs, d => ∑ i ∈ range (x % 64 + 1), ES f xs (d * (x / 64) ^ i)
noncomputable def powL (F : ℕ → ℕ → ℕ) (p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) F
    (fun _ ih d acc => fN (F d acc) fun a => fN (Nat.mul d p) fun d' => ih d' a)
noncomputable def expo (C m : ℕ) (xs : List ℕ) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun d acc => Nat.add acc (Nat.add (dpq (Nat.mul d m)) (Nat.mul d C)))
    (fun x _ ih => powL ih (Nat.div x 64) (Nat.mod x 64)) xs
theorem powL_eq {F : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (h : ∀ d acc, F d acc = acc + G d) (p e d acc : ℕ) :
    powL F p e d acc = acc + ∑ i ∈ range (e + 1), G (d * p ^ i) := by
  induction e generalizing d acc with
  | zero => change F d acc = _; rw [h]; simp
  | succ e ih =>
    have st : powL F p (e + 1) d acc = powL F p e (d * p) (F d acc) := by
      change fN (F d acc) (fun a => fN (Nat.mul d p) fun d' => powL F p e d' a) = _
      rw [fN_eq, fN_eq]; rfl
    rw [st, h]
    refine (ih (d * p) (acc + G d)).trans ?_
    rw [sum_range_succ' _ (e + 1), pow_zero, mul_one, Nat.add_assoc, Nat.add_comm (G d)]
    congr 2
    exact sum_congr rfl fun i _ => by rw [pow_succ']; congr 1; ring
theorem expo_eq (C m : ℕ) (xs : List ℕ) (d acc : ℕ) :
    expo C m xs d acc = acc + ES (fun d => dp (d * m) + d * C) xs d := by
  induction xs generalizing d acc with
  | nil => change acc + (dpq (d * m) + d * C) = _; rw [dpq_eq]; rfl
  | cons x xs ih => exact powL_eq ih _ _ d acc
theorem ES_ge (f : ℕ → ℕ) : ∀ xs : List ℕ, (∀ x ∈ xs, (x / 64).Prime) → ∀ d,
    ∑ t ∈ (valR xs).divisors, f (d * t) ≤ ES f xs d
  | [], _, d => by change ∑ t ∈ Nat.divisors 1, f (d * t) ≤ f d; simp
  | x :: xs, h, d => by
    change ∑ t ∈ ((x / 64) ^ (x % 64) * valR xs).divisors, f (d * t) ≤ _
    refine (sum_divisors_mul_le _ _ _).trans ?_
    rw [Nat.divisors_prime_pow (h x (by simp)), sum_map, ES]
    apply sum_le_sum
    intro i _
    refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) (ES_ge f xs (fun y hy => h y (by simp [hy])) _)
    simp only [Function.Embedding.coeFn_mk]
    rw [Nat.mul_assoc]
noncomputable def excOne (Bud n : ℕ) (ps : List ℕ) : Bool :=
  fB (valR ps) fun s => fB (Nat.div n s) fun m => band (Nat.beq (Nat.mul s m) n) (band (allP ps)
    (band (Nat.beq (Nat.gcd m (lcmL 4095 1)) 1) (band (Nat.blt m 281474976710656) (band (Nat.blt 0 n)
      (Nat.blt (expo (Nat.mul 8 (Nat.div m 4096)) m ps 1 0) Bud)))))
theorem excOne_sound {Bud n : ℕ} {ps : List ℕ} (h : excOne Bud n ps = true) : digitProductSum n < Bud := by
  unfold excOne at h
  rw [fB_eq, fB_eq] at h
  simp only [band_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  set s := valR ps
  set m := n.div s
  change s * m = n at h1
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro e; rw [e, Nat.zero_mul] at h1; omega)
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro e; rw [e, Nat.mul_zero] at h1; omega)
  have hq : ∀ q, 1 < q → q < 4096 → ¬ q ∣ m := by
    intro q a b c
    have d := Nat.dvd_gcd c ((lcmL_dvd 4095 1).2 q (by omega) (by omega))
    rw [h3] at d
    exact absurd (Nat.dvd_one.mp d) (by omega)
  rw [expo_eq, Nat.zero_add] at h6
  refine lt_of_le_of_lt ?_ h6
  change ∑ d ∈ n.divisors, dp d ≤ _
  rw [← h1]
  calc ∑ d ∈ (s * m).divisors, dp d ≤ ∑ u ∈ s.divisors, ∑ v ∈ m.divisors, dp (u * v) := sum_divisors_mul_le s m dp
    _ ≤ ∑ u ∈ s.divisors, (fun d => dp (d * m) + d * Nat.mul 8 (m.div 4096)) (1 * u) := by
      apply sum_le_sum
      intro u hu
      rw [Nat.one_mul]
      exact cofactor_sum hm (Nat.pos_of_mem_divisors hu) (by norm_num; exact h4) hq
    _ ≤ _ := ES_ge (fun d => dp (d * m) + d * Nat.mul 8 (m.div 4096)) ps (allP_sound ps h2) 1

/-! ## Certificate trees -/
inductive Tr where
  | leaf : Tr
  | exc (e : List ℕ) : Tr
  | run (n gs : ℕ) (t : Tr) : Tr
  | cut (w : ℕ) (l r : Tr) : Tr
noncomputable def maskE (e : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.lor (Nat.pow 2 (Nat.add (Nat.mul 64 x) 63)) ih) e
/-! The factor lists of the exceptional numbers are computed here, not written in the certificates: `excOne` checks
any list it gets (primes below 4096, product, cofactor without small prime factors), so these definitions need no proof. -/
noncomputable def fL (v : ℕ) (f : ℕ → List ℕ) : List ℕ := Nat.rec (motive := fun _ => List ℕ) (f 0) (fun m _ => f (Nat.succ m)) v
/-- the product of the primes in [64 b, 64 b + 64) -/
noncomputable def blockP (b : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i acc => fN (Nat.add (Nat.mul 64 b) i) fun p =>
    Bool.rec (motive := fun _ => ℕ) acc (Nat.mul acc p) (isP p)) 64
/-- the exponent of p in n (fuel f) -/
noncomputable def mulT (p : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih n => Bool.rec (motive := fun _ => ℕ) 0 (Nat.succ (ih (Nat.div n p))) (Nat.beq (Nat.mod n p) 0))
/-- entries p * 64 + e for the primes p in block b dividing n, put in front of acc -/
noncomputable def facB (n b : ℕ) (acc : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) acc (fun i ih => fL (Nat.add (Nat.mul 64 b) i) fun p =>
    Bool.rec (motive := fun _ => List ℕ) ih
      (Bool.rec (motive := fun _ => List ℕ) ih (List.cons (Nat.add (Nat.mul p 64) (mulT p 52 n)) ih) (isP p))
      (Nat.beq (Nat.mod n p) 0)) 64
noncomputable def facL (n : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [] (fun b ih =>
    Bool.rec (motive := fun _ => List ℕ) ih (facB n b ih) (Nat.blt 1 (Nat.gcd n (blockP b)))) 64
noncomputable def excs (T : KnotTier) (lim Bud lo : ℕ) (e : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => band (fB (Nat.add (Nat.mul lo T.M) (T.xs.getD x 0))
    fun n => Bool.rec (motive := fun _ => Bool) (excOne Bud n (facL n)) true (Nat.ble lim n)) ih) e
noncomputable def runL (T : KnotTier) (lo hi : ℕ) (k : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun i _ acc => k i acc)
    (fun _ ih i gs acc => Nat.rec (motive := fun _ => Bool) false
      (fun i' _ => fB (Nat.mod gs 8) fun g => fB (sumP (part T i' g) lo hi acc) (ih i' (Nat.div gs 8))) i)
noncomputable def chk (T : KnotTier) (b lim Bud : ℕ) (t : Tr) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Tr.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ i acc => band (Nat.beq i 0) (Nat.beq (flags T.L b acc) 0))
    (fun e lo stop i acc => band (Nat.beq i 0) (band (Nat.beq stop (Nat.succ lo))
      (band (Nat.beq (flags T.L b acc) (maskE e)) (excs T lim Bud lo e))))
    (fun n gs _ ih lo stop i acc => fB (Nat.sub stop 1) fun hi => runL T lo hi (ih lo stop) n i gs acc)
    (fun w _ _ l r lo stop i acc => fB (Nat.add lo w) fun mid => band (Nat.blt lo mid) (band (Nat.blt mid stop)
      (band (l lo mid i acc) (r mid stop i acc)))) t
theorem maskE_bit {j : ℕ} : ∀ e : List ℕ, (maskE e).testBit (64 * j + 63) = true → ∃ x ∈ e, x = j
  | [], h => by change (0 : ℕ).testBit _ = true at h; simp at h
  | x :: e, h => by
    change (2 ^ (64 * x + 63) ||| maskE e : ℕ).testBit _ = true at h
    rw [Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_two_pow] at h
      exact ⟨x, by simp, by have := of_decide_eq_true h; omega⟩
    · obtain ⟨y, hy, e'⟩ := maskE_bit e h
      exact ⟨y, by simp [hy], e'⟩
theorem excs_sound {T : KnotTier} {lim Bud lo : ℕ} : ∀ e : List ℕ, excs T lim Bud lo e = true →
    ∀ x ∈ e, lo * T.M + T.xs.getD x 0 < lim → digitProductSum (lo * T.M + T.xs.getD x 0) < Bud
  | [], _ => by simp
  | y :: e, h => by
    change band (fB (lo * T.M + T.xs.getD y 0) _) (excs T lim Bud lo e) = true at h
    rw [band_eq, Bool.and_eq_true, fB_eq] at h
    intro x hx hlt
    rcases List.mem_cons.mp hx with rfl | hx
    · have h1 := h.1
      cases c : Nat.ble lim (lo * T.M + T.xs.getD x 0)
      · rw [c] at h1; exact excOne_sound h1
      · exact absurd (Nat.le_of_ble_eq_true c) (by omega)
    · exact excs_sound e h.2 x hx hlt
theorem runL_sound {T : KnotTier} (V : ValidTier T) (S : Bnds T) {lo hi H Q : ℕ} (hlh : lo ≤ hi) (hH : hi ≤ H)
    {k : ℕ → ℕ → Bool} (n i gs acc : ℕ) (hi12 : i ≤ 12) (hI : Inv T lo hi H Q i acc)
    (h : runL T lo hi k n i gs acc = true) : ∃ i' acc', i' ≤ 12 ∧ Inv T lo hi H Q i' acc' ∧ k i' acc' = true := by
  induction n generalizing i gs acc with
  | zero => exact ⟨i, acc, hi12, hI, h⟩
  | succ n ih =>
    cases i with
    | zero => exact absurd h (by change ¬ false = true; decide)
    | succ i =>
      change fB (Nat.mod gs 8) (fun g => fB (sumP (part T i g) lo hi acc)
        (runL T lo hi k n i (Nat.div gs 8))) = true at h
      rw [fB_eq, fB_eq] at h
      exact ih i _ _ (by omega) (inv_seg V S (by omega) hlh hH hI) h
theorem chk_sound {T : KnotTier} (V : ValidTier T) (S : Bnds T) {H Q b lim Bud tl n j : ℕ}
    (hQ : Q ≤ 2 ^ 20) (hroom : 9 ^ T.w * (80 * H + 5 * 2 ^ 20) < 2 ^ 63) (hb : b = 2 ^ 63 - (Bud - tl))
    (hj : j < T.L) (hx : n % T.M = T.xs.getD j 0) (hlim : n < lim)
    (htail : digitProductSum n ≤ (∑ q ∈ Ico 1 Q, dp ((n / T.M) / q) * T.cap (q % T.M) (T.xs.getD j 0)) + tl) :
    ∀ (t : Tr) (lo stop i acc : ℕ), i ≤ 12 → stop - 1 ≤ H → lo ≤ n / T.M → n / T.M < stop →
      Inv T lo (stop - 1) H Q i acc → chk T b lim Bud t lo stop i acc = true → digitProductSum n < Bud := by
  have fin {lo stop acc : ℕ} (h1 : lo ≤ n / T.M) (h2 : n / T.M < stop) (hI : Inv T lo (stop - 1) H Q 0 acc)
      (hf : (flags T.L b acc).testBit (64 * j + 63) = false) : digitProductSum n < Bud := by
    obtain ⟨f, e, hs, hl⟩ := inv_small V S hI hQ hroom
    rw [e] at hf
    have a := flags_bit f hs (by omega) hj hf
    have c := hl (n / T.M) h1 (by omega) j hj
    omega
  intro t
  induction t with
  | leaf =>
    intro lo stop i acc _ _ h1 h2 hI h
    change band (Nat.beq i 0) (Nat.beq (flags T.L b acc) 0) = true at h
    rw [band_eq, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    rw [h.1] at hI
    exact fin h1 h2 hI (by rw [h.2]; simp)
  | exc e =>
    intro lo stop i acc _ _ h1 h2 hI h
    change band (Nat.beq i 0) (band (Nat.beq stop (Nat.succ lo))
      (band (Nat.beq (flags T.L b acc) (maskE e)) (excs T lim Bud lo e))) = true at h
    simp only [band_eq, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨a1, a2, a3, a4⟩ := h
    rw [a1] at hI
    cases c : (flags T.L b acc).testBit (64 * j + 63)
    · exact fin h1 h2 hI c
    · rw [a3] at c
      obtain ⟨x, hxe, hxj⟩ := maskE_bit e c
      have hz : n / T.M = lo := by omega
      have hn : lo * T.M + T.xs.getD x 0 = n := by
        rw [hxj, ← hx, ← hz, Nat.mul_comm]; exact Nat.div_add_mod n T.M
      have := excs_sound e a4 x hxe (by rw [hn]; exact hlim)
      rwa [hn] at this
  | run m gs t ih =>
    intro lo stop i acc hi hH h1 h2 hI h
    change fB (stop - 1) (fun hi => runL T lo hi (chk T b lim Bud t lo stop) m i gs acc) = true at h
    rw [fB_eq] at h
    obtain ⟨i', acc', a, c, d⟩ := runL_sound V S (by omega) hH m i gs acc hi hI h
    exact ih lo stop i' acc' a hH h1 h2 c d
  | cut w l r ihl ihr =>
    intro lo stop i acc hi hH h1 h2 hI h
    change fB (lo + w) (fun mid => band (Nat.blt lo mid) (band (Nat.blt mid stop)
      (band (chk T b lim Bud l lo mid i acc) (chk T b lim Bud r mid stop i acc)))) = true at h
    rw [fB_eq] at h
    simp only [band_eq, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨a1, a2, a3, a4⟩ := h
    rcases Nat.lt_or_ge (n / T.M) (lo + w) with c | c
    · exact ihl lo (lo + w) i acc hi (by omega) h1 c (hI.mono le_rfl (by omega)) a3
    · exact ihr (lo + w) stop i acc hi hH c h2 (hI.mono (by omega) le_rfl) a4

noncomputable def itemOk (T : KnotTier) (K lo stop k : ℕ) (t : Tr) : Bool :=
  band (Nat.blt 0 lo) (band (Nat.blt lo stop) (band (Nat.ble k 12) (fB (P T k) fun Q => band (Nat.blt 0 Q)
    (band (Nat.ble (Nat.mul (Nat.pow 10 (Nat.sub T.w 1)) Q) (Nat.mul lo T.M)) (band (Nat.ble Q 1048576)
      (band (Nat.blt (Nat.mul (Nat.pow 9 T.w) (Nat.add (Nat.mul 80 (Nat.sub stop 1)) 5242880)) 9223372036854775808)
        (fB (spacedTail (Nat.mul lo T.M) (Nat.sub (Nat.mul stop T.M) 1) Q) fun tl => fB (Nat.mul 94 (Nat.pow 9 (Nat.sub K 2)))
          fun Bud => fB (Nat.sub 9223372036854775808 (Nat.sub Bud tl)) fun b => fB (Nat.sub (Nat.pow 10 K) 4) fun lim =>
            chk T b lim Bud t lo stop k 0)))))))
/-- every n below 10^K-4 with n / M in [lo, stop) and last digits in the list of the tier is small enough -/
def Cov (T : KnotTier) (K lo stop : ℕ) : Prop := ∀ n : ℕ, lo ≤ n / T.M → n / T.M < stop → n < 10 ^ K - 4 →
  n % T.M ∈ T.xs → digitProductSum n < 94 * 9 ^ (K - 2)
theorem Cov.join {T : KnotTier} {K a b c : ℕ} (u : Cov T K a b) (v : Cov T K b c) : Cov T K a c := by
  intro n hl hr hlt hmem
  rcases lt_or_ge (n / T.M) b with h | h
  · exact u n hl h hlt hmem
  · exact v n h hr hlt hmem
theorem itemOk_sound {T : KnotTier} (V : ValidTier T) (S : Bnds T) {K lo stop k : ℕ} {t : Tr}
    (h : itemOk T K lo stop k t = true) : Cov T K lo stop := by
  unfold itemOk at h
  simp only [fB_eq, band_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  intro n hln hns hlt hmem
  obtain ⟨j, hj, hxj⟩ := mem_xs_idx V hmem
  have hM : 0 < T.M := by unfold KnotTier.M; positivity
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with e | e
    · subst e; simp at hln; omega
    · exact e
  refine chk_sound V S (H := stop - 1) (Q := P T k) (by norm_num; exact h6) (by norm_num; exact h7) rfl hj hxj hlt
    (window_bound V hn hj hxj hln hns h4 h5) t lo stop k 0 h3 le_rfl hln hns ?_ (by norm_num; exact h8)
  refine ⟨le_rfl, fun _ => 0, ?_, ?_, ?_⟩
  · simp only [packDigits_sum, zero_mul, sum_const_zero]
  · intro z _ _ j _; rw [Ico_self, sum_empty]
  · intro j _; exact Nat.zero_le _
/-- items (width, number of segments, tree) from lo to stop -/
noncomputable def items (T : KnotTier) (K : ℕ) (xs : List (ℕ × ℕ × Tr)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) Nat.beq
    (fun x _ ih lo stop => fB (Nat.add lo x.1) fun mid => band (itemOk T K lo mid x.2.1 x.2.2) (ih mid stop)) xs
theorem items_sound {T : KnotTier} (V : ValidTier T) (S : Bnds T) {K : ℕ} : ∀ (xs : List (ℕ × ℕ × Tr)) (lo stop : ℕ),
    items T K xs lo stop = true → Cov T K lo stop
  | [], lo, stop, h => by
    have : lo = stop := Nat.eq_of_beq_eq_true h
    intro n a b; omega
  | x :: xs, lo, stop, h => by
    change fB (lo + x.1) (fun mid => band (itemOk T K lo mid x.2.1 x.2.2) (items T K xs mid stop)) = true at h
    rw [fB_eq, band_eq, Bool.and_eq_true] at h
    exact (itemOk_sound V S h.1).join (items_sound V S xs _ _ h.2)
def inv1000(v:ℕ):ℕ:=match v/32 with
|0=>(match v%32 with|1=>1|3=>667|7=>143|9=>889|11=>91|13=>77|17=>353|19=>579|21=>381|23=>87|27=>963|29=>69|31=>871|_=>0)
|1=>(match v%32 with|1=>697|5=>973|7=>359|9=>561|11=>907|15=>383|17=>449|19=>451|21=>717|25=>193|27=>339|29=>541|31=>127|_=>0)
|2=>(match v%32 with|3=>403|5=>29|7=>831|9=>137|13=>13|15=>519|17=>321|19=>747|23=>23|25=>809|27=>11|29=>957|_=>0)
|3=>(match v%32 with|1=>433|3=>899|5=>901|7=>767|11=>243|13=>789|15=>991|17=>177|21=>453|23=>479|25=>281|27=>187|31=>63|_=>0)
|4=>(match v%32 with|1=>969|3=>771|5=>797|9=>73|11=>259|13=>461|15=>7|19=>483|21=>349|23=>351|25=>817|29=>293|31=>239|_=>0)
|5=>(match v%32 with|1=>441|3=>227|7=>503|9=>929|11=>731|13=>237|17=>113|19=>419|21=>221|23=>847|27=>123|29=>709|31=>911|_=>0)
|6=>(match v%32 with|1=>57|5=>533|7=>799|9=>801|11=>867|15=>343|17=>689|19=>891|21=>277|25=>553|27=>379|29=>181|31=>287|_=>0)
|7=>(match v%32 with|3=>163|5=>869|7=>671|9=>897|13=>173|15=>159|17=>361|19=>107|23=>583|25=>249|27=>251|29=>917|_=>0)
|8=>(match v%32 with|1=>393|3=>139|5=>341|7=>327|11=>603|13=>829|15=>631|17=>337|21=>213|23=>319|25=>121|27=>947|31=>223|_=>0)
|9=>(match v%32 with|1=>609|3=>811|5=>157|9=>633|11=>699|13=>701|15=>967|19=>443|21=>589|23=>791|25=>377|29=>653|31=>279|_=>0)
|10=>(match v%32 with|1=>81|3=>387|7=>263|9=>769|11=>571|13=>997|17=>273|19=>59|21=>261|23=>207|27=>683|29=>149|31=>151|_=>0)
|11=>(match v%32 with|1=>17|5=>493|7=>39|9=>241|11=>427|15=>703|17=>729|19=>531|21=>437|25=>313|27=>219|29=>21|31=>47|_=>0)
|12=>(match v%32 with|3=>323|5=>509|7=>711|9=>257|13=>733|15=>599|17=>601|19=>67|23=>543|25=>489|27=>691|29=>477|_=>0)
|13=>(match v%32 with|1=>753|3=>179|5=>981|7=>487|11=>363|13=>669|15=>471|17=>97|21=>373|23=>959|25=>161|27=>307|31=>783|_=>0)
|14=>(match v%32 with|1=>49|3=>51|5=>117|9=>593|11=>939|13=>141|15=>527|19=>803|21=>629|23=>431|25=>537|29=>413|31=>119|_=>0)
|15=>(match v%32 with|1=>921|3=>147|7=>423|9=>409|11=>611|13=>357|17=>833|19=>499|21=>501|23=>167|27=>643|29=>389|31=>591|_=>0)
|16=>(match v%32 with|1=>577|5=>853|7=>79|9=>881|11=>587|15=>463|17=>569|19=>371|21=>197|25=>473|27=>859|29=>61|31=>407|_=>0)
|17=>(match v%32 with|3=>883|5=>949|7=>951|9=>217|13=>693|15=>839|17=>41|19=>627|23=>903|25=>529|27=>331|29=>637|_=>0)
|18=>(match v%32 with|1=>513|3=>19|5=>821|7=>247|11=>523|13=>309|15=>511|17=>457|21=>933|23=>399|25=>401|27=>267|31=>743|_=>0)
|19=>(match v%32 with|1=>289|3=>491|5=>677|9=>953|11=>979|13=>781|15=>687|19=>563|21=>469|23=>271|25=>297|29=>573|31=>759|_=>0)
|20=>(match v%32 with|1=>961|3=>507|7=>983|9=>849|11=>851|13=>317|17=>793|19=>739|21=>941|23=>727|27=>3|29=>429|31=>231|_=>0)
|21=>(match v%32 with|1=>737|5=>613|7=>919|9=>721|11=>347|15=>623|17=>209|19=>411|21=>557|25=>33|27=>299|29=>301|31=>367|_=>0)
|22=>(match v%32 with|3=>843|5=>189|7=>391|9=>777|13=>53|15=>879|17=>681|19=>787|23=>663|25=>369|27=>171|29=>397|_=>0)
|23=>(match v%32 with|1=>673|3=>659|5=>861|7=>607|11=>83|13=>749|15=>751|17=>417|21=>893|23=>639|25=>841|27=>827|31=>103|_=>0)
|24=>(match v%32 with|1=>329|3=>131|5=>837|9=>713|11=>819|13=>621|15=>447|19=>723|21=>109|23=>311|25=>657|29=>133|31=>199|_=>0)
|25=>(match v%32 with|1=>201|3=>467|7=>943|9=>89|11=>291|13=>877|17=>153|19=>779|21=>581|23=>887|27=>763|29=>269|31=>71|_=>0)
|26=>(match v%32 with|1=>497|5=>773|7=>559|9=>761|11=>707|15=>183|17=>649|19=>651|21=>517|25=>993|27=>539|29=>741|31=>927|_=>0)
|27=>(match v%32 with|3=>203|5=>229|7=>31|9=>937|13=>813|15=>719|17=>521|19=>547|23=>823|25=>9|27=>211|29=>757|_=>0)
|28=>(match v%32 with|1=>233|3=>99|5=>101|7=>567|11=>43|13=>989|15=>191|17=>977|21=>253|23=>679|25=>481|27=>987|31=>863|_=>0)
|29=>(match v%32 with|1=>169|3=>971|5=>597|9=>873|11=>459|13=>661|15=>807|19=>283|21=>549|23=>551|25=>617|29=>93|31=>439|_=>0)
|30=>(match v%32 with|1=>641|3=>27|7=>303|9=>129|11=>931|13=>37|17=>913|19=>619|21=>421|23=>647|27=>923|29=>909|31=>111|_=>0)
|31=>(match v%32 with|1=>857|5=>333|7=>999|_=>0)
|_=>0
def inv125(v:ℕ):ℕ:=match v/16 with
|0=>(match v%16 with|1=>1|2=>63|3=>42|4=>94|6=>21|7=>18|8=>47|9=>14|11=>91|12=>73|13=>77|14=>9|_=>0)
|1=>(match v%16 with|0=>86|1=>103|2=>7|3=>79|5=>6|6=>108|7=>87|8=>99|10=>101|11=>88|12=>67|13=>69|15=>121|_=>0)
|2=>(match v%16 with|0=>43|1=>72|2=>114|4=>66|5=>98|6=>102|7=>109|9=>61|10=>3|11=>32|12=>54|14=>106|15=>8|_=>0)
|3=>(match v%16 with|0=>112|1=>74|3=>76|4=>113|5=>92|6=>44|8=>96|9=>68|10=>97|11=>89|13=>41|14=>123|15=>2|_=>0)
|4=>(match v%16 with|0=>84|2=>36|3=>28|4=>57|5=>29|7=>81|8=>33|9=>12|10=>49|12=>51|13=>13|14=>117|15=>19|_=>0)
|5=>(match v%16 with|1=>71|2=>93|3=>122|4=>64|6=>16|7=>23|8=>27|9=>59|11=>11|12=>53|13=>82|14=>4|_=>0)
|6=>(match v%16 with|0=>56|1=>58|2=>37|3=>24|5=>26|6=>38|7=>17|8=>119|10=>46|11=>118|12=>22|13=>39|15=>116|_=>0)
|7=>(match v%16 with|0=>48|1=>52|2=>34|4=>111|5=>78|6=>107|7=>104|9=>31|10=>83|11=>62|12=>124|_=>0)
|_=>0
/-- lanes of W bits to lanes of 64 bits, halving the blocks: 2^k lanes per block -/
noncomputable def lom (W k : ℕ) : ℕ := Nat.mul (Nat.sub (Nat.pow 2 (Nat.mul W (Nat.pow 2 k))) 1)
  (Nat.div (Nat.sub (Nat.pow 2 16384) 1) (Nat.sub (Nat.pow 2 (Nat.mul 128 (Nat.pow 2 k))) 1))
noncomputable def spread (W n x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun k ih x => fN (Nat.land x (lom W k)) fun l =>
      fN (Nat.add l (Nat.mul (Nat.sub x l) (Nat.pow 2 (Nat.mul (Nat.sub 64 W) (Nat.pow 2 k))))) ih) n x

def xs_T3b : List ℕ := [792,568,956,936,778,958,784,376,856,488,496,592,598,952,994,588,868,736,876,948,928,698,756,584,848,752,656,536,864,944,878,986,648,396,392,368,552,758,728,676,748,456,296,556,872,974,192,176,388,664,578,668,336,794,288,744,528,384,912,352]
def knot_T3b (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0xfa3d4f03ace6384dc35cd2334c830cbe2e4b42bcaa294a026c962448c21c821f4781cc6e1a46417c5a1545012c461043c0dc320b42808c1e064168501183c0dc320b42809824088200781c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 (Nat.mul 10 i)) 1024
def ceilKnot_T3b (r : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0x5757575757575757575757575757575757575756565656565656565656565656565656565656565555555555555555555555555555555555555555545454545454545454545454545454545454545453535353535353535353535353535353535353535252525252525252525252525252525252525252515151515151515151515151515151515151515150505050505050505050505050505050505050504f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a49494949494949494949494949494949494949494848484848484848484848484848484848484848474747474747474747474747474747474747474746464646464646464646464646464646464646464545454545454545454545454545454545454545444444444444444444444444444444444444444443434343434343434343434343434343434343434242424242424242424242424242424242424242414141414141414141414141414141414141414140404040404040404040404040404040404040403f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a39393939393939393939393939393939393939393838383838383838383838383838383838383838373737373737373737373737373737373737373736363636363636363636363636363636363636363535353535353535353535353535353535353535343434343434343434343434343434343434343433333333333333333333333333333333333333333232323232323232323232323232323232323232313131313131313131313131313131313131313130303030303030303030303030303030303030302f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2a2a2a2a2a2a2a2a2a2a29292929292929292929282828282828282828282727272727272727272726262626262525252525242424242423232323232222212120201f1f1e1e1d1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 (Nat.mul 8 r)) 256
def packed_T3b : ℕ := 0x8036a00da8036a00da8036a00da4731200da5e6511cc48036979948036a00da4731200da5e65200da8036979945e65200da4731200da8036a00da5e65200da473111cc48036a00da8036a00da8036a00da8036979944731200da5e65179948036979945e6511cc4803691cc48036a00da8036a00da8036a00da473111cc48036979948036a00da7dc81f7fe7e555f8037e2a9f60446541f4b75d36117657e03976cf7da79f74c465f1f6e05d041f8187d4a977055cd9df76a46bc9f9ac7d801f8e85c2e9f596468b9185a7e3e5f8087d92df9077eb41f6067dcb9710e46125f9015d9d172f87dfa5735e5d4e518a27e211165e7ead9f8e47df49f9ab7e439f8e5469f918277d619742e7d9d5f7fc7a7ddecd47c3fdedef7b971eb6c44dfde9755b7c111f97b5a1701d7b3a5ed7e45389eb755b379edb87aeb16d435afa1ec764529decc57af79ecd2598cdecb04564d130a7baf5ed1a7b181ef237bac9eb827baa56872451bdeffd5b67d69bb7af096bcc5b191137e7b6d90fcf7c679ed837bdc1ef077c695f1ee4518911a57a8316b7c7beadee9078455e38a792cde19f79445defd43025e2575a5d50c3278aa569bd78549e414438c1e35759e65e29f78bbd67b759049e1164404de39d78345e37257f69e1e94406d0ec6790f5e66c78d79e3e7792e1df1279635613743ef9e3675a681621e78de965fc588390eb079491079d7a351e32478f25e39f79c61e73e442310bca77eb964b279535e51c75b9dd955768cdd76776b15d5b941aa5d7a55868d0808762f161be75059d89542639d83057b8dd7a1769f15e0657575d7b442ea5d97875f55d914562cdd82542695091176b49da3b76199d6e276ac1d4267684d594542d89dabd57e1558f0765515da0566490a977653d02f077651d8a3766b5d9f177801dd4a42cfd063674c215c4e77565d8737344dd13573409ca9074245caa7405fdcf8656bb102877367159c371841cc0f409bdd1b056329cb3e74af9555756129ccf240d05cf527307dcd4053e4dcdc54114d01a773ff1ceec73ef9cb3074159c7d5735c5532d40e35d02b5618151ee73e99572b5433504d173974ff6674889cf8673349cf8774b99d1a5410c50084722cd541174455cdb3709b9c691716d1c3b67133dc3093f555c527545f4fcb370771543a6f4c1c3303f95dc4d854321c07e720b150b054aadc6d83fe11c34c70a0dc328522a5c1f33ffb0fc16718c1c6e971481bf7e712c5bd27719ad4b4d3f71dc833546c9490c715a54f0f52d2cfff97140cfb3772185c6d071209c3a5726a5c8f840848fc306fa1d4b8b71915c5896e781bdb96f2bdb9276e725b7103daedb9d652ab0f7f56de914e346d619b9ae3e00dba6a51e11b8566f19149be52acdb9753e2c1b93e6de55b93e50255b9633e360f6706f6bdbbad6e625b6866ef2db4a76f27944fb3ddcdbc2f5288541ad6ecfd4a0d51848fb156ecf4f81d6fdddbc0a6e111b9047025dbf263ec10f6ca6cb5d45976ededbb476b561b0d06c325afa76bea1ac843bf9db07350970f33d6bce144bc6a719adee3cb9dac084fef9adb96c5cd405b515c1b03b3c2a9aeeb6c01daf724e219b0593cee0ef8b6cf11b0436bf41ad426c195ac3d6bf093e273c0e5b42b509e5397f6c8bd411e4e7c4f45f6c628f4eb6d2d9af916bde9aeb16da4db5503d0d0f4566acb93e526c6a5af8c68891a6b669895a2c369329a16a3a895a5c74edf8edbc68e29400367e65a50c3b581a3544e4ada13b69bd538f44edb9a33d3a5a9a64f692f9a7704d11da4013bfc8ea596a711a56469719a3846a04da02569869379b3a759aa7e4ede532fd69bc53b6c4d0eceed16a220f2056ad69a5636921da5136a8e1a9023b120efd767f29351b69e19a882656ad9de966305986766bb19790389f19afb4c8d0e99a66d553414645cd984939ad19b194c7359885673452d664d045967d3799198da665e9965a4a8d19d3f39e7ce46867e999a7966f9999116768d978b661d92db3393099fce4c0b12dc7676b5337e4a2d8e7db66e08ece7679ad9a0166cdd9cef6736d9c0939114eae9659e12f4d67d819a7463ce594bf641f18d8864a198c2b37b818f634a638e11e647852ec462925905d387f590ab4a5ad8fc564e352a204b4498fce36af19210637818ee848ff191c838ae4deb264e4d900f642c5903f64fdd8a686427925c93831597004b105267c648392bf2492e4e52164ff8e5ab6541d90d7646f9918864875935e38554e4ba6370528b764c6592f26138588ee6214185b46209183e93663184a648580dcb4614e5259760b25845936fbd84a0485f58511622d521b048d05881e3555d8584618e184d446ca1860837b04d96f621758603618cd853361c998200625d11d843734d8c5e48a391dbd6171d2176479a4df3061f74dfa462a05895061e398706625a98c2336ff0e07a610e51eb8622ed876e5eee57fd8605497a685f3d579fc350297cb046afcd5ec5f2391e525ea657b1535eed7b5046ef57aa95f8b11ccd46b817bce3458d7cb65eead7c6c44f917af03638cd50b5f9317ea85f31d7ca45f73177835fc09169635fd97ff047331177a5f68519e445e88da265f624d836608657ead5ef917bee5fa25801d35cd8da2f5e2f517875f8cd7e845bb1973da5d65170fe5cc0d6f6c336ad709444a7ccf7c5c5d918405bcf56e2d343c56fd9450bd72095c6c913a444b8571143359d70495cd25707343319721c3477ccd9c5ce99733b5c39d73bd5cde96f2b5cd390e8c34f99757644e610d9d5cac511ee43c7cd4b45d4bcd34e5de09736a5cce171ea5d6b5774d34b14d4fd5ba0510b95d6b573dd595316bd05a455644a5a37d614631c15679343b88c7c9595790fc6586ad632b329ad6949436fd671a5a0c90cc24312965ad31e25674f598cd665540c59695533204c8745a8d1699c59e01697d59fd163e7599f507e633a9969bd4320d06025a4450bb740bf0cd225ad7ccce65ae81693759d3d676c5a2e56b8d332c4d0d95932d08985a72d67595725d5f5957d615cb85794d5a2830af55f3a41e78c1fd56e1108ea55e915af031b755d3e418855cba57e1106ee416355c3d311895c765767d5c373ee295e9b324c0c174581015f7e571295d9d578c15a0b57ca5001f31c69629341980ff7257dc902c93eebcc7a558390c84558d915f1f5799d5f1c583a562e7325c0c9c755ea8ffc7584bd5d3f54c6556fb559f9500d550814e862fadd52d54022cba955415103575384551d03074554783fb05514255cc4fd4d3f8055286301a1543e54c2553bd3cea952d1307c8bd205537153c254445515d556914d3455608f9e530499560d3f9b8f7b7556acfd443d94cc23555660c42356211551954c8154585612d596d310b8c5ae52df0f76155cad542751bd94ac452ea1471551eb1474a2e0054a293da04b72551838f95c5104d46412ea0d48323e0ad436853408f5e53db994a422eee547a8524c5471b3b20d48732f228b7fb52ee54b2452529463352925431c53060f3ba2ddc94d833d4a4efa0533a4f5e33bcb0bc5b52a48be365344d4a5e521094b3f5396d4eb32efd8c1ee51034ef305340d4b314fbd941d8508b93cf24ee013dbd2cc4540213c804b30a4eec4f4be4e6853f3d2d6413cb23bfbd3a5750948ef503c1893e572cb553c784f4b53d4139cd13d142de58b3035068540884fab93ad14fb0d36c74ff40ebbc2c4e141743bcdce8f55075cf04b3a644b6c34fc90bb06514ed3f924f3a1403950341426d2d898bc504e37ce86550b3d41d74c61137e24cd5531e84c4bd32012a3a1341339cb4abf84ca48e7b44ae7930762be59335f3954530034d970e4e93acb532d32ae3d30ee4ce1d2ebe3717d359e2bb38af274ed3534314d12933d24ce0931a74c8e0e4d42ae7937a639354e2094e3d4e89f37694afcd4d27cb2ce4e2bd34724cf9937744ca9934092b24cb42c4bd14e1eb4dd4532d84a4f12c124aaa92a1a49bf928922900928bb37f64a5fa4a8b8e2c248c71291e2a4092909371cd292f4b6f4e09c38add28462a3d52a564a1dd27ea35c5929db2a720a95b4c64d28bb4aa912aba4b27125e14a43cddae299d92edd386d0dc944b568e0d536534ad454b41caa6c4c06d2a784a7f12d8e4a8792cdd2a614acd4497a0d8c74b4f52a6e4769520804867d20b2474a11fea277e91e4c35cb49f2c47bd0dc7e46e991f4e28ba11df3355dd1e9a48924d5d2363c51d682897d1f6f47e751d9e33e81203729530a2ae49a651eb547f011fe44814d1b03489ccd3e528ff126a335b9cd32748c64d897346b8a7db48a54a2bd499351f8c480b92392485fd23e72959ca5fe46b9cd28f48e5d20ce453ad1820463c51412451e913ca26a0113a833f3898f345f80d33c4419917ca27aa115793384114fc45988d0a8347591122277cd15bb44a7514303224d160e282389e2a46d6114d245dc1146745e150f9545ee4cd5327bcd1a35344b8ccc246254d1d732bdca05b464c49b234705d1392454ad1aa545b6d1aff281bc9df944d34ce8f46a75165c42a210be9432550a54429950a50257c9092e31ec093fd430e0cacb422110aeb262910a703161109e743048c7ee31c6d0a2e261390cc442ce508d130a810bc826878985d43c110a7e430b90aa842f1d06ed43a1cc50926a8d10a731d44c3624354cc84e316d49a6c435c89312440850a0842f250eac433750f9d26ad0984342644c65543e6d0ac44048902e74067d0133401e5009623e70ffeb2ff588e8c403bcbfc03fdd9004b23a6100562faf5006740430bf2d2f9bcff03240d901a43fbccfecf2ea40ffb824790909f40a3100f0409ed0004406a4fd9c40bf8bd3f250b9025f2f6a4bc5540bf8bea92faa491f4408708ecc40c44ffff3f6dd021c40175025f24a8891253fd24bd1540acd00b43d448f6e63e5d0f99d3ddccf6d822990f4a22e194888c3deb0ba393d79cf5da23440f4c82e474f7573d378b98a2db04f657235e0f8573d824f5872c708f65223a588a923e620f8863dd98f78e3e3d0f4563e2bcb43823390fb272e3a0b4983e3f8b6512def08d2b3dbb888f13ed58f8bd3d924f9bc3e414fa6f23f288c9b3cff0b7413e9fcf6c13ab30ec963bf40ec753b4f0eb0b214a0e8fa2ce90830c3b4c8b5cd3b118ed2622044ec2e2c9acedfd3aad4b1592c064ea2f21b08ee713a824ea312a394ebef21f1084983b948ec903b074eda13bcc8e94f3ba10ad08219f8ef872c59cab733b2c4b1022c55c87c53ba6885f73cc70ed293b14cee123c998f2f6224a886503a4acaf433c84ceeab3828ce1d438a68e30138ff0e0711f39ce1e62b2907fa438a38ad57382b8e231206ece2402aed8e2e538750aa6629f40e0f72002ce2ea3823cdf5f289a8e335208147d3c38e90e53838c50e26238b78dfc3397e0a4a21fc78e5692ab94a382392c0a913294e482ef38d6480f63a164e26a38be4e26e39eb8e74420ddc831037a7ca7f73a2b4e34335bfcd97635bb8d654367f0d5241db54d6ac29c487a153607ca6e034850d9e11f00cd8f428e24d72e36640a40328cacd4621e82cd9683551cd76d270a4d79e1f3c4787e36968d95435f20d67e36788d22d368209d081dd2cd9c3289a49b2336a98a36d27b387df73636c7dfe37cfcd7d735c90d8d037970dc961ed8c7dd9347e4a0eb37978d91f32cf0cf793228cca3834334cc721bfe4ce482798073e73331c9b4030c0ccb551db64d1e026da4cb46345dc98932777ccb5a1be30cd7132d7cc9c024a2ccf561d81c727a33feccee333920cbdc3359cc8df32fd495561c754cfc92632893ee341e09ac324b7c7634331b478a6340f0cea733420cf2934910d0821c7e077f73200c985d34fa0cb8730f18c62b305dcc28d31498c30a1b534c52925d186d5b302e497242ea1cc3bf1c47cc5ea24f1cc0aa32108959c262ecc4921b008c3eb2fd9cc13222f78c1e41c7446cac31c3cc65330f50c175311bcbb38315008ec21b45cc62e253f08c8f31a28950923eb4719a31354725232190c621308d4c43f32028c71a1be2872552f5d08f7131c44c4e72e19cbb1e2e7f8b9f32ebd8b8d019968bacc23cd067f32dac48fd72c8e8b98f1a75cb89f226dcb8552f5a08d3223f5cba00196dcb7b12d8b4b67c20f5cb9e41b38066ed2ff04b9fb2ddb4b92d2e6dcb3de2ecec87f31a604bce222fe484e52f3888e192222c6b3b2e2b06cde2f4a0bbef2e20cba152fa78be4e1a2206b232c80c87ec2f6d4b9bb2b824af3c2b980ada32bf60acf3180b8b086224cc60822b814883029d7cb05119064ad6d20920ae322cb908695228a8ae1e1802caf832b668ae7e1f15cadc11a0f862c12d678ae122b914af862c32caa452bf0482c619450b29a21b407d692d09087311fd2c64472c04067202d0c0b0972bb58af982d1b8b532194f865a12a98c80b52c560af65288fca37b29038a41d2907ca39f16e44a5561fbd85ac22868080cb2782ca5ab17caca25a1eb90a2ab2a0bc7cf61f830a30c17064a50728d30a31e1dd24a443186e05d6a2aa14a3422949ca4e029f3ca0e9297ec7b9a186c0aac01f77c75c12a2187fc61e0d85f2f2992c60d72a1fca71d29578a5152a3d0a9dc18050620527d6c76d32a5e8a58e25e149c2925df099032640c96d1151049b7c1e08857202651c773a242b49c2115b909baa1d1d498dd2756c746d1dd0895a21507c99a12582895641b8749b8e16b9057e427c5c985826c00991a27b249625264c0731a169bc9ecb1d540711827e747a1f1bfb459eb270345cc9278cc9bf9266349beb270309d2d167b05d4225998720027b789a4623af88fd623f2c8f7f23d748e1f13f6c8f641b39c5038241186f702288091d714f5090b71ad44902324bcc6e151bd988fc2143b89055232888cb619d7c92141589c51b724adc8e1923ff48f3624fa88aaf245646b991522496a91bae068dd2502c704b1a63455fe246c8568b24d4891f7244649065246b494541586856ea235e46b052518091fb217a885d821c4084a520fb0832612cac844c19d4c4c41210a868c5208cc879b139f88777191ec853b21ba8671d19ad085251301086d320de8842e17b8c8521141844b9d2206084912159c84092253080dd2250c641d1382c8a0519900611421b9867e519588514c2205052c5226908a9d21730860a224d08bd513f5052a520d5862e321ce0876d1eb487b5f1fd007c311e22c7a2e11ad07ba1179ec48f51f0d05f7c1e7647cb4128907bdb1773c79981f1685f00177887b49111607c4c1ea907a2815ec47bf912d5044a81f5a87d2b1ef7c7aae1f5ec78551f6dc5c47119fc7f93178d459c11fa4c5e28173944c1c1ed384d98201987fad1ef407b821fb587fd5126684ee11e2a85b281f8487c771bc48714b1cad8704c1bcc46e160fdb06ef9160ec414d1c5dc5ac91ba4872fa10e4c72d915f486fc31c3b0580715b046e910fcd0707c1bf2070541473471a1117903df41ce6871bc1bf3c72761cf7c6d5c1c4bc54531007c7217160e451e81ce9c590a15b9446021cd904a881e1b073781c60c722a1d33075cf10a7848b31bc78543f1cd4c742718e6c674719a24645419a1062a60db4c65851486439291977c4eef185d464d10f7e46aee1434865351a17c4f8a13c7c64810dcd4651c18fc063c8119546b2f0f69039f61aa646878197cc68641995c651c18c784bf50ef1c6805139b44aa11a74450ca11ce03d041a1f441e91aa14696819f2468f5199ac68780e850436f194c04ad31a49c64fe173645df1174845be61729459db0cad45d5012fdc33a416c4c4b0415dbc5dc50e2205fc4124885ac317ff04b64122b05a580d3ac5c86164105b1a0ffc85eb60e920339a183985e3c16da85d5d17cfc5a1716ddc44090d4bc5f7312ca0442317e0c4a1e1083038421836c3b3718c145fa4174a8613017d3460a30db783b4b1630042c9179585cf414204545e1556850c814b144fe50b91c51a210aa42bce1419c430d13620532b0c890542710178502615c404064102bc53640c750524b140f051da0dd5453820cde82fff1582852581429451db151804dbd14be83c920c8fc5597104683b3f1558442380ea2c329214e58338015d04550f14e2856ec15a5457ca0c72c3633136ec3a4715768524411ddc4ac212a58469411d60463509cac49360eb3425ff11c103b3a10d7448ab0ae984b150e7d44353132083b6f0e98c487c0bb9047f7113d4471e0c31446fa0b7982d931313049a012084468b12d0840fe1298836360ad9c4a910ea4833b51329c3cea0d4f82d24129402a08136c44b4e11e084c97133284e2a0b4642fd81199433351268c4b7a0fb9c4012108983e9a0ecec3d750895c3efe0cc9821690eecc33f60e6bc3fb2098f83c330c78c3a7a103fc32cb0caa83fbe0a4ac3c1e0ed7c3b4f0a7bc3e6c09e902745106843dff0f2a43b670f9e0375c0fcb02d6209f0c403d0cb602a82107b4343c0b5a427f80f894237f1092841030f7084150102e8424a0a8182a0a0ed6c2c3d1015c3f540cc5437dc0d3dc31730c4cc2ec906c1c333e0aa701a320c5502ab80b4f4329808148337f0a14830f90cf4c2b5b0b244338f091e432840bf4c3031085cc33c7086d022990e99c322c0ca54337f0d0f030750ca30271a0804035d80abf8239c0e1f02e8808d5c22460d4ec1c430e0b8355f0c7f437ae0cee835350896022430ca98275e0c88433240bd642fb20c4742e0d0afdc2b0b063c42e9609a2417d80b4dc28860a9842e4007ce02c5c095242d050bdb427650a9302f5f08c342f720b36c2c9207bac2e8b07ab020cd0d17c2c350b53c2ef30c1102ab50b75c247e06ff0326e09f3821d70cce02926081a421080c5841a190cddc2eed0ba5c33380c60031c6081481df70b9a023ef0b9cc2d910a2d428df0b1242a6b097a42741058f4281e0834c158c0a4d4237b0944429dd0719027f607d0829ad0a90423fe08c902b1708818296b09c8c27cd06a7c29f3070141c920bd1c26f90a5202a030aaa0267b0a5dc1fd5065a02dc6095541db30b2c42496072001e770b02016560b8dc2b3b0a98c2c5e0ad3c2dbc07c701b5d0a3d01e100ac34291608cbc23dd0a08823080845c2129050cc237a0795c1303088ec21a30855c25cd06b80241007440244f092b4204b07af822c10748825430882c24850656023fe05d741aea0a640211d0908824dd097302083096841d7705f50281f082601a8c09ae42290067601c3d0a278138c0a7d426ff08e0027c40979c27fd07650177c08cb81bfe09584260007bc41f0108b381e0b06d541cc7043dc1e3106a50100307a0c1f6e0773c20c10599c1e24064901f17079941a93068081d5a06db8202f072bc1f61051b81fc5057b4154a08e301cbf076501e2c086401acd085cc16c30507022f806ea815bb086c41e5a05ba0191109088108e094ec207d07940219f08828234706d3014460758c18400813c20660730c1cd307ce81bbf05e60192103fac1c05066b00f33073241cd0066641fe20569c1c00061101df1071d41a05064281ab806a701e25068341b9004f181d1905448148b07ec419bb06d901c2e07e301843075ec163304f00214006aa014c7081b41d460541816d0086381050087f01ed107080206507cb81f3b066fc13da06cd417b00755c1d64062dc1bd7072a81a230581014f903d4c190905a980db306f3c185405a641c94052bc190405a4c1b350659c16c305630184805b8c19db0598418b8044c81baf0492c11620764c178d0654018a0072a0172706b1414c6040801f8205a64133b076741a4f04a4814d2077f80ce707aa81b31063481d9706dc81c4b05ba011ba0644416f006e2419ac05900189d06de816e304f4813d103b3015b0054a00d03064dc16900533419f204b6c150c04fcc17fe058b4157b0559015280580816d30520416bb03ef818e30455c10800680414e905cf8167b069141287065d4126603db01c6e056d41323069c018cd045e81415069bc0cd8071b0178905eb019b2061281b67058f81052059f015c00686417e1050a81553063b8143f0493011e3035fc1372043c80c8305d94142104d3c17820487c13960432414a604d0c1269046e813c004d281473049ac143d035fc16e3043dc0e3505edc131b05460138105f0c1137058bc0fe6031b819ea04c7c0f8305d2814820393011ed060bc0b170641013bd05440178405b9019e704c140f220549812a50636c150b04e68152b05b78131d04130105d033bc12e003d880c6b059dc139d04b54165204228130604174140a04ce411d3043e812d004c8814430483c12ad034dc15b103bfc0e050511c129105290136f0584c0f390522c0f8602fec192c048d40f0305bd01326037e010af05b7c0aab05ed0136304f601774055d017bf04b040f0d052a012510609c13fb048c8144105818114503e680f35032cc1154037a00bff057ac129d045d415ce04228125c037e812ba042ac10e003f2410a804b9813e30413c12250343414610395c0dbd04f64117904c1011750513c0d8904e0c0e1502f9c16140464c0e6d0584812420358010a30588c0a0b05db811b3048c0138e04f00164b04ad40dc904c4811d20555c13750474812910538010d903da80f050326c1154037a00bdc0529c120d043f413ce04204125c036c8124a03e2c10cc03ea4100604578135303fd410a502fb413f1037f40c4304ed40f9304c10109504f7c0d3504ac40da9029b41596045cc0e55058481242033c0107f0574c097f054b811630483012ee04c0014fb046740d9104c48117e0544411b50408810bd049800f9e034a80d4c031ec0f92033680abc04e0411c503ee412bc03b040f9603650104c0386c107203e6c0e74044e81133034dc0fa502fb410b5037b40aff0422c0e3c042c80f2104b7c0bcd042e40d73029b413ad042840e0f04cc0105c03180103f0518c097f04fc0103d042481202047801363045240d4904150116c044a8111f03f20109f048000d9e034a80c4c02fbc0ede031680a5c04d4410a503d3412b003a140f8c03500101c037c41072038840e74044a810b50339c0f8d02edc10b5037b40a57041ec0dec03f080ea3048f40bcd040a40ccb02414132d042840c2904cc0105c031000f7b05144083f04f30103d0424811300442012a3044a40cb9040601070042e810ef03aa00f6f03cc00c3602e300a6202a7c0e6a0306809dc04384100b03afc11b003a140eb402dc00fac0357c1015033140d42044a80f9502ff40ee502b340fcf037b40a07037840bc8039680e1903cf40b0f037f40b5c023e41231041440b17048500f9402f240e8b047c40827048f00f9d03be810e004030111b044a40c5903c300e72040480fb7034b80f3303ac80bd602d500a3202a1c0d7a02f6809c4043240fab036fc1000038640e3602cc00fac0353c0ffd02a140d42041d80ec302e740e0d029b40fcf0371409f3037840bc8038a80da903c4c0adf0371c0b5c0237411a10402409d7043100e9402ea40e830432c0747048f00edd039a810b0040301079043140c51039f00e1203bc80e73033f00f27037480b5602bd008f2025e40cd802e88095b041440ed3032640f7002d000df002cc00dfc032e40e05029240cf203f980e7d029f40db3027140eaf0363c09f3035840b20036f80cd703ae40a1f0329c0b5c020d41131036040983040d00e4c02c640d090423c0729046f80dcf032a80fa203a480fb9040140bca038880e12035c80dd1033f00f27037480b5602bd008f2025e40cd802e88095b041440ed3032640f7002d000df002cc00dfc032e40e05029240cf203f980e7d029f40db3027140eaf0363c09f3035840b20036f80cd703ae40a1f0329c0b5c020d41131036040983040d00e4c02c640d090423c0729046f80dcf032a80fa203a480fb9040140bca038880e12035c80dd102e500d6703358095e029000732025e40a9802e88095b03a840ed3029880e5802d000cd802cc00c8202cfc0e05029240b7803f980c3d027380ceb027140d580363c09f30314c09d0030380bc903424092a02fcc0b5c020d40efa036040983036b00e4c02c640d090381c0729041f80b9802d680df2033f40e99040140bca030a80e12031680ce102d900d370335808bc027400732025e40a8c02e7008fb035440e01029700e5802a600c1802c180c3c02bac0e05028e40b4203c380c3d027380ceb026740cda0347c09630310c09a002fa80bc9033a4080402fcc0afa01f840e7c03364097f036b00e2e02bec0c290371c0729041f80b8e02b880dba033bc0e9903ef40aaa030480e04031080ce102d180b510316008940260007320249408cc029f006c40350c0d89029700dda029800b1c024380a8c0282c0dc9024840b12032180c19025780c5b025d40bba0323c081f02fa40990027a80ac9032fc076402eb408ba01a980e4403244083f02db00cea029bc0bc70365c072903f700a9e02b880c9a033bc0e4503954082202b480b7c02f080c8702d100b190316008640248006c20244408cc029f006b40308c0d09029700dd0029800b10021f80966026340b890222c0a8202a380c13025780c3d0209409ba02edc07f702d640970027780a27032d4076402eb408ba017380d5403144076d02d500cea029bc0bab03624066903ea80924029480c88032cc0e4502f34080202ab80b5802f080c4102d100b190316008640248006c20244408cc029f006b40308c0d09029700dd0029800b10021f80966026340b890222c0a8202a380c13025780c3d0209409ba02edc07f702d640970027780a27032d4076402eb408ba017380d5403144076d02d500cea029bc0bab03624066903ea80924029480c88032cc0e4502f34080202ab80b5802f080c4102d100b1903088085601fe8067c022f4087c02868066c02eac0ccd029700da0026200910020d80906026340b890222c0a78028380c13025780a8d01f9409a802a5c07d302a1c0934026b809e7032d406c202e6c0882017180d4e02f04076d02d100ca40291c0b6f036240659039680904028800c58032cc0da302db407d2028780b3002d480b51029b00a1902a88071201fe8065e021b0082c026b8065a02bac0b89028c80d200247009100201808c00248409d901fec096a027cc0b53022300a1d01f44094e0250007a202a1c0894025a0098d0303406200296c085a016700b680290406ed02c200c440249c0b27033e40651037e80886027a80bb60323c0b6302d5407c2027b00ae8027600b01028c00977029c006b201f5805ce02130082c026b8065a02ad40ab1028880bfa023f008e001e9807c001dc409d901e6c084a0259c0a6302230099f0184408de025000736029ec07f2025a0089d02e5405f00294406da014c00ac80278406cd02c200c44022bc0aa7033e40651032000886026e80b860307c0b1d02ce4077a027b00a28027600a2f020e008c801fa005c2019b8047e02130067c026b8065a021f80ab1022880a3a023f0079001e9806b2018b409d901e6c070a0259c09280193008870184406e60250007360266806780216807c50277004a0022f006da014c00a000278406cd026380c44022bc0aa702b08065102be007d2020280a6602cbc08e602ce4077a020180a28021c00837020e008c801fa005c2019b8047e02130067c026b8065a021f80ab1022880a3a023f0079001e9806b2018b409d901e6c070a0259c09280193008870184406e60250007360266806780216807c50277004a0022f006da014c00a000278406cd026380c44022bc0aa702b08065102be007d2020280a6602cbc08e602ce4077a020180a28021c0083701c6008c801b68057c014a804240206c06540256805ea01c100a790200809ca02390069001c680622018b4094901cec06d801fb40778018f00837017c406b60199c05df01ed005520206807c502230047c01fa80676014c009b0025c40685025780c080221c0a8402748055c029e006fa01de80a66028bc085002408072601ef809880219007d701c6008b8017a804c8012a803fa0200c05e40244805ea01bd0092901f4008ea01970068001c2805a4018ac083b01cec06d801e040778018180817016a405060190c05df018d0050201ff807bb022300410018e8067201220093801e2c065d024280b78020cc0a0c02748055c0276006e801aa00a540275407c002018072601ef8097c01f9806b70175007e6015e803cc011b803360200c045c01b4805ea019d80743019a007ee0197005cc019a00464011ac0604019f805b801e0405fe0151806f70140404a20190c05df017b004bc018f805bb01b700398016e806180122007f40194005f401c4808f0017f00a0c01fb0055c02250058001720081402094073002018072601a98091001c380603017500744013a803cc011b8033601f6c038a014480482019580743019a007b60185005ae0156803c200e4c06040198005780162405f20111806a30140402f2017bc039f017b0048c01460047701b100368016a8049e011800774017c005ca0166006b0017f009bc01f20053c02090056e01720066402064070001f38052e019f0072a016380603017500744013a803cc011b8033601f6c038a014480482019580743019a007b60185005ae0156803c200e4c06040198005780162405f20111806a30140402f2017bc039f017b0048c01460047701b100368016a8049e011800774017c005ca0166006b0017f009bc01f20053c02090056e01720066402064070001f38052e019f0072a0163806030151005f4011b0039601158033601aec038a013080442017a8070d0182006360125005ae0146803b200ccc0586016200566014a40582010f005a30140402f20162c037701780048c014600457019d002f801600049e0113006d20163805220166006740174808e401e60052401e9004de01660054401fa4058601e1804fe019f0062a014d0060301000036c009d002e200a9801e601aec028e01308044201208070d0104003ae01250044601468022a00a100586016200422014a4047400b08036c0140401e40162c037701180034c01118031c01238020800f40049e0113005b20163805220107806740174808e4017a00524016f8038e011e0042c018c0041e01e1804fe014b0062a00fc0046e00f2803540098802e2009c001c601a4c028e0126803ca010a0068d00f800336011d003020146801fa00a1004ae011a00422012f403d200a48036c01284015400c0c031300ef8031a00e18031c010d001d800f18049e010b005b20145804c200f78066c0174808dc0175805100142802fe00e60042c01380041c0190804d6010b0062a00f80043200ce80318007a801a20090001260117001f800c48034c00e60044d00a70031800f9002f2012b801d0006c8034600e40026201000037800888034200fb4015400bac02fb00df802ba00ad001f600ed801d800c78045600e10037201098043200b400474011a80603014d004bf0135002c800ae002b200cc003440153c043400de005ca00d40040e00ce80318007a801a20090001260117001f800c48034c00e60044d00a70031800f9002f2012b801d0006c8034600e40026201000037800888034200fb4015400bac02fb00df802ba00ad001f600ed801d800c78045600e10037201098043200b400474011a80603014d004bf0135002c800ae002b200cc003440153c043400de005ca00d40040e007e801200037001220048000e001170015800858034c00b00031200680012000f900142009b80144003c801f60093002020100001780072001da00960010c00bac02fb007380176006d00166008d8016c005b802a600e1002e2008b8024c0084002fa009c8060300bd004bf00a5001e80092001da009f002000153c043400960034200b00025e0046801200033000f80038000e000bd00156006000310003000198005a8012000bd0011200878012c003a001c0006f0013000c40015800540017a00948010000a8c02b30043800f6006a8013400658014800478029200b400168008700228007f801ec008f0037b00750039f0075001b8005c00180007f8017000e7c03c800948030600740022e000780012001800050001c00080003f000360048001180024000c0000a80012003f0007000258006c001e000e0003f000700046000320024000360028800c0006c001c00024000c00016800b40011801000028000d2006c00090004800150001f801800050001440016801680016800d80040000f0001f800e0005a0018800288010e003c0007e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def cum_T3b (i : ℕ) : ℕ := spread 18 8 (Nat.mod (Nat.shiftRight packed_T3b (Nat.mul 1080 i)) (Nat.pow 2 1080))
noncomputable def tier_T3b : KnotTier := ⟨3,87,60,xs_T3b,knot_T3b,ceilKnot_T3b,cum_T3b,cap3WithInv inv1000 inv125⟩
theorem inv1000_ok : ∀ v < 1000, v % 2 = 1 → v % 5 ≠ 0 → (v * inv1000 v) % 1000 = 1 := by decide +kernel
theorem inv125_ok : ∀ v < 125, v % 5 ≠ 0 → (v * inv125 v) % 125 = 1 := by decide +kernel
def cum_T3b_chk : PLift (checkCum3 inv1000 inv125 xs_T3b knot_T3b cum_T3b 87 = true) := ⟨by decide +kernel⟩
theorem cum_T3b_ok : checkCum3 inv1000 inv125 xs_T3b knot_T3b cum_T3b 87 = true := cum_T3b_chk.down
def knot_T3b_chk : PLift (0 < 87 ∧ xs_T3b.length = 60 ∧ knot_T3b 0 = 0 ∧ knot_T3b 1 = 1 ∧ knot_T3b 87 = 1000 ∧ (∀ i < 87, knot_T3b i < knot_T3b (i + 1)) ∧ (∀ i < 87, 0 < i → knot_T3b (i + 1) ≤ 2 * knot_T3b i) ∧ (∀ r < 1000, ceilKnot_T3b r ≤ 87 ∧ r ≤ knot_T3b (ceilKnot_T3b r) ∧ (0 < r → knot_T3b (ceilKnot_T3b r) ≤ 2 * r)) ∧ (∀ j < 60, (xs_T3b.getD j 0) % 2 = 0 ∧ (xs_T3b.getD j 0) % 5 ≠ 0)) := ⟨by decide +kernel⟩
theorem knot_T3b_ok : 0 < 87 ∧ xs_T3b.length = 60 ∧ knot_T3b 0 = 0 ∧ knot_T3b 1 = 1 ∧ knot_T3b 87 = 1000 ∧ (∀ i < 87, knot_T3b i < knot_T3b (i + 1)) ∧ (∀ i < 87, 0 < i → knot_T3b (i + 1) ≤ 2 * knot_T3b i) ∧ (∀ r < 1000, ceilKnot_T3b r ≤ 87 ∧ r ≤ knot_T3b (ceilKnot_T3b r) ∧ (0 < r → knot_T3b (ceilKnot_T3b r) ≤ 2 * r)) ∧ (∀ j < 60, (xs_T3b.getD j 0) % 2 = 0 ∧ (xs_T3b.getD j 0) % 5 ≠ 0) := knot_T3b_chk.down
theorem valid_T3b : ValidTier tier_T3b := by
  obtain ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,hxs⟩ := knot_T3b_ok
  refine ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,fun u _ j _ => cap3WithInv_le inv1000 inv125 u _,fun u hu y hy j hj hxy => cap3WithInv_sound inv1000 inv125 inv1000_ok inv125_ok hu hy (hxs j hj).1 (hxs j hj).2 hxy,?_⟩
  simpa only [tier_T3b,hL] using checkCum3_sound inv1000 inv125 xs_T3b knot_T3b cum_T3b 87 hk0 (fun i hi => (hks i hi).le) cum_T3b_ok
theorem bnds_T3b : Bnds tier_T3b := by unfold Bnds; decide +kernel
theorem tiny_bound {k n : ℕ} (hk : 9 ≤ k) (np : 0 < n) (hsmall : n < 10 ^ 5) :
    digitProductSum n < 94 * 9 ^ (k - 2) := by
  have htot : digitProductSum n = ∑ q ∈ n.divisors with 1 ≤ q, dp (n / q) := by
    have h1 : digitProductSum n = ∑ q ∈ n.divisors, dp (n / q) :=
      (Nat.sum_divisorsAntidiagonal (fun d _ => (Nat.digits 10 d).prod)).symm.trans
      (Nat.sum_divisorsAntidiagonal' (fun d _ => (Nat.digits 10 d).prod))
    rw [h1]
    congr 1; ext q; simp only [mem_filter, iff_self_and]
    exact fun hq => Nat.pos_of_mem_divisors hq
  rw [htot]
  have h1 := finite_tail_bound np (show n ≤ 99999 by omega) 1 (by decide)
  rw [Nat.div_one, ← fastLow_eq 16] at h1
  have h2 : fastLow 16 99999 < 94 * 9 ^ 7 := by decide +kernel
  have h3 : 94 * 9 ^ 7 ≤ 94 * 9 ^ (k - 2) :=
    Nat.mul_le_mul_left 94 (Nat.pow_le_pow_right (by decide) (by omega))
  omega
abbrev N := Tr.leaf
abbrev R := Tr.run
abbrev X := Tr.cut
abbrev F := Tr.exc
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_0 : PLift (items tier_T3b 13 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,4,R 4 0 N),(9000000,4,R 4 0 N),(90000000,4,R 4 0 N),(900000000,8,R 8 0 N),(2000000000,12,R 12 0 N),(1000000000,9,R 9 2434194 N),(600000000,8,R 8 266312 N),(400000000,7,R 7 74962 N),(400000000,8,R 8 566866 N),(200000000,7,R 7 70289 N),(300000000,8,R 6 112346 (X 270000000 (R 2 2 N) (R 2 2 N))),(100000000,8,R 4 1827 (X 99000000 (R 4 147 N) (R 4 154 N))),(300000000,7,R 7 74889 N),(100000000,6,R 6 8849 N),(200000000,7,R 7 79058 N),(200000000,7,R 4 1763 (X 180000000 (R 3 19 N) (R 3 19 N))),(100000000,7,R 5 14043 (X 89000000 (R 2 2 N) (R 2 2 N))),(60000000,7,R 7 79058 N),(40000000,9,R 9 5094179 N),(100000000,7,R 7 75473 N),(100000000,8,R 3 365 (X 98000000 (R 5 731 N) (R 5 731 N))),(200000000,8,R 8 636708 N),(100000000,7,R 7 79596 N),(60000000,7,R 4 1763 (X 56000000 (R 3 19 N) (R 3 19 N))),(40000000,8,R 5 14189 (X 39000000 (R 3 19 N) (R 3 19 N))),(100000000,8,R 5 14180 (X 78000000 (R 3 19 N) (X 7500000 (R 3 19 N) (X 13500000 (R 3 19 N) (R 3 19 N))))),(40000000,7,R 7 79075 N),(50000000,8,R 5 14189 (X 26000000 (R 3 19 N) (X 13000000 (R 3 19 N) (X 7500000 (R 3 19 N) (R 3 19 N))))),(7000000,7,R 5 14052 (X 5800000 (R 2 2 N) (X 570000 (R 2 2 N) (R 2 2 N)))),(3000000,9,R 9 5094398 N),(70000000,7,R 5 14052 (X 47000000 (R 2 2 N) (X 21000000 (R 2 2 N) (R 2 2 N)))),(30000000,8,R 5 14189 (X 19000000 (R 3 19 N) (X 6800000 (R 3 19 N) (X 3100000 (R 3 19 N) (R 3 19 N))))),(20000000,8,R 8 374637 N),(50000000,8,R 3 374 (X 38000000 (R 5 1243 N) (X 2000000 (R 5 1243 N) (R 5 1179 N)))),(6000000,7,R 5 14052 (X 5800000 (R 2 2 N) (X 198000 (R 2 2 N) (R 2 2 N)))),(4000000,9,R 9 5094318 N),(10000000,8,R 5 14180 (X 7600000 (R 3 19 N) (X 1300000 (R 3 19 N) (X 1000000 (R 3 19 N) (R 3 19 N))))),(9000000,8,R 3 374 (X 5600000 (R 5 1243 N) (X 1300000 (R 5 1243 N) (X 1080000 (R 5 1243 N) (X 30000 (R 5 1243 N) (X 980000 (R 5 1243 N) (R 5 1233 N))))))),(900000,8,R 5 14189 (X 560000 (R 3 19 N) (X 120000 (R 3 19 N) (X 116000 (R 3 19 N) (X 3900 (R 3 19 N) (X 112 (R 3 19 N) (X 98988 (R 3 19 N) (R 3 19 N)))))))),(90000,8,R 5 14189 (X 58000 (R 3 19 N) (X 11000 (R 3 19 N) (X 10800 (R 3 19 N) (X 400 (R 3 19 N) (X 9700 (R 3 19 N) (R 3 19 N))))))),(9000,8,R 5 14189 (X 5800 (R 3 19 N) (X 1100 (R 3 19 N) (X 1080 (R 3 19 N) (X 84 (R 3 19 N) (X 926 (R 3 19 N) (R 3 19 N))))))),(900,8,R 5 14189 (X 580 (R 3 19 N) (X 110 (R 3 19 N) (X 108 (R 3 19 N) (X 2 (R 3 19 N) (X 99 (R 3 19 N) (R 3 19 N))))))),(90,9,R 9 5094399 N),(8,9,R 9 5094399 N),(1,9,R 9 5094326 (F [0,1,2,3,6,11,13])),(1,9,R 9 5094391 (F [0,1,2,3,4,6,11,13])),(200000000,7,R 4 1773 (X 107000000 (R 3 19 N) (R 3 18 N))),(100000000,7,R 7 79597 N),(70000000,7,R 4 1773 (X 62000000 (R 3 19 N) (R 3 19 N))),(30000000,8,R 5 14189 (X 29000000 (R 3 19 N) (R 3 19 N))),(100000000,7,R 4 1772 (X 81000000 (R 3 19 N) (R 3 19 N))),(70000000,7,R 5 14061 (X 58000000 (R 2 2 N) (X 6700000 (R 2 2 N) (X 5200000 (R 2 2 N) (R 2 2 N))))),(30000000,8,R 4 1909 (X 10400000 (R 4 155 N) (R 4 155 N))),(40000000,8,R 8 636780 N),(50000000,8,R 3 374 (X 36000000 (R 5 1243 N) (X 8400000 (R 5 1243 N) (X 5300000 (R 5 1243 N) (R 5 1243 N))))),(10000000,9,R 9 5094327 N),(60000000,8,R 5 14189 (X 48000000 (R 3 19 N) (X 9800000 (R 3 19 N) (R 3 19 N)))),(30000000,8,R 3 374 (X 14400000 (R 5 1243 N) (X 4000000 (R 5 1243 N) (X 1640000 (R 5 1243 N) (X 7760000 (R 5 1243 N) (X 1100000 (R 5 1243 N) (X 250000 (R 5 1243 N) (R 5 1243 N)))))))),(9000000,8,R 5 14189 (X 5900000 (R 3 19 N) (X 900000 (R 3 19 N) (X 870000 (R 3 19 N) (X 220000 (R 3 19 N) (X 118000 (R 3 19 N) (X 782000 (R 3 19 N) (X 100000 (R 3 19 N) (X 13100 (R 3 19 N) (R 3 19 N)))))))))),(900000,8,R 5 14189 (X 690000 (R 3 19 N) (X 90000 (R 3 19 N) (X 42000 (R 3 19 N) (X 66000 (R 3 19 N) (X 7800 (R 3 19 N) (R 3 19 N))))))),(90000,8,R 5 14189 (X 69000 (R 3 19 N) (X 10000 (R 3 19 N) (X 4300 (R 3 19 N) (X 5600 (R 3 19 N) (X 1000 (R 3 19 N) (R 3 19 N))))))),(6000,7,R 7 79589 N),(4000,9,R 9 5094399 N),(40000000,7,R 5 14052 (X 28000000 (R 2 2 N) (R 2 2 N))),(30000000,8,R 6 112493 (X 24000000 (R 2 2 N) (X 4900000 (R 2 2 N) (X 1000000 (R 2 2 N) (R 2 2 N))))),(6000000,7,R 5 14052 (X 5800000 (R 2 2 N) (R 2 2 N))),(4000000,9,R 9 5094326 N),(10000000,8,R 3 381 (X 9900000 (R 5 1243 N) (R 5 1243 N))),(7000000,7,R 4 1773 (X 5800000 (R 3 19 N) (X 1010000 (R 3 19 N) (R 3 19 N)))),(3000000,9,R 9 5094399 N),(30000000,7,R 5 14052 (X 11000000 (R 2 2 N) (X 15000000 (R 2 2 N) (X 2900000 (R 2 2 N) (R 2 2 N))))),(20000000,8,R 5 14189 (X 9700000 (R 3 19 N) (X 290000 (R 3 19 N) (X 51000 (R 3 19 N) (R 3 19 N))))),(3000000,7,R 7 79571 N),(7000000,8,R 4 1909 (X 5400000 (R 4 155 N) (X 1500000 (R 4 155 N) (R 4 155 N)))),(5000000,7,R 7 79589 N),(5000000,9,R 9 5094327 N),(7000000,7,R 4 1773 (X 5900000 (R 3 19 N) (X 480000 (R 3 19 N) (R 3 19 N)))),(3000000,9,R 9 5094391 N),(4000000,7,R 5 14052 (X 3800000 (R 2 2 N) (R 2 2 N))),(4000000,9,R 9 5094390 N),(1000000,8,R 4 1845 (X 990000 (R 4 155 N) (R 4 155 N))),(300000,7,R 7 79579 N),(700000,9,R 9 5094399 N),(4000000,8,R 5 14125 (X 3700000 (R 3 19 N) (R 3 19 N))),(5000000,10,R 3 438 (X 2200000 (R 7 79599 N) (X 770000 (R 7 79598 N) (X 123000 (R 7 79599 N) (X 797000 (R 7 79590 N) (X 100000 (R 7 79598 N) (X 9900 (R 7 79597 N) (X 201 (R 7 79599 N) (X 779899 (R 7 79598 N) (X 110000 (R 7 79598 N) (X 100000 (R 7 79599 N) (X 9900 (R 7 79590 N) (R 7 79598 N))))))))))))),(900000,10,R 3 438 (X 590000 (R 7 79599 N) (X 77000 (R 7 79599 N) (X 41000 (R 7 79599 N) (X 81000 (R 7 79590 N) (X 10000 (R 7 79590 N) (X 1000 (R 7 79599 N) (X 79000 (R 7 79599 N) (X 10000 (R 7 79598 N) (X 10000 (R 7 79599 N) (X 990 (R 7 79590 N) (R 7 79599 N)))))))))))),(80000,10,R 3 438 (X 59000 (R 7 79598 N) (X 7700 (R 7 79598 N) (X 4300 (R 7 79599 N) (X 7900 (R 7 79597 N) (X 1000 (R 7 79590 N) (R 7 79599 N))))))),(3000,7,R 7 79572 N),(5000,9,R 9 5094318 N),(2000,9,R 9 5094335 N),(6000,8,R 5 14189 (X 3900 (R 3 19 N) (X 900 (R 3 19 N) (X 1040 (R 3 19 N) (X 158 (R 3 19 N) (R 3 19 N)))))),(400,7,R 7 79068 N),(600,9,R 9 5094382 N),(1000,9,R 9 5094399 N),(300,7,R 7 79572 N),(500,9,R 9 5094318 N),(200,9,R 9 5094335 N),(600,8,R 4 1909 (X 480 (R 4 155 N) (X 110 (R 4 155 N) (R 4 155 N)))),(40,7,R 7 79068 N),(60,9,R 9 5094326 N),(60,8,R 8 636772 N),(40,9,R 9 5094391 N),(20,7,R 7 79067 N),(60,9,R 9 5094318 N),(20,10,R 10 40755199 N),(60,9,R 9 5094334 N),(10,9,R 9 5094391 N),(9,9,R 9 5094327 N),(1,9,R 9 5094326 (F [1,6,8])),(8,9,R 9 5094335 N),(1,9,R 9 5094318 (F [1,6,8,9,16,20])),(1,9,R 9 5094318 (F [1,6,8,9,10,14,16,20])),(5,9,R 9 5094391 N),(1,9,R 9 5094318 (F [1,6,8,20])),(1,9,R 9 5094318 (F [1,6,8,9,14,16,20])),(1,9,R 9 5094326 (F [1,5,6,8,9,10,13,14,16,20,49])),(1,9,R 9 5094326 (F [1,2,4,5,6,7,8,9,10,12,13,14,15,16,20,21,24,49])),(1,9,R 9 5094326 (F [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,24,28,30,31,48,49,51,53])),(100000000,7,R 4 1773 (X 94000000 (R 3 11 N) (R 3 11 N))),(50000000,8,R 4 1900 (X 23000000 (R 4 155 N) (R 4 89 N))),(50000000,8,R 4 1909 (X 40000000 (R 4 91 N) (X 9800000 (R 4 91 N) (R 4 91 N)))),(100000000,8,R 5 14189 (X 69000000 (R 3 19 N) (X 13900000 (R 3 19 N) (X 16100000 (R 3 19 N) (R 3 11 N))))),(50000000,8,R 5 14189 (X 27000000 (R 3 19 N) (X 8800000 (R 3 11 N) (X 1990000 (R 3 11 N) (X 4610000 (R 3 19 N) (R 3 11 N)))))),(10000000,9,R 9 2997182 N),(30000000,8,R 3 374 (X 18000000 (R 5 1243 N) (X 1980000 (R 5 723 N) (X 20000 (R 5 1243 N) (R 5 1234 N))))),(5000000,7,R 4 1773 (X 3800000 (R 3 19 N) (R 3 11 N))),(5000000,9,R 9 5094391 N),(60000000,8,R 3 374 (X 47000000 (R 5 1243 N) (X 11000000 (R 5 1243 N) (R 5 1242 N)))),(20000000,9,R 9 5094335 N),(10000000,8,R 5 14189 (X 9100000 (R 3 19 N) (X 890000 (R 3 11 N) (R 3 11 N)))),(10000000,9,R 9 5094335 N),(10000000,7,R 5 14061 (X 9600000 (R 2 2 N) (R 2 1 N)))] 100 9510000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_1 : PLift (items tier_T3b 13 [(10000000,9,R 9 2997174 N),(10000000,8,R 8 636717 N),(10000000,9,R 9 5094399 N),(10000000,8,R 4 1909 (X 8900000 (R 4 155 N) (R 4 91 N))),(3000000,9,R 9 2997166 N),(6000000,9,R 9 5094399 N),(900000,9,R 9 5094391 N),(20000,7,R 7 79590 N),(80000,10,R 10 40755199 N),(8000000,8,R 4 1909 (X 6500000 (R 4 155 N) (X 1190000 (R 4 155 N) (X 200000 (R 4 91 N) (R 4 91 N))))),(2000000,9,R 9 5094398 N),(4000000,8,R 5 14189 (X 3300000 (R 3 19 N) (X 480000 (R 3 11 N) (R 3 11 N)))),(2000000,9,R 9 5094399 N),(3000000,9,R 9 5094399 N),(200000,7,R 7 79598 N),(700000,9,R 9 5094335 N),(90000,9,R 9 5094391 N),(9000,9,R 9 5094327 N),(900,9,R 9 5094398 N),(90,9,R 9 5094398 N),(9,10,R 10 40754687 N),(1,9,R 9 5094327 (F [0,3])),(4000000,8,R 8 374637 N),(4000000,9,R 9 5094335 N),(2000000,9,R 9 5094391 N),(5000000,10,R 3 438 (X 2600000 (R 7 79591 N) (X 1320000 (R 7 79599 N) (X 138000 (R 7 79599 N) (R 7 79077 N))))),(200000,8,R 8 636790 N),(800000,10,R 10 40751103 N),(1000000,8,R 4 1909 (X 800000 (R 4 155 N) (X 197000 (R 4 155 N) (R 4 155 N)))),(600000,9,R 9 5093823 N),(300000,9,R 9 5093823 N),(90000,9,R 9 5094399 N),(9000,9,R 9 2996663 N),(600,8,R 8 636726 N),(400,10,R 10 40755199 N),(800000,9,R 9 5093887 N),(200000,9,R 9 5093878 N),(500000,10,R 4 3509 (X 250000 (R 6 5853 N) (X 128000 (R 6 9884 N) (X 41000 (R 6 9949 N) (R 6 5787 N))))),(20000,8,R 8 636790 N),(80000,9,R 9 5094399 N),(100000,8,R 4 1909 (X 82000 (R 4 155 N) (X 17700 (R 4 155 N) (R 4 155 N)))),(60000,9,R 9 5094391 N),(30000,9,R 9 5094327 N),(9000,9,R 9 5093887 N),(900,9,R 9 5093886 N),(90,9,R 9 5093886 N),(9,9,R 9 5094399 N),(1,9,R 9 5093822 (F [0,3])),(40000,7,R 5 14061 (X 38000 (R 2 2 N) (R 2 2 N))),(60000,10,R 3 438 (X 44000 (R 7 79599 N) (R 7 79590 N))),(50000,10,R 4 3509 (X 28000 (R 6 9949 N) (X 11800 (R 6 9884 N) (X 3800 (R 6 9948 N) (R 6 9819 N))))),(2000,8,R 8 374582 N),(8000,9,R 9 5094335 N),(10000,8,R 4 1845 (X 8900 (R 4 155 N) (R 4 155 N))),(6000,9,R 9 5093815 N),(3000,9,R 9 5093815 N),(900,9,R 9 5094335 N),(90,9,R 9 5093886 N),(9,9,R 9 5094399 N),(1,9,R 9 5094326 (F [0,1,3,7,11])),(4000,7,R 5 14061 (X 3800 (R 2 2 N) (R 2 2 N))),(6000,10,R 3 438 (X 4800 (R 7 79599 N) (R 7 79590 N))),(5000,10,R 4 3509 (X 2800 (R 6 9949 N) (X 1180 (R 6 9884 N) (X 380 (R 6 9948 N) (R 6 9819 N))))),(200,8,R 8 374582 N),(800,9,R 9 5093823 N),(1000,8,R 4 1845 (X 890 (R 4 155 N) (R 4 155 N))),(600,9,R 9 5093815 N),(300,9,R 9 5093815 N),(90,9,R 9 5093823 N),(9,9,R 9 5094399 N),(1,9,R 9 5094398 (F [0,3])),(400,7,R 5 14061 (X 380 (R 2 2 N) (R 2 2 N))),(600,10,R 3 438 (X 480 (R 7 79599 N) (R 7 79590 N))),(500,10,R 4 3509 (X 290 (R 6 9949 N) (X 108 (R 6 9948 N) (X 26 (R 6 9948 N) (R 6 5787 N))))),(20,8,R 8 374582 N),(80,9,R 9 5094399 N),(100,8,R 3 310 (X 96 (R 5 1243 N) (R 5 731 N))),(60,9,R 9 5093815 N),(30,9,R 9 5094391 N),(8,9,R 9 5093823 N),(1,9,R 9 5094382 (F [0,1,3,7,11,13,17])),(1,9,R 9 5093814 (F [0,1,3,6,7,10,11,13,17])),(100,10,R 3 438 (X 76 (R 7 79590 N) (X 4 (R 7 79599 N) (R 7 79599 N)))),(20,9,R 9 2963886 N),(20,9,R 9 5093886 N),(10,8,R 8 636798 N),(6,9,R 9 5093887 N),(1,9,R 9 5094391 (F [13])),(1,9,R 9 5094326 (F [0,3,7,11,13,17])),(1,9,R 9 5093814 (F [0,1,3,7,11,13,17,25])),(1,9,R 9 5094391 (F [0,3,7,11,13,17])),(10,9,R 9 5093822 N)] 9510000000 9599999970 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_2 : PLift (items tier_T3b 13 [(5,10,R 10 40754687 N),(1,9,R 9 5094382 (F [0,3,7,11,13,17])),(1,9,R 9 5093814 (F [0,1,3,7,8,10,11,13,17,25,27])),(1,9,R 9 5094318 (F [0,1,3,6,7,8,10,11,13,17,20,25,27])),(1,9,R 9 2997230 (F [0,1,3,6,7,8,9,10,11,13,17,20,25,27,36,47,52])),(1,9,R 9 5093870 (F [0,1,3,6,7,8,9,10,11,13,17,20,25,26,27,36,47,52])),(7,9,R 9 5094399 N),(1,9,R 9 5094326 (F [1,3,6,8,13,17])),(1,9,R 9 2996662 (F [0,1,3,6,7,8,9,10,11,13,17,20,25])),(1,9,R 9 2996662 (F [0,1,3,6,7,8,9,10,11,13,16,17,20,25,26,27])),(1,9,R 9 5094326 (F [13])),(1,9,R 9 5093814 (F [11,13,17])),(1,9,R 9 2996662 (F [0,3,7,11,13,17,25])),(1,9,R 9 2996662 (F [0,3,7,8,11,13,17,25,27])),(1,9,R 9 2997247 (F [0,3,7,8,11,13,17,25])),(1,9,R 9 2997174 (F [0,1,3,6,7,8,10,11,13,17,20,25,27,36,47,52])),(1,9,R 9 2997183 (F [0,1,3,6,7,8,10,11,13,17,20,25,27,36,47])),(1,9,R 9 2996735 (F [0,1,3,6,7,8,9,10,11,13,17,20,25,27,36,47])),(1,9,R 9 5094399 (F [0,1,2,3,6,7,8,9,10,11,13,15,16,17,20,23,25,26,27,34,36,38,47,52])),(1,9,R 9 5094399 (F [0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,20,23,25,26,27,34,35,36,38,41,44,47,52])),(50000000,8,R 4 1900 (X 38000000 (R 4 91 N) (X 10000000 (R 4 155 N) (R 4 91 N)))),(20000000,8,R 3 374 (X 8900000 (R 5 731 N) (X 3300000 (R 5 1243 N) (X 5700000 (R 5 731 N) (X 1000000 (R 5 731 N) (X 104000 (R 5 1243 N) (R 5 731 N))))))),(9000000,8,R 3 374 (X 6900000 (R 5 1243 N) (X 880000 (R 5 1243 N) (X 110000 (R 5 1243 N) (X 203000 (R 5 1243 N) (X 797000 (R 5 1243 N) (X 26000 (R 5 1243 N) (R 5 731 N)))))))),(500000,7,R 6 79597 (X 490000 (R 1 0 N) (R 1 0 N))),(500000,10,R 10 40755199 N),(10000000,9,R 9 5094399 N),(8000000,9,R 9 5093887 N),(1000000,9,R 9 5094398 N),(900000,10,R 10 40751103 N),(90000,9,R 9 5093887 N),(9000,9,R 9 5094335 N),(900,9,R 9 5093823 N),(90,9,R 9 5093823 N),(9,9,R 9 5094399 N),(1,9,R 9 5094391 (F [1])),(20000000,9,R 9 5061038 N),(20000000,9,R 9 5094399 N),(10000000,9,R 9 5093815 N),(2000000,7,R 7 46822 N),(6000000,9,R 9 5094399 N),(1000000,8,R 8 636734 N),(900000,9,R 9 5094391 N),(90000,9,R 9 5093815 N),(9000,9,R 9 5093815 N),(900,9,R 9 2996663 N),(90,9,R 9 5094398 N),(9,10,R 10 40754687 N),(1,9,R 9 5093806 (F [0,1,3,7,10,11,13,17])),(8000000,9,R 9 5094391 N),(2000000,9,R 9 5094391 N),(4000000,8,R 3 310 (X 3700000 (R 5 1243 N) (R 5 1243 N))),(2000000,9,R 9 5094399 N),(1000000,9,R 9 5094398 N),(800000,9,R 9 5094399 N),(100000,9,R 9 5093886 N),(90000,9,R 9 5093823 N),(9000,9,R 9 5094391 N),(900,9,R 9 5093879 N),(90,9,R 9 5094327 N),(9,10,R 10 40755199 N),(1,9,R 9 5093815 (F [0,1,3])),(500000,7,R 7 79590 N),(400000,9,R 9 5094399 N),(90000,9,R 9 5094399 N),(9000,9,R 9 5093887 N),(900,9,R 9 5094335 N),(90,9,R 9 5094399 N),(9,10,R 10 40751103 N),(1,9,R 9 5093814 (F [1,8,10])),(700000,9,R 9 5094335 N),(90000,9,R 9 5093823 N),(9000,9,R 9 5093823 N),(900,9,R 9 5093879 N),(90,9,R 9 5093879 N),(8,9,R 9 5093886 N)] 9599999970 9779799998 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_3 : PLift (items tier_T3b 13 [(1,9,R 9 5093814 (F [0,1,3,7,10,17])),(1,9,R 9 5094327 (F [0,1,3])),(100000,9,R 9 5093887 N),(70000,9,R 9 5093823 N),(9000,9,R 9 5093823 N),(900,9,R 9 5093823 N),(90,9,R 9 5093823 N),(8,9,R 9 5094398 N),(1,9,R 9 5093806 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5093814 (F [0,1,3,7,10,11,13,17])),(10000,9,R 9 5094335 N),(7000,9,R 9 5093823 N),(900,9,R 9 5093823 N),(90,9,R 9 5094391 N),(8,9,R 9 5093886 N),(1,9,R 9 5093814 (F [0,1,3,7,10,11,17])),(1,9,R 9 5093879 (F [0,1,3])),(1000,9,R 9 5094335 N),(700,9,R 9 5093823 N),(90,9,R 9 5093823 N),(8,9,R 9 5093886 N),(1,9,R 9 5093814 (F [0,1,3,7,10,11,17])),(1,9,R 9 5093879 (F [0,1,3])),(100,9,R 9 5094335 N),(70,9,R 9 5093823 N),(8,9,R 9 5093815 N),(1,9,R 9 5093806 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5094326 (F [0,1,3,7,10,11,13,17])),(10,9,R 9 5093887 N),(6,9,R 9 5093886 N),(1,9,R 9 5094318 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5093887 (F [0,1,3,7])),(1,9,R 9 5094335 (F [0,1,2,3,4,6,7,8,10,11,12,13,17])),(1,9,R 9 5093814 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,20,24,25,27])),(4000000,8,R 8 636653 N),(3000000,9,R 9 5094399 N),(800000,9,R 9 5093823 N),(200000,10,R 10 40754687 N),(800000,9,R 9 5093887 N),(100000,10,R 10 40751103 N),(100000,10,R 10 40751103 N),(700000,10,R 10 40754687 N),(80000,9,R 9 5094391 N),(20000,9,R 9 5094399 N),(80000,9,R 9 5093879 N),(4000,7,R 7 79588 N),(6000,9,R 9 5094399 N),(10000,9,R 9 5093887 N),(70000,9,R 9 5094399 N),(8000,9,R 9 5093879 N),(2000,9,R 9 5094399 N),(8000,9,R 9 5093879 N),(1000,9,R 9 5094399 N),(1000,9,R 9 5094335 N),(7000,9,R 9 5093887 N),(800,9,R 9 5093879 N),(200,9,R 9 5093887 N),(400,7,R 7 46814 N),(500,10,R 10 40755199 N),(100,9,R 9 5094335 N),(700,9,R 9 5093887 N),(80,9,R 9 5093879 N),(20,9,R 9 5094399 N),(40,7,R 7 79582 N),(50,10,R 10 40755199 N),(10,9,R 9 5094335 N),(70,10,R 10 40754687 N),(8,9,R 9 5093879 N),(1,9,R 9 5093814 (F [1,8])),(1,9,R 9 5093822 (F [1,8])),(8,9,R 9 5094391 N),(1,9,R 9 5093814 (F [1,8])),(1,9,R 9 5093870 (F [1,6,8,9,10,16,24,32])),(6,9,R 9 5093879 N),(1,9,R 9 5093806 (F [1,8,17])),(1,9,R 9 5094398 (F [1,8])),(1,9,R 9 5094399 (F [1,8,16,17])),(1,9,R 9 5094391 (F [1,2,3,4,6,8,9,10,16,17,24,30,32])),(2000000,9,R 9 5093806 N)] 9779799998 9792000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_4 : PLift (items tier_T3b 13 [(3000000,9,R 9 5094399 N),(800000,9,R 9 5094399 N),(100000,9,R 9 2996654 N),(90000,9,R 9 5094335 N),(9000,9,R 9 5094335 N),(900,9,R 9 5094335 N),(90,9,R 9 5094335 N),(8,9,R 9 5094327 N),(1,9,R 9 5094391 (F [0,3])),(1,9,R 9 5094326 (F [0,1,3,7,10,11,13,17])),(1000000,9,R 9 5094399 N),(200000,8,R 8 636781 N),(500000,9,R 9 5094399 N),(90000,9,R 9 5094399 N),(9000,9,R 9 5094335 N),(900,9,R 9 5094391 N),(90,9,R 9 5094391 N),(9,10,R 10 40755199 N),(1,9,R 9 5094391 (F [0,1,3])),(100000,9,R 9 5094399 N),(70000,9,R 9 5094399 N),(9000,9,R 9 5094391 N),(900,9,R 9 5094391 N),(90,9,R 9 5094391 N),(8,9,R 9 5094398 N),(1,9,R 9 5093806 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5094391 (F [0,1,3])),(10000,9,R 9 5094335 N),(7000,9,R 9 5094335 N),(900,9,R 9 5094335 N),(90,9,R 9 5094391 N),(8,9,R 9 5094383 N),(1,9,R 9 5094318 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5094326 (F [0,1,3,6,7,10,11,13,17])),(1000,9,R 9 5094335 N),(700,9,R 9 5094391 N),(90,9,R 9 5094391 N),(8,9,R 9 5094398 N),(1,9,R 9 5093806 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5094391 (F [0,1,3])),(100,9,R 9 5094335 N),(70,9,R 9 5094391 N),(8,9,R 9 5094383 N),(1,9,R 9 5094318 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5094335 (F [0,1,3])),(10,9,R 9 5094335 N),(6,9,R 9 5094398 N),(1,9,R 9 5094391 (F [0,1,3])),(1,9,R 9 5094399 (F [0,1,3])),(1,9,R 9 5094399 (F [0,1,2,3,4,7,10,11,12,13,17])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17])),(800000,9,R 9 5094399 N),(100000,9,R 9 5094399 N),(80000,9,R 9 5094335 N),(10000,9,R 9 5094335 N),(8000,9,R 9 5094335 N),(1000,9,R 9 5094335 N),(800,9,R 9 5094391 N),(100,9,R 9 5094391 N),(80,9,R 9 5094391 N),(10,9,R 9 5094391 N),(8,9,R 9 5094391 N),(1,9,R 9 5094391 (F [1])),(1,9,R 9 5094326 (F [0,1,3,6,8,9,10,16,24])),(400000,9,R 9 5094391 N),(100000,8,R 8 636790 N),(10000,7,R 7 79516 N),(80000,9,R 9 5094399 N),(9000,9,R 9 5094335 N),(900,9,R 9 5094335 N),(90,9,R 9 5094391 N),(8,9,R 9 5094327 N),(1,9,R 9 5094391 (F [0,3])),(1,9,R 9 5094326 (F [0,1,3,7,10,11,13,17])),(100000,9,R 9 5094327 N),(70000,9,R 9 5094399 N),(9000,9,R 9 5094335 N),(900,9,R 9 5094391 N),(90,9,R 9 5094391 N),(9,10,R 10 40755199 N),(1,9,R 9 5094391 (F [0,1,3]))] 9792000000 9799780000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_5 : PLift (items tier_T3b 13 [(10000,9,R 9 5094335 N),(7000,9,R 9 5094391 N),(900,9,R 9 5094391 N),(90,9,R 9 5094391 N),(9,10,R 10 40755199 N),(1,9,R 9 5094391 (F [0,1,3])),(1000,9,R 9 5094391 N),(700,9,R 9 5094391 N),(90,9,R 9 5094391 N),(8,9,R 9 5094383 N),(1,9,R 9 5094318 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5094326 (F [0,1,3,6,7,10,11,13,17])),(100,9,R 9 5094391 N),(70,9,R 9 5094327 N),(9,10,R 10 40755199 N),(1,9,R 9 5094391 (F [0,1,3])),(10,9,R 9 5094391 N),(6,9,R 9 5094398 N),(1,9,R 9 5094318 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5094335 (F [0,1,3])),(1,9,R 9 5094399 (F [0,1,3,4,7,10,11,12,13,17])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,17])),(80000,9,R 9 5094391 N),(10000,9,R 9 5094391 N),(8000,9,R 9 5094391 N),(1000,9,R 9 5094391 N),(800,9,R 9 5094391 N),(100,9,R 9 5094391 N),(80,9,R 9 5093879 N),(10,9,R 9 5094391 N),(8,9,R 9 5093879 N),(1,9,R 9 5094391 (F [1])),(1,9,R 9 5094326 (F [0,1,3,6,8,9,10,16,24])),(50000,9,R 9 5094335 N),(9000,9,R 9 5094399 N),(900,9,R 9 5094335 N),(90,9,R 9 5094335 N),(8,9,R 9 5094327 N),(1,9,R 9 5094391 (F [0,3])),(1,9,R 9 5094326 (F [0,1,3,7,10,11,13,17])),(10000,9,R 9 5094327 N),(7000,9,R 9 5094399 N),(900,9,R 9 5094335 N),(90,9,R 9 5094391 N),(8,9,R 9 5094383 N),(1,9,R 9 5094318 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5094326 (F [0,1,3,7,10,11,13,17])),(1000,9,R 9 5094391 N),(700,9,R 9 5094391 N),(90,9,R 9 5094391 N),(9,10,R 10 40755199 N),(1,9,R 9 5094335 (F [0,1,3])),(100,9,R 9 5094391 N),(70,9,R 9 5094391 N),(8,9,R 9 5093815 N),(1,9,R 9 5094318 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5094326 (F [0,1,3,6,7,10,11,13,17])),(10,9,R 9 5094391 N),(6,9,R 9 5094398 N),(1,9,R 9 5094318 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5094335 (F [0,1,3])),(1,9,R 9 5094399 (F [0,1,3,4,7,10,11,12,13,17])),(1,9,R 9 5094327 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,17])),(8000,9,R 9 5094327 N),(1000,9,R 9 5094391 N),(800,9,R 9 5094391 N),(100,9,R 9 5094391 N),(80,9,R 9 5093879 N),(10,9,R 9 5094391 N),(8,9,R 9 5093879 N),(1,9,R 9 5094391 (F [1])),(1,9,R 9 5094326 (F [0,1,3,6,8,9,10,16,24])),(5000,9,R 9 5094391 N),(900,9,R 9 5094399 N),(90,9,R 9 5094335 N),(8,9,R 9 5094391 N),(1,9,R 9 5094391 (F [0,3])),(1,9,R 9 5094326 (F [0,1,3,7,10,11,13,17])),(1000,9,R 9 5094327 N)] 9799780000 9799997000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_6 : PLift (items tier_T3b 13 [(700,9,R 9 5094335 N),(90,9,R 9 5094335 N),(8,9,R 9 5061559 N),(1,9,R 9 5094318 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5094326 (F [0,1,3,7,10,11,13,17])),(100,9,R 9 5094391 N),(70,9,R 9 5094391 N),(8,9,R 9 5093815 N),(1,9,R 9 5094318 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5094335 (F [0,1,3])),(10,9,R 9 5094391 N),(6,9,R 9 5094383 N),(1,9,R 9 5094382 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5094326 (F [0,1,3,6,7,10,11,13,17])),(1,9,R 9 5094326 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,17,25,27])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,17])),(800,9,R 9 5094327 N),(100,9,R 9 5093879 N),(80,9,R 9 5093879 N),(10,9,R 9 5094391 N),(8,9,R 9 5093879 N),(1,9,R 9 5094335 (F [1])),(1,9,R 9 5094326 (F [0,1,3,6,7,8,9,10,16,24])),(500,9,R 9 5094391 N),(90,9,R 9 5094399 N),(8,9,R 9 5094391 N),(1,9,R 9 5094391 (F [0,3])),(1,9,R 9 5094326 (F [0,1,3,7,10,11,13,17])),(100,9,R 9 5093815 N),(70,9,R 9 5094335 N),(8,9,R 9 5094327 N),(1,9,R 9 5094382 (F [0,1,3,7,10,11,13,17])),(1,9,R 9 5094326 (F [0,1,3,6,7,10,11,13,17])),(10,9,R 9 5094391 N),(6,9,R 9 5094398 N),(1,9,R 9 5094335 (F [0,3])),(1,9,R 9 5094326 (F [0,1,3,6,7,10,11,13,17,25])),(1,9,R 9 5094326 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,17,25,27,29])),(1,9,R 9 5094335 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,17])),(80,9,R 9 5094327 N),(10,9,R 9 5094391 N),(8,9,R 9 5094391 N),(1,9,R 9 5094335 (F [1])),(1,9,R 9 5061558 (F [0,1,3,6,7,8,9,10,16,24,28])),(50,9,R 9 5094391 N),(8,9,R 9 5094335 N),(1,9,R 9 5094326 (F [0,1,3,7,10,11,13,17,25])),(1,9,R 9 2997174 (F [0,1,3,6,7,10,11,13,17,25,29])),(10,9,R 9 5094327 N),(6,9,R 9 5094327 N),(1,9,R 9 5094335 (F [0,3,7])),(1,9,R 9 5094326 (F [0,1,3,6,7,9,10,11,13,17,25,29])),(1,9,R 9 5094399 (F [0,1,2,3,4,5,6,7,10,11,12,13,17,25])),(1,9,R 9 5094335 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,17,25,29,31])),(8,9,R 9 5094327 N),(1,9,R 9 5094399 (F [1,6,9,10])),(1,9,R 9 5094399 (F [1,3,6,8,9,10,29,31])),(4,9,R 9 5094327 N),(1,9,R 9 5094326 (F [0,1,3,7,10,11,13,17,25,29])),(1,9,R 9 5094335 (F [0,1,3,7,10,11,13])),(1,9,R 9 5094335 (F [0,1,2,3,4,5,6,7,9,10,11,12,13,17,25,29])),(1,9,R 9 5094399 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,17,25,27,29,31])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,27,28,29,30,31,36,37,44])),(1,9,R 9 5094335 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,35,36,37,44,50])),(30000000,8,R 5 14189 (X 26000000 (R 3 11 N) (X 2900000 (R 3 19 N) (R 3 11 N)))),(10000000,9,R 9 5094390 N),(10000000,8,R 3 374 (X 7900000 (R 5 1243 N) (X 1170000 (R 5 1243 N) (X 920000 (R 5 1243 N) (R 5 731 N))))),(7000000,8,R 3 374 (X 4800000 (R 5 731 N) (X 1020000 (R 5 1243 N) (X 177000 (R 5 1243 N) (X 7700 (R 5 1243 N) (R 5 1235 N)))))),(3000000,10,R 10 40755199 N)] 9799997000 9860000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_7 : PLift (items tier_T3b 13 [(4000000,8,R 5 14189 (X 3800000 (R 3 11 N) (R 3 11 N))),(3000000,9,R 9 5094391 N),(2000000,9,R 9 5094399 N),(600000,8,R 4 1909 (X 580000 (R 4 91 N) (R 4 91 N))),(300000,9,R 9 5094391 N),(90000,9,R 9 5094335 N),(9000,9,R 9 5094327 N),(900,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,9,R 9 5094391 N),(1,9,R 9 5094318 (F [1,6,8,9,10])),(5000000,8,R 4 1909 (X 3700000 (R 4 155 N) (X 540000 (R 4 155 N) (X 550000 (R 4 155 N) (X 190000 (R 4 155 N) (R 4 90 N)))))),(1000000,10,R 10 40755199 N),(600000,8,R 5 14189 (X 580000 (R 3 19 N) (R 3 11 N))),(400000,9,R 9 5094399 N),(700000,8,R 4 1909 (X 480000 (R 4 91 N) (X 100000 (R 4 155 N) (X 22000 (R 4 155 N) (X 87000 (R 4 155 N) (R 4 155 N)))))),(200000,10,R 3 381 (X 89000 (R 7 79599 N) (X 19600 (R 7 79599 N) (X 80400 (R 7 79599 N) (X 2600 (R 7 79599 N) (R 7 79598 N)))))),(80000,9,R 9 5094399 N),(10000,9,R 9 5094335 N),(8000,9,R 9 5094391 N),(1000,9,R 9 5094335 N),(800,9,R 9 5094391 N),(100,9,R 9 5094391 N),(80,9,R 9 5094335 N),(10,9,R 9 5094399 N),(8,9,R 9 5094399 N),(1,9,R 9 5094326 (F [1,8])),(1,9,R 9 5094383 (F [1,8])),(700000,9,R 9 5094326 N),(200000,9,R 9 5094335 N),(90000,9,R 9 5094399 N),(9000,9,R 9 5094327 N),(900,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,9,R 9 5094327 N),(1,9,R 9 5094327 (F [1])),(600000,9,R 9 2997175 N),(100000,9,R 9 5094334 N),(40000,8,R 8 374573 N),(50000,9,R 9 5094327 N),(10000,10,R 10 40755199 N),(40000,7,R 7 79598 N),(50000,9,R 9 5094399 N),(6000,8,R 8 636789 N),(4000,10,R 10 40755199 N),(70000,10,R 10 40755199 N),(9000,9,R 9 5094399 N),(200,7,R 7 79596 N),(800,10,R 10 40755199 N),(9000,9,R 9 5094399 N),(600,8,R 8 636789 N),(400,10,R 10 40754687 N),(7000,9,R 9 5094399 N),(400,8,R 8 632621 N),(600,10,R 10 40755199 N),(900,9,R 9 5094399 N),(60,8,R 8 636789 N),(40,10,R 10 40755199 N),(700,9,R 9 5094399 N),(90,9,R 9 5094399 N),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6,9])),(90,9,R 9 5094399 N),(9,9,R 9 5094391 N),(1,9,R 9 5094391 (F [1])),(70,9,R 9 5094399 N),(9,10,R 10 40755199 N),(1,9,R 9 5094326 (F [0,1,6,9,10,23])),(8,9,R 9 5094327 N),(1,9,R 9 5094326 (F [1,6,9,23])),(1,9,R 9 5094391 (F [1,6,9])),(6,9,R 9 5094383 N),(1,9,R 9 5094326 (F [0,1,6,9,23])),(1,9,R 9 5094399 (F [1,6])),(1,9,R 9 5094335 (F [0,1,6,8,9,10,23])),(1,9,R 9 5094399 (F [0,1,3,6,8,9,10,16,23,24,28,29])),(2000000,7,R 7 79077 N),(4000000,9,R 9 5094391 N),(800000,9,R 9 5094398 N),(200000,9,R 9 5094334 N),(700000,9,R 9 5094327 N),(100000,9,R 9 5094399 N),(90000,9,R 9 5094399 N),(9000,9,R 9 5094327 N),(900,9,R 9 5094327 N),(90,9,R 9 5094327 N)] 9860000000 9887899990 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_8 : PLift (items tier_T3b 13 [(9,9,R 9 5094327 N),(1,9,R 9 5094318 (F [1,8])),(90000,9,R 9 5094399 N),(9000,9,R 9 5094399 N),(900,9,R 9 5094335 N),(90,9,R 9 5094399 N),(9,10,R 10 40754687 N),(1,9,R 9 5094318 (F [1,6,8,9,10,24])),(700000,9,R 9 5094334 N),(80000,9,R 9 5094326 N),(20000,9,R 9 5094334 N),(80000,9,R 9 5093815 N),(10000,10,R 10 40755199 N),(10000,9,R 9 5094391 N),(70000,9,R 9 5094398 N),(8000,9,R 9 5094326 N),(2000,9,R 9 5094334 N),(4000,8,R 8 636716 N),(5000,10,R 10 40755199 N),(1000,9,R 9 5094327 N),(6000,8,R 4 1909 (X 5800 (R 4 155 N) (X 198 (R 4 155 N) (R 4 155 N)))),(2000,10,R 10 40755199 N),(400,7,R 7 79597 N),(500,10,R 10 40755199 N),(100,9,R 9 5094327 N),(800,10,R 10 40755199 N),(40,8,R 8 636716 N),(50,10,R 10 40755199 N),(10,9,R 9 5094327 N),(70,9,R 9 5094383 N),(9,9,R 9 5094391 N),(1,9,R 9 5094382 (F [1,8])),(8,9,R 9 5094327 N),(1,9,R 9 5094382 (F [1,8])),(1,9,R 9 2997175 (F [1,8])),(7,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,8])),(1,9,R 9 2997239 (F [1,8])),(1,9,R 9 5094326 (F [1,6,8,9,10,16,24,26,32])),(700000,9,R 9 5094327 N),(90000,9,R 9 5094391 N),(9000,9,R 9 5094327 N),(900,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,9,R 9 5094391 N),(1,9,R 9 5094327 (F [1])),(90000,9,R 9 5094399 N),(9000,9,R 9 5094335 N),(900,9,R 9 5094335 N),(90,9,R 9 5094335 N),(9,9,R 9 5094335 N),(1,9,R 9 5094382 (F [1,6,8,9,10,24])),(70000,9,R 9 5094383 N),(9000,9,R 9 5094327 N),(900,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,9,R 9 5094327 N),(1,9,R 9 5094326 (F [1,6,9])),(9000,9,R 9 5094335 N),(900,9,R 9 5094335 N),(90,9,R 9 5094335 N),(9,9,R 9 5094335 N),(1,9,R 9 5094382 (F [1,6,8,9,10,24])),(7000,9,R 9 5094383 N),(900,9,R 9 5093815 N),(90,9,R 9 5093815 N),(9,9,R 9 5094327 N),(1,9,R 9 5094326 (F [1,6,9])),(900,9,R 9 5094335 N),(90,9,R 9 5094335 N),(9,9,R 9 5094335 N),(1,9,R 9 5094382 (F [1,6,8,9,10,24])),(700,9,R 9 5094398 N),(100,10,R 10 40755199 N),(90,9,R 9 5094391 N),(9,9,R 9 5094335 N),(1,9,R 9 5094382 (F [1,6,8,9,10,24])),(80,10,R 10 40755199 N),(9,9,R 9 5094335 N),(1,9,R 9 2997174 (F [1,6,8,9,10,24])),(8,10,R 10 40755199 N),(1,9,R 9 5094326 (F [1,6,8,9,10,24])),(1,9,R 9 5094327 (F [1,6,8,9,10,16,24])),(4000000,9,R 9 5093815 N),(1000000,9,R 9 5094383 N)] 9887899990 9895000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_9 : PLift (items tier_T3b 13 [(600000,9,R 9 5094326 N),(300000,9,R 9 5094335 N),(90000,9,R 9 5094335 N),(6000,8,R 8 636726 N),(4000,10,R 10 40755199 N),(700000,9,R 9 5094391 N),(200000,9,R 9 5094335 N),(90000,10,R 10 40755199 N),(9000,10,R 10 40754687 N),(900,9,R 9 5094335 N),(90,9,R 9 5094335 N),(9,9,R 9 5094399 N),(1,9,R 9 5094326 (F [1,6,8,9])),(600000,10,R 10 40754687 N),(100000,9,R 9 5094399 N),(90000,10,R 3 438 (X 69000 (R 7 79598 N) (X 8800 (R 7 79599 N) (X 1100 (R 7 79599 N) (X 1190 (R 7 79599 N) (X 8810 (R 7 79598 N) (X 460 (R 7 79599 N) (R 7 79590 N)))))))),(8000,9,R 9 5094399 N),(1000,9,R 9 5094399 N),(800,9,R 9 5094335 N),(100,9,R 9 5094399 N),(80,9,R 9 5094399 N),(10,10,R 10 40754687 N),(8,10,R 10 40755199 N),(1,9,R 9 5094326 (F [1,8])),(1,9,R 9 5093815 (F [1,8])),(90000,9,R 9 5094335 N),(9000,9,R 9 5094391 N),(900,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6,9])),(70000,9,R 9 5094391 N),(9000,9,R 9 5094327 N),(900,9,R 9 5094327 N),(100,10,R 10 40755199 N),(9000,9,R 9 5094391 N),(400,8,R 8 374572 N),(600,10,R 10 40755199 N),(7000,9,R 9 5094327 N),(900,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6])),(800,9,R 9 5094326 N),(200,10,R 10 40755199 N),(700,9,R 9 5093815 N),(90,9,R 9 5093815 N),(9,9,R 9 5094327 N),(1,9,R 9 5094326 (F [1,6])),(80,9,R 9 5093814 N),(20,10,R 10 40755199 N),(70,9,R 9 5093815 N),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6])),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6,9])),(7,9,R 9 5094327 N),(1,9,R 9 5094326 (F [1,6,9])),(1,9,R 9 5094382 (F [0,1,3,6,8,9,10,24])),(1,9,R 9 5094326 (F [0,1,3,6,7,8,9,10,16,24,28])),(200000,7,R 7 46821 N),(400000,9,R 9 5094391 N),(80000,9,R 9 5094334 N),(20000,9,R 9 5094334 N),(70000,9,R 9 5094327 N),(10000,9,R 9 5094399 N),(9000,9,R 9 5094399 N),(900,9,R 9 5094391 N),(90,9,R 9 5094391 N),(9,9,R 9 5094391 N),(1,9,R 9 5094382 (F [1,8])),(9000,9,R 9 5094399 N),(900,9,R 9 5094399 N),(90,9,R 9 5094399 N),(9,10,R 10 40755199 N),(1,9,R 9 5094326 (F [1,6,8,9,10])),(70000,9,R 9 5094398 N),(8000,9,R 9 5094390 N),(2000,9,R 9 5094398 N),(8000,9,R 9 5094327 N),(1000,10,R 10 40755199 N)] 9895000000 9898889000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_10 : PLift (items tier_T3b 13 [(1000,9,R 9 5094335 N),(7000,9,R 9 5094398 N),(800,9,R 9 5094390 N),(200,9,R 9 5094334 N),(400,8,R 8 636716 N),(500,10,R 10 40755199 N),(100,9,R 9 5094391 N),(600,8,R 3 374 (X 590 (R 5 1243 N) (R 5 1243 N))),(200,10,R 10 40755199 N),(40,8,R 8 636716 N),(50,10,R 10 40755199 N),(10,9,R 9 5094391 N),(70,9,R 9 5093815 N),(9,9,R 9 5094335 N),(1,9,R 9 5094382 (F [1,8])),(8,9,R 9 5094327 N),(1,9,R 9 5093814 (F [1,8])),(1,9,R 9 2997239 (F [1,8])),(7,9,R 9 5094335 N),(1,9,R 9 5094326 (F [1,8])),(1,9,R 9 5094382 (F [1,6,8,9,16,24,32])),(1,9,R 9 5094326 (F [1,6,8,9,10,16,24,26,32])),(70000,9,R 9 5094391 N),(9000,9,R 9 5094391 N),(900,9,R 9 5094391 N),(90,9,R 9 5094391 N),(9,9,R 9 5094335 N),(1,9,R 9 5094326 (F [1,6,8,9])),(9000,9,R 9 5094399 N),(900,9,R 9 5094399 N),(90,9,R 9 5094335 N),(9,9,R 9 5094399 N),(1,9,R 9 5094382 (F [1,6,8,9,10,24])),(7000,9,R 9 5094327 N),(900,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6,9])),(900,9,R 9 5094399 N),(90,9,R 9 5094335 N),(9,9,R 9 5094399 N),(1,9,R 9 5094382 (F [1,6,8,9,10,24])),(700,9,R 9 5094398 N),(90,9,R 9 5094327 N),(9,9,R 9 5094327 N),(1,9,R 9 5094326 (F [1,6,9])),(90,9,R 9 5094335 N),(9,9,R 9 5094335 N),(1,9,R 9 5094382 (F [1,6,8,9,10,24])),(70,9,R 9 5094398 N),(9,9,R 9 5094327 N),(1,9,R 9 5094326 (F [1,6,9])),(9,9,R 9 5094399 N),(1,9,R 9 2997174 (F [1,6,8,9,10,24])),(7,9,R 9 5094398 N),(1,9,R 9 5094326 (F [1,6,9])),(1,9,R 9 5094326 (F [1,6,8,9,10,16,24])),(1,9,R 9 5094391 (F [1,6,8,9,10,16,24])),(100000,7,R 7 79588 N),(400000,10,R 4 3509 (X 280000 (R 6 9949 N) (X 19000 (R 6 9948 N) (X 1280 (R 6 9949 N) (X 88720 (R 6 9948 N) (R 6 9949 N)))))),(60000,9,R 9 5093814 N),(30000,9,R 9 5094335 N),(9000,9,R 9 5094391 N),(600,8,R 8 636726 N),(400,10,R 10 40755199 N),(70000,9,R 9 5094391 N),(20000,9,R 9 5094335 N),(4000,8,R 8 636780 N),(5000,9,R 9 5094399 N),(900,9,R 9 5094399 N),(90,9,R 9 5094335 N),(9,9,R 9 5094399 N),(1,9,R 9 5094382 (F [1,6,8,9])),(60000,9,R 9 5094399 N),(10000,9,R 9 5094399 N),(8000,9,R 9 5094399 N),(1000,9,R 9 5094399 N),(800,9,R 9 5094399 N),(100,9,R 9 5094399 N),(80,9,R 9 5094399 N),(10,10,R 10 40755199 N),(8,10,R 10 40755199 N),(1,9,R 9 5094326 (F [1,8])),(1,9,R 9 5094327 (F [1,8])),(9000,9,R 9 5094335 N)] 9898889000 9899789000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_11 : PLift (items tier_T3b 13 [(900,9,R 9 5094391 N),(90,9,R 9 5094327 N),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6,9])),(7000,9,R 9 5094391 N),(900,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6])),(900,9,R 9 5094391 N),(40,8,R 8 636652 N),(60,10,R 10 40755199 N),(700,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6])),(80,9,R 9 5093814 N),(20,10,R 10 40755199 N),(70,9,R 9 5094398 N),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6])),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6,9])),(7,9,R 9 5094327 N),(1,9,R 9 5094326 (F [1,6,9])),(1,9,R 9 5094382 (F [0,1,3,6,8,9,10,24])),(1,9,R 9 5094326 (F [0,1,3,6,7,8,9,10,16,24,28])),(60000,10,R 4 3509 (X 49000 (R 6 9949 N) (X 8800 (R 6 9949 N) (R 6 9949 N)))),(8000,9,R 9 5094334 N),(2000,9,R 9 5094390 N),(7000,9,R 9 5094327 N),(1000,9,R 9 5094399 N),(900,9,R 9 5094335 N),(90,9,R 9 5094335 N),(9,9,R 9 5094335 N),(1,9,R 9 5094382 (F [1,8])),(900,9,R 9 5094399 N),(90,9,R 9 5094399 N),(9,10,R 10 40754687 N),(1,9,R 9 5094326 (F [1,6,8,9,10])),(7000,9,R 9 5094334 N),(1000,10,R 10 40755199 N),(700,9,R 9 5094382 N),(200,10,R 10 40755199 N),(100,9,R 9 5094391 N),(800,10,R 10 40755199 N),(40,8,R 8 374572 N),(50,10,R 10 40755199 N),(10,9,R 9 5094391 N),(70,9,R 9 5094398 N),(9,9,R 9 5094391 N),(1,9,R 9 5094382 (F [1,8])),(8,9,R 9 5094327 N),(1,9,R 9 5094382 (F [1,8])),(1,9,R 9 2997239 (F [1,8])),(7,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,8])),(1,9,R 9 5094391 (F [1,8])),(1,9,R 9 2997174 (F [1,6,8,9,10,16,24,26,32])),(7000,9,R 9 5094327 N),(900,9,R 9 5094391 N),(90,9,R 9 5094327 N),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6,9])),(900,9,R 9 5094399 N),(90,9,R 9 5094335 N),(9,9,R 9 5094335 N),(1,9,R 9 5094382 (F [1,6,8,9,10,24])),(700,9,R 9 5094398 N),(90,9,R 9 5094327 N),(9,9,R 9 5094327 N),(1,9,R 9 5094326 (F [1,6,9])),(90,9,R 9 5094335 N),(9,9,R 9 5094335 N),(1,9,R 9 5094382 (F [1,6,8,9,10,24])),(60,9,R 9 5093806 N),(20,10,R 10 40755199 N),(9,9,R 9 5094335 N),(1,9,R 9 5094382 (F [1,6,8,9,10,24])),(8,10,R 10 40755199 N),(1,9,R 9 5094391 (F [1,6,9])),(1,9,R 9 5094326 (F [1,6,8,9,10,16,24,28,32])),(50000,10,R 4 3509 (X 38000 (R 6 9949 N) (X 1970 (R 6 9949 N) (X 72 (R 6 9949 N) (X 8858 (R 6 5852 N) (R 6 9949 N))))))] 9899789000 9899950000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_12 : PLift (items tier_T3b 13 [(9000,10,R 3 438 (X 6900 (R 7 79599 N) (X 1190 (R 7 79599 N) (R 7 79598 N)))),(900,9,R 9 5094391 N),(60,8,R 8 636726 N),(40,10,R 10 40755199 N),(7000,9,R 9 5094391 N),(2000,9,R 9 5094391 N),(400,8,R 8 636780 N),(500,9,R 9 5094399 N),(90,9,R 9 5094399 N),(9,9,R 9 5094399 N),(1,9,R 9 5093814 (F [1,6,8,9])),(6000,9,R 9 5094399 N),(1000,9,R 9 5094399 N),(800,9,R 9 5094399 N),(100,9,R 9 5094399 N),(80,10,R 10 40755199 N),(10,10,R 10 40755199 N),(7,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1])),(1,9,R 9 5094326 (F [1,6,8])),(1,9,R 9 5094327 (F [1,8])),(900,9,R 9 5094335 N),(90,9,R 9 5094391 N),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6,9])),(700,9,R 9 5094391 N),(90,9,R 9 5094391 N),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6])),(90,9,R 9 5094391 N),(9,9,R 9 5094327 N),(1,9,R 9 5094326 (F [1,6,9])),(70,9,R 9 5094327 N),(9,9,R 9 5094335 N),(1,9,R 9 5094326 (F [1,6])),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6,9])),(7,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6,9])),(1,9,R 9 5094382 (F [0,1,3,6,8,9,10,24])),(1,9,R 9 5094399 (F [1,6,8,9,10])),(6000,10,R 4 3509 (X 4900 (R 6 9949 N) (X 880 (R 6 9949 N) (R 6 9949 N)))),(800,9,R 9 5094334 N),(200,9,R 9 5094390 N),(700,9,R 9 5094327 N),(100,9,R 9 5094399 N),(90,9,R 9 5094399 N),(9,9,R 9 5094335 N),(1,9,R 9 5093814 (F [1,8])),(90,9,R 9 5094399 N),(9,10,R 10 40754687 N),(1,9,R 9 5094326 (F [1,6,8,9,10])),(700,9,R 9 5094334 N),(100,10,R 10 40755199 N),(70,9,R 9 5093814 N),(20,10,R 10 40755199 N),(10,9,R 9 5094391 N),(70,9,R 9 5094398 N),(9,9,R 9 5094335 N),(1,9,R 9 5094382 (F [1,8])),(8,9,R 9 5094327 N),(1,9,R 9 5094382 (F [1,8])),(1,9,R 9 2997239 (F [1,8])),(7,9,R 9 5094335 N),(1,9,R 9 5093814 (F [1,8])),(1,9,R 9 5094326 (F [1,6,8,9,16,32])),(1,9,R 9 2997174 (F [1,6,8,9,10,16,24,26,32])),(700,9,R 9 5094327 N),(90,9,R 9 5094391 N),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6,9])),(90,9,R 9 5094399 N),(9,9,R 9 5094399 N),(1,9,R 9 5094382 (F [1,6,8,9,10,24])),(70,9,R 9 5094398 N),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6,9])),(9,9,R 9 5094399 N),(1,9,R 9 5094382 (F [1,6,8,9,10,24])),(7,9,R 9 5093815 N),(1,9,R 9 5094326 (F [1,6,9])),(1,9,R 9 5094326 (F [1,6,8,9,10,16,24])),(1,9,R 9 5094327 (F [1,6,8,9,10,16,24])),(4000,9,R 9 5094334 N)] 9899950000 9899994000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_13 : PLift (items tier_T3b 13 [(1000,9,R 9 5094334 N),(900,10,R 3 438 (X 690 (R 7 79599 N) (X 116 (R 7 79599 N) (R 7 79598 N)))),(90,9,R 9 5094391 N),(9,9,R 9 5094335 N),(1,9,R 9 5093814 (F [1,6])),(700,9,R 9 5094391 N),(200,9,R 9 5094391 N),(40,8,R 8 636780 N),(50,9,R 9 5094399 N),(8,9,R 9 5094327 N),(1,9,R 9 5094390 (F [1])),(1,9,R 9 5094326 (F [1,6,8,9])),(600,9,R 9 5094399 N),(100,9,R 9 5094399 N),(80,10,R 10 40755199 N),(9,9,R 9 5094327 N),(1,9,R 9 5094318 (F [1,8])),(7,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1])),(1,9,R 9 5094318 (F [1,6,8,17])),(1,9,R 9 5094391 (F [1,8])),(90,9,R 9 5094335 N),(9,9,R 9 5094335 N),(1,9,R 9 5094326 (F [1,6,8,9])),(70,9,R 9 5094391 N),(9,9,R 9 5094335 N),(1,9,R 9 5094326 (F [1,6,9])),(9,9,R 9 5094399 N),(1,9,R 9 5094326 (F [1,6,8,9])),(7,9,R 9 5094335 N),(1,9,R 9 5094326 (F [1,6,9])),(1,9,R 9 5093814 (F [0,1,3,6,8,9,10,24])),(1,9,R 9 5094399 (F [1,3,6,8,9,10])),(600,9,R 9 5094399 N),(80,9,R 9 5094334 N),(20,9,R 9 5094334 N),(70,9,R 9 5094391 N),(10,10,R 10 40755199 N),(9,10,R 10 40755199 N),(1,9,R 9 5094326 (F [1,6,8,16])),(9,10,R 10 40755199 N),(1,9,R 9 5094326 (F [1,6,8,9,10])),(70,9,R 9 5094398 N),(9,9,R 9 5094335 N),(1,9,R 9 5094382 (F [1,8])),(8,9,R 9 5094391 N),(1,9,R 9 5094382 (F [1,8])),(1,9,R 9 5094326 (F [1,6,8,9,16,32])),(7,9,R 9 5094335 N),(1,9,R 9 5094326 (F [1,8])),(1,9,R 9 5094326 (F [1,6,8,9,16,32])),(1,9,R 9 2997174 (F [1,6,8,9,10,16,24,26,32])),(70,9,R 9 5094327 N),(9,9,R 9 5094335 N),(1,9,R 9 5094326 (F [1,6,8,9])),(9,9,R 9 5094399 N),(1,9,R 9 5094327 (F [1,6,9])),(7,9,R 9 5094327 N),(1,9,R 9 5094326 (F [1,6,8,9])),(1,9,R 9 5094326 (F [1,6,8,9,10,16,24])),(1,9,R 9 5094391 (F [1,6,8,9,10,16,24])),(400,9,R 9 5094334 N),(100,9,R 9 5094334 N),(60,9,R 9 5093814 N),(30,9,R 9 5094399 N),(9,10,R 10 40755199 N),(1,9,R 9 5094326 (F [1,6,8])),(70,9,R 9 5094391 N),(20,9,R 9 5094335 N),(8,9,R 9 5094391 N),(1,9,R 9 5094326 (F [1,6,9])),(1,9,R 9 5094326 (F [1,6,8,9])),(60,10,R 10 40755199 N),(10,10,R 10 40755199 N),(7,9,R 9 5094335 N),(1,9,R 9 5094382 (F [1,8])),(1,9,R 9 5094382 (F [1,6,8,17])),(1,9,R 9 5094326 (F [1,6,8,9,10,17,32])),(9,10,R 10 40754687 N),(1,9,R 9 5094326 (F [1,6,8,9])),(7,9,R 9 5094399 N),(1,9,R 9 2997174 (F [1,6,8,9,10]))] 9899994000 9899999798 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_14 : PLift (items tier_T3b 13 [(1,9,R 9 5094326 (F [0,1,3,6,8,9,10,24])),(1,9,R 9 5094335 (F [1,3,6,8,9,10,16,24])),(20,7,R 7 46821 N),(40,9,R 9 5094335 N),(9,10,R 10 40755199 N),(1,9,R 9 2997174 (F [1,6,8])),(7,9,R 9 5094399 N),(1,9,R 9 5094318 (F [1,6,8])),(1,9,R 9 2997174 (F [1,6,8,9,16])),(1,9,R 9 5094327 (F [1,6,8,9,16])),(7,9,R 9 5094335 N),(1,9,R 9 5094326 (F [1,8])),(1,9,R 9 5094382 (F [1,6,8,9,16,24,32])),(1,9,R 9 5094326 (F [1,6,8,9,10,16,24,26,32])),(7,9,R 9 5094335 N),(1,9,R 9 5094326 (F [1,6,8,9,10])),(1,9,R 9 5093814 (F [1,6,8,9,10,16,24,28])),(1,9,R 9 5094335 (F [1,6,8,9,10,16,24])),(40,9,R 9 5093815 N),(10,9,R 9 5094327 N),(7,9,R 9 5094399 N),(1,8,R 8 636798 (F [1,6,8,17])),(1,9,R 9 5094382 (F [1,6,8,17])),(1,9,R 9 5094398 (F [1,6,8])),(7,9,R 9 5094399 N),(1,9,R 9 5094318 (F [1,6,8])),(1,9,R 9 5094326 (F [1,6,8,9,16])),(1,9,R 9 5094326 (F [1,6,8,9,10,16,20,24,32])),(5,9,R 9 5094391 N),(1,9,R 9 5094382 (F [1,8])),(1,9,R 9 5094326 (F [1,6,8,17])),(1,9,R 9 2997247 (F [1,6,8])),(1,9,R 9 5094399 (F [1,3,4,6,8,9,10,16,17,32])),(1,9,R 9 5094391 (F [0,1,2,3,4,6,8,9,10,16,17,20,24,26,30,32])),(5,9,R 9 5094335 N),(1,9,R 9 2997166 (F [1,6,8])),(1,9,R 9 2997174 (F [1,6,8,9,16,32])),(1,9,R 9 5094335 (F [1,6,8,9,16])),(1,9,R 9 5094335 (F [1,4,6,8,9,10,16,17,20,24,26,32])),(1,9,R 9 2997247 (F [1,2,3,4,6,8,9,10,16,17,20,23,24,26,28,30,32,51])),(3,9,R 9 5094327 N),(1,9,R 9 5094326 (F [1,8])),(1,9,R 9 5094326 (F [1,6,8,16,17,20])),(1,9,R 9 5094399 (F [1,6,8,16,17])),(1,9,R 9 5094335 (F [0,1,2,3,4,6,8,9,10,11,16,17,20,26,32])),(1,9,R 9 2997183 (F [0,1,2,3,4,6,7,8,9,10,11,13,14,16,17,20,23,24,26,27,28,30,32,35,51])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,30,31,32,35,51])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,30,31,32,35,37,38,41,49,50,51])),(10000000,7,R 7 79597 N),(10000000,9,R 9 5094327 N),(10000000,8,R 8 636717 N),(3000000,8,R 8 636780 N),(6000000,9,R 9 5094335 N),(1000000,10,R 10 40755199 N),(10000000,9,R 9 5094391 N),(5000000,9,R 9 5094335 N),(400000,8,R 5 14189 (X 280000 (R 3 19 N) (R 3 19 N))),(600000,10,R 10 40755199 N),(1000000,8,R 8 636797 N),(800000,9,R 9 5094399 N),(100000,8,R 8 636789 N),(90000,9,R 9 5094399 N),(9000,9,R 9 5094399 N),(900,9,R 9 5094399 N),(90,9,R 9 5094399 N),(8,9,R 9 5094391 N),(1,9,R 9 5094327 (F [0])),(1,9,R 9 5094391 (F [0])),(1000000,9,R 9 5094383 N),(500000,8,R 3 374 (X 360000 (R 5 731 N) (X 39000 (R 5 1243 N) (X 990 (R 5 1243 N) (X 46 (R 5 1243 N) (R 5 722 N)))))),(100000,9,R 9 5094399 N),(100000,8,R 8 636789 N),(90000,9,R 9 2997247 N),(9000,9,R 9 5093815 N),(900,9,R 9 5093815 N)] 9899999798 9959799900 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_15 : PLift (items tier_T3b 13 [(90,9,R 9 5093815 N),(9,10,R 10 40754687 N),(1,9,R 9 5094327 (F [0])),(100000,9,R 9 5094398 N),(20000,8,R 8 636789 N),(40000,10,R 10 40755199 N),(10000,8,R 8 636789 N),(9000,9,R 9 5094391 N),(900,9,R 9 5093815 N),(90,9,R 9 5093815 N),(9,10,R 10 40754687 N),(1,9,R 9 5094327 (F [0])),(10000,9,R 9 5094334 N),(6000,10,R 10 40754687 N),(1000,8,R 8 636789 N),(900,9,R 9 5094391 N),(90,9,R 9 5093815 N),(9,10,R 10 40755199 N),(1,9,R 9 5094327 (F [0])),(1000,9,R 9 5094334 N),(600,9,R 9 5094399 N),(100,8,R 8 636789 N),(90,9,R 9 5094327 N),(9,10,R 10 40755199 N),(1,9,R 9 5094391 (F [0])),(100,9,R 9 5094334 N),(60,10,R 10 40754687 N),(10,8,R 8 636789 N),(8,9,R 9 5094327 N),(1,9,R 9 5094391 (F [0,7])),(1,9,R 9 5094391 (F [0,3,7])),(10,9,R 9 5094383 N),(6,10,R 10 40755199 N),(1,9,R 9 5094327 (F [0,3,7,11,13])),(1,9,R 9 5094399 (F [0,1,3,7,11,13])),(1,9,R 9 2997239 (F [0,1,2,3,6,7,8,10,11,13,17,25])),(1,9,R 9 5094399 (F [0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,17,25])),(5000000,7,R 7 79590 N),(4000000,9,R 9 5094391 N),(900000,9,R 9 5094391 N),(90000,9,R 9 5093815 N),(9000,9,R 9 5093815 N),(900,9,R 9 5094383 N),(90,9,R 9 5094383 N),(9,9,R 9 5094327 N),(1,9,R 9 5094326 (F [1,6,8,9,10])),(1000000,7,R 7 79596 N),(4000000,9,R 9 5094399 N),(900000,10,R 10 40755199 N),(90000,9,R 9 5094399 N),(9000,9,R 9 2997239 N),(900,9,R 9 2997239 N),(90,9,R 9 2997239 N),(8,9,R 9 2997175 N),(1,9,R 9 2997175 (F [0])),(1,9,R 9 5094391 (F [0])),(1000000,9,R 9 5093886 N),(600000,9,R 9 5094391 N),(100000,8,R 8 636797 N),(90000,9,R 9 5094327 N),(9000,9,R 9 5094327 N),(900,9,R 9 5094327 N),(90,9,R 9 5093815 N),(9,10,R 10 40751103 N),(1,9,R 9 5094391 (F [0])),(100000,9,R 9 5093886 N),(70000,9,R 9 5094391 N),(9000,9,R 9 5093879 N),(900,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,10,R 10 40755199 N),(1,9,R 9 5094391 (F [0])),(10000,9,R 9 5093886 N),(7000,9,R 9 5094391 N),(900,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,10,R 10 40755199 N),(1,9,R 9 5094391 (F [0])),(1000,9,R 9 5094390 N),(700,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,10,R 10 40755199 N),(1,9,R 9 5094326 (F [0,1,3,6,7,11])),(100,9,R 9 5094390 N)] 9959799900 9977999900 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_16 : PLift (items tier_T3b 13 [(70,9,R 9 5094327 N),(9,10,R 10 40755199 N),(1,9,R 9 5094326 (F [0,1,3,6,7,10,11])),(10,9,R 9 5094390 N),(6,9,R 9 5094398 N),(1,9,R 9 5094391 (F [0])),(1,9,R 9 5094326 (F [0,1,3,6,7,10,11,13])),(1,9,R 9 5094399 (F [0,1,3,4,7,11,12,13])),(1,9,R 9 5093815 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17])),(900000,10,R 10 40755199 N),(90000,9,R 9 5094399 N),(9000,9,R 9 5094391 N),(900,9,R 9 5093879 N),(90,9,R 9 5093879 N),(9,9,R 9 5093887 N),(1,9,R 9 5094391 (F [1,6,9])),(500000,9,R 9 5093887 N),(90000,9,R 9 5094399 N),(9000,9,R 9 5094391 N),(900,9,R 9 5094391 N),(90,9,R 9 2997239 N),(8,9,R 9 5094327 N),(1,9,R 9 5094327 (F [0])),(1,9,R 9 5094391 (F [0])),(100000,9,R 9 5094326 N),(70000,9,R 9 5094391 N),(9000,9,R 9 5094327 N),(900,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,9,R 9 5094399 N),(1,9,R 9 5094391 (F [0])),(10000,9,R 9 5094390 N),(7000,9,R 9 5094327 N),(900,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,10,R 10 40755199 N),(1,9,R 9 5094391 (F [0])),(1000,9,R 9 5094390 N),(700,9,R 9 5093879 N),(90,9,R 9 5093815 N),(9,9,R 9 5094399 N),(1,9,R 9 5094391 (F [0])),(100,9,R 9 5093878 N),(70,9,R 9 5094327 N),(9,10,R 10 40755199 N),(1,9,R 9 5094391 (F [0])),(10,9,R 9 5094390 N),(7,10,R 10 40755199 N),(1,9,R 9 5094399 (F [0])),(1,9,R 9 5094399 (F [0,1,3,4,7,11,12])),(1,9,R 9 5094326 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(90000,9,R 9 5094391 N),(9000,9,R 9 5094391 N),(900,9,R 9 5094391 N),(90,9,R 9 5093879 N),(9,9,R 9 5094391 N),(1,9,R 9 5094391 (F [1,6,9])),(50000,9,R 9 2997239 N),(9000,9,R 9 5094399 N),(900,9,R 9 5094391 N),(90,9,R 9 5094391 N),(8,9,R 9 5094327 N),(1,9,R 9 5094327 (F [0])),(1,9,R 9 5094391 (F [0])),(10000,9,R 9 5093878 N),(7000,9,R 9 5094327 N),(900,9,R 9 5094327 N),(90,9,R 9 5093815 N),(9,9,R 9 5094399 N),(1,9,R 9 5094391 (F [0])),(1000,9,R 9 5093878 N),(700,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,10,R 10 40751103 N),(1,9,R 9 5094391 (F [0])),(100,9,R 9 5093878 N),(70,9,R 9 5094327 N),(9,10,R 10 40755199 N),(1,9,R 9 5094391 (F [0])),(10,9,R 9 5094390 N),(7,10,R 10 40755199 N),(1,9,R 9 5094399 (F [0]))] 9977999900 9979979998 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_17 : PLift (items tier_T3b 13 [(1,9,R 9 5094399 (F [0,1,3,4,7,11,12])),(1,9,R 9 5094326 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(9000,9,R 9 5093879 N),(900,9,R 9 5093879 N),(90,9,R 9 5093879 N),(9,9,R 9 5094391 N),(1,9,R 9 5094391 (F [1,6,9])),(5000,9,R 9 5093815 N),(900,9,R 9 5094391 N),(90,9,R 9 5094391 N),(8,9,R 9 5094327 N),(1,9,R 9 5094327 (F [0])),(1,9,R 9 5094391 (F [0])),(1000,9,R 9 5093814 N),(700,9,R 9 2997175 N),(90,9,R 9 5093815 N),(9,10,R 10 40751103 N),(1,9,R 9 5094391 (F [0])),(100,9,R 9 5093878 N),(70,9,R 9 5094327 N),(9,10,R 10 40755199 N),(1,9,R 9 5094391 (F [0])),(10,9,R 9 5093878 N),(7,10,R 10 40755199 N),(1,9,R 9 5094399 (F [0])),(1,9,R 9 5094399 (F [0,1,3,4,7,11,12])),(1,9,R 9 5094326 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(900,9,R 9 5094327 N),(90,9,R 9 5093879 N),(9,9,R 9 5094391 N),(1,9,R 9 5094391 (F [1,6,9])),(500,9,R 9 5093815 N),(90,9,R 9 5094391 N),(8,9,R 9 5094327 N),(1,9,R 9 5094327 (F [0])),(1,9,R 9 5094391 (F [0])),(100,9,R 9 5093814 N),(70,9,R 9 2997175 N),(9,10,R 10 40755199 N),(1,9,R 9 5094391 (F [0])),(10,9,R 9 5093878 N),(7,10,R 10 40755199 N),(1,9,R 9 5094399 (F [0])),(1,9,R 9 5094399 (F [0,1,3,4,7,11,12])),(1,9,R 9 5094326 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(90,9,R 9 5094327 N),(9,9,R 9 5094335 N),(1,9,R 9 5094391 (F [1,6,9])),(50,9,R 9 5093815 N),(8,9,R 9 5094327 N),(1,9,R 9 5094327 (F [0])),(1,9,R 9 5094391 (F [0])),(10,9,R 9 5093814 N),(7,10,R 10 40755199 N),(1,9,R 9 5094399 (F [0])),(1,9,R 9 5094399 (F [0,1,3,4,7,11,12])),(1,9,R 9 5094326 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(9,9,R 9 5094399 N),(1,9,R 9 5094382 (F [0,1,3,6,7,8,9,10,24])),(5,10,R 10 40755199 N),(1,9,R 9 5094326 (F [0,1,3,6,7,11,13])),(1,9,R 9 5094399 (F [0,1,2,3,7,11,12,13])),(1,9,R 9 5094327 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,17])),(1,9,R 9 5094399 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,21,22,25])),(1,9,R 9 5093887 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,27,30,31,50])),(4000000,8,R 8 636726 N),(3000000,9,R 9 5094399 N),(600000,8,R 3 374 (X 590000 (R 5 1243 N) (R 5 1243 N))),(300000,9,R 9 5094399 N),(20000,7,R 7 46821 N),(70000,9,R 9 5094399 N),(9000,9,R 9 5094399 N),(900,9,R 9 5094399 N),(90,9,R 9 5094399 N)] 9979979998 9987999990 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_18 : PLift (items tier_T3b 13 [(9,10,R 10 40751103 N),(1,9,R 9 5094326 (F [0,1,3,6,8,9,10,16,24])),(800000,9,R 9 5094327 N),(100000,9,R 9 5094335 N),(20000,7,R 7 79068 N),(70000,9,R 9 5094399 N),(9000,9,R 9 5093887 N),(900,9,R 9 5094391 N),(90,9,R 9 5094391 N),(9,9,R 9 5094391 N),(1,9,R 9 5094382 (F [1,6,8,9,10,16,24])),(600000,9,R 9 5094398 N),(100000,9,R 9 5094398 N),(30000,7,R 7 79589 N),(60000,9,R 9 5094399 N),(9000,9,R 9 5094335 N),(900,9,R 9 5094391 N),(90,9,R 9 5094391 N),(9,9,R 9 5093887 N),(1,9,R 9 5094326 (F [0,1,6,8,9,10,24])),(20000,7,R 7 79068 N),(70000,10,R 10 40755199 N),(9000,9,R 9 5094399 N),(900,9,R 9 5094335 N),(90,9,R 9 5094391 N),(9,9,R 9 5094335 N),(1,9,R 9 5094382 (F [1,6,8,9,10,16,24])),(20000,7,R 7 79597 N),(50000,10,R 10 40755199 N),(3000,7,R 5 14052 (X 2200 (R 2 2 N) (R 2 2 N))),(6000,9,R 9 5094399 N),(900,9,R 9 5094335 N),(90,9,R 9 5094335 N),(9,9,R 9 5094399 N),(1,9,R 9 5094391 (F [1,6,9])),(2000,7,R 7 79068 N),(7000,10,R 10 40755199 N),(900,9,R 9 5094399 N),(90,9,R 9 5094335 N),(9,9,R 9 5093887 N),(1,9,R 9 5094382 (F [1,6,8,9,10,16,24])),(7000,10,R 10 40755199 N),(300,7,R 6 79588 (X 250 (R 1 0 N) (R 1 0 N))),(600,9,R 9 5093887 N),(90,9,R 9 5094335 N),(9,9,R 9 5094399 N),(1,9,R 9 5094326 (F [0,1,6,8,9,10,24])),(200,7,R 7 79068 N),(700,10,R 10 40755199 N),(90,9,R 9 5094399 N),(9,9,R 9 5094399 N),(1,9,R 9 5093814 (F [1,6,8,9,10,16,24])),(700,10,R 10 40755199 N),(30,7,R 6 79588 (X 26 (R 1 0 N) (R 1 0 N))),(60,9,R 9 5094399 N),(9,10,R 10 40754687 N),(1,9,R 9 5094326 (F [0,1,3,6,8,9,10,24])),(20,7,R 7 79068 N),(70,10,R 10 40755199 N),(9,10,R 10 40755199 N),(1,9,R 9 2997174 (F [1,6,8,9,10,16,24])),(70,10,R 10 40755199 N),(8,9,R 9 5094327 N),(1,9,R 9 5093879 (F [1,6])),(1,9,R 9 5093870 (F [0,1,3,6,7,8,9,10,16,24])),(8,9,R 9 5093879 N),(1,9,R 9 5094318 (F [1,6,8,9,10,16,24])),(1,9,R 9 5094326 (F [1,6,8,9,10,16,18,24,28])),(6,9,R 9 5093815 N),(1,9,R 9 5094391 (F [1,6])),(1,9,R 9 5094326 (F [0,1,3,6,7,8,9,10,16,20,24])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,8,9,10,12,15,16,18,21,24])),(1,9,R 9 5094399 (F [0,1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,19,20,21,23,24,28,30,31])),(2000000,9,R 9 2996663 N),(1000000,7,R 7 79599 N),(900000,9,R 9 5093823 N),(60000,9,R 9 2996654 N),(40000,10,R 10 40751103 N),(1000000,9,R 9 5093886 N),(500000,9,R 9 5093879 N),(80000,9,R 9 5093815 N)] 9987999990 9995580000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_19 : PLift (items tier_T3b 13 [(20000,9,R 9 5094399 N),(100000,8,R 8 636797 N),(90000,9,R 9 5093823 N),(9000,9,R 9 5093879 N),(900,9,R 9 5093815 N),(90,9,R 9 5093815 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(100000,9,R 9 5094390 N),(40000,9,R 9 5093814 N),(20000,10,R 10 40755199 N),(10000,8,R 1 4 (R 7 79591 N)),(9000,9,R 9 5093823 N),(900,9,R 9 5094391 N),(90,9,R 9 5093815 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(10000,9,R 9 5093878 N),(6000,10,R 10 40755199 N),(1000,8,R 1 4 (R 7 79591 N)),(900,9,R 9 5094335 N),(90,9,R 9 5094391 N),(9,10,R 10 40755199 N),(1,9,R 9 5093879 (F [0])),(1000,9,R 9 5093878 N),(600,10,R 10 40755199 N),(100,8,R 1 4 (R 7 79591 N)),(90,9,R 9 5094335 N),(8,9,R 9 5093879 N),(1,9,R 9 5093814 (F [0,3,7,11,13])),(1,9,R 9 5094382 (F [0,1,3,6,7,11,13])),(100,9,R 9 5093878 N),(20,8,R 8 636726 N),(40,10,R 10 40755199 N),(10,8,R 8 636725 N),(8,9,R 9 5094335 N),(1,9,R 9 5093814 (F [0,3,7,11,13])),(1,9,R 9 5093814 (F [0,1,3,6,7,10,11,13])),(10,9,R 9 5093886 N),(5,10,R 10 40751103 N),(1,9,R 9 5094382 (F [0,3,7,11,13])),(1,9,R 9 5093815 (F [0,3,7,11,13])),(1,9,R 9 5093814 (F [0,1,2,3,6,7,8,10,11,13,17,25])),(1,9,R 9 5093887 (F [0,1,2,3,6,7,10,11,13,17,25])),(1,9,R 9 5093887 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,17,25])),(900000,9,R 9 5093815 N),(90000,9,R 9 5093815 N),(9000,9,R 9 5093815 N),(900,9,R 9 5093815 N),(90,9,R 9 5093815 N),(9,9,R 9 5093879 N),(1,9,R 9 2996663 (F [1,6,9])),(500000,9,R 9 5093822 N),(90000,9,R 9 5093815 N),(9000,9,R 9 2996663 N),(900,9,R 9 2996663 N),(90,9,R 9 2996663 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(100000,9,R 9 5094318 N),(60000,9,R 9 5094326 N),(20000,10,R 10 40751103 N),(10000,9,R 9 5094382 N),(6000,9,R 9 5093814 N),(2000,10,R 10 40751103 N),(1000,9,R 9 5094382 N),(600,9,R 9 5093814 N),(200,10,R 10 40751103 N),(100,9,R 9 5094382 N),(60,9,R 9 5093814 N),(20,10,R 10 40751103 N),(10,9,R 9 5094382 N),(7,9,R 9 5094399 N),(1,9,R 9 5093879 (F [0])),(1,9,R 9 5093823 (F [0,1,3,4,7,11,12])),(1,9,R 9 5093870 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(90000,9,R 9 5094398 N),(9000,9,R 9 5093815 N),(900,9,R 9 5093815 N),(90,9,R 9 2996663 N),(9,9,R 9 5093815 N),(1,9,R 9 2996662 (F [0,1,6,8,9,10])),(50000,9,R 9 5093886 N)] 9995580000 9997950000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_20 : PLift (items tier_T3b 13 [(9000,9,R 9 5093815 N),(900,9,R 9 5093815 N),(90,9,R 9 5093815 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(10000,9,R 9 5093806 N),(6000,9,R 9 5093814 N),(2000,10,R 10 40751103 N),(1000,9,R 9 5093870 N),(600,9,R 9 5093814 N),(200,10,R 10 40751103 N),(100,9,R 9 5093870 N),(60,9,R 9 5093814 N),(20,10,R 10 40751103 N),(10,9,R 9 5094382 N),(7,9,R 9 5094399 N),(1,9,R 9 5093879 (F [0])),(1,9,R 9 5093823 (F [0,1,3,4,7,11,12])),(1,9,R 9 5093870 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(9000,9,R 9 5093886 N),(900,9,R 9 5094398 N),(90,9,R 9 5094398 N),(9,9,R 9 5093815 N),(1,9,R 9 5094326 (F [1,6,8,9,10])),(5000,9,R 9 5093822 N),(900,9,R 9 5093815 N),(90,9,R 9 5093815 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(1000,9,R 9 5093806 N),(600,9,R 9 5093814 N),(200,10,R 10 40751103 N),(100,9,R 9 5093870 N),(60,9,R 9 5093814 N),(20,10,R 10 40751103 N),(10,9,R 9 5093870 N),(7,9,R 9 5094399 N),(1,9,R 9 5094327 (F [0])),(1,9,R 9 5093823 (F [0,1,3,4,7,11,12])),(1,9,R 9 5093870 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(900,9,R 9 5093886 N),(90,9,R 9 5094398 N),(9,9,R 9 5093815 N),(1,9,R 9 5094326 (F [1,6,8,9,10])),(500,9,R 9 5093822 N),(90,9,R 9 5093815 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(100,9,R 9 5093806 N),(60,9,R 9 5093814 N),(20,10,R 10 40751103 N),(10,9,R 9 5093870 N),(7,9,R 9 5094399 N),(1,9,R 9 5094327 (F [0])),(1,9,R 9 5093823 (F [0,1,3,4,7,11,12])),(1,9,R 9 2996718 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(90,9,R 9 5093886 N),(9,9,R 9 5093815 N),(1,9,R 9 2996662 (F [0,1,6,8,9,10])),(50,9,R 9 5093822 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(10,9,R 9 5093806 N),(7,10,R 10 40754687 N),(1,9,R 9 5093879 (F [0])),(1,9,R 9 5094391 (F [0,1,3,4,7,11,12])),(1,9,R 9 2996718 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(9,9,R 9 5093879 N),(1,9,R 9 5093814 (F [0,1,6,8,9,10])),(5,9,R 9 5094399 N),(1,9,R 9 5093815 (F [0])),(1,9,R 9 5093887 (F [0,1,2,3,7,11,13])),(1,9,R 9 2996662 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(1,9,R 9 2996735 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,21,22,25])),(1,9,R 9 5094399 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,24,25,30,31,50])),(700000,9,R 9 5094391 N),(90000,9,R 9 5093887 N)] 9997950000 9998790000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_21 : PLift (items tier_T3b 13 [(9000,9,R 9 5094335 N),(900,9,R 9 5094391 N),(90,9,R 9 5093879 N),(9,9,R 9 5093887 N),(1,9,R 9 5093814 (F [0,1,6,8,9,10])),(90000,9,R 9 5094335 N),(9000,9,R 9 5094327 N),(900,9,R 9 5093815 N),(90,9,R 9 5093815 N),(9,9,R 9 5093815 N),(1,9,R 9 5093806 (F [1,6,8,9,10,16,24])),(70000,9,R 9 5093815 N),(9000,9,R 9 5093815 N),(900,9,R 9 5093815 N),(90,9,R 9 5093815 N),(9,9,R 9 5094327 N),(1,9,R 9 5094326 (F [1,6,8,9,10])),(9000,9,R 9 5093887 N),(900,9,R 9 5094327 N),(90,9,R 9 5093815 N),(9,9,R 9 5094327 N),(1,9,R 9 5094318 (F [1,6,8,9,10,16,24])),(7000,9,R 9 5093815 N),(900,9,R 9 5093815 N),(90,9,R 9 5093815 N),(9,9,R 9 5093879 N),(1,9,R 9 2996662 (F [0,1,6,8,9,10])),(900,9,R 9 5093887 N),(90,9,R 9 5094327 N),(9,9,R 9 5093879 N),(1,9,R 9 5094318 (F [1,6,8,9,10,16,24])),(700,9,R 9 5093815 N),(90,9,R 9 5093815 N),(9,9,R 9 5093879 N),(1,9,R 9 5093814 (F [0,1,6,8,9,10])),(90,9,R 9 5093887 N),(9,9,R 9 5093879 N),(1,9,R 9 5093870 (F [1,6,8,9,10,16,24])),(70,9,R 9 5093815 N),(9,9,R 9 5094391 N),(1,9,R 9 5093814 (F [0,1,6,8,9,10])),(9,10,R 10 40751103 N),(1,9,R 9 2996662 (F [1,6,8,9,10,16,24])),(7,9,R 9 5094391 N),(1,9,R 9 5094391 (F [1,6,8,9])),(1,9,R 9 5094399 (F [0,1,2,3,4,6,8,9,10,12,15,16,18,21])),(1,9,R 9 5093887 (F [0,1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,19,21,24,30,31])),(200000,9,R 9 2996662 N),(200000,9,R 9 5093887 N),(100000,9,R 9 5093870 N),(60000,9,R 9 5094399 N),(10000,8,R 8 636788 N),(9000,9,R 9 5093815 N),(900,9,R 9 5093815 N),(90,9,R 9 2996663 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(10000,9,R 9 5093814 N),(6000,9,R 9 5093887 N),(1000,8,R 8 636788 N),(900,9,R 9 5093815 N),(90,9,R 9 5093815 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(1000,9,R 9 5093814 N),(600,9,R 9 5093887 N),(100,8,R 8 636788 N),(90,9,R 9 5093815 N),(9,10,R 10 40751103 N),(1,9,R 9 5094327 (F [0])),(100,9,R 9 5093814 N),(60,9,R 9 5093887 N),(10,8,R 1 4 (R 7 79591 N)),(8,9,R 9 2996663 N),(1,9,R 9 5094326 (F [0,3,7,11])),(1,9,R 9 5094326 (F [0,1,3,7,11,13])),(10,9,R 9 5093878 N),(6,9,R 9 5094399 N),(1,9,R 9 2996662 (F [0,1,3,6,7,11,13,25])),(1,9,R 9 5093879 (F [0,3,7,11,13])),(1,9,R 9 5094399 (F [0,1,2,3,6,7,10,11,13])),(1,9,R 9 5094399 (F [0,1,2,3,4,6,7,8,10,11,12,13,17,25])),(100000,10,R 10 40751103 N),(50000,9,R 9 5093878 N)] 9998790000 9999750000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_22 : PLift (items tier_T3b 13 [(9000,9,R 9 2996663 N),(900,9,R 9 2996663 N),(90,9,R 9 2996663 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(10000,9,R 9 5093806 N),(6000,9,R 9 5093814 N),(2000,10,R 10 40754687 N),(1000,9,R 9 5093870 N),(600,9,R 9 5093814 N),(200,10,R 10 40751103 N),(100,9,R 9 5093870 N),(60,9,R 9 5093814 N),(20,10,R 10 40751103 N),(10,9,R 9 5093870 N),(7,9,R 9 5093887 N),(1,9,R 9 5093879 (F [0])),(1,9,R 9 5094391 (F [0,1,3,4,7,11,12])),(1,9,R 9 5094326 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17])),(9000,9,R 9 5093886 N),(900,9,R 9 5094383 N),(20,7,R 7 79580 N),(80,10,R 10 40755199 N),(5000,9,R 9 5094334 N),(900,9,R 9 2996663 N),(90,9,R 9 2996663 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(1000,9,R 9 5093806 N),(800,10,R 10 40755199 N),(100,9,R 9 5093870 N),(20,8,R 8 636716 N),(60,10,R 10 40755199 N),(10,9,R 9 5093870 N),(7,9,R 9 5093887 N),(1,9,R 9 5094327 (F [0])),(1,9,R 9 5093879 (F [0,1,3,4,7,11,12])),(1,9,R 9 5093879 (F [0,1,2,3,4,5,6,7,10,11,12])),(800,9,R 9 5093870 N),(200,10,R 10 40755199 N),(500,9,R 9 5093878 N),(90,9,R 9 2996663 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(100,9,R 9 5093806 N),(80,10,R 10 40755199 N),(10,9,R 9 5093870 N),(7,9,R 9 5093887 N),(1,9,R 9 5093815 (F [0])),(1,9,R 9 5093879 (F [0,1,3,4,7,11,12])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,10,11,12])),(80,9,R 9 5093870 N),(20,10,R 10 40755199 N),(50,9,R 9 5093878 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(10,9,R 9 5093806 N),(7,9,R 9 5094399 N),(1,9,R 9 5094327 (F [0])),(1,9,R 9 5093879 (F [0,1,3,4,7,11,12])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,10,11,12])),(9,9,R 9 5094327 N),(1,9,R 9 2996662 (F [0,1,6,8,9,10])),(5,9,R 9 5093887 N),(1,9,R 9 5093815 (F [0])),(1,9,R 9 5094335 (F [0,1,2,3,7,11,13])),(1,9,R 9 2996662 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(1,9,R 9 2996735 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,21,22,25])),(1,9,R 9 5093887 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,24,25,30,31,50])),(70000,9,R 9 5093815 N),(9000,9,R 9 5093879 N),(900,9,R 9 5093879 N),(90,9,R 9 5093879 N),(9,9,R 9 5093887 N),(1,9,R 9 5093814 (F [0,1,6,8,9,10])),(9000,9,R 9 5094327 N),(900,9,R 9 5093815 N),(90,9,R 9 5093815 N)] 9999750000 9999889990 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_23 : PLift (items tier_T3b 13 [(9,9,R 9 5093815 N),(1,9,R 9 5093806 (F [1,6,8,9,10,16,24])),(7000,9,R 9 5094398 N),(900,9,R 9 2996663 N),(90,9,R 9 5094383 N),(9,9,R 9 5093815 N),(1,9,R 9 5093814 (F [1,6,8,9,10])),(900,9,R 9 5093879 N),(90,9,R 9 5093815 N),(9,9,R 9 5093815 N),(1,9,R 9 5093806 (F [1,6,8,9,10,16,24])),(700,9,R 9 5094398 N),(90,9,R 9 2996663 N),(9,9,R 9 5093815 N),(1,9,R 9 5094326 (F [1,6,8,9,10])),(90,9,R 9 5093879 N),(9,9,R 9 5093815 N),(1,9,R 9 5093806 (F [1,6,8,9,10,16,24])),(70,9,R 9 5094398 N),(9,9,R 9 5093815 N),(1,9,R 9 2996662 (F [0,1,6,8,9,10])),(9,9,R 9 5093887 N),(1,9,R 9 2996662 (F [1,6,8,9,10,16,24])),(7,9,R 9 5093815 N),(1,9,R 9 5093814 (F [0,1,6,8,9,10])),(1,9,R 9 5093887 (F [0,1,4,6,8,9,10,12,16])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,19,21,24,30,31])),(20000,9,R 9 2996718 N),(20000,9,R 9 5093879 N),(10000,8,R 3 374 (X 9800 (R 5 1243 N) (R 5 1243 N))),(6000,9,R 9 5093887 N),(1000,8,R 8 636724 N),(900,9,R 9 2996663 N),(90,9,R 9 2996663 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(1000,9,R 9 5093814 N),(600,9,R 9 5094335 N),(100,8,R 8 636724 N),(90,9,R 9 2996663 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(100,9,R 9 5093814 N),(60,9,R 9 5094335 N),(10,8,R 1 4 (R 7 79591 N)),(9,10,R 10 40751103 N),(1,9,R 9 5093879 (F [0])),(10,9,R 9 5093814 N),(6,9,R 9 5094335 N),(1,9,R 9 5094326 (F [0,3,7,11,13])),(1,9,R 9 5093815 (F [0,3,7,11,13])),(1,9,R 9 5094326 (F [0,1,2,3,6,7,8,9,10,11,13,17,25])),(1,9,R 9 5093887 (F [0,1,2,3,4,6,7,10,11,12,13,17])),(10000,10,R 10 40751103 N),(5000,9,R 9 5093878 N),(900,9,R 9 2996663 N),(90,9,R 9 2996663 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(1000,9,R 9 5093806 N),(600,9,R 9 5093814 N),(200,10,R 10 40754687 N),(100,9,R 9 5093870 N),(20,8,R 8 636716 N),(60,10,R 10 40755199 N),(10,9,R 9 5093870 N),(7,9,R 9 5093887 N),(1,9,R 9 5094327 (F [0])),(1,9,R 9 5094391 (F [0,1,3,4,7,11,12])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,10,11,12])),(900,9,R 9 5093886 N),(90,9,R 9 5094398 N),(9,9,R 9 5093815 N),(1,9,R 9 5094326 (F [1,6,8,9,10])),(500,9,R 9 5094334 N),(90,9,R 9 2996663 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(100,9,R 9 5093806 N),(80,10,R 10 40755199 N),(10,9,R 9 5093870 N),(7,9,R 9 5093887 N),(1,9,R 9 5093815 (F [0])),(1,9,R 9 5093879 (F [0,1,3,4,7,11,12]))] 9999889990 9999979799 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_24 : PLift (items tier_T3b 13 [(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,10,11,12])),(80,9,R 9 5093870 N),(20,10,R 10 40755199 N),(50,9,R 9 5093878 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(10,9,R 9 5093806 N),(7,9,R 9 5094399 N),(1,9,R 9 5094327 (F [0])),(1,9,R 9 5093879 (F [0,1,3,4,7,11,12])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,10,11,12])),(9,9,R 9 5094327 N),(1,9,R 9 5093814 (F [0,1,6,8,9,10])),(5,9,R 9 5093887 N),(1,9,R 9 5093815 (F [0])),(1,9,R 9 5094335 (F [0,1,2,3,7,11,13])),(1,9,R 9 2996662 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(1,9,R 9 2996735 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,21,22,25])),(1,9,R 9 5093887 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,24,25,30,31,50])),(7000,9,R 9 5093815 N),(900,9,R 9 5093879 N),(90,9,R 9 5093879 N),(9,9,R 9 5094335 N),(1,9,R 9 2996662 (F [0,1,6,8,9,10])),(900,9,R 9 5093815 N),(90,9,R 9 5093815 N),(9,9,R 9 5093815 N),(1,9,R 9 5093806 (F [1,6,8,9,10,16,24])),(700,9,R 9 5094398 N),(90,9,R 9 5094383 N),(9,9,R 9 5093815 N),(1,9,R 9 5094326 (F [1,6,8,9,10])),(90,9,R 9 5094327 N),(9,9,R 9 5094327 N),(1,9,R 9 5093806 (F [1,6,8,9,10,16,24])),(70,9,R 9 5093886 N),(9,9,R 9 5093815 N),(1,9,R 9 2996662 (F [0,1,6,8,9,10])),(9,9,R 9 5094335 N),(1,9,R 9 2996662 (F [1,6,8,9,10,16,24])),(7,9,R 9 5093815 N),(1,9,R 9 5093814 (F [0,1,6,8,9,10])),(1,9,R 9 5094399 (F [0,1,4,6,8,9,10,12,16])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,19,21,24,30,31])),(2000,9,R 9 5094318 N),(2000,9,R 9 5093879 N),(1000,8,R 3 374 (X 980 (R 5 1243 N) (R 5 1243 N))),(600,9,R 9 5094335 N),(100,8,R 8 636724 N),(90,9,R 9 2996663 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(100,9,R 9 5093814 N),(60,9,R 9 5094391 N),(10,8,R 8 636788 N),(9,10,R 10 40751103 N),(1,9,R 9 5094327 (F [0])),(10,9,R 9 5093814 N),(6,9,R 9 5093823 N),(1,9,R 9 5093814 (F [0,3,7,11,13])),(1,9,R 9 5093814 (F [0,1,2,3,6,7,10,11,13,25])),(1,9,R 9 5093814 (F [0,1,2,3,6,7,8,9,10,11,13,17,25])),(1,9,R 9 5093887 (F [0,1,2,3,4,6,7,10,11,12,13,17])),(1000,10,R 10 40751103 N),(500,9,R 9 5093878 N),(90,9,R 9 2996663 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(100,9,R 9 5093806 N),(60,9,R 9 5093814 N),(20,10,R 10 40754687 N),(10,9,R 9 5093870 N),(7,9,R 9 5093887 N),(1,9,R 9 5094327 (F [0])),(1,9,R 9 5093879 (F [0,1,3,4,7,11,12])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,10,11,12])),(90,9,R 9 5093886 N)] 9999979799 9999997890 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_25 : PLift (items tier_T3b 13 [(9,9,R 9 5093815 N),(1,9,R 9 2996662 (F [0,1,6,8,9,10])),(50,9,R 9 5094334 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(10,9,R 9 5093806 N),(7,9,R 9 5093887 N),(1,9,R 9 5094327 (F [0])),(1,9,R 9 5093879 (F [0,1,3,4,7,11,12])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,10,11,12])),(9,9,R 9 5094327 N),(1,9,R 9 2996662 (F [0,1,6,8,9,10])),(5,9,R 9 5093887 N),(1,9,R 9 5093815 (F [0])),(1,9,R 9 5094335 (F [0,1,2,3,7,11,13])),(1,9,R 9 2996662 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(1,9,R 9 2996735 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,21,22,25])),(1,9,R 9 5093887 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,24,25,30,31,50])),(700,9,R 9 5093815 N),(90,9,R 9 5094327 N),(9,9,R 9 5094391 N),(1,9,R 9 2996662 (F [0,1,6,8,9,10])),(90,9,R 9 5093815 N),(9,9,R 9 5093815 N),(1,9,R 9 5093806 (F [1,6,8,9,10,16,24])),(70,9,R 9 5093886 N),(9,9,R 9 5093815 N),(1,9,R 9 5094326 (F [1,6,8,9,10])),(9,9,R 9 5093879 N),(1,9,R 9 5094382 (F [1,6,8,9,10,16,24])),(7,9,R 9 5093815 N),(1,9,R 9 5093814 (F [0,1,6,8,9,10])),(1,9,R 9 5093887 (F [0,1,4,6,8,9,10,12,16])),(1,9,R 9 5093814 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,14,15,16,17,18,19,21,23,24,26,28,30,31])),(200,9,R 9 5094318 N),(200,9,R 9 5093879 N),(100,9,R 9 5093806 N),(60,9,R 9 5094335 N),(10,8,R 8 636788 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(10,9,R 9 5093814 N),(6,9,R 9 5093823 N),(1,9,R 9 5093814 (F [0,3,7,11,13])),(1,9,R 9 5093814 (F [0,1,2,3,6,7,10,11,13,25])),(1,9,R 9 5093814 (F [0,1,2,3,6,7,8,9,10,11,13,17,25])),(1,9,R 9 5093887 (F [0,1,2,3,4,6,7,10,11,12,13,17])),(100,10,R 10 40751103 N),(50,9,R 9 5093878 N),(9,10,R 10 40751103 N),(1,9,R 9 5093815 (F [0])),(10,9,R 9 5093806 N),(7,9,R 9 5094399 N),(1,9,R 9 5093879 (F [0])),(1,9,R 9 5093879 (F [0,1,3,4,7,11,12])),(1,9,R 9 2996718 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(9,9,R 9 5093879 N),(1,9,R 9 5093814 (F [0,1,6,8,9,10])),(5,10,R 10 40755135 N),(1,9,R 9 5093815 (F [0])),(1,9,R 9 5093887 (F [0,1,2,3,7,11,13])),(1,9,R 9 2996662 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(1,9,R 9 2996735 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,21,22,25])),(1,9,R 9 5094399 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,24,25,30,31,50])),(70,9,R 9 5093815 N),(9,9,R 9 5094335 N),(1,9,R 9 2996662 (F [0,1,6,8,9,10])),(9,9,R 9 5093879 N),(1,9,R 9 5093870 (F [1,6,8,9,10,16,24])),(7,9,R 9 5093815 N),(1,9,R 9 5093814 (F [0,1,6,8,9,10]))] 9999997890 9999999898 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3b_26 : PLift (items tier_T3b 13 [(1,9,R 9 5093887 (F [0,1,4,6,8,9,10,12,16])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,8,9,10,12,15,16,18,19,21,24,30,31])),(20,9,R 9 5094318 N),(20,9,R 9 5093879 N),(10,9,R 9 5093806 N),(6,9,R 9 5093887 N),(1,9,R 9 5094326 (F [0,3,7,11,13])),(1,9,R 9 5093814 (F [0,1,2,3,6,7,10,11,13,25])),(1,9,R 9 5093814 (F [0,1,2,3,6,7,8,9,10,11,13,17,25])),(1,9,R 9 5093887 (F [0,1,2,3,4,6,7,10,11,12,13,17])),(10,10,R 10 40751103 N),(5,9,R 9 5094399 N),(1,9,R 9 5093815 (F [0])),(1,9,R 9 5094399 (F [0,1,2,3,7,11,13])),(1,9,R 9 2996662 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,25])),(1,9,R 9 2996735 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,21,22,25])),(1,9,R 9 2997174 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,34,35,37,50])),(7,9,R 9 5094335 N),(1,9,R 9 5093814 (F [0,1,6,8,9,10])),(1,9,R 9 5094391 (F [0,1,2,3,4,6,7,8,9,10,11,12,15,16,18,24])),(1,9,R 9 5093879 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,18,19,21,23,24,28,30,31])),(2,9,R 9 2996718 N),(1,8,R 8 636726 (F [0,3,7,11,13,25])),(1,9,R 9 2996662 (F [0,3,7,11,13])),(1,9,R 9 5093814 (F [0,1,2,3,6,7,10,11,13,17,25])),(1,9,R 9 5094326 (F [0,1,2,3,4,6,7,8,9,10,11,12,13,15,17,23,25,27,34])),(1,9,R 9 5093823 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,22,23,25,27,34])),(1,9,R 9 5094399 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,27,28,29,30,31,33,34,43,50])),(1,9,R 9 5094391 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,39,40,43,44,45,50,51,53])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]))] 9999999898 10000000000 = true) := ⟨by decide +kernel⟩
theorem cov13_T3b : Cov tier_T3b 13 100 (10 ^ (13 - 3)) := (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_0.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_1.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_2.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_3.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_4.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_5.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_6.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_7.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_8.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_9.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_10.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_11.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_12.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_13.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_14.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_15.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_16.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_17.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_18.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_19.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_20.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_21.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_22.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_23.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_24.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_25.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert13_T3b_26.down)
theorem partC : ∀ m : ℕ, 0 < m → m < 10 ^ 13 - 4 → m % 1000 ∈ ([176, 192, 288, 296, 336, 352, 368, 376, 384, 388, 392, 396, 456, 488, 496, 528, 536, 552, 556, 568, 578, 584, 588, 592, 598, 648, 656, 664, 668, 676, 698, 728, 736, 744, 748, 752, 756, 758, 778, 784, 792, 794, 848, 856, 864, 868, 872, 876, 878, 912, 928, 936, 944, 948, 952, 956, 958, 974, 986, 994] : List ℕ) → digitProductSum m < 94 * 9 ^ 11 := by
  intro m mp hlt hmem
  by_cases hs : m < 10 ^ 5
  · exact tiny_bound (k := 13) (by norm_num) mp hs
  have e5 : (10 : ℕ) ^ 5 = 100000 := by norm_num
  have e13 : (10 : ℕ) ^ 13 - 4 = 9999999999996 := by norm_num
  rw [e5] at hs
  have e10 : (10 : ℕ) ^ (13 - 3) = 10000000000 := by norm_num
  have hlt' := hlt
  rw [e13] at hlt'
  have hx : ∀ r ∈ ([176, 192, 288, 296, 336, 352, 368, 376, 384, 388, 392, 396, 456, 488, 496, 528, 536, 552, 556, 568, 578, 584, 588, 592, 598, 648, 656, 664, 668, 676, 698, 728, 736, 744, 748, 752, 756, 758, 778, 784, 792, 794, 848, 856, 864, 868, 872, 876, 878, 912, 928, 936, 944, 948, 952, 956, 958, 974, 986, 994] : List ℕ), r ∈ tier_T3b.xs := by decide +kernel
  have hM : tier_T3b.M = 1000 := by decide
  exact cov13_T3b m (by rw [hM]; omega) (by rw [hM, e10]; omega) hlt (by rw [hM]; exact hx _ hmem)
end A093C
open A093C
theorem OMA.solution : OMA.R_oeis_a093811_R2_H3_R2_H1_R1_H3_R1_H2_R1.H3 := partC
