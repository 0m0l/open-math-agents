import OMAReductions.R_oeis_a093811_R2_H3_R2_H1_R1_H3_R1_H2_R1

/-! Part of the record at 10^13-4: every positive m below 10^13-4 in the numbers below 99*10^11 whose last three digits are one of the twenty listed residues has
digitProductSum m < 94*9^11. The numbers are sorted by their last two or three digits (tiers of residues, one 64-bit lane per
residue; this part uses tier T3a). For an interval of leading parts the sum over the cofactors q is bounded segment by segment,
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

def xs_T3a : List ℕ := [976,996,998,988,896,888,776,968,796,688,798,788,978,768,576,696,992,898,984,596]
def knot_T3a (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0x3e8f7bd4f2bc0edbace8b98e3b84deb70d9b5cd4b48cfb34cab20c5b0cc0af8bbae4b6ad0b1abcacaa8a7a94a2a809da6c98a5893a448ea3089a1c84a087f9f47a9e0759cc709b86b9a4669906197c5c96857954529404d92c48918439043e8f0398dc348c82f8b42a8a02588c208781b8641685013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 (Nat.mul 10 i)) 1024
def ceilKnot_T3a (r : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0xacacacacacacacacacababababababababababaaaaaaaaaaaaaaaaaaaaa9a9a9a9a9a9a9a9a9a9a8a8a8a8a8a8a8a8a8a8a7a7a7a7a7a7a7a7a7a7a6a6a6a6a6a6a6a6a6a6a5a5a5a5a5a5a5a5a5a5a4a4a4a4a4a4a4a4a4a4a3a3a3a3a3a3a3a3a3a3a2a2a2a2a2a2a2a2a2a2a1a1a1a1a1a1a1a1a1a1a0a0a0a0a0a0a0a0a0a09f9f9f9f9f9f9f9f9f9f9e9e9e9e9e9e9e9e9e9e9d9d9d9d9d9d9d9d9d9d9c9c9c9c9c9c9c9c9c9c9b9b9b9b9b9b9b9b9b9b9a9a9a9a9a9a9a9a9a9a999999999999999999999898989898989898989897979797979797979797969696969696969696969595959595959595959594949494949494949494939393939393939393939292929292929292929291919191919191919191909090909090909090908f8f8f8f8f8f8f8f8f8f8e8e8e8e8e8e8e8e8e8e8d8d8d8d8d8d8d8d8d8d8c8c8c8c8c8c8c8c8c8c8b8b8b8b8b8b8b8b8b8b8a8a8a8a8a8a8a8a8a8a898989898989898989898888888888888888888887878787878787878787868686868686868686868585858585858585858584848484848484848484838383838383838383838282828282828282828281818181818181818181808080808080808080807f7f7f7f7f7f7f7f7f7f7e7e7e7e7e7e7e7e7e7e7d7d7d7d7d7d7d7d7d7d7c7c7c7c7c7c7c7c7c7c7b7b7b7b7b7b7b7b7b7b7a7a7a7a7a7a7a7a7a7a797979797979797979797878787878787878787877777777777777777777767676767676767676767575757575757575757574747474747474747474737373737373737373737272727272727272727271717171717171717171707070707070707070706f6f6f6f6f6f6f6f6f6f6e6e6e6e6e6e6e6e6e6e6d6d6d6d6d6d6d6d6d6d6c6c6c6c6c6c6c6c6c6c6b6b6b6b6b6b6b6b6b6b6a6a6a6a6a6a6a6a6a6a696969696969696969696868686868686868686867676767676767676767666666666666666666666565656565656565656564646464646464646464636363636363636363636262626262626262626261616161616161616161606060606060606060605f5f5f5f5f5f5f5f5f5f5e5e5e5e5e5e5e5e5e5e5d5d5d5d5d5d5d5d5d5d5c5c5c5c5c5c5c5c5c5c5b5b5b5b5b5b5b5b5b5b5a5a5a5a5a5a5a5a5a5a595959595959595959595858585858585858585857575757575757575757565656565656565656565555555555555555555554545454545454545454535353535353535353535252525252525252525251515151515151515151504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 (Nat.mul 8 r)) 256
def packed_T3a : ℕ := 0x5e65200da4731200da8036a00da803691cc45e6511cc48036979948036a00da8036a00da5e6511cc45e65200da5df61fd5246921fddc7ed21fda67f37d1a8f5e1cd18887f0a978d77ef59fe8e7ece9fb4a5df8519bc5dc55fdf05cc19f90245fcdf9e87dfb9f7787dae115f15d56d14287e00574f37d8e1f90c7db35f8565d24916e85cb7df7a85bf21f65d45815f5667cac1f1be7cb4914655c8a1108f7cbcd71e67c679f4a67c6fdf49e5c36114d25c00df3b05a8a1f1d74542dede47b269ed887b9b90f855b9e10c1a7bc656e4a7b411f0f57b4ddefcb5b511116b5a6edefee59e39ec834487de91679f41e6427a2590b585ae1d081a7a70d6b6e79acdebd3797edea5f5a1550cb3599e9e976589dde9d543e71e4fc7842de2ed78c8107de5a19502c6795e968d47891de79178245e5735991d08f358935e6045809de39143349df09773a5dd8d77621040e59350feb77823166f57745de34f77285e14358d4907195814ddfb656ea1df8742989d9dd759edd9fd76519022a586c0fad976fb961907673dde2975fe5dc0a57c19047457541db3455fc1d9764226dd4b3743fdd50174b40fe1f57808f8a575c4d5f84744c5da2b74785d78256d290366568d1d5a054a31d46c40fd9cf9d72ef5cdab734f0fb4355fa8f4e9746815a9472d0dd2f772b15d2da55750fe26550a1cd6253d39cf8140371cb847197dcb1f72728f78d555d0f37d735f957a871ce5d01371c65cd2454a38fbb4549f9c9d652569cabd3f511c5ef7097dc71871688f40f54818f019726b153ac70a25c973708a5c9ec5399cf80653609c46751a6dc5cc3e899c26f6f695c33c70440f12e53cb8ed7d70b3550ea6f17dc4396f141c4b052d7cf62a52889bf554ffbdc1e03dab1bdd96e3b5beab6eda8ee3d53230ea9f6f3dd4b296dc0dc0d46e3a9beae52198f4b451df1bc224ef21bbb23caa1b8026d685b6196d460ec7151bb8e7f46d49d489d6c6ddbb2e6d231b9bc50de8f1065116db74c4e315b7823b829b3776b9edb2c16c660ea6150a54e6eb6c66544306bce5b75a6c3f1b1b14fecceeb25030db31a4dc4db1303ab6dae7d6a82dac6f6aaf4e87d4fd14e44d6afb541ee6a425b2446af25add34f6acebce4f97dadf64ce6dab2c39f99a91f68cc9a6a4696c8e4b44ee48e205699cd3f01691f9ad0669255a7be4ec00ea384e965a8a04c66da42539a91a25167a01a21e67fd0e2524ddcce02d68a4d3bfd67dc1a87a67cfda27a4da40e7b04db25a35a4af399da338cf19be6662019a5166b38de004bf48dbf36766533fd66a719efc665d59e344bfd4e34b4c43d9bcd4a9259a3e38255982464e71975f656d8dc824bcf8d9d56601530f2653f59c7a64ffd98b24bc2ce0094bba998e9496dd95ce375a194b663c5190d7642f8da1e4b1bcd5dd651792c0e63519966c63ed5953a4ae84dbd14a839935548981916136f39904662ee98b8763160d78e4a030d20c63c612983624c191e462cb58fce49ed8d8de49c018da1475318bd5367718c6c612ed889561d08d374491f8ce7f62921229f616718ddd61a7d8a6c49340d4ac48561897a4688184ab35ebd85045ff3583ad602ecd0d447b90cab7608691f0e5f77985655fac58590479e0d1bc4761580d845bbd817935b55817a5e8017f225f1f8ce6447168c7cf5f9d91bc15e69d82c25e9e17fdf46c38cd5c463857d0c450097bbb352a57c525d4b979005db00cc5a46188c4405ea4119cc5d39d7dfa5d7117b6345cd4c9aa45d2576e243fa1778734ced76b45b8c5736c5cd70c98a45178c1fa5d6c115355c29d79965c459763144e14c68644eb172aa434f171e43428971165a0dd6e1c5b4b0c6f244444c1745c34913595a52575585ac8d70db44008c4b0440d16dda41df16bb6333556b6e58f51665859ed0c45e4341cbe2c5aac10da95937d6ef6590316b5f427c8c174425a1666e410e9698b32d856663574c1631458be8bfde42654bb00595e90c355844d6b5057c9166bb41f80bef041999643c3fe7164e331fd5618d566f95d95574c0be7c41970b8db58639068d56ec5669e56f49632b41134bbd2407695e313f36960ce3159d5e6b552415a2355fd0ba0141068b7b556cb9027955e156106555455ecf4067cb9c83ff2d5a293dcf15bd2305b5587153ad15673549d0b85d40464b64155ad8fe7a541455dab541e559a73fc78b75a3e6c1566a3d27d55f82fb85539752591505d53338b73d3e67cb3ec54288fc2452605576b5288555e53e7c0b5923d7f54f923bee950542e81d4e9f50c494bf152ae0b4893d5f4b0a953780f7f151765532d51c354f943d980b37f3cdb14b283b90149da2dcc149454fdb948b1517f8b33a3cd84af35523bcf641500c14cd3504dd4b603cd20b1113c41146503ab7944d82d10d450d4e35143ae506f8ae533c3c8ae6750c1cf3564eae1472c4eab543913c180af653b2353ff6399a93f292c7a53fd74d2513e704f170ad7d3b220ac5d4f89ceffa4d90941984df6d3d073ab24ae1d3ad853c4637a3d39132bd1537d34c4a933cd4da88aa0938e90a76b4de0cea294c8b93a8a4cf0d38cd3932caabd3959535f33759134962b0f134834ad1930e14c5c4a73038834a3b54c8b4e73c4b54937004b5cd31dd38a88a76938ddd329d3647130ce2a67d2f894a1f929e14a8e0a34637a5ca1514b4b4e1b249f4d31244a6492d91383f4a3fd37a7d2de53564d2d232a13d291949019245b49728a066364ec9eab4a024debe48de52d0648ec1295537208a05a3693128cd3479d285d2997d22a747cbd2064485089e7a35b249b3e48efcd91a47a9d289a478892445364c89cbb35291252233bd92205288211eb3466451a92469989c8b3491896964757cd4bb463612172459791f4f352449a2b34aad1f4232e291d2327bd11a5144ee116a745874996d340b09192462a0cff844fe91d9944c5519923474c960733b051bb7324ed1809274f9162643d6110a9447749591334348f9645228cd2a438b91701439e514e83387c93753319117193130d127526ee9113842ad50b05435b49405322348d5843d50c99842a911247428cd0e143281c90f931fc5110f30b4d0b2e262690dce412d50679417f48fe8315448bba426acc580411790c0741465095831f408f41312a50bcd2f14d030a24b55042e3fb790077402ac8c342f9a487ce406b8bde43f34903113f4e903df2fdb88a492f60501eb2e8bcff5823dbcffee3e530fd433f7c4896a2f0ac84903f998bc9e3e4e900c53e4c8fe4f2f1d087db2eb2cff012d3f4fb082342cfb053d798f70a3e19486642e08c816b3eca0b89c3d378fb723d4e8fa712e1d886152d6acf8af2c8a4f82422914f7013c2a0f1503d0dc845a2d66c7ef53d364b6293bfa8f70c3bb00f6b92d77084912cdd8f4b72b128f39e21e0cf0b13aa38ed5a3bafc817e2cba87c933bf7cb1fd3a6e0f3a23a688f0db2cbf0824d2b6d4f0622a4f8ed0020fbceb9439710e6143a4bc7e9e2bac879e53aafcaeac39170ee8038ab8eb6f2b2e87e332a8e0e9ea291c0ea521fe84e639376dce2063953c7c862a7fc76a739c44aba338490ea9637a18e5892a6747bc629714e6e228970e4001ee48e1ab36654dca637c78798329dcc7419387d4aa0336a68e6543696ce15929b247a9629034e09427b64dff61def4de1734874d7cb367c476762959c71eb3705ca53f35b74e0353541cdb592911079ec28540dbf726b04d8701db04d78133284d2cf3544c73da283186eba3632ca2a33401cdc37342ccd6d127de8782227670d66325030d3661cd44d0dc31e2ccb28340b46fb42629c6ac8350549ccc32a5cd38432cb4d217261d472ca25c4ccdc12447cce531c2b8cd5e308b4c89c32c906d6f25ec468b8338ac9a5231818d0a031bc4cc6125c906f3c2578cca3522facc98f1b980c8042fb84c4c6316e867b4253f064283279096d430188c97a306c8c98f2502c6b342448cc47922390c5bb1b298c3d62e89cc0ea3065066502435c60d731270939a2eda8c4402f180c45323e6c67f9234f8bf67207c0c1cf1acc0bee62d868bcd92f618625a235bc5c9a2fd708de22dd38c0b42e580bd1a22d5464ca22628bc061f874bca31a2fcb9842cb38b4472dc4c5f69220dc596a2dcc88bad2c750bb0e2d258b82821d105fca21bc0b7301ecbcb87319864b5802b2f0b0ed2c97c5b34213f4572c2c988872c2b63cb64f2c048b043211085bba20c1cb3551e558b32118dc4aebf2a130aa9b2b44c57de205dc53f82b3f884c02a48cb1392af50ac652063c575020160ae311d6ecad1d187fca82928aeca4d32a1f4562e1efbc4fe22a0c080d02939cad4129830a6a61f66c54641eea8a9cf1d08ca74318090a20727824a04d288bc528f1e4504eb22895c7e3c27a84a8b528074a1621ec4452f21e248a4891ba6ca0c1171dc9c3525df099152722c504a1cc384b6226f1c77ac262b4a0732647c9ccd1d5ec4ffe1cb189e2b1b30c9ce11635c975824a609623262244e1e1c1304a6a25dac74462513c9df125444974b1ce844da11c0f89b471a07c9871151bc93c923a508fc1252144cda1b19446ae2504c6e842380497582453c93971bd804a3b1ae6096571966092a9146648fbf22ce88a7123fa449ae1a65c441e236dc6c4f2268c92d022e188e2b1b11048251a3b490a31854c8d1d1395c8c1b211a887c02264c477a19cec42862220465e92158c8ed02192889271a914463318dc88d39177c4853912bec83c81fdf082d820d1c459618294402e2061461f21f7b486581fa48844b18b9443ff17cd88497169348207122847ed21e33c7ee220344446a175b83f3e1fb545f501ec6c82a41ef087dc7178cc418816a1480cb15ef47b0b114487ade1cff478c01e4684396168d83d4e1eb385d701d7087ddc1db80794b16c5c3f2a1648c7aa1150a076d7105f077081b59072501d59c400615e243c9a1d2085a3e1c3e877e51c4787335161543d7a15a4075fa144d0704f0ff58702a19da86d001c27c3e06148803aef1c3f858121acd073a71b2e86ddf150c03ade14a60712a12a986a210f40868be1898063dc1b11c3aa01341436451b040518119d806c4c19da869131313037c612d5468d211e8067890f0b4651c16ef060981988437af12af03243195085051187f468a6182e8646f12f6034d0122e066a010dd062e10e520608e162a85a9c17bb8342e1212c2ea7183384b1516e0063b01741860f1123303068111585f681001060650ddd05cd614df0572a16830314e114342cae16f68464615f005e18160705c951141c2cf51078c5b600e9e05b690d5805670137485359154e02d881044c2a44160404142147e05ac714f0857701081429460f13c57540dfcc55a70cdb451f8122084d4313a742b250eb08274c146d03f3412c1c54871344053ae0f59c25e60e39c507c0cba850030c1f04e1610b70490312c88266a0dfe022f2136243ab411a88509f123844dca0eb5422620d7804bbb0c4a049ed0b92847260fce045c311f08246c0d5cc203e1234c389b10a204a4510d4c49960dd5c1f680cd5c46e30b37c44eb0b38041860e4b041e91102821800c8ac1dc010ffc35240f5c844170f98442e90cb9c1ba30b88c419f0a42c3f4d0a78c3de80d3b03cab0f3801f4f0bc801c860f56c31f80e1b03e830e6583c5f0bb281aef0b55c3def085bc393709684373e0c4f033250da401dca09ff818060d3c02bfc0cfc837770d06436d80a85818970a16c37ff07f14343e085dc32fa0ad6030390c79819bc0924014cc0c0a828e20c0b033ed0bc042fe8097b016500987c34a906df430760776c2dd20a1682a0d0af2016f20822412680ae30239a0ad202ede0b02c2c6808d20137a082f42f1806d942f320776c2cd20a128297d0adb816a20802c125c0ae3023920ac482e6e0ae6c2c6808b98130e081d42ec806b542ed2076942c5a0a05028ed0a9f8168907ccc12400a69823120a9002df00a7ac2c380889812f6080142e5c067d42e54073f42aaa0a05027ed0a578166d07c4c11ec0a45822b20a6802df00a66c2b780869811fa07b942cdc067102d94073f42a50098b8269d0a0f8166d07ae411ec09f5822730a0802d1e09f6c2a34084a011fa07aec2bb6067102d94073f42a50098b8269d0a0f8166d07ae411ec09f5822730a0802d1e09f6c2a34084a011fa07aec2bb6064402d6a06dd42a50098b826650a06814b407964118a09f2021e709fa82cf609f442a340838011b40795c2b76063502d6a06dd42a500984026530a03813040752c116609e3021e709f182cf009c7429ee082181160078bc2b68063502c2f06dd428a009180253b098a013040752c11660994421e709ae02bb00968c28fe082181160078bc2a00062002c2f06d14288208f882487098a012cc0732c114e09784213f09ae02ac00944c282c082181118074cc2a00062002c2f06d14288208f882487098a012cc0732c114e09784213f09ae02ac00944c282c082181118074cc2a00061002bd506d14273208f0824870983012a8071ec11460961c213f09ae02ac009334270c0812810d0070cc2a0005c142a9506d14263608db824370939812a8070f011460910c1f08096f02a3008eb426c60805010d0068ec298005b142a63068942510089b8242709398129c06f1010920904c1d48096f029c008bb426c607ff010ac065ec295005b142a1b0667825020876023a909098125406e50109208b0c1d48092f0291e084f425f407ef010ac065ec28e405b142a1b0667825020876023a909098125406e50109208b0c1d48092f0291e084f425f407ef010ac065ec28e405b1429670667823ea081c0226e08998125406e5010920871c1d4808db0283d07f0c23b407ef010ac065ec277c0596427b70667822ca080e8226408830125406e50104a085241d4808b28280b07a74233607c501004064cc27220564427990618c22ac080e82164084d0120306bb00ff0084641c580894826eb079942336079400f980606c26820552427690608c225807f802140080d0120306bb00fb8084641bec0834826bb0799422b8079400f5005e2c26820552427690608c225807f802140080d0120306bb00fb8084641bec0834826bb0799422b8079400f5005e2c26820552426970604c21d807d4021100805811db06b980fa4084341b6c0832026bb079942248078680f4405cac25c205434257705f2c21a007d1820a0078c011bf067180f950823c1b0007c602659077e42236074a80f2905b2c256e05434256505efc212807c582070078801133067180f9507ebc1aa007b6025090766421a6071a80f1105aac24de0543423fd05efc2010079881ef6070a01133067180f95076dc1aa007620232306c4420aa071a80f1105aac239a0543423fd05efc2010079881ef6070a01133067180f95076dc1aa007620232306c4420aa071a80f1105aac239a050442283057fc1f50078c81e7606ea81133066880f020755419dc074b822c306b2c2062071380ea80587c230a04ffc22330537c1f20078c81dd406bd8111b05ef00ede073a419b2074b8228d0661c204a06eb00df405864228c04d0821c70537c1e1206fc81c9406858111b059e00ede06e941949070b8210d0634c1dc2068c80df40566c20cc0472020e70495c1ddc069081b6e06618111b056e00c9e06c94176306cf81f9305f4c1dc2063c80df40559420a20472020e70495c1ddc069081b6e06618111b056e00c9e06c94176306cf81f9305f4c1dc2063c80df40559420a20472020b70495c1ddc069081b3e065581117056a00c9e06c4c176306c681f7305f141dc2063980df4055942092047201f4f0495c1ba506534197e061681117056a00c9e069f41763069081deb05adc1c09063980df4055941f42045a01edf047ac1b0306174197e06128108b056a00c56069f415e3067481deb05adc1bd9063980ddc052941f42043f01edf046441ac705cdc18e806128104f050800c41067b4159b067481d190595c1a5f05bb80dc1051141e34043f01edf046441ac705cdc18e806128104f050800c41067b4159b067481d190595c1a5f05bb80dc1051141e340406c1d5f0464419d705a5c184805f30104f04be80c41066c41433065c01ca1057f4195f054d40dc104cdc1d8003f541c5f043441967059ec183005be8104f04b400af1066c413b505fd81c7105794190b054bc0d9104c341d7403d741c0503f0c17ed054ec17c005be8104f04ae00ac4064e4132505fd81bf105554178b0544c0d5b049941ce403c0c1c05038ec17e30530c17ae057e80f5f04ae0097405e24128f05fd81bbb0549416d7052cc0b9b0464c1c8a03c0c1c05038ec17e30530c17ae057e80f5f04ae0097405e24128f05fd81bbb0549416d7052cc0b9b0464c1c8a038ac1bc90382c17d30500c16ce057b00f5f048a0093405b9c11e705fb01b1b0529c16470511c0b7b0446c1c2a0380c1a4903730171304d841688055700f4d04780092a057ac119f05db81adf04f5415b70502c0b690436c1bf80380c1a3103500170704d841608054b00e99046a008da0572c119f05ab81adf04f5415b704fcc0b690436c1b3803734195903500168904904150c04eb00e99043a008da0536c117b052b8199b04a54143704dec0b69042ac1a6003734195903500168904904150c04eb00e99043a008da0536c117b052b8199b04a54143704dec0b69042ac1a60033d4185d02c24154904704147c04de80e6f0426007fa0529410370517818c3049ac13d704bec0ac103ebc19b8033b4175d02c241529046fc144404c380d97041d007fa0512c102704c6818530472413cd04a3c0ac103eac199c033b4160d02c241475041bc12f4042180d97041d007fa04ad810270410416d3043a0124504a3c0ac103eac17ec0339c160d02b8414750418c11b003fd80cd70405007fa049d81015040c41523041a0122d047bc0a7103e3417ec0339c160d02b8414750418c11b003fd80cd70405007fa049d81015040c41523041a0122d047bc0a7103e3417ec0337c145d029d413f50418c114003d500c9703fa807fa048f80fcd03ecc14d30413011ed047840a1103d5417bc030c0130d029d4131d03f8c10e6039180c9703f0007fa044c00e9203b0c143103998117d046f80a11038f4172c02c4012b3026c412b103e8c0f66036980c7703d00078a043800df203a8c13b103958107d045f80a1103874152c028e011b3025201245038a40e6a032d80c1d03a00076003a800d620354c1261033580e970441809db03574145a028e011b3025201245038a40e6a032d80c1d03a00076003a800d620354c1261033580e970441809db03574145a028e010db0252010dd031c00be202f900c1d03a000760032a00d6203060107b02d380d5c0441809db035741181027a010db024f010dd030f80be002ed00c1d037a8073002ee00d4e03030107102c480d0203fe0097b03484116f026e0107901f50107102c780be002c90094403528073002ee00d1602ef0107102c480bb203d10097b03384116f026e0107901ef0101702bd00b6802c900914034a8073002ea00cc202ef00fbd02b880b3403c10094b030e4107f026e0107901ef0101702bd00b6802c900914034a8073002ea00cc202ef00fbd02b880b3403c10094b030e4107f026e00ffb01dd00f87027500b6802b4008fc03458073002e280bc202e100fbd02b600a5403c10090b02de4107f026500dfb01d400ef7025900b4a0260008ee03068072902d680ba2029780f8702ab809f2038b0090502d74104f023500ddd018300ecd01f900b1a0260008d603008065102a680962029780ef70293809720361008bd028740fff023500b04018300d7d01bd009ca01e2008d6030080651025e8096201f580d470233808dc0361008bd028740edf023500b04018300d7d01bd009ca01e2008d6030080651025e8096201f580d470233808dc0361008bd028740edf022f00a14018300ced01930090a01dd8085802f0805a202438093e01f200c27020b008640355007a5028040dff020b008c4017d00c8d017c808ec01d90085802b18054201e50091a01db80be101eb807c20355006e5026540df501db00874017d00bb5014a806f401bb00858020f8054201a60084201b7809a101c8806d2029ec06e5024740b6d01d200824016f00b99013d006dc013b005d0020f8051201a6007fa01b78097d01c880678029ec06a5022c40b3d01d200824016f00b99013d006dc013b005d0020f8051201a6007fa01b78097d01c880678029ec06a5022c40b3d01b2006fe016c009990121006dc0129805b0020800502019d0079a01ab008bd01c280628029a4069d021c40aad01b200476016c006c000db0056200e6005b002080050201610079a013180782015680430029a4069d021c4087601aa004680168005d000c7004d200d60051001d8004fe01490071a0129805d2010e80420028a40681020c40786016b003d80132005a000be003c400be004a4015a004c80101005d601098045800de803f001e84063901d6405a0016b003d80132005a000be003c400be004a4015a004c80101005d601098045800de803f001e84063901d6405a000c9001f20132003180094002a400a3004a400fb804c800ec003f000e10038000bf002f4015a8063901200045c00c1801c200e10028800910029200940048000b8004800080003ba00b40032600a4002d000e100561011b803ba0043801200090000a20051000d20054001f80070001f800600017a006c001260080001b000900028800798017a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def cum_T3a (i : ℕ) : ℕ := spread 18 8 (Nat.mod (Nat.shiftRight packed_T3a (Nat.mul 360 i)) (Nat.pow 2 360))
noncomputable def tier_T3a : KnotTier := ⟨3,172,20,xs_T3a,knot_T3a,ceilKnot_T3a,cum_T3a,cap3WithInv inv1000 inv125⟩
theorem inv1000_ok : ∀ v < 1000, v % 2 = 1 → v % 5 ≠ 0 → (v * inv1000 v) % 1000 = 1 := by decide +kernel
theorem inv125_ok : ∀ v < 125, v % 5 ≠ 0 → (v * inv125 v) % 125 = 1 := by decide +kernel
def cum_T3a_chk : PLift (checkCum3 inv1000 inv125 xs_T3a knot_T3a cum_T3a 172 = true) := ⟨by decide +kernel⟩
theorem cum_T3a_ok : checkCum3 inv1000 inv125 xs_T3a knot_T3a cum_T3a 172 = true := cum_T3a_chk.down
def knot_T3a_chk : PLift (0 < 172 ∧ xs_T3a.length = 20 ∧ knot_T3a 0 = 0 ∧ knot_T3a 1 = 1 ∧ knot_T3a 172 = 1000 ∧ (∀ i < 172, knot_T3a i < knot_T3a (i + 1)) ∧ (∀ i < 172, 0 < i → knot_T3a (i + 1) ≤ 2 * knot_T3a i) ∧ (∀ r < 1000, ceilKnot_T3a r ≤ 172 ∧ r ≤ knot_T3a (ceilKnot_T3a r) ∧ (0 < r → knot_T3a (ceilKnot_T3a r) ≤ 2 * r)) ∧ (∀ j < 20, (xs_T3a.getD j 0) % 2 = 0 ∧ (xs_T3a.getD j 0) % 5 ≠ 0)) := ⟨by decide +kernel⟩
theorem knot_T3a_ok : 0 < 172 ∧ xs_T3a.length = 20 ∧ knot_T3a 0 = 0 ∧ knot_T3a 1 = 1 ∧ knot_T3a 172 = 1000 ∧ (∀ i < 172, knot_T3a i < knot_T3a (i + 1)) ∧ (∀ i < 172, 0 < i → knot_T3a (i + 1) ≤ 2 * knot_T3a i) ∧ (∀ r < 1000, ceilKnot_T3a r ≤ 172 ∧ r ≤ knot_T3a (ceilKnot_T3a r) ∧ (0 < r → knot_T3a (ceilKnot_T3a r) ≤ 2 * r)) ∧ (∀ j < 20, (xs_T3a.getD j 0) % 2 = 0 ∧ (xs_T3a.getD j 0) % 5 ≠ 0) := knot_T3a_chk.down
theorem valid_T3a : ValidTier tier_T3a := by
  obtain ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,hxs⟩ := knot_T3a_ok
  refine ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,fun u _ j _ => cap3WithInv_le inv1000 inv125 u _,fun u hu y hy j hj hxy => cap3WithInv_sound inv1000 inv125 inv1000_ok inv125_ok hu hy (hxs j hj).1 (hxs j hj).2 hxy,?_⟩
  simpa only [tier_T3a,hL] using checkCum3_sound inv1000 inv125 xs_T3a knot_T3a cum_T3a 172 hk0 (fun i hi => (hks i hi).le) cum_T3a_ok
theorem bnds_T3a : Bnds tier_T3a := by unfold Bnds; decide +kernel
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
def cert13_T3a_0 : PLift (items tier_T3a 13 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,4,R 4 0 N),(9000000,4,R 4 0 N),(90000000,4,R 4 0 N),(900000000,9,R 9 0 N),(2000000000,12,R 12 2300875337 N),(700000000,8,R 8 262145 N),(300000000,7,R 7 70145 N),(500000000,7,R 7 70217 N),(200000000,6,R 6 8712 N),(100000000,7,R 7 70289 N),(200000000,7,R 7 78474 N),(300000000,7,R 7 74896 N),(200000000,7,R 4 1243 (X 132000000 (R 3 19 N) (R 3 8 N))),(100000000,7,R 7 79579 N),(100000000,7,R 7 74385 N),(100000000,7,R 5 14115 (X 98000000 (R 2 2 N) (R 2 2 N))),(100000000,7,R 5 13603 (X 89000000 (R 2 2 N) (R 2 2 N))),(90000000,7,R 5 14628 (X 58000000 (R 2 2 N) (X 11000000 (R 2 2 N) (X 8800000 (R 2 2 N) (X 2100000 (R 2 2 N) (X 99000 (R 2 2 N) (X 8400 (R 2 2 N) (X 8892600 (R 2 2 N) (R 2 2 N))))))))),(9000000,7,R 5 14115 (X 6900000 (R 2 2 N) (X 1000000 (R 2 2 N) (X 240000 (R 2 2 N) (X 850000 (R 2 2 N) (R 2 1 N)))))),(400000,6,R 6 9362 N),(600000,10,R 10 41316351 N),(300000000,7,R 7 74963 N),(100000000,7,R 7 74890 N),(200000000,7,R 7 80667 N),(100000000,7,R 5 14043 (X 99000000 (R 2 2 N) (R 2 2 N))),(60000000,7,R 7 79131 N),(40000000,7,R 4 2341 (X 39000000 (R 3 19 N) (R 3 19 N))),(60000000,7,R 7 79059 N),(40000000,8,R 5 22884 (X 39000000 (R 3 19 N) (R 3 19 N))),(30000000,7,R 7 74898 N),(60000000,8,R 5 22957 (X 39000000 (R 3 19 N) (X 20000000 (R 3 19 N) (R 3 19 N)))),(6000000,7,R 7 79587 N),(4000000,9,R 9 5164470 N),(100000000,7,R 7 78547 N),(70000000,7,R 5 10019 (X 38000000 (R 2 2 N) (R 2 2 N))),(30000000,8,R 8 645484 N),(100000000,6,R 6 9818 N),(100000000,7,R 4 2340 (X 98000000 (R 3 19 N) (R 3 19 N))),(100000000,7,R 2 36 (X 89000000 (R 5 1251 N) (R 5 1260 N))),(30000000,7,R 7 79051 N),(60000000,8,R 5 22957 (X 29000000 (R 3 19 N) (X 4000000 (R 3 19 N) (X 16800000 (R 3 19 N) (X 1640000 (R 3 19 N) (R 3 19 N)))))),(6000000,7,R 7 79652 N),(4000000,9,R 9 5164470 N),(70000000,7,R 6 80676 (X 69000000 (R 1 0 N) (R 1 0 N))),(30000000,8,R 5 22957 (X 9900000 (R 3 19 N) (X 1760000 (R 3 19 N) (X 18140000 (R 3 19 N) (X 198000 (R 3 19 N) (R 3 19 N)))))),(50000000,7,R 5 15149 (X 38000000 (R 2 2 N) (X 3400000 (R 2 2 N) (R 2 1 N)))),(20000000,8,R 5 22957 (X 9800000 (R 3 19 N) (X 220000 (R 3 19 N) (R 3 18 N)))),(6000000,7,R 7 79652 N),(4000000,9,R 9 5164461 N),(10000000,8,R 5 18788 (X 8900000 (R 3 19 N) (X 1000000 (R 3 19 N) (X 99000 (R 3 19 N) (R 3 19 N))))),(7000000,7,R 4 2869 (X 5600000 (R 3 19 N) (X 440000 (R 3 19 N) (R 3 19 N)))),(2000000,10,R 6 159085 (X 880000 (R 4 156 N) (X 116000 (R 4 157 N) (X 3900 (R 4 156 N) (X 290 (R 4 157 N) (X 989810 (R 4 156 N) (R 4 155 N))))))),(900000,10,R 6 159085 (X 590000 (R 4 156 N) (X 100000 (R 4 156 N) (X 88000 (R 4 156 N) (X 21000 (R 4 156 N) (X 3900 (R 4 157 N) (X 96100 (R 4 156 N) (R 4 155 N)))))))),(90000,10,R 6 159085 (X 68000 (R 4 156 N) (X 9800 (R 4 156 N) (X 2100 (R 4 156 N) (X 640 (R 4 157 N) (X 9360 (R 4 155 N) (R 4 154 N))))))),(9000,10,R 6 159085 (X 6800 (R 4 156 N) (X 980 (R 4 156 N) (X 210 (R 4 156 N) (X 60 (R 4 157 N) (R 4 157 N)))))),(900,10,R 5 23925 (X 690 (R 5 1252 N) (X 90 (R 5 1252 N) (X 20 (R 5 1260 N) (R 5 1252 N))))),(70,8,R 6 121253 (X 59 (R 2 2 N) (X 9 (R 2 2 N) (R 2 2 N)))),(10,9,R 9 5131774 N),(10,9,R 9 5131182 N),(7,9,R 9 5164535 N),(1,9,R 9 5164461 (F [0,2,3])),(1,9,R 9 5164333 (F [0,1,2,3,4,5,6,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(70000000,7,R 4 2860 (X 48000000 (R 3 19 N) (X 21000000 (R 3 19 N) (X 990000 (R 3 19 N) (R 3 19 N))))),(20000000,8,R 4 2485 (X 9800000 (R 4 156 N) (X 380000 (R 4 157 N) (X 8720000 (R 4 155 N) (X 1000000 (R 4 155 N) (X 99000 (R 4 155 N) (R 4 157 N))))))),(9000000,8,R 4 2485 (X 7400000 (R 4 157 N) (X 1500000 (R 4 156 N) (R 4 157 N)))),(900000,8,R 4 2485 (X 890000 (R 4 156 N) (R 4 156 N))),(100000,10,R 10 41054207 N),(20000000,8,R 8 645557 N),(30000000,7,R 5 14637 (X 19800000 (R 2 2 N) (X 198000 (R 2 2 N) (X 2900 (R 2 2 N) (X 9899100 (R 2 2 N) (R 2 2 N)))))),(9000000,7,R 4 2869 (X 6600000 (R 3 19 N) (X 1380000 (R 3 19 N) (X 177000 (R 3 19 N) (R 3 19 N))))),(1000000,9,R 9 5131255 N),(10000000,8,R 5 18860 (X 8900000 (R 3 19 N) (R 3 19 N))),(4000000,7,R 7 80164 N),(5000000,10,R 6 159085 (X 1980000 (R 4 156 N) (X 320000 (R 4 157 N) (X 1480000 (R 4 156 N) (X 200000 (R 4 156 N) (X 19800 (R 4 156 N) (X 380 (R 4 157 N) (X 989820 (R 4 156 N) (R 4 155 N))))))))),(900000,10,R 4 3509 (X 690000 (R 6 10013 N) (X 100000 (R 6 10021 N) (X 17200 (R 6 10086 N) (R 6 10013 N))))),(90000,10,R 5 27957 (X 68000 (R 5 1251 N) (X 9800 (R 5 1251 N) (X 2100 (R 5 1251 N) (X 117 (R 5 1260 N) (X 9883 (R 5 1251 N) (R 5 1243 N))))))),(2000,7,R 1 3 (R 6 9817 N)),(7000,10,R 4 3509 (X 5800 (R 6 10022 N) (X 240 (R 6 10086 N) (R 6 10013 N)))),(900,10,R 4 3509 (X 740 (R 6 10022 N) (X 59 (R 6 10022 N) (X 9 (R 6 10022 N) (R 6 10013 N))))),(70,8,R 6 117101 (X 59 (R 2 2 N) (X 9 (R 2 2 N) (R 2 2 N)))),(10,9,R 9 5131774 N),(10,9,R 9 5131686 N),(7,9,R 9 5131774 N),(1,8,R 8 641389 (F [0,1,2,3,4,6])),(1,9,R 9 5127021 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 5127086 (F [0,1,2,3,4,5,6,7])),(4000000,7,R 7 79579 N),(5000000,8,R 5 22957 (X 3900000 (R 3 19 N) (X 99000 (R 3 19 N) (X 7700 (R 3 19 N) (X 983300 (R 3 19 N) (R 3 19 N)))))),(900000,8,R 5 18797 (X 780000 (R 3 19 N) (X 110000 (R 3 19 N) (X 9900 (R 3 19 N) (R 3 19 N))))),(90000,8,R 5 18861 (X 89000 (R 3 19 N) (R 3 19 N))),(8000,8,R 8 641388 N),(2000,10,R 10 41316351 N),(5000000,8,R 5 18788 (X 2600000 (R 3 19 N) (X 2200000 (R 3 19 N) (R 3 18 N)))),(1000000,9,R 9 5131263 N),(1000000,8,R 5 22884 (X 940000 (R 3 19 N) (R 3 19 N))),(900000,10,R 5 23925 (X 620000 (R 5 1252 N) (X 170000 (R 5 1251 N) (X 9900 (R 5 1251 N) (X 880 (R 5 1260 N) (R 5 1251 N)))))),(90000,10,R 4 3509 (X 78000 (R 6 10013 N) (X 4300 (R 6 10086 N) (R 6 10011 N)))),(9000,10,R 4 3509 (X 7800 (R 6 10020 N) (X 430 (R 6 10022 N) (R 6 10011 N)))),(900,10,R 4 3509 (X 780 (R 6 10012 N) (X 37 (R 6 10086 N) (R 6 10011 N)))),(80,9,R 9 5131766 N),(10,8,R 8 640885 N),(8,9,R 9 5131774 N),(1,9,R 9 5131108 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 5131693 (F [0,1,2,3,4,5,6,7])),(900000,8,R 5 22957 (X 760000 (R 3 19 N) (X 53000 (R 3 19 N) (X 86000 (R 3 19 N) (R 3 19 N))))),(60000,7,R 7 80100 N),(40000,10,R 10 41054207 N),(500000,8,R 6 121124 (X 280000 (R 2 2 N) (X 196000 (R 2 2 N) (R 2 2 N)))),(100000,9,R 9 5131767 N),(100000,8,R 6 121124 (X 96000 (R 2 2 N) (X 3900 (R 2 2 N) (R 2 2 N)))),(90000,10,R 5 23925 (X 69000 (R 5 1260 N) (X 10200 (R 5 1260 N) (X 1240 (R 5 1260 N) (R 5 1251 N))))),(9000,10,R 4 3509 (X 7800 (R 6 10012 N) (X 510 (R 6 10022 N) (R 6 9956 N)))),(800,9,R 9 5131758 N),(100,8,R 8 645484 N),(80,9,R 9 5164526 N),(10,8,R 8 641389 N),(8,9,R 9 5131766 N),(1,9,R 9 5127012 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 5127021 (F [0,1,2,3,4,5,6,7,8]))] 100 7999800000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_1 : PLift (items tier_T3a 13 [(90000,8,R 5 18861 (X 78000 (R 3 19 N) (X 8400 (R 3 19 N) (X 3500 (R 3 19 N) (R 3 19 N))))),(6000,7,R 7 80092 N),(4000,10,R 10 41054207 N),(40000,7,R 5 14628 (X 27000 (R 2 2 N) (R 2 2 N))),(20000,9,R 9 5164542 N),(10000,8,R 6 117028 (X 9600 (R 2 2 N) (R 2 2 N))),(9000,10,R 5 27957 (X 6900 (R 5 1251 N) (X 1080 (R 5 1252 N) (X 84 (R 5 1260 N) (R 5 1244 N))))),(800,9,R 9 5131758 N),(100,8,R 8 641388 N),(80,9,R 9 5164470 N),(10,8,R 8 641452 N),(8,9,R 9 5131254 N),(1,9,R 9 5163364 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 5131621 (F [0,1,2,3,4,5,6,7,8])),(9000,8,R 5 18861 (X 7800 (R 3 19 N) (X 920 (R 3 19 N) (X 270 (R 3 19 N) (R 3 19 N))))),(300,7,R 7 79057 N),(700,10,R 10 41316351 N),(2000,7,R 7 80156 N),(4000,9,R 9 5131774 N),(1000,8,R 6 121124 (X 980 (R 2 2 N) (R 2 2 N))),(900,10,R 5 23925 (X 690 (R 5 1251 N) (X 108 (R 5 1251 N) (X 4 (R 5 1260 N) (R 5 1243 N))))),(80,9,R 9 5131758 N),(10,8,R 8 641325 N),(8,9,R 9 5131758 N),(1,9,R 9 5131630 (F [0,1,2])),(1,9,R 9 5131621 (F [0,1,2,3,4,5,6,7,8])),(800,8,R 5 18797 (X 780 (R 3 19 N) (R 3 19 N))),(200,10,R 10 41316351 N),(200,7,R 7 80092 N),(400,9,R 9 5131774 N),(100,8,R 5 18788 (X 99 (R 3 19 N) (R 3 19 N))),(90,10,R 4 3509 (X 78 (R 6 10022 N) (X 2 (R 6 10086 N) (R 6 9956 N)))),(8,9,R 9 5131766 N),(1,9,R 9 5131182 (F [0,1,2])),(1,9,R 9 5131621 (F [0,1,2,3,4,5,6,7,8])),(40,7,R 7 79571 N),(50,9,R 9 5131190 N),(9,9,R 9 5131262 N),(1,8,R 8 645549 (F [0,1,2,3,4,5,7])),(20,7,R 2 28 (R 5 1251 N)),(40,9,R 9 5131774 N),(10,8,R 8 641461 N),(6,8,R 8 641397 N),(1,8,R 8 645549 (F [0])),(1,9,R 9 5131630 (F [0])),(1,9,R 9 5163877 (F [0,1,2,3,4,5,6,7,16])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(8,9,R 9 5163958 N),(1,8,R 8 641388 (F [0,1,2,3,4,5,6,7,16,18])),(1,8,R 8 641461 (F [0,1,2,3,4,5,6,7,16,18])),(4,9,R 9 5131181 N),(1,9,R 9 5130605 (F [0,16])),(1,9,R 9 5131694 (F [0,16])),(1,8,R 8 641389 (F [0,1,2,3,4,5,6,7,8,14,16,18])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(200000000,7,R 4 1820 (X 140000000 (R 3 19 N) (R 3 19 N))),(100000000,7,R 5 14628 (X 89000000 (R 2 2 N) (R 2 2 N))),(70000000,7,R 4 2340 (X 67000000 (R 3 19 N) (R 3 19 N))),(30000000,8,R 8 641389 N),(100000000,7,R 4 2869 (X 99000000 (R 3 19 N) (R 3 19 N))),(50000000,7,R 1 4 (R 6 9954 N)),(50000000,8,R 4 2485 (X 38000000 (R 4 156 N) (X 11000000 (R 4 156 N) (X 990000 (R 4 156 N) (R 4 157 N))))),(60000000,7,R 4 2341 (X 48000000 (R 3 19 N) (R 3 19 N))),(30000000,8,R 3 438 (X 13600000 (R 5 1260 N) (X 11100000 (R 5 1252 N) (X 4200000 (R 5 1244 N) (X 1000000 (R 5 1251 N) (R 5 1252 N)))))),(9000000,8,R 4 2485 (X 6900000 (R 4 156 N) (X 1000000 (R 4 156 N) (X 900000 (R 4 156 N) (R 4 156 N))))),(900000,8,R 6 121197 (X 780000 (R 2 2 N) (X 100000 (R 2 2 N) (X 19000 (R 2 2 N) (X 990 (R 2 2 N) (R 2 2 N)))))),(90000,8,R 6 121197 (X 78000 (R 2 2 N) (X 10000 (R 2 2 N) (X 1900 (R 2 2 N) (R 2 2 N))))),(9000,8,R 6 121197 (X 7900 (R 2 2 N) (X 1000 (R 2 2 N) (R 2 2 N)))),(900,8,R 5 22893 (X 790 (R 3 19 N) (X 100 (R 3 19 N) (R 3 19 N)))),(90,10,R 6 159085 (X 89 (R 4 156 N) (R 4 157 N))),(9,9,R 9 5131775 N),(1,9,R 9 5131100 (F [0,2,3,4,5,7,9])),(40000000,7,R 4 1828 (X 38000000 (R 3 19 N) (R 3 19 N))),(30000000,8,R 4 2485 (X 19000000 (R 4 156 N) (X 2400000 (R 4 157 N) (R 4 156 N)))),(5000000,7,R 7 79651 N),(5000000,9,R 9 5164470 N),(8000000,8,R 5 18797 (X 7900000 (R 3 19 N) (R 3 19 N))),(2000000,9,R 9 5164023 N),(2000000,7,R 7 79059 N),(6000000,9,R 9 5164023 N),(400000,7,R 7 79571 N),(600000,9,R 9 5164030 N),(900000,10,R 3 438 (X 880000 (R 7 80695 N) (R 7 80695 N))),(90000,9,R 9 5164543 N),(9000,9,R 9 5164535 N),(900,9,R 9 5164535 N),(90,9,R 9 5164535 N),(9,10,R 10 41050111 N),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(50000000,8,R 5 18861 (X 47000000 (R 3 19 N) (R 3 19 N))),(20000000,8,R 3 438 (X 18000000 (R 5 1252 N) (X 1900000 (R 5 1251 N) (X 99000 (R 5 1251 N) (R 5 1252 N))))),(9000000,8,R 3 438 (X 7800000 (R 5 1252 N) (X 940000 (R 5 1260 N) (X 250000 (R 5 1252 N) (X 9900 (R 5 1251 N) (R 5 1260 N)))))),(900000,8,R 4 2485 (X 790000 (R 4 156 N) (X 87000 (R 4 156 N) (X 22000 (R 4 156 N) (X 990 (R 4 156 N) (R 4 157 N)))))),(90000,8,R 3 438 (X 79000 (R 5 1251 N) (X 9000 (R 5 1252 N) (X 1900 (R 5 1251 N) (R 5 1260 N))))),(9000,8,R 3 438 (X 7900 (R 5 1251 N) (X 1000 (R 5 1260 N) (R 5 1260 N))))] 7999800000 8879999000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_2 : PLift (items tier_T3a 13 [(900,9,R 9 5131255 N),(90,9,R 9 5131767 N),(9,10,R 10 41050110 N),(1,9,R 9 5130605 (F [0,2,3,4,5,6,7,9])),(8000000,9,R 9 5164470 N),(1000000,9,R 9 5131775 N),(900000,9,R 9 5164543 N),(90000,9,R 9 5164527 N),(9000,9,R 9 5164542 N),(900,9,R 9 5164030 N),(90,9,R 9 5164030 N),(9,9,R 9 5164542 N),(1,9,R 9 5163821 (F [0,2,3,4,5,7,9])),(7000000,8,R 3 374 (X 6800000 (R 5 1252 N) (R 5 1260 N))),(200000,7,R 7 78554 N),(800000,9,R 9 5164543 N),(900000,9,R 9 5164535 N),(90000,9,R 9 5164030 N),(9000,9,R 9 5164534 N),(900,9,R 9 5164022 N),(90,9,R 9 5164022 N),(9,9,R 9 5164022 N),(1,9,R 9 5163365 (F [0,2,3,4,5,7,9])),(800000,9,R 9 5164031 N),(90000,9,R 9 5164534 N),(9000,9,R 9 5164534 N),(900,9,R 9 5164022 N),(90,9,R 9 5164022 N),(9,9,R 9 5164022 N),(1,9,R 9 5163365 (F [0,2,3,4,5,7,9])),(80000,9,R 9 5164542 N),(9000,9,R 9 5164534 N),(900,9,R 9 5164022 N),(90,9,R 9 5164022 N),(9,9,R 9 5164022 N),(1,9,R 9 5163365 (F [0,2,3,4,5,7,9])),(8000,9,R 9 5164030 N),(900,9,R 9 5164022 N),(90,9,R 9 5164022 N),(9,9,R 9 5164022 N),(1,9,R 9 5163365 (F [0,2,3,4,5,7,9])),(800,9,R 9 5164030 N),(90,9,R 9 5164022 N),(9,9,R 9 5164022 N),(1,9,R 9 5163365 (F [0,2,3,4,5,7,9])),(80,9,R 9 5164030 N),(9,9,R 9 5164534 N),(1,9,R 9 5131109 (F [0,2,3,4,5,7,9])),(8,9,R 9 5164534 N),(1,9,R 9 5131117 (F [0,1,2,3,4,5,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(30000000,7,R 4 2340 (X 26000000 (R 3 19 N) (R 3 19 N))),(20000000,8,R 4 2485 (X 9900000 (R 4 156 N) (X 174000 (R 4 157 N) (X 9826000 (R 4 155 N) (R 4 155 N))))),(7000000,7,R 5 15140 (X 5800000 (R 2 2 N) (X 310000 (R 2 2 N) (X 880000 (R 2 2 N) (X 9900 (R 2 2 N) (R 2 2 N)))))),(3000000,9,R 9 5164031 N),(9000000,8,R 4 2485 (X 6900000 (R 4 156 N) (X 890000 (R 4 157 N) (X 950000 (R 4 156 N) (X 220000 (R 4 157 N) (X 39000 (R 4 156 N) (R 4 156 N))))))),(900000,8,R 3 438 (X 780000 (R 5 1252 N) (X 100000 (R 5 1252 N) (R 5 1251 N)))),(90000,8,R 3 374 (X 78000 (R 5 1251 N) (X 11000 (R 5 1252 N) (R 5 1251 N)))),(9000,8,R 4 2485 (X 7800 (R 4 156 N) (X 1000 (R 4 157 N) (R 4 156 N)))),(900,8,R 3 374 (X 780 (R 5 1251 N) (X 110 (R 5 1252 N) (R 5 1252 N)))),(90,10,R 3 438 (X 89 (R 7 80694 N) (R 7 80686 N))),(8,9,R 9 5131254 N),(1,8,R 8 641324 (F [0,2,3,4,5,7,9,11])),(1,9,R 9 5131109 (F [0,2,3,4,5,7,9,11])),(6000000,8,R 5 22893 (X 5900000 (R 3 19 N) (R 3 19 N))),(2000000,9,R 9 5131182 N),(1000000,9,R 9 5163511 N),(900000,10,R 10 41312254 N),(90000,10,R 10 41312190 N),(9000,10,R 10 41316285 N),(900,10,R 10 41316342 N),(90,10,R 10 41312246 N),(8,9,R 9 5164461 N),(1,8,R 8 641461 (F [0,1,2,3,4,5,7])),(1,9,R 9 5130670 (F [0,1,2,3,4,5,7])),(7000000,8,R 4 2421 (X 5900000 (R 4 156 N) (X 900000 (R 4 156 N) (X 190000 (R 4 156 N) (R 4 157 N))))),(900000,8,R 3 438 (X 780000 (R 5 1251 N) (X 94000 (R 5 1252 N) (X 21000 (R 5 1260 N) (R 5 1252 N))))),(90000,8,R 4 2485 (X 78000 (R 4 156 N) (X 9400 (R 4 156 N) (X 1500 (R 4 155 N) (X 1000 (R 4 156 N) (R 4 157 N)))))),(9000,10,R 5 23925 (X 8900 (R 5 1252 N) (R 5 1260 N))),(900,10,R 5 23925 (X 890 (R 5 1252 N) (R 5 1260 N)))] 8879999000 8987999900 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_3 : PLift (items tier_T3a 13 [(90,10,R 4 3509 (X 89 (R 6 10012 N) (R 6 10085 N))),(8,9,R 9 5131190 N),(1,8,R 8 641397 (F [0,2,3,5,9])),(1,9,R 9 5131117 (F [0,2,3,4,5,7,9])),(900000,9,R 9 5164030 N),(90000,9,R 9 5164022 N),(9000,9,R 9 5164470 N),(900,9,R 9 5163958 N),(90,9,R 9 5163958 N),(9,9,R 9 5163958 N),(1,8,R 8 641397 (F [2,3,4,5,7])),(800000,10,R 10 41316350 N),(90000,9,R 9 5164022 N),(9000,9,R 9 5164022 N),(900,9,R 9 5159926 N),(90,9,R 9 5164470 N),(9,9,R 9 5164470 N),(1,8,R 8 645493 (F [2,3,4,5,7])),(80000,9,R 9 5164542 N),(9000,9,R 9 5164022 N),(900,9,R 9 5159926 N),(90,9,R 9 5164470 N),(9,9,R 9 5164470 N),(1,8,R 8 645493 (F [2,3,4,5,7])),(8000,9,R 9 5131262 N),(900,9,R 9 5131254 N),(90,9,R 9 5164470 N),(9,9,R 9 5164470 N),(1,8,R 8 645493 (F [2,3,4,5,7])),(800,9,R 9 5164022 N),(90,9,R 9 5159926 N),(9,9,R 9 5159926 N),(1,9,R 9 5163813 (F [0,2,3,4,5,7,9])),(80,9,R 9 5164022 N),(9,9,R 9 5131254 N),(1,9,R 9 5163365 (F [0,2,3,4,5,7,9])),(8,9,R 9 5164022 N),(1,9,R 9 5131117 (F [0,1,2,3,4,5,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(6000000,10,R 4 3509 (X 4800000 (R 6 10084 N) (X 1000000 (R 6 10020 N) (X 198000 (R 6 10086 N) (R 6 10084 N))))),(900000,8,R 4 2485 (X 690000 (R 4 156 N) (X 100000 (R 4 156 N) (X 90000 (R 4 156 N) (R 4 157 N))))),(90000,8,R 4 2421 (X 78000 (R 4 156 N) (X 9700 (R 4 156 N) (X 2200 (R 4 156 N) (R 4 156 N))))),(9000,8,R 4 2485 (X 7800 (R 4 156 N) (X 980 (R 4 157 N) (X 210 (R 4 156 N) (R 4 156 N))))),(900,8,R 3 438 (X 790 (R 5 1251 N) (X 100 (R 5 1251 N) (R 5 1251 N)))),(90,10,R 5 23925 (X 89 (R 5 1252 N) (R 5 1260 N))),(8,9,R 9 5127094 N),(1,8,R 8 645485 (F [0,2,3,5,7,9])),(1,9,R 9 5131109 (F [0,2,3,4,5,7,9])),(800000,10,R 4 3509 (X 690000 (R 6 10020 N) (R 6 10086 N))),(40000,7,R 7 79059 N),(60000,9,R 9 5164534 N),(90000,10,R 10 41316350 N),(9000,10,R 10 41312190 N),(900,10,R 10 41312190 N),(90,10,R 10 41316342 N),(8,9,R 9 5164398 N),(1,9,R 9 5163373 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 5131182 (F [0,1,2,3,4,5,7])),(700000,8,R 4 2421 (X 590000 (R 4 156 N) (X 90000 (R 4 156 N) (R 4 157 N)))),(90000,8,R 3 438 (X 78000 (R 5 1251 N) (X 9400 (R 5 1251 N) (X 2400 (R 5 1260 N) (R 5 1252 N))))),(9000,10,R 5 23925 (X 8800 (R 5 1252 N) (R 5 1260 N))),(900,10,R 5 23925 (X 880 (R 5 1252 N) (R 5 1260 N))),(90,10,R 3 438 (X 89 (R 7 80165 N) (R 7 80110 N))),(8,9,R 9 5131190 N),(1,8,R 8 645493 (F [0,2,3,5,9])),(1,9,R 9 5131117 (F [0,2,3,4,5,7,9])),(90000,9,R 9 5164534 N),(9000,9,R 9 5131254 N),(900,9,R 9 5163958 N),(90,9,R 9 5163958 N),(9,9,R 9 5163958 N),(1,9,R 9 5130597 (F [0,2,3,4,5,7,9])),(20000,7,R 1 3 (R 6 9874 N)),(60000,9,R 9 5131775 N),(9000,9,R 9 5164022 N),(900,9,R 9 5131254 N),(90,9,R 9 5164470 N),(9,9,R 9 5164470 N),(1,9,R 9 5130597 (F [0,2,3,4,5,7,9])),(8000,9,R 9 5164534 N),(900,9,R 9 5164470 N),(90,9,R 9 5163958 N),(9,9,R 9 5163958 N),(1,9,R 9 5130597 (F [0,2,3,4,5,7,9]))] 8987999900 8998999000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_4 : PLift (items tier_T3a 13 [(800,9,R 9 5164022 N),(90,9,R 9 5163958 N),(9,9,R 9 5163958 N),(1,9,R 9 5130597 (F [0,2,3,4,5,7,9])),(80,9,R 9 5131254 N),(9,9,R 9 5164470 N),(1,9,R 9 5130597 (F [0,2,3,4,5,7,9])),(8,9,R 9 5159926 N),(1,9,R 9 5163373 (F [0,1,2,3,4,5,7,9])),(1,9,R 9 5163886 (F [0,1,2,3,4,5,7,9,17])),(600000,10,R 5 19829 (X 480000 (R 5 1252 N) (X 100000 (R 5 1252 N) (X 19000 (R 5 1251 N) (X 990 (R 5 1251 N) (R 5 1252 N)))))),(90000,8,R 4 2485 (X 69000 (R 4 156 N) (X 10000 (R 4 156 N) (X 9000 (R 4 156 N) (R 4 156 N))))),(9000,8,R 4 2485 (X 7800 (R 4 156 N) (X 1000 (R 4 157 N) (R 4 156 N)))),(900,8,R 4 2485 (X 780 (R 4 156 N) (X 100 (R 4 156 N) (R 4 157 N)))),(90,10,R 4 3509 (X 89 (R 6 10019 N) (R 6 10020 N))),(8,9,R 9 5164462 N),(1,9,R 9 5163885 (F [0,3,5,9])),(1,9,R 9 5130604 (F [0,2,3,4,5,7,9])),(80000,10,R 4 3509 (X 69000 (R 6 10020 N) (R 6 10085 N))),(10000,9,R 9 5164023 N),(9000,10,R 10 41316350 N),(900,10,R 10 41312190 N),(90,10,R 10 41312190 N),(8,9,R 9 5163886 N),(1,9,R 9 5130605 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 5163950 (F [0,1,2,3,4,5,7])),(70000,8,R 4 2421 (X 59000 (R 4 156 N) (X 9000 (R 4 156 N) (R 4 156 N)))),(9000,8,R 4 2485 (X 7800 (R 4 156 N) (X 880 (R 4 157 N) (X 210 (R 4 156 N) (X 100 (R 4 156 N) (R 4 157 N)))))),(900,10,R 5 19829 (X 880 (R 5 1252 N) (R 5 1260 N))),(90,10,R 3 438 (X 89 (R 7 80677 N) (R 7 80110 N))),(8,9,R 9 5131190 N),(1,9,R 9 5163885 (F [0,3,5,9])),(1,9,R 9 5163373 (F [0,2,3,4,5,7,9])),(9000,9,R 9 5164534 N),(900,9,R 9 5131254 N),(90,9,R 9 5164470 N),(9,9,R 9 5164470 N),(1,8,R 8 645557 (F [2,3,4,5,7])),(3000,7,R 7 79059 N),(5000,9,R 9 5131263 N),(900,9,R 9 5164022 N),(90,9,R 9 5164526 N),(9,9,R 9 5164014 N),(1,9,R 9 5163876 (F [0,2,3,4,5,7,9])),(800,9,R 9 5164030 N),(90,9,R 9 5164526 N),(9,9,R 9 5164526 N),(1,9,R 9 5163876 (F [0,2,3,4,5,7,9])),(80,9,R 9 5164022 N),(9,9,R 9 5164022 N),(1,9,R 9 5130597 (F [0,2,3,4,5,7,9])),(8,9,R 9 5164022 N),(1,9,R 9 5131117 (F [0,1,2,3,4,5,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(60000,10,R 4 3509 (X 49000 (R 6 10020 N) (X 10000 (R 6 10021 N) (R 6 10085 N)))),(9000,8,R 4 2421 (X 6900 (R 4 156 N) (X 1000 (R 4 156 N) (X 900 (R 4 156 N) (R 4 156 N))))),(900,8,R 3 438 (X 790 (R 5 1252 N) (X 100 (R 5 1252 N) (R 5 1251 N)))),(90,10,R 5 23925 (X 89 (R 5 1252 N) (R 5 1260 N))),(8,9,R 9 5131190 N),(1,9,R 9 5163885 (F [0,3,5,9])),(1,9,R 9 5163372 (F [0,2,3,4,5,7,9])),(8000,10,R 4 3509 (X 7800 (R 6 10086 N) (R 6 10084 N))),(1000,9,R 9 5131255 N),(900,10,R 10 41312254 N),(90,10,R 10 41312190 N),(8,9,R 9 5163438 N),(1,9,R 9 5163373 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7,9,13])),(7000,8,R 4 2421 (X 5900 (R 4 156 N) (X 900 (R 4 156 N) (R 4 156 N)))),(900,10,R 5 23925 (X 880 (R 5 1252 N) (R 5 1260 N))),(90,10,R 3 438 (X 89 (R 7 80109 N) (R 7 80174 N))),(8,9,R 9 5163958 N),(1,8,R 8 645493 (F [0,2,3,5,9])),(1,9,R 9 5131117 (F [0,2,3,4,5,7,9])),(900,9,R 9 5164022 N),(90,9,R 9 5164526 N),(9,9,R 9 5164526 N),(1,9,R 9 5130597 (F [0,2,3,4,5,7,9])),(800,9,R 9 5164543 N),(90,9,R 9 5164022 N),(9,9,R 9 5131254 N),(1,9,R 9 5130597 (F [0,2,3,4,5,7,9])),(20,7,R 7 79058 N)] 8998999000 8999989920 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_5 : PLift (items tier_T3a 13 [(60,9,R 9 5164022 N),(9,9,R 9 5164526 N),(1,9,R 9 5163876 (F [0,2,3,4,5,7,9])),(8,9,R 9 5164022 N),(1,9,R 9 5131117 (F [0,1,2,3,4,5,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(6000,10,R 4 3509 (X 4900 (R 6 10020 N) (X 1000 (R 6 10084 N) (R 6 10085 N)))),(900,8,R 3 438 (X 760 (R 5 1260 N) (X 130 (R 5 1251 N) (R 5 1251 N)))),(90,10,R 5 23925 (X 89 (R 5 1252 N) (R 5 1260 N))),(8,9,R 9 5131190 N),(1,8,R 8 641389 (F [0,2,3,5,7,9])),(1,9,R 9 5163372 (F [0,2,3,4,5,7,9])),(800,10,R 4 3509 (X 780 (R 6 10086 N) (R 6 10021 N))),(100,9,R 9 5131255 N),(90,10,R 10 41316350 N),(8,9,R 9 5163950 N),(1,9,R 9 5131117 (F [0,1,2,3,4,5,6,7])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(700,8,R 4 2485 (X 590 (R 4 156 N) (X 90 (R 4 156 N) (R 4 156 N)))),(90,10,R 3 438 (X 89 (R 7 80173 N) (R 7 80174 N))),(8,9,R 9 5131702 N),(1,8,R 8 645557 (F [0,2,3,5,9])),(1,9,R 9 5131117 (F [0,2,3,4,5,7,9])),(90,9,R 9 5164022 N),(9,9,R 9 5164022 N),(1,9,R 9 5131109 (F [0,2,3,4,5,7,9])),(80,9,R 9 5164543 N),(9,9,R 9 5164022 N),(1,9,R 9 5163365 (F [0,2,3,4,5,7,9])),(8,9,R 9 5164030 N),(1,9,R 9 5163373 (F [0,1,2,3,4,5,6,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(600,10,R 3 438 (X 580 (R 7 80686 N) (R 7 80174 N))),(90,10,R 4 3509 (X 89 (R 6 10086 N) (R 6 10084 N))),(8,9,R 9 5163958 N),(1,8,R 8 645485 (F [0,2,3,5,7,9])),(1,9,R 9 5163884 (F [0,2,3,4,5,7,9])),(60,8,R 6 121197 (X 59 (R 2 2 N) (R 2 2 N))),(20,9,R 9 5163950 N),(10,9,R 9 5131263 N),(8,9,R 9 5164526 N),(1,9,R 9 5131117 (F [0,1,2,3,4,5,6,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(70,10,R 4 3509 (X 69 (R 6 10011 N) (R 6 10021 N))),(8,9,R 9 5131254 N),(1,9,R 9 5163884 (F [0,3,4,5,7,9])),(1,9,R 9 5131117 (F [0,2,3,4,5,6,7,9])),(9,9,R 9 5164030 N),(1,9,R 9 5131116 (F [0,2,3,4,5,7,9])),(8,10,R 10 41050110 N),(1,9,R 9 5131182 (F [0,2,3,4,5,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(40,8,R 6 121197 (X 39 (R 2 2 N) (R 2 2 N))),(20,10,R 10 41312255 N),(8,9,R 9 5131767 N),(1,9,R 9 5130605 (F [0,3,4,5,7,9])),(1,9,R 9 5131116 (F [0,2,3,4,5,6,7,9,11])),(7,9,R 9 5164030 N),(1,9,R 9 5164462 (F [0,3,5])),(1,9,R 9 5131117 (F [0,1,2,3,4,5,6,7,9,11,13])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(6,9,R 9 5163886 N),(1,9,R 9 5131117 (F [0,3,4,5,7,9])),(1,9,R 9 5164398 (F [0,3,4,5,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(4,9,R 9 5163949 N),(1,8,R 8 645557 (F [0,3,6,9])),(1,9,R 9 5131117 (F [0,2,3,4,5,6,7,9,11])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(100000000,7,R 7 47397 N),(60000000,7,R 4 2349 (X 36000000 (R 3 11 N) (R 3 11 N))),(40000000,8,R 5 22957 (X 29000000 (R 3 11 N) (X 10000000 (R 3 11 N) (R 3 11 N)))),(50000000,7,R 7 47388 N),(50000000,8,R 5 18861 (X 46000000 (R 3 19 N) (X 3900000 (R 3 11 N) (R 3 19 N)))),(50000000,8,R 5 22893 (X 35000000 (R 3 19 N) (X 2900000 (R 3 19 N) (X 5000000 (R 3 19 N) (R 3 11 N))))),(8000000,7,R 4 2869 (X 5800000 (R 3 19 N) (X 1030000 (R 3 19 N) (X 750000 (R 3 11 N) (X 200000 (R 3 11 N) (R 3 11 N)))))),(2000000,9,R 9 5164543 N)] 8999989920 9360000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_6 : PLift (items tier_T3a 13 [(20000000,9,R 9 5131255 N),(10000000,8,R 8 645421 N),(9000000,8,R 4 2485 (X 5900000 (R 4 156 N) (X 1000000 (R 4 157 N) (X 1080000 (R 4 156 N) (X 34000 (R 4 157 N) (R 4 155 N)))))),(600000,8,R 8 645484 N),(400000,9,R 9 5131255 N),(40000000,8,R 6 121124 (X 38000000 (R 2 1 N) (R 2 1 N))),(30000000,8,R 5 22957 (X 17800000 (R 3 19 N) (X 6400000 (R 3 19 N) (X 4700000 (R 3 11 N) (R 3 11 N))))),(8000000,8,R 5 22884 (X 5800000 (R 3 11 N) (X 1000000 (R 3 19 N) (X 740000 (R 3 19 N) (X 240000 (R 3 11 N) (R 3 19 N)))))),(2000000,9,R 9 5131255 N),(10000000,8,R 4 2485 (X 9900000 (R 4 92 N) (R 4 92 N))),(6000000,7,R 4 2349 (X 5900000 (R 3 19 N) (R 3 11 N))),(4000000,9,R 9 5164031 N),(30000000,8,R 5 22957 (X 16000000 (R 3 19 N) (X 3800000 (R 3 11 N) (X 198000 (R 3 11 N) (X 10000 (R 3 19 N) (R 3 11 N)))))),(7000000,7,R 5 15149 (X 5600000 (R 2 2 N) (X 390000 (R 2 2 N) (X 77000 (R 2 2 N) (R 2 1 N))))),(3000000,9,R 9 5163958 N),(10000000,8,R 5 22884 (X 8900000 (R 3 19 N) (X 880000 (R 3 19 N) (R 3 11 N)))),(3000000,7,R 7 80173 N),(6000000,8,R 3 438 (X 4700000 (R 5 1260 N) (X 290000 (R 5 1260 N) (X 12500 (R 5 1260 N) (R 5 732 N))))),(200000,7,R 7 80147 N),(800000,9,R 9 5164031 N),(10000000,8,R 3 438 (X 7900000 (R 5 1260 N) (X 1000000 (R 5 740 N) (X 1080000 (R 5 1260 N) (R 5 1260 N))))),(5000000,7,R 4 2869 (X 3400000 (R 3 19 N) (X 380000 (R 3 11 N) (X 290000 (R 3 19 N) (X 920000 (R 3 19 N) (R 3 18 N)))))),(900000,8,R 5 22957 (X 620000 (R 3 19 N) (X 158000 (R 3 19 N) (X 44000 (R 3 19 N) (R 3 11 N))))),(90000,8,R 5 22893 (X 68000 (R 3 19 N) (X 9800 (R 3 11 N) (X 5100 (R 3 19 N) (R 3 11 N))))),(9000,8,R 5 22893 (X 6800 (R 3 19 N) (X 980 (R 3 11 N) (X 510 (R 3 19 N) (R 3 11 N))))),(900,8,R 5 22893 (X 680 (R 3 19 N) (X 98 (R 3 11 N) (X 42 (R 3 19 N) (R 3 11 N))))),(90,9,R 9 5164471 N),(8,9,R 9 5164534 N),(1,8,R 8 645477 (F [0,6,14])),(1,8,R 8 645429 (F [0,6])),(2000000,9,R 9 5131262 N),(1000000,8,R 8 645493 N),(900000,10,R 3 438 (X 780000 (R 7 80687 N) (X 96000 (R 7 80695 N) (R 7 80156 N)))),(90000,9,R 9 5164031 N),(9000,9,R 9 5131255 N),(900,9,R 9 5131255 N),(90,9,R 9 5164015 N),(9,10,R 10 41312255 N),(1,9,R 9 5164462 (F [0,1,2,4,6])),(7000000,8,R 5 22893 (X 5300000 (R 3 19 N) (X 840000 (R 3 19 N) (X 820000 (R 3 19 N) (R 3 11 N))))),(200000,7,R 7 79635 N),(800000,9,R 9 5164031 N),(1000000,8,R 5 22957 (X 900000 (R 3 19 N) (X 99000 (R 3 11 N) (R 3 19 N)))),(900000,8,R 4 2485 (X 790000 (R 4 156 N) (X 82000 (R 4 157 N) (R 4 156 N)))),(100000,9,R 9 5164535 N),(3000000,7,R 4 2341 (X 1780000 (R 3 19 N) (X 210000 (R 3 19 N) (X 37000 (R 3 19 N) (R 3 11 N))))),(2000000,10,R 4 3509 (X 980000 (R 6 10086 N) (X 22000 (R 6 10086 N) (R 6 10018 N)))),(900000,8,R 3 438 (X 580000 (R 5 740 N) (X 200000 (R 5 740 N) (X 27000 (R 5 1260 N) (R 5 1236 N))))),(100000,9,R 9 5164543 N),(1000000,8,R 3 438 (X 850000 (R 5 1260 N) (X 147000 (R 5 1260 N) (R 5 1260 N)))),(500000,8,R 5 22884 (X 360000 (R 3 19 N) (X 62000 (R 3 19 N) (R 3 19 N)))),(100000,10,R 10 41316351 N),(300000,10,R 3 438 (X 204000 (R 7 80695 N) (R 7 80684 N))),(90000,10,R 3 438 (X 78000 (R 7 80694 N) (X 11000 (R 7 80695 N) (R 7 80163 N)))),(9000,9,R 9 5164031 N),(900,9,R 9 5164023 N),(90,9,R 9 5164542 N),(9,10,R 10 41316351 N),(1,9,R 9 5163950 (F [0,1,2,4,6])),(400000,7,R 7 47396 N),(400000,9,R 9 5164543 N),(200000,9,R 9 5164535 N),(200000,8,R 8 641324 N),(400000,10,R 3 438 (X 220000 (R 7 80695 N) (X 138000 (R 7 80175 N) (X 38000 (R 7 80695 N) (X 3900 (R 7 80687 N) (R 7 80695 N)))))),(100000,8,R 4 2485 (X 79000 (R 4 92 N) (X 17000 (R 4 156 N) (R 4 157 N)))),(60000,10,R 10 41316351 N),(30000,10,R 3 438 (X 20700 (R 7 80695 N) (R 7 80684 N))),(8000,9,R 9 5164543 N),(1000,8,R 8 645549 N),(900,9,R 9 5164031 N),(90,9,R 9 5164535 N),(8,9,R 9 5164022 N),(1,9,R 9 5163950 (F [0,1,2,6])),(1,9,R 9 5164462 (F [0,1,2,4,6])),(40000,7,R 5 14619 (X 38000 (R 2 1 N) (R 2 1 N))),(40000,9,R 9 5164535 N),(20000,9,R 9 5131255 N),(50000,10,R 4 3509 (X 38000 (R 6 10086 N) (X 5200 (R 6 10086 N) (R 6 5922 N)))),(2000,7,R 7 80164 N),(8000,10,R 10 41316351 N),(10000,8,R 4 2485 (X 8800 (R 4 157 N) (R 4 157 N))),(6000,9,R 9 5164543 N)] 9360000000 9599976000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_7 : PLift (items tier_T3a 13 [(3000,10,R 3 438 (X 2300 (R 7 80695 N) (R 7 80676 N))),(800,9,R 9 5164031 N),(100,8,R 8 645485 N),(90,9,R 9 5164535 N),(8,9,R 9 5164022 N),(1,9,R 9 5163885 (F [0,1,2,4,5,6,7])),(1,9,R 9 5164462 (F [0,1,2,4,6])),(4000,7,R 5 14619 (X 3800 (R 2 1 N) (R 2 1 N))),(4000,9,R 9 5164023 N),(2000,9,R 9 5164542 N),(5000,10,R 4 3509 (X 3800 (R 6 10086 N) (X 560 (R 6 10086 N) (R 6 5922 N)))),(200,7,R 7 80164 N),(800,10,R 10 41316351 N),(1000,8,R 4 2485 (X 890 (R 4 157 N) (R 4 157 N))),(600,9,R 9 5164031 N),(300,10,R 3 438 (X 230 (R 7 80695 N) (R 7 80172 N))),(80,9,R 9 5164031 N),(10,8,R 8 645549 N),(8,9,R 9 5164542 N),(1,9,R 9 5164462 (F [0,1,2,6])),(1,9,R 9 5163958 (F [0,1,2,4,6])),(400,7,R 5 14619 (X 380 (R 2 1 N) (R 2 1 N))),(400,9,R 9 5164023 N),(200,9,R 9 5131255 N),(500,10,R 4 3509 (X 380 (R 6 10086 N) (X 44 (R 6 10086 N) (R 6 10018 N)))),(20,7,R 7 80164 N),(70,9,R 9 5164022 N),(9,9,R 9 5164031 N),(1,8,R 8 641462 (F [0,1,6])),(100,9,R 9 5164527 N),(60,9,R 9 5131775 N),(20,9,R 9 5164030 N),(10,8,R 8 645494 N),(7,9,R 9 5164023 N),(1,9,R 9 5163949 (F [0,6])),(1,9,R 9 5163877 (F [0,1,2,3,4,5,6,7,14,16])),(1,9,R 9 5131182 (F [0,1,2,3,4,5,6,7])),(40,7,R 7 47396 N),(40,9,R 9 5164535 N),(20,9,R 9 5131775 N),(40,9,R 9 5164023 N),(10,8,R 8 641397 N),(7,9,R 9 5164543 N),(1,8,R 8 645494 (F [0,6])),(1,9,R 9 5163950 (F [0,6])),(1,9,R 9 5163958 (F [0,6])),(9,9,R 9 5164023 N),(1,9,R 9 3066733 (F [0,4,5,6,7])),(5,9,R 9 5164543 N),(1,8,R 8 645557 (F [0,6])),(1,9,R 9 5164462 (F [0,6,14])),(1,9,R 9 5164534 (F [0,6])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(6,9,R 9 5131758 N),(1,9,R 9 3033965 (F [0,4,5,6,7])),(1,8,R 8 641389 (F [0,3,4,5,6,7,9,14])),(1,9,R 9 5163886 (F [0,3,4,5,6,7,9,14])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(2,9,R 9 5164014 N),(1,8,R 8 379180 (F [0,6,14,16])),(1,8,R 8 379253 (F [0,6,14,16])),(1,8,R 8 645429 (F [0,1,3,4,6,7,14,16])),(1,9,R 9 3066798 (F [0,1,3,4,6,7,14,16])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(50000000,8,R 5 22884 (X 48000000 (R 3 19 N) (R 3 11 N))),(20000000,8,R 4 2485 (X 9900000 (R 4 156 N) (X 4000000 (R 4 157 N) (X 6000000 (R 4 157 N) (R 4 157 N))))),(5000000,7,R 7 80676 N),(5000000,9,R 9 5164535 N),(9000000,9,R 9 5164543 N),(900000,9,R 9 5164022 N),(90000,9,R 9 5164022 N),(10000,10,R 10 41316351 N),(8000000,9,R 9 5164031 N),(400000,7,R 7 79132 N),(600000,10,R 10 41312255 N)] 9599976000 9699000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_8 : PLift (items tier_T3a 13 [(800000,9,R 9 5164030 N),(40000,7,R 7 79132 N),(60000,9,R 9 5164543 N),(80000,9,R 9 5131254 N),(10000,9,R 9 5164031 N),(8000,9,R 9 5131254 N),(1000,9,R 9 5164023 N),(900,10,R 10 41316351 N),(90,10,R 10 41316351 N),(8,9,R 9 5159926 N),(1,9,R 9 5163813 (F [0,1,2,3,4,5,6,7,9,13,15])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(30000000,8,R 3 365 (X 20000000 (R 5 1260 N) (R 5 1236 N))),(10000000,8,R 3 438 (X 9800000 (R 5 1252 N) (R 5 1260 N))),(10000000,8,R 4 2421 (X 9900000 (R 4 157 N) (R 4 156 N))),(7000000,8,R 4 2485 (X 5800000 (R 4 92 N) (X 198000 (R 4 156 N) (X 41000 (R 4 157 N) (R 4 155 N))))),(1000000,9,R 9 5131255 N),(1000000,8,R 6 121197 (X 990000 (R 2 1 N) (R 2 2 N))),(200000,7,R 7 79644 N),(700000,9,R 9 5164031 N),(90000,9,R 9 5164023 N),(9000,9,R 9 5131255 N),(900,9,R 9 5131255 N),(90,9,R 9 5164527 N),(8,9,R 9 5131254 N),(1,9,R 9 5163885 (F [0,1,2,4,5,6,7])),(1,9,R 9 5131190 (F [0,1,2,4,6])),(9000000,8,R 3 438 (X 7900000 (R 5 1252 N) (X 440000 (R 5 1260 N) (X 650000 (R 5 740 N) (R 5 1260 N))))),(1000000,9,R 9 5164031 N),(5000000,8,R 4 2421 (X 3800000 (R 4 92 N) (X 1000000 (R 4 157 N) (R 4 154 N)))),(1000000,9,R 9 5164023 N),(1000000,8,R 8 645494 N),(600000,9,R 9 3034030 N),(200000,9,R 9 5164015 N),(100000,8,R 8 645493 N),(80000,9,R 9 5131255 N),(10000,8,R 8 641397 N),(8000,9,R 9 5164542 N),(1000,8,R 8 641397 N),(900,9,R 9 5164031 N),(90,9,R 9 5164031 N),(8,9,R 9 5164022 N),(1,9,R 9 5131117 (F [0,1,2,4,5,6,7])),(1,8,R 8 641397 (F [0,1,2,3,4,5,6,7,8,10,12])),(800000,8,R 8 645558 N),(200000,10,R 10 41312191 N),(600000,9,R 9 5164023 N),(100000,8,R 8 641398 N),(80000,9,R 9 5164023 N),(10000,8,R 8 645493 N),(8000,9,R 9 5131255 N),(1000,8,R 8 641397 N),(800,9,R 9 5164030 N),(100,8,R 8 641397 N),(90,9,R 9 5164543 N),(8,9,R 9 5164030 N),(1,9,R 9 5131117 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 5164398 (F [0,1,2,3,4,5,6,7])),(40000,7,R 7 79644 N),(60000,9,R 9 5164535 N),(60000,9,R 9 5131255 N),(10000,8,R 8 645493 N),(8000,9,R 9 5164023 N),(1000,8,R 8 645493 N),(800,9,R 9 5131255 N),(100,8,R 8 645493 N),(80,9,R 9 5131255 N),(10,8,R 8 645493 N),(8,9,R 9 5131255 N),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 3034030 (F [0,1,2,3,4,5,6,7])),(10000,9,R 9 5164023 N),(6000,9,R 9 5164542 N),(1000,8,R 8 641397 N),(800,9,R 9 5131255 N),(100,8,R 8 641397 N),(80,9,R 9 5164542 N),(10,8,R 8 641397 N),(8,9,R 9 5164030 N),(1,9,R 9 5131117 (F [0,1,2,3,4,5,6,7])),(1,8,R 8 645493 (F [0,1,2,3,4,5,6,7,8,10,12])),(1000,9,R 9 5164023 N)] 9699000000 9779999000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_9 : PLift (items tier_T3a 13 [(600,9,R 9 5164030 N),(100,8,R 8 641397 N),(80,9,R 9 5131255 N),(10,8,R 8 641397 N),(8,9,R 9 5164542 N),(1,9,R 9 5131117 (F [0,1,2,3,4,5,6,7])),(1,8,R 8 645493 (F [0,1,2,3,4,5,6,7,8,10,12])),(100,9,R 9 5164023 N),(60,9,R 9 5164030 N),(10,8,R 8 641397 N),(8,9,R 9 5131255 N),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 3034030 (F [0,1,2,3,4,5,6,7])),(10,9,R 9 5164023 N),(6,9,R 9 5131255 N),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7,16])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(7000000,8,R 3 374 (X 5900000 (R 5 739 N) (X 900000 (R 5 1260 N) (X 190000 (R 5 739 N) (R 5 1260 N))))),(1000000,10,R 10 41316351 N),(400000,7,R 7 80155 N),(500000,9,R 9 5164543 N),(90000,9,R 9 5164015 N),(9000,9,R 9 5164015 N),(900,9,R 9 5164030 N),(90,9,R 9 5164030 N),(9,9,R 9 5164015 N),(1,8,R 8 383349 (F [0,1,2,3,4,5,7,9])),(100000,7,R 7 46298 N),(700000,10,R 10 41316351 N),(90000,9,R 9 5131255 N),(9000,9,R 9 5164015 N),(900,9,R 9 5164030 N),(90,9,R 9 5164534 N),(9,9,R 9 5164030 N),(1,8,R 8 379253 (F [0,1,2,3,4,5,7,9])),(80000,10,R 10 41312255 N),(9000,9,R 9 5164030 N),(900,9,R 9 5164030 N),(90,9,R 9 5164030 N),(9,9,R 9 5164030 N),(1,8,R 8 641397 (F [0,1,2,3,4,5,7,9])),(8000,9,R 9 5164031 N),(900,9,R 9 5164534 N),(90,9,R 9 5164022 N),(9,9,R 9 5164534 N),(1,8,R 8 379253 (F [0,1,2,3,4,5,7,9])),(800,9,R 9 5164535 N),(90,9,R 9 5164022 N),(9,9,R 9 5164534 N),(1,8,R 8 379253 (F [0,1,2,3,4,5,7,9])),(80,9,R 9 5164031 N),(9,9,R 9 5164030 N),(1,9,R 9 5163885 (F [0,1,2,3,4,5,7,9,13])),(8,9,R 9 5164031 N),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(3000000,8,R 4 2412 (X 2500000 (R 4 156 N) (R 4 154 N))),(2000000,8,R 3 438 (X 980000 (R 5 1252 N) (X 19800 (R 5 740 N) (X 870 (R 5 1260 N) (R 5 1252 N))))),(800000,10,R 10 41316351 N),(100000,8,R 5 22893 (X 99000 (R 3 11 N) (R 3 19 N))),(80000,9,R 9 5164542 N),(10000,8,R 8 645429 N),(9000,9,R 9 5164543 N),(900,9,R 9 5164535 N),(90,9,R 9 5164535 N),(8,9,R 9 5164534 N),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7,16])),(1,9,R 9 5163958 (F [0,1,2,4,6])),(800000,8,R 4 2485 (X 790000 (R 4 156 N) (R 4 157 N))),(200000,9,R 9 5164535 N),(200000,7,R 7 80668 N),(400000,9,R 9 5131255 N),(100000,8,R 8 641398 N),(80000,9,R 9 5164543 N)] 9779999000 9797780000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_10 : PLift (items tier_T3a 13 [(10000,8,R 8 645493 N),(8000,9,R 9 5164527 N),(1000,8,R 8 645493 N),(800,9,R 9 5164015 N),(100,8,R 8 645493 N),(90,9,R 9 5164543 N),(8,9,R 9 5164030 N),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7])),(1,8,R 8 645493 (F [0,1,2,3,4,5,6,7,8,10,12])),(100000,10,R 10 41316351 N),(60000,9,R 9 5164527 N),(10000,8,R 8 645493 N),(8000,9,R 9 5131255 N),(1000,8,R 8 645493 N),(800,9,R 9 5164015 N),(100,8,R 8 645493 N),(90,9,R 9 5164543 N),(8,9,R 9 5164030 N),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7])),(1,8,R 8 645493 (F [0,1,2,3,4,5,6,7,8,10,12])),(10000,9,R 9 5164031 N),(6000,9,R 9 5164015 N),(1000,8,R 8 645493 N),(800,9,R 9 5131255 N),(100,8,R 8 645493 N),(80,9,R 9 5164527 N),(10,8,R 8 645493 N),(8,9,R 9 5164527 N),(1,9,R 9 5163950 (F [0,1,2,4,6])),(1,9,R 9 3066798 (F [0,1,2,3,4,5,6,7])),(1000,9,R 9 3066871 N),(600,9,R 9 5164534 N),(100,8,R 8 641397 N),(80,9,R 9 5164015 N),(10,8,R 8 645493 N),(8,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 3034030 (F [0,1,2,3,4,5,6,7])),(100,9,R 9 5164527 N),(60,9,R 9 5164534 N),(10,8,R 8 641397 N),(8,9,R 9 5164527 N),(1,9,R 9 5163950 (F [0,1,2,4,6])),(1,9,R 9 5131182 (F [0,1,2,3,4,5,6,7])),(10,9,R 9 3066871 N),(6,9,R 9 5164030 N),(1,9,R 9 5163950 (F [0,1,2,4,6])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(600000,8,R 1 5 (R 7 80679 N)),(200000,9,R 9 5164543 N),(90000,9,R 9 5164023 N),(9000,9,R 9 5164534 N),(900,9,R 9 5164534 N),(90,9,R 9 5164022 N),(9,9,R 9 5164534 N),(1,8,R 8 645485 (F [0,1,2,3,4,5,7,9,17])),(80000,9,R 9 5164031 N),(9000,9,R 9 5164015 N),(900,9,R 9 5164030 N),(90,9,R 9 5164022 N),(9,9,R 9 5164534 N),(1,8,R 8 645485 (F [0,1,2,3,4,5,7,9,17])),(8000,9,R 9 5164535 N),(900,9,R 9 5164030 N),(90,9,R 9 5164030 N),(9,9,R 9 5164542 N),(1,8,R 8 641397 (F [0,1,2,3,4,5,7,9])),(800,9,R 9 5164527 N),(90,9,R 9 5164534 N),(9,9,R 9 5164534 N),(1,8,R 8 645485 (F [0,1,2,3,4,5,7,9,17])),(80,9,R 9 5164527 N),(9,9,R 9 5164534 N),(1,8,R 8 379253 (F [0,1,2,3,4,5,7,9])),(8,9,R 9 5164015 N),(1,9,R 9 3066733 (F [0,1,2,3,4,5,6,7,9,13,15])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]))] 9797780000 9799000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_11 : PLift (items tier_T3a 13 [(400000,9,R 9 5164022 N),(100000,8,R 6 121197 (X 99000 (R 2 1 N) (R 2 2 N))),(80000,9,R 9 5164535 N),(10000,8,R 8 645549 N),(9000,9,R 9 5164031 N),(900,9,R 9 5164535 N),(90,9,R 9 5164023 N),(8,9,R 9 5164534 N),(1,9,R 9 5131117 (F [0,1,2,3,4,5,6,7,16])),(1,9,R 9 5163958 (F [0,1,2,4,6])),(100000,9,R 9 5164031 N),(60000,9,R 9 5164535 N),(10000,8,R 8 645493 N),(8000,9,R 9 5164023 N),(1000,8,R 8 645493 N),(800,9,R 9 5164015 N),(100,8,R 8 645493 N),(20,7,R 7 80091 N),(70,9,R 9 5164543 N),(8,9,R 9 5164030 N),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7])),(1,8,R 8 645493 (F [0,1,2,3,4,5,6,7,8,10,12])),(10000,9,R 9 5164543 N),(6000,9,R 9 5164030 N),(1000,8,R 8 641397 N),(800,9,R 9 5164015 N),(100,8,R 8 645493 N),(80,9,R 9 5164015 N),(10,8,R 8 641397 N),(8,9,R 9 5164030 N),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 3066286 (F [0,1,2,3,4,5,6,7])),(1000,9,R 9 5164023 N),(600,9,R 9 5164030 N),(100,8,R 8 641397 N),(80,9,R 9 5164015 N),(10,8,R 8 645493 N),(8,9,R 9 5164527 N),(1,9,R 9 5163950 (F [0,1,2,4,6])),(1,9,R 9 3066798 (F [0,1,2,3,4,5,6,7])),(100,9,R 9 5164015 N),(70,9,R 9 5164031 N),(8,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 5163438 (F [0,1,2,3,4,5,6,7])),(10,9,R 9 5164015 N),(6,9,R 9 5164022 N),(1,9,R 9 5131182 (F [0,1,2,4,6])),(1,9,R 9 5163950 (F [0,1,2,3,4,5,6,7])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(60000,8,R 8 645493 N),(20000,9,R 9 5164023 N),(9000,9,R 9 5164015 N),(900,9,R 9 5164022 N),(90,9,R 9 5164022 N),(9,9,R 9 5164022 N),(1,8,R 8 645485 (F [0,1,2,3,4,5,7,9,17])),(8000,9,R 9 5164023 N),(900,9,R 9 5164030 N),(90,9,R 9 5164030 N),(9,9,R 9 5164534 N),(1,8,R 8 645429 (F [0,1,2,3,4,5,7,9])),(800,9,R 9 5164023 N),(90,9,R 9 5164534 N),(9,9,R 9 5164030 N),(1,8,R 8 641397 (F [0,1,2,3,4,5,7,9])),(80,9,R 9 5164015 N),(9,9,R 9 5164534 N),(1,8,R 8 645429 (F [0,1,2,3,4,5,7,9])),(8,9,R 9 5164015 N),(1,9,R 9 3066733 (F [0,1,2,3,4,5,6,7,9,13,15])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(50000,8,R 3 438 (X 38000 (R 5 1252 N) (X 1980 (R 5 1252 N) (X 210 (R 5 1260 N) (R 5 1251 N))))),(8000,9,R 9 5164023 N),(1000,8,R 8 645485 N),(900,9,R 9 5164535 N),(90,9,R 9 5164023 N),(8,9,R 9 5164534 N),(1,9,R 9 5163886 (F [0,1,2,4,6]))] 9799000000 9799959999 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_12 : PLift (items tier_T3a 13 [(1,9,R 9 5163958 (F [0,1,2,4,6])),(10000,9,R 9 5164535 N),(6000,9,R 9 5164023 N),(1000,8,R 8 645493 N),(800,9,R 9 5131255 N),(100,8,R 8 645493 N),(90,9,R 9 5164543 N),(8,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 3034030 (F [0,1,2,3,4,5,6,7])),(1000,9,R 9 5164535 N),(700,9,R 9 5164543 N),(80,9,R 9 5164015 N),(10,8,R 8 645493 N),(8,9,R 9 5164015 N),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 5131182 (F [0,1,2,3,4,5,6,7])),(100,9,R 9 3066871 N),(70,9,R 9 5164543 N),(8,9,R 9 5164527 N),(1,9,R 9 5163950 (F [0,1,2,4,6])),(1,9,R 9 3066798 (F [0,1,2,3,4,5,6,7])),(10,9,R 9 5164015 N),(6,9,R 9 5164022 N),(1,9,R 9 5131182 (F [0,1,2,4,6])),(1,9,R 9 3066798 (F [0,1,2,3,4,5,6,7])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(6000,8,R 8 645493 N),(2000,9,R 9 5164023 N),(900,9,R 9 5164015 N),(90,9,R 9 5164022 N),(9,9,R 9 5164022 N),(1,8,R 8 645429 (F [0,1,2,3,4,5,7,9])),(800,9,R 9 5164023 N),(90,9,R 9 5164030 N),(9,9,R 9 5164542 N),(1,8,R 8 641397 (F [0,1,2,3,4,5,7,9])),(80,9,R 9 5164023 N),(9,9,R 9 5164542 N),(1,8,R 8 383349 (F [0,1,2,3,4,5,7,9])),(8,9,R 9 5164015 N),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(5000,8,R 3 438 (X 3800 (R 5 740 N) (X 198 (R 5 1252 N) (X 10 (R 5 1260 N) (R 5 739 N))))),(800,9,R 9 5164023 N),(100,8,R 8 645485 N),(90,9,R 9 5164535 N),(8,9,R 9 5164030 N),(1,9,R 9 5164398 (F [0,1,2,4,6])),(1,9,R 9 5164470 (F [0,1,2,4,6])),(1000,9,R 9 5164023 N),(600,9,R 9 5164023 N),(100,8,R 8 645493 N),(80,9,R 9 5131255 N),(10,8,R 8 645493 N),(8,9,R 9 5164015 N),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7])),(1,9,R 9 3034030 (F [0,1,2,3,4,5,6,7])),(100,9,R 9 5164535 N),(70,9,R 9 5164543 N),(8,9,R 9 5164015 N),(1,9,R 9 5163950 (F [0,1,2,4,6])),(1,9,R 9 5131182 (F [0,1,2,3,4,5,6,7])),(10,9,R 9 5164023 N),(6,9,R 9 5164030 N),(1,9,R 9 5163950 (F [0,1,2,4,6])),(1,9,R 9 5163950 (F [0,1,2,3,4,5,6,7])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(600,8,R 8 645493 N),(200,9,R 9 3066871 N),(90,9,R 9 5164015 N),(9,9,R 9 5164534 N),(1,8,R 8 383285 (F [0,1,2,3,4,5,7,9])),(80,9,R 9 5164023 N)] 9799959999 9799998980 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_13 : PLift (items tier_T3a 13 [(9,9,R 9 5164542 N),(1,8,R 8 641397 (F [0,1,2,3,4,5,7,9])),(8,9,R 9 5164023 N),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7,9,13,15])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(500,9,R 9 5164535 N),(80,9,R 9 5131255 N),(10,8,R 8 645549 N),(8,9,R 9 5164030 N),(1,9,R 9 5164398 (F [0,1,2,4,6])),(1,9,R 9 5164470 (F [0,1,2,4,6])),(100,9,R 9 5164023 N),(60,9,R 9 5131255 N),(10,8,R 8 645493 N),(8,9,R 9 5164023 N),(1,9,R 9 5163958 (F [0,1,2,4,6])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(10,9,R 9 5164031 N),(6,9,R 9 5164030 N),(1,9,R 9 5163950 (F [0,1,2,4,6])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(60,8,R 8 383349 N),(20,9,R 9 5164023 N),(9,9,R 9 5164023 N),(1,8,R 8 645493 (F [0,1,2,3,4,5,7,9])),(8,9,R 9 5164031 N),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(50,9,R 9 5164535 N),(8,9,R 9 5164023 N),(1,9,R 9 5164462 (F [0,1,2,4,6])),(1,9,R 9 5163950 (F [0,1,2,3,4,5,6,7])),(10,9,R 9 5164031 N),(6,9,R 9 5164023 N),(1,9,R 9 5164462 (F [0,1,2,4,5,6])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(7,9,R 9 5164534 N),(1,8,R 8 645429 (F [0,1,2,3,4,5,6,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(4,9,R 9 5164022 N),(1,9,R 9 3033965 (F [0,1,2,4,5,6,7,14,16])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(30000000,7,R 7 80677 N),(20000000,8,R 4 2485 (X 12800000 (R 4 157 N) (X 6100000 (R 4 92 N) (X 1000000 (R 4 92 N) (R 4 156 N))))),(7000000,8,R 5 22957 (X 5900000 (R 3 11 N) (X 1000000 (R 3 19 N) (R 3 11 N)))),(3000000,9,R 9 5164535 N),(7000000,9,R 9 5163446 N),(2000000,9,R 9 5164543 N),(900000,9,R 9 5164543 N),(90000,9,R 9 5164023 N),(9000,9,R 9 3066871 N),(900,9,R 9 3066871 N),(90,9,R 9 3066871 N),(9,9,R 9 5164023 N),(1,9,R 9 5130605 (F [0,1,2,3,4,5,6,7,9,13,15])),(7000000,10,R 4 3509 (X 5800000 (R 6 10084 N) (X 280000 (R 6 10086 N) (X 910000 (R 6 10085 N) (R 6 10086 N))))),(900000,9,R 9 5164031 N),(20000,7,R 1 4 (R 6 9883 N)),(80000,10,R 10 41316351 N),(700000,8,R 4 2485 (X 690000 (R 4 156 N) (R 4 157 N))),(200000,9,R 9 5164535 N),(90000,9,R 9 5164535 N),(9000,9,R 9 5163511 N)] 9799998980 9878999000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_14 : PLift (items tier_T3a 13 [(900,9,R 9 5163511 N),(90,9,R 9 5163511 N),(9,9,R 9 5163511 N),(1,8,R 8 645557 (F [0,1,2,3,4,5,7,9,17])),(700000,9,R 9 5164023 N),(40000,7,R 7 80668 N),(60000,9,R 9 5164031 N),(20000,7,R 7 79131 N),(70000,9,R 9 5164543 N),(9000,9,R 9 5164023 N),(900,9,R 9 5164527 N),(90,9,R 9 5164542 N),(9,9,R 9 5164527 N),(1,8,R 8 383286 (F [0,1,2,3,4,5,7,9])),(70000,9,R 9 5164527 N),(4000,7,R 7 80668 N),(6000,9,R 9 5164535 N),(9000,9,R 9 5164543 N),(900,9,R 9 5164023 N),(90,9,R 9 5164471 N),(9,9,R 9 5164527 N),(1,8,R 8 645557 (F [0,1,2,3,4,5,7,9])),(7000,9,R 9 5164471 N),(400,7,R 7 80668 N),(600,9,R 9 5164535 N),(900,9,R 9 5164031 N),(90,9,R 9 5164023 N),(9,9,R 9 5163511 N),(1,8,R 8 645557 (F [0,1,2,3,4,5,7,9])),(700,9,R 9 5164471 N),(40,7,R 7 80668 N),(60,9,R 9 5164031 N),(90,9,R 9 5164543 N),(9,9,R 9 5164535 N),(1,8,R 8 645494 (F [0,1,2,3,4,5,7,9])),(70,9,R 9 5163511 N),(9,9,R 9 5164023 N),(1,9,R 9 5130597 (F [0,1,2,3,4,5,6,7,9,13,15,18])),(8,9,R 9 5164022 N),(1,8,R 8 641398 (F [0,1,2,3,4,5,7,9])),(1,9,R 9 5131045 (F [0,1,2,3,4,5,6,7,9,11,13,15,18])),(7,9,R 9 5164535 N),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(2000000,7,R 7 79643 N),(5000000,9,R 9 5164543 N),(400000,7,R 1 4 (R 6 10011 N)),(500000,9,R 9 5164543 N),(90000,9,R 9 5164543 N),(9000,9,R 9 5164031 N),(900,9,R 9 5164031 N),(90,9,R 9 5164031 N),(9,9,R 9 5164031 N),(1,9,R 9 5164454 (F [0,2,3,4,5,7,9])),(800000,9,R 9 5164023 N),(90000,9,R 9 5164023 N),(9000,9,R 9 5163511 N),(900,9,R 9 5163511 N),(90,9,R 9 5163511 N),(9,9,R 9 5163511 N),(1,8,R 8 383349 (F [0,2,3,4,5,7,9])),(80000,9,R 9 3066871 N),(9000,9,R 9 3066871 N),(900,9,R 9 5164542 N),(90,9,R 9 5164542 N),(9,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,3,4,5,7,9])),(8000,9,R 9 5164542 N),(900,9,R 9 5164542 N),(90,9,R 9 5164542 N),(9,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,3,4,5,7,9])),(800,9,R 9 5164542 N),(90,9,R 9 5164542 N)] 9878999000 9888999890 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_15 : PLift (items tier_T3a 13 [(9,9,R 9 5164542 N),(1,9,R 9 3066733 (F [0,3,4,5,7,9,13])),(80,9,R 9 5164030 N),(9,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,2,3,4,5,7,9,13])),(8,9,R 9 5164030 N),(1,9,R 9 5164534 (F [4,5])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(700000,9,R 9 5164535 N),(90000,9,R 9 5164535 N),(9000,9,R 9 5164023 N),(900,9,R 9 5164023 N),(90,9,R 9 5164023 N),(9,9,R 9 5164023 N),(1,9,R 9 5164461 (F [0,2,3,4,5,7,9])),(80000,9,R 9 5163511 N),(9000,9,R 9 5163511 N),(900,9,R 9 5164542 N),(90,9,R 9 5164542 N),(9,9,R 9 5164542 N),(1,8,R 8 645558 (F [2,3,4,5,7,9])),(8000,9,R 9 5164542 N),(900,9,R 9 5163511 N),(90,9,R 9 5164542 N),(9,9,R 9 5164542 N),(1,9,R 9 3066733 (F [0,3,4,5,7,9,13])),(800,9,R 9 5164542 N),(90,9,R 9 5164542 N),(9,9,R 9 5164542 N),(1,9,R 9 3066733 (F [0,3,4,5,7,9,13])),(80,9,R 9 5164542 N),(9,9,R 9 5164542 N),(1,9,R 9 3066733 (F [0,3,4,5,7,9,13])),(8,9,R 9 5164542 N),(1,8,R 8 645493 (F [0,1,2,3,4,5,7,9])),(1,9,R 9 5163446 (F [0,2,3,4,5,7,9])),(70000,9,R 9 5164542 N),(9000,9,R 9 5164023 N),(900,9,R 9 5164023 N),(90,9,R 9 3066871 N),(9,9,R 9 5164023 N),(1,8,R 8 645430 (F [0,1,2,3,4,5,7,9,17])),(8000,9,R 9 5164542 N),(900,9,R 9 5164542 N),(90,9,R 9 5164542 N),(9,9,R 9 5164542 N),(1,8,R 8 383349 (F [0,2,3,4,5,7,9])),(800,9,R 9 5164542 N),(90,9,R 9 5164542 N),(9,9,R 9 5164542 N),(1,9,R 9 3066733 (F [0,3,4,5,7,9,13])),(80,9,R 9 5164542 N),(9,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,3,4,5,7,9,13])),(8,9,R 9 5164542 N),(1,8,R 8 645493 (F [0,1,2,3,4,5,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(7000,9,R 9 5164542 N),(900,9,R 9 5164023 N),(90,9,R 9 3066871 N),(9,9,R 9 5164023 N),(1,8,R 8 645430 (F [0,1,2,3,4,5,7,9,17])),(800,9,R 9 5164542 N),(90,9,R 9 5164542 N),(9,9,R 9 5164542 N),(1,8,R 8 645558 (F [2,3,4,5,7,9])),(80,9,R 9 5164542 N),(9,9,R 9 5163511 N),(1,9,R 9 3066733 (F [0,3,4,5,7,9,13])),(8,9,R 9 5164542 N),(1,8,R 8 645493 (F [0,1,2,3,4,5,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]))] 9888999890 9889999000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_16 : PLift (items tier_T3a 13 [(700,9,R 9 5164030 N),(90,9,R 9 3066871 N),(9,9,R 9 5164023 N),(1,8,R 8 645430 (F [0,1,2,3,4,5,7,9,17])),(80,9,R 9 5164542 N),(9,9,R 9 5163511 N),(1,8,R 8 645558 (F [2,3,4,5,7,9])),(8,9,R 9 5164542 N),(1,8,R 8 645493 (F [0,1,2,3,4,5,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(70,9,R 9 5164030 N),(9,9,R 9 5164023 N),(1,9,R 9 5131109 (F [0,1,2,3,4,5,6,7,9,13,15])),(8,9,R 9 5164542 N),(1,8,R 8 383413 (F [0,1,2,3,4,5,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(7,9,R 9 5164030 N),(1,9,R 9 5163877 (F [0,1,2,3,4,5,6,7,9,13,15])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(5000000,8,R 3 438 (X 4700000 (R 5 1252 N) (R 5 1252 N))),(200000,7,R 2 27 (R 5 1250 N)),(800000,9,R 9 5164031 N),(900000,9,R 9 5164031 N),(90000,9,R 9 3066871 N),(9000,9,R 9 5159927 N),(900,9,R 9 5164542 N),(90,9,R 9 5164542 N),(9,9,R 9 3066871 N),(1,9,R 9 5163949 (F [0,2,3,4,5,7,9])),(700000,9,R 9 5131262 N),(90000,9,R 9 5164534 N),(7000,8,R 7 645484 (X 6900 (R 1 0 N) (R 1 0 N))),(3000,10,R 10 41316351 N),(90000,9,R 9 5164031 N),(9000,9,R 9 5164023 N),(900,9,R 9 5164023 N),(90,9,R 9 5164023 N),(9,9,R 9 5164023 N),(1,9,R 9 5131109 (F [0,1,2,3,4,5,6,7,9,13,15])),(10000,7,R 7 79123 N),(70000,10,R 10 41316351 N),(9000,9,R 9 5164023 N),(900,9,R 9 5164023 N),(90,9,R 9 3066871 N),(9,9,R 9 5164023 N),(1,8,R 8 645557 (F [0,1,2,3,4,5,7,9,17])),(5000,7,R 6 80677 (X 4900 (R 1 0 N) (R 1 0 N))),(3000,9,R 9 5164543 N),(900,9,R 9 5164023 N),(90,9,R 9 3066871 N),(9,9,R 9 5164023 N),(1,8,R 8 383350 (F [0,1,2,3,4,5,7,9])),(800,9,R 9 5164543 N),(90,9,R 9 5164023 N),(9,9,R 9 5164023 N),(1,8,R 8 383350 (F [0,1,2,3,4,5,7,9])),(80,9,R 9 5164031 N),(9,9,R 9 5164023 N),(1,8,R 8 383350 (F [0,1,2,3,4,5,7,9])),(8,9,R 9 5164031 N),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(700000,9,R 9 5164031 N),(20000,7,R 7 79643 N),(70000,9,R 9 5164543 N),(9000,9,R 9 5164031 N),(900,9,R 9 5164031 N),(90,9,R 9 5164031 N),(9,9,R 9 5164031 N),(1,9,R 9 3066798 (F [0,2,3,4,5,7,9]))] 9889999000 9898800000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_17 : PLift (items tier_T3a 13 [(80000,9,R 9 5164023 N),(9000,9,R 9 3066871 N),(900,9,R 9 5164542 N),(90,9,R 9 5164030 N),(9,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,3,4,5,7,9])),(8000,9,R 9 5159927 N),(900,9,R 9 5164030 N),(90,9,R 9 5164030 N),(9,9,R 9 5164030 N),(1,9,R 9 5163885 (F [0,3,4,5,7,9])),(800,9,R 9 5164030 N),(90,9,R 9 5164030 N),(9,9,R 9 5164030 N),(1,9,R 9 5163885 (F [0,3,4,5,7,9])),(80,9,R 9 5164030 N),(9,9,R 9 5164030 N),(1,9,R 9 5163885 (F [0,2,3,4,5,7,9,13])),(8,9,R 9 5164030 N),(1,9,R 9 5163885 (F [0,2,3,4,5,7,9,13,15])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(70000,9,R 9 5164023 N),(9000,9,R 9 5164031 N),(900,9,R 9 5164023 N),(90,9,R 9 5164023 N),(9,9,R 9 5164023 N),(1,9,R 9 5163886 (F [0,2,3,4,5,7,9])),(8000,9,R 9 5159927 N),(900,9,R 9 3066871 N),(90,9,R 9 5164030 N),(9,9,R 9 5164030 N),(1,9,R 9 5163885 (F [0,3,4,5,7,9])),(800,9,R 9 5164542 N),(90,9,R 9 5164542 N),(9,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,3,4,5,7,9])),(80,9,R 9 5164030 N),(9,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,3,4,5,7,9])),(8,9,R 9 5164030 N),(1,8,R 8 641397 (F [0,1,2,3,4,5,7,9])),(1,9,R 9 5164462 (F [0,2,3,4,5,7,9])),(7000,9,R 9 5164542 N),(900,9,R 9 5164023 N),(90,9,R 9 5164023 N),(9,9,R 9 5164023 N),(1,8,R 8 645557 (F [0,1,2,3,4,5,7,9,17])),(800,9,R 9 5164030 N),(90,9,R 9 5164030 N),(9,9,R 9 5164030 N),(1,9,R 9 5163885 (F [0,3,4,5,7,9])),(80,9,R 9 5164030 N),(9,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,3,4,5,7,9])),(8,9,R 9 5164030 N),(1,8,R 8 383349 (F [0,1,2,3,4,5,7,9])),(1,9,R 9 5164462 (F [0,2,3,4,5,7,9])),(700,9,R 9 5164030 N),(90,9,R 9 5164023 N),(9,9,R 9 5164023 N),(1,8,R 8 645493 (F [0,1,2,3,4,5,7,9,17])),(80,9,R 9 5164030 N),(9,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,3,4,5,7,9])),(8,9,R 9 5164030 N),(1,8,R 8 641397 (F [0,1,2,3,4,5,7,9])),(1,9,R 9 5164462 (F [0,2,3,4,5,7,9])),(70,9,R 9 5164030 N),(9,9,R 9 5164023 N),(1,8,R 8 645557 (F [0,1,2,3,4,5,7,9,17])),(8,9,R 9 5164030 N),(1,8,R 8 383349 (F [0,1,2,3,4,5,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]))] 9898800000 9898999990 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_18 : PLift (items tier_T3a 13 [(7,9,R 9 5164030 N),(1,8,R 8 645558 (F [0,1,2,3,4,5,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(500000,8,R 4 2485 (X 460000 (R 4 157 N) (R 4 156 N))),(20000,7,R 7 79132 N),(80000,9,R 9 5164543 N),(90000,9,R 9 5164031 N),(9000,9,R 9 3066871 N),(900,9,R 9 5164527 N),(90,9,R 9 5164015 N),(9,9,R 9 5164023 N),(1,9,R 9 5131181 (F [0,2,3,4,5,7,9])),(70000,9,R 9 5164534 N),(9000,9,R 9 5164534 N),(900,9,R 9 5164022 N),(90,9,R 9 5164534 N),(9,9,R 9 5164030 N),(1,9,R 9 5163365 (F [0,1,2,3,4,5,6,7,9,12,13,15])),(9000,9,R 9 3066879 N),(900,9,R 9 5164023 N),(90,9,R 9 5164023 N),(9,9,R 9 5164023 N),(1,9,R 9 3066797 (F [0,2,3,4,5,7,9])),(8000,10,R 10 41312255 N),(900,9,R 9 5164023 N),(90,9,R 9 5164023 N),(9,9,R 9 5164023 N),(1,8,R 8 645493 (F [0,1,2,3,4,5,7,9,17])),(800,9,R 9 5164031 N),(90,9,R 9 5164023 N),(9,9,R 9 5164023 N),(1,8,R 8 645493 (F [0,1,2,3,4,5,7,9,17])),(80,9,R 9 5164031 N),(9,9,R 9 5164023 N),(1,8,R 8 383357 (F [0,1,2,3,4,5,7,9])),(8,9,R 9 5164031 N),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(70000,9,R 9 5164031 N),(9000,9,R 9 5164543 N),(900,9,R 9 5164031 N),(90,9,R 9 5164031 N),(9,9,R 9 5164031 N),(1,9,R 9 3066798 (F [0,2,3,4,5,7,9])),(8000,9,R 9 3066871 N),(900,9,R 9 5164527 N),(90,9,R 9 5164015 N),(9,9,R 9 5164015 N),(1,9,R 9 5131117 (F [0,3,4,5,7,9])),(800,9,R 9 5164015 N),(90,9,R 9 5164015 N),(9,9,R 9 5164015 N),(1,9,R 9 5131117 (F [0,3,4,5,7,9])),(80,9,R 9 5164542 N),(9,9,R 9 5164015 N),(1,9,R 9 3066733 (F [0,3,4,5,7,9,13])),(8,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,2,3,4,5,7,9,13])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(7000,9,R 9 5164023 N),(900,9,R 9 5164031 N),(90,9,R 9 5164023 N),(9,9,R 9 5164023 N),(1,9,R 9 3066797 (F [0,2,3,4,5,7,9])),(800,9,R 9 5164015 N),(90,9,R 9 5164015 N),(9,9,R 9 5164015 N),(1,9,R 9 5131117 (F [0,3,4,5,7,9])),(80,9,R 9 5164542 N),(9,9,R 9 5164015 N),(1,9,R 9 5131117 (F [0,3,4,5,7,9]))] 9898999990 9899898990 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_19 : PLift (items tier_T3a 13 [(8,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,2,3,4,5,7,9])),(1,9,R 9 5163950 (F [0,2,3,4,5,7,9])),(700,9,R 9 5164030 N),(90,9,R 9 5164023 N),(9,9,R 9 5164023 N),(1,9,R 9 3066797 (F [0,2,3,4,5,7,9])),(80,9,R 9 5164542 N),(9,9,R 9 5164015 N),(1,9,R 9 5131117 (F [0,3,4,5,7,9])),(8,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,2,3,4,5,7,9])),(1,9,R 9 5163950 (F [0,2,3,4,5,7,9])),(70,9,R 9 5164030 N),(9,9,R 9 5164023 N),(1,8,R 8 645493 (F [0,1,2,3,4,5,7,9,17])),(8,9,R 9 5164015 N),(1,9,R 9 5163885 (F [0,2,3,4,5,7,9])),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7,9,13,15])),(7,9,R 9 5164030 N),(1,8,R 8 645493 (F [0,1,2,3,4,5,7,9,17])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(50000,8,R 4 2485 (X 48000 (R 4 157 N) (R 4 156 N))),(2000,7,R 1 3 (R 6 10010 N)),(8000,9,R 9 5164031 N),(9000,9,R 9 3066879 N),(900,9,R 9 5164527 N),(90,9,R 9 5164527 N),(9,9,R 9 5164023 N),(1,9,R 9 5131181 (F [0,2,3,4,5,7,9])),(7000,9,R 9 5164022 N),(900,9,R 9 5164534 N),(90,9,R 9 5131262 N),(9,9,R 9 5164030 N),(1,9,R 9 5131182 (F [0,1,2,3,4,5,7,13])),(900,9,R 9 5164535 N),(90,9,R 9 5164023 N),(9,9,R 9 5164023 N),(1,9,R 9 3066797 (F [0,2,3,4,5,7,9])),(800,10,R 10 41312255 N),(90,9,R 9 5164023 N),(9,9,R 9 5164023 N),(1,8,R 8 645557 (F [0,1,2,3,4,5,7,9,17])),(80,9,R 9 5164031 N),(9,9,R 9 5164023 N),(1,8,R 8 383357 (F [0,1,2,3,4,5,7,9])),(8,9,R 9 5164031 N),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(7000,9,R 9 5164535 N),(900,9,R 9 5164031 N),(90,9,R 9 5164031 N),(9,9,R 9 5164543 N),(1,9,R 9 3066798 (F [0,2,3,4,5,7,9])),(800,9,R 9 5164015 N),(90,9,R 9 5164015 N),(9,9,R 9 5164015 N),(1,9,R 9 5131117 (F [0,3,4,5,7,9])),(80,9,R 9 5164542 N),(9,9,R 9 5164527 N),(1,9,R 9 5163885 (F [0,3,4,5,7,9,13])),(8,9,R 9 5164542 N),(1,9,R 9 5163885 (F [0,2,3,4,5,7,9,13])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(700,9,R 9 5164527 N),(90,9,R 9 5164535 N),(9,9,R 9 5164023 N),(1,9,R 9 3066797 (F [0,2,3,4,5,7,9])),(80,9,R 9 5164542 N),(9,9,R 9 5164527 N),(1,9,R 9 5131117 (F [0,3,4,5,7,9]))] 9899898990 9899989890 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_20 : PLift (items tier_T3a 13 [(8,9,R 9 5164015 N),(1,9,R 9 5163885 (F [0,2,3,4,5,7,9])),(1,9,R 9 5163950 (F [0,2,3,4,5,7,9])),(70,9,R 9 5164030 N),(9,9,R 9 5164535 N),(1,9,R 9 3066797 (F [0,2,3,4,5,7,9])),(8,9,R 9 5164015 N),(1,8,R 8 383349 (F [0,1,2,3,4,5,7,9])),(1,9,R 9 5163885 (F [0,1,2,3,4,5,6,7,9,13,15])),(7,9,R 9 5164542 N),(1,8,R 8 645557 (F [0,1,2,3,4,5,7,9,17])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(4000,8,R 8 641397 N),(2000,9,R 9 5164031 N),(900,9,R 9 3066879 N),(90,9,R 9 3066871 N),(9,9,R 9 5164023 N),(1,9,R 9 5131181 (F [0,2,3,4,5,7,9])),(700,9,R 9 5164022 N),(90,9,R 9 5164030 N),(9,9,R 9 5164030 N),(1,9,R 9 5131182 (F [0,1,2,3,4,5,7,13])),(90,9,R 9 3066879 N),(9,9,R 9 5164031 N),(1,9,R 9 5163949 (F [0,2,3,4,5,7,9])),(80,10,R 10 41312255 N),(9,9,R 9 5164031 N),(1,9,R 9 5163942 (F [0,2,3,4,5,7,9])),(8,10,R 10 41312255 N),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(700,9,R 9 5164535 N),(90,9,R 9 5164031 N),(9,10,R 10 41312255 N),(1,9,R 9 3066798 (F [0,2,3,4,5,7,9])),(80,9,R 9 5164527 N),(9,9,R 9 5164023 N),(1,9,R 9 3066733 (F [0,2,3,4,5,7,9,13])),(8,9,R 9 3066871 N),(1,9,R 9 5163885 (F [0,2,3,4,5,7,9,13,15])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(70,9,R 9 3066871 N),(9,9,R 9 5164031 N),(1,9,R 9 5163949 (F [0,2,3,4,5,7,9])),(8,9,R 9 3066871 N),(1,8,R 8 645493 (F [0,1,2,3,4,5,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(7,9,R 9 5164527 N),(1,9,R 9 3066790 (F [0,2,3,4,5,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(400,8,R 8 641397 N),(200,9,R 9 5164031 N),(90,9,R 9 3066879 N),(9,9,R 9 5164023 N),(1,9,R 9 5163949 (F [0,2,3,4,5,7,9])),(70,9,R 9 5164022 N),(9,9,R 9 5164015 N),(1,9,R 9 5163950 (F [0,1,2,3,4,5,7,13])),(9,9,R 9 5164031 N),(1,9,R 9 3066790 (F [0,2,3,4,5,7,9])),(8,10,R 10 41316351 N),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(70,9,R 9 5164535 N),(8,9,R 9 5164022 N),(1,9,R 9 3066733 (F [0,3,4,5,6,7,9,13]))] 9899989890 9899999879 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T3a_21 : PLift (items tier_T3a 13 [(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(8,9,R 9 5164023 N),(1,9,R 9 5163885 (F [0,2,3,4,5,7,9,13,15])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(7,9,R 9 5164023 N),(1,9,R 9 5163942 (F [0,2,3,4,5,7,9])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(40,8,R 8 641397 N),(20,10,R 10 41312255 N),(9,10,R 10 41312255 N),(1,9,R 9 5131182 (F [0,2,3,4,5,7,9,13])),(7,9,R 9 5164023 N),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(7,10,R 10 41312255 N),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(5,9,R 9 5164527 N),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])),(1,6,R 6 0 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]))] 9899999879 9900000000 = true) := ⟨by decide +kernel⟩
theorem cov13_T3a : Cov tier_T3a 13 100 9900000000 := (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_0.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_1.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_2.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_3.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_4.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_5.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_6.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_7.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_8.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_9.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_10.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_11.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_12.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_13.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_14.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_15.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_16.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_17.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_18.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_19.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_20.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert13_T3a_21.down)
theorem partA : ∀ m : ℕ, 0 < m → m < 99 * 10 ^ 11 → m % 1000 ∈ ([576, 596, 688, 696, 768, 776, 788, 796, 798, 888, 896, 898, 968, 976, 978, 984, 988, 992, 996, 998] : List ℕ) → digitProductSum m < 94 * 9 ^ 11 := by
  intro m mp hc hmem
  by_cases hs : m < 10 ^ 5
  · exact tiny_bound (k := 13) (by norm_num) mp hs
  have e5 : (10 : ℕ) ^ 5 = 100000 := by norm_num
  have e13 : (10 : ℕ) ^ 13 - 4 = 9999999999996 := by norm_num
  rw [e5] at hs
  have e11 : (99 : ℕ) * 10 ^ 11 = 9900000000000 := by norm_num
  rw [e11] at hc
  have hx : ∀ r ∈ ([576, 596, 688, 696, 768, 776, 788, 796, 798, 888, 896, 898, 968, 976, 978, 984, 988, 992, 996, 998] : List ℕ), r ∈ tier_T3a.xs := by decide +kernel
  have hM : tier_T3a.M = 1000 := by decide
  exact cov13_T3a m (by rw [hM]; omega) (by rw [hM]; omega) (by rw [e13]; omega) (by rw [hM]; exact hx _ hmem)
end A093C
open A093C
theorem OMA.solution : OMA.R_oeis_a093811_R2_H3_R2_H1_R1_H3_R1_H2_R1.H1 := partA
