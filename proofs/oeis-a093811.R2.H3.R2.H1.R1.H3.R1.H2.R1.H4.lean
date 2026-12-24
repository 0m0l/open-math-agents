import OMAReductions.R_oeis_a093811_R2_H3_R2_H1_R1_H3_R1_H2_R1

/-! Part of the record at 10^13-4: every positive m below 10^13-4 in the numbers whose last three digits are in neither list has
digitProductSum m < 94*9^11. The numbers are sorted by their last two or three digits (tiers of residues, one 64-bit lane per
residue; this part uses tier T1, T2b, T2a). For an interval of leading parts the sum over the cofactors q is bounded segment by segment,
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
def dp2 (n : ℕ) : ℕ := Nat.mul (Nat.div n 10) (Nat.mod n 10)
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
noncomputable def sumCapLoop (cap : ℕ → ℕ → ℕ) (x : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun _ prev u acc => prev (Nat.add u 1) (Nat.add acc (cap u x)))
theorem sumCapLoop_zero (cap : ℕ → ℕ → ℕ) (x a acc : ℕ) :
    sumCapLoop cap x 0 a acc = acc := rfl
theorem sumCapLoop_succ (cap : ℕ → ℕ → ℕ) (x d a acc : ℕ) :
    sumCapLoop cap x (d + 1) a acc = sumCapLoop cap x d (a + 1) (acc + cap a x) := rfl
noncomputable def sumCapRange (cap : ℕ → ℕ → ℕ) (x a b : ℕ) : ℕ :=
  sumCapLoop cap x (Nat.sub b a) a 0
theorem sumCapRange_eq (cap : ℕ → ℕ → ℕ) (x a b : ℕ) (hab : a ≤ b) :
    sumCapRange cap x a b = ∑ u ∈ Ico a b, cap u x := by
  unfold sumCapRange
  suffices h : ∀ d a acc, sumCapLoop cap x d a acc = acc + ∑ u ∈ Ico a (a + d), cap u x by
    have := h (b - a) a 0
    rw [zero_add, Nat.add_sub_cancel' hab] at this
    exact this
  intro d
  induction d with
  | zero => intro a acc; rw [sumCapLoop_zero]; simp
  | succ d ih =>
    intro a acc
    rw [sumCapLoop_succ, ih (a + 1) (acc + cap a x), Nat.add_assoc]
    congr 1
    rw [show a + (d + 1) = (a + 1) + d by omega, sum_eq_sum_Ico_succ_bot (by omega : a < (a + 1) + d)]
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
noncomputable def maxStride2 (y0 m : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => larger (dp2 (Nat.add y0 (Nat.mul t m))) (maxStride2 y0 m t)
theorem dp2_le_81 {y : ℕ} (hy : y < 100) : dp2 y ≤ 81 := by
  simp only [dp2, nat_mul_eq, nat_div_eq, nat_mod_eq]
  exact Nat.mul_le_mul (by omega : y / 10 ≤ 9) (by omega : y % 10 ≤ 9)
theorem maxStride2_le (y0 m : ℕ) (hy0 : y0 < m) :
    ∀ g, g * m ≤ 100 → maxStride2 y0 m g ≤ 81
  | 0, _ => by simp [maxStride2]
  | g + 1, hgm => by
    simp only [maxStride2, larger_eq, nat_add_eq, nat_mul_eq]
    have hlt : y0 + g * m < 100 := by
      have : (g + 1) * m = g * m + m := Nat.succ_mul g m
      omega
    have hprev : g * m ≤ 100 := by
      have : (g + 1) * m = g * m + m := Nat.succ_mul g m
      omega
    exact max_le (dp2_le_81 hlt) (maxStride2_le y0 m hy0 g hprev)
theorem le_maxStride2 (y0 m : ℕ) :
    ∀ g t, t < g → dp2 (y0 + t * m) ≤ maxStride2 y0 m g
  | 0, _, ht => by omega
  | g + 1, t, ht => by
    simp only [maxStride2, larger_eq, nat_add_eq, nat_mul_eq]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
    · exact (le_maxStride2 y0 m g t hlt).trans (le_max_right _ _)
    · exact le_max_left _ _
noncomputable def cap2WithInv (inv1000 inv125 : ℕ → ℕ) (u x : ℕ) : ℕ :=
  cnat (Nat.beq (Nat.mod u 100) 0) (cnat (Nat.beq x 0) 81 0) <|
  let g2 := cnat (Nat.beq (Nat.mod u 2) 1) 1 (cnat (Nat.beq (Nat.mod u 4) 2) 2 4)
  let g5 := cnat (Nat.beq (Nat.mod u 5) 0) (cnat (Nat.beq (Nat.mod u 25) 0) 25 5) 1
  let g := Nat.mul g2 g5
  cnat (Nat.beq (Nat.mod x g) 0)
    (let m := Nat.div 100 g
     let v := Nat.div u g
     let iv := cnat (Nat.beq g5 25) v (cnat (Nat.beq g2 4) (inv125 v) (inv1000 v))
     let y0 := Nat.mod (Nat.mul iv (Nat.div x g)) m
     maxStride2 y0 m g) 0
theorem cap2WithInv_le (inv1000 inv125 : ℕ → ℕ) (u x : ℕ) :
    cap2WithInv inv1000 inv125 u x ≤ 9 ^ 2 := by
  unfold cap2WithInv
  simp only [nat_mul_eq, nat_div_eq, nat_mod_eq, cnat_beq]
  by_cases hu0 : u % 100 = 0
  · rw [if_pos hu0]; split_ifs <;> omega
  rw [if_neg hu0]
  set g2 := if u % 2 = 1 then 1 else if u % 4 = 2 then 2 else 4
  set g5 := if u % 5 = 0 then if u % 25 = 0 then 25 else 5 else 1
  have hg2 : g2 = 1 ∨ g2 = 2 ∨ g2 = 4 := by dsimp [g2]; split_ifs <;> omega
  have hg5 : g5 = 1 ∨ g5 = 5 ∨ g5 = 25 := by dsimp [g5]; split_ifs <;> omega
  have hm_pos : 0 < 100 / (g2 * g5) := by
    rcases hg2 with h2 | h2 | h2 <;> rcases hg5 with h5 | h5 | h5 <;> rw [h2, h5] <;> decide
  have hgm : (g2 * g5) * (100 / (g2 * g5)) ≤ 100 :=
    Nat.mul_div_le 100 (g2 * g5)
  by_cases hx : x % (g2 * g5) = 0
  · rw [if_pos hx]
    exact maxStride2_le _ _ (Nat.mod_lt _ hm_pos) (g2 * g5) hgm
  · rw [if_neg hx]; omega
theorem cap2WithInv_sound (inv1000 inv125 : ℕ → ℕ)
    (hinv1000 : ∀ v < 1000, v % 2 = 1 → v % 5 ≠ 0 → (v * inv1000 v) % 1000 = 1)
    (hinv125 : ∀ v < 125, v % 5 ≠ 0 → (v * inv125 v) % 125 = 1)
    {u x y : ℕ} (hu : u < 100) (hy : y < 100) (hxy : (u * y) % 100 = x) :
    lowProduct 2 y ≤ cap2WithInv inv1000 inv125 u x := by
  have hdp2 : lowProduct 2 y = dp2 y := by
    simp only [lowProduct, dp2, nat_mul_eq, nat_div_eq, nat_mod_eq, mul_one]
    have h1 : y / 10 % 10 = y / 10 := by omega
    rw [h1]; ring
  rw [hdp2]
  unfold cap2WithInv
  simp only [nat_mul_eq, nat_div_eq, nat_mod_eq, cnat_beq]
  by_cases hu0 : u % 100 = 0
  · rw [if_pos hu0]
    have hx0 : x = 0 := by
      have : u = 0 := by omega
      subst this; simpa using hxy.symm
    rw [if_pos hx0]
    exact dp2_le_81 hy
  rw [if_neg hu0]
  set g2 := if u % 2 = 1 then 1 else if u % 4 = 2 then 2 else 4
  set g5 := if u % 5 = 0 then if u % 25 = 0 then 25 else 5 else 1
  set g := g2 * g5
  set m := 100 / g
  set v := u / g
  set iv := if g5 = 25 then v else if g2 = 4 then inv125 v else inv1000 v
  have hg_props : g ∣ u ∧ g * m = 100 ∧ 0 < g ∧ 0 < m ∧ (v * iv) % m = 1 := by
    have hg2_cases : (g2 = 1 ∧ u % 2 = 1) ∨ (g2 = 2 ∧ u % 4 = 2) ∨ (g2 = 4 ∧ u % 4 = 0) := by
      dsimp [g2]; split_ifs <;> omega
    have hg5_cases : (g5 = 1 ∧ u % 5 ≠ 0) ∨ (g5 = 5 ∧ u % 5 = 0 ∧ u % 25 ≠ 0) ∨ (g5 = 25 ∧ u % 25 = 0) := by
      dsimp [g5]; split_ifs <;> omega
    rcases hg2_cases with ⟨h2, hu2⟩ | ⟨h2, hu2⟩ | ⟨h2, hu2⟩ <;>
    rcases hg5_cases with ⟨h5, hu5⟩ | ⟨h5, hu5, hu25⟩ | ⟨h5, hu25⟩
    · have hg1 : g = 1 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 100 := by dsimp [m]; rw [hg1]
      have hv1 : v = u := by dsimp [v]; rw [hg1]; exact Nat.div_one u
      have hiv : iv = inv1000 u := by dsimp [iv]; rw [h5, h2, hv1]; simp
      have hi1 := hinv1000 u (by omega) hu2 hu5
      have hi2 : (u * inv1000 u) % 100 = 1 := by
        have := Nat.mod_mod_of_dvd (u * inv1000 u) (show 100 ∣ 1000 by decide); omega
      refine ⟨by rw [hg1]; exact one_dvd u, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hv1, hiv, hm1]; exact hi2
    · have hg1 : g = 5 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 20 := by dsimp [m]; rw [hg1]
      have hv1 : v = u / 5 := by dsimp [v]; rw [hg1]
      have hiv : iv = inv1000 v := by dsimp [iv]; rw [h5, h2]; simp
      have hi1 := hinv1000 v (by omega) (by omega) (by omega)
      have hi2 : (v * inv1000 v) % 20 = 1 := by
        have := Nat.mod_mod_of_dvd (v * inv1000 v) (show 20 ∣ 1000 by decide); omega
      refine ⟨⟨u / 5, by rw [hg1]; omega⟩, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hiv, hm1]; exact hi2
    · have hg1 : g = 25 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 4 := by dsimp [m]; rw [hg1]
      have hv1 : v = u / 25 := by dsimp [v]; rw [hg1]
      have hiv : iv = v := by dsimp [iv]; rw [h5]; simp
      refine ⟨⟨u / 25, by rw [hg1]; omega⟩, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hiv, hm1]
      rcases (by omega : v = 1 ∨ v = 3) with hv | hv <;> rw [hv]
    · have hg1 : g = 2 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 50 := by dsimp [m]; rw [hg1]
      have hv1 : v = u / 2 := by dsimp [v]; rw [hg1]
      have hiv : iv = inv1000 v := by dsimp [iv]; rw [h5, h2]; simp
      have hi1 := hinv1000 v (by omega) (by omega) (by omega)
      have hi2 : (v * inv1000 v) % 50 = 1 := by
        have := Nat.mod_mod_of_dvd (v * inv1000 v) (show 50 ∣ 1000 by decide); omega
      refine ⟨⟨u / 2, by rw [hg1]; omega⟩, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hiv, hm1]; exact hi2
    · have hg1 : g = 10 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 10 := by dsimp [m]; rw [hg1]
      have hv1 : v = u / 10 := by dsimp [v]; rw [hg1]
      have hiv : iv = inv1000 v := by dsimp [iv]; rw [h5, h2]; simp
      have hi1 := hinv1000 v (by omega) (by omega) (by omega)
      have hi2 : (v * inv1000 v) % 10 = 1 := by
        have := Nat.mod_mod_of_dvd (v * inv1000 v) (show 10 ∣ 1000 by decide); omega
      refine ⟨⟨u / 10, by rw [hg1]; omega⟩, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hiv, hm1]; exact hi2
    · have hg1 : g = 50 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 2 := by dsimp [m]; rw [hg1]
      have hv1 : v = u / 50 := by dsimp [v]; rw [hg1]
      have hiv : iv = v := by dsimp [iv]; rw [h5]; simp
      refine ⟨⟨u / 50, by rw [hg1]; omega⟩, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hiv, hm1]
      have hv_eq : v = 1 := by omega
      rw [hv_eq]
    · have hg1 : g = 4 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 25 := by dsimp [m]; rw [hg1]
      have hv1 : v = u / 4 := by dsimp [v]; rw [hg1]
      have hiv : iv = inv125 v := by dsimp [iv]; rw [h5, h2]; simp
      have hi1 := hinv125 v (by omega) (by omega)
      have hi2 : (v * inv125 v) % 25 = 1 := by
        have := Nat.mod_mod_of_dvd (v * inv125 v) (show 25 ∣ 125 by decide); omega
      refine ⟨⟨u / 4, by rw [hg1]; omega⟩, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hiv, hm1]; exact hi2
    · have hg1 : g = 20 := by dsimp [g]; rw [h2, h5]
      have hm1 : m = 5 := by dsimp [m]; rw [hg1]
      have hv1 : v = u / 20 := by dsimp [v]; rw [hg1]
      have hiv : iv = inv125 v := by dsimp [iv]; rw [h5, h2]; simp
      have hi1 := hinv125 v (by omega) (by omega)
      have hi2 : (v * inv125 v) % 5 = 1 := by
        have := Nat.mod_mod_of_dvd (v * inv125 v) (show 5 ∣ 125 by decide); omega
      refine ⟨⟨u / 20, by rw [hg1]; omega⟩, by rw [hg1, hm1], by omega, by omega, ?_⟩
      rw [hiv, hm1]; exact hi2
    · omega
  obtain ⟨hdvd, hgm, hgp, hm_pos, hinv⟩ := hg_props
  have hgu : g * v = u := Nat.mul_div_cancel' hdvd
  have hx_dvd : x % g = 0 := by
    have h1 : (u * y) % g = 0 := by
      rw [← hgu, Nat.mul_assoc]; exact Nat.mul_mod_right g (v * y)
    have h2 : ((u * y) % 100) % g = (u * y) % g :=
      Nat.mod_mod_of_dvd (u * y) ⟨m, hgm.symm⟩
    rw [hxy] at h2; omega
  rw [if_pos hx_dvd]
  have hvy : (v * y) % m = (x / g) % m := by
    have h1 : g * (v * y) = u * y := by rw [← Nat.mul_assoc, hgu]
    have h2 := Nat.mul_mod_mul_left g (v * y) m
    rw [h1, hgm, hxy] at h2
    have hgx : g * (x / g) = x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx_dvd)
    have hxm : x / g < m := by
      have hx100 : x < 100 := by rw [← hxy]; exact Nat.mod_lt _ (by decide)
      exact (Nat.div_lt_iff_lt_mul hgp).mpr (by rw [Nat.mul_comm, hgm]; exact hx100)
    have h3 : g * ((v * y) % m) = g * (x / g) := by rw [← h2, hgx]
    have h4 : (v * y) % m = x / g := Nat.eq_of_mul_eq_mul_left hgp h3
    rw [h4, Nat.mod_eq_of_lt hxm]
  have hym : y % m = (iv * (x / g)) % m := mod_mul_cancel_inv hinv hvy
  have hy_eq : y = (iv * (x / g)) % m + (y / m) * m := by
    rw [← hym, Nat.add_comm]
    exact (Nat.div_add_mod' y m).symm
  have ht_lt : y / m < g := by
    exact (Nat.div_lt_iff_lt_mul hm_pos).mpr (by rw [hgm]; exact hy)
  rw [hy_eq]
  exact le_maxStride2 _ m g (y / m) ht_lt
noncomputable def checkCum2 (inv1000 inv125 : ℕ → ℕ) (xs : List ℕ) (knot cum : ℕ → ℕ) (R : ℕ) : Bool :=
  Nat.beq (cum 0) 0 &&
  (List.range R).all fun i =>
    Nat.beq (cum (i + 1)) (Nat.add (cum i) (packList48 (fun x => sumCapRange (cap2WithInv inv1000 inv125) x (knot i) (knot (i + 1))) xs))
theorem checkCum2_sound (inv1000 inv125 : ℕ → ℕ) (xs : List ℕ) (knot cum : ℕ → ℕ) (R : ℕ)
    (hk0 : knot 0 = 0) (hk_mono : ∀ i < R, knot i ≤ knot (i + 1))
    (hpass : checkCum2 inv1000 inv125 xs knot cum R = true) :
    ∀ i ≤ R, cum i = packDigits B48
      (fun j => ∑ u ∈ range (knot i), cap2WithInv inv1000 inv125 u (xs.getD j 0)) 0 xs.length := by
  simp only [checkCum2, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range,
    nat_add_eq] at hpass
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
    rw [sumCapRange_eq _ _ _ _ hmono]
    have hsplit := sum_Ico_consecutive (fun u => cap2WithInv inv1000 inv125 u (xs.getD j 0))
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

def xs_T1 : List ℕ := [0,1,3,5,7,9,10,11,13,15,17,19,20,21,23,25,27,29,30,31,33,35,37,39,40,41,43,45,47,49,50,51,53,55,57,59,60,61,63,65,67,69,70,71,73,75,77,79,80,81,83,85,87,89,90,91,93,95,97,99]
def knot_T1 (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0x64188601785c1685815854148501384c1284811844108400f83c0e8380d8340c8300b82c0a82809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 (Nat.mul 10 i)) 1024
def ceilKnot_T1 (r : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0x464545444443434242414140403f3f3e3e3d3d3c3c3b3b3a3a39393838373736363535343433333232313130302f2f2e2e2d2d2c2c2b2b2a2a29292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 (Nat.mul 8 r)) 256
def packed_T1 : ℕ := 0x708e126c384709321c23849b0e11c25ce708e12b8b84709321c23849b0e11c25ce708e126c384709145c23849b0e11c25ce708e126c384709321c2384ae2e11c25ce708e126c384709321c23849b0e11c2489708e126c3847092bdc1b819a6df5bddce704dfab3b766e52a9c0b7b992dbdb4dce700de2623686c10b9bfb7597ed85abdce6fcdca5d35a69d281beb6fa9cd4da2dce6f8db25834c67926dbdb69956d1599c896b4e1264b4e7092bdb737a9a6d89b35b5704deaa23766cd2a9a837a96acc1b35a66c8dc25fb446910b9bc37092ed61a45b068cdc250b12691281ad366a88c99955a16dcd9a41b3a65526d9e36691abd1954666b4e1260b4e7091ddb737a976d89b3595704dea8e3766cd185a837a8facc1b35666c8dc23bb4469102dbc37091cd61a459e68cdc24331269113dad366a2ec999556b6dcd9a2233a6550d59e366878bd19546669cdca5e34e6991ddacb4d94ed7dafd77704cca7cb70695185a3b718fac9d9ad4d6a4d323434269102daeb318e0d4d99d71680dc22cb0a63d13da5b4ba1ac9575d436accc215b366390d59cb15828bb583c4360cd22543486991b98d32a930d71ab565698c5a77b706851198d35c8f0c319752965ccfa3432a684f79a132a886cf99753b65cdc218af8635041a130c9d4c59744fb6acbe206b2a634f91742e47f6b91834435facce47b336871b98d3128f4d01a253d696bee6634d64f1198c35c8a0b89854fc656cee1daf962af799f324886c197c522652d9e162b95b70419e3009c0c59504dd69eba5ff323592f91702d27ceb5983420598cc233b186511417f3128c2d019953d688bd26130e63d06570358846af9854fc610cea0eaf0600eed9831c868af9765225d4d8a1628c5b0fdd892fe97ac11444dd674b81f52d2574ef1702cc7c4a8180420598cc217b186510b17f3128b2d01994d0688bd24ab0e63d025703587b6af9854a8610cea02af0600eed9831c7eaaf9764da5d4d8a11a8c5b0ebd892fe92ac11444b2674b81ccad2574e31702cc78ea81803fd57ac0e08b115eeffd732ca858d01994d0682bae45b0b612f856a334784ae1704a85e6bedeeae7582e619831c7e0af16f4da5c2d1e07a8756ae45802c88e4bf1284b263ea3dccad1566dcd6d2ba770a71723fd4fcbb9f23025ecffd582bc808cd19949a628b9234302600f8558334748ac96c4695b0af1e22e4574e618f2e47b8af16c4925b0c5a0026c560e458029e8d0b912646159c9b1ca2bc560dcd4929e770a29713d04ecb89f22d85c8f9953aad7fec0d8bc9a628b4a2f2ca5b8f0d57b1f72a9cd55c695aca91d82e4508dd58dac9786ad54cc925a8c59f125e4d0da57da9b88ab3cfdc61590999b62a0560d1945a9571699d6cbd047cb71eaad8598f99422aa7feb118448160cb4a1daa65acf0d383187029a948441558a81d5a9c4e4dd5832c8736a21484745a8c39e4a4c4d0da5652968769f8f34345589919fa6a548d194228c6da9316b3ad47cb71eaad8598ef9422aa7feb118448160cb49f9aa65acea9383187029a948441558a81d5a9c4e4c29832c8736a21484745a8c39e4a4c4d0cf1652967d49f8f34345589919fa6a548ca14228c6da9316b36d458a51e82d4544ef934aa17d6af564c63600ab9e82a6590ea930ad970299d36c28528a81ce296474c2981aad6fa9fd44c47590b61ce24a498cf15aa457c09e4dac0c55894993262548ca13da5f68a92d60b4a3eca51de2bc540dfd1e2627b8aa16443f5b89d9e3294590e85232a86f8961323e05049d9ce28a464b757d28a6a09d941435590af1ba24448cbad3223077a9d8d83d64c891184262540c351e2586588c15f34a3dea45d1a7d50adfd1a25c77caa1524175a69b5d1a8d536e852329c6a8929173b350299db7a753e6b757c2786a09691d41c58aa9db7a213eabad30218766930d83b84be8a57ca3152ec351b2586307e156327360a21bda3e4e0d850525674aa114c41757c9a9cca84530dd12329c64e8090b3b34a0981a8a483c8ae96e2746829211a41c57ca99b79d03b4b4914210720858cf3b847889172a1651cb95142566267e156327360a21b1a3e4e0cc5052566baa114c3d857c9a9b6284530cb12329c63e8090b3754a09818ca483c8ae96e27464c9211a3be57ca998f1d03b4b09142106d0858cf35f4788916e21651cb05142565a87e1563043369fda2a3d49ac1105232660a01303d856a8adb127d522c111a29c60c808fd37546a91578a45366a5d6b23e6429091a3be55e955851c738aa91081fe68a850ba35f4727dd6e21149eaa10e20e58a7c14f3042dc9398c23a494c10f3208610a012f3905348219fa62520c11112805d07a8fd33f4588c16c230354a5d6b23061a8c11636d4bc9397d9b837ca90e41fe676820b73203f46e16ba08494aa0f31d658a7a94d2d72d08d98c22c44cbacef9ed6069ad18b905248219aa464b4b990ca7d5b271cddb3f4588a9622062c49d16aa275e87fcedb6d4b89096e98037c9f0e29ef630724b2b203ec69957a084709ecf09c153078d3fad72d08d184a08428bacd71e4606989143774ec809891fe4b4b990927a58a668d33173e88a95f9f42ac9d1592205986b8ec34f49c8f96214a34c9f0c31ee61c6b8ab2f3398679412084649ece61bc4f4691322b42d08d160a084289ecd71e4596989143414ec809751fe4b4aa50927a55a668d33053e88a95b9f42ac945592204f66b8ec30f49c8f94294a34c87cc31ee5c26b8ab2d339867933a08464934e61bc4e2691322b42a08415e2003f09ecd59a556e984fbb234d4809639fa4b4aa4fea5f55a64cc8aec3e87d1541f4258945549cf4ba6acccae24788b12c14433087cb59c15ae69499aab38c559272063f4934de9b349267d2ea912587d1541f43e89ecc8190550960fa3234b07d15e9f44b0aa4fa258550640c82ec3e87d1541f42588012c190460640c82e23e87d11812c32087c96190568640962ab3204b1181f43e8934c81904606412c24924e795479d138e9ecc517e5148b8df2fb4a277d4d1c3432aa4f6240500560a42bf3d67653d9b51b68012c190460640c82c93e67c51592530e87c9518a5546088d28d31a48d109df3b2934c61844385d11a226240781339c8370974a917c4e2798dc2fb45c759481963fc9f0ef23a4a65189b2bf3587592e9641a477517190442568c82c93bc7a91590a2e48189518650e6088728d2b8489069a03ac894b817c42e5410e2262407812f1c8370934a917c4ac798dc2ae45c759319963fc930ef23a4285189b261358759061641a477517190432568c828f3bc7a90990a2e4788951864be6088723e2b8488ea9a03ac774b817c39e5410e20320a685201c3346880a617c452778c72ae43e6ed2c99537e890e32043f650894261352614f215d15e6e91117e428568ac28f3926f4ff9072d67109513e4785f07923e2a6464ea99734a710af1583805390e2031d4669099ae33c8809d17c402730c526f42c5f11b186378890e31cc3ba4d8932102b0550e595415c6e8ed154400550ac259314668f81042c47107a1224645f0751f624c410e817c33c7109d14a3804d90b1d61cc651099762d08809a9733f8634a5a6f4205c1161862e8890df9bd39c4bc6aa102a0508db94615c6e8e893f3ce4fca7a59314608e90e82a07107990741e564679f6248410d41522f47109b947326414f49d61cc651099762d081c9a9733f8634a5a6f4205c1161862e8818df9bd39c4bc6aa102a0508db94615c65ce893f3ce4fca7a59314608e90e82a06707990741e564679f6248410d41522f465c9b947326414f49d61b06310212e2b881c7b16e3f8580a426f3cc5b9049742b8818d51b4374378632102a04f0d911015065cd013c37e4909a2592dc608dc8e827c6707610040a468631f61d8400bd92e2f465c8a1462ea3f0ea1d61b06310212e2b881c7b16e3f8580a42563cc5b9049742b8818d51b4374378631e82a04f0d911015065cd013c37e4909a23b2dc608dc8e827c6707610040a468631c91d8400bd92e2f465c8a1462ea3f0ea1b31b0630e292e2b878c7b16e3e6580a42163cc5b8f09742b87d8d51b42d2378631b22a04f0cb91015065cd013c30e4909a21b2dc608d88e827c550761003b0468631b71d84009992e2f459c8a1462ba3f0ea1b31b0630e292e2b86ec7b16e3e6580a42163cc5b8f09742b8774d51b42d2378631b22a04f0cb9101505d0d013c30e4909a21b2dc608d88e827c49c761003b0468631b71d84009992e2f45248a1462ba3f0ea1b31b0630e012c29c6ec769533be56c92a163a84e0df16c248774c79632d23745f9b22944a8c410c1185d0c890f2d247481a1b2ac4e8c20e827c49c748f739c45c589b71c03708d1282a05247f90726a3ccca9b31b0630e012c29c6ec769533be56c929f83a84e0df16c248774c79632d23745f9992944a8c410c1185d0c890f2d2474819ee2ac4e8c20e827c49c748f739c45c5898f1c03708d1282a05247f90726a3ccca99018c550d612c2906ec721223a0500901f83a8438da1542407749f1402c83205e199204438c40fa1145d0a90fa278438811ee2404b0ae0dc27c49c5e0f03564385418f1783707e122290524720c82383c0c719018c550d612c290680721223a0500901c23a8438da1542406309f1402c83205e187204438c40fa11451ca90fa278438811a62404b0ae0dc27c4785e0f03564385416b1783707e122290428720c82383c0c71901864e4c9925212680701223644c86c1c239e42cc893f19e6309c13a2782b05e1871f6414ad8d710251ca50ee278390781a622e474ab8ab2464785e0de3423584216b17631c768e3236428710b02103c0ac1901864e4c9925212680701223644c86c19a39e42cc893f19e6309c13a2782b05e15a1f6414ad8d710251ca50ee2783907818d22e474ab8ab2464785e0de3423584214d17631c768e3236428710b02103c0ac16d15c4e0b58f82006807011a3324806c19a33c418c38ee1746308e13821e1d85815a1e83f09e8bc0fc51c890e825a3906c18d1e8468ab86c228478570de2fc2c83f14d0f83006c8da2004285c0ac2062a0a316d15c4e0b58f82006087011a3324806c19a33c418c38ee17457c8e13821e1d85815a1e83f09e8bc0fc490890e825a3906c18d1e8468ab86c228414570de2fc2c83f14d0f83006c8da2003885c0ac2062a0a316d15c4e0b58f82006087011a3324806c19a33c4189b0ee17457c8e13821e1d85815a1e83f09e8bc0fc370890e825a3906c18d1e8468ab86c228414570de26c2c83f14d0f83006c8da2003885c0ac2062a0a312d15c4e0b58f82006087011a3324806c16d33c4189b0ee17457c8e13821e1d85813c1e83f09e8bc0fc370890e825a3906c1651e8468ab86c228414570de26c2c83f1340f83006c8da2003885c0ac2062a0a310a156474a68ef1f26086a0e42d84785e16d3122d4960e911257c8e1261ec1b85813c1d633c8a8bb0d2370800a0250380571651b2444a18651aa414540ba2262c8381340da2046c8d71ba388500ac1e82888710a156474a68ef1f25546a0e42d84785e16d3122d4960e91124dc8e1261ec1b85813c1d633c8a8bb0d22e4800a0250380571651b2444a18651aa39c540ba2262c8381340da2046c8d71ba324500ac1e82888710a1443e8900e61e45546a0c82884605b16d270280848e61084dc6a1181b01b85613c1583207e0a00cc2e4650a0228320561651583489a0501a839c42082212280381340a41406a0c81a8324470821e82588310a1443e8900e61e45546a0c82884605b11c270280848e61084dc6a1181b01b8560f41583207e0a00cc2e4650a0228320561261583489a0501a839c42082212280380fe0a41406a0c81a8324470821e8258830dd1403a0900ca154554688b327e3d43291c2682207f8bc1084dc678fd1920f4518f414c320740680a82e46189d1f6224489261483308b05016039c3d8791cc264218fe0a4110560ba13c3244687318e204638dd1403a0900ca1544f0688b327e3d43291c2682207f8bc108464678fd1920f4518f414c320740680a82586189d1f6224489261483308b0501602fc3d8791cc264218fe0a4110560ba13c2704687318e204638dd108390888b81484f0650b227e2902511c1f82006e0860e4464560f816a0884d0f4130318718680a8258420941a61283e1260f43187e82c1482fc330761b8240200fe0a41103f87210c2702e06c1521505c0dd108390888b81484f0650b227e290251031f82006e0860e4464560f816a0884d0cc130318718680a8258420941a61283e1080f43187e82c1482fc330761b8240200d10a41103f87210c2702e06c1521505c0ba1083907b0b8148430650b21dc290250f11f82005a0860e4344560f81580884d0ac130318520680a8258420941761283e0d20f43185a82c1482bc3307615e240200910a41103b87210c1e02e06c0e21505c0ba1083907b0b8148390650b21dc290250f11f82005a0860e42e0560f81580884d0ac130318520680a81cc420941761283e0d20f43185a82c1482083307615e240200910a41103b87210c1682e06c0e21505c0ba0fc2b8788b21483905d8611b426c1a8f11c81b8488840902e0548cb1580742d8ac1181f84a86008c1cc3788b13a1242c8d20f4288440280d82082e83714a2241c8910801102f0720d416820851092144438ba0fc2b8788b21483905d8611b426c1a8d31c81b8488840902e0548cb1580742d8931181f84a86008c1cc3788b13a1242c8a50f4288440280d82082e83714a2241c8690801102f0720d416820851092144438970fc2806e8a01383903505a196230170d31381b8438780842e03508c14e0502b0930ac1184a85a0841cc2105a0e01182b0a50ac1e0300280d4208210141041b81c06905c0a02005a0d41681c03c0600f03f0970fc2806e8a013824c3505a1962301708b1381b8438780841e43508c14e0502b05d0ac1184a85a0841182105a0e01182b0810ac1e0300280d419c210141041b81c05705c0a02005a0d41441c03c0600f03f0970fa25c6206f09624c3404e15a1501708b13217c320390721e43307a0fe0502205d0a20c43405304e1181e0420e00e01908109e1742d81307a19c1d0140f01480105704a094188370561441c0360380481b0970fa25c6206f09624c3404e15a1501706313217c320390721e43307a0fe050220300a20c43405304e1181e0420e00e01906809e1742d81307a19c1d0140f01480103904a094188370561441c0360380481b0740b42404e01e09024c2d04a1280780b0630b41782d01e0541e41e0720a40501f0300780b0250140181181e0400c20501006803c1502d80a06819c0f00e0aa0280103903c0880e80a02c1440003602e000150740b42404e01e0901d42d04a1280780b0630b41782d01e0541301e0720a40501f0300780b02501401808c1e0400c20501006803c1502d80a0681380f00e0aa0280103903c0880e80a02c0a40003602e000150740b42402581e0900b42d04a0aa0780b02d0b41781681e0540a01e07206e0501f01e0780b02081401808c1e0400320501002803c1501180a0680780f00e05a0280101903c0880280a02c0640003601e000150740b42402581e0900b42d04a0aa0780b0000b41781681e0540a01e07206e0501f0000780b02081401808c1e0400320501000003c1501180a0680780f00e05a0280100003c0880280a02c0640003601e000150510a20fc1681b0120b4240380500600400007e0c41181500e0a01b02a03c0480300005a08c0c80f00a08c1201c02803002000036054078090060780900e0140180100001201c0280300206400000000000000510a20fc1681b012000240380500600400007e0c41181500e0001b02a03c0480300005a08c0c80f00a0001201c02803002000036054078090060000900e0140180100001201c028030020000000000000000051000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def cum_T1 (i : ℕ) : ℕ := spread 11 8 (Nat.mod (Nat.shiftRight packed_T1 (Nat.mul 660 i)) (Nat.pow 2 660))
noncomputable def tier_T1 : KnotTier := ⟨2,70,60,xs_T1,knot_T1,ceilKnot_T1,cum_T1,cap2WithInv inv1000 inv125⟩
def xs_T2b : List ℕ := [338,718,194,386,474,518,178,926,354,534,158,546,466,334,714,654,914,278,646,782,174,294,258,882,366,638,962,52,138,286,682,154,274,454,514,438,834,346,582,318,726,446,212,186,862,762,612,526,634,662,826,118,922,134,266,166,382,942,314,818,114,238,362,626,722,562,482,246,94,146,98,74,254,742,434,326,842,262,622,822,814,542,706,462,322,522,506,426,618,906,58,78,282,226,126,414,614,62,86,422,902,642,82,234,306,182,342,22,802,122,202,218,162,214,34,142,418,38,46,66,502,54,2,102,442,606,242,106,302,222,14,602,702,206,406,6,42,402,26,18,806]
def knot_T2b (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0xfa384c82bc961f46412c320640c81e0500f0300a0240801c060140400c0200400 (Nat.mul 10 i)) 1024
def ceilKnot_T2b (r : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0x191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171716161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141413131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010100f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0e0e0d0d0d0d0d0c0c0c0b0b0a09080706050403020100 (Nat.mul 8 r)) 256
def packed_T2b : ℕ := 0x239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc4bcca4731239891cc4bcca4731239891cc48e624731239891cc48e624731239891cc48e6247312398979948e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e62473123988fc4a7c4ebf1ca0102fa6c7d3f3faee037afe17820a3ec41f502fcb47e4ebe12e06b8f9317b91c10b5f474fb887af33f145f82afea1814e3e88dfddcfcfc8031c12f9f45708747f7d407b5f92301c07b72bee55fdacff7a814940695ff47033080673f2260c12fd2a7c9bbe3ea0380ffd78066c12ce050ef87d7caa40de20876fca0846bc0d92034302327f553f46e06e6fb027f293ff9a0156fc727df93ffae018d045d80a0412a606ef00b6819241306137b020e8199be5a9f771011080ad40f01fafb033d80c753b7202b902878085d465a0360faf47f2741f5a0156fb907f2cc118a087f05417f0bc0345f9cd03bea74b41205eefd00188090c0fa9f592fcc07f4cbf8b2081cfe728189bfff61278ff9b7ef7c12a604c303948173bf89e0ac1007d7e5ac0f0e0765019870b4b657dbd96dadb715837f01c6a6e5f1712b38f71be40d955707eb730dcb1ee8a36e9eb7f09c9fce06a713cb7ce5c6e2def07105b9309c278e38a6f91393d1ccfee2ce746e38891bd2cd9cd7172b79edbf98e49f76c138e6dcf5ce7f6748b39685c2e6e579712636ea1b98ae5977268b8d25cf0ce44a6bb0b6c49cc96e2b570d7bb7d5cc0eea85747ab8861c9d0df316fb337961b462e26870f337d0dc006e1cf75e03933dd2c6ea4470e93b785ccb4edd2713cb8785bc88da16746bb855dcd68e3eb75b739ae6554add9270cc3901e591ee6f07087b71e9d4d8e1a57181b9bddd07ee849742c38069d762e1be73e24ac9dd654d9fa6e89b9511d9bae07970d7b8c29c354df817069b9e2dc3a4e7e0743db7c45c286e1cd71efb9ef5b868ea85718437a8dcdc2e7567117307e17ce0c5e05ffdb0b6185b2c6c66441af75d945ac1e05fc130955886ac8a564df2f171809accc66134301e97cf0c3035fb6b01a59c50c32d616d30da98c44d16262703438198f4cab35e5ab204d7598c58260d3b3ce58b48c8076533b2bad9194c45d664c309898422ba046571b22c58be8c98561a82f7897a8ecad4648cb15a5a272c8ab665331ab18b12c3af6133300558ca6c1096458b12e586c4bfec618d331819250d2d36736b1bd5a058ca3d6a6b3256198c0c0d561dcb2d998bbcc9f063e4b21f58d61025a618d306ed934506866427304918144cb5b62e93181d8e20cb9165a5b27fd89cecf3c63bb330d20888cf135f8eb13f98d98ca036185b09e18f40c650602f312898ffcca1f6727b18318ae6c6f86397328a1983cbbd56742b1975882cca07656a325b94fc8a5e052f5a90795598a69056312b32d49c2a71b535ea933555dea41f569c2baad4feea97354fd2a801544ea7355566a994d4990ae6e5552aa00948a0ad7458fe2a9295e3aad105536a8d455392a47e55b62a8ed65c4a8dd56e52be5560c6ac5355d4ab41d5016a6b252142b5715728aaaa56e7aa23549aea4fa569caa91555aeaf5e561a2bb0d582ca7a8552d287a5499ca64f51c1aaad15662a72653632a6d159daaa5f59a0ab8654fe6b29c5660ac50d552aab7c52b9a84b16362a7895728aacad6102ad756f2a293ad4f9eabb37076ab1394e38a64e5658a9c35589cace3570aabaad5ebea68158c4aabe9541ce0ca580e294394758aa86577faa0bd520caa2c54fb28d094ebaaca356132b5355feaa55f5248aa3dd568aae6a5144ab51d516ca622569a2b45557c88c4c454ba38b11bf08a224568234a11a5087ce496aa2b81173e8896468e232391f50874d44f7a49ed19c88a494452237a113368b694999a2dd118188e744639253d9184a942e4848243a917c69078438a22da513228ecc471c238f11cb48ef0471e233d123388c72471c21d351f388dc1470c247d11868890a44cda3e7125448cfc49dd2427d1ffc8bda45da22291206c8a8c470c237e11ef88d28454622a5d1cd4912547e8247cd1ffc8dd44870a3f212aee8f03497a21c511cb08e8c4781a44411ca08e6c474c2e751198c8ad147e42ecad19c88b2845f1a456d1ca089d0472d247911bd0919c472824385181891f35df5a4ca515a28e5846e0a32391a508bb4482923521173e8e88473a242e125e88b74476e243a922a08f7c475622429245a8e2c46ea241e120a48e7437c81acecda5c69f638189b3dce44873dc385c1c3d0dbec689838931b0d0e26a770136c71b5fce40e6e3238751b030dec66ca838099c934e5e2705d366a9ca60eab26d9d3b9f1caecde506a2838db1aaf4dd5672613ca09c330eace73c43b511ce08df7076d437d79ac4cd702719339179c1eceaec7202352a9aa80e92a71b238889e8ece65c778e3c199c7a0e2f46dc536151b968d3c4709437b41baf8defa6fe13cc11c534ef6c77d938401e5cce718789c38981c1d8dd4069193b091c8f8e77c70e03c8c1d03923c06eab395b1c7b52be073a536b29aceceff8702138a41cc40e97077653ad41babcecec709e3a7aa52fcece2698336219d4ecf5b66f8b37399bd40e2fe6fd7377d1d6dce39476c039e69b864e15c6ccf39671d9d4dacc75fe37a79b184e9c074b938cc94af49490525927ef1404c9f44541b2adf935e4add6504325f593878a116553b2c0b92e2c9fde5b50292393d8c9da8544526d8945a4b93c4f8d29a514bccaa485e982a2817bdcb0cc54fb264c153349bbe511927ff96eeca9f658222ba6962b8a9e652f72b7f947c0a2bc47ee2c0594db0afa25ae028a211e8c984259b92c4714c88c1de57c12e7e15730a378510e296093ecca14c4d8b2a59147849fd44e3f2ada17198ad0e5da72cd5155d8c01e582331601504cad7a4aba287d16accabf05a4c29ab15f18acce69ce272b94240aeb66c8d2ad414b149b105c5b2a6314190b3545a582ba896e80a7de5c22295296c24da225d5724f89511cadcc5a5e28f814b50ad44529c2832152f4ade4554e2edd95658a2f256182b5c159d0ace24b8b2e6c15850a3b25acc2d31153ec6bc633701b080bf7470fe34e91d038e9206348342e1a928c76c700433861f300f6a468de39881cbc8dbb06e06358e1b9b8c66864b03d161ca70d4bc67b239ba20688e1707cde3ec41c8d0bb8c6ec831921cb00d7d48526332a1df88ebc07c423b921c480f2306adc33ed17790eb78749636e21d588d108638e31c21e258dab8717a40901c35901f0770237a01ba80bf9c6554350717a10e5606e5a3651191f8d7347a86383121650fcc86df642f71d128fffc6fe639c11a568bf04823837801d8a8ea587f6239bc22c00ca006a003b1524e10e6b468d831131d5c8d4e475c63af51dc40f6cc776a350220250ebc8765849681eea0cd8462ac3b6d1ec98d9e46c2037d01c728c4106a2c3b1f1d830f2bc75ee347b19e78d12476343e6c17678f3046c1633ae1dad8e9e071b219010cc5069543abc18930bf9872a0368a123e0d7e061c4388019370bad8660c3d5618ac0c6707a78368e18bf0b0906b8c308614ee1271066bc2f0c178b0f1589f6c363a241110c08869033401be80942074d82e061cde0d1e879483c34200f0de68707c3fb819120dda04c1c40a41ab60eef07ea02eb018d40bd1887ec3f741bb90f4e87a743b3a181b0c9885dc031b4153e0cee875283d6c1b040c9d05d903cd618b60e928951836d01b83101987c6c47941ced109a0535c307a238d0dd18801036581cac0e2387f44329a19061012086a8372417830df98788c336219910dff07e743daa21d00d23879d8398e1a3d109a082bc303619870db506544329819040e30864c030ce1b1f0e0c87f78468c1a630c4286a483a521e980f3904fb439b21b360cca081e83f341f47051203164179611a5052702eb01a1c0d9303a28378816020de405ab0263016ae0de705fb82a9420220d31060102208162c0a0304b603d501d100a2a057c03a0829540c4a0968045b01c0a0cf7065e81d30203e0b52072a0385c1d0e10e107bd03668175211880674834ac12960dbd065b835c81d9809ea0611835e420bc0cc0063e83558223e0fa504b402ce81b3c0bcb04d483c701dfa0dda0650831ac18d40dd505b88393422960bc4074b03ec81dd60f4a076d0408c16140bfe0924038f01bd01075073e82d0c1ae20db6070403f2c1c1a0e9c03b703c1c1e500cd2070682f98211e12b0080a836d41d9e10a8070b036541fac09a6063a8333c167e0c08066003874154c0d04065383ca022c211b505a7032ac1fe80d8a07c6038f813ba0cc106b382d0c24d00f6708318105c0d2404ec050d016440dac073b02e5810f40ec8055303768190c084803bf0400816140d7e07f2031601f500892083a02fa014900eae07680372014140dd20c35039a832fc10be057b04c301e2007120b5f027c021240e8e06a105a181bfc0d8e04870417821400932067f035a817cc0df206ff031b02120107a09dc036c01cdc10640c6504fe0110c08be06d002e70152015cc06d204db021cc13f2073003d98242c113a0a8a02fe025201144078703ed02b3413460515043283250108606a905b501d1c0b2006610421023c814ca076c055c809e80ff4093a045001e800f500b3e04a082a080e4e099e04d2022c40e4008d601cb01ae40f9e07e603cd0218c11e207dc030d01dd80fa20b17057c018d811260a4304c00217c0bd40737039f023280d7e0bfa03f282384066c038001a401998048c042201a400dd0068604b2014b0127408f6032800e9012b006b804d102ee004980b8802b9034d00ca0067002cb0220010b007cc0410044e011a812f406d3011281f18097c0225041400d800d46055f024b021fc091003c4014a017ec0ae00229027f0141c0650059d025a80ca00b8404c702f600e800a0c063e046e81ed80628027201cc00eb803c007da01bf01ec80b74058802ab011980cd406b1037100df0076005e8019780cc0116a07300222813f010b00457021681d680a1604080162818100ac00807021c81e0803f8046003dd01ad009a003b202e700fe00d9004bd039d01d60092803200354009d80994048202cc011380b440719031a0127808bc02fa02fb81ef8088c0589038b8149809d6039201fd012d00bd005650388012a4096c0140019a00984073c008a0157006d80464021c014100890047e027e0145002300468012e01fc80dd001bc043200bc8149805a002d4013c80c3807c001be01aa014f006b8067a01bb0069008cc047f00ab014b002600560014c00b0007bc041a01cf004000530036800db81018081402f401b280d2804ac041e011f8138005d604be01a5017680762015a00f300c7405940198031f009d00a0c04d201dc0110805fc04a801ba010a8067a032202a200a18052a0586021e005c80764067801d30086c08de04f3012a008a4081803f2028c809d40c8c0150020600df0097e033b01b2013c40580055f01f700fe809d00458015700cc00482030e011b014e0066c048a01fe016300806039b00e10153c0d18028801ad817f808cc02c300df00e38079a04da01c8019b4083e048e006a0047001f202960039007700288015400bd008280448019700e78050c0088015c009700a70063000860171004e8060c02330072006cc05860300006b003b008d802c602c7008d401f2045701258050409200100020e8062803a002c901d5007780200018a017000308059c01fd005a0074002c80202018200618050a022e01b7009bc07fa0356007d0079805dc027300560113c03f80403024a008200738023601e8008e4051402f600be00670044201e102af00870020a0372027f00ba40274032b024d8095001e0028c01b400b58028a03ee00a800ae4069403d2018c80b60076c0122029900aa406d003a40160009300510020b00dd006e00638029c01c700f640748027b016580480067c061400e000b500842042e0135806f8065801e401b90077c0aba031701c9002300118008d01230014802c8006c0056003e8033401ec00cb8063c0166004400a20049804f80308003100a08027402d600c980390031e02c30148002780058043c0163013f8046a00f5020d8062c01f2046000780107403140170014c80b28026c0070006b00a600184025e00ce8021001a80164010100c10030c0255011100db804de03fd018b00388021c025e012f802a007f601b401d1810c002f0033c011700f4001ea02420103004a00278019500e2814280438010501a7013f804820116018d80f0c02680084013a00d2004d40121017f0054003c202de0189007e4033002f2008b013180552036801d2007e0044402600105806e80340023c010800cb8079a025400f580abc0218024202d4007000368037901bd0098c02ec02e400e600d9803a604e50167809e800a0008c0044806780014014000000028001f4016200c60047c015e009b0016003c0009c012c00c0001880424009200db0048c01c8015f015580980013c002c019200898060c016d007a8088c031600f901100012004ba0162009000a44041401360038002c801d000aa0111005b4010800b80082008080568014e01068058805bc0157014a80b3800d400ee00ff0073c015002ab00d800a9c06f800a0010e007f8052000e10101006d801c0013c00be8059407440190004a80d08081c0241008500bcc06f6011c0042009500660022e0030809b8028001e101030097803920168010d0045807ac02a9016c00df0033002020128007ec02cc01a0010c00690041c038501060078c046e010c00cd014f00310014801a480c9804c6016e016a0073005ac01bf022a80b3c04740050004600224033c000a00a000000014000fa00b100630023e00af004d800b001e0004e00960060000c402120049006d8024600e400af80aac04c0009e001600c90044c030600b6803d40446018b007c808800090025d00b1004800522020a009b001c0016400e800550088802da0084005c00410040402b400a70083402c402de00ab80a54059c006a0077007f8039e00a80155806c0054e037c00500087003fc0290007080808036c00e0009e005f402ca03a200c8002540684040e01208042805e6037b008e0021004a8033001170018404dc014000f08081804bc01c900b400868022c03d6015480b6006f8019801010094003f6016600d0008600348020e01c28083003c602370086006680a78018800a400d24064c026300b700b50039802d600df81154059e023a00000000000a200de0005000000000000000350058803180077003f801cc005800000027000f0024000460061000c8013c00f300100057c04960260003d00040034801c600f30055401ea022300398032403980048005680468012001710105004d800e0009a00620025803b400a50018001c001180172015a00538014a0162016f0037c037a023e0035002f803fc01cf004e0096c036000e701ae001a0036001920130002e4020c01b600700010002fa016501ad003a0012a033601a7005840204021b01998043000cc0110017400318009e00e60080005c403dc017e00d880480043400f201e300aa40538013c00a2006e8033801e3008f0065001f001a400c700c9402c80157011b803e0033404e8007c00520052a0302012580538050801cc0133005dc083a0227010b000000000002700060002800000000000000100007800480007001380096002c0000001380032002400230020c005a007e003a80080008e01730058000d000200054003b001b0015a0046005480168008400ec0024001d4010e0060002580240005000660031000e0010e017a0043800c0009a0069002d003d000b200780036803e000c20100005b001a801600141004a0027001c201200058808f000a800ec008a00360011000a40087002cc0080013e0049805880170008e00c30055801d200c300620090001f40066005e004bc016e004f0065003d0024c00b3009b0043c016e01c9007900738028201a0007e0049802f4012c00a80040001d800bc0078004d002d8014000a1007bc01f001640154003bc023601f300cd005a8027c01f400b1804ac02c4023700d0007b000000000001380030001400000000000000080003c002400038009c004b001600000009c00190012001180106002d003f001d40040004700b9802c000680010002a001d800d800ad0023002a400b4004200760012000ea008700300012c012000280033001880070008700bd0021c0060004d00348016801e80059003c001b401f000610080002d800d400b000a080250013800e10090002c40478005400760045001b0008800520043801660040009f0024c02c400b800470061802ac00e9006180310048000fa0033002f0025e00b700278032801e801260059804d8021e00b700e4803c8039c014100d0003f0024c017a009600540020000ec005e003c00268016c00a00050803de00f800b200aa001de011b00f98066802d4013e00fa0058c02560162011b8068003d8000000000009c0018000a00000000000000040001e00120001c004e0025800b00000004e000c80090008c00830016801f800ea00200023805cc0160003400080015000ec006c0056801180152005a0021003b0009000750043801800096009000140019800c400380043805e8010e00300026801a400b400f4002c801e000da00f8003080400016c006a0058005040128009c0070804800162023c002a003b0022800d8004400290021c00b30020004f801260162005c00238030c015600748030c01880240007d000300178012f005b80010019400f40093002cc026c010f005b8072401e401ce00a08068001f80126007e004b002a001000076002f001e0013400b600500028401ef007c00590055000ef008d807cc0334016a009f007d002c6012b00b1008dc034001ec000000000001e0000000500000000000000014000000000000e000f0012c00380000001700064000000460011800b4003c002d0010000ac00460008001a00040000000220000000140084003d002d001080028004000168005c0078000f000c0004000cc002a001c0021c00b4008700180011400d2003e00180011400f000590010000a40040002a00290024000c20070003e001a40168008100460015000b8007400260018000a8006600598010001bc008700330027000fc00de002d003a400f600600040002e800180094003d802dc0008008a007200498011e00c6004f8027c021200b2005b00424010000a80093000f0016800d8007e00290017800f0009a002e00180011200af803a00268012000678042c02c6016200b100438034001630081804c802be01a000c60000000000000000000000000000000000000000000000000040000000000010000000080000000000000000000000000000000008000100000000400030002000000002000000000001800080000000300000001800000002000000000000600020000c000c00080000000000000000c000600000000a000300060000000140008000400018000c0010000480030001c000a000000000000c0000000600040001e00070009000240018000100080000c0024000c000480048000600090001000600024001200078000c002a00180006000040030001500030005000240018000c000140028000e0002800600030000600000006c0048001b00100005000240007000e0009000380009000f0001c00120024000f00028001e000f000d800380014001c001200024001c001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def cum_T2b (i : ℕ) : ℕ := spread 17 8 (Nat.mod (Nat.shiftRight packed_T2b (Nat.mul 2397 i)) (Nat.pow 2 2397))
noncomputable def tier_T2b : KnotTier := ⟨3,25,141,xs_T2b,knot_T2b,ceilKnot_T2b,cum_T2b,cap3WithInv inv1000 inv125⟩
def xs_T2a : List ℕ := [544,972,328,448,964,464,712,152,672,136,558,786,678,886,548,892,398,966,512,916,472,168,832,894,256,774,498,938,476,184,128,112,96,858,356,312,344,772,196,594,884,272,824,468,764,632,954,248,904,572,716,264,144,432,932,816,704,88,232,56,348,64,766,516,72,624,378,866,424,692,874,694,504,32,304,738,416,616,684,658,188,104,586,574,946,492,48,686,358,754,836,24,732,844,224,608,934,808,156,532,564,16,216,372,478,394,8,208,316,408,538,674,828,276,116,636,268,852,148,172,298,628,566,364,484,644,734,374,746,554,918,198,332,292,436,494,724,838,458,666,924,428,908,486,76,652,132,846,982,854,604,524,228,244,124,412,164,404,284,324,804,708,812,28,308,236,4,44,12,444,36,92,508,252,204,108,68,84,452]
def knot_T2a (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0xfa3cfedb9de136bd4b39c8307bbad5af2a3a2a719623f89a0d7d1db709a964177579454b1133e8e1320af2587d1904b0f0320b42808c1e0701a06016050120441003c0e0340c02c0a0240801c060140400c0200400 (Nat.mul 10 i)) 1024
def ceilKnot_T2a (r : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0x4343434343434343434343434343434343434343434343434242424242424242424242424242424242424242424242424241414141414141414141414141414141414141414141414141404040404040404040404040404040404040404040404040403f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a393939393939393939393939393939393939393939393939393838383838383838383838383838383838383838383838383837373737373737373737373737373737373737373737373737363636363636363636363636363636363636363636363636363535353535353535353535353535353535353535353535353534343434343434343434343434343434343434343434343434333333333333333333333333333333333333333333333333333232323232323232323232323232323232323232323232323231313131313131313131313131313131313131313131313131303030303030303030303030303030303030303030303030302f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a292929292929292929292929292929292929292929292929292828282828282828282828282828282828282828282828282827272727272727272727272727272727272727272727272727262626262626262626262626262626262626262626262626262525252525252525252525252525252525252525252525252524242424242424242424242424242424242424242424242424232323232323232323232323232323232323232323232323232222222222222222222222222222222222222222222222222221212121212121212121212121212121212121212121212121202020202020202020202020202020202020202020202020201f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1d1d1d1d1d1d1d1d1d1d1c1c1c1c1c1b1b1b1b1b1a1a1a1a1a19191919191818171716161515141413131211100f0e0d0c0b0a09080706050403020100 (Nat.mul 8 r)) 256
def packed_T2a : ℕ := 0x5e65179945e65179945e65179945e65179945e65179945e65179945e65179945e65179945e65179945e65179945e65179945e65179945e65179945e65179945e6511cc4473111cc45e65179945e6511cc45e65179945e6511cc4473111cc45e6511cc45e65179945e6511cc4473111cc4473111cc44731179945e65179944731179944731179945e65179945e65179945e65179945e6511cc44731200da5e65200da803691cc44731179948036a00da5e65179945e65200da4731200da8036979945e65200da5e6511cc4473111cc4803697994473111cc44731200da5e6511cc45e65200da803691cc48036a00da803691cc4473117994803691cc44731200da8036979944731200da5e65200da8036a00da8036a00da5e65200da8036a00da5e65179948036a00da4731200da5e65179948036a00da5e6511cc45e65179948036a00da5e6511cc48036a00da8036a00da5e6511cc4473111cc4803691cc48036a00da803697994803691cc44731179945e6511cc4473111cc44731200da8036a00da8036a00da5e65200da803697994803696c5a5a7e171585afd96c325ae3d6e8d5c2dd6a3c5b991688e5ae096c375be196ea25b7356ea05c08571055bd2d6dfc5bd7174735b9ed70115b8e170325cae16fcf45209170845a1d6b485b49572f545279714c5c2516f9c44d9118ec46229739b45a8570935cdcd6df2447e5146b4506519714542d182f5be796b9d5ca1517145caa5192d5c9a5746f5b8b171225b795739f5bcd5703b4679917cf7bc71757b7cc25ee954584d18e95c389f1217bc9d738f5c0b96e4e7c5a919bb7cc9dee795c7c170f87b2016e524591918bd45eb5f04b5cd5518274599d18047c90d737f467d56e257cc21f43344f81f2b17ce1df30b45b2119855cee5f2704567513537c921efa95d3d5196b7cae174e97cde5f4247c6cdf2de7cb7172947cda1f1387c29973b15c349f23e7c88515677d975740d5c519f4417cfa16efa45e4d715f5c2a5f4037c8e971344661df2b47d011f2ea7d43d705244ec5162045765f5e646351f7597bc0df5845d239f4304577117525d1f174dc45d31168445e6519127d6e9f1a37daedf7e87cc7175267c975f7b35c0d5f42158d095d2d596d5612c588c562d1596396290588cd63015828962a4590bd67c7595d1628359aa968375a41d640858a1567cc5a4f167025996564ce59e216a225a1890eea441ad0f0f57d1565205a2410c355a7d5649a597f50b0f4401111cc5ab4d0df85a68167f958bb909f4432950e2844c6d0e77446e966345800d635743c9966fc455fd6ad2599a1663159a2965ed5a6dd64fc58701118a43d2de2305b669e72e78bf90edd44b6967ac7923ddff35968566b059069e44645109e8227851d67465a4dde038591a91059445c90dd978b71698443e4d0f5243ca9e31859dc50ebf58d61e430798550d1f79a61e59c796a510074446d6727795b110c642e95e568785616d04455e1e7c95a811e34779d51e50379695e4ee5a69de55178d0de33d5a8bd687d79149e432446b9ea795a29163fe7a905e89258e990fb659b9567a57a0e9e5b55a1c50d7079af5e90779f59e883597fd0be3443090b3c7ab5913387b629e19c79add6dc77a0210e3c43b896a885a9750e2e44285129a44335e94d78499e9b37af85e78a5a6a5e6ff7b07d687179dcd590d557fd5a4a55221572155d85588f570fd588756cc9586c570715ad956ae95af356df15adf573655cf7564615a8f57f4163bc57a295d5256add5fbc57de55fb0419f1094f42715565e574595f094233d5ed0571b55c1440725092542d3161ed419fd6049581fd5a8f3ff3904894190d0ecf4264d0c4157789561956d79091e577251045589855d0a571815d18569c15fe356c1959d0429210a4f754ed632e76541d68a41ff10df4577c1d67074d195d1e583995c2b767ad0c5e76bbdd3bc575b55f6d7549158cf422810d2a4201dd6825905509db42719073775a9960c741db95a7275b3dd91d417e1daac762e9d7d74264909275846dda3d4278102c3764e5d522596110f9176ac160ff75245d89c765bdd98f75f6160dd765a5d5ac75e556217577b9d78276521076a7747d612c56a6dde4d7643d5ae8425c15fa7571add8db764115f9941ba1dab2763fddab076cf55e6a40c250a9b4172ddccf439c5de507539dd9a558bedd9d141f0907fd5901d6274422750be54326d0cfe76ef5d5367744ddd057698162bf765d5dfa157f01d8db54af9502b53ea94e16536614e3954ce94b96542a1514253df95236544e554a35533152e8551cd571b54ddd4d0354c01582555a89563d557e1527a55af1576956084fe0e40ce9027d52c3154645538cfd275690d533854414f97e3f429053956784fd1c56459525b53be0f8b33fe39013241e18ff9f41fb5563153379509d41551560342a19565254cd55551552e153d4543594d9254205039341485c8ac5535dcdb672670fe19415b152a672e95c7a353b0556e053ee5ce4241ac9d0a97258d550d55ca9c8db5404d038a41704fda972e7d55a6405f4fee6403ddca0254d18fb2055291cbe373938ff2773e79cce872ded00dc40295547d736d504873f89dcd2072c095b3a42901ce3455525c67372929c8fe73f85cde255539ceb9724b1c85e55439545472ed1cc9e40785d10755aa5525f74e75cd4b5513d001c54b2d51bb7356dcbea5550cf7e27367dccc17356dcbcb550f4feaa41014fce873e9d0569749f9c88773d9d574373b7503154072156a655af5014140fc1053e41061ceae724d9d06574845ce4555d0dce567402153cd7341d466050ab1457b4fcd541a950d4545305158944a050f05432f5277547cd51805472b5237549e45207147ed50ab945fc527d15004524454aa351e214b1a52f914cea3daa4fd8a3f235435551d894b293dec14c935159146db3c968f96a3f7d950603dfd94d255349944253c3e4f5de3e62d00323f204ffaa529c93f3d52370fb4e531e5025e538594b2c527bd488552885499f5111d45f63f7d900a26f4594dd06fdb9bd663e518fe345261dbd066ea7d474053595491e6fd90fe6670f9dbbc5529214e676f8c5442a3eda1024b3e251c09553b84fbaa3ec5cfacf6e9e549373da55485f6f491c0583def5c51e709e1bd673ed1cfb7e53c95bd4b3fa4cf7926fa19be8555128ffc170e1d4d236f74dbbac6f761c474703f54e1f6feddbd706f2c54e5d53105bcbd6fdb8faac711ed4f225207dc6156fdc148493ecf94a4452275c3156eeed4aa23d695c3ff70725c197703c149bd3e16cfc683e499c4773fc2dc4626f505c07454075c2783ed94fbcf547cd4eac3efa4fd7d3fa3500526fdf5bdea71bc1c179703a5502970b29c41c529edbdb14f21d3a464f98939804e9813b704f7813a604f0a93b0e4f0b540e8502b53eb0505693e53502f542094ff3d3b434f27941a151469426c508053f04505dd41c851708f2153d8c8f31a4e831403c50548f146516d53c1c4f4f8eb8b3c538f4eb521acf063518893ff74e9e0eb1d3c07cf33c3dd64f4fb3def540734d20d40403d29542103e81146a54ffcd40f4501754330505e539ed4f4b4f5393e48daedd516a9b2346bb88f22c3de3542ef6b929ab334f0e1436d5063db4413d709b5186b14d438a50c6db05e4f61cf4733ea54f24f6ca09441c3ca44f39c3c579ad2c50748ee424fe95b27a6ced0ee4b6e161b5d36bf64f4073cfe1434b6ce5cf57f3cc99b0bd6c1854c383e13db749507d1b0506c8f5b07c6d9e1b3575140db1726b6a9afdd5147d42ae6be11b1d83ce61b755508713ef26e951b2de4fb74f544504613f486d23daf26505c0ec716d525b3ca6c6bdb52c4fef0f1013d2c4f24c6cdd8f6e36dfa1af9b6d23947076d078f5283d969461c51128f24f3db2cf5f03e4b5b3866bd29b97a6d8b5b3e351255b4036e95943496bb8131324c3a534544bbed30574bc5132e34c8f1308f4c72932364dd0d36764cdd135ef4d301342f4d38534d44c84134aa4dc213bb94e2c937f14d9cd3a4b4db793b2a3a2acf1c03b8f52fe24d5c536e739e4d39d24d2a933693982ceda33bb953bd93aaf536fe4db0d2ead399f8e9353ab34f0743b548f0e64dc352e2a4e4b8edf14e438f2614e8c137844dfe1378f4dced36b34c43534763b8c8f27a686b539db69d41a2da3a4a0ee7e4df81a35e67f5533924e5d9371a69b8cf05469f81a0c44e5c53b2068ff1303e3b1d8f4a23aea1a52a4f0c0ec2a3acf0eb4d686353aa23aa6136af69c01a8f43985daaee69e69a2de3b524ee424e9dda8363c120ee8469025a52f4fe84f2666ac59386368d49a57e69125a8a769e6d3905694e1a18668c55385b4dc09a420694b0eb9a6aca13b7f4d00dad976a511357a3bb29390f4cf95a58d68f49393f3a015a84b69e21a43069d2936e63ab04eb043a845a7173ca81ade468991a8224f3e9a6e83b024f07e4eff13cf33b10cf0c53c38cf32769be9a1386a35dab896a3013bb069c9daafe4df19a23c4b6752ae349f69277b4a04d2a0a4b25127804a89528c24b5212ec14b8fd2d954bf712d984bde12d7f4b7452a754c43d2eee4c11d325c4bbcd2d9f4c5ed2fa74ccfce36c3a550e7c24a32930cc4b8c0e13c4d3992b4f4a830e01539858e8eb4ccd4e2134c5b92ac349decde5538d90e3173a868e4933a05d2e8f4a9992be2395d130273ac81314e4a97d32b64b30531a54a76928c24af1ce5243ac0996554b3359bdc66070df1b3a2092c5d6618996b94a3e531d04a9e99c0939cd99d1265239329f4cd3198084ae0ce67339b3ce29f6617530a939760e5e2384c997c74a6fce3aa4c02d9a51676f0dc48679e9997a65dc8e560390d13095673f8ed03391659a6f6635532f93acc99baa4ba0d96416524d999366e959c404c3bd97b365f9597094adbd2ded668419a83396359cea4bbcd2c0367d959c594bfb4e2bd4ad092afa661d994ca4b424dfae668b99970657b198854b618e1d439704e03866958e93e682f9952467219314166444e3763a25932cf4bf70e5c93abf4e7953a155986265a6d9bbe678d19ae74c8ed9bbe67b292fbe661ed214447e8921a8475b91ee647e2522714874d1fda47a211fc548ded223848c0d247a49595228a48ec123b44844523ab48f712976483f5264648b2d27b64a0092657374e0e47f387351fd048739270236e9d28f5488a1221635578e26238aa92a4836c412442495e91feb35d7cde0436b08e3b837d94e59548fad1d8749b28dfbc49a04e51449c9126ba48d5d25af4930d24f9482a5221f388a4e483619b127b162b6d887e36288e1ec4909989d96227523ab4930120e262fb8e1d163af9859649d7d281461fcd21163826ce43136d558bce4a59cdf99382b4dac6627252477380dd2401631f98e3f350518efb638e1891537a24e0794a7558c6238cecdda0625d18aa54b8f4e493639612a9562bd98a5c62dbd8c946314926d1630098bb66268d263c493f18dd462a74dc4263ccd2942495bd8fb963b9122473756d238e48bf58b7a6274125ad36cc98ef0634318b7f632b925d636a38e112363bd8f9d3938594266211d8d5b4ae5d8e0f37498df6f4ae5d2a15378b4e61c38d70e4cc62d49884463e1d90786344d2cf96361991564a0918cf645e71147446395164145e8917f8467d1178f46201172d45abd19eb4697919c846e3518c946bd51a9046b811816460c91ba34737118aa470b9175646a551d6d475f8d53537a74d98345869192a46e68d037479d116e446804ced035808da9f48034d1cd4712d1b9045af0cce136328d6c636e08d5ad3872519f7447ad1972369b11ba837f611e1946fd51ab8471d91c3a478cd174345f8cdbe0374f17cad47d697e545f448d04b368891dc85f0b57ba1463611ad3467817df136f7181e65ea091bf44761d7c4346640dd6636dc4d27b5fff11c5335c28d7eb351c57c8f46ca0d84145f297e945f924cb9d6057982ed5f014d684364291e975f808de3234ce17e265f39d24d7374fd835247c657f225f64d8011600e57e30473f57ff0604197e6c47b751cd75f92d7d6a35635832e4773d1ba260b357fe945b10d6f646c811b41603557f55471acd33c6086d82486021d81fa47130d11e366b8d1dc60e1cddd4617317cf05fc85217660b50d635353591e1f47cecd910382b8d9f337d517fbf5fa05842f608318025477e1809b60e191d845fa490c54429f90e8c422790c79435050d4a43e590b8043c0d0bc643fdd0f2343f290fa443b5d123f442cd12cc434510ff444c811604445ed12a74396d129a45019135533844d87e346050b96439cd14d13345913e043c510ef331ae8cfd0347f1179c32ae113d84528d0d74318f4d0ed3388cd70d33e4cd90d4439907f544624d1bb4546cd8bc4559514004459111c84427514974330d100a34f6cd5555be5916345c7f56f4133188d4db452956e385b00d12454498d0f3f5c90cd3bc5d7f96c444561515ef5b8550d7634ed0d80d3364d72ea459b4d2e6345f8ce0d5c21d145334661102c5ced571a3313ed74245d6dd70eb344ecd02b461e1745f35840cd155c68d6db546e94d4af5d7bd169c5bf256f955c8c172b75c435172d5bf0972035bffd14ff44f4571135c1d0ce285da8915db44895796e5cf490fda34681133243f1173705c27514153311172705cc75715f5cd4912d932d38d5c933315740b3548179a45bccd743b4629173a9346f4cbd84650d159b34df8dc633457cdb2e5d6356fef5e35576155cefd16e25caf578b244cdd6f1f40fb9029b4154d0207407a1052741a9100d140f1d051f41065079441b390899429850701429b10b8e427510252420890af942e2109a7421f1067a42d5d0aec42ddcc812349f0c8d53fdd507ab429f4c26c43d31066141bd0bf09310d8c9d143c20c1e44363906ce405c8bdcd32eacc71c33444c63d3482908ab40671044d32ed90c2e33d2d09c6417ad0aaa4231d099141999018d41394cb083428d62a74285d669459294c4ad32e0108d158eb5601941249088d40d6964b9337c16b765819d0bc4431e562af414d4ccda33314c4a159335089d329f4c4f331f45640d42114c7c9424c1695e59ea8bfc85a579682d59384c7f73273508e159f14cbca3140d64ce5883d0eea33b956a744249961c35913d64b159ff565b34376d61fc593bd613d41e710953596356211321fd6ad042a9106915c0b56b384277cc8a9421bd047159f01651342764c02659a7167bb594c164a042400c57733584c5c559f5ccc395bd3960cf59f5d0ca159d34cd37317650c0942c20c74e35484c97a344e5688258d656ab55a82565da42d3567395ad4908e558dfcf81f3d7f4fa8b3d2dcf5fc3e3ccf8733ef90f9e03ee28f9773f874fb1c3eaacfc303f4e8fc3a3f150fb913dc24fb284071905413fa80ff9e3ea71005d3fd3d003e2fd40c95830ae8f7a63fb54ffe82f08100fd3ec54fce42e578c0e730a3d04022f375034640374f86c2e034c2422fbf8c64630a28c8f63f30cf4553f670c2d43faacc576405b0fd883f8a4fceb3ee20ff5e3e01cfadf30e1cc8dd55a3d00c95683956d5300c0c3ae3fe0155b6547ecfca540868fb8c565f4c77b56db151df3fd19024f559c4f92430b50ca362fed957f740efcc33f302c8c28255ed1006531148fbec56f11595d2f1955b3356b7d575530b80c43440bc15a4531134c01d55af1552a42554c79257a0d01aa552dd5751567455aa7561c90356559c159bb55721029640209587255d84c22757299034c3ee0561b156c90fd93309e100e63ecd5599855e4901112ef895c6e564d95ade5659cffc62fe84c6dd309655abb317ad60985532d5a7f4123559f4306c0be0b415f503bf30b78ce8230e74ce2856bb956d8573d55c335656d0309565cd613c402fd567d3c4f4ee593c140ed993b79cef5e3cde8f0333c748f2b43c940f3023ca90f4533d25cf3573d7e8f5dc3cdbcebdc3c468fb773e7e8f79f3e2b4f3493dd84f6853e4e8ba4a30a24b9dd3b860f48e3dc4cb5ca3ed78f1483cd50b1fe2dcccbaee3f2fcb7083f040f3a43b768b1ca2f228b81f2f794ba0b2fce4f5b23a76cf3272ed78f52a2f0b8f8ae3d148f5f53d82cf4e63d950ec0c3c194ba213090548963db8d4ce751d58b8952ea24f6fb51f1944373be98f7743c9b94cd33022d4ecc51730f6b23e4e549aa3c410bc672fd74b6fb53290f8412f270ba642e44548b23d8ecb9d13c9e14e3a52ffcb57a538314f0652624ba022f190f7615324cbb702e3f148c4525b102cb3056d527f3d9c5468e5271d48b453a4d4bf23e7714ac852d6d48c03e900f96252e954c9f2f309505b3e6ccf45a556c94c983d23cba223da88f4e452d4549a83e188b49a546b94c44539bd4bbc3d540b7c22f354b8f653080bd6554fd548af533bcfbab53a6cbae22e300facd3e650b98a30fd0bb7830e2d4d0c51f615087541b94de33e0d54df3546dcf75052380e61639654e62f38610e358393a0e8af397b8e402399d4e67b3aa2ce9a939674e8783b230ec703a5c8e8cf38924e7fd3bb84f2473ac84eded3aea8ede43b00cef8e2c574baa52d5c8e54b39fb8ed582bae4f0cf39cfce8932ab14b4122d1ccf1c12c420effd3acb8e2722b4a4b6162bda8b6f02c848b83f3adf0e1be3aa50b31e3b620b47a3b7f8ebec3ad6cea643ac0ceaa538c64e86e2d3fcb88f4ef70ec334ff1d3bce2c204b27c3a8b53cd84eab4e82c3aee8ea8b4f994ba5a50fa93b703b910eddc4ffb4e4472d568b8192c2c940943b740b5d52cf18b3e04e6bcebd52d9d4ea16504413fad2b3314487512793d3f2cff4b67c3bd2d3de22db60b4cb4f1393de23d608b9d251d98ef4b4f13d3db44f47d42e050698f1434f2fd3ed54f308eefa3b9f13cf150244b4e7511ecf0ff3aac5482f4ffa8ecec2c978ed4e3a46d410b4eaa8ec472c435446350da93fa94f5b8e9a12c3e4b4072be513f562e26d46f64f01d41253c27143ab2ca28b3873cf5cf0252c8a4bbfd2dc8cbddd4fbcd3f3651d7140ae50040f00e507ed43163ad9d3b12382ece047372acdc1037320e10138684dbde377f8de2b3847ce13738a04df2f38814e27d3969ce31838388dbb538e28e588398a0e6b539698e43e3964ce25e39c24ac302c624ae1537b44e3d639594a80c3a7b8dfb237d70a6042ac48afef3a69ca74e3a944df7636cd0a5862b864a91f2c268ab772b890e19636f9ce2132ad28e4bc2b030e5bb37a7ce66037f90e61e37c1cda43380f8aadc2c891309e37bf535534bff8a5c32ab08e1c94c1612d74375b4e3ae3814535852c2e1371a4b558e786394f9331937c80ae062a98ca9384d1b4e3952ba48ac492a5092ec337bd0ad9c3923938374d394a5364e53d36434c8ccab0e2b430e4354d6c8b3ab2a6592e964c444e88f2c81d38d7385f930df4c2b531614d65137a63a72d2cf24c6c5306238a18e30e4cad533732b585357b38a7ce0614f75d35803a1d8aaa038900df084d3f92cc53816caa774d08935ad4bbe92fe537f78a9002af68a5f04c034b0904e4c52ee64da88e3a34cf48a9d32af40e99e38b84ac442c9bcac672bcd931f74c7f137fb4d1a13292391d533694dccce3224bd8cd41235288d4cd3473cd29934ca4d73b35814d35734ec4d49a3564cd80c3558cd7ff3615cd6e736300d51e3555cd6b23660cdfd2364e0dcf336868dd4b365a4dc2b29060ab98299d0d52535964dbf528b74dda135fbcd75b26e2ca7642999cdf15285f4dc7e361b0d1bc27abca84c28a34abfc29720a97336068d1243722ca56236b1ca69237418da8b36c08da0036c90da4a34ea0d5f729efca81d4803cdac849645212728498a4e1365f122e647f00d7d236610d91149464aae649edd1e2036c30db7048b40d30829964a6d62889d25e93790ca90929bdca3ff4853cdadd2a948d7174a339253a275612a554a2012514296bca93437499262c2a424a38347e9923e4387bca9df4a894dbb9493b9254e48d1925eb49ff4ddf7484d9243648ad0dc1436b0124c4491f0a3904a77cddfa3646d2b7c4a5dcd9f929510d996358a127a648aacd8cd29c65291a4a8cd243c49620d7db289a8a53d2857d24fe2a5f52e3248245271238045269a2956ca32c38ac8df35295b4abb429f1cac4949191219c4a32d29da494a8de69496292a4a369a524a4332a8c7ba32794c8a432ba0cb1c33b70caea32cacc86b33368cd2233d70cd1333b30cd9333fd0cf3c33924cd8732ebcd056349c0d00b3494ccf79340b0d12134e289bf828c2c9e5232e58cccb3471099a7356a8cba9334f49507279389ec734fcc9a8e34bb4cd6a31fec96222814c9d4d2825c9e1e29420ce05320f4cfb027e18cf1428600d46c3402cd18333510d2af347ecca4332ef4a0dc28541132e34955188b455189984277fccfca4521113da33244d0543375519e5294691c2c44968d1ba3440116f0333bca14527f6899e346098d0f827d609c4c2748d156b338e89f0232a75187645e68970e46c591c7e45f8c9ea02822cd28846b18a10d269ed150445544d7b928a191bb134a8d185a45ead18ae45a05199334ed1155d460a918653500cd2cb462dd181427aa11d5533e3cd1fc46f3119f7335209d19336b4cda74619d161b33dd49b83473151e2c465311a90332409b7c2816c9a1146168a253486d512ef467b4d91746a8c9e9226808d6c0350a09c7728e6c9f9428a591780455d11bf9475a5199734c65180747dc0d341467ccc22530090c0e92fb2cc2a3307fcc421317a8c1173045cc23630f0cc50230e54c1f831c28c689310e0c4b930ee0c2c5316dcc92d30fa8c72a31a30c776320e4c93424dec9b6e25ea0c48930594c986250dcc76f310d8c371240cc972f259c8ca3025654c59632254c36a2383c97ac252949a3225ef89dcd31ac0c0073231c99f9317389c42320b4c7c231220c470316c8c937308d8c392265649a4341f90c97142e2d0857254509b6d317b108d541c60c582314f8c4ce436d89c8c43afd080032058c7c642794c3ad25b2c9af8253d50b9c3233c989f25e4896cd420f4c6bd26544c27b429d10a65241f90cf243c710b0325b7098dd331590e1825fc09398429ed08e133bec9bad43cc0cac7426510b1142d910b3542c00c9fe42565093242ed8cac1323390d1f42b28959a438c4c846320910e774375cc36e25da4c717319590aae425d8c6ca258510fab43ac90e0843620c4c324d489a62252590b5126aa112c3422150adf3386d0ddb25d38916b33ca4cba1267fc9de125d8c9f4f42c31084b43b510e9e43040cd3f433350fde328150d922e698ba102e9fcbada2eec0ba672fe18ba1c2ee30bad72e898bc7f2f04cbb3b2f1c8bd0e2f5a0be082ed78bb252eb60bd412f218baeb2f4fcbc552f8d4be832fc108d48248b48e742ebacb9f32f5808ae02fde0bb242f0d089d0228888e502fc1c8ad02f800bb8c2e6f888962456c8fe0248e08cf4256c0bde12e46cbc4925080bd13253d8bcd62f594bc2f2f31cbd4b2f960ba8d2f2f8911024ca4fdc92f3fd00263f2b08d1c24240bc813f9ecfdd02ee50b9a92f461008f25081020b3f724bc7c2f334feef2f438923824ccc8cfc3faf8ba0e23f808eac23a20fcfb2f0b08bda2f254ff3b3f7708cc6407f104084036c8c4c23f40bd224018c8e6c23095007d3f9ecc079256c101912fe84fe4e400bcfdf3401cd00452fc54fe273faf8fddc2faf0be703fadcff3123b7101e72f964bfeb4059101d72ecf08f9c2f8d8bb5f40358ff2c2eecc89914088d03a04021100952ec448e6a249ec8b28401848fa840ddcfd633fe9cbf8440c8c9150227bcbeba2ffb88ef024ee890b8255dcffea4025d033e40110fe5f2f820ff364010cbc863ff38adf32ade4af962a9acade22b810b0c52c894ac552c068ac3b2bc2cae482c538ad3e2be3cb2d72c3fcb27d2ba10aed32c964b5e72c874b2872c00cb33e2d344b419215508b0322644af352bb34b623212d0b3aa2c318b00e2101086f7220d8b75e2137cb4122d570afc92033c882521c648c8c21fa48d382cb28aa992cf88896f2cea08f142d808b50c2c748b1ce2c334b6262bd90b167231bc8f4c3ba94b7193d218ed7421ab08bd52cf18efc93b4acb3fe2c5c0b17e3d13c8df73da4ced492d318b5243b7a4b06722dd88ef222254f0622d5cc89f322c3088463bfa8b30b22488b0233cb2cf15921730f4313d628f3be21c1089e32de70f49722524843e3cadcee1d2e6348dce3d4f4b82f3bf38f23d3c38cf3733cd48b8ab3c05cef803c1bcb6cf2d578f12f3cc3c88173d344b5ff2d158f7a83d5c0b05d2290cb4db2c878f3b83c098b2e421a38f3bb3d7ccf38a3d768b15b219948a2221abcf4a122ddcf8553b85cf52a2e5c0f3cd21c5485a62eb24b76f2274c8cf4227b491c73d2b0f0fc3df34f5c63c810b87d3c6b0f88f2ca28f1f6295b0a07d29780a2d429364a59a2a270a3ea299eca64a2940ca81929ba4aa0529c30a6532ad68ac2a2af9ca4cc29644aa9e2b294ab972a270a78e2afb4ad042b34081c6212e081b828fe8a6f12b15c7deb2baa8a6c929f407ae71fc8080e72bd447d582b40caa58295587c8c2019c7ee221b2481d721548aa1f2876ca6e5205a0a9ca21bc0add72a044a9892a250a9e42b130a5a1294a0838c216fce0332bbdce6643889c805c20b40aa8038ddcded529a9ca79829f68e56a217c0e97037da0abbf2b140e19829c9083cf21b0c7f5338f4caab82080484421fc94e18b2a6807f3e29cfce42d3922c7f9c39d24e80239a68800c203dcaac83992084631f8dce5f337dd4b15722514ea452b324dfa6399d0e29039888e64a2bebce22a38540e1d52b794adeb39054e50920af4e8802b204a9403b1a8ea1c29e64821b2ad2ca96839a08e37b2ae3c7b5b3a08cea7c39d6ce7472a1cc7f69209f87d163a2a084f53b7acdf25395e0b1da39a10815a20138b0f02b3a8820a2162083f322084e796385a8ead73a418e55e2b9a4e7113ad98ac0138e3c9a5f2660c9b9d25b8898ca268c09b5126fcc9b2b276e49a39284949ccd26e689c6e27cac9eb7284a09ffe265749d8028800a68c284b49e58272b8a36c286e4a3161e2ec7f071f6fc99472776ca2391e140a38f27b509d9f1d0e47acc1ee80a5ec1db80a1c2283509ae71d630791f1ddb480731e9bc7fca2831c97a5279c07922280607daa28e749e9227c249e24274249f9b269fc9c8e1f5707fda34ef4a27d36238d5f31e4547c4227b34d79734c3c9d16281e49e8836ca07e5236e00d1762820c9f943595c99c21f3d07ebf1dcf4d677289647b021ee5c7a11355f4a2ad1eb0c9ecc3658cd9b31dc50da88370bcd89a1edbc7b8728654da691fa787842369a8d40b2a1c0814d376f0a33b34a7cda2c35ea0da0d36d48a4c735ce4d47c35bb0a2e228694d7c0362f4782136f2ca43128040e04236f809f4a1ed44a47627124d82435d8ca17a1e23cdc1636de0da5a36374a02b1d1fc79c71dd1cdbf020250e04934aa0d9f6293c8da381e8147cfd29f14a5821e6407dc11fd4880d736cccd690376b4dbb436410a63d36694df3e284f4d55f25acc95f123f248ff623dac94ab257fc8fa62547c94432532497a9250bc96f52557c967226a809a1e25d508e6725c389b05269d09bef25e2c94c026a3099b6274d472101db907643243d49816268e06eaf276d89686250bc6f771c9fc787427d446ef52709c967c2499c6da71c56070761dfd872651dd4499392441493761c9a897cb1df8c995624cd09af5251589781244788fed24f64751c1df28c82b25418ce023241c6e191d0dc94d833344c7c723d0c993324838d0641d63cd21c319409943266c0cae724db0759e1ca247003330ec97f31cb10721a1c1c4c80d24fb4725726a5ccd8533a886e0133ec0ceac331a072fb1c46c978f334347b981c240ce34324d09dad1e118d195256f8c58d328e0c8f83435cd0f5273a4c98932598c7e52582899e2332e0cd581c7dccd532699495e6354f0ce0726a347062262c8940133420c95725ff86e5633894cd17335ecc93425cd86d2f1ca746fbd33eac78a5347d0c7a933bc8994d333d0721f1d6a49d842636474d11dfb474c21d334cca93269ccf3333b64cc9026e58cfec33b789717329f8896f223e08851216f484b2221508bc422314898621b0c877623be48b5b222548a49238b48dbf239988c4621b708a9a236b8954d239c48f0922b78907923fcc91dc1a84872ca1b7ac883b22924910119fa093a622c608c3c193886f041ca14967b1a85491682408886851934c6aa119e48717f1b4a871bb23534841223a446bda23d9c71bb244988e39236a08bb823c008ca821f4c8b961c81471ac2e8948f7e2f3acb9df1a7ac6d9e23030bce32eac8899723b8c8b502ff64706d307d4b81723c248f302f858874d1b14c6fe81a718bf96243946e141ac806c482e0e88d241b6848d612f470bfb419660c46031340bd6c1b4306e1124470b9f71c3546a5b2f1dcbc1a25f5871f63132c91a62f74cbd702f048c41030db093652f3c0be2d2ecbc919724954bc772fc8c6bb5308e093f723768c4c92fd048eef1afb490c522ec0c2792ee7c8e181ad10c3e930f94c1182fcd08d91195046ca11a91cc4321c688c4d32e790c15f24ffcc1e61b3fc6de226040937e1bbb071791bcd071d72f3d0bdc4319a8c0852f9509592309c0c1a423420bc16200007de91fee07ec71f5c07fad2054c7e362057c7cd81fe90841e20e5c7fe1208cc824420d6485f020bc87e571fd5084f52224087c1217cc81e3212c08444227ac63ba1abcc64f71ff848323219005f7f22584803220a045edb1969469d92362062f5227b883b81f4745b8518b7063ca19ffc64641ab9481321db2484ae1920882991af28892f20e7c85422016c866d214147cd52039868f81a594ae0f21c70b13c2b50c631719f44846a2b704aae21f610853a20b88b6241a8a8b3842a5bc872620e24b1481fe68662d1a93063442c398861a1936c6382190b0aaf520e68647920ac4b1682c7f85c942ddd8b7592bf3c65d119f2c84fd2c1f467ad192ecaf072ba0c8fb91a790b98821418b0e32d030af482d570b51e22510afd92c0f8af93221e8884c2bcb0b142198ccb44d2150482202e72cb28420d00669d2189482332d434b03820f885ff62d4d4b6b92cb28b4e820c3c5e551a4a4630e2cc8869342e0acace52d2e48b3b2d14866b818dfc8bfb2215c64571b28066d41aebcb2022bc8cb80a2d968b37721f08b28e2e408863d2bafc75d51d41c763e1d05c75171d11c75d51e25c768b1d42c77571e9f479151d92076a41e354792f1e2dc78ae1d54876fe1ec2880701fda47ccf1ea147e5f1e7387fd116d8065431785477be1dfa87cb0165687db01e44879ac15ae45ede1884c818d173cc7cef1f50073de14bb85b8716968634c1788862831e20c703f1f8305eb31e850662b1fad47b6b1f03077451efe07c011d648782817b84647c282807da829a7ca1451715061f01eba4a02527694764e1f84c7a4e2a2606430299149dd61f8207ca9294cc745317944669417e40a3b8204845fb1175305c0927d4c7d5a173ac78cb292a0a50715998a9da29da4a363179b060ae1f590a53d181d05e3a289b4a20f214fc65b22b0b07abf28e30a73c28734a6b029dcc7f092897ca39a28c987e6c1f9fca46c294805e6529a347ee91dde8ad6229d7c7a36182c47e031e4dca54d28c487cd11653ca8682a2f0a5202a1a07a45162f4633316fe4a52118ac0ac0f28108a75020e5ca5ab17cf05adc213748175180206833181e0675d291409f9e2a38cab3c29f807fb429a70aa021f168a2b41ba306cf31aee46d8b1afac6cd21c3dc6a481b91c6bd51be8870fc1c0b06ef01c2cc70af1c53c72c61c4946d4a1c7e072181d17c76981ce4871ae1d48c70941d9f854131795057dd1b774706e1ca8051331e30c70411bc5c4e7514eac595a1e01c533f1d4086e061aac84be415d085476172bc539c16fbc6fbb1aaa870031645470c317bb474af1bba873a91b46c75471bed46a8c1bf38573b17df4953a1c1909981255b05306165d06d662553495241b01873031b7409daf179309a8524790763a1c3349a6c1b830596216c745287255ec72f01697056d014fe8957b1bca052111bdf497c526974501e274189bfb25e8c54b11619c6f3326a08590b15064982125c7477f8187e09c0f1c7a496a626498950a267009c3a1d104970f265b897c91c5c87333268f898e6167049aa71c3ec710727cbc9b2d1ccb855fe1bf006e3d25d74962a1c3a44e9c26d349cce25e449b271baa0525d17128502c25fec588f2802c918c2724076f92662c599714a5c778d1d69855cf17b8859ea181a0973e256209cf327e50995a1d734998b276047293262a063f9183c062671814461b818bdc6327196d062b218114637d197cc636318ee4611c199746541193c4666218d70649519a886c1e19b2c680919c6069d019aec6966133c8573514e2065b118be06aa11302069fe1970c64c311e2450ef145c06cd113370674f1a38464b511c1c513c132305552141b45774195fc5def1a3dc4fb0193bc57721a62868301965063a51a02c69ba187e0642f146705a1121d58696822c9488d212e24528a191e4885b21fb465bc19dbc640f242ec554523a7c85de1a95467cc2334863901511457cd1325c8a031b12852c314e404c52220e4675513c286360226808c20128f48eb523c4c8a641361452ad1a7c08ca014ff84daa2295c88dc1c67c57fc23e146b2122ba88cb6223808be5236206b08228748c3e2300469a01aa008e6a22c084f742327469ca19cc48fa72347864fd141bc66c819be88a9f2283868ae12b488fc7238a08e7f23f34658e133f055af12ee48bcb154d891a721cd88e0e1bc588d06141884bcf1c3d86d4013f1059b21506c5c8c2274c882823c8490622370c6e14236e490eb1aaf48c6616964581e1725c5b7516a185b04175045b2016e7059ea16c705dcb1703c5bc516bf45c10179b05e04179d05b0a16adc5f74180105f1c17d705da91794c5d48184184695143244ad8170805a7b17e4c416b188145cbd177e84038118b049831894442fe182f05f0416dd0405f130a046fe134c847be144545d29152f45d5a12c145bcc1367461b117b705d9f17034602218b40598716dec4b58148bc7b81187287dde1ef584288122705dec1ef947c2f175245df21768080d1139fc80b81edd45fb4174788002172e04ef21387c44bd1fe145fa0128384bc3110207b4a17a7c4906168e87c821f3f841b22043482fc1f5484643128d45e071f4b44ec8115207df01ec7867a9144bc826f181a87e402007c7be02018c7ee0182bc7e9b200287f8b1858862b01fafc7f1211d40809117f305ec1208dc7eb816d8449d317ad05eff1feac7ec017e7443ca20a3c82292092882aa1709c44f912a9c44471fc744ed320fa87b0e1fea86520205f84962113186353187e04ae414ac449ee158ac7e421f550849b2068c7f591845080ca2096460cb1f31c4f7f137f452c3137f44ebe142e0502d1427c4c9b142c44f1914854506e141484fbf145c0551d15068560613d28535815594587e1574454e014f8c569714ef856800f9984b70113d04f3213bfc577e0f02c57c11526052920e4f8427610af858eb0f6dc55e91579050460ef6043df0f8d4469f102ac48e014f9c4b57153444183155b8426615dd4563d14b68518014b28574d13d305270117fc49411b97c55931c6d06eba0f150412614c4c6f4f1bb8455521509452351d14c47041d3b06d30162c853e51c45c501e11558482b0f3c471b915c8c445810f083f931bb90570a1147c51e31ccc872a60e82473a41d9c8720b106fc424f1546873491237c417c1c4cc6d5e17034460c1d69c57c61c07c735c1bb7c73151d0b057ec1c42470e01c7f055e915db071ea1c40840971d59056911535079451cf18549b10ea455e01477872671c14855a90fd8873061d2dc729f1d22051920f554434c0f378713c121a878931b2d07632167c8730410b003f3e17098585010e2c4c3c110804e711d4bc6f841e47078091cc2c59ba1c9107896150bc6e85126e048531229446c51165c4c2e123ac44ae11d6447c71267c4a47122144aa1123fc49d613f544ed1139484583138944dc61384450de12f344be113a684c0e13d803a5c10d943caa118584b1113e203485148504ba712d9034e40e83c3da214348353e1426c4c1511d8033e80f3e035d40f57837f50fa004c8b11a6c47ef0df704d370e9b84dcd11b784f35119204db21269c465f121183aac106c8626f126246666193d034210e1e8496d193446337120984d9111bd468910f62c6a80187784f1a1334c650d125343d810e094366a195604d000f168397b0dc8c62a6128703e2e1331c68191a190323f1a168663e19b6439df0ed4449b819a2442ae0daf463ff184304f2e0f9246a621232061341983062f11a1546855146e8617a18fac632d122144e4519ab063370e54c676012ffc47c41bd9c6a5d13ee8397112f0c481919f24634112c14380219b28676519704649a127b434ce0e92c374b197b840011aed8601c1a1cc4eb11968c3b880e3a0521912fdc3af21158c393a0fe1c666118840694f1a52864f413dbc68001a8fc4bfc190243ca10f268408f0f66039c30f9303d640ff083de40fbcc3d9a106ec3de70f8543f1d107383ef210b4440850f200413911484495610fac44990ff7c45af10ab844f90c8f03c4a0d59c3cd2104c4462b0b750475810a4842ad0ae8036900de4448870bed44602112cc3cfc0b49c36560bacc37a70c74038e61015439f3109643234106d0331111478419c108403e7410198441a0f6ec3f640d6d8377b14ed042e515c6855df0c14c311010218569014fb042961164440231687039f515c685056109e84205159183ddb0cce0355d0bedc55ba11ac436ee0cd8c32fc1556c45650e8f03fb9166b4593e0b738592516be457f90d280382a10e9457db0da64315114fa454af12da83931171304423155e059a715a585aab16640454015de459871589444ea113a8588f15c74327716b484620100785e2a1663842e10d04844c00fd245a9a1628c42870cfdc5cba1650459e4164fc42b60b76c35950c6405a100e4105e7614bd85a12122ac598b0d3402fbf12a6448620d1803f5e0d0343d0a1633055dc173145cd015c904905160ac5fa21135056850d528328d0d24433780c3dc34610d5e033df0d3fc35230d86835b60d4e437780d924364b0df08399d0e1f0311b0d1d43dcc0f0343b800f09c369b0e93039d80f3342b6d0d0d02cd70cd0437a00f15827960fcd036e60e10823af0ad4c2f050fe9c29e00f570378b0cc9422a00bb8c29110bd9c29880c38038240b57036640a8c836a50b0283c670e28039a10d9e439540eadc31290cbbc2d7c0beb846cf0e7bc4baa1236029c10a774378411ea045280cdc83aa20d8284d9f0cfa84c6c116b038050e4dc498e0d1e82efd0ad14257512a443bb40bd282c7f0ac98471e0e35c2ee60cfa84bd112ff825a812ce44f23125b82be00c08c383a12b042e3e0a04446cb1221c45110c5bc51ab0e560486812f0846b413a484bae0ecc84c0d131b04a630f3d83d7812e444bab0bae04eab0eb903627149984bbb0e06c2b3a0e714381d137e04bb30e4842bee145584c4e138f04d830df3026470bef428c3131402f75144fc48f21320c3f4e13a482dfd09dc040140f4342a700d7982d0b0cf9c4adb11a104f25147e04bc70f5a84cfc146403b41127902ae80a5dc2b7509e8426aa0a9f02ab30b404296b0a6902caf0ba642d820a9c82a6f0bc64305d0b1b82f500a1c82b370c6c4356a0c09431930bd7c30f70bf5c32f4088c82ba3098d42c380b1c432b9089d034320b54c2e6b06e58250c09df8354d0876c32540c5e028f806aec26fb080f0294108ed029460bbc8254a0bdcc24530c03426f50ce782fa50b9a02b2d0c2e0314b0a4d02b7e09ac8278f0eafc31350fa9c3d3508b1c240e0b46c3acc0e4dc2c6f0c5d42f4c0fa382d0a105783b770c1d8310f0fffc299009d24281c0864c3fcb0d1902b0a097d0239d0e5482fb00a3842bc40f2603d8d07cdc4109109dc3c90094e428160c9a43b9009cc421e80eabc3bdd0e95c2afd1194c32320f3e03dcc0ede4430c0ffa834190f62c3f6f0f78c33980d0c03cdb0fc3425c81057c33930b0bc45860f6902ff5095ec31a70b9e843020eb882f2209118441d10bcc3ef40ff742db0086ec29700899c3f410a64443990f1e03ffc0dba0415e09eec1f340e97c33340947030a50974830060f2543cbe115b440af0fb1034f41069842f00c2dc3b2808b5c22510911822ee07c00243d08fb81f510894420ca08f002583095b022eb0945c25c709938273909b24214a0921827080a60428c709e98266709f6425570a8041c190909c1ead089a4244b0a23c18620b7f82540092c41388062241fc80b00818110ab4c227907aa01450084bc1b14087081b8408d6824510796825c007ea426ee07ab429130910c265f089a828f7095141fb308d081e1a08dc02eb8093c033270c4f41968068f423910bcd42c6e081f827350921c34cb09b78339a0b78c29db09370337808bc820d2077b818030c9f4265a08a281bf706fd82e00094841ad7092f433d80cda41b230d47435970c5501b04080ec24c80ccbc210c065802df40c2bc2cb60977c3827094c030de0ce782fa50d670350f0a7a82fc50c54c313409a50265c0ccec3084081cc34bb093c422b40eb2833e80a2f81e090987422d80d6a82f3a08d8c1a280d49836150bca832f8088ac1d21084f016bb0c12420270e14c2e5c0d92829690d02022a1062c02b7e09b581c0e0911c1dd608e4c31ee0c34839050d8cc311c0a3b031880de9026ac0b870172005a6418b705634148f05db4157f06b1016d505b7417e0062001ad1061a018790675018cd0645419ed06274177d069f420c5072d01d400733c1d2906ca81e2704fe81b4c0601c19da062541d80055041d5506e981a8b0346c1538053241e8e04cfc1c76072ec167c03c901864052881ae4060e01af3067ec141007c9016aa06e90188207f101d34072281a27078d81eac05e9c1733063581ab3086e81f22098f4256105354148a06f2c2232080bc194b07be41c27099941e1e0984021bb075a41c7c090b015d805fc419dc0487c2575084141b1b062401671086d01eb5061c4166609624252f0520027630980c24cf05b441a0007a8425f3062e4136008570244f08dec19920aab81c7e091d826e408d9c26b9096741f4a08a742447092581f050749c262808eb8182a09f641eda062b82b3e09fb019b1060c01c9d06760278a090501bb205d3c295809fb425000a4081a1b0618418cc051f82435064282bf308a28273308e5425a90652c123e09430208705b0c1ced06060204e08df421390a0502a59097d0210d095e82ba4078602424044f0120104f00116f0430011dd048b414a2049e411fb04d3414e205d1c13110541c1597053f414cb05af015820510c171d06e48178605dd8185d05c2c164f066e80e6e061e8140f04e6012d505da410840672c163b052e80b3b03bc4108d061e80f43057dc16d70407c0c5e046b80f2405b38125f05744159903f48196e04cb015ac04aa0193205ae016ee05184193c06178125f04cb813c805ac81806067601bbe06f7810d103d881560066701705052d81949053e41cc6060501d68065241a77058941ad60470c113f053e80e7606ed81b8705f4411410486c1b67068081276044b81c2706d340fc907f3c1e93076d813d40507018c1077b41495037ac19c2075cc1d05054e0212c061a81c9d076e81d50078ec1c1b0611c1b8d074ec1d600646c16e807bb41c22044582009066b815d907e201fc40598c14f404f5014d8073cc1b60057581033082e020490760c22a804f08127c04c48112706f2414e608e7c1a7c07cec1fdb07444154603d481d5806924140b057cc12f6061481a6e06b3c21c8087741d7c071881d3d08e78192b077ac0f3702f340fed03c300e26039d4101003e7c0feb036a0113f04304131a043c0126d0448c12230466c12af046100f6504818152a050b013b004e8411ef04e5415fa03600133e03dac102703e401397031e817040445c1104019300ccf031841498033ac13f3045740d19026f811450386c105d0401c14770448c0c9004e9c1114047a00eb405f50136304cb0105d058f415ee03b040ec204510144005128163c0607817c40365c0cab04a60148a0515c0ff405658124e064601614062801507055e8130a05d9010580434c116602d3817ea0501811da037e40ff8059ec12ea039680bfa0597418050366c190a0689c17890402011de050801a9803d680c3b05714161306644122a06b40147405f04184405cb816c60615c13df06000173506550170f053e81a1d05ff810a706eb811cd04b901b29061000fdd04000108d0483016e505c5c1360034cc1c8806b7c18c506fb00f72042700fce03b3c1745045f01f3e04d401a3b0719c18b804aa80cef061a0165203db411fc038ec15350593014bb06e281d74065501761065341fb405c4418fc037240b1d0399c0ccc030c80dcb038c00f7b0357c0d2e03d740f7b043680e5c03cc4106d03b740efb03e5c10280391410ae05198104e0453012cb0459411d9053b80c4804b140ecb03be40e2604e3c0c4204da0109103930060d031640b0e04cc00a6303f1c10cd032cc094c040c00bce03d100e1104c7410b502fc012f703dd011020381815d40468c123e03bec13ad054d80e79038c010ac0501011e405250153e052e80cf502f581190041e011e703e5013140407815940548015100481c143c04540145c03ac00db4043040a860532013be044600b7f03d0c129f046480e1602ba81263051b40cff057a81736054940e5804524142005c500d8002bbc129904cf4179904418184804e4014970558815b405428149b047a4141f0503c16e80577c13fa0566413da0355818ae045b4117e05c54166e03ab40f2804144106004f1c14eb043400cdb062d016fb05ab41a5003ce8106803c380d2f052400f3c0713412540577c1ae7051c010540329c17fc052480ef1041440de10517814fe0458c18aa0620816a0059841567071a0160d05b080c0302ac40ade022dc0b4a0314409ab039b00a9f032d80c50038600fd902a880b7a036ac0c62032940ef0036b00cb703db01306034c00fd9044880e2f0415c13610278011fa0394c0dc8034100ebe02ce810440389c0dbf014740a850299011950295c0c8503c740ba4020740b68026240f1a03474114103fdc095e0497c0ee4038900bf4050900f57041600cfc03c34118a02c180ade03a600ff803cf010d40492812f602f380a5503d880eec03c0c0e84046300d4904d70138e050200fe504c7c0f9a043b00a24028c80e1b024d8132404aa01103029bc0e650443c0f3d0337809d403f6c123102cac144004f581357036500ece049a41352030cc0a2f03cd410dd049c4102805b38110c04874126c0501813220476c1082044bc11d30546010a3046a01437048a00c2f053f00fe50371813f1051900c75034980c8c03d4811b7047040e4102d3c154404e8c156505bb80c85036b00b96030ac127e0370018a10454012eb0565c116a03ef80a3f05b2c11b8039240df303328122704f000ee305560156e051e815a1050541a0405204152e0213808e50243806f0022b809b2020cc0c8c028400a22025700a2d02f4409bd024540cce0297009db02e600a53026bc0c0c036480a4a031780d45033840cbc03a74086903b280dd002e300b040345807900376c0d0302694051d0280009d003b0409b80300c0c6302710079502be80749031000c42040f80ce501c600d0d035c00d93029fc1035036e40b6202c180e3503c880a390275c0d3003d740c7003bf00f7403fb80af0028540bb6035f00ce9029740cd402c5c11ee04918116e0364c0f3a031080eea026bc083a0372c06e304120107703bec09f1034c41007036640c6d01df80e5703db40ac504ce011bc0475c0d49036d00ffe044500ae3024600dab03c5c11a10375c13ec03e9c0fcb04288113a044a80e8103348102d03a04124a03b4c0e7604bcc0f2e02b3c111602f800b500476c12260279c0be802fb80cdb03b741055034340aa704dd81151049d4147e02c980cb302a600aa2043080c70056fc0f3e0464c142f042280da80262413ea041040c120338c0a9a0466c11660344c124804dd81210044c811b105980101804810065a01f34084c0198007ae01c48072b02f5809160202808bc01fe409910219c075902ea0093001e9c0a98022cc07ff027300c3a026a80a9e031a40b3302bb00c5d01f100e3e030800916024700c3e0167c0ab702c2408b5011a408f801e400d11024c809ed02ec4084e017e408dc01af40994029840eb10291405d403194093802ba4087c037940d8302488094c031dc0dd602544096102dc80b0a028500e00032b80b7402a40085902a180b48029f409c5029a8096103ae00f82037380c34036380a4c034a808c101d180bff016800da203d440bad024d40c6f030f00c5902e7c05a202d9c0c9501d200e2a03cf00d70031400d2a03cb00f1c0258c082702dd00ddb042440bc1041e80eed032d40e0803c600cc00315409e80397c0cc903bcc0d87031280fc602f90094b03d080ae002ae8105a040c008b302dd00b0402eec0c370379c0ca70274810f003c6c0f170443009a2020b00788026a00d5802e041345034f40ef704b3c0cf4028fc07d504a900f17027c80abb027700f3703c200afd03ec810fc03d6c104203bbc11f503b1010500143005ea01ec0060801bc4051701c1c097e01c3806f601b0807900219406d701c6c0b4f01ddc0739023f407e101a5c07da02e600733025e00b1c02bac09f602b680758034980bcc01cc005fb02a900563029140ad201cec03b5023e0077002d0c09320235409e101a7805b10231006a5024900a6103884096a0139c0be1024e00aaa0210009dd0350005cd02370097f02f780801024cc0b7202c18091a0311c0b70027c80a6001f24072f02b280a370248c08f001f100cf203c880bc402a900cec024200b3601904074602ffc057c031600cc902dd40935030fc0a6202e700b9f013940b0503094072402cc00e1c02be80ad0034a80bc4037c008d70209c0aac02e7c0f1702c840ea203adc0baf034300d6802b380c01023680d870279c0d670313009a4039600ac2023ac0e8e029700a4e038080de40195409c40279c09c6027040d1f029d809d2041800e1f038540eb001ff0081001d9009a8032300a61048040c110349c10980318009c701e940fc403b6809e60292c09c403cdc0e48026a40df2040e00e1b03e080de10415c0beb0391804b80141807000146006290106c063f02120046e017f005c001a38079d0161c05db0257c061501884083501b9405e301dd80b420180408ac025f808eb025080a12015800c4e027e406da012ac09f80157008dd02308069f00c9408c2016b80a5f023a40605025cc060401394086401854083e01f340ca602180049f02ebc08f9022c80687025640b6801494089c01c3c0a9a017e4072b028b80af1024680b6f02dc009f20243007bd01bac0a9a0284c09010213807a4033c80d6d02f100a6602d18087202bb0052101bb00acb0150c0b4802c1c08db01d300c09029600af402b7c041902b6c0c07018c40aea037080adc02a140c0a02bc80daa01d3c07dc029c80b07037dc09e0036980c6f029ac0cbe02be00a7402f2c083c0358c09430332c0b98024000e2602788086d038e80a0e025980dc00331005f502050088f0258809350327409f6025f40e9c0347c0d55037f806dc01ed8065a01d340b4c027b011d7026040c7903e700c5202504073d036780d3a027400a27025480e23030680927034900f72034ac0f58033840f3702f1c0d46012e0050601c000518018a4041b018fc0848011b805fc01700068e01e7405870176c095f018540621020d406e50178c077602d080601022b0097e023ac09420284805600313809f901b6804ab027e0055c0237408c201a7c03250230805ae0297c08e90181409730181004e5021900615020f807cd0329808600127c0baf023e408b201a1c095902da0052502270070f02a6805f901cac0a2e02bc407f402dbc09f6023d8090c01ef406eb0257c087e02404084e01e900ba2035b40af2025a80b46021c8099c0148406ec02b2c0543027000b070236c074c0302408de02bd00adf01064097302c980631027700ca2024b00a85030280af2030c0074f01f70094c0251c0df7027800cb6031bc092702c3809e0024c00abd020f00c13021c40b4b02e6009000310008bc021b40d4a028380966033b80b74017d408140223c09620227c0a9d027d8097d032900bdf02e700cba01b7007b601968074d0259809ec0415c088c02a040f9c02b48094101cf40d9e034e809d00289c09520388c0ab201e7c0b2c034c80c0b03d600b28037f00bc70315803ec0139806160114804d900a3c05f101ca003d80167005480183806dd01304044d0214c04dd013dc06c5019b405bf01b580a760136406bc02578077b01f0808e200ee00bee02418065a00e6c0884014a806d701e8805b700b74072a0150807d7014e0050f0208c05040133405ca0173407d201cc8096e02180048b0294c088001ee8053a0208409c40108407b2018940912014c406830228808ba01a9009670247806f20207805d1018dc086101f6008b90203805f602a380ae6022c807fe02c1807b202508047f0161008bb0133808d60261c089f019280b0d022d00a36026f00401023240a84013d8092c02ad007f6023a00ae40250809b201cdc0476020f007f102dbc093802ed00bbb0205c0a58024b008d2026ec083c02afc07ef026440a5c020700b5c01c2805e502d6008fa021000acc0265005d9019f808470240807d30252407c8021980b06029840b4a0312805e4018f0052801b50088a01cf80f07020200907037800908022e806f5032b80bd2026e00757022900b6b02408066d02b980af202dbc0d78022b80d5a02bec0be000fa004e601858043201284028f01544072800eb8058401408056601ad4048b00fb40733012cc041701ab4062d016fc068e027d8045b01a700886017ec076202368036402f9808e2018d8039301dd80506016dc07a2016dc02350182804d201d5c053001424080f012f0046d012c805cd01ee806a2023d808180122c099301fc0075a01308080302410041501ec806130237005130170c07a601b0806240231408de01bc8081a01724060d01fd407d801ee407a2016b8098e0291807f201f380a8e01c88093201184054c01f8c046202158095f021bc057202b14088402758080c010040785026b004be023b00aa201fd808d802680090602588065f011d807cc01f640a61021e00b54029ec07e10288808dc02308080b020f00a6501cbc08f10238807e602cf0060a015d40ada023e80840028f0097001764067201d2c08fc01f4c08d901d700626028d00a0d027e80c4a0162805940120005b4020c007260399408080235c0bfa0242008ba019940c5e02848090401cfc08140280c08d2019b40ad402b580a8f034e0072e02ea80ae902ec003c400ee8059801050034b009ec054b016a0032e01110038200fd8051b010ac03db0195c042700f8404cf013dc04cf0150006a800dcc04f201b28053b019e006b800b5007f501fd8054e00dcc070601150058d01ba80399006d005d20120406e1012e004c901c4c0410010e00485011a006130175806c8016c003d701b2406bc01af804640183c074800fe4075c017cc0888012cc054301bbc06aa014a0078101ee0063801f600536012b407eb01e70057301a980556022a8088a01c80059a0228805c2019880461010f807b100f00074801c1c05e40138808c40202008d201cd0038901b9408da012a8088c02868077601e8008ad01cc806da01648040c01780065902564066c028d0091301cc409c202178080e01e740718028b406b101c04081601c680aa4014c804be02808073801e1808ec021c004710176406b30191007a901d64071c015d80940020b40848028c0053a015c004380158007a2018780db501bc0085702da807e801bb8063c0296808fe01d4006cb01a3009f402020066d029700976023ec0a9201a300a1e023140a3600cb8037e01660040c00d2c016d014cc050000cb8041a00d7803d80144c042b00e8c055700eec0399012fc04cd012ec053401860032b0124006c4012ec05fa01ad002a401d94076601100035501a18038c0159406ea00e2c01b4014a8046101a6c048801324071300f68031801214042c0172c05d601b20059e00e1c06810131005fe0110005e501ca0032701d7005f301da004730140c06cb01a18052801b840798017e007d801388049b01eac06dc015cc052c01558089a0222806f001668086c01480062a01184043201d74039801ae0060b0143004ca01e1007fa0222806fc00d84066501f6804960221809ae01d9007100226406de01a1803e200f7005c40190409390165009da0224c05e102048085e02010079d014c8095501a0406ef01cd806e402a8804e2011a80a0201b300786021f00870011c40579019cc062601e440747017f0049601d0007d3020a009d6014e8056c00cf0055801c4805ce031c406f0020cc0b0a01da80466016b0090a022f8063801a9c05ec023e008080198409a802500087d029b8067c024f808bf028d8032e00df8059801030034b005b4053301400032e01068035e00f600513010ac03a30155c03bb00e6404bf0133404bb014d0061800cac049001b1004bb017e806b400a90076501d98044000d54068600e30056501ba8038b006d0052a01184069b0122004c901c4c03da00c600485010b005cb0175806c801678038701a0404c4017f8044001794072800c9c075c017cc0768011cc050301b2c068600fa006e101660047801f6004e20126c06d9016300573014b0055601968088a014c0035a021b00520011e80461010c8075d00e6004f80182c050c01328078401bb0088a01bf00361013ac06b401258070c02098057e01c40089901b78051e00f8803dc00f30056f024e4059401f880893014b4071d01db806c001a84053201ff80546016d0073601b9008f200f28046a0212406cc01e1805f401d280471015e406730189805fc0183005fc01258066e01b78071001fc0053a015b0033c015600616017380b4b0150006b902c2806980119805ac0242808be018e006a7017b008f801b100565020b8082801b100a6e013d007d6022fc092800cb8037e01660040c00d2c016d014cc050000cb8041a00d7803d80144c042b00e8c055700eec0399012fc04cd012ec053401860032b0124006c4012ec05fa01ad002a401d94076601100035501a18038c0159406ea00e2c01b4014a8046101a6c048801324071300f68031801214042c0172c05d601b20059e00e1c06810131005fe0110005e501ca0032701d7005f301da004730140c06cb01a1803e801b840598011e007d801388049b01b64058c015cc052c01558065a02228053000d68086c01480047a01184043201d740398013e0060b0143004ca01e1006ec0222806fc00d8404eb01ad0049601c300826015f807100226406de0147803e200f7003cc015bc09390165007e20224c052d01c74076e01b0006a1014c807fe0151805b401cd806e4023c803ca011a8084901b300786017d0074a011c40579019cc0626017f0060c017f00496019b806de01c4007f0014e8056c00cf005580185805ce02d2c054001ae40b0a01a600466016b0090a022f8063801a9c05ec023e006c401594082e020a006c4029b804f401f5808bf024a002ee00df8053800fc0025b00514051300fa002a200dc8021e00d2003c300d2c038f0155c02f300e04030f00fd404bb00ed005c40070c0370017b004bb012d8059400a18075001378036800c94061a00a40054101ba802d7005f8046601088059f011e004210154c03320091804070109804f3016e806800149803870191402de017f8044000fb406d800b7c0714013dc066c0107c050301a54050c00e50062d014a0043201eb803bc00ccc0649014b00513012d004de017e00852012c8033c01eb0046001140039d010a4062200b9004c2012ec046a012d804fc019280842019c003610126c064400dc0068e01998052401c1008480139804ee00e44039600ea004af02064041a01c400813014b405dd01bc006300188404a2017f803cc01190065e01290088600e80046301b24068401c6805be018a80471014e8065f011d804ee01830054800ed805ae01b7806d401cf004fe01268033c014e00616016f0090b014d805d902718069800d60047101e08085e0146004ee01018070001a3004c501ab80828017200a0201358077c018dc077800bb802be0145003de0096c01450143403e800900033200758028800f0c033d00d94053900b2c036300c3c02d500cec03b401590018b00b40042c01094045601650016e01ce004d600d4003250172802800142c05dc00adc015e0107803e6012fc047800f6c04d300ae8021600b9c03360134c03c20196003e600c9c064500a3805a400da003cd018d802df01aa00479018d8040b010c4045501370037c0186c052801038076600ef002d30189405200134c03dc0137805ec02028048200bf0056c01060035000dcc0429015b802c400df803bb010a8046e013e0064a01e68059800904048301910031001a3806060149006a401ee004a6010b8033100e5803a80117c07ef00e28068001a6405270147405ca018c005f100fe805ce00f3004340196004a40221803a000f0c063901810071a014f8059a011c404920197c043600fb8060c0150003b6015e006ae01790070c01308048200bd003d00182004fc0242c0494016a409a8019e0032800f8406c2020a00510013b803f2016f006540115406ae01fa005580278803fe01d0005b7015e002b60072403ac00a8c013500450037800eec01d7006a801b3005c002c700b1401fd00fd402ad00a08023d005f802230099004290057801aa00b7002ab00b38041a005b8073801358032600b98054c00a0003fd010b001c200578041e00f980306011e0035401274028a0085802e700cd804d300f0806580089801ec0132c028e00ef8036800e7404bc00af004f8010b805af00de003230115404dc00a700579011a0036e01d9803bc00a6c04d501000031a00e98046001330080a00e0802ac00dd003fa00c280319010a4056e00b1002f200df0042a011b804f8017c0060501660019200b4c04c400c4006220145804a601a9007b80117803d400cc4039600dd8038d01cc8038a018b004e000f9c03fd0148805a00140403d6011f8037800f4805800119007e400c0003c3012e4040c014880502012a8039f0124805cf00fb8038e0139804b000ed80460016c8053001ab0041a0120802f400f400488013f0075b00fb0049b022d4052800ca003e1019c406300144004ee00fc805bc0141003bf01680066e013a007ab00d2806680163c050c00ac0016900db00223002f400de00d6003910060c01aa006cc0170009fc021d007f403550087402420089400fe0068c01bc00f840116005a802dc0072c020e00d08015201c50032600c9802d401458026800e74030c00708015e00b3803960081803c400960045700a180216009bc032600d4c03c2015700226007b004c300a38039e00d80036100ff0029e010e002de01464037200b0c043100dd0028c0129c03d800bf806c600a70024b01084038800c08039e010a8047c01b18035200930037400fb802ea00c64041101158029400988031a010a804560135005900181403d8005c802d300f5002e801648050400f98069001df003e000cd0033100af8029600d6c062400e2805ec00f0003e700fec05220168004c500f18047800de003d201588046401ed0021000e8c04af00f9003e200f88046400d7c0492014fc03da00e3804b00103803b600f8805a0011c0063c01020040a00b7003a00107004c001d34036c01104085b01338032800f440663012c004c800cf803b6010d0048600ed40570017c004d801dcc01fa015a005670143002b0005a4036c0088c00bd00378035800e440183006a801b3005c0027f0087401fd00d54021d009080225003f801a3006f003e100458016a00b7001cb00838034200548071400c98032600b500516009a0039d00c3001c20057802ce00e58020600f1002580115c028600858026f00c98035300f08055c0089801ec0130c028e00e78036000d8403fc00a78043800b78051900dc802c3010c4037400a3004a700f6002fe01b18029c0092c042100e20030200e78042a011f006c600d48024c00dd003ee00ba8031901044045600a50026200c68042a0115804d401640060500f60017200b4c03d400ba005920141003e601a40077c00f80033400cc402be00a58035b01890038a017b003c000f9c03fb0148805a00131403c6011e0037800f4805620119007b40084003a3012bc03e400f8803e201190035f01248053f00f68038e012c0040e00ed803e2016800470018f004080102802dc00e80041c01300074d00db004410216c04ce00ca003d10198c04b001320033e00ed804340121803b5015c005f0013600773007e805680159c050c008c0006d00d1002230018c00de00d3001d10060c01800024c016a007a4021d007b402c500274023a0054c00fe003ec019e0099c00b60051802a60057c017e008d0015201230032600b18027401278026800e6402c4005e8015e00b0803060066803a0009600317009980216009bc032600cbc03020148002080066003b5009c8037a00cf0036100ed8025e0109002de01444032a00b0c040100d50027e0117c03c600bf0067e00950024b01084037800980027e00da8047601a880348008e8036200c3802b400c640411010f801f400838025a00b9803f6010800518017fc036c005c802a300e5002e801558048400f98054c0173003a000a48025100af8021800d6c05ec00a38043c00e58030700eec0516012c004a500c98047800de0028e014e8046401c0001d800e8c03af00eb803e200e2004640083c04920147c03da00d78042000e38036200ec804b000fc8056a00fc0038a00b0003a000df003c401a34034e01104084301278026400ec4042301288045000c18032a010d0048600ed405600110004000163401de014380567013a00230001b403440088c006300378034c007440183006000093005a801e90087401ed00b14009d008e80153003f800fb006780267002d8014600a98015f005f8023400548048c00c9802c6009d0049e009a0039900b10017a0057802c200c18019a00e80025800c5c026600858026f00c98032f00c08052000820019800ed4027200de8033c00d8403b600978042400b78051100ca802c301004035400608045f00a8001ac019f802540092c02ca007c00260009f8036a00bf006a2009d800b200d88030e003d0031901044043e007d0013c0096802e600fd8042000c6005ff00db00172006b8026e00ba0039600a3002660153005cc00e8001420094402be004000220017b0028e00c90039600848020200e58037000bb0032600bf8022800678053a0119004c00049003a3009d003ae00f88019000d58020f01248051f00f68023e008a0038e00d8801f2009c002f600ca803f000e2802c000e8002aa00f1004560067803600210c02ee0099003b10108c04a201140030600ca8043400d80022000f9802d800ce0058d0052004360159c03f800710006d00c3001e30015400de00bb001b30058c0138001a401460068c013d007b402c50025c021a0035400ec003bc013c008fc00800047002160057c014800828014e01170012e005d8025000c78014800c6402c4005d0012e008c802a6005f00370007e00245006f8020a008dc031e0077c02c2012d002080065003b500668037a00c90025300e7801ce0103001be00f44026a00b0c03d100ba001520107c023000670066600860021500328017000890027e00da802ac0199801e6002c802f60084800dc009e403f10106801f4001f00200009d803f6008a002a8013fc036c0058801ae005b802ac00d7801ba00998053c014f0029200478019100af800f4006d0042c00858031a00bb802120076002f600c70016c00b4801d8007380158011e802ea0129000c400e4c01f600e68039a0058001a60081c044a0147c0338008b0020400e38028a00608027000bd8032400fc0037e00ae0034000aa8038400b70019e00a20060300b88024c00e34038d0116802a000948025200ce002e000880036800aa0031a014f40148010d8038100de8018c0016401bc006ec0019002d802a40054c0163002b00069002780143004f401b5008140097007a8008d0022000d3003a0016700200007c004d800e7002f0019e00538022500458016200820025e0048002d90087000fc004a001de007a400c8009d001f80071401a20077401dd0078c01a00091002bc00510017000a54017000a880264007cc025e00678024c006f802b1007c802330086002b200188029f002c0007c00f7801fd00764007000380017000968032e003f003de0025800b2007e801fa003700279009700342006f0007c006c0022500d50020d007a0034f00c00014a0043000f000a20025e0059801c600fe0030500888011e006240264003d001aa00cf001e000a680226004580168007d8023c0040002b20064801a600420032a00a58038400310028500650029e00a0801600066001e700ad403ff00b3001f400748033a00908016400880017600990034800d38024000b50015a00ab0025e0053802760114c029c008a0034e00bf403420096002400090002b1007c0021400bf0024e00aa803f900520023600ce40332006300059006f001bb0006400b600a9001530058c00ac001a4009e0050c013d006d402050025c01ea0023400880034c00e80059c0080001f001360039c00bc00678014e00894011600588020800978012000b64021c003f001280077801e9003200274007e001c50068801dd0077401e300680024400af00144005c00295005c002a20099001f300978019e0093001be00ac401f2008cc021800ac8006200a7c00b0001f003de007f401d9001c000e0005c0025a00cb800fc00f780096002c801fa007e800dc009e4025c00d0801bc001f001b00089403540083401e800d3c030000528010c003c002880097801660071803f800c1402220047801890099000f4006a8033c00780029a008980116005a001f6008f0010000ac8019200698010800ca8029600e1000c400a14019400a7802820058001980079c02b500ffc02cc007d001d200ce80242005900220005d8026400d20034e0090002d40056802ac00978014e009d8045300a70022800d3802fd00d08025800900024000ac401f00085002fc0093802aa00fe40148008d8033900cc800fc000a0009600190000000170011c003000028001f00000001d001200017000c00044000100031000600018000b0003000128000200044004600038001f001800053802250045800ba0067000e40048001200041000b4004a001de007a40098009d0009000570012a0077401dd0078c01a00091002bc004800138009a00170007400264004d800d6003f0017a002c000f80039000f80086002b2000480164001f8003600f7801fd00548000c0015001280066801360028803de00168001c00710016a0002800e4009700342006f0002800420022500d50020d00308019600c00012000250005000a20018c00138007600fe0030500690002e00624026400100005a0051001e000678010e001b800a00065001400013001da0014800560015001b0006f8020a002200285002900268004c80052002a001a800ad401c8008a80104002e801d20090800a0002600106003a8019800d38024000b5000e200ab000f60034000f60087000dc008a0034e0090001820096002400090002b10044000f4004f000fe0062803a8003a001e60091801b2001f00028000f0006400000005c002300078000a0005c000000014000000054001e000140004000a0000000060001c00000001a00008001100038000e0007c00000011e0038400f6002e8009c001e00114002d0005c002d001200047801110026001540020000b4003a801dd0077401bb0054001a4006900080002e000a8005700080005a000fe002b000bc002a000ac0033800e4002900150007c800000040800000000001e600674014a000300000003a0011a004d800000079800000007000a400528000a003600214007c80180000a000f0006540214006b40032003d00180004000024000600258000f0001e0011801b800674012c000b80171009600040001680136006f0001e004200050000c00050001400030005e80042001580054005a80196001680070009b40054004a0011400148008800520026d0067801e20021000ba006a801e200280009800220007a0054002be00870028400270021c0019800d0002d8019e00370021c00af801680059001ec008a0022800a0401020039000dc003f8008a005a000b800300022e002c80028000000000000000000000500000000000000001000000000000000000900000000000010000000000000600040000000018000200008000800020000a00000002800090003000006000f000000030000000010000480036000a00030000380024000480009000120012000480019000a80015000540018000800012000b4001800090000380020001400060001b00006001500080002a00078000000012000000000001b000e0000a8000c00000007800078001e00000006c00000001000200002a0000000900023000780048000000012000d80023000f0000000040003c000c0000900018002a000000000000000036000e0001b000200048000a8000c000000007800fc00000006000000000c000000000000c00036000600010000c0002a0011800000010000b40009000a8003000040000700100002d0003600188003000018005a0050000000000800100008000a800360012000310003c004800030000c00038000d8000a0051000d80024000a00060001500054000c800048005400028000e0018000d8002000030001f80050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def cum_T2a (i : ℕ) : ℕ := spread 18 8 (Nat.mod (Nat.shiftRight packed_T2a (Nat.mul 3222 i)) (Nat.pow 2 3222))
noncomputable def tier_T2a : KnotTier := ⟨3,67,179,xs_T2a,knot_T2a,ceilKnot_T2a,cum_T2a,cap3WithInv inv1000 inv125⟩
theorem inv1000_ok : ∀ v < 1000, v % 2 = 1 → v % 5 ≠ 0 → (v * inv1000 v) % 1000 = 1 := by decide +kernel
theorem inv125_ok : ∀ v < 125, v % 5 ≠ 0 → (v * inv125 v) % 125 = 1 := by decide +kernel
def cum_T1_chk : PLift (checkCum2 inv1000 inv125 xs_T1 knot_T1 cum_T1 70 = true) := ⟨by decide +kernel⟩
theorem cum_T1_ok : checkCum2 inv1000 inv125 xs_T1 knot_T1 cum_T1 70 = true := cum_T1_chk.down
def knot_T1_chk : PLift (0 < 70 ∧ xs_T1.length = 60 ∧ knot_T1 0 = 0 ∧ knot_T1 1 = 1 ∧ knot_T1 70 = 100 ∧ (∀ i < 70, knot_T1 i < knot_T1 (i + 1)) ∧ (∀ i < 70, 0 < i → knot_T1 (i + 1) ≤ 2 * knot_T1 i) ∧ (∀ r < 100, ceilKnot_T1 r ≤ 70 ∧ r ≤ knot_T1 (ceilKnot_T1 r) ∧ (0 < r → knot_T1 (ceilKnot_T1 r) ≤ 2 * r))) := ⟨by decide +kernel⟩
theorem knot_T1_ok : 0 < 70 ∧ xs_T1.length = 60 ∧ knot_T1 0 = 0 ∧ knot_T1 1 = 1 ∧ knot_T1 70 = 100 ∧ (∀ i < 70, knot_T1 i < knot_T1 (i + 1)) ∧ (∀ i < 70, 0 < i → knot_T1 (i + 1) ≤ 2 * knot_T1 i) ∧ (∀ r < 100, ceilKnot_T1 r ≤ 70 ∧ r ≤ knot_T1 (ceilKnot_T1 r) ∧ (0 < r → knot_T1 (ceilKnot_T1 r) ≤ 2 * r)) := knot_T1_chk.down
theorem valid_T1 : ValidTier tier_T1 := by
  obtain ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc⟩ := knot_T1_ok
  refine ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,fun u _ j _ => cap2WithInv_le inv1000 inv125 u _,fun u hu y hy j _ hxy => cap2WithInv_sound inv1000 inv125 inv1000_ok inv125_ok hu hy hxy,?_⟩
  simpa only [tier_T1,hL] using checkCum2_sound inv1000 inv125 xs_T1 knot_T1 cum_T1 70 hk0 (fun i hi => (hks i hi).le) cum_T1_ok
theorem bnds_T1 : Bnds tier_T1 := by unfold Bnds; decide +kernel
def cum_T2b_chk : PLift (checkCum3 inv1000 inv125 xs_T2b knot_T2b cum_T2b 25 = true) := ⟨by decide +kernel⟩
theorem cum_T2b_ok : checkCum3 inv1000 inv125 xs_T2b knot_T2b cum_T2b 25 = true := cum_T2b_chk.down
def knot_T2b_chk : PLift (0 < 25 ∧ xs_T2b.length = 141 ∧ knot_T2b 0 = 0 ∧ knot_T2b 1 = 1 ∧ knot_T2b 25 = 1000 ∧ (∀ i < 25, knot_T2b i < knot_T2b (i + 1)) ∧ (∀ i < 25, 0 < i → knot_T2b (i + 1) ≤ 2 * knot_T2b i) ∧ (∀ r < 1000, ceilKnot_T2b r ≤ 25 ∧ r ≤ knot_T2b (ceilKnot_T2b r) ∧ (0 < r → knot_T2b (ceilKnot_T2b r) ≤ 2 * r)) ∧ (∀ j < 141, (xs_T2b.getD j 0) % 2 = 0 ∧ (xs_T2b.getD j 0) % 5 ≠ 0)) := ⟨by decide +kernel⟩
theorem knot_T2b_ok : 0 < 25 ∧ xs_T2b.length = 141 ∧ knot_T2b 0 = 0 ∧ knot_T2b 1 = 1 ∧ knot_T2b 25 = 1000 ∧ (∀ i < 25, knot_T2b i < knot_T2b (i + 1)) ∧ (∀ i < 25, 0 < i → knot_T2b (i + 1) ≤ 2 * knot_T2b i) ∧ (∀ r < 1000, ceilKnot_T2b r ≤ 25 ∧ r ≤ knot_T2b (ceilKnot_T2b r) ∧ (0 < r → knot_T2b (ceilKnot_T2b r) ≤ 2 * r)) ∧ (∀ j < 141, (xs_T2b.getD j 0) % 2 = 0 ∧ (xs_T2b.getD j 0) % 5 ≠ 0) := knot_T2b_chk.down
theorem valid_T2b : ValidTier tier_T2b := by
  obtain ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,hxs⟩ := knot_T2b_ok
  refine ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,fun u _ j _ => cap3WithInv_le inv1000 inv125 u _,fun u hu y hy j hj hxy => cap3WithInv_sound inv1000 inv125 inv1000_ok inv125_ok hu hy (hxs j hj).1 (hxs j hj).2 hxy,?_⟩
  simpa only [tier_T2b,hL] using checkCum3_sound inv1000 inv125 xs_T2b knot_T2b cum_T2b 25 hk0 (fun i hi => (hks i hi).le) cum_T2b_ok
theorem bnds_T2b : Bnds tier_T2b := by unfold Bnds; decide +kernel
def cum_T2a_chk : PLift (checkCum3 inv1000 inv125 xs_T2a knot_T2a cum_T2a 67 = true) := ⟨by decide +kernel⟩
theorem cum_T2a_ok : checkCum3 inv1000 inv125 xs_T2a knot_T2a cum_T2a 67 = true := cum_T2a_chk.down
def knot_T2a_chk : PLift (0 < 67 ∧ xs_T2a.length = 179 ∧ knot_T2a 0 = 0 ∧ knot_T2a 1 = 1 ∧ knot_T2a 67 = 1000 ∧ (∀ i < 67, knot_T2a i < knot_T2a (i + 1)) ∧ (∀ i < 67, 0 < i → knot_T2a (i + 1) ≤ 2 * knot_T2a i) ∧ (∀ r < 1000, ceilKnot_T2a r ≤ 67 ∧ r ≤ knot_T2a (ceilKnot_T2a r) ∧ (0 < r → knot_T2a (ceilKnot_T2a r) ≤ 2 * r)) ∧ (∀ j < 179, (xs_T2a.getD j 0) % 2 = 0 ∧ (xs_T2a.getD j 0) % 5 ≠ 0)) := ⟨by decide +kernel⟩
theorem knot_T2a_ok : 0 < 67 ∧ xs_T2a.length = 179 ∧ knot_T2a 0 = 0 ∧ knot_T2a 1 = 1 ∧ knot_T2a 67 = 1000 ∧ (∀ i < 67, knot_T2a i < knot_T2a (i + 1)) ∧ (∀ i < 67, 0 < i → knot_T2a (i + 1) ≤ 2 * knot_T2a i) ∧ (∀ r < 1000, ceilKnot_T2a r ≤ 67 ∧ r ≤ knot_T2a (ceilKnot_T2a r) ∧ (0 < r → knot_T2a (ceilKnot_T2a r) ≤ 2 * r)) ∧ (∀ j < 179, (xs_T2a.getD j 0) % 2 = 0 ∧ (xs_T2a.getD j 0) % 5 ≠ 0) := knot_T2a_chk.down
theorem valid_T2a : ValidTier tier_T2a := by
  obtain ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,hxs⟩ := knot_T2a_ok
  refine ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,fun u _ j _ => cap3WithInv_le inv1000 inv125 u _,fun u hu y hy j hj hxy => cap3WithInv_sound inv1000 inv125 inv1000_ok inv125_ok hu hy (hxs j hj).1 (hxs j hj).2 hxy,?_⟩
  simpa only [tier_T2a,hL] using checkCum3_sound inv1000 inv125 xs_T2a knot_T2a cum_T2a 67 hk0 (fun i hi => (hks i hi).le) cum_T2a_ok
theorem bnds_T2a : Bnds tier_T2a := by unfold Bnds; decide +kernel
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
set_option maxRecDepth 100000 in
/-- which tier holds the residues of part D (checked once, before the certificates) -/
def partD_chk : PLift (∀ r < 1000, r ∈ ([576, 596, 688, 696, 768, 776, 788, 796, 798, 888, 896, 898, 968, 976, 978, 984, 988, 992, 996, 998] : List ℕ) ∨ r ∈ ([176, 192, 288, 296, 336, 352, 368, 376, 384, 388, 392, 396, 456, 488, 496, 528, 536, 552, 556, 568, 578, 584, 588, 592, 598, 648, 656, 664, 668, 676, 698, 728, 736, 744, 748, 752, 756, 758, 778, 784, 792, 794, 848, 856, 864, 868, 872, 876, 878, 912, 928, 936, 944, 948, 952, 956, 958, 974, 986, 994] : List ℕ) ∨
    r % 100 ∈ tier_T1.xs ∨ r ∈ tier_T2b.xs ∨ r ∈ tier_T2a.xs) := ⟨by decide +kernel⟩
abbrev N := Tr.leaf
abbrev R := Tr.run
abbrev X := Tr.cut
abbrev F := Tr.exc
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T1_0 : PLift (items tier_T1 13 [(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,4,R 4 0 N),(9000000,4,R 4 0 N),(90000000,4,R 4 0 N),(900000000,4,R 4 0 N),(9000000000,8,R 8 0 N),(20000000000,10,R 9 17076744 (X 10000000000 (R 1 0 N) (R 1 0 N))),(10000000000,10,R 10 33554953 N),(7000000000,9,R 9 2429513 N),(3000000000,8,R 8 598097 N),(5000000000,7,R 7 33288 N),(3000000000,8,R 8 598602 N),(2000000000,9,R 9 3028699 N),(3000000000,6,R 6 5193 N),(3000000000,7,R 7 79058 N),(2000000000,9,R 9 2766620 N),(600000000,7,R 7 70785 N),(400000000,9,R 9 5162260 N),(700000000,7,R 7 42195 N),(300000000,9,R 9 3038062 N),(2000000000,7,R 4 1233 (R 3 10 N)),(2000000000,7,R 7 79058 N),(1000000000,7,R 7 79579 N),(1000000000,8,R 8 370331 N),(1000000000,9,R 9 3033372 N),(700000000,8,R 8 632475 N),(300000000,9,R 9 3033965 N),(800000000,9,R 9 5162772 N),(200000000,9,R 9 3070894 N),(600000000,7,R 5 14619 (X 590000000 (R 2 1 N) (R 2 1 N))),(300000000,10,R 5 23926 (X 290000000 (R 5 675 N) (X 9900000 (R 5 731 N) (R 5 742 N)))),(90000000,9,R 9 5139374 N),(10000000,10,R 10 41123839 N),(2000000000,7,R 5 13523 (X 1100000000 (R 2 2 N) (R 2 2 N))),(1000000000,7,R 7 79059 N),(1000000000,8,R 8 641316 N),(1000000000,7,R 5 14628 (X 990000000 (R 2 2 N) (R 2 2 N))),(1000000000,8,R 5 18669 (X 890000000 (R 3 18 N) (R 3 19 N))),(600000000,7,R 5 14044 (X 580000000 (R 2 2 N) (R 2 2 N))),(400000000,10,R 5 23925 (X 370000000 (R 5 1254 N) (R 5 1254 N))),(700000000,8,R 8 641316 N),(300000000,10,R 3 438 (X 290000000 (R 7 80813 N) (R 7 80822 N))),(600000000,8,R 5 14563 (X 470000000 (R 3 19 N) (X 29000000 (R 3 18 N) (X 4200000 (R 3 19 N) (R 3 19 N))))),(300000000,10,R 3 438 (X 290000000 (R 7 80813 N) (R 7 80823 N))),(90000000,10,R 4 3446 (X 89000000 (R 6 10020 N) (R 6 10094 N))),(9000000,9,R 9 5172151 N),(800000,9,R 9 5167397 N),(200000,12,R 12 2648702975 N),(500000000,8,R 6 116973 (X 390000000 (R 2 2 N) (X 80000000 (R 2 2 N) (R 2 2 N)))),(300000000,10,R 3 438 (X 190000000 (R 7 80310 N) (X 17100000 (R 7 80319 N) (X 91900000 (R 7 80165 N) (R 7 80302 N))))),(90000000,10,R 3 438 (X 89000000 (R 7 80228 N) (R 7 80310 N))),(9000000,10,R 10 24341942 N),(900000,10,R 10 41115062 N),(90000,10,R 10 24337846 N),(9000,9,R 9 5139887 N),(900,10,R 10 41114998 N),(90,10,R 10 41114998 N)] 1000 89899999990 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T1_1 : PLift (items tier_T1 13 [(9,10,R 10 41114998 N),(1,9,R 9 5130012 (F [45,47,51,52,53,57,58,59])),(10000000,7,R 7 78993 N),(70000000,10,R 5 23926 (X 68000000 (R 5 1254 N) (X 1900000 (R 5 1243 N) (X 99000 (R 5 1243 N) (R 5 1254 N))))),(9000000,10,R 4 3446 (X 8900000 (R 6 10020 N) (R 6 5942 N))),(900000,9,R 9 5139895 N),(90000,10,R 10 24337846 N),(9000,10,R 10 24337846 N),(900,10,R 10 41110966 N),(90,9,R 9 5139894 N),(9,9,R 9 5139894 N),(1,8,R 8 641836 (F [47,53,57,58,59])),(8000000,10,R 5 23926 (X 7800000 (R 5 1253 N) (X 190000 (R 5 1243 N) (R 5 1254 N)))),(900000,10,R 10 41119158 N),(90000,9,R 9 5139895 N),(9000,10,R 10 41115062 N),(900,10,R 10 24337846 N),(90,10,R 10 24337846 N),(8,9,R 9 5134693 N),(1,8,R 8 642348 (F [53,59])),(1,8,R 8 641829 (F [47,53,57,58,59])),(800000,10,R 5 19830 (X 790000 (R 5 1254 N) (R 5 742 N))),(90000,10,R 10 41119158 N),(9000,10,R 10 24337846 N),(900,10,R 10 24337846 N),(90,10,R 10 41110966 N),(8,9,R 9 5134685 N),(1,8,R 8 642341 (F [53,59])),(1,9,R 9 5130532 (F [45,47,51,53,57,58,59])),(80000,10,R 5 19830 (X 79000 (R 5 1246 N) (R 5 742 N))),(9000,9,R 9 5139895 N),(900,10,R 10 24337846 N),(90,10,R 10 24337846 N),(9,10,R 10 41110966 N),(1,9,R 9 5125404 (F [45,47,51,52,53,57,58,59]))] 89899999990 89999990000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T1_2 : PLift (items tier_T1 13 [(8000,10,R 5 19830 (X 7900 (R 5 1246 N) (R 5 742 N))),(900,9,R 9 5139895 N),(90,10,R 10 24337846 N),(8,9,R 9 5134693 N),(1,9,R 9 5138717 (F [53,59])),(1,9,R 9 5125404 (F [45,47,51,52,53,57,58,59])),(800,10,R 5 19830 (X 790 (R 5 1246 N) (R 5 742 N))),(90,9,R 9 5139895 N),(9,10,R 10 41115062 N),(1,9,R 9 5130012 (F [45,47,51,52,53,57,58,59])),(80,10,R 5 23926 (X 79 (R 5 1246 N) (R 5 1254 N))),(8,9,R 9 5134701 N),(1,9,R 9 5129500 (F [45,47,51,53,57,58,59])),(1,9,R 9 5134620 (F [45,47,51,53,57,58,59])),(7,9,R 9 5139310 N),(1,9,R 9 5130524 (F [33,40,45,47,51,53,57,58,59])),(1,9,R 9 5171492 (F [45,47,51,53,57,58,59])),(1,9,R 9 5125916 (F [33,39,40,41,45,46,47,51,52,53,57,58,59])),(2000000000,8,R 8 374563 N),(1000000000,7,R 7 47387 N),(1000000000,8,R 8 383269 N),(600000000,7,R 4 1820 (X 580000000 (R 3 11 N) (R 3 10 N))),(400000000,8,R 8 641324 N),(700000000,8,R 8 379172 N),(300000000,10,R 7 1231725 (X 290000000 (R 3 10 N) (R 3 11 N))),(600000000,8,R 8 379171 N),(400000000,10,R 3 438 (X 390000000 (R 7 47534 N) (R 7 47543 N))),(500000000,8,R 8 379180 N),(300000000,10,R 6 220533 (X 290000000 (R 4 90 N) (R 4 92 N))),(80000000,9,R 9 3033965 N),(20000000,10,R 10 24604606 N),(30000000,7,R 7 46299 N),(60000000,10,R 3 438 (X 59000000 (R 7 47021 N) (R 7 48055 N))),(9000000,10,R 10 24604606 N),(900000,10,R 10 24604606 N),(90000,10,R 10 24600510 N),(9000,10,R 10 24600510 N),(900,10,R 10 24600510 N)] 89999990000 97999999900 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T1_3 : PLift (items tier_T1 13 [(90,10,R 10 24600510 N),(8,9,R 9 3070830 N),(1,8,R 8 379692 (F [47,53,57,58,59])),(1,8,R 8 380205 (F [47,53,57,58,59])),(300000000,7,R 7 80084 N),(400000000,10,R 5 23926 (X 380000000 (R 5 1261 N) (R 5 749 N))),(100000000,10,R 3 438 (X 99000000 (R 7 47534 N) (R 7 48055 N))),(20000000,7,R 7 79058 N),(70000000,10,R 3 438 (X 69000000 (R 7 48038 N) (R 7 80831 N))),(9000000,10,R 10 24604542 N),(900000,10,R 10 24600510 N),(90000,10,R 10 24600510 N),(9000,10,R 10 24604094 N),(900,10,R 10 24604094 N),(90,10,R 10 24604094 N),(8,9,R 9 3042157 N),(1,8,R 8 646445 (F [53,59])),(1,9,R 9 5130012 (F [41,45,47,51,52,53,57,58,59])),(80000000,10,R 10 24608767 N),(9000000,10,R 10 24604607 N),(900000,10,R 10 24604542 N),(90000,10,R 10 24600510 N),(9000,10,R 10 24604094 N),(900,10,R 10 24604094 N),(90,10,R 10 24604094 N),(8,9,R 9 3074925 N),(1,9,R 9 5171549 (F [53,59])),(1,9,R 9 5129500 (F [41,45,47,51,52,53,57,58,59])),(8000000,10,R 10 24604542 N)] 97999999900 98998000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T1_4 : PLift (items tier_T1 13 [(900000,10,R 10 24342463 N),(90000,10,R 10 24604542 N),(9000,10,R 10 24604542 N),(900,10,R 10 24600510 N),(90,10,R 10 24604094 N),(8,9,R 9 3074925 N),(1,9,R 9 3037549 (F [53,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(800000,10,R 10 24600510 N),(90000,10,R 10 24604606 N),(9000,10,R 10 24604542 N),(900,10,R 10 24600510 N),(90,10,R 10 24604094 N),(8,9,R 9 3074925 N),(1,9,R 9 3037549 (F [53,59])),(1,9,R 9 3033364 (F [41,45,47,51,52,53,57,58,59])),(80000,10,R 10 24604094 N),(9000,10,R 10 24604606 N),(900,10,R 10 24604542 N),(90,10,R 10 24600510 N),(8,9,R 9 3074925 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 3033364 (F [41,45,47,51,52,53,57,58,59])),(8000,10,R 10 24604094 N),(900,10,R 10 24604606 N),(90,10,R 10 24600510 N),(8,9,R 9 3074925 N),(1,9,R 9 5167469 (F [53,59])),(1,9,R 9 3033372 (F [41,45,47,51,52,53,57,58,59]))] 98998000000 98999999000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T1_5 : PLift (items tier_T1 13 [(800,10,R 10 24604094 N),(90,10,R 10 24604606 N),(8,9,R 9 3074414 N),(1,9,R 9 5138789 (F [53,59])),(1,9,R 9 5130524 (F [41,45,47,51,52,53,57,58,59])),(80,10,R 10 24342462 N),(8,9,R 9 5171630 N),(1,9,R 9 5130532 (F [41,45,47,51,53,57,58,59])),(1,9,R 9 5101925 (F [41,45,47,51,53,57,58,59])),(7,9,R 9 3074478 N),(1,9,R 9 3033380 (F [40,41,45,47,51,53,57,58,59])),(1,9,R 9 3037541 (F [41,45,47,51,53,57,58,59])),(1,8,R 8 641325 (F [35,40,41,45,46,47,51,52,53,57,58,59])),(500000000,9,R 9 5134693 N),(200000000,10,R 3 438 (X 190000000 (R 7 47533 N) (R 7 47543 N))),(70000000,9,R 9 5134181 N),(20000000,10,R 10 24346623 N),(9000000,10,R 10 24342462 N),(900000,10,R 10 24341950 N),(90000,9,R 9 3042807 N),(9000,9,R 9 3042807 N),(900,9,R 9 3042807 N),(90,9,R 9 3042807 N),(8,9,R 9 3042157 N),(1,9,R 9 5134189 (F [53,59])),(1,9,R 9 3042157 (F [53,59])),(80000000,10,R 3 438 (X 79000000 (R 7 47534 N) (R 7 80319 N))),(9000000,12,R 12 1558179775 N),(900000,10,R 10 24346558 N)] 98999999000 99889900000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T1_6 : PLift (items tier_T1 13 [(90000,10,R 10 24342463 N),(9000,10,R 10 24342462 N),(900,10,R 10 24342462 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,8,R 8 379692 (F [47,53,57,58,59])),(1,9,R 9 5130524 (F [41,45,47,51,52,53,57,58,59])),(2000000,7,R 7 79059 N),(6000000,10,R 10 24342463 N),(900000,10,R 10 24342463 N),(90000,10,R 10 24342462 N),(9000,10,R 10 24342462 N),(900,10,R 10 24342462 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,9,R 9 5135205 (F [53,59])),(1,9,R 9 5130012 (F [41,45,47,51,52,53,57,58,59])),(800000,10,R 10 24342462 N),(90000,10,R 10 24342463 N),(9000,10,R 10 24342462 N),(900,10,R 10 24342462 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,8,R 8 379692 (F [47,53,57,58,59])),(1,9,R 9 5130012 (F [41,45,47,51,52,53,57,58,59])),(80000,10,R 10 24342462 N),(9000,10,R 10 24342463 N)] 99889900000 99899989000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T1_7 : PLift (items tier_T1 13 [(900,10,R 10 24342462 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,8,R 8 379692 (F [47,53,57,58,59])),(1,9,R 9 3033372 (F [41,45,47,51,52,53,57,58,59])),(8000,10,R 10 24080318 N),(900,10,R 10 24342462 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,9,R 9 3041637 (F [53,59])),(1,9,R 9 3033372 (F [41,45,47,51,52,53,57,58,59])),(800,10,R 10 24080318 N),(90,10,R 10 24342462 N),(8,9,R 9 3038126 N),(1,9,R 9 3037541 (F [53,57,59])),(1,9,R 9 5129508 (F [41,45,47,51,52,53,57,58,59])),(80,10,R 10 24080318 N),(8,9,R 9 3038126 N),(1,9,R 9 5130020 (F [45,47,51,53,57,58,59])),(1,9,R 9 3032868 (F [41,45,47,51,52,53,57,58,59])),(7,9,R 9 3038062 N),(1,9,R 9 3032868 (F [45,47,51,53,57,58,59])),(1,9,R 9 3033380 (F [41,45,47,51,52,53,57,58,59])),(1,9,R 9 5134117 (F [41,45,47,51,52,53,57,58,59])),(70000000,10,R 3 438 (X 69000000 (R 7 47469 N) (R 7 47543 N))),(9000000,10,R 10 24342462 N),(900000,10,R 10 24342462 N),(90000,10,R 10 24341950 N),(9000,10,R 10 24341950 N),(900,10,R 10 24341950 N)] 99899989000 99979999900 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T1_8 : PLift (items tier_T1 13 [(90,10,R 10 24341950 N),(8,9,R 9 3038062 N),(1,9,R 9 3037541 (F [53,59])),(1,9,R 9 3042157 (F [53,59])),(2000000,7,R 7 79051 N),(6000000,10,R 10 24342462 N),(900000,10,R 10 24342527 N),(90000,10,R 10 24342463 N),(9000,10,R 10 24342462 N),(900,10,R 10 24342462 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 5134693 (F [47,53,57,58,59])),(800000,10,R 10 24342462 N),(90000,10,R 10 24342463 N),(9000,10,R 10 24342463 N),(900,10,R 10 24342462 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 5134693 (F [47,53,57,58,59])),(80000,10,R 10 24342462 N),(9000,10,R 10 24342463 N),(900,10,R 10 24342463 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,9,R 9 5135205 (F [53,59]))] 99979999900 99989989999 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T1_9 : PLift (items tier_T1 13 [(1,9,R 9 5134693 (F [47,53,57,58,59])),(8000,10,R 10 24342462 N),(900,10,R 10 24342463 N),(90,10,R 10 24342463 N),(8,9,R 9 3042158 N),(1,9,R 9 3038053 (F [53,59])),(1,9,R 9 3033372 (F [41,45,47,51,52,53,57,58,59])),(800,10,R 10 24342462 N),(90,10,R 10 24342463 N),(8,9,R 9 3042214 N),(1,9,R 9 3041637 (F [53,59])),(1,9,R 9 3033372 (F [41,45,47,51,52,53,57,58,59])),(80,10,R 10 24342462 N),(8,9,R 9 3042214 N),(1,9,R 9 3041637 (F [53,59])),(1,9,R 9 3033372 (F [41,45,47,51,52,53,57,58,59])),(7,9,R 9 3041646 N),(1,9,R 9 3037541 (F [53,57,59])),(1,9,R 9 3033372 (F [41,45,47,51,52,53,57,58,59])),(1,9,R 9 3032868 (F [39,41,45,46,47,51,52,53,57,58,59])),(7000000,10,R 10 24075710 N),(900000,10,R 10 24338366 N),(90000,10,R 10 24341950 N),(9000,10,R 10 24341950 N),(900,10,R 10 24341950 N),(90,10,R 10 24341950 N),(8,9,R 9 3042157 N),(1,9,R 9 5134693 (F [53,59])),(1,9,R 9 3042157 (F [53,59])),(800000,10,R 10 24338366 N),(90000,10,R 10 24342462 N)] 99989989999 99998890000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T1_10 : PLift (items tier_T1 13 [(9000,10,R 10 24342462 N),(900,10,R 10 24342462 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(80000,10,R 10 24338366 N),(9000,10,R 10 24342462 N),(900,10,R 10 24342462 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(8000,10,R 10 24341950 N),(900,10,R 10 24342462 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(800,10,R 10 24341950 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(80,10,R 10 24341950 N),(8,9,R 9 3042158 N),(1,9,R 9 5135205 (F [53,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(7,9,R 9 3041645 N),(1,9,R 9 5130012 (F [45,47,51,53,57,58,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(1,9,R 9 5130532 (F [41,45,46,47,51,52,53,57,58,59])),(700000,10,R 10 24337790 N)] 99998890000 99999700000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T1_11 : PLift (items tier_T1 13 [(90000,10,R 10 24338366 N),(9000,10,R 10 24341950 N),(900,10,R 10 24341950 N),(90,10,R 10 24341950 N),(8,9,R 9 3038062 N),(1,9,R 9 5134693 (F [53,59])),(1,9,R 9 3042157 (F [53,59])),(80000,10,R 10 24338366 N),(9000,10,R 10 24342462 N),(900,10,R 10 24342462 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(8000,10,R 10 24338366 N),(900,10,R 10 24342462 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(800,10,R 10 24338366 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(80,10,R 10 24338366 N),(8,9,R 9 3042158 N),(1,8,R 8 641836 (F [47,53,57,58,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(7,9,R 9 3042149 N),(1,9,R 9 5134685 (F [53,57,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(1,9,R 9 5130020 (F [39,41,45,46,47,51,52,53,57,58,59]))] 99999700000 99999900000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T1_12 : PLift (items tier_T1 13 [(70000,10,R 10 24075646 N),(9000,10,R 10 24341950 N),(900,10,R 10 24341950 N),(90,10,R 10 24341950 N),(8,9,R 9 3042157 N),(1,9,R 9 5134693 (F [53,59])),(1,9,R 9 3042157 (F [53,59])),(8000,10,R 10 24341950 N),(900,10,R 10 24342462 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(800,10,R 10 24341950 N),(90,10,R 10 24342462 N),(8,9,R 9 3042158 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(80,10,R 10 24341950 N),(8,9,R 9 3042158 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(7,9,R 9 3041645 N),(1,9,R 9 5130012 (F [45,47,51,53,57,58,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(1,9,R 9 5130532 (F [41,45,46,47,51,52,53,57,58,59])),(7000,10,R 10 24337726 N),(900,10,R 10 24341950 N),(90,10,R 10 24341950 N),(8,9,R 9 3042157 N),(1,9,R 9 5134693 (F [53,59])),(1,9,R 9 3042157 (F [53,59])),(800,10,R 10 24341950 N),(90,10,R 10 24342462 N)] 99999900000 99999998890 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T1_13 : PLift (items tier_T1 13 [(8,9,R 9 3042158 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(80,10,R 10 24341950 N),(8,9,R 9 3042158 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(7,9,R 9 3041645 N),(1,9,R 9 5130012 (F [45,47,51,53,57,58,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(1,9,R 9 5130532 (F [41,45,46,47,51,52,53,57,58,59])),(700,10,R 10 24337726 N),(90,10,R 10 24341950 N),(8,9,R 9 3042157 N),(1,9,R 9 5134693 (F [53,59])),(1,9,R 9 3042157 (F [53,59])),(80,10,R 10 24341950 N),(8,9,R 9 3042158 N),(1,9,R 9 5134701 (F [53,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(7,9,R 9 3041645 N),(1,9,R 9 5130012 (F [45,47,51,53,57,58,59])),(1,9,R 9 3032860 (F [41,45,47,51,52,53,57,58,59])),(1,9,R 9 5130532 (F [41,45,46,47,51,52,53,57,58,59])),(70,10,R 10 24337726 N),(8,9,R 9 3042157 N),(1,9,R 9 5134693 (F [53,59])),(1,9,R 9 3042157 (F [53,59])),(7,9,R 9 3041645 N),(1,9,R 9 3041637 (F [53,59])),(1,8,R 8 379171 (F [41,45,46,47,51,52,53,57,58,59])),(1,8,R 8 641835 (F [41,45,46,47,51,52,53,57,58,59])),(6,9,R 9 3037533 N),(1,9,R 9 3041645 (F [59])),(1,9,R 9 5138789 (F [45,53,57,58,59])),(1,8,R 8 641835 (F [41,45,46,47,51,52,53,54,57,58,59])),(1,9,R 9 3037541 (F [41,45,46,47,51,52,53,57,58,59]))] 99999998890 100000000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2b_0 : PLift (items tier_T2b 13 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,4,R 4 0 N),(9000000,4,R 4 0 N),(90000000,4,R 4 0 N),(900000000,8,R 8 0 N),(4000000000,12,R 12 134512648 N),(1000000000,10,R 10 35656265 N),(800000000,9,R 9 262664 N),(200000000,7,R 7 0 N),(400000000,7,R 7 69641 N),(400000000,9,R 9 4457619 N),(200000000,9,R 9 4457819 N),(300000000,8,R 8 557219 N),(200000000,8,R 8 557220 N),(200000000,9,R 9 2360604 N),(200000000,9,R 9 4457781 N),(60000000,9,R 9 2360620 N),(40000000,10,R 3 365 (X 37000000 (R 7 36884 N) (R 7 36884 N))),(200000000,9,R 9 2360620 N),(200000000,9,R 9 4457838 N),(100000000,9,R 9 4457773 N),(100000000,10,R 3 438 (X 98000000 (R 7 36884 N) (R 7 69653 N))),(100000000,9,R 9 4457838 N),(60000000,9,R 9 2360622 N),(30000000,10,R 3 438 (X 26000000 (R 7 69654 N) (R 7 36875 N))),(7000000,9,R 9 2360685 N),(3000000,12,R 12 2282450814 N),(50000000,9,R 9 4457775 N),(30000000,9,R 9 4457839 N),(20000000,9,R 9 2360687 N),(50000000,10,R 10 35662271 N),(10000000,10,R 10 35663743 N),(10000000,9,R 9 4457847 N),(9000000,12,R 12 2282487743 N),(900000,12,R 12 2282418110 N),(90000,12,R 12 2282385342 N),(9000,12,R 12 2282385342 N),(900,12,R 12 2282385342 N),(90,12,R 12 2282385342 N),(9,12,R 12 2282483711 N),(1,10,R 10 35663286 (F [0,1,2,5,8,14,42])),(10000000,10,R 10 35662782 N),(6000000,10,R 10 35662718 N),(2000000,12,R 12 2282483647 N),(1000000,9,R 9 4457830 N),(800000,12,R 12 2282418174 N),(100000,9,R 9 4457965 N),(80000,12,R 12 2282483646 N),(10000,9,R 9 4457965 N),(8000,12,R 12 2282446782 N),(1000,9,R 9 4457965 N),(800,12,R 12 2282446782 N),(100,9,R 9 4457965 N),(80,12,R 12 2282446782 N),(10,9,R 9 4457845 N),(8,12,R 12 2282446782 N),(1,10,R 10 35663797 (F [0,1,2,5,8,10,14])),(1,10,R 10 18885494 (F [0,1,2,3,5,7,8,10,11,14,15]))] 100 10000000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_0 : PLift (items tier_T2a 13 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,4,R 4 0 N),(9000000,4,R 4 0 N),(90000000,4,R 4 0 N),(900000000,8,R 8 0 N),(2000000000,12,R 12 0 N),(1000000000,9,R 9 4460609 N),(600000000,7,R 7 33345 N),(400000000,7,R 7 70656 N),(500000000,8,R 8 631881 N),(300000000,7,R 7 79057 N),(200000000,8,R 8 632018 N),(300000000,7,R 7 74890 N),(300000000,7,R 5 13531 (X 180000000 (R 2 2 N) (R 2 2 N))),(200000000,7,R 7 79084 N),(100000000,7,R 7 74962 N),(100000000,7,R 5 13531 (X 68000000 (R 2 2 N) (X 31000000 (R 2 2 N) (R 2 2 N)))),(100000000,7,R 7 74897 N),(100000000,8,R 8 632108 N),(200000000,7,R 7 79076 N),(100000000,7,R 7 79003 N),(100000000,7,R 5 13540 (X 96000000 (R 2 2 N) (R 2 2 N))),(100000000,7,R 5 13540 (X 96000000 (R 2 2 N) (R 2 2 N))),(50000000,7,R 7 79003 N),(50000000,8,R 8 632109 N),(100000000,8,R 5 10084 (X 47000000 (R 3 19 N) (X 49000000 (R 3 19 N) (R 3 19 N)))),(60000000,8,R 3 365 (X 27000000 (R 5 1235 N) (R 5 1234 N))),(30000000,8,R 5 10093 (X 20800000 (R 3 19 N) (R 3 18 N))),(10000000,9,R 9 5061558 N),(100000000,8,R 8 632676 N),(100000000,7,R 7 79003 N),(100000000,8,R 8 632172 N),(40000000,7,R 7 79076 N),(60000000,8,R 5 10093 (X 52000000 (R 3 19 N) (X 7700000 (R 3 19 N) (R 3 19 N)))),(100000000,7,R 7 79085 N),(100000000,8,R 4 1909 (X 79000000 (R 4 154 N) (X 8000000 (R 4 154 N) (R 4 146 N)))),(70000000,8,R 4 1909 (X 39000000 (R 4 154 N) (X 4100000 (R 4 154 N) (R 4 154 N)))),(30000000,10,R 3 438 (X 26000000 (R 7 79078 N) (R 7 79078 N))),(50000000,8,R 8 632621 N),(30000000,8,R 5 10093 (X 19000000 (R 3 19 N) (X 8800000 (R 3 19 N) (X 1100000 (R 3 19 N) (R 3 18 N))))),(20000000,9,R 9 5061567 N),(70000000,8,R 4 1909 (X 44000000 (R 4 154 N) (X 17400000 (R 4 154 N) (X 7500000 (R 4 154 N) (R 4 154 N))))),(10000000,9,R 9 5061558 N),(20000000,9,R 9 4799423 N),(10000000,9,R 9 5061550 N),(20000000,8,R 6 108397 (X 17700000 (R 2 2 N) (R 2 2 N))),(10000000,9,R 9 5061558 N),(20000000,9,R 9 5061495 N),(7000000,8,R 4 1909 (X 5600000 (R 4 154 N) (R 4 154 N))),(3000000,10,R 10 40493054 N),(10000000,9,R 9 5061566 N),(10000000,10,R 3 438 (X 7700000 (R 7 79085 N) (X 320000 (R 7 79086 N) (X 1880000 (R 7 79085 N) (X 99000 (R 7 79085 N) (R 7 79087 N)))))),(4000000,9,R 9 5061622 N),(5000000,10,R 3 438 (X 2600000 (R 7 79078 N) (X 390000 (R 7 79078 N) (X 9900 (R 7 79085 N) (X 300 (R 7 79087 N) (X 1109800 (R 7 79078 N) (X 680000 (R 7 79079 N) (X 39000 (R 7 79087 N) (R 7 79087 N))))))))),(900000,10,R 3 438 (X 490000 (R 7 79078 N) (X 177000 (R 7 79078 N) (X 32000 (R 7 79078 N) (X 990 (R 7 79077 N) (X 112 (R 7 79087 N) (X 113898 (R 7 79087 N) (X 65000 (R 7 79078 N) (X 4000 (R 7 79087 N) (R 7 79078 N)))))))))),(90000,10,R 3 438 (X 58000 (R 7 79087 N) (X 10000 (R 7 79087 N) (X 1970 (R 7 74982 N) (X 42 (R 7 79087 N) (X 11388 (R 7 79078 N) (X 6500 (R 7 74982 N) (X 1000 (R 7 79087 N) (R 7 74982 N))))))))),(6000,8,R 3 374 (X 3700 (R 5 1234 N) (X 1000 (R 5 1235 N) (X 1200 (R 5 1171 N) (R 5 1233 N))))),(400,8,R 8 632684 N),(600,10,R 10 38391230 N),(2000,10,R 4 3509 (X 1110 (R 6 9884 N) (X 670 (R 6 9884 N) (X 32 (R 6 9885 N) (X 178 (R 6 9875 N) (R 6 9876 N)))))),(600,8,R 3 374 (X 370 (R 5 1234 N) (X 100 (R 5 1235 N) (X 120 (R 5 1171 N) (R 5 1170 N))))),(40,8,R 8 632684 N),(60,10,R 10 40488894 N),(100,9,R 9 5061614 N),(80,10,R 10 40488382 N),(20,10,R 10 40492478 N),(60,10,R 4 3509 (X 48 (R 6 9885 N) (R 6 9875 N))),(8,9,R 9 5061111 N),(1,8,R 8 632701 (F [2,4])),(1,8,R 8 632694 (F [2,4])),(10,10,R 10 40492478 N),(8,10,R 10 40492542 N),(1,8,R 8 632694 (F [2,4,5]))] 100 8999999989 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_1 : PLift (items tier_T2a 13 [(1,9,R 9 5061485 (F [2,3,4,5])),(4,9,R 9 5061566 N),(1,8,R 8 632628 (F [2,4,5,6,48,61])),(1,8,R 8 632685 (F [2,4,5,6,15,48,61])),(1,9,R 9 5061046 (F [2,4])),(1,9,R 9 5061614 (F [2,4,5,61])),(1,9,R 9 5061046 (F [2,4,5,15,61,71])),(1,9,R 9 5061558 (F [2,3,4,5,13,15,23,40,61,70,71])),(100000000,8,R 3 374 (X 86000000 (R 5 1235 N) (X 11800000 (R 5 1235 N) (R 5 1234 N)))),(30000000,8,R 8 632694 N),(30000000,8,R 8 632693 N),(40000000,9,R 9 5061567 N),(50000000,8,R 4 1909 (X 43000000 (R 4 154 N) (R 4 89 N))),(50000000,8,R 3 374 (X 32000000 (R 5 1235 N) (R 5 1235 N))),(50000000,8,R 3 374 (X 22000000 (R 5 723 N) (X 11600000 (R 5 1235 N) (X 2300000 (R 5 1235 N) (X 540000 (R 5 1235 N) (X 2960000 (R 5 1235 N) (X 1880000 (R 5 1235 N) (X 5320000 (R 5 723 N) (X 1300000 (R 5 1235 N) (X 540000 (R 5 1235 N) (R 5 722 N))))))))))),(10000000,9,R 9 2964414 N),(30000000,9,R 9 5061559 N),(10000000,9,R 9 2964415 N),(30000000,8,R 3 374 (X 13700000 (R 5 1235 N) (X 3700000 (R 5 723 N) (X 2500000 (R 5 1235 N) (X 720000 (R 5 1235 N) (R 5 1235 N)))))),(20000000,8,R 3 374 (X 5000000 (R 5 1235 N) (X 1870000 (R 5 1235 N) (X 1110000 (R 5 1235 N) (X 82000 (R 5 1235 N) (X 1898000 (R 5 1235 N) (X 188000 (R 5 1235 N) (X 7552000 (R 5 1235 N) (X 1900000 (R 5 1235 N) (R 5 1234 N)))))))))),(20000000,9,R 9 5061623 N),(2000000,8,R 8 370548 N),(8000000,9,R 9 5061631 N),(20000000,9,R 9 5057471 N),(10000000,8,R 5 10093 (X 5800000 (R 3 11 N) (X 3800000 (R 3 19 N) (R 3 11 N)))),(2000000,8,R 8 370477 N),(8000000,9,R 9 5061631 N),(10000000,8,R 4 1909 (X 7800000 (R 4 154 N) (X 2000000 (R 4 154 N) (R 4 152 N)))),(8000000,9,R 9 5061047 N),(2000000,9,R 9 5061046 N),(10000000,8,R 3 374 (X 7800000 (R 5 723 N) (X 500000 (R 5 1235 N) (R 5 723 N)))),(5000000,9,R 9 5061622 N),(5000000,9,R 9 5061631 N),(6000000,8,R 3 374 (X 3900000 (R 5 1235 N) (X 580000 (R 5 1235 N) (R 5 1235 N)))),(4000000,9,R 9 5061631 N),(6000000,9,R 9 5056959 N),(4000000,9,R 9 5061119 N),(5000000,9,R 9 2963895 N),(3000000,9,R 9 5061567 N),(2000000,9,R 9 2963895 N),(3000000,9,R 9 5061111 N),(1000000,10,R 10 40493055 N),(1000000,8,R 3 374 (X 940000 (R 5 1235 N) (R 5 1235 N))),(600000,9,R 9 5056959 N),(400000,9,R 9 5061055 N),(1000000,9,R 9 5056959 N),(600000,9,R 9 5061111 N),(400000,9,R 9 5061631 N),(600000,8,R 3 374 (X 194000 (R 5 1235 N) (X 28000 (R 5 1235 N) (X 162000 (R 5 1235 N) (X 16400 (R 5 1235 N) (X 179600 (R 5 1235 N) (R 5 722 N))))))),(400000,10,R 10 40493055 N),(200000,9,R 9 5061054 N)] 8999999989 9599200000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_2 : PLift (items tier_T2a 13 [(200000,10,R 10 40488959 N),(100000,8,R 3 374 (X 89000 (R 5 1235 N) (R 5 1235 N))),(20000,9,R 9 5061110 N),(80000,9,R 9 5061567 N),(100000,9,R 9 5056959 N),(60000,9,R 9 5061047 N),(40000,9,R 9 5061567 N),(40000,9,R 9 5061102 N),(60000,9,R 9 5061631 N),(40000,9,R 9 5061119 N),(20000,10,R 10 40493055 N),(10000,9,R 9 2963895 N),(6000,9,R 9 5061630 N),(4000,9,R 9 5056959 N),(4000,8,R 3 374 (X 2500 (R 5 1235 N) (R 5 1235 N))),(6000,9,R 9 5061055 N),(5000,10,R 10 40493055 N),(200,9,R 9 5061614 N),(800,9,R 9 5061623 N),(1000,9,R 9 2963895 N),(600,9,R 9 5061630 N),(400,9,R 9 5061623 N),(400,8,R 3 374 (X 260 (R 5 1235 N) (R 5 1235 N))),(600,9,R 9 5061055 N),(400,9,R 9 5061119 N),(200,10,R 10 40493055 N),(100,9,R 9 5056951 N),(60,9,R 9 5061630 N),(40,9,R 9 5061119 N),(40,9,R 9 5061102 N),(60,9,R 9 5061119 N),(40,10,R 10 40488447 N),(10,9,R 9 5061038 N),(8,10,R 10 40492543 N),(1,9,R 9 5061046 (F [2,3,6,7,9,18,20])),(1,9,R 9 5061046 (F [2,3,6,7,9,18,20])),(10,9,R 9 5061111 N),(6,9,R 9 2963903 N),(1,9,R 9 5061559 (F [2,6,7,9])),(1,9,R 9 5061623 (F [2,6,7,9])),(1,9,R 9 5061631 (F [2,6,7,9])),(1,9,R 9 5061631 (F [2,3,6,7,9])),(8,10,R 10 40488959 N)] 9599200000 9599999988 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_3 : PLift (items tier_T2a 13 [(1,9,R 9 5061055 (F [2,3,7])),(1,9,R 9 5061631 (F [2,3,7])),(1,9,R 9 5061558 (F [2,6,7,9,18])),(1,9,R 9 5061558 (F [2,6,7,9,18,24,30])),(1,9,R 9 5056951 (F [2,6,7,9,18])),(1,9,R 9 5061559 (F [2,6,7,9,18])),(1,9,R 9 2963903 (F [2,6,7,9,18,24])),(1,9,R 9 2964479 (F [2,6,7,9,18,24])),(1,9,R 9 5061631 (F [2,3,6,7,9,18,20,22,24])),(1,9,R 9 5061119 (F [2,3,6,7,9,18,20,22,24,30])),(1,9,R 9 5061567 (F [2,3,5,6,7,8,9,18,20,22,24,29,30,31,32,35,48])),(1,9,R 9 2964479 (F [2,3,5,6,7,8,9,18,20,21,22,24,29,30,31,32,35,48])),(40000000,9,R 9 5061622 N),(20000000,9,R 9 5061623 N),(10000000,9,R 9 5061055 N),(3000000,8,R 6 108397 (X 2900000 (R 2 2 N) (R 2 1 N))),(6000000,9,R 9 5061631 N),(400000,8,R 8 632117 N),(600000,10,R 10 40493055 N),(10000000,9,R 9 5061055 N),(6000000,9,R 9 5061102 N),(3000000,9,R 9 5061631 N),(200000,8,R 8 632628 N),(800000,10,R 10 40493055 N),(20000000,9,R 9 5061630 N),(20000000,9,R 9 5061119 N),(10000000,9,R 9 5061631 N),(8000000,9,R 9 5061631 N),(2000000,9,R 9 5060535 N),(8000000,9,R 9 5057471 N),(2000000,9,R 9 5061047 N),(4000000,9,R 9 5057471 N),(2000000,9,R 9 5061631 N),(1000000,9,R 9 5061559 N),(900000,10,R 10 40460287 N),(100000,9,R 9 5057463 N),(900000,10,R 10 40493055 N),(90000,10,R 10 40492543 N),(9000,10,R 10 40459775 N)] 9599999988 9778999000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_4 : PLift (items tier_T2a 13 [(900,10,R 10 40459775 N),(90,10,R 10 40493055 N),(8,9,R 9 5057471 N),(1,9,R 9 2960302 (F [2,3])),(1,9,R 9 5061550 (F [2,3])),(700000,9,R 9 5061567 N),(200000,10,R 10 40493055 N),(70000,9,R 9 5061567 N),(20000,10,R 10 40460287 N),(4000,9,R 9 5057526 N),(5000,10,R 10 40493055 N),(400,9,R 9 5057526 N),(500,10,R 10 40493055 N),(80,10,R 10 40492543 N),(10,9,R 9 5057463 N),(8,10,R 10 40493055 N),(1,9,R 9 5057535 (F [2,3])),(1,9,R 9 5061631 (F [2,3])),(6000000,9,R 9 5061567 N),(1000000,10,R 10 40459775 N),(800000,10,R 10 40493055 N),(200000,9,R 9 5057471 N),(700000,9,R 9 5061055 N),(100000,10,R 10 40493055 N),(90000,10,R 10 40460287 N),(9000,10,R 10 40459775 N),(900,10,R 10 40459775 N),(90,10,R 10 40493055 N),(9,10,R 10 40493055 N),(1,8,R 8 632630 (F [2,3,42,47])),(100000,9,R 9 5061631 N),(700000,10,R 10 40493055 N),(80000,9,R 9 5061631 N),(20000,9,R 9 5057471 N),(80000,10,R 10 40493055 N),(9000,10,R 10 40492543 N)] 9778999000 9789889000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_5 : PLift (items tier_T2a 13 [(900,10,R 10 40492543 N),(90,10,R 10 40493055 N),(9,10,R 10 40493055 N),(1,8,R 8 632182 (F [2,3,42,47])),(10000,9,R 9 5061567 N),(70000,10,R 10 40460287 N),(8000,9,R 9 5057535 N),(2000,9,R 9 5057471 N),(8000,10,R 10 40460287 N),(900,10,R 10 40492543 N),(90,10,R 10 40493055 N),(9,10,R 10 40493055 N),(1,8,R 8 632182 (F [2,3,42,47])),(1000,9,R 9 5061567 N),(7000,10,R 10 40492543 N),(800,9,R 9 5057535 N),(200,9,R 9 5057471 N),(800,10,R 10 40460287 N),(90,10,R 10 40493055 N),(9,10,R 10 40493055 N),(1,8,R 8 632182 (F [2,3,42,47])),(100,9,R 9 5061567 N),(700,10,R 10 40492543 N),(80,9,R 9 5057535 N),(20,9,R 9 5057471 N),(70,9,R 9 5061623 N),(9,9,R 9 5057471 N),(1,8,R 8 632701 (F [2,3,42,47])),(9,10,R 10 40493055 N),(1,8,R 8 632182 (F [2,3,42,47])),(10,9,R 9 5061567 N),(60,9,R 9 5061623 N),(10,9,R 9 5061631 N),(8,9,R 9 5057535 N),(1,9,R 9 5057454 (F [2,3])),(1,9,R 9 5057518 (F [2,3])),(7,9,R 9 5061567 N),(1,8,R 8 632701 (F [2,3,42,47])),(1,9,R 9 5057454 (F [2,3])),(1,9,R 9 5057462 (F [2,3]))] 9789889000 9789999990 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_6 : PLift (items tier_T2a 13 [(6,10,R 10 40492543 N),(1,9,R 9 5057454 (F [2,3])),(1,9,R 9 2960310 (F [2,3])),(1,9,R 9 5061614 (F [2,3,47])),(1,9,R 9 5057462 (F [2,3,47])),(3000000,9,R 9 5061623 N),(2000000,9,R 9 5057463 N),(800000,9,R 9 5057471 N),(200000,9,R 9 5061559 N),(1000000,9,R 9 5061559 N),(700000,9,R 9 5057471 N),(200000,9,R 9 5061631 N),(90000,10,R 10 40492543 N),(9000,9,R 9 5061631 N),(900,9,R 9 5061567 N),(90,9,R 9 5061567 N),(9,10,R 10 40493055 N),(1,9,R 9 5057471 (F [2,3])),(900000,10,R 10 40493055 N),(90000,9,R 9 5057535 N),(9000,9,R 9 5057535 N),(900,9,R 9 5057471 N),(90,9,R 9 5057471 N),(9,9,R 9 5061567 N),(1,9,R 9 5061550 (F [2,3])),(500000,9,R 9 5061623 N),(10000,8,R 8 632692 N),(90000,9,R 9 5061631 N),(100000,9,R 9 5061630 N),(90000,9,R 9 5061567 N),(9000,9,R 9 5061055 N),(800,9,R 9 5057463 N),(200,10,R 10 40493055 N),(90000,9,R 9 5057471 N),(4000,8,R 8 632189 N),(6000,10,R 10 40493055 N),(20000,9,R 9 5057462 N),(50000,10,R 10 40493055 N),(2000,9,R 9 5057454 N),(8000,10,R 10 40493055 N),(8000,9,R 9 5061615 N),(2000,10,R 10 40493055 N),(7000,10,R 10 40460287 N)] 9789999990 9799997000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_7 : PLift (items tier_T2a 13 [(200,9,R 9 5057454 N),(800,10,R 10 40493055 N),(800,9,R 9 5061615 N),(200,10,R 10 40493055 N),(700,10,R 10 40460287 N),(20,9,R 9 5057454 N),(80,10,R 10 40493055 N),(80,9,R 9 5061615 N),(20,10,R 10 40493055 N),(30,9,R 9 5061558 N),(40,10,R 10 40460287 N),(8,9,R 9 5061631 N),(1,9,R 9 5061567 (F [1,7])),(1,9,R 9 5061631 (F [1,3,7])),(9,9,R 9 5061567 N),(1,9,R 9 5061623 (F [3])),(4,10,R 10 40459775 N),(1,9,R 9 5061615 (F [7])),(1,9,R 9 2964479 (F [7])),(1,9,R 9 5061631 (F [1,7,20])),(1,9,R 9 5057535 (F [0,1,2,3,6,7,20,22])),(1,9,R 9 5061567 (F [0,1,2,3,6,7,8,9,10,12,20,22])),(1,10,R 10 40459774 (F [0,1,2,3,5,6,7,8,9,10,11,12,20,22])),(30000000,9,R 9 5061559 N),(10000000,9,R 9 5061567 N),(10000000,9,R 9 2960319 N),(6000000,9,R 9 5061615 N),(4000000,9,R 9 5057471 N),(6000000,9,R 9 5057471 N),(1000000,10,R 10 40493055 N),(2000000,9,R 9 5061567 N),(600000,9,R 9 5057462 N),(400000,10,R 10 40493055 N),(5000000,9,R 9 2960319 N),(800000,9,R 9 2960319 N),(200000,9,R 9 5061559 N),(100000,8,R 8 632685 N),(800000,10,R 10 40493055 N),(100000,9,R 9 2960311 N)] 9799997000 9877000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_8 : PLift (items tier_T2a 13 [(400000,9,R 9 5057518 N),(400000,10,R 10 40493055 N),(90000,10,R 10 40460287 N),(10000,9,R 9 5057463 N),(20000,8,R 8 632182 N),(60000,10,R 10 40460287 N),(9000,10,R 10 40460287 N),(1000,9,R 9 5060535 N),(8000,10,R 10 40493055 N),(900,10,R 10 40459775 N),(100,9,R 9 5056439 N),(800,10,R 10 40492543 N),(90,10,R 10 40492543 N),(10,9,R 9 5060535 N),(20,8,R 8 632566 N),(60,10,R 10 40493055 N),(9,10,R 10 40492543 N),(1,9,R 9 5061550 (F [2,3])),(7,10,R 10 40459775 N),(1,9,R 9 5057454 (F [2,3])),(1,9,R 9 5056438 (F [2,3])),(1,9,R 9 5057462 (F [2,3])),(700000,9,R 9 5061559 N),(200000,9,R 9 5057535 N),(90000,9,R 9 5061567 N),(9000,9,R 9 5061567 N),(900,9,R 9 5057471 N),(90,9,R 9 5057471 N),(9,9,R 9 5061567 N),(1,9,R 9 5061622 (F [3])),(700000,10,R 10 40460287 N),(40000,9,R 9 5060526 N),(60000,10,R 10 40493055 N),(70000,9,R 9 5061559 N),(20000,9,R 9 5061567 N),(6000,9,R 9 5061046 N),(4000,10,R 10 40493055 N),(70000,9,R 9 5061631 N),(4000,9,R 9 5060526 N),(6000,10,R 10 40493055 N),(8000,9,R 9 5061567 N)] 9877000000 9879988000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_9 : PLift (items tier_T2a 13 [(2000,10,R 10 40493055 N),(7000,9,R 9 5057535 N),(400,9,R 9 5056430 N),(600,10,R 10 40492543 N),(800,9,R 9 5061567 N),(200,10,R 10 40493055 N),(700,9,R 9 5057535 N),(40,9,R 9 5056430 N),(60,10,R 10 40460287 N),(70,9,R 9 2960311 N),(20,9,R 9 5061567 N),(9,9,R 9 5061567 N),(1,9,R 9 5060534 (F [3])),(70,9,R 9 5061631 N),(9,10,R 10 40459775 N),(1,9,R 9 5061046 (F [0,2,3])),(8,9,R 9 5057535 N),(1,9,R 9 5057462 (F [0,3,5])),(1,9,R 9 5060535 (F [3])),(7,10,R 10 40460287 N),(1,9,R 9 5057527 (F [3])),(1,9,R 9 5057535 (F [3])),(1,9,R 9 5057471 (F [0,3])),(5000000,9,R 9 5057527 N),(700000,9,R 9 5056439 N),(300000,9,R 9 5061047 N),(800000,10,R 10 40493055 N),(200000,9,R 9 5057471 N),(700000,10,R 10 40493055 N),(60000,9,R 9 5061622 N),(30000,10,R 10 40493055 N),(10000,9,R 9 2960311 N),(80000,10,R 10 40492543 N),(9000,10,R 10 40492543 N),(1000,9,R 9 5056439 N),(8000,9,R 9 5061631 N),(900,10,R 10 40459775 N),(100,9,R 9 5056439 N),(800,9,R 9 5057535 N),(90,10,R 10 40459775 N)] 9879988000 9887899890 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_10 : PLift (items tier_T2a 13 [(10,9,R 9 5056439 N),(80,10,R 10 40459775 N),(9,10,R 10 40459775 N),(1,9,R 9 5061558 (F [3])),(8,10,R 10 40493055 N),(1,9,R 9 5061550 (F [2,3])),(1,9,R 9 5056438 (F [2,3])),(90000,10,R 10 40459775 N),(9000,10,R 10 40459775 N),(900,10,R 10 40459775 N),(90,10,R 10 40459775 N),(9,10,R 10 40492543 N),(1,9,R 9 5056438 (F [2,3,5])),(700000,10,R 10 40492543 N),(80000,10,R 10 40459775 N),(20000,9,R 9 5057471 N),(70000,9,R 9 5057471 N),(9000,10,R 10 40459775 N),(1000,9,R 9 5056439 N),(8000,9,R 9 5061567 N),(900,10,R 10 40492543 N),(100,9,R 9 5060535 N),(800,9,R 9 5061567 N),(90,10,R 10 40492543 N),(10,9,R 9 5060535 N),(80,10,R 10 40459775 N),(9,10,R 10 40492543 N),(1,8,R 8 632694 (F [2,3,42,47])),(8,10,R 10 40493055 N),(1,8,R 8 632694 (F [2,3,42,47])),(1,9,R 9 5061622 (F [3])),(10000,10,R 10 40460287 N),(70000,10,R 10 40493055 N),(8000,10,R 10 40459775 N),(2000,9,R 9 5057471 N),(7000,9,R 9 5057471 N),(900,10,R 10 40492543 N)] 9887899890 9888987900 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_11 : PLift (items tier_T2a 13 [(100,9,R 9 5060535 N),(800,9,R 9 5061567 N),(90,10,R 10 40492543 N),(10,9,R 9 5060535 N),(80,10,R 10 40459775 N),(9,10,R 10 40492543 N),(1,8,R 8 632694 (F [2,3,42,47])),(8,10,R 10 40493055 N),(1,8,R 8 632694 (F [2,3,42,47])),(1,9,R 9 5061622 (F [3])),(1000,10,R 10 40460287 N),(7000,10,R 10 40493055 N),(800,10,R 10 40459775 N),(200,9,R 9 5057471 N),(700,9,R 9 5057471 N),(90,10,R 10 40492543 N),(10,9,R 9 5060535 N),(80,10,R 10 40459775 N),(9,10,R 10 40492543 N),(1,8,R 8 632694 (F [2,3,42,47])),(8,10,R 10 40493055 N),(1,8,R 8 632694 (F [2,3,42,47])),(1,9,R 9 5061622 (F [3])),(100,10,R 10 40460287 N),(700,10,R 10 40493055 N),(80,10,R 10 40459775 N),(20,9,R 9 5057471 N),(70,9,R 9 5061631 N),(9,10,R 10 40492543 N),(1,8,R 8 632694 (F [2,3,42,47])),(8,10,R 10 40493055 N),(1,8,R 8 632694 (F [2,3,42,47])),(1,9,R 9 5061622 (F [3])),(10,10,R 10 40460287 N),(60,9,R 9 5061623 N),(9,9,R 9 5061631 N),(1,8,R 8 632182 (F [2,3,42,47])),(8,10,R 10 40459775 N),(1,8,R 8 632694 (F [2,3,42,47]))] 9888987900 9888999979 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_12 : PLift (items tier_T2a 13 [(1,9,R 9 5056438 (F [2,3])),(7,10,R 10 40492543 N),(1,8,R 8 632694 (F [2,3,42,47])),(1,9,R 9 5056438 (F [2,3])),(1,9,R 9 5061558 (F [2,3])),(6,10,R 10 40460287 N),(1,8,R 8 632694 (F [2,3,42,47])),(1,9,R 9 5057462 (F [2,3])),(1,9,R 9 5057462 (F [2,3,47])),(1,9,R 9 5061559 (F [3])),(700000,9,R 9 5057471 N),(90000,9,R 9 5061567 N),(9000,9,R 9 5061567 N),(900,9,R 9 5061567 N),(90,9,R 9 5061567 N),(9,9,R 9 5061567 N),(1,9,R 9 5057462 (F [2,3])),(80000,9,R 9 5057471 N),(10000,10,R 10 40493055 N),(9000,10,R 10 40493055 N),(900,10,R 10 40493055 N),(90,10,R 10 40493055 N),(8,9,R 9 2960319 N),(1,9,R 9 5061614 (F [3])),(1,9,R 9 5057462 (F [3])),(70000,9,R 9 5057471 N),(9000,9,R 9 5061567 N),(900,9,R 9 5061567 N),(90,9,R 9 5061567 N),(9,9,R 9 5061567 N),(1,9,R 9 5061622 (F [3])),(8000,9,R 9 2960319 N),(1000,10,R 10 40493055 N),(600,9,R 9 5061558 N),(300,10,R 10 40493055 N),(90,10,R 10 40493055 N),(8,9,R 9 2960319 N),(1,9,R 9 5061614 (F [3])),(1,9,R 9 5057462 (F [3])),(7000,9,R 9 5057471 N),(900,9,R 9 5061567 N),(90,9,R 9 5061567 N),(9,9,R 9 5061567 N)] 9888999979 9889997999 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_13 : PLift (items tier_T2a 13 [(1,9,R 9 5061558 (F [3])),(800,9,R 9 2960319 N),(100,10,R 10 40493055 N),(60,9,R 9 5061558 N),(30,10,R 10 40493055 N),(8,9,R 9 2960319 N),(1,9,R 9 5061614 (F [3])),(1,9,R 9 5057462 (F [3])),(700,9,R 9 2960319 N),(90,9,R 9 5061567 N),(9,9,R 9 5061567 N),(1,9,R 9 5057462 (F [3])),(80,9,R 9 2960319 N),(10,10,R 10 40493055 N),(8,9,R 9 2960319 N),(1,9,R 9 5061614 (F [3])),(1,9,R 9 5057462 (F [3])),(70,9,R 9 2960319 N),(9,9,R 9 5061567 N),(1,9,R 9 5057462 (F [3])),(8,9,R 9 2960319 N),(1,9,R 9 5061614 (F [3])),(1,9,R 9 5057462 (F [3])),(7,9,R 9 5057471 N),(1,9,R 9 5057462 (F [3])),(1,9,R 9 5061622 (F [3])),(1,9,R 9 5060534 (F [2,3,5])),(3000000,9,R 9 5061623 N),(600000,9,R 9 5057463 N),(400000,10,R 10 40492543 N),(1000000,9,R 9 5061055 N),(600000,9,R 9 5060535 N),(400000,10,R 10 40492543 N),(700000,9,R 9 5061631 N),(200000,9,R 9 5057471 N),(90000,9,R 9 5061567 N),(7000,9,R 9 5057470 N),(3000,10,R 10 40460287 N),(600000,9,R 9 5061631 N),(100000,10,R 10 40492543 N),(80000,9,R 9 5061631 N),(10000,10,R 10 40493055 N),(8000,9,R 9 5061631 N)] 9889997999 9897798000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_14 : PLift (items tier_T2a 13 [(1000,10,R 10 40493055 N),(800,9,R 9 5057535 N),(100,10,R 10 40493055 N),(80,10,R 10 40459775 N),(9,9,R 9 5061567 N),(1,9,R 9 5060526 (F [2,3])),(8,10,R 10 40493055 N),(1,9,R 9 5061550 (F [2,3])),(1,9,R 9 5056438 (F [2,3])),(100000,10,R 10 40459775 N),(80000,9,R 9 5057535 N),(10000,10,R 10 40492543 N),(8000,9,R 9 5061567 N),(1000,10,R 10 40459775 N),(600,9,R 9 5061622 N),(300,10,R 10 40493055 N),(60,9,R 9 5061622 N),(30,10,R 10 40493055 N),(8,9,R 9 5057471 N),(1,9,R 9 5056438 (F [2,3])),(1,9,R 9 5061615 (F [3])),(600000,10,R 10 40459775 N),(80000,9,R 9 5061567 N),(20000,9,R 9 5061559 N),(70000,9,R 9 5057535 N),(9000,9,R 9 5061631 N),(1000,9,R 9 5061630 N),(8000,9,R 9 5061567 N),(1000,10,R 10 40492543 N),(900,10,R 10 40493055 N),(80,9,R 9 5061567 N),(9,9,R 9 5057471 N),(1,8,R 8 632630 (F [2,3,42,47])),(8,9,R 9 5061631 N),(1,9,R 9 5057454 (F [2,3])),(1,9,R 9 5061550 (F [2,3])),(8000,9,R 9 5061047 N),(2000,10,R 10 40493055 N),(70000,9,R 9 5061631 N),(8000,9,R 9 5061567 N)] 9897798000 9898878000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_15 : PLift (items tier_T2a 13 [(2000,9,R 9 5060543 N),(8000,10,R 10 40492543 N),(900,10,R 10 40460287 N),(80,9,R 9 5057471 N),(9,9,R 9 5057471 N),(1,8,R 8 632054 (F [2,3,42,47])),(8,9,R 9 5057535 N),(1,8,R 8 632566 (F [2,3,42,47])),(1,8,R 8 632694 (F [2,3,42,47])),(1000,9,R 9 5061567 N),(7000,9,R 9 5061567 N),(800,9,R 9 5057471 N),(200,9,R 9 5061623 N),(800,10,R 10 40492543 N),(80,9,R 9 5057471 N),(9,9,R 9 5057471 N),(1,8,R 8 632054 (F [2,3,42,47])),(8,9,R 9 5057535 N),(1,8,R 8 632054 (F [2,3,42,47])),(1,8,R 8 632694 (F [2,3,42,47])),(100,9,R 9 5061567 N),(700,9,R 9 5061567 N),(80,9,R 9 5057471 N),(20,9,R 9 5061623 N),(70,9,R 9 5060543 N),(9,9,R 9 5057471 N),(1,8,R 8 632054 (F [2,3,42,47])),(8,9,R 9 5057535 N),(1,8,R 8 632054 (F [2,3,42,47])),(1,8,R 8 632694 (F [2,3,42,47])),(10,9,R 9 5061567 N),(70,10,R 10 40459775 N),(8,9,R 9 5057471 N),(1,8,R 8 632566 (F [2,3,42,47])),(1,9,R 9 5057454 (F [2,3])),(7,9,R 9 5061567 N),(1,8,R 8 632054 (F [2,3,42,47])),(1,9,R 9 5061558 (F [3])),(1,9,R 9 5060534 (F [2,3])),(6,9,R 9 5061567 N),(1,8,R 8 632054 (F [2,3,42,47])),(1,9,R 9 5061614 (F [2,3])),(1,9,R 9 5057462 (F [2,3])),(1,9,R 9 5057462 (F [2,3,47])),(80000,10,R 10 40492543 N)] 9898878000 9898980000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_16 : PLift (items tier_T2a 13 [(9000,10,R 10 40459775 N),(900,9,R 9 5061631 N),(90,9,R 9 5061631 N),(9,9,R 9 5061631 N),(1,9,R 9 5056438 (F [3])),(8000,10,R 10 40492543 N),(900,9,R 9 5061631 N),(90,9,R 9 5061631 N),(9,9,R 9 5061631 N),(1,9,R 9 5056438 (F [3])),(800,10,R 10 40459775 N),(90,9,R 9 5061631 N),(9,9,R 9 5061631 N),(1,9,R 9 5056438 (F [3])),(80,10,R 10 40459775 N),(9,10,R 10 40459775 N),(1,9,R 9 5060534 (F [3])),(8,10,R 10 40459775 N),(1,9,R 9 5061558 (F [3])),(1,9,R 9 5057518 (F [2,3,5])),(400000,10,R 10 40492543 N),(100000,9,R 9 5060535 N),(60000,9,R 9 5061566 N),(40000,9,R 9 2960319 N),(70000,9,R 9 5057527 N),(30000,10,R 10 40459775 N),(70000,10,R 10 40493055 N),(9000,10,R 10 40493055 N),(900,10,R 10 40493055 N),(80,9,R 9 5061567 N),(10,10,R 10 40492543 N),(8,9,R 9 5061631 N),(1,9,R 9 5057454 (F [2,3])),(1,9,R 9 5061550 (F [2,3])),(10000,9,R 9 5061567 N),(9000,10,R 10 40493055 N),(900,10,R 10 40460287 N),(90,10,R 10 40459775 N)] 9898980000 9899799990 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_17 : PLift (items tier_T2a 13 [(9,10,R 10 40492543 N),(1,9,R 9 5060534 (F [2,3])),(60000,9,R 9 5057471 N),(8000,9,R 9 5061623 N),(2000,9,R 9 5056439 N),(8000,10,R 10 40493055 N),(900,10,R 10 40492543 N),(90,10,R 10 40492543 N),(9,10,R 10 40492543 N),(1,9,R 9 5057454 (F [2,3])),(1000,9,R 9 5061631 N),(7000,9,R 9 5061623 N),(800,9,R 9 5061559 N),(200,9,R 9 5060535 N),(800,9,R 9 5061631 N),(90,10,R 10 40459775 N),(9,10,R 10 40459775 N),(1,9,R 9 5056438 (F [3])),(100,9,R 9 5061623 N),(700,9,R 9 5061623 N),(80,9,R 9 5061559 N),(20,9,R 9 5060535 N),(80,10,R 10 40459775 N),(9,10,R 10 40459775 N),(1,9,R 9 5056438 (F [3])),(10,9,R 9 5061623 N),(70,9,R 9 5057471 N),(9,10,R 10 40492543 N),(1,8,R 8 632182 (F [2,3,42,47])),(8,10,R 10 40459775 N),(1,9,R 9 5060534 (F [3])),(1,9,R 9 5061614 (F [2,3])),(7,10,R 10 40460287 N),(1,8,R 8 632694 (F [2,3,42,47])),(1,9,R 9 5061494 (F [2,3])),(1,9,R 9 5057462 (F [2,3])),(8000,9,R 9 5061567 N),(800,9,R 9 5056439 N),(200,10,R 10 40493055 N),(800,9,R 9 5061567 N),(100,10,R 10 40493055 N)] 9899799990 9899899900 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_18 : PLift (items tier_T2a 13 [(80,9,R 9 5057471 N),(9,9,R 9 5057471 N),(1,9,R 9 5061614 (F [3])),(8,9,R 9 5057471 N),(1,9,R 9 5060534 (F [3])),(1,9,R 9 5061622 (F [3])),(50000,10,R 10 40493055 N),(6000,9,R 9 5057470 N),(4000,9,R 9 2960319 N),(7000,9,R 9 5057527 N),(3000,10,R 10 40459775 N),(7000,10,R 10 40493055 N),(900,10,R 10 40493055 N),(80,9,R 9 5061567 N),(10,10,R 10 40492543 N),(8,9,R 9 5061631 N),(1,9,R 9 5057454 (F [2,3])),(1,9,R 9 5061550 (F [2,3])),(1000,9,R 9 5061567 N),(900,10,R 10 40493055 N),(90,10,R 10 40492543 N),(9,10,R 10 40492543 N),(1,9,R 9 5061046 (F [2,3])),(6000,9,R 9 5057471 N),(800,9,R 9 5061623 N),(200,9,R 9 5056439 N),(800,10,R 10 40493055 N),(40,9,R 9 5061557 N),(50,10,R 10 40493055 N),(9,10,R 10 40492543 N),(1,9,R 9 5057454 (F [2,3])),(100,10,R 10 23682559 N),(700,9,R 9 5061623 N),(80,9,R 9 5061559 N),(20,9,R 9 5060535 N),(80,10,R 10 40459775 N),(9,10,R 10 40459775 N),(1,9,R 9 5060534 (F [3])),(10,9,R 9 5061623 N),(70,9,R 9 5057471 N)] 9899899900 9899988970 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_19 : PLift (items tier_T2a 13 [(9,10,R 10 40492543 N),(1,8,R 8 632694 (F [2,3,42,47])),(8,10,R 10 40459775 N),(1,9,R 9 5060534 (F [3])),(1,9,R 9 5061614 (F [2,3])),(7,10,R 10 40492543 N),(1,8,R 8 632694 (F [2,3,42,47])),(1,9,R 9 5061494 (F [2,3])),(1,9,R 9 5057462 (F [2,3])),(800,9,R 9 5061567 N),(100,10,R 10 40493055 N),(80,9,R 9 5061567 N),(10,10,R 10 40493055 N),(8,9,R 9 5061567 N),(1,9,R 9 5057462 (F [3])),(1,9,R 9 5057454 (F [2,3,5])),(5000,10,R 10 40460287 N),(600,9,R 9 5057470 N),(400,9,R 9 2960319 N),(700,9,R 9 5057527 N),(300,10,R 10 40459775 N),(700,10,R 10 40493055 N),(80,9,R 9 5061567 N),(10,10,R 10 40492543 N),(8,10,R 10 40459775 N),(1,9,R 9 5057454 (F [2,3])),(1,9,R 9 5057518 (F [2,3])),(100,9,R 9 5061567 N),(90,10,R 10 40493055 N),(9,10,R 10 40493055 N),(1,9,R 9 5057462 (F [2,3])),(600,9,R 9 5057471 N),(80,9,R 9 5061623 N),(20,9,R 9 5056439 N),(70,9,R 9 5057471 N),(9,9,R 9 5057471 N),(1,9,R 9 5056430 (F [2,3])),(8,9,R 9 5061567 N),(1,9,R 9 5056430 (F [2,3])),(1,9,R 9 5061550 (F [2,3])),(10,10,R 10 23682559 N),(70,9,R 9 5057471 N)] 9899988970 9899998870 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_20 : PLift (items tier_T2a 13 [(9,10,R 10 40492543 N),(1,9,R 9 5057462 (F [3])),(8,10,R 10 40459775 N),(1,9,R 9 5057462 (F [3])),(1,9,R 9 5061614 (F [2,3])),(7,10,R 10 40492543 N),(1,9,R 9 5057454 (F [2,3])),(1,9,R 9 5061494 (F [2,3])),(1,9,R 9 5057462 (F [2,3])),(80,9,R 9 5061567 N),(9,9,R 9 5057471 N),(1,8,R 8 632702 (F [2,3,5])),(8,9,R 9 5061567 N),(1,9,R 9 5057526 (F [3])),(1,9,R 9 5057454 (F [2,3,5])),(500,10,R 10 40460287 N),(60,9,R 9 5057470 N),(40,9,R 9 5061567 N),(70,9,R 9 5057527 N),(30,10,R 10 40492543 N),(60,9,R 9 5057471 N),(10,10,R 10 40459775 N),(8,10,R 10 40459775 N),(1,9,R 9 5057454 (F [2,3])),(1,9,R 9 5061614 (F [2,3])),(10,9,R 9 5061567 N),(8,9,R 9 5057471 N),(1,9,R 9 5056438 (F [2,3])),(1,9,R 9 5061558 (F [2,3])),(60,9,R 9 5061631 N),(9,10,R 10 40493055 N),(1,9,R 9 5057454 (F [2,3])),(7,9,R 9 5061631 N),(1,9,R 9 5061550 (F [2,3])),(1,9,R 9 5060534 (F [2,3])),(1,9,R 9 5061622 (F [2,3])),(7,10,R 10 40493055 N),(1,9,R 9 5057454 (F [2,3])),(1,9,R 9 5056438 (F [2,3])),(1,9,R 9 5057462 (F [2,3])),(8,9,R 9 5061567 N),(1,9,R 9 5060526 (F [2,3,5])),(1,9,R 9 5061614 (F [2,3,5])),(40,9,R 9 5061631 N),(10,9,R 9 5057463 N)] 9899998870 9899999950 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_21 : PLift (items tier_T2a 13 [(8,9,R 9 5061567 N),(1,9,R 9 5061614 (F [2,3])),(1,9,R 9 5060534 (F [2,3])),(7,9,R 9 5061623 N),(1,9,R 9 5057454 (F [2,3])),(1,9,R 9 5060534 (F [2,3])),(1,9,R 9 5061622 (F [2,3])),(6,9,R 9 5057535 N),(1,9,R 9 5061494 (F [2,3])),(1,9,R 9 5056438 (F [2,3])),(1,9,R 9 5061558 (F [2,3])),(1,9,R 9 5061630 (F [2,3])),(5,9,R 9 5057471 N),(1,9,R 9 5057454 (F [2,3])),(1,9,R 9 5056438 (F [2,3])),(1,9,R 9 5061622 (F [2,3])),(1,9,R 9 5057463 (F [2,3])),(1,9,R 9 5061567 (F [2,3])),(1,9,R 9 5061494 (F [2])),(1,9,R 9 5057462 (F [2])),(1,9,R 9 5057462 (F [2,3])),(1,9,R 9 5061558 (F [2,3])),(1,9,R 9 5060534 (F [2,3,30])),(1,9,R 9 5061630 (F [2,3])),(1,9,R 9 5057463 (F [2,3])),(1,9,R 9 5057471 (F [2,3,5])),(1,9,R 9 5061567 (F [2,3,4,5,12])),(1,9,R 9 5061567 (F [0,2,3,4,5,12,13,14,24,40])),(10000000,8,R 8 632685 N),(20000000,9,R 9 5061631 N),(10000000,9,R 9 5057535 N),(10000000,9,R 9 5057471 N),(6000000,9,R 9 5057471 N),(2000000,9,R 9 5061567 N),(1000000,9,R 9 5060535 N),(700000,9,R 9 5061567 N),(200000,10,R 10 40493055 N),(70000,9,R 9 5061567 N),(20000,9,R 9 5061631 N),(9000,10,R 10 40493055 N),(900,10,R 10 40493055 N),(90,10,R 10 40493055 N),(7,10,R 10 40492543 N),(1,9,R 9 5060543 (F [2,6]))] 9899999950 9959999998 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_22 : PLift (items tier_T2a 13 [(1,9,R 9 5061567 (F [2,6,7,9])),(1,9,R 9 5061567 (F [2,3,6,7,9])),(8000000,9,R 9 5061630 N),(2000000,9,R 9 5061567 N),(6000000,9,R 9 2964415 N),(2000000,10,R 10 40493055 N),(200000,8,R 8 632556 N),(800000,10,R 10 40493055 N),(200000,9,R 9 5061613 N),(600000,10,R 10 40493055 N),(100000,10,R 10 40493055 N),(70000,9,R 9 5061623 N),(10000,9,R 9 5061567 N),(10000,9,R 9 5061631 N),(8000,9,R 9 5061631 N),(1000,9,R 9 5061631 N),(800,9,R 9 5061631 N),(100,9,R 9 5061631 N),(80,9,R 9 5061631 N),(10,9,R 9 5061631 N),(8,9,R 9 5061631 N),(1,9,R 9 5061631 (F [1,3,6])),(1,9,R 9 2964415 (F [1,2,3,6,12])),(4000000,9,R 9 5061486 N),(3000000,9,R 9 2964407 N),(1000000,10,R 10 40493055 N),(900000,9,R 9 2964415 N),(90000,9,R 9 2964415 N),(2000,8,R 8 632557 N),(8000,10,R 10 40493055 N),(100000,8,R 8 632685 N),(700000,10,R 10 40493055 N),(80000,9,R 9 5061630 N),(20000,10,R 10 40493055 N),(80000,10,R 10 23715327 N),(10000,10,R 10 40493055 N),(8000,9,R 9 5061567 N),(1000,10,R 10 40493055 N),(800,9,R 9 5061567 N),(100,10,R 10 40493055 N)] 9959999998 9989999900 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_23 : PLift (items tier_T2a 13 [(80,9,R 9 5061567 N),(10,10,R 10 40493055 N),(8,9,R 9 2964479 N),(1,9,R 9 5061550 (F [2,3,5])),(1,9,R 9 5061558 (F [0,2,3,4,5,12,13])),(4000000,9,R 9 5061055 N),(1000000,9,R 9 5061110 N),(900000,10,R 10 40488959 N),(90000,9,R 9 5061119 N),(9000,9,R 9 5061119 N),(900,9,R 9 5061119 N),(90,9,R 9 5061119 N),(8,9,R 9 5061119 N),(1,9,R 9 5061055 (F [2,6])),(1,9,R 9 5061055 (F [2,6])),(1000000,9,R 9 2963903 N),(900000,9,R 9 5061119 N),(90000,9,R 9 5061119 N),(9000,9,R 9 5061567 N),(900,9,R 9 5061567 N),(90,9,R 9 5061567 N),(9,10,R 10 40488447 N),(1,9,R 9 5061119 (F [1,3,12])),(800000,9,R 9 5061111 N),(100000,9,R 9 5061111 N),(90000,9,R 9 5061119 N),(9000,9,R 9 5061119 N),(900,9,R 9 5061119 N),(90,9,R 9 5061119 N),(9,9,R 9 5061631 N),(1,9,R 9 5061559 (F [3,13])),(200000,9,R 9 5061614 N),(500000,10,R 10 40488959 N),(90000,9,R 9 2963903 N),(9000,9,R 9 2963903 N),(900,9,R 9 5061623 N),(90,9,R 9 5061623 N),(9,9,R 9 5061055 N),(1,9,R 9 5061119 (F [1,3])),(40000,8,R 8 370485 N),(50000,9,R 9 2963967 N),(9000,9,R 9 5061055 N),(900,9,R 9 5061055 N)] 9989999900 9999899900 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_24 : PLift (items tier_T2a 13 [(90,9,R 9 5061055 N),(9,9,R 9 5061567 N),(1,9,R 9 5061046 (F [2,3,12,13])),(70000,10,R 10 40492543 N),(9000,9,R 9 2963903 N),(900,9,R 9 2963903 N),(90,9,R 9 5061111 N),(9,9,R 9 5061055 N),(1,9,R 9 5061119 (F [1,3])),(4000,8,R 8 370485 N),(5000,9,R 9 2963967 N),(900,9,R 9 2963903 N),(90,9,R 9 5061055 N),(9,9,R 9 5061567 N),(1,9,R 9 5061046 (F [2,3,12,13])),(7000,10,R 10 40488447 N),(900,9,R 9 2963903 N),(90,9,R 9 2963903 N),(9,9,R 9 5061055 N),(1,9,R 9 5061119 (F [1,3])),(900,9,R 9 5061119 N),(90,9,R 9 2963903 N),(9,9,R 9 5061055 N),(1,9,R 9 5061046 (F [2,3,12,13])),(700,10,R 10 40488447 N),(90,9,R 9 2963903 N),(9,9,R 9 5061119 N),(1,9,R 9 5061119 (F [1,3])),(90,9,R 9 5061119 N),(9,9,R 9 2963967 N),(1,9,R 9 5061046 (F [2,3,12,13])),(70,10,R 10 40488447 N),(9,9,R 9 5061119 N),(1,9,R 9 5061119 (F [1,3])),(9,10,R 10 23711743 N),(1,9,R 9 5061102 (F [0,2,3,5,12,13])),(6,9,R 9 5061119 N),(1,9,R 9 2963967 (F [1,2,3,6])),(1,9,R 9 5061119 (F [1,2,3,6])),(1,9,R 9 5061103 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,23,25,26,27,33]))] 9999899900 9999999999 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert13_T2a_25 : PLift (items tier_T2a 13 [(1,9,R 9 2963903 (F [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,23,25,26,27,28,33,39,40,46]))] 9999999999 10000000000 = true) := ⟨by decide +kernel⟩
theorem cov13_T1 : Cov tier_T1 13 1000 (10 ^ (13 - 2)) := (items_sound valid_T1 bnds_T1 _ _ _ cert13_T1_0.down) |>.join (items_sound valid_T1 bnds_T1 _ _ _ cert13_T1_1.down) |>.join (items_sound valid_T1 bnds_T1 _ _ _ cert13_T1_2.down) |>.join (items_sound valid_T1 bnds_T1 _ _ _ cert13_T1_3.down) |>.join (items_sound valid_T1 bnds_T1 _ _ _ cert13_T1_4.down) |>.join (items_sound valid_T1 bnds_T1 _ _ _ cert13_T1_5.down) |>.join (items_sound valid_T1 bnds_T1 _ _ _ cert13_T1_6.down) |>.join (items_sound valid_T1 bnds_T1 _ _ _ cert13_T1_7.down) |>.join (items_sound valid_T1 bnds_T1 _ _ _ cert13_T1_8.down) |>.join (items_sound valid_T1 bnds_T1 _ _ _ cert13_T1_9.down) |>.join (items_sound valid_T1 bnds_T1 _ _ _ cert13_T1_10.down) |>.join (items_sound valid_T1 bnds_T1 _ _ _ cert13_T1_11.down) |>.join (items_sound valid_T1 bnds_T1 _ _ _ cert13_T1_12.down) |>.join (items_sound valid_T1 bnds_T1 _ _ _ cert13_T1_13.down)
theorem cov13_T2b : Cov tier_T2b 13 100 (10 ^ (13 - 3)) := (items_sound valid_T2b bnds_T2b _ _ _ cert13_T2b_0.down)
theorem cov13_T2a : Cov tier_T2a 13 100 (10 ^ (13 - 3)) := (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_0.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_1.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_2.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_3.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_4.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_5.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_6.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_7.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_8.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_9.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_10.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_11.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_12.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_13.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_14.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_15.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_16.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_17.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_18.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_19.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_20.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_21.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_22.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_23.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_24.down) |>.join (items_sound valid_T2a bnds_T2a _ _ _ cert13_T2a_25.down)
theorem partD : ∀ m : ℕ, 0 < m → m < 10 ^ 13 - 4 → m % 1000 ∉ ([576, 596, 688, 696, 768, 776, 788, 796, 798, 888, 896, 898, 968, 976, 978, 984, 988, 992, 996, 998] : List ℕ) → m % 1000 ∉ ([176, 192, 288, 296, 336, 352, 368, 376, 384, 388, 392, 396, 456, 488, 496, 528, 536, 552, 556, 568, 578, 584, 588, 592, 598, 648, 656, 664, 668, 676, 698, 728, 736, 744, 748, 752, 756, 758, 778, 784, 792, 794, 848, 856, 864, 868, 872, 876, 878, 912, 928, 936, 944, 948, 952, 956, 958, 974, 986, 994] : List ℕ) →
    digitProductSum m < 94 * 9 ^ 11 := by
  intro m mp hlt h20 h60
  by_cases hs : m < 10 ^ 5
  · exact tiny_bound (k := 13) (by norm_num) mp hs
  have e5 : (10 : ℕ) ^ 5 = 100000 := by norm_num
  have e13 : (10 : ℕ) ^ 13 - 4 = 9999999999996 := by norm_num
  rw [e5] at hs
  have e10 : (10 : ℕ) ^ (13 - 3) = 10000000000 := by norm_num
  have e11 : (10 : ℕ) ^ (13 - 2) = 100000000000 := by norm_num
  have hlt' := hlt
  rw [e13] at hlt'
  have part := partD_chk.down
  have hM1 : tier_T1.M = 100 := by decide
  have hM2b : tier_T2b.M = 1000 := by decide
  have hM2a : tier_T2a.M = 1000 := by decide
  rcases part (m % 1000) (Nat.mod_lt m (by decide)) with h | h | h1 | h2b | h2a
  · exact absurd h h20
  · exact absurd h h60
  · rw [Nat.mod_mod_of_dvd m (by decide : 100 ∣ 1000)] at h1
    exact cov13_T1 m (by rw [hM1]; omega) (by rw [hM1, e11]; omega) hlt (by rwa [hM1])
  · exact cov13_T2b m (by rw [hM2b]; omega) (by rw [hM2b, e10]; omega) hlt (by rwa [hM2b])
  · exact cov13_T2a m (by rw [hM2a]; omega) (by rw [hM2a, e10]; omega) hlt (by rwa [hM2a])
end A093C
open A093C
theorem OMA.solution : OMA.R_oeis_a093811_R2_H3_R2_H1_R1_H3_R1_H2_R1.H4 := partD
