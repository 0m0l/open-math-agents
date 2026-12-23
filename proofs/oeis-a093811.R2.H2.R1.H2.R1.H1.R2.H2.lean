import OMAReductions.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R2

/-! For 9 <= K <= 11 the number 10^K-4 is a record of the divisor digit-product sum. The divisors n, n/2, n/4 of n = 10^K-4 give at
least 94*9^(K-2); every smaller number stays below that. The numbers are sorted by their last two or three digits (five tiers of residues,
one 48-bit lane per residue). For an interval of leading parts the sum over the cofactors q is bounded segment by segment, and the
certificates below say how fine each segment is cut; the remaining exceptional numbers are bounded from their factorisation. -/
-- Source: the tier tables, the cap functions, the spaced tail bound and their proofs are copied from the merged proof of
-- Source: oeis-a093811.R1.H3.R1.H1.R1.H3 by @huynd2210 (records at 10^k-2, k = 9..12), with ten residues moved between two tiers.
-- Credit: @huynd2210
-- New here: the evaluators, the fixed partitions of the cofactors, the certificate trees, the bound for exceptional numbers, the certificates.
-- Source: the same proof as that of oeis-a093811.R2.H3.R2.H1.R1.H2 (same statement); only the import and the target differ.
-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-6)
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
def B48 : ℕ := 0x1000000000000
theorem B48_eq : B48 = 2 ^ 48 := by decide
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
    (packDigits B48 c 0 L).testBit (48 * j + 47) = decide (2 ^ 47 ≤ c j) := by
  have h := unpack_digit (B := B48) (by decide) c j 0 L hj (by simpa using hc)
  rw [zero_add] at h
  have hB : B48 = 2 ^ 48 := B48_eq
  have h2 : (packDigits B48 c 0 L).testBit (48 * j + 47) = (c j).testBit 47 := by
    rw [← h, hB, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [Nat.add_comm]
  rw [h2]
  have h3 := hc j hj
  rw [hB] at h3
  by_cases h4 : 2 ^ 47 ≤ c j
  · rw [decide_eq_true h4]
    exact Nat.testBit_eq_decide_div_mod_eq ▸ (by
      have : c j / 140737488355328 = 1 := by omega
      simp [this])
  · rw [decide_eq_false h4]
    exact Nat.testBit_lt_two_pow (by omega)
def ones (L : ℕ) : ℕ := packDigits B48 (fun _ => 1) 0 L
/-- bit 48 * j + 47 is set when lane j of acc is at least 2^47 - b -/
noncomputable def flags (L b acc : ℕ) : ℕ :=
  Nat.land (Nat.add acc (Nat.mul b (ones L))) (Nat.mul 140737488355328 (ones L))
theorem flags_bit {L b : ℕ} (f : ℕ → ℕ) (hf : ∀ j < L, f j < 2 ^ 47) (hb : b ≤ 2 ^ 47) {j : ℕ} (hj : j < L)
    (h : (flags L b (packDigits B48 f 0 L)).testBit (48 * j + 47) = false) : f j + b < 2 ^ 47 := by
  have e1 : packDigits B48 f 0 L + b * ones L = packDigits B48 (fun j => f j + b) 0 L := by
    simp only [ones, packDigits_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 : 140737488355328 * ones L = packDigits B48 (fun _ => 2 ^ 47) 0 L := by
    simp only [ones, packDigits_sum, mul_sum]
    exact sum_congr rfl fun i _ => by norm_num
  change (Nat.land (packDigits B48 f 0 L + b * ones L) (140737488355328 * ones L)).testBit _ = false at h
  rw [e1, e2] at h
  change ((_ &&& _ : ℕ)).testBit _ = false at h
  rw [Nat.testBit_land, lane_bit _ (fun i hi => by have := hf i hi; rw [B48_eq]; omega) hj,
    lane_bit _ (fun i _ => by rw [B48_eq]; norm_num) hj] at h
  simp at h
  omega
theorem inv_small {T : KnotTier} (V : ValidTier T) {lo hi H Q acc : ℕ} (S : Bnds T)
    (h : Inv T lo hi H Q 0 acc) (hQ : Q ≤ 2 ^ 20) (hroom : 9 ^ T.w * (80 * H + 5 * 2 ^ 20) < 2 ^ 47) :
    ∃ f : ℕ → ℕ, acc = packDigits B48 f 0 T.L ∧ (∀ j < T.L, f j < 2 ^ 47) ∧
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
  | exc (e : List (ℕ × List ℕ)) : Tr
  | run (n gs : ℕ) (t : Tr) : Tr
  | cut (w : ℕ) (l r : Tr) : Tr
noncomputable def maskE (e : List (ℕ × List ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.lor (Nat.pow 2 (Nat.add (Nat.mul 48 x.1) 47)) ih) e
noncomputable def excs (T : KnotTier) (lim Bud lo : ℕ) (e : List (ℕ × List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => band (fB (Nat.add (Nat.mul lo T.M) (T.xs.getD x.1 0))
    fun n => Bool.rec (motive := fun _ => Bool) (excOne Bud n x.2) true (Nat.ble lim n)) ih) e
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
theorem maskE_bit {j : ℕ} : ∀ e : List (ℕ × List ℕ), (maskE e).testBit (48 * j + 47) = true → ∃ x ∈ e, x.1 = j
  | [], h => by change (0 : ℕ).testBit _ = true at h; simp at h
  | x :: e, h => by
    change (2 ^ (48 * x.1 + 47) ||| maskE e : ℕ).testBit _ = true at h
    rw [Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_two_pow] at h
      exact ⟨x, by simp, by have := of_decide_eq_true h; omega⟩
    · obtain ⟨y, hy, e'⟩ := maskE_bit e h
      exact ⟨y, by simp [hy], e'⟩
theorem excs_sound {T : KnotTier} {lim Bud lo : ℕ} : ∀ e : List (ℕ × List ℕ), excs T lim Bud lo e = true →
    ∀ x ∈ e, lo * T.M + T.xs.getD x.1 0 < lim → digitProductSum (lo * T.M + T.xs.getD x.1 0) < Bud
  | [], _ => by simp
  | y :: e, h => by
    change band (fB (lo * T.M + T.xs.getD y.1 0) _) (excs T lim Bud lo e) = true at h
    rw [band_eq, Bool.and_eq_true, fB_eq] at h
    intro x hx hlt
    rcases List.mem_cons.mp hx with rfl | hx
    · have h1 := h.1
      cases c : Nat.ble lim (lo * T.M + T.xs.getD x.1 0)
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
    (hQ : Q ≤ 2 ^ 20) (hroom : 9 ^ T.w * (80 * H + 5 * 2 ^ 20) < 2 ^ 47) (hb : b = 2 ^ 47 - (Bud - tl))
    (hj : j < T.L) (hx : n % T.M = T.xs.getD j 0) (hlim : n < lim)
    (htail : digitProductSum n ≤ (∑ q ∈ Ico 1 Q, dp ((n / T.M) / q) * T.cap (q % T.M) (T.xs.getD j 0)) + tl) :
    ∀ (t : Tr) (lo stop i acc : ℕ), i ≤ 12 → stop - 1 ≤ H → lo ≤ n / T.M → n / T.M < stop →
      Inv T lo (stop - 1) H Q i acc → chk T b lim Bud t lo stop i acc = true → digitProductSum n < Bud := by
  have fin {lo stop acc : ℕ} (h1 : lo ≤ n / T.M) (h2 : n / T.M < stop) (hI : Inv T lo (stop - 1) H Q 0 acc)
      (hf : (flags T.L b acc).testBit (48 * j + 47) = false) : digitProductSum n < Bud := by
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
    cases c : (flags T.L b acc).testBit (48 * j + 47)
    · exact fin h1 h2 hI c
    · rw [a3] at c
      obtain ⟨x, hxe, hxj⟩ := maskE_bit e c
      have hz : n / T.M = lo := by omega
      have hn : lo * T.M + T.xs.getD x.1 0 = n := by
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
      (band (Nat.blt (Nat.mul (Nat.pow 9 T.w) (Nat.add (Nat.mul 80 (Nat.sub stop 1)) 5242880)) 140737488355328)
        (fB (spacedTail (Nat.mul lo T.M) (Nat.sub (Nat.mul stop T.M) 1) Q) fun tl => fB (Nat.mul 94 (Nat.pow 9 (Nat.sub K 2)))
          fun Bud => fB (Nat.sub 140737488355328 (Nat.sub Bud tl)) fun b => fB (Nat.sub (Nat.pow 10 K) 4) fun lim =>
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
/-- lanes of W bits to lanes of 48 bits, halving the blocks: 2^k lanes per block -/
noncomputable def lom (W k : ℕ) : ℕ := Nat.mul (Nat.sub (Nat.pow 2 (Nat.mul W (Nat.pow 2 k))) 1)
  (Nat.div (Nat.sub (Nat.pow 2 12288) 1) (Nat.sub (Nat.pow 2 (Nat.mul 96 (Nat.pow 2 k))) 1))
noncomputable def spread (W n x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun k ih x => fN (Nat.land x (lom W k)) fun l =>
      fN (Nat.add l (Nat.mul (Nat.sub x l) (Nat.pow 2 (Nat.mul (Nat.sub 48 W) (Nat.pow 2 k))))) ih) n x

def xs_T1 : List ℕ := [0,1,3,5,7,9,10,11,13,15,17,19,20,21,23,25,27,29,30,31,33,35,37,39,40,41,43,45,47,49,50,51,53,55,57,59,60,61,63,65,67,69,70,71,73,75,77,79,80,81,83,85,87,89,90,91,93,95,97,99]
def knot_T1 (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0x64188601785c1685815854148501384c1284811844108400f83c0e8380d8340c8300b82c0a82809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 (Nat.mul 10 i)) 1024
def ceilKnot_T1 (r : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0x464545444443434242414140403f3f3e3e3d3d3c3c3b3b3a3a39393838373736363535343433333232313130302f2f2e2e2d2d2c2c2b2b2a2a29292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 (Nat.mul 8 r)) 256
def packed_T1 : ℕ := 0x708e126c384709321c23849b0e11c25ce708e12b8b84709321c23849b0e11c25ce708e126c384709145c23849b0e11c25ce708e126c384709321c2384ae2e11c25ce708e126c384709321c23849b0e11c2489708e126c3847092bdc1b819a6df5bddce704dfab3b766e52a9c0b7b992dbdb4dce700de2623686c10b9bfb7597ed85abdce6fcdca5d35a69d281beb6fa9cd4da2dce6f8db25834c67926dbdb69956d1599c896b4e1264b4e7092bdb737a9a6d89b35b5704deaa23766cd2a9a837a96acc1b35a66c8dc25fb446910b9bc37092ed61a45b068cdc250b12691281ad366a88c99955a16dcd9a41b3a65526d9e36691abd1954666b4e1260b4e7091ddb737a976d89b3595704dea8e3766cd185a837a8facc1b35666c8dc23bb4469102dbc37091cd61a459e68cdc24331269113dad366a2ec999556b6dcd9a2233a6550d59e366878bd19546669cdca5e34e6991ddacb4d94ed7dafd77704cca7cb70695185a3b718fac9d9ad4d6a4d323434269102daeb318e0d4d99d71680dc22cb0a63d13da5b4ba1ac9575d436accc215b366390d59cb15828bb583c4360cd22543486991b98d32a930d71ab565698c5a77b706851198d35c8f0c319752965ccfa3432a684f79a132a886cf99753b65cdc218af8635041a130c9d4c59744fb6acbe206b2a634f91742e47f6b91834435facce47b336871b98d3128f4d01a253d696bee6634d64f1198c35c8a0b89854fc656cee1daf962af799f324886c197c522652d9e162b95b70419e3009c0c59504dd69eba5ff323592f91702d27ceb5983420598cc233b186511417f3128c2d019953d688bd26130e63d06570358846af9854fc610cea0eaf0600eed9831c868af9765225d4d8a1628c5b0fdd892fe97ac11444dd674b81f52d2574ef1702cc7c4a8180420598cc217b186510b17f3128b2d01994d0688bd24ab0e63d025703587b6af9854a8610cea02af0600eed9831c7eaaf9764da5d4d8a11a8c5b0ebd892fe92ac11444b2674b81ccad2574e31702cc78ea81803fd57ac0e08b115eeffd732ca858d01994d0682bae45b0b612f856a334784ae1704a85e6bedeeae7582e619831c7e0af16f4da5c2d1e07a8756ae45802c88e4bf1284b263ea3dccad1566dcd6d2ba770a71723fd4fcbb9f23025ecffd582bc808cd19949a628b9234302600f8558334748ac96c4695b0af1e22e4574e618f2e47b8af16c4925b0c5a0026c560e458029e8d0b912646159c9b1ca2bc560dcd4929e770a29713d04ecb89f22d85c8f9953aad7fec0d8bc9a628b4a2f2ca5b8f0d57b1f72a9cd55c695aca91d82e4508dd58dac9786ad54cc925a8c59f125e4d0da57da9b88ab3cfdc61590999b62a0560d1945a9571699d6cbd047cb71eaad8598f99422aa7feb118448160cb4a1daa65acf0d383187029a948441558a81d5a9c4e4dd5832c8736a21484745a8c39e4a4c4d0da5652968769f8f34345589919fa6a548d194228c6da9316b3ad47cb71eaad8598ef9422aa7feb118448160cb49f9aa65acea9383187029a948441558a81d5a9c4e4c29832c8736a21484745a8c39e4a4c4d0cf1652967d49f8f34345589919fa6a548ca14228c6da9316b36d458a51e82d4544ef934aa17d6af564c63600ab9e82a6590ea930ad970299d36c28528a81ce296474c2981aad6fa9fd44c47590b61ce24a498cf15aa457c09e4dac0c55894993262548ca13da5f68a92d60b4a3eca51de2bc540dfd1e2627b8aa16443f5b89d9e3294590e85232a86f8961323e05049d9ce28a464b757d28a6a09d941435590af1ba24448cbad3223077a9d8d83d64c891184262540c351e2586588c15f34a3dea45d1a7d50adfd1a25c77caa1524175a69b5d1a8d536e852329c6a8929173b350299db7a753e6b757c2786a09691d41c58aa9db7a213eabad30218766930d83b84be8a57ca3152ec351b2586307e156327360a21bda3e4e0d850525674aa114c41757c9a9cca84530dd12329c64e8090b3b34a0981a8a483c8ae96e2746829211a41c57ca99b79d03b4b4914210720858cf3b847889172a1651cb95142566267e156327360a21b1a3e4e0cc5052566baa114c3d857c9a9b6284530cb12329c63e8090b3754a09818ca483c8ae96e27464c9211a3be57ca998f1d03b4b09142106d0858cf35f4788916e21651cb05142565a87e1563043369fda2a3d49ac1105232660a01303d856a8adb127d522c111a29c60c808fd37546a91578a45366a5d6b23e6429091a3be55e955851c738aa91081fe68a850ba35f4727dd6e21149eaa10e20e58a7c14f3042dc9398c23a494c10f3208610a012f3905348219fa62520c11112805d07a8fd33f4588c16c230354a5d6b23061a8c11636d4bc9397d9b837ca90e41fe676820b73203f46e16ba08494aa0f31d658a7a94d2d72d08d98c22c44cbacef9ed6069ad18b905248219aa464b4b990ca7d5b271cddb3f4588a9622062c49d16aa275e87fcedb6d4b89096e98037c9f0e29ef630724b2b203ec69957a084709ecf09c153078d3fad72d08d184a08428bacd71e4606989143774ec809891fe4b4b990927a58a668d33173e88a95f9f42ac9d1592205986b8ec34f49c8f96214a34c9f0c31ee61c6b8ab2f3398679412084649ece61bc4f4691322b42d08d160a084289ecd71e4596989143414ec809751fe4b4aa50927a55a668d33053e88a95b9f42ac945592204f66b8ec30f49c8f94294a34c87cc31ee5c26b8ab2d339867933a08464934e61bc4e2691322b42a08415e2003f09ecd59a556e984fbb234d4809639fa4b4aa4fea5f55a64cc8aec3e87d1541f4258945549cf4ba6acccae24788b12c14433087cb59c15ae69499aab38c559272063f4934de9b349267d2ea912587d1541f43e89ecc8190550960fa3234b07d15e9f44b0aa4fa258550640c82ec3e87d1541f42588012c190460640c82e23e87d11812c32087c96190568640962ab3204b1181f43e8934c81904606412c24924e795479d138e9ecc517e5148b8df2fb4a277d4d1c3432aa4f6240500560a42bf3d67653d9b51b68012c190460640c82c93e67c51592530e87c9518a5546088d28d31a48d109df3b2934c61844385d11a226240781339c8370974a917c4e2798dc2fb45c759481963fc9f0ef23a4a65189b2bf3587592e9641a477517190442568c82c93bc7a91590a2e48189518650e6088728d2b8489069a03ac894b817c42e5410e2262407812f1c8370934a917c4ac798dc2ae45c759319963fc930ef23a4285189b261358759061641a477517190432568c828f3bc7a90990a2e4788951864be6088723e2b8488ea9a03ac774b817c39e5410e20320a685201c3346880a617c452778c72ae43e6ed2c99537e890e32043f650894261352614f215d15e6e91117e428568ac28f3926f4ff9072d67109513e4785f07923e2a6464ea99734a710af1583805390e2031d4669099ae33c8809d17c402730c526f42c5f11b186378890e31cc3ba4d8932102b0550e595415c6e8ed154400550ac259314668f81042c47107a1224645f0751f624c410e817c33c7109d14a3804d90b1d61cc651099762d08809a9733f8634a5a6f4205c1161862e8890df9bd39c4bc6aa102a0508db94615c6e8e893f3ce4fca7a59314608e90e82a07107990741e564679f6248410d41522f47109b947326414f49d61cc651099762d081c9a9733f8634a5a6f4205c1161862e8818df9bd39c4bc6aa102a0508db94615c65ce893f3ce4fca7a59314608e90e82a06707990741e564679f6248410d41522f465c9b947326414f49d61b06310212e2b881c7b16e3f8580a426f3cc5b9049742b8818d51b4374378632102a04f0d911015065cd013c37e4909a2592dc608dc8e827c6707610040a468631f61d8400bd92e2f465c8a1462ea3f0ea1d61b06310212e2b881c7b16e3f8580a42563cc5b9049742b8818d51b4374378631e82a04f0d911015065cd013c37e4909a23b2dc608dc8e827c6707610040a468631c91d8400bd92e2f465c8a1462ea3f0ea1b31b0630e292e2b878c7b16e3e6580a42163cc5b8f09742b87d8d51b42d2378631b22a04f0cb91015065cd013c30e4909a21b2dc608d88e827c550761003b0468631b71d84009992e2f459c8a1462ba3f0ea1b31b0630e292e2b86ec7b16e3e6580a42163cc5b8f09742b8774d51b42d2378631b22a04f0cb9101505d0d013c30e4909a21b2dc608d88e827c49c761003b0468631b71d84009992e2f45248a1462ba3f0ea1b31b0630e012c29c6ec769533be56c92a163a84e0df16c248774c79632d23745f9b22944a8c410c1185d0c890f2d247481a1b2ac4e8c20e827c49c748f739c45c589b71c03708d1282a05247f90726a3ccca9b31b0630e012c29c6ec769533be56c929f83a84e0df16c248774c79632d23745f9992944a8c410c1185d0c890f2d2474819ee2ac4e8c20e827c49c748f739c45c5898f1c03708d1282a05247f90726a3ccca99018c550d612c2906ec721223a0500901f83a8438da1542407749f1402c83205e199204438c40fa1145d0a90fa278438811ee2404b0ae0dc27c49c5e0f03564385418f1783707e122290524720c82383c0c719018c550d612c290680721223a0500901c23a8438da1542406309f1402c83205e187204438c40fa11451ca90fa278438811a62404b0ae0dc27c4785e0f03564385416b1783707e122290428720c82383c0c71901864e4c9925212680701223644c86c1c239e42cc893f19e6309c13a2782b05e1871f6414ad8d710251ca50ee278390781a622e474ab8ab2464785e0de3423584216b17631c768e3236428710b02103c0ac1901864e4c9925212680701223644c86c19a39e42cc893f19e6309c13a2782b05e15a1f6414ad8d710251ca50ee2783907818d22e474ab8ab2464785e0de3423584214d17631c768e3236428710b02103c0ac16d15c4e0b58f82006807011a3324806c19a33c418c38ee1746308e13821e1d85815a1e83f09e8bc0fc51c890e825a3906c18d1e8468ab86c228478570de2fc2c83f14d0f83006c8da2004285c0ac2062a0a316d15c4e0b58f82006087011a3324806c19a33c418c38ee17457c8e13821e1d85815a1e83f09e8bc0fc490890e825a3906c18d1e8468ab86c228414570de2fc2c83f14d0f83006c8da2003885c0ac2062a0a316d15c4e0b58f82006087011a3324806c19a33c4189b0ee17457c8e13821e1d85815a1e83f09e8bc0fc370890e825a3906c18d1e8468ab86c228414570de26c2c83f14d0f83006c8da2003885c0ac2062a0a312d15c4e0b58f82006087011a3324806c16d33c4189b0ee17457c8e13821e1d85813c1e83f09e8bc0fc370890e825a3906c1651e8468ab86c228414570de26c2c83f1340f83006c8da2003885c0ac2062a0a310a156474a68ef1f26086a0e42d84785e16d3122d4960e911257c8e1261ec1b85813c1d633c8a8bb0d2370800a0250380571651b2444a18651aa414540ba2262c8381340da2046c8d71ba388500ac1e82888710a156474a68ef1f25546a0e42d84785e16d3122d4960e91124dc8e1261ec1b85813c1d633c8a8bb0d22e4800a0250380571651b2444a18651aa39c540ba2262c8381340da2046c8d71ba324500ac1e82888710a1443e8900e61e45546a0c82884605b16d270280848e61084dc6a1181b01b85613c1583207e0a00cc2e4650a0228320561651583489a0501a839c42082212280381340a41406a0c81a8324470821e82588310a1443e8900e61e45546a0c82884605b11c270280848e61084dc6a1181b01b8560f41583207e0a00cc2e4650a0228320561261583489a0501a839c42082212280380fe0a41406a0c81a8324470821e8258830dd1403a0900ca154554688b327e3d43291c2682207f8bc1084dc678fd1920f4518f414c320740680a82e46189d1f6224489261483308b05016039c3d8791cc264218fe0a4110560ba13c3244687318e204638dd1403a0900ca1544f0688b327e3d43291c2682207f8bc108464678fd1920f4518f414c320740680a82586189d1f6224489261483308b0501602fc3d8791cc264218fe0a4110560ba13c2704687318e204638dd108390888b81484f0650b227e2902511c1f82006e0860e4464560f816a0884d0f4130318718680a8258420941a61283e1260f43187e82c1482fc330761b8240200fe0a41103f87210c2702e06c1521505c0dd108390888b81484f0650b227e290251031f82006e0860e4464560f816a0884d0cc130318718680a8258420941a61283e1080f43187e82c1482fc330761b8240200d10a41103f87210c2702e06c1521505c0ba1083907b0b8148430650b21dc290250f11f82005a0860e4344560f81580884d0ac130318520680a8258420941761283e0d20f43185a82c1482bc3307615e240200910a41103b87210c1e02e06c0e21505c0ba1083907b0b8148390650b21dc290250f11f82005a0860e42e0560f81580884d0ac130318520680a81cc420941761283e0d20f43185a82c1482083307615e240200910a41103b87210c1682e06c0e21505c0ba0fc2b8788b21483905d8611b426c1a8f11c81b8488840902e0548cb1580742d8ac1181f84a86008c1cc3788b13a1242c8d20f4288440280d82082e83714a2241c8910801102f0720d416820851092144438ba0fc2b8788b21483905d8611b426c1a8d31c81b8488840902e0548cb1580742d8931181f84a86008c1cc3788b13a1242c8a50f4288440280d82082e83714a2241c8690801102f0720d416820851092144438970fc2806e8a01383903505a196230170d31381b8438780842e03508c14e0502b0930ac1184a85a0841cc2105a0e01182b0a50ac1e0300280d4208210141041b81c06905c0a02005a0d41681c03c0600f03f0970fc2806e8a013824c3505a1962301708b1381b8438780841e43508c14e0502b05d0ac1184a85a0841182105a0e01182b0810ac1e0300280d419c210141041b81c05705c0a02005a0d41441c03c0600f03f0970fa25c6206f09624c3404e15a1501708b13217c320390721e43307a0fe0502205d0a20c43405304e1181e0420e00e01908109e1742d81307a19c1d0140f01480105704a094188370561441c0360380481b0970fa25c6206f09624c3404e15a1501706313217c320390721e43307a0fe050220300a20c43405304e1181e0420e00e01906809e1742d81307a19c1d0140f01480103904a094188370561441c0360380481b0740b42404e01e09024c2d04a1280780b0630b41782d01e0541e41e0720a40501f0300780b0250140181181e0400c20501006803c1502d80a06819c0f00e0aa0280103903c0880e80a02c1440003602e000150740b42404e01e0901d42d04a1280780b0630b41782d01e0541301e0720a40501f0300780b02501401808c1e0400c20501006803c1502d80a0681380f00e0aa0280103903c0880e80a02c0a40003602e000150740b42402581e0900b42d04a0aa0780b02d0b41781681e0540a01e07206e0501f01e0780b02081401808c1e0400320501002803c1501180a0680780f00e05a0280101903c0880280a02c0640003601e000150740b42402581e0900b42d04a0aa0780b0000b41781681e0540a01e07206e0501f0000780b02081401808c1e0400320501000003c1501180a0680780f00e05a0280100003c0880280a02c0640003601e000150510a20fc1681b0120b4240380500600400007e0c41181500e0a01b02a03c0480300005a08c0c80f00a08c1201c02803002000036054078090060780900e0140180100001201c0280300206400000000000000510a20fc1681b012000240380500600400007e0c41181500e0001b02a03c0480300005a08c0c80f00a0001201c02803002000036054078090060000900e0140180100001201c028030020000000000000000051000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def cum_T1 (i : ℕ) : ℕ := spread 11 8 (Nat.mod (Nat.shiftRight packed_T1 (Nat.mul 660 i)) (Nat.pow 2 660))
noncomputable def tier_T1 : KnotTier := ⟨2,70,60,xs_T1,knot_T1,ceilKnot_T1,cum_T1,cap2WithInv inv1000 inv125⟩
def xs_T2b : List ℕ := [338,718,194,386,708,474,452,508,518,444,92,178,926,354,534,158,546,236,466,308,252,334,714,654,68,28,914,108,278,646,782,174,294,36,258,882,366,638,962,52,138,812,44,286,682,154,274,454,514,84,438,834,346,12,582,4,318,726,446,212,186,862,762,804,612,526,634,662,204,826,118,922,134,266,166,382,942,314,818,114,238,362,626,722,562,482,246,94,146,98,74,254,742,434,326,842,262,622,822,814,542,706,462,322,522,506,426,618,906,58,78,282,226,126,414,614,62,86,422,902,642,82,234,306,182,342,22,802,122,202,218,162,214,34,142,418,38,46,66,502,54,2,102,442,606,242,106,302,222,14,602,702,206,406,6,42,402,26,18,806]
def knot_T2b (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0xfa384c82bc961f46412c320640c81e0500f0300a0240801c060140400c0200400 (Nat.mul 10 i)) 1024
def ceilKnot_T2b (r : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0x191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181818181717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171716161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141413131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010100f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0e0e0d0d0d0d0d0c0c0c0b0b0a09080706050403020100 (Nat.mul 8 r)) 256
def packed_T2b : ℕ := 0x8e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e624731239891cc48e6247312398979948e624731239897994bcca4731239891cc4bcca4731239891cc4bcca47312f3291cc48e6247312f3291cc48e624731239891cc48e625e652f3291cc4bcca4731239891cc48e6247312f3291cc48e624731239891cc4bcca47312f32979948e624731239897994bcca47312f3291cc48e624731239891cc48e625e652f3291cc4bcca5e652398979948e624731239891cc47e253e275f8e500817d363e9f9fd7701bd7f0bc1051f620fa817e5a3f275f097035c7c98bdc8e085afa3a7dc43d799f8a2fc157f50c0a71f446feee7e7e4018e097cfa2b843a3fbea03dafc9180e03db95f72afed67fbd40a4a034affa3819840339f91306097e953e4ddf1f501c07febc0336096702877c3ebe55206f1043b7e504235e06c901a181193faa9fa3703737d813f949ffcd00ab7e393efc9ffd700c6822ec050209530377805b40c92098309bd810740ccdf2d4fbb880884056a07814d987ebec0cf6031d4edca9bbc0572050f010ba8cb406c1f5e8fe4ea89cc1f5a9efd00ab7dc83f966a0570462821fc1505fc2f00d17e73548daa8e703bea74b41205eefd00188090c0faaa150fac97e603fa65fc59040ea70b3f9caa5d14faa8189bfff612794e39aa663fe6ea946fdef8254c0986072902e77f13d2e5aa2850560a99d54afa00fb571b7e5ac0f0e0765019870b4b657dbd96dadb715837f01c6a6e5f1712b38f71be40d955707eb730dcb1ee8a36e9eb7f09c9fce06a713cb7ce5c6e2def07105b9309c278e38a6f91393d1ccfee2ce746e38891bd2cd9cd7172b79edbf98e49f76c138e6dcf5ce7f6748b39685c2e6e579712636ea1b98ae5977268b8d25cf0ce44a6bb0b6c49cc96e2b570d7bb7d5cc0eea85747ab8861c9d0df316fb337961b462e26870f337d0dc006e1cf75e03933dd2c6ea4470e93b785ccb4edd2713cb8785bc88da16746bb855dcd69281371f5badb9cd732aa596e8b7649c330e4079647b9bc1c21edc7a971fba9b25a90e1a57181b9bde55c6e83f7424ba161c034ebb170df4bb065ef0e7c49593baca9b3f4dd1372a23b376544ae07970d7b8c29c354df8193bdb834e5b3127da73c5b8749cfc12a0a97ee3a1ee5b2adf1170a1b8735c7bee7bd6e1a49e025184ea85964a4b675c6112d7f6f51b9b85ceace22e60fc2f9c18bc0bffb616c30b658d8cc8835eebb28b583c0bf82612ab10d5914ac9be5e2e30135998cc268603d2f9e18606bf6d6034b38a1865ac2da61b531889a2c4c4e06870331e99566bcb56409aeb318b04c1a7679cb1691900eca676575b232988bacc986131308457408cae36458b17d1930ac3505ef12f51d95a8c91962b4b44e59156cca6635631625875ec266600ab194d8212c8b1625cb0d897fd8c31a6630324a1a5a6ce6d637ab40b1947ad4d664ac3318181aac3b965b33177993e101e863e4b21f58d61025a84ea30c698376c9a28343321398248c0a2836732d6e0832c5d26303b1c420536cb9165a5b27fd89cecf3c63bb41e5214d8cc34822233c4d7e3ac4fe63663280e078ec30b613c31e818ca0c05e8103b128a0e03055363ff3287d9c9f05278530b18321132c573637c31cb99450cc1e5deac03460a3ece85835240fb98cbb0b8e620b3281d95a8c96e53f2297814bd6a41e556629a4158c4accb5270a9c6d4d7aa4cd5577a907d5a70aeab53fbaa5cd53f4aa005513a9cd5559aa65352642b9b9554aa80252282b5d163f8aa4a578eab44154daa35154e4a91f956d8aa3b59712a3755b94af955831ab14d5752ad075405a9ac94850ad5c55ca2aaa95b9ea88d526ba93e95a72aa45556babd795868aec3560b29ea154b4a1e952672993d4706aab45598a9c994d8ca9b45676aa97d6682ae1953f9aca715982b143554aaadf14ae6a12c58d8a9e255ca2dcc85595ac2055aeade547071293ad4f9eabb37076ab1394e38a64e7140ab2c5c23ea70d56272b38dc08eae155755abd7d4d02b189557d384ddcb4eaa0e70652c0714a1ca3ac55432bbfdbbfca82f54832a8b153eca3426e0829d75c4fadcab5651ab0995a9ae1017102abfd5be5ea55f5248aa3dd568aae6a5144b6f79bc56ad4770d0b82ed516ce31853112b4d15a2aabe4462622a5d1c588df8451122b411a508d2843e724b5515c08b9f444b23471191c8fa843a6a27bd24f68ce44524a22911bd0899b45b4a4ccd16e88c0c473a231c929ec8c254a172424121d48be3483c21c5116d289914766238e11c788e5a4778238f119e8919c4639238e10e9a8f9c46e0a386123e88c3444852266d1f3892a2467e24ee9213e8ffe45ed22ed1114890364546238611bf08f7c469422a31152e8e6a4892a3f4123e68ffe46ea243851f9095774781a4bd10e288e58474623c0d2220bbb04728239b11d30b9d45daf2331915a28fc85d95a339116508be35e09a456d744c8e5044e823969742091e446f4246711ca090e146062f1fd7ad091f35df5a4ca515a28e5846e0a323977188d2845da241491a908b9f5d6d23a217a1cba7f473a242e125e8ba675e3922dd176768edc4875245411ef88eac44852e87175ae922d5fc32e6991c58be0846ea241e120a48e7437c81acecda5c69f638189b3dce44873dc385c1c3d0dbec689838931b0d0e26a770136c71b5fce40e6e3238751b030dec66ca838099c934e5e2705d366a9ca60eab26d9d3b9f1caecde506a2838db1aaf4dd5672613ca09c330eace73c43b511ce08df7076d437d79ac4cd702719339179c1eceaec7202352a9aa80e92a71b238889e8ece65c778e3c199c7a0e2f46dc536151b968d3c4709437b41baf8defa6fe13cc11c534ef6c77d938401e5cce718789c38981c1d8dd4069193b091c8f8e77c8f6b38701e460e81c91e04baa1baace56c71ed4af81ce94daca6b3b4a179dff12992702138a41cc412be274b83bb29d6a0dd5e7676384f25ea5354074f54a5f9d9c4d3066c433a9d9eb6d2a3e6f8b37399bd40e2fe6fd747fb1bbe92ce48fc93adb9c728ed8094ab4aaf9cf352dea6e1938571b33ce59c767536b323e99288675fe4affa5accde9e9a1e36309d380e9727199295e92920a4b24fde280993e88a83655bf26bc95baca0864beb270f1422caa76581725c593fbcb6a0524727b193b50a88a4db128b4972789f1a534a297995490bd3054502f7b96198a9f64c982a669377ca2324fff2ddd953ecb044574d2c57153cca5ee56ff28f8145788fdc580b29b615f44b5c0514423d193084b372588e2991183bcaf825cfc2ae6146f0a21c52c127d9942989b1654b228f093fa89c7e55b42e3315a1cbb4e59aa2abb1803cb04662c02a0995af4957450fa2d59957e0b4986beb29ab15f18acce69ce38929395ca120575b3646956a0a58a4d8838161716cdf4454c62832166a8d9e65a582ba896e80a7de5c2229529c3f0e29e5b0936889755c93e254472b7316978dc8e51f0296a15a88a538506436c5952f4e15e6bb92b7915538bb766cd2385995658dde051792b0c15ae0ace8567125c59a920d7aa5cd8387b9ba30ac2872c628ec96b30b4c454fb1af18cdc06c202fdd1c3f8d3a4740e3a4818d20d0b86a4a31db1c010ce187cc03da91a378e62072f236ec1b818d6386e6e319a192c0f458729c352f19ec8e6e881a2385c1f378fb1072342ee31bb20c64872c035f521498cca877e23af01f108ee4871203c8c1ab70cfb45de43ade1d258db887562344218e38c708789636ae1c5e9024070d6407c1dc08de806ea02fe719550d41c5e8439581b968d944647e35cd1ea18e0c485943f321b7d90bdc744a3fff1bf98e704695a2fc1208e0de00762a45971d4b0fec47378458027290ca006a003b1524e10e6b468d8311324428eae4933e35391d718ebd490a63b881ed98eed46a04404a1d791291c9faa3b2c24b40f75066c231561db68f64c8eb236791b080df4071ca310423628d45893ac48a51d8f8ec18795e4c2e247f8ebdc9542347b19e78d12476343e6c1767912b88f8e3cc12475926e06c164ed119d70ed6c74f038d90c808662834aa1d5e0c4985fcc39501b45091f06bf030e21c400c9b85d6c33061eab0c56063383d3c1b470c5f8584835c618430a7709388335e17860bc5878ac4fb61b1d120888604434819a00df404a103a6c17030e6f068f43ca41e1a100786f34383e1fdc0c8906ed0260e20520d5b077783f5017580c6a05e8c43f61fba0ddc87a743d3a1d9d0c0d864c42ee018da0a9f067743a941eb60d82064e82ec81e6b0c5b074944a8c1b680dc1880cc3e3623ca0e76884d029ae183d11c686e8c40081f000d96072b0388e1fd1136486534320c202410d506e482f061bf312b60788c478019b10cc886ff844a21f9d0f6a88740348e1e760e638960c4c9c1a3d109a082bc303619870db50654444a2194c0c820718432601867117706c7c4b8e24460e0c87f78468c243d128b8698c45d618850d49074a43d301e7209f687d4441941cd911f708b5c366c27390cca081e83f341f47051203164179611a5052702eb01a1c0d9303a28378816020de405ab0263016ae0de705fb82a9420220d31060102208162c0a0304b603d501d100a2a057c03a0829540c4a0968045b01c0a0cf7065e81d30203e0b52072a0385c1d0e10e107bd03668175211880674834ac12960dbd065b835c81d9809ea0611835e420bc0cc0063e83558223e0fa504b402ce81b3c0bcb04d483c701dfa0dda0650831ac18d40dd505b88393422960bc4074b03ec81dd60f4a076d0408c16140bfe0924038f01bd00e26083a839f416860d710957836d81c100fcb070683a700edc0f07098d03ca0227e0cd2070682f98179a108f0958040541b6a0ecf08540430424460e1606ca83f58134c0c75066782cfc1fd60c08066003874154c0d0407860329c22460fed079404584236a0e75093682d3821e00cab07fa036281f180e3e04ee83e7c1b500cc1080803cdc1ace119b05a1849a01ece1063020b81a4809d80a1a02c881b580e7605cb021e81d900aa606ed032181090077e080102c281afc0fe4062c03ea01124107405f4029201d5c0ed006e4028281ba4186a0735065f8217c0af6098603c400e2416be04f8042481d1c0d420b43037f81b1c090e082f0428012640cfe06b502f981be40dfe06360424020f413b806d8039b820c818ca09fc02218117c0da005ce02a402b980da409b60439827e40e6007b3048582274151405fc04a4022880f0e07da05668268c0a2a0865064a0210c0d5207ae05b501d1c0b200661054c0210811e40a6503b602ae404f407fa04c8824e8117808a003d001ea00f9a0b3e04a082a080e4e099e04d201fe4126008b1039002358072c06b903e781f98122c079a0431823c40fb8061a033001dd81750084c03e882c5c15f0071203ac818d810ce089305218260010be05ea039b82f581014073e039581968119407a7035f82fe80fca08e1019b00e00069006660123010880690037401a1812c8052c049d023d80ca003a404ac01ae013440bb8012602e200ae40d340328019c00b2c0880042c01f3010401138046a04bd01b4c044a07c6025f008941050036003518157c092c087f024400f10052805fb02b8008a409fc0507019401674096a032802e10131c0bd803a00283018f811ba07b6018a009c8073003ae00f001f6806fc07b202dd016200aac0466033501ac40dc4037c01d8017a0065e0330045a81cc0088a04fc042c0115c085a04a103ad0142c081002c50356818100ac00807021c81e0803f80460035a81ee80a0406b4026800ec809cc05ce01fc01b20097a073a03ac0159809660494019001aa004ec04ca024101660075c044e02d101c640c68049e0219011780e660616017d017dc0f7c028f01f68111809160589038b8149809d6039201fd01ca00b0804b402a880fa00bd0041702b281c40095204b600a000cd004c2039e004500ab8036c0232010e00a080448023f013f00a2801180234009700fe406e800de0219005e40a4c02d0016a009e4061c03e000df00d500a78035c033d00dd803480466023f805580a58013002b000a60058003de020d00e780200029801b4006dc080c040a017a00d9406940256020f008fc09c002eb025f00d280bb403b100ad00798063a02ca00cc018f804e80506026900ee0088402fe025400dd00854033d019101510050c029502c3010f002e403b2033c00e980436034b0237813cc04a80229025f8103007e40519013a8191802a0040c028980df006bc04bf019d80d9006fc04f101600157c07dc03fa027400f6007760458015700cc00482030e011b014e0065c0336024500ff00b180403020600e6c0aae059800e10153c0d18016d01d180a200856035b02ff01198058601be01c701400083403cd029980cb809b4039901c8019b4083e048e006a0047001f202960039007700288015400bd008280448019700e78050c0088015c009700a70063000860171004e8060c02330072006cc05860300006b003b008d802c602c7008d401f2045701258050409200100020e8062803a002c901d5007780200018a017000308059c01fd005a0074002c80202018200618050a022e01b7009bc07fa0356007d0079805dc027300560113c03f80403024a008200738023601e8008e4051402f600be00670044201e102af00870020a0372027f00ba40274013501958126c04a800f0011e80a3006d002d600a280fb802a002b9016380d28036603d2018c80b60039203b60091014c80552036801d2005c0055a02c0012600a20041601ba00dc00c7003ae029c01c700f640748027b015180b2c07ea03ac009000cf80c28011400fe80700058a02d40210810b804d601be019600eec035401e401bc00ad806e4028200ef81574062e0392004600230011a024600290059000d800ac007d0066803d8019700c7802cc008801440093009f0061000620141004e805ac019300720063c05860290004f000b0087802c6027f008d401ea041b00c5803e408c000f0020e8062802e002990165004d800e000d6014c0030804bc019d00420035002c8020201820061804aa022201b7009bc07fa031600710043804bc025f005400fec036803a30218005e00678022e01e8003d4048402060094004f0032a01c5028500870020a034e027f00904022c00bd018d80f0c026800840112809d00690026a009080bf802a001e1013f80b780366031200fc8066002d202f2008b013180552036801d2005c0043a01f8011100980041601ba00d0008f003060210019700f3404a801eb011180abc06aa036c0086009080b5000de00fe80700043a01b401bc80de804c60176017200e44035401cc01ac00ac006cc024200e981394059e027a0028002300112019e000500500000000a0007d005880318011f00578026c005800f00027004b003000062010900248036c012300720057c05560260004f000b0064802260183005b401ea022300c5803e404400048012e80588024002910105004d800e000b20074002a80444016d0042002e002080202015a00538041a0162016f0055c052a02ce0035003b803fc01cf005400aac036002a701be00280043801fe014800384040401b60070004f002fa016501d100640012a034202070090402140063017980dec0238008400a9809500660022e0030809b8028001e100f4808180126025e00e4805a000da021a008b00f58055202d801be005a8013a019801010094003f6016600d000860030601a4010700e14041801e30111808dc058a03440086006680a7800de00f680620043a014801a480c9804c6016e016a00744030001cc01a6008c005ac023a00df81154059e023a0028002300112019e000500500000000a0007d005880318011f00578026c005800f00027004b003000062010900248036c012300720057c05560260004f000b0064802260183005b401ea022300c5803e404400048012e80588024002910105004d800e000b20074002a80444016d0042002e002080202015a00538041a0162016f0055c052a02ce0035003b803fc01cf005400aac036002a701be00280043801fe014800384040401b60070004f002fa016501d100640012a034202070090402140063017980dec0238008400a9809500660022e0030809b8028001e100f4808180126025e00e4805a000da021a008b00f58055202d801be005a8013a019801010094003f6016600d000860030601a4010700e14041801e30111808dc058a03440086006680a7800de00f680620043a014801a480c9804c6016e016a00744030001cc01a6008c005ac023a00df81154059e023a00000000000a200de0005000000000000000350058803180077003f801cc005800000027000f0024000460061000c8013c00f300100057c04960260003d00040034801c600f30055401ea022300398032403980048005680468012001710105004d800e0009a00620025803b400a50018001c001180172015a00538014a0162016f0037c037a023e0035002f803fc01cf004e0096c036000e701ae001a0036001920130002e4020c01b600700010002fa016501ad003a0012a033601a70058402040055010d80ccc02180066006a8044005d000c60027803980200017100d1807b800d2017e00d88048000da021a007900f180552029c009e00518012e014400dd0067003c6011e00ca003e002c601a400c700c9402c8015700f1808dc058a030c007c0066809d000de00f6803e0027a0148014a80c080496014e0142006cc027001cc01760071004cc021a00bb81074044e0216000000000004e000c000500000000000000020000f00090000e00270012c00580000002700064004800460041800b400fc007500100011c02e600b0001a0004000a800760036002b4008c00a9002d0010801d80048003a8021c00c0004b0048000a000cc0062001c0021c02f4008700180013400d2005a007a0016400f0006d007c00184020000b60035002c002820094004e00384024000b1011e0015001d80114006c002200148010e005980100027c009300b1002e0011c018600ab003a40186001900620090001f400660046802f0025e00b700278032801e8012600a1802cc00d201360087802dc00b201c9007900738028201a0007e00278012e012600bd004b002a001000076002f002c600f0009a005b00280014200dd807bc040a01bc007c00590055000b600da803bc027a011b00f98066802d4013e00fa0054c01580163015200630025601ea00b1008dc034001ec000000000004e000c000500000000000000020000f00090000e00270012c00580000002700064004800460041800b400fc007500100011c02e600b0001a0004000a800760036002b4008c00a9002d0010801d80048003a8021c00c0004b0048000a000cc0062001c0021c02f4008700180013400d2005a007a0016400f0006d007c00184020000b60035002c002820094004e00384024000b1011e0015001d80114006c002200148010e005980100027c009300b1002e0011c018600ab003a40186001900620090001f400660046802f0025e00b700278032801e8012600a1802cc00d201360087802dc00b201c9007900738028201a0007e00278012e012600bd004b002a001000076002f002c600f0009a005b00280014200dd807bc040a01bc007c00590055000b600da803bc027a011b00f98066802d4013e00fa0054c01580163015200630025601ea00b1008dc034001ec000000000004e000c000500000000000000020000f00090000e00270012c00580000002700064004800460041800b400fc007500100011c02e600b0001a0004000a800760036002b4008c00a9002d0010801d80048003a8021c00c0004b0048000a000cc0062001c0021c02f4008700180013400d2005a007a0016400f0006d007c00184020000b60035002c002820094004e00384024000b1011e0015001d80114006c002200148010e005980100027c009300b1002e0011c018600ab003a40186000000620090001f4000c0030002f0025e00b700020032801e801260090002cc000001360087802dc005001c9007900738028201a0007e001d000200126007e004b002a001000076002f0005000f0009a005b0028001420032007bc02200096007c005900550005c0060003bc00b8011b00f98066802d4013e00fa0030000f80163008e003f0025600c400b1008dc034001ec000000000001e0000000500000000000000014000000000000e000f0012c00380000001700064000000460011800b4003c002d0010000ac00460008001a00040000000220000000140084003d002d001080028004000168005c0078000f000c0004000cc002a001c0021c00b4008700180011400d2003e00180011400f000590010000a40040002a00290024000c20070003e001a40168008100460015000b8007400260018000a8006600598010001bc008700330027000fc00de002d003a400f600000030002000174000c00000025000f600b700020022801c8012600000023c000000c6004f8027c005001090059002d80212008000540005000200126001e002d001b000fc0052002f0005000f0009a002e00180011200320057c0028003c0074004d00240005c003c0033c00a8010b00b18058802c4010e00d0001e000b801630046001f0020600a000990057c0340018c0000000000000000000000000000000000000000000000000080000000000020000000100000000000000000000000000000000010000200000000800060004000000004000000000003000100000000600000003000000004000000000000c0004000180018001000000000000000018000c0000000140006000c0000000280010000800030001800200009000600038001400000000000180000000c00080003c000e0012000480030000200100001800480018000900090000c00120002000c000000024001200078000c00000015000c0003000020018000a8001800000014000000048003000180000000140028000e000280060003000000002000180000001b00120006c00400014000000048000e001c00120007000000009000000000003c0007000480014000000240004800780014000f00078006c001c00000008000280000000a000e00000004800090007000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def cum_T2b (i : ℕ) : ℕ := spread 17 8 (Nat.mod (Nat.shiftRight packed_T2b (Nat.mul 2720 i)) (Nat.pow 2 2720))
noncomputable def tier_T2b : KnotTier := ⟨3,25,160,xs_T2b,knot_T2b,ceilKnot_T2b,cum_T2b,cap3WithInv inv1000 inv125⟩
def xs_T2a : List ℕ := [544,972,328,448,964,464,712,152,672,136,558,786,678,886,548,892,398,966,512,916,472,168,832,894,256,774,498,938,476,184,128,112,96,858,356,312,344,772,196,594,884,272,824,468,764,632,954,248,904,572,716,264,144,432,932,816,704,88,232,56,348,64,766,516,72,624,378,866,424,692,874,694,504,32,304,738,416,616,684,658,188,104,586,574,946,492,48,686,358,754,836,24,732,844,224,608,934,808,156,532,564,16,216,372,478,394,8,208,316,408,538,674,828,276,116,636,268,852,148,172,298,628,566,364,484,644,734,374,746,554,918,198,332,292,436,494,724,838,458,666,924,428,908,486,76,652,132,846,982,854,604,524,228,244,124,412,164,404,284,324]
def knot_T2a (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0xfa3cfedb9de136bd4b39c8307bbad5af2a3a2a719623f89a0d7d1db709a964177579454b1133e8e1320af2587d1904b0f0320b42808c1e0701a06016050120441003c0e0340c02c0a0240801c060140400c0200400 (Nat.mul 10 i)) 1024
def ceilKnot_T2a (r : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0x4343434343434343434343434343434343434343434343434242424242424242424242424242424242424242424242424241414141414141414141414141414141414141414141414141404040404040404040404040404040404040404040404040403f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a393939393939393939393939393939393939393939393939393838383838383838383838383838383838383838383838383837373737373737373737373737373737373737373737373737363636363636363636363636363636363636363636363636363535353535353535353535353535353535353535353535353534343434343434343434343434343434343434343434343434333333333333333333333333333333333333333333333333333232323232323232323232323232323232323232323232323231313131313131313131313131313131313131313131313131303030303030303030303030303030303030303030303030302f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a292929292929292929292929292929292929292929292929292828282828282828282828282828282828282828282828282827272727272727272727272727272727272727272727272727262626262626262626262626262626262626262626262626262525252525252525252525252525252525252525252525252524242424242424242424242424242424242424242424242424232323232323232323232323232323232323232323232323232222222222222222222222222222222222222222222222222221212121212121212121212121212121212121212121212121202020202020202020202020202020202020202020202020201f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1d1d1d1d1d1d1d1d1d1d1c1c1c1c1c1b1b1b1b1b1a1a1a1a1a19191919191818171716161515141413131211100f0e0d0c0b0a09080706050403020100 (Nat.mul 8 r)) 256
def packed_T2a : ℕ := 0x5e65179945e65179945e65179945e65179945e6517994473111cc44731179945e65179944731179945e6517994473111cc44731179944731179945e6517994473111cc4473111cc4473111cc45e65179945e6511cc45e6511cc45e65179945e65179945e65179945e6517994473111cc48036979948036a00da473111cc45e65200da8036979945e6517994803691cc48036a00da5e6517994803697994473111cc44731200da5e6511cc4473111cc48036979944731179948036a00da4731200da8036a00da473111cc45e65200da473111cc48036a00da5e6511cc48036979948036a00da8036a00da8036979948036a00da8036979945e65200da803691cc48036979945e65200da8036979944731179945e65200da8036979944731200da8036a00da803697994473111cc44731200da4731200da8036a00da5e65200da473111cc45e6517994473111cc4473111cc48036a00da8036a00da8036979948036a00da5e65200da5bd2d6dfc5bd7174735b9ed70115b8e170325cae16fcf45209170845a1d6b485b49572f545279714c5c2516f9c44d9118ec46229739b45a8570935cdcd6df2447e5146b4506519714542d182f5be796b9d5ca1517145caa5192d5c9a5746f5b8b171225b795739f5bcd5703b4679917cf7bc71757b7cc25ee954584d18e95c389f1217bc9d738f5c0b96e4e7c5a919bb7cc9dee795c7c170f87b2016e524591918bd45eb5f04b5cd5518274599d18047c90d737f467d56e257cc21f43344f81f2b17ce1df30b45b2119855cee5f2704567513537c921efa95d3d5196b7cae174e97cde5f4247c6cdf2de7cb7172947cda1f1387c29973b15c349f23e7c88515677d975740d5c519f4417cfa16efa45e4d715f5c2a5f4037c8e971344661df2b47d011f2ea7d43d705244ec5162045765f5e646351f7597bc0df5845d239f4304577117525d1f174dc45d31168445e6519127d6e9f1a37daedf7e87cc7175267c975f7b35c0d5f42159021628559f31693c59c0966595933967885a889686243ba9106b43c3d5f45594816890430d569f55926965fd42c3d1004447316ad3437e169a059fe562ee427d10ca5438a1131b439dd11ba598d1600358d5d0f2659bf1157f5ab496668598c5668a597b569b7593f161c0446290f4b788c16d9a79cb9e2fe43b7512da59eb1e48f77fcd65a159ac1641a7911914427a089e14759d196937780e1646a44165117243765e2dc5a6110f9343d490f2a78c61677143afd6358790c1e6154347de69879671e5a94401d111b59c9de56c443190ba5795a1e1585b411157879f256a0478d1de7547940de5a5793b969a779545e34378cf56a2f5a1f5e452790c911ae7a9e568a458ff9ea417a24963a643ed966e559e95e83a796d56871435c1e6bd7a41de7d67a20d65ff42f8d10c242cf1ead644ce1ed8a78671e6b75b71de808438f10ee25aa216a5d438b910a144a6910cd7a535e1267a6cdebe179e2969a979bfdec1f5a1c5e773564615a8f57f4163bc57a295d5256add5fbc57de55fb0419f1094f42715565e574595f094233d5ed0571b55c1440725092542d3161ed419fd6049581fd5a8f3ff3904894190d0ecf4264d0c4157789561956d79091e577251045589855d0a571815d18569c15fe356c1959d0429210a4f754ed632e76541d68a41ff10df4577c1d67074d195d1e583995c2b767ad0c5e76bbdd3bc575b55f6d7549158cf422810d2a4201dd6825905509db42719073775a9960c741db95a7275b3dd91d417e1daac762e9d7d74264909275846dda3d4278102c3764e5d522596110f9176ac160ff75245d89c765bdd98f75f6160dd765a5d5ac75e556217577b9d78276521076a7747d612c56a6dde4d7643d5ae8425c15fa7571add8db764115f9941ba1dab2763fddab076cf55e6a40c250a9b4172ddccf439c5de507539dd9a558bedd9d141f0907fd5901d6274422750be54326d0cfe76ef5d5367744ddd057698162bf765d5dfa157f01d8db5340d53005609556a2558f555f8549e956bc55da558213f839033a409f54b0c5519154e33f49d5a4354ce151053e5f8fd0a414e559e13f47159165496d4ef83e2ccff8e404c907863fe7d07ed558c54cde5427505545580d0a865594953355554554b854f5150d653649508140e4d0521722b154d7736d9c99c3f865056c54a99cba571e8d4ec155b814fb97390906b2742a5c96355435572a7236d501340e2905c13f6a5cb9f55699017d3fb9900f77280953463ec8154a472f8dce4e3fc9dcf9e733a1cb7b4037100a5551f5cdb54121cfe2773481cb0256ce90a40738d15549719cdca4a723f9cfe173789554e73ae5c92c72179550e55151cbb47327901e17441d56a95497dd39d7352d544f4007152cb546edcd5b72fa955433df89cd9f73305cd5b72f2d543d3faa904053f3a1cfa7415a5d27e7221dcf6755d0dcedd40c5501c855a9956bd4050503f0414f9041873ab9c93674195d21173915574373959d00854f35cd0750ab945fc527d15004524454aa351e214b1a52f914cea3daa4fd8a3f235435551d894b293dec14c935159146db3c968f96a3f7d950603dfd94d255349944253c3e4f5de3e62d00323f204ffaa529c93f3d52370fb4e531e5025e538594b2c527bd488552885499f5111d45f63f7d900a26f4594dd06fdb9bd663e518fe345261dbd066ea7d474053595491e6fd90fe6670f9dbbc5529214e676f8c5442a3eda1024b3e251c09553b84fbaa3ec5cfacf6e9e549373da55485f6f491c0583def5c51e709e1bd673ed1cfb7e53c95bd4b3fa4cf7926fa19be8555128ffc170e1d4d236f74dbbac6f761c474703f54e1f6feddbd706f2c54e5d53105bcbd6fdb8faac711ed4f225207dc6156fdc148493ecf94a4452275c3156eeed4aa23d695c3ff70725c197703c149bd3e16cfc683e499c4773fc2dc4626f505c07454075c2783ed94fbcf547cd4eac3efa4fd7d3fa3500526fdf5bdea71bc1c179703a5502970b29c41c529edbdb14ed0d3c9e50685451a509b142014fc1141775072145c23c854f6323cc693a0c500f141523c51945b54f0713d3e3ae2cf14e3d3ad486b3c18d46224ffdd3a783ac74f01f3ccf0f7593d3ecf7bd501cd348350100f4a550840fa0451a953ff3503d1405d50cc141794e7b53d2d3d4e4f9236bb7545aa6c8d1aee23c8b0f78d50bbdae4a6accd3c3850db5418f6d104f5c26d461ac5350e29431b6c1793d873d1ccfa953c93db28251070f2913ce70f15e6b4b141d23b9093fa56c9e9b3b43b92db8586d74dafd93d01cf3f850d2db3973d5fcf3266c2f5b061530e0f84f6dd2541f46c141b23d6c1f1b6786cd5d45036c5c9adaa6bf75451f50ab9af846c760f3986dd55421c4fbc9ba546cb793edd3d51141184fd21b48f6bc9941703b1c5b5496cf29b1af6d4b13fbc3c404f4b13c931b3763db8db7e86be6db48e51c1db41e3d4a0f65a51871444a3c93cf6cb3d7c0f92d6ce19af4a6e5e9b62d6cf8d44956d00dba5650d25aee04c84134aa4dc213bb94e2c937f14d9cd3a4b4db793b2a3a2acf1c03b8f52fe24d5c536e739e4d39d24d2a933693982ceda33bb953bd93aaf536fe4db0d2ead399f8e9353ab34f0743b548f0e64dc352e2a4e4b8edf14e438f2614e8c137844dfe1378f4dced36b34c43534763b8c8f27a686b539db69d41a2da3a4a0ee7e4df81a35e67f5533924e5d9371a69b8cf05469f81a0c44e5c53b2068ff1303e3b1d8f4a23aea1a52a4f0c0ec2a3acf0eb4d686353aa23aa6136af69c01a8f43985daaee69e69a2de3b524ee424e9dda8363c120ee8469025a52f4fe84f2666ac59386368d49a57e69125a8a769e6d3905694e1a18668c55385b4dc09a420694b0eb9a6aca13b7f4d00dad976a511357a3bb29390f4cf95a58d68f49393f3a015a84b69e21a43069d2936e63ab04eb043a845a7173ca81ade468991a8224f3e9a6e83b024f07e4eff13cf33b10cf0c53c38cf32769be9a1386a35dab896a3013bb069c9daafe4df19a23c4a9d5310f4bbb930474c9712ef34b67d317b4be9d333f38db0e95439f0928ca4c3312e30384f134e64ad3d2a0c38054e6163a3ad33353884d316e4ab0d277b37954e36438c5cea1a3924ce8174ba3d2a664af88e5744c09ceb204c5392a5f4cad92cc14c69529da4a3092bc739490eb02659552ccd66f71981c37c6ce8824b175986265ae528f94c7412a7a67024e73667449948e4ca7d334c660212b83399cce6cf38a7d985d4c2a4e5d839788e13265f1d29bf38ea9300b669459dbc371219e7a665e9977239580e4344c2559cfe3b40ce459669bd98d54cbe4eb3266ea92e836590594936664d9ba56710130ef65ecd97e565c252b6f4b7b59a1066a0ce58d673a92ef34b00d9f65671652fed38af52b424abe99876653292d0937eb99a2e665c195ec662152d8638750e5c1380e19a563a4f9a0be654919c864c505991138dd8e8964cb3d2fdc39724eafd39e54e85566189969b66ef99e3466b9d323b66ef99eca4bef9987b4844523ab48f712976483f5264648b2d27b64a0092657374e0e47f387351fd048739270236e9d28f5488a1221635578e26238aa92a4836c412442495e91feb35d7cde0436b08e3b837d94e59548fad1d8749b28dfbc49a04e51449c9126ba48d5d25af4930d24f9482a5221f388a4e483619b127b162b6d887e36288e1ec4909989d96227523ab4930120e262fb8e1d163af9859649d7d281461fcd21163826ce43136d558bce4a59cdf99382b4dac6627252477380dd2401631f98e3f350518efb638e1891537a24e0794a7558c6238cecdda0625d18aa54b8f4e493639612a9562bd98a5c62dbd8c946314926d1630098bb66268d263c493f18dd462a74dc4263ccd2942495bd8fb963b9122473756d238e48bf58b7a6274125ad36cc98ef0634318b7f632b925d636a38e112363bd8f9d3938594266211d8d5b4ae5d8e0f37498df6f4ae5d2a15378b4e61c38d70e4cc62d49884463e1d90786344d2cf96361991564a0918cf646059183246e8d1cdc462a91c2e45d591a95475b51d7e354d4de9d3660d161a464a91b9a340dd1e7445b911a0133b40d60236a7d200d347351c4b46e4116bc33384d8ca35b18db82356b4e1c9467dd11eb465c8da6c46ea0dfd8478651bf546ae11c76470e91e3345d0d17e336f80dd3c5f2b51f5a5f9517d123412cda22477217c2d5ee8518d846b4d19e05f7c4dbdc607997a8246fd11d875f10d199037598db71349ed7ffc4714cd70a35facd4715f23d1b283610517ca5fa517e4932e75815e60bb57c0535a10d90a47a5d7e02378c8d3385f8997ce74935cdd3f60d491f195fc897d936004580395f8c11cfd5ffc181065f9b11edd4735d7e4b5f5a8d58d60cb91dcf46e8982cd5ffa516c435bd91b2046d0580d55fd551c6b34cf1821b609218087607e91c4c34478d9ae3477183873775185cc5f3c17f21485d982d4358d4d4d64787d1f3b36440e0ae367ccdf545fefd7e81610bd820c600951df86026d8386476117e92434510ff444c811604445ed12a74396d129a45019135533844d87e346050b96439cd14d13345913e043c510ef331ae8cfd0347f1179c32ae113d84528d0d74318f4d0ed3388cd70d33e4cd90d4439907f544624d1bb4546cd8bc4559514004459111c84427514974330d100a34f6cd5555be5916345c7f56f4133188d4db452956e385b00d12454498d0f3f5c90cd3bc5d7f96c444561515ef5b8550d7634ed0d80d3364d72ea459b4d2e6345f8ce0d5c21d145334661102c5ced571a3313ed74245d6dd70eb344ecd02b461e1745f35840cd155c68d6db546e94d4af5d7bd169c5bf256f955c8c172b75c435172d5bf0972035bffd14ff44f4571135c1d0ce285da8915db44895796e5cf490fda34681133243f1173705c27514153311172705cc75715f5cd4912d932d38d5c933315740b3548179a45bccd743b4629173a9346f4cbd84650d159b34df8dc633457cdb2e5d6356fef5e35576155cefd16e25caf578b244cdd6f1f40949082242be50b884269d087c419e90b5742bb10b7732048d27c32354ff7541ead0a7d309b10f4c4198506f42fc24c436327450f08307910d8e41b3901722f734cbab31c70cd11318f4d20a422ad019c41134cbb6430b8cf4b4271905eb42aa908c74264506664063504e532c20d0a358a9d0a1759a5164a5312b4cb804234563ad58065049242235035a592e4cdf05add9606742f110c7958abd053533368ccc53128564cd42274ca7d313ccc7d159035084531f2509305a57967aa2ff21695e5a0b564e131fdcc9cd4238567c532f28c50359339620f43ba8cee55a9d109265870d644f592c567fd596cd0ddb587f164ef584f5079c4254d658d58844c87f5ab410aa441a45702d5ace109df322a5086f411c567c05944d09d930099669c59eed6530592810900315dccd613171567d7330e56f4e5833d67d743285674d334dcc5d9430250b0831d38d521325e8d1395a20963595aad56a09597690b4d59ce56b5242395637f3dc24fb284071905413fa80ff9e3ea71005d3fd3d003e2fd40c95830ae8f7a63fb54ffe82f08100fd3ec54fce42e578c0e730a3d04022f375034640374f86c2e034c2422fbf8c64630a28c8f63f30cf4553f670c2d43faacc576405b0fd883f8a4fceb3ee20ff5e3e01cfadf30e1cc8dd55a3d00c95683956d5300c0c3ae3fe0155b6547ecfca540868fb8c565f4c77b56db151df3fd19024f559c4f92430b50ca362fed957f740efcc33f302c8c28255ed1006531148fbec56f11595d2f1955b3356b7d575530b80c43440bc15a4531134c01d55af1552a42554c79257a0d01aa552dd5751567455aa7561c90356559c159bb55721029640209587255d84c22757299034c3ee0561b156c90fd93309e100e63ecd5599855e4901112ef895c6e564d95ade5659cffc62fe84c6dd309655abb317ad60985532d5a7f4123559f4306c0be0b415f503bf30b78ce8230e74ce2856bb956d8573d55c335656d0309565cd613c402fd567d3af70f11a3eddcf9fa3de7cf8ad3cd24f7613da14f93a2e928c2892e774ee183d238f7132d728fb5e3c520f3542c7f8b7332ebb8fcbf2dc20fc103ce90edda2c728bc8a2e07cbde52e82cbf393d6c8e9db3cc9cbb5e3d4a8bc2e3e2b8f4523d7d4f60b3d398f6543b030f0652e884c24152258f6e35339d47562e254ba893dbed47c6510dcefa63ddd0f26e5334cc08b53b3145cc3dac8f939526a8f1042f19cbf5d2dbed4ca43e104bc9c2e990b911522c8f63b2e744f278538e94bff2d5e94e0c53c1949892e808bc643dd854c932edc0b8fc52311496c40b2cc15b549fcf67151a3949c7522d14e9352fc8f9dc52b214b5b52300fa403e5894ba55327cbcc25416cf9b33d16955b253260f48f2e888f6a23d3914b51526a0f8622d26951ae531114e6f52ef0f5502df08bcd52e3d94c202f59553f5522bd4cef3eead4e9b2eb88b8c03eb34f9942e628c3f42ede0c38b5343147d85421d506e5378cf835537cd51b73dd4148e038924e7fd3bb84f2473ac84eded3aea8ede43b00cef8e2c574baa52d5c8e54b39fb8ed582bae4f0cf39cfce8932ab14b4122d1ccf1c12c420effd3acb8e2722b4a4b6162bda8b6f02c848b83f3adf0e1be3aa50b31e3b620b47a3b7f8ebec3ad6cea643ac0ceaa538c64e86e2d3fcb88f4ef70ec334ff1d3bce2c204b27c3a8b53cd84eab4e82c3aee8ea8b4f994ba5a50fa93b703b910eddc4ffb4e4472d568b8192c2c940943b740b5d52cf18b3e04e6bcebd52d9d4ea16504413fad2b3314487512793d3f2cff4b67c3bd2d3de22db60b4cb4f1393de23d608b9d251d98ef4b4f13d3db44f47d42e050698f1434f2fd3ed54f308eefa3b9f13cf150244b4e7511ecf0ff3aac5482f4ffa8ecec2c978ed4e3a46d410b4eaa8ec472c435446350da93fa94f5b8e9a12c3e4b4072be513f562e26d46f64f01d41253c27143ab2ca28b3873cf5cf0252c8a4bbfd2dc8cbddd4fbcd3f3651d7140ae50040f00e507ed43163ad9d3b1236ed4e38a39620e62839ad4e5a6390f8e59338978e7092b0c0b1892b854ded138f58e5652a030e9ee37ec8df5c29810ab122bfbce9a729d38ea5137dd8db3429618ae192a47cb09a2addcae2438658dbe73884cab4a392f0ac0c396ecde9f39980dfe439878df073690ce03e2ab70b2244c278defd4d54d2ffe2970caac23872530584b5d0dd6d38eb8e0514d614b0b84dc692d5639e18e53e4cc64df202b818aa632a4e1346d38e54ae922b124a9424bb0cdef42b670e48e4e0dd34e5294d9394f4d90d32332ac38ad0c390d535b22ceaca9964ba5931113a23cb2074e35ce17e4c37d30ad4c58535944de98e9cb4b3c931b14c188e28638c3932b54cdccad614d5ece29f381853dd74d600e8762aa80e24037c2134fe4b314e05b2a9dd34224d6b52efa4bf94dfde2a400abda297c1300d2c24139314bb9936a238e8d33d22a74cabd03a678e2e12b110b26f2b19caf364c7dd31fc4dfed34684ca48e4754cda5373338c892f633555cd6b23660cdfd2364e0dcf336868dd4b365a4dc2b29060ab98299d0d52535964dbf528b74dda135fbcd75b26e2ca7642999cdf15285f4dc7e361b0d1bc27abca84c28a34abfc29720a97336068d1243722ca56236b1ca69237418da8b36c08da0036c90da4a34ea0d5f729efca81d4803cdac849645212728498a4e1365f122e647f00d7d236610d91149464aae649edd1e2036c30db7048b40d30829964a6d62889d25e93790ca90929bdca3ff4853cdadd2a948d7174a339253a275612a554a2012514296bca93437499262c2a424a38347e9923e4387bca9df4a894dbb9493b9254e48d1925eb49ff4ddf7484d9243648ad0dc1436b0124c4491f0a3904a77cddfa3646d2b7c4a5dcd9f929510d996358a127a648aacd8cd29c65291a4a8cd243c49620d7db289a8a53d2857d24fe2a5f52e3248245271238045269a2956ca32c38ac8df35295b4abb429f1cac4949191219c4a32d29da494a8de69496292a4a369a524a43361ccbaf34158d2703402cd25333de4d02c34484d38a26fe0a30b27948cb963332cd1c42669cd5aa32ea4cd3d2541c9e4e27b1cd3f326a38d2ed335a8c7fb25888a05327534a09727878a50833814c83d33ec09f8633c50a180351b0d00b3460ccd4434abcd1fb3290ccbbd28370a15044cb8d2554622d1546266109dff33f29148444f68cc9134150cdd546794a51a470b1125a346e8d10045bc0ccef285149fda2678d1826343e09f58271309d23455acce3a27c08ca9d461d9179a25c391b16471f917e327a80a08b34a211ac6284349a7b45411155135ee4a28646ec4d2a34616917ab462b916814664cd3b445575182a46194d40334b2d18b7460509ea847554cf8f347f11bcc467dccd4827464cdad3369d18674586ccf7526e0d1cc5478b1194c46a40cc9026df0a05b26845185a2894d21b544bbd19ed3645d1aa327a489a0235b00d428271dca39b27e50a29645e01157446fe51d694665cd3194601d1f7034d0519f330ee0c2c5316dcc92d30fa8c72a31a30c776320e4c93424dec9b6e25ea0c48930594c986250dcc76f310d8c371240cc972f259c8ca3025654c59632254c36a2383c97ac252949a3225ef89dcd31ac0c0073231c99f9317389c42320b4c7c231220c470316c8c937308d8c392265649a4341f90c97142e2d0857254509b6d317b108d541c60c582314f8c4ce436d89c8c43afd080032058c7c642794c3ad25b2c9af8253d50b9c3233c989f25e4896cd420f4c6bd26544c27b429d10a65241f90cf243c710b0325b7098dd331590e1825fc09398429ed08e133bec9bad43cc0cac7426510b1142d910b3542c00c9fe42565093242ed8cac1323390d1f42b28959a438c4c846320910e774375cc36e25da4c717319590aae425d8c6ca258510fab43ac90e0843620c4c324d489a62252590b5126aa112c3422150adf3386d0ddb25d38916b33ca4cba1267fc9de125d8c9f4f42c31084b43b510e9e43040cd3f433350fde328150d922ec94bad82f504bc862ebacbd3f2f154be352fa0cbf0423520922d239d0baeb2e7ccbd6022b80bf782ec90bc34227408a2223940bf0722b40be002ee30b9be22258915b23f809238233d095b02f784b91b2f12494202f44c94f62f358bd652f0bcbcc72f52cbe582ea34bcbe2444093293f724bcff40098fcac2347090902f204fe7b3f740bb942e6a4bd184023c94204082cfdc92f1f0bccd3fbbcbd0e248e09333233f0febe2e8388fe023ab08e883f3ecbc2c22f68bc953fcecfddc2331901fc4102100db231308fd02f4890063239b08c25401f4fe7b301e495b040644bfa13f939002f3f7cd007340114bf153f89cfebe3f770bebc2f9c0feb73fcc48edc4079cbe592ffad01644075cbb3c23e70be362ed7d00d63fcb0bbb322645022340e81008440254bb11239a8927b22ca1006123ea103773f58cffa72fe1103232454089ef2fae8bfee23bc093ba242e095773ffa9009740cf900443f97cbe083fcd900432f218ffce2ba10aed32c964b5e72c874b2872c00cb33e2d344b419215508b0322644af352bb34b623212d0b3aa2c318b00e2101086f7220d8b75e2137cb4122d570afc92033c882521c648c8c21fa48d382cb28aa992cf88896f2cea08f142d808b50c2c748b1ce2c334b6262bd90b167231bc8f4c3ba94b7193d218ed7421ab08bd52cf18efc93b4acb3fe2c5c0b17e3d13c8df73da4ced492d318b5243b7a4b06722dd88ef222254f0622d5cc89f322c3088463bfa8b30b22488b0233cb2cf15921730f4313d628f3be21c1089e32de70f49722524843e3cadcee1d2e6348dce3d4f4b82f3bf38f23d3c38cf3733cd48b8ab3c05cef803c1bcb6cf2d578f12f3cc3c88173d344b5ff2d158f7a83d5c0b05d2290cb4db2c878f3b83c098b2e421a38f3bb3d7ccf38a3d768b15b219948a2221abcf4a122ddcf8553b85cf52a2e5c0f3cd21c5485a62eb24b76f2274c8cf4227b491c73d2b0f0fc3df34f5c63c810b87d3c6b0f88f2ca28f1f629330a5912aa78aca52ae5ca89c29e38abed2b410acd02071884b8206e0a3fa29bc4ac571f7acaeaa29b24a7d01eb9c7f202039caf511f560ad032a960a5561f23080671fb8886c92075c85522a87ca1db29b9481682a72886f02b75ca8112a624a8942a790ac4c29684a52820e3085bf380ccaef739990e2272017082d02aa00e37737b54a6a729e60a7da395a885f03a5c0df682aefcac5038660a72420f3c86c31fd4ce3d32aae08201211087f253862ca9a01fcf8a73f390b4e48b1fe70e7493a008e69a2003080f72ab20e6482118c7e37397ccdf752c55c89453a914acc937e98e67438a40e62239928afaf388a8e15038754ade52b7ace4153942482bd3a200ac812a500ec6a3a870a7992086cab4b2a5a0e68238decab8f1ed6ce8233a9f0e75b39d1ca8731fda4827e1f458e8a8213d4edeb37c94e5782c768e68420568804e2c3c0acea20828858820fcc882139e58e16a3ab5ce90639578ae6939c44eb662b004e38f265749d8028800a68c284b49e58272b8a36c286e4a3161e2ec7f071f6fc99472776ca2391e140a38f27b509d9f1d0e47acc1ee80a5ec1db80a1c2283509ae71d630791f1ddb480731e9bc7fca2831c97a5279c07922280607daa28e749e9227c249e24274249f9b269fc9c8e1f5707fda34ef4a27d36238d5f31e4547c4227b34d79734c3c9d16281e49e8836ca07e5236e00d1762820c9f943595c99c21f3d07ebf1dcf4d677289647b021ee5c7a11355f4a2ad1eb0c9ecc3658cd9b31dc50da88370bcd89a1edbc7b8728654da691fa787842369a8d40b2a1c0814d376f0a33b34a7cda2c35ea0da0d36d48a4c735ce4d47c35bb0a2e228694d7c0362f4782136f2ca43128040e04236f809f4a1ed44a47627124d82435d8ca17a1e23cdc1636de0da5a36374a02b1d1fc79c71dd1cdbf020250e04934aa0d9f6293c8da381e8147cfd29f14a5821e6407dc11fd4880d736cccd690376b4dbb436410a63d36694df3e284f4d55f2399c970e26c149a7426fbc978b253009a8c266d89d351c84076e41d90c90f5260589a381babc9db625a18942f1bddc727f1e1d09f511bbd49c27259f092671b69c71581c1d877f61c9947751264e4910524dd8726a25f2c77e326558933426bd4945625e04911e23fb493d91d47077ca320ac950633808c9071b864743725360ccd131f1c8f43264cc920e34190758f34870c6502650c99b032b9c936c1d67872891c00ccc3b25fcc72c41c86870713203493ed1c95c9a9733614cea21b804cfb033ab0cc681cbec711b25e3ccd0d1ee607090338d0c934276b478463465495be31634ca38323e0d0d7343d49ce932624c96631f94960a26788ccb83356071f73354c9a6525798d53c3381c9a8d1c18898b225004cd083255c97fe1b958ce253345ccd7b324d097361b4bc729d1bef4cfab1e294d1f431ea4cef226534ccf41c87c75a92761098d91d34477ed1d30874cd332a4c9a733cccced9332409b9633fb0cede25c5cca7e21b708a9a236b8954d239c48f0922b78907923fcc91dc1a84872ca1b7ac883b22924910119fa093a622c608c3c193886f041ca14967b1a85491682408886851934c6aa119e48717f1b4a871bb23534841223a446bda23d9c71bb244988e39236a08bb823c008ca821f4c8b961c81471ac2e8948f7e2f3acb9df1a7ac6d9e23030bce32eac8899723b8c8b502ff64706d307d4b81723c248f302f858874d1b14c6fe81a718bf96243946e141ac806c482e0e88d241b6848d612f470bfb419660c46031340bd6c1b4306e1124470b9f71c3546a5b2f1dcbc1a25f5871f63132c91a62f74cbd702f048c41030db093652f3c0be2d2ecbc919724954bc772fc8c6bb5308e093f723768c4c92fd048eef1afb490c522ec0c2792ee7c8e181ad10c3e930f94c1182fcd08d91195046ca11a91cc4321c688c4d32e790c15f24ffcc1e61b3fc6de226040937e1bbb071791bcd071d72f3d0bdc4319a8c0852f9509592309c0c1a423420bc161f95c7f54213d4889021f0485f32078c84b02111089eb18ee86af3193dc7fe120c8c864017dfc8961200c8828117b6c65a51a7648d8818bd489ee20ee07d1d16e1462dc18f2867ff191906ae5204c876c9212b8648220a646bca224bc839f21508805b219b485051f35480e61a3e069652b83c871c2c4f0ad4318c5c67d1211a8adc12ab887d84214e882e22d8906a2a2ce10a96f21c9883892c5207f9a198b46a4c18d10b0e62186864db18e08642c2abd4839a191e482b12c5a0b1fe17250b7762dd64afcf1974467cb213f4b07d19eb464bb2bc1cae8323ee469e42e62085062c38cb40c2bd20b55c2d47889442bf64b03e2be4c887a22130af2c2c50866332d134854120880b9cb2ca10834019a748625208ccb50d2c0e083e217fd8b5352dae4b2ca2d3a0830f17954692918c38b3221a4d0b82b2b394b4b922cecb45219ae0637f22fec88571915c6ca019b506baf2c808af232e028b65a2cddc87c22ca38b902218f4aebf1d54876fe1ec2880701fda47ccf1ea147e5f1e7387fd116d8065431785477be1dfa87cb0165687db01e44879ac15ae45ede1884c818d173cc7cef1f50073de14bb85b8716968634c1788862831e20c703f1f8305eb31e850662b1fad47b6b1f03077451efe07c011d648782817b84647c282807da829a7ca1451715061f01eba4a02527694764e1f84c7a4e2a2606430299149dd61f8207ca9294cc745317944669417e40a3b8204845fb1175305c0927d4c7d5a173ac78cb292a0a50715998a9da29da4a363179b060ae1f590a53d181d05e3a289b4a20f214fc65b22b0b07abf28e30a73c28734a6b029dcc7f092897ca39a28c987e6c1f9fca46c294805e6529a347ee91dde8ad6229d7c7a36182c47e031e4dca54d28c487cd11653ca8682a2f0a5202a1a07a45162f4633316fe4a52118ac0ac0f28108a75020e5ca5ab17cf05adc213748175180206833181e0675d291409f9e2a38cab3c29f807fb429a70aa021f168a2b41b52871f81c860745f1da6073921c6b875231c250767e1504c5e5415f746ddd1c1b872a0144cc78c31c1046f17139d453ab16568780714cfc75021b8186ab212f905742151d85caf14e705bef1beec6aaa1c00c59151c30c5eed1d2bc6eea1cea46d1b1d51c6fb51aa306fce15cec5f7d254e8706426604956c14c1859741b598954d254906c061cc0c6dd0276bc5e4c26a1491e41d8e870cd269b06e0c165885b1d14a1c957b1cbc05a5c15b4053fa255ec6f28148446f7d25f149a5d140789d0626fec97a3152c458671bccc9a821642c541926084971d1dfe061f82703c71e925a9899262542899c0270e8744125c3c996e25f2471721cccc9a3e2639859c126a9c70fb1c41c9f2f26cb4732e157f86fc01b8f4975d258a870e913a709b4d27338979126c9c6ea8149745c4a140b097fb1623ca00b246309c901dbe4998b1665c52971de3475a61573c5ee2167a8606825cf89588273cc9f942656875cd2662c9d811ca4c98a818d70649519a886c1e19b2c680919c6069d019aec6966133c8573514e2065b118be06aa11302069fe1970c64c311e2450ef145c06cd113370674f1a38464b511c1c513c132305552141b45774195fc5def1a3dc4fb0193bc57721a62868301965063a51a02c69ba187e0642f146705a1121d58696822c9488d212e24528a191e4885b21fb465bc19dbc640f242ec554523a7c85de1a95467cc2334863901511457cd1325c8a031b12852c314e404c52220e4675513c286360226808c20128f48eb523c4c8a641361452ad1a7c08ca014ff84daa2295c88dc1c67c57fc23e146b2122ba88cb6223808be5236206b08228748c3e2300469a01aa008e6a22c084f742327469ca19cc48fa72347864fd141bc66c819be88a9f2283868ae12b488fc7238a08e7f23f34658e133f055af12ee48bcb154d891a721cd88e0e1bc588d06141884bcf1c3d86d4013f1059b21506c5c8c2274c882823c8490622370c6e14236e490eb1aaf48c6616c285ab717dd0600417c705f5c176a45e5317520610611a5450c912b605c20169ec5f93105ac6205172f45dfa100e0462c1260c625110bf860bc17c105b741017c4c2811bf84d3211ef85115174a454bd175684b0516f304d9d186c45edc1767c5c0d1808862d01661c5b7b12d60522f1ee0461ca1f7787bd610a20489c177b07be51f0bc5d49177c85da0203444e7f202e07b7517ed05d1e200085cb813bc84e1f112f47f8517e804a0e12f0c44081ed285e9f124185a3a1f2087cfe106c8810d20bf07d521190c4a351781c7d2d13b2045481f7c07b1e19ea4512f209bc606a1f900801f1ef8080631fb8060af1fa6c800a1fe2c616218ac07ebf1fc484750202445fcc17b0482371fae05b611274c5eb417bfc7fab1fb005f9d10f28828f208a4824a20aa85c27113e44aa71111c7f1d13b4c83ea1ec387faa19480817e1258844c618d4c61f812b9052b1127b8562b1f9087d542126c81a31fd6461142032882591832c7cc713d28535815594587e1574454e014f8c569714ef856800f9984b70113d04f3213bfc577e0f02c57c11526052920e4f8427610af858eb0f6dc55e91579050460ef6043df0f8d4469f102ac48e014f9c4b57153444183155b8426615dd4563d14b68518014b28574d13d305270117fc49411b97c55931c6d06eba0f150412614c4c6f4f1bb8455521509452351d14c47041d3b06d30162c853e51c45c501e11558482b0f3c471b915c8c445810f083f931bb90570a1147c51e31ccc872a60e82473a41d9c8720b106fc424f1546873491237c417c1c4cc6d5e17034460c1d69c57c61c07c735c1bb7c73151d0b057ec1c42470e01c7f055e915db071ea1c40840971d59056911535079451cf18549b10ea455e01477872671c14855a90fd8873061d2dc729f1d22051920f554434c0f378713c121a878931b2d07632167c8730410b003f3e17098585010e2c4c3c110804e711d4bc6f841e47078091cc2c59ba1c9107896150bc6e851160c4e25137184e11143784bcd12f844e9a130384f600e97043650f2a8461612c444f880d214521412e9c4b640d3903a0f0f68850d20d4f8509b1305447600cfa03cf80d7503d5e0dfd43e801322c469b11fbc37dc134dc3a6e1373446de13cd44648136c849a71197c48460eab041b2189bc49891999864f40d084387a125b464d118cdc48261364446f51a2443d8b1aa0061de13c684cd319434494d0f60438250d9a86558134003c5a0e5ec372318a984a1c0f8b84cc71a06468640c8fc685a198f866d90e77c3b51126e0668910ab836bd18ffc610c13cb83e491a98848c8184d0660c18bc468551a15451ba185e863eb18cb448851391466ac18cdc395319d804bff11f106f671a9744fba0e5c44bc31206467c918d044b050e00866ca19d9465c11926849ed0d3383a4b0dd2c65ee100046bb618070687313ac465a30ee2038e8148644bf70ebc845630e4e83f871998462101a53c694a193d04f6f1a0006a3f12ff064090f200413911484495610fac44990ff7c45af10ab844f90c8f03c4a0d59c3cd2104c4462b0b750475810a4842ad0ae8036900de4448870bed44602112cc3cfc0b49c36560bacc37a70c74038e61015439f3109643234106d0331111478419c108403e7410198441a0f6ec3f640d6d8377b14ed042e515c6855df0c14c311010218569014fb042961164440231687039f515c685056109e84205159183ddb0cce0355d0bedc55ba11ac436ee0cd8c32fc1556c45650e8f03fb9166b4593e0b738592516be457f90d280382a10e9457db0da64315114fa454af12da83931171304423155e059a715a585aab16640454015de459871589444ea113a8588f15c74327716b484620100785e2a1663842e10d04844c00fd245a9a1628c42870cfdc5cba1650459e4164fc42b60b76c35950c6405a100e4105e7614bd85a12122ac598b0d3402fbf12a6448620d1803f5e0d0343d0a1633055dc173145cd015c904905160ac5fa21135056850c46c34750f7303c0d0ee003c270da6c3a4c0e7603ccd0adb434340b35c33410de803c5609e583f340db98384208ebc2b530bc143fa70a7803d5c0de2c332508a802ee30a4442f670a62030e00e0902d5c0d9902a320da942c0a0f19c38a00e68436790e5503ab70c4a432ef0b5f02fae11b3c39ef12ea848d80a70429dd0de1047a8114a033720ea88360a1367c33ea131b045ac0e014393712638347a0bbf42b45095d44a910eed02f4a0b1fc2b2611c7838d70bb9833ea12f444bfe096a04b3913c8c496e0af8030230e0e84ac10b8f8281111b2c488711444316f146ac3958121a04bc211ad04e9212eb83b32130344c6c1298c3cf60f5e04b9112eac2eb813aac3ae40d89c526612eec381b0ace839c50e0744df812ecc39210afb85156131384e3c1360c37cc0991c2fbd0a30c4c500bdd4513f123c84c830fd384e920b7f42770100503d0d0a9c035e60b42c33e712b6c468413c9451f812f1c3d6a133f051900ed0449e40a1c82b370c6c4356a0c09431930bd7c30f70bf5c32f4088c82ba3098d42c380b1c432b9089d034320b54c2e6b06e58250c09df8354d0876c32540c5e028f806aec26fb080f0294108ed029460bbc8254a0bdcc24530c03426f50ce782fa50b9a02b2d0c2e0314b0a4d02b7e09ac8278f0eafc31350fa9c3d3508b1c240e0b46c3acc0e4dc2c6f0c5d42f4c0fa382d0a105783b770c1d8310f0fffc299009d24281c0864c3fcb0d1902b0a097d0239d0e5482fb00a3842bc40f2603d8d07cdc4109109dc3c90094e428160c9a43b9009cc421e80eabc3bdd0e95c2afd1194c32320f3e03dcc0ede4430c0ffa834190f62c3f6f0f78c33980d0c03cdb0fc3425c81057c33930b0bc45860f6902ff5095ec31a70b9e843020eb882f2209118441d10bcc3ef40ff742db0086ec29700899c3f410a64443990f1e03ffc0dba0415e09eec1f340e97c33340947030a50974830060f2543cbe115b440af0fb1034f41069842f00c2dc3b2808528248609c2029810a31c27a60999c27d90955c2a0107064242707ab422690912c288f061882dfe0950024b104e20188907f202c02060442ad3089e41ea805140212f06c5021c206e10235a091441e5a097001fa909bb81ead0a44c24430997c226a0a3dc254507ecc23420786823700bae024f00cc9c313d065a01a3d08e442f350b1b8207e09cd424870d32c26de0ce682de30a76c24dc0cde022f2083481dee0600c327d09968228a06fdc1bf60b800252106b5c24bd0cf60336906c8c351d0d65c315406c10203b09320332f0843019600b7d030af0b2d825df0e09c25300c378339e0be94359c0d43c29ea0bf1431530c4d0269409970333b0c21020730d2ec24f108ad03aca0cfa028be07824261d08b6035aa0bce82363068a035260d8542f2a0cbe0222b07484213c05aec30490809c38530b970364a0a5a4340808a8418b00adf826d60703824470775823930c7b830d20e41436330c47028ec0c62037a409ab02e1c06274177d069f420c5072d01d400733c1d2906ca81e2704fe81b4c0601c19da062541d80055041d5506e981a8b0346c1538053241e8e04cfc1c76072ec167c03c901864052881ae4060e01af3067ec141007c9016aa06e90188207f101d34072281a27078d81eac05e9c1733063581ab3086e81f22098f4256105354148a06f2c2232080bc194b07be41c27099941e1e0984021bb075a41c7c090b015d805fc419dc0487c2575084141b1b062401671086d01eb5061c4166609624252f0520027630980c24cf05b441a0007a8425f3062e4136008570244f08dec19920aab81c7e091d826e408d9c26b9096741f4a08a742447092581f050749c262808eb8182a09f641eda062b82b3e09fb019b1060c01c9d06760278a090501bb205d3c295809fb425000a4081a1b0618418cc051f82435064282bf308a28273308e5425a90652c123e09430208705b0c1ced06060204e08df421390a0502a59097d0210d095e82ba407860242405608144305c741b9205e18177606174170b0593c19ba039b8187a0503c139804b5417690421019cb058ec14ba02cec0ef104234187a03d0c15f705b5c101f0317811ae03c9016ce0497c15d1056640fd2065b8132c056b012a8064c816b805bb81461064f0185e0497c132e04f2016b20601819d806ef81bde043440f6205580199c05c1414b60652414f9073181814075a01949069dc162506b5811c3044fc14fa039d81bb606e1c17d104504121b06d9c1a02049d8112e0709c1b4d03f241fcf07a4c1db604f50141c063041ded052540deb067081d73074141538084b0186a072741dba075401e3b0706c184706e341d3b07580191b05ba01eed0708811160802419ae057641f8807f101663053d013d4053601cf306d8015d6040cc20b8081241d8308aa013c2049f013120449c1bc905398239f069f01f3b07f6c1d11055180f52075601a490502c15f304bd81852069b81acf0872021dd075f01c62074f4239e064ac1deb046100f6504818152a050b013b004e8411ef04e5415fa03600133e03dac102703e401397031e817040445c1104019300ccf031841498033ac13f3045740d19026f811450386c105d0401c14770448c0c9004e9c1114047a00eb405f50136304cb0105d058f415ee03b040ec204510144005128163c0607817c40365c0cab04a60148a0515c0ff405658124e064601614062801507055e8130a05d9010580434c116602d3817ea0501811da037e40ff8059ec12ea039680bfa0597418050366c190a0689c17890402011de050801a9803d680c3b05714161306644122a06b40147405f04184405cb816c60615c13df06000173506550170f053e81a1d05ff810a706eb811cd04b901b29061000fdd04000108d0483016e505c5c1360034cc1c8806b7c18c506fb00f72042700fce03b3c1745045f01f3e04d401a3b0719c18b804aa80cef061a0165203db411fc038ec15350593014bb06e281d74065501761065341fb405c4418fc040a00e45042b8146604138114c04b2c11650476414ee0312012c503b2c0ef903898138f031081368042440e4c018340c5902c3813300298c0fc7043340cb302530103002f380f4403844131d042d40bf004bdc0f74044080e060575011a3048f80efb04eb41536039e40e30042b01404047901494054f814ba033d40bd60464010780479c0f9404c50101e056501520054401207050f01150051700eb0036d010c102a1814c804ef8111802dfc0f4304a7c1192038580aea0498c146d033fc15ea05cd81525039601149050801714036000aef04a64133d05e6411060612013900525c1562056d0150a0526c11e90507c140f05ba015df04fe8159904f680d56062b8116d045f81715059b80ead03ca010510418013c7053ac10d00336c18b405bec16ad069400f3a041a00f0e034bc149003cf01c4d0495015df06b9c1470041500ca705ff0149203bc4105103784145e053f81163062a8188205a8016610559c1c680583416c2036b00cb703db01306034c00fd9044880e2f0415c13610278011fa0394c0dc8034100ebe02ce810440389c0dbf014740a850299011950295c0c8503c740ba4020740b68026240f1a03474114103fdc095e0497c0ee4038900bf4050900f57041600cfc03c34118a02c180ade03a600ff803cf010d40492812f602f380a5503d880eec03c0c0e84046300d4904d70138e050200fe504c7c0f9a043b00a24028c80e1b024d8132404aa01103029bc0e650443c0f3d0337809d403f6c123102cac144004f581357036500ece049a41352030cc0a2f03cd410dd049c4102805b38110c04874126c0501813220476c1082044bc11d30546010a3046a01437048a00c2f053f00fe50371813f1051900c75034980c8c03d4811b7047040e4102d3c154404e8c156505bb80c85036b00b96030ac127e0370018a10454012eb0565c116a03ef80a3f05b2c11b8039240df303328122704f000ee305560156e051e815a1050541a0405204152e0294c09af030300d92029280c5e035140ce1032f00e9d021a40eca037400b8c02c100d1601e400ddb0340c09a5014740a00027400ec1026e00c030318c09c401e540afa01d240c4003108103e033940718034340d700364c0a7f040d40db902d880b06038d40f22028e409d7034c00f5d031c00efc03dd00fee02bc00a1502ed80d7c033a40a5d033500b17047b81246045b80d9303ce80c4203ba809af020e80dcb01b8c1048041dc0efb027c40d310401c0d99031b4077e0395c0f6d02b141338046f011d7035240db403ff8111402b8c0918036ac0f17046840dd704fb00fa703f2c10a2044e8112a03a040cd2040b40e81049280ed3039d812f303cb80acf044580be002d4011db0489809e702fa00bee0336c0edd041540d0d02a9c1376045441275051f80b26032cc0a9802a8810c2031c015bf03cf81193050bc108a036a0098904fa81041030480ce302a68119b045980d13049201376048401132046c41660040601204022cc07ff027300c3a026a80a9e031a40b3302bb00c5d01f100e3e030800916024700c3e0167c0ab702c2408b5011a408f801e400d11024c809ed02ec4084e017e408dc01af40994029840eb10291405d403194093802ba4087c037940d8302488094c031dc0dd602544096102dc80b0a028500e00032b80b7402a40085902a180b48029f409c5029a8096103ae00f82037380c34036380a4c034a808c101d180bff016800da203d440bad024d40c6f030f00c5902e7c05a202d9c0c9501d200e2a03cf00d70031400d2a03cb00f1c0258c082702dd00ddb042440bc1041e80eed032d40e0803c600cc00315409e80397c0cc903bcc0d87031280fc602f90094b03d080ae002ae8105a040c008b302dd00b0402eec0c370379c0ca70274810f003c6c0f170443009a2020b00788026a00d5802e041345034f40ef704b3c0cf4028fc07d504a900f17027c80abb027700f3703c200afd03ec810fc03d6c104203bbc11f503b10105001f84069701f680b9801ccc097802c700aeb027d80ada01d600d2602f300730017ec0aa40158c0a4502b48073b00ed408f801dc00b43024c808d502784069e016c408c401a940924029840e21025a804e702f84093802aa80840027740d400173408dc025fc0bde02004093302dc80b06024680c4702dc009f20298007c901cbc0aca028dc0923023c007c4033c80f2202f100aa4033b0090802cd8064101d180bff015f00c58033240b75024d40c3f029880b9c02e7c04e502c140c2501c900b30038700afa02b400d2a02f100df00235c082702ab00b9f03c5c0b2103a880eb702ebc0d0c035a00ace0300408da0361c09e70359c0c4c026900e5802b0808eb03a380a5c029380e020379006550271009e70271809c10347c0a760274810600387c0e1503ac007fc020400764026a00c8c029841201030440d27042600c600271c07a503f100eda027980a4b027100f370392009a9037c810380386c0f8203784105702fac0e4601b9405e301dd80b420180408ac025f808eb025080a12015800c4e027e406da012ac09f80157008dd02308069f00c9408c2016b80a5f023a40605025cc060401394086401854083e01f340ca602180049f02ebc08f9022c80687025640b6801494089c01c3c0a9a017e4072b028b80af1024680b6f02dc009f20243007bd01bac0a9a0284c09010213807a4033c80d6d02f100a6602d18087202bb0052101bb00acb0150c0b4802c1c08db01d300c09029600af402b7c041902b6c0c07018c40aea037080adc02a140c0a02bc80daa01d3c07dc029c80b07037dc09e0036980c6f029ac0cbe02be00a7402f2c083c0358c09430332c0b98024000e2602788086d038e80a0e025980dc00331005f502050088f0258809350327409f6025f40e9c0347c0d55037f806dc01ed8065a01d340b4c027b011d7026040c7903e700c5202504073d036780d3a027400a27025480e23030680927034900f72034ac0f58033840f3702f1c0d4601b9405e301dd80b420180408ac025f808eb025080a12015800c4e027e406da012ac09f80157008dd02308069f00c9408c2016b80a5f023a40605025cc060401394086401854083e01f340ca602180049f02ebc08f9022c80687025640b6801494089c01c3c0a9a017e4072b028b80af101fd00b6f027d808f60243007bd01bac095f021f809010213807a402e880d6d02bc8096a02d18087202670052101bb00acb0150c09c002c1c08db01d300c09023780af402b7c0419025cc0b26018c409dc03288092c02a140c0a02bc80c3001d3c07dc025300947037dc09e0032d80c6f0249c0b0e02780093002af4083c0304c087102d2c0b98024000c40022f0086d035280a0e025980cee02dd005f502050088f02588089f02a7409f6025f40ca402f7c0b9c032e806dc01ed8065a01d340966027b01057022300a8103e700ad202504073d036780d3a027400a27025480e2302ac8079f02cb00d320302c0f5802ca00dfc02f1c0c56019b405bf01b580a760136406bc02578077b01f0808e200ee00bee02418065a00e6c0884014a806d701e8805b700b74072a0150807d7014e0050f0208c05040133405ca0173407d201cc8096e02180048b0294c088001ee8053a0208409c40108407b2018940912014c406830228808ba01a9009670247806f20207805d1018dc086101f6008b90203805f602a380ae6022c807fe02c1807b202508047f0161008bb0133808d60261c089f019280b0d022d00a36026f00401023240a84013d8092c02ad007f6023a00ae40250809b201cdc0476020f007f102dbc093802ed00bbb0205c0a58024b008d2026ec083c02afc07ef026440a5c020700b5c01c2805e502d6008fa021000acc0265005d9019f808470240807d30252407c8021980b06029840b4a0312805e4018f0052801b50088a01cf80f07020200907037800908022e806f5032b80bd2026e00757022900b6b02408066d02b980af202dbc0d78022b80d5a02bec0be0018b405bf01a3809f60116c069c0221805fb01d8808da00d900be602388063600e4c07760141805b701e8805b7008d4060a013480757014c005090203c04bc011b404b20173407ba01a8808f602060048b0264c07f001d6804c20200c09040105407b20184c08dc0144c05c301e9806c20189008c50237806f20206805c90183407f501f6007b901e8805ae026380a4601fc807ce02a380722024c804610153007e30118808560257c086f015c80ac50221009d602030040101e1409ac012f808ec02a8807f60236009a00241809620197c047601f3007d902984087802d500a7b01f840a220237008c20202c083c02994072f023c408e201f980b3c01828057502b6808fa021000a3c025c005d9019c8074b023f007d302364075c018980a340283409fa03128058a016500480016d0083001c980e650202008d702fe80908022e80665031780a1202410073f020500a0302348066d02b500ad602a3c0d3801cb80baa02ba40bb0013dc04cf0150006a800dcc04f201b28053b019e006b800b5007f501fd8054e00dcc070601150058d01ba80399006d005d20120406e1012e004c901c4c0410010e00485011a006130175806c8016c003d701b2406bc01af804640183c074800fe4075c017cc0888012cc054301bbc06aa014a0078101ee0063801f600536012b407eb01e70057301a980556022a8088a01c80059a0228805c2019880461010f807b100f00074801c1c05e40138808c40202008d201cd0038901b9408da012a8088c02868077601e8008ad01cc806da01648040c01780065902564066c028d0091301cc409c202178080e01e740718028b406b101c04081601c680aa4014c804be02808073801e1808ec021c004710176406b30191007a901d64071c015d80940020b40848028c0053a015c004380158007a2018780db501bc0085702da807e801bb8063c0296808fe01d4006cb01a3009f402020066d029700976023ec0a9201a300a1e023140a360133404bb014d0061800cac049001b1004bb017e806b400a90076501d98044000d54068600e30056501ba8038b006d0052a01184069b0122004c901c4c03da00c600485010b005cb0175806c801678038701a0404c4017f8044001794072800c9c075c017cc0768011cc050301b2c0686014a006e101e6005f801f6004e20126c07ab01b700573014b0055602268088a01bc0059a021b00520018a80461010c8075d00e6006b80182c050c01328078401fe8088a01bf003610199407da012580886026b8076401c40089901b78068600f8803dc017100641024e4059402768089301784081202178080401e74053202554068101bbc073601b900aa201388046a0280806cc01e18087c021c00471015e4067301898079101d1c05fc01258074001f4c082802758053a015b0033c015600712017380c7101bc0083302c28076a0119805ac0242808be018e006a7017b008f8020200661026a00940021f40a6e019f0093e022fc0a360133404bb014d0061800cac049001b1004bb017e806b400a90076501d98044000d54068600e30056501ba8038b006d0052a01184069b0122004c901c4c03da00c600485010b005cb0175806c801678038701a0404c4017f8044001794072800c9c075c017cc0768011cc050301b2c068600fa006e101660047801f6004e20126c06d9016300573014b0055601968088a014c0035a021b00520011e80461010c8075d00e6004f80182c050c01328078401bb0088a01bf00361013ac06b401258070c02098057e01c40089901b78051e00f8803dc00f30056f024e4059401f880893014b4071d01db806c001a84053201ff80546016d0073601b9008f200f28046a0212406cc01e1805f401d280471015e406730189805fc0183005fc01258066e01b78071001fc0053a015b0033c015600616017380b4b0150006b902c2806980119805ac0242808be018e006a7017b008f801b100565020b8082801b100a6e013d007d6022fc09280133404bb014d0061800cac049001b1004bb017e806b400a90076501d98044000d54068600e30056501ba8038b006d0052a01184069b0122004c901c4c03da00c600485010b005cb0175806c801678038701a0404c4017f8044001794072800c9c075c017cc0768011cc050301b2c068600fa006e101660047801f6004e20126c06d9016300573014b0055601968088a014c0035a021b00520011e80461010c8075d00e6004f80182c050c01328078401bb0088a01bf00361013ac06b401258070c02098057e01c40089901b78051e00f8803dc00f30056f024e4059401f880893014b4071d01db806c001a84053201ff80546016d0073601b9008f200f28046a0212406cc01e1805f401d280471015e406730189805fc0183005fc01258066e01b78071001fc0053a015b0033c015600616017380b4b0150006b902c2806980119805ac0242808be018e006a7017b008f801b100565020b8082801b100a6e013d007d6022fc092800fd404bb00ed005c40070c0370017b004bb012d8059400a18075001378036800c94061a00a40054101ba802d7005f8046601088059f011e004210154c03320091804070109804f3016e806800149803870191402de017f8044000fb406d800b7c0714013dc066c0107c050301a54050c00e50062d014a0043201eb803bc00ccc0649014b00513012d004de017e00852012c8033c01eb0046001140039d010a4062200b9004c2012ec046a012d804fc019280842019c003610126c064400dc0068e01998052401c1008480139804ee00e44039600ea004af02064041a01c400813014b405dd01bc006300188404a2017f803cc01190065e01290088600e80046301b24068401c6805be018a80471014e8065f011d804ee01830054800ed805ae01b7806d401cf004fe01268033c014e00616016f0090b014d805d902718069800d60047101e08085e0146004ee01018070001a3004c501ab80828017200a0201358077c018dc077800b54033b00ed005640062c02d0010b00425011580594005b8073801358035000c9405ca00a00050b0177002b700578041e00f9804bf011e003db0134c02ba0085802e700cd804d300f08065800f98032701914028e01690036800f34063600b7c06a8011e406360102c04310115404dc00df0061b014a0040e01d9803bc00b4c06250148004d300f7004de017b0080a0120802fc015b0041800d400373010a4056e00b10037e00eec042a011b804f801928079a0166002410120c064400c40068e01818052401a9007b801298042e00cc4039600ea0045f01fbc038a01a0006990149c051d017280630017c403fa0173803cc010d0065801290088600e8003c3018e4060401c68053e01668047101248065f010d803ee01830054000ed8057801ab805e401c3004c20120802f400f400608013f0090b0125005a9026a0067800ca003e101b0808280144004ee00fc805bc01950045501ab807e80156009e200ff80740016dc0578005f802230099004290057801aa00b7002ab00b38041a005b8073801358032600b98054c00a0003fd010b001c200578041e00f980306011e0035401274028a0085802e700cd804d300f0806580089801ec0132c028e00ef8036800e7404bc00af004f8010b805af00de003230115404dc00a700579011a0036e01d9803bc00a6c04d501000031a00e98046001330080a00e0802ac00dd003fa00c280319010a4056e00b1002f200df0042a011b804f8017c0060501660019200b4c04c400c4006220145804a601a9007b80117803d400cc4039600dd8038d01cc8038a018b004e000f9c03fd0148805a00140403d6011f8037800f4805800119007e400c0003c3012e4040c014880502012a8039f0124805cf00fb8038e0139804b000ed80460016c8053001ab0041a0120802f400f400488013f0075b00fb0049b022d4052800ca003e1019c406300144004ee00fc805bc0141003bf01680066e013a007ab00d2806680163c050c003f801a3006f003e100458016a00b7001cb00838034200548071400c98032600b500516009a0039d00c3001c20057802ce00e58020600f1002580115c028600858026f00c98035300f08055c0089801ec0130c028e00e78036000d8403fc00a78043800b78051900dc802c3010c4037400a3004a700f6002fe01b18029c0092c042100e20030200e78042a011f006c600d48024c00dd003ee00ba8031901044045600a50026200c68042a0115804d401640060500f60017200b4c03d400ba005920141003e601a40077c00f80033400cc402be00a58035b01890038a017b003c000f9c03fb0148805a00131403c6011e0037800f4805620119007b40084003a3012bc03e400f8803e201190035f01248053f00f68038e012c0040e00ed803e2016800470018f004080102802dc00e80041c01300074d00db004410216c04ce00ca003d10198c04b001320033e00ed804340121803b5015c005f0013600773007e805680159c050c003f801a3006f003e100458016a00b7001cb00838034200548071400c98032600b500516009a0039d00c3001c20057802ce00e58020600f1002580115c028600858026f00c98035300f08055c0089801ec0130c028e00e78036000d8403fc00a78043800b78051900dc802c3010c4037400a3004a700f6002fe01b18029c0092c042100e20030200e78042a011f006c600d48024c00dd003ee00ba8031901044045600a50026200c68042a0115804d401640060500f60017200b4c03d400ba005920141003e601a40077c00f80033400cc402be00a58035b01890038a017b003c000f9c03fb0148805a00131403c6011e0037800f4805620119007b40084003a3012bc03e400f8803e201190035f01248053f00f68038e012c0040e00ed803e2016800470018f004080102802dc00e80041c01300074d00db004410216c04ce00ca003d10198c04b001320033e00ed804340121803b5015c005f0013600773007e805680159c050c003f800fb006780267002d8014600a98015f005f8023400548048c00c9802c6009d0049e009a0039900b10017a0057802c200c18019a00e80025800c5c026600858026f00c98032f00c08052000820019800ed4027200de8033c00d8403b600978042400b78051100ca802c3010040354009f8045f00f1802fc019f802540092c042100de00260009f8036a011d806a200d20023a00d88030e00ad0031901044043e007d0020e0096802e600fd804200146005ff00db0017200a8c039400ba005560121003e60153005cc00e8002920094402be00860035b017b0028e010f0039600c1c03bb0145804b0012940326011e0037800a38053a0119007000076003a300ebc03ae00f88038801190020f01248051f00f68035e01080038e00d8803b2012c003f2015a803f000e2802c000e80037c00f10068d00d3804410210c049e0099003b10108c04a201140030600ca804340121803b501580044001000058d00778050e0159c04e8003f800fb006780267002d8014600a98015f005f8023400548048c00c9802c6009d0049e009a0039900b10017a0057802c200c18019a00e80025800c5c026600858026f00c98032f00c08052000820019800ed4027200de8033c00d8403b600978042400b78051100ca802c301004035400608045f00a8001ac019f802540092c02ca007c00260009f8036a00bf006a2009d800b200d88030e003d0031901044043e007d0013c0096802e600fd8042000c6005ff00db00172006b8026e00ba0039600a3002660153005cc00e8001420094402be004000220017b0028e00c90039600848020200e58037000bb0032600bf8022800678053a0119004c00049003a3009d003ae00f88019000d58020f01248051f00f68023e008a0038e00d8801f2009c002f600ca803f000e2802c000e8002aa00f1004560067803600210c02ee0099003b10108c04a201140030600ca8043400d80022000f9802d800ce0058d0052004360159c03f8003b000ef004f0023f00200011c00858015f00520020a00538045c004b8017600940031e00520031900b100174004b8023200a98017c00dc001f80091401be00828023700c7801df00b0804b400820019400ed4019a00de803240094c039e00738040c006f803d1009a802c300f4402e800548041f008c0019c0199802180085400ca005c00224009f8036a00ab006660079800b200bd8021200370027900fc4041a007d0007c00800027600fd8022800aa004ff00db00162006b8016e00ab0035e006e80266014f0053c00a48011e0064402be003d001b4010b0021600c6802ee0084801d800bd8031c005b002d20076001ce00560047a00ba804a4003100393007d8039a00e68016000698020701128051f00ce0022c00810038e00a280182009c002f600c9003f000df802b800d0002aa00e1002dc0067802880180c02e200930038d00e34045a00a80025200948033800b80022000da002a800c68053d00520043600e04037a0022000d3003a0016700200007c004d800e7002f0019e00538022500458016200820025e0048002d90087000fc004a001de007a400c8009d001f80071401a20077401dd0078c01a00091002bc00510017000a54017000a880264007cc025e00678024c006f802b1007c802330086002b200188029f002c0007c00f7801fd00764007000380017000968032e003f003de0025800b2007e801fa003700279009700342006f0007c006c0022500d50020d007a0034f00c00014a0043000f000a20025e0059801c600fe0030500888011e006240264003d001aa00cf001e000a680226004580168007d8023c0040002b20064801a600420032a00a58038400310028500650029e00a0801600066001e700ad403ff00b3001f400748033a00908016400880017600990034800d38024000b50015a00ab0025e0053802760114c029c008a0034e00bf403420096002400090002b1007c0021400bf0024e00aa803f900520023600ce403320022000d3003a0016700200007c004d800e7002f0019e00538022500458016200820025e0048002d90087000fc004a001de007a400c8009d001f80071401a20077401dd0078c01a00091002bc00510017000a54017000a880264007cc025e00678024c006f802b1007c802330086002b200188029f002c0007c00f7801fd00764007000380017000968032e003f003de0025800b2007e801fa003700279009700342006f0007c006c0022500d50020d007a0034f00c00014a0043000f000a20025e0059801c600fe0030500888011e006240264003d001aa00cf001e000a680226004580168007d8023c0040002b20064801a600420032a00a58038400310028500650029e00a0801600066001e700ad403ff00b3001f400748033a00908016400880017600990034800d38024000b50015a00ab0025e0053802760114c029c008a0034e00bf403420096002400090002b1007c0021400bf0024e00aa803f900520023600ce403320018000b0003000128000200044004600038001f001800053802250045800ba0067000e40048001200041000b4004a001de007a40098009d0009000570012a0077401dd0078c01a00091002bc004800138009a00170007400264004d800d6003f0017a002c000f80039000f80086002b2000480164001f8003600f7801fd00548000c0015001280066801360028803de00168001c00710016a0002800e4009700342006f0002800420022500d50020d00308019600c00012000250005000a20018c00138007600fe0030500690002e00624026400100005a0051001e000678010e001b800a00065001400013001da0014800560015001b0006f8020a002200285002900268004c80052002a001a800ad401c8008a80104002e801d20090800a0002600106003a8019800d38024000b5000e200ab000f60034000f60087000dc008a0034e0090001820096002400090002b10044000f4004f000fe0062803a8003a001e60091801b2001800070000000068000200044000e00038001f000000047800e1003d800ba0027000780045000b40017000b400480011e004440098005500080002d000ea0077401dd006ec01500069001a40020000b8002a0015c002000168003f800ac002f000a8002b000ce0039000a40054001f200000010200000000000798019d00528000c0000000e80046801360000001e600000001c00290014a0002800d80085001f2006000028003c001950085001ad000c800f400600010000090001800960003c000780046006e0019d004b0002e005c4025800100005a004d801bc000780108001400030001400050000c0017a00108005600150016a00658005a001c0026d001500128004500052002200148009b4019e007880084002e801aa0078800a0002600088001e8015000af8021c00a10009c0087000660034000b60067800dc0087002be005a00164007b00228008a002810040800e40037000fe002280168002e000c0008b800b2000600040000000018000200008000800020000a00000002800090003000006000f000000030000000010000480036000a00030000380024000480009000120012000480019000a80015000540018000800012000b4001800090000380020001400060001b00006001500080002a00078000000012000000000001b000e0000a8000c00000007800078001e00000006c00000001000200002a0000000900023000780048000000012000d80023000f0000000040003c000c0000900018002a000000000000000036000e0001b000200048000a8000c000000007800fc00000006000000000c000000000000c00036000600010000c0002a0011800000010000b40009000a8003000040000700100002d0003600188003000018005a0050000000000800100008000a800360012000310003c004800030000c00038000d8000a0051000d80024000a00060001500054000c800048005400028000e0018000d8002000030001f80050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def cum_T2a (i : ℕ) : ℕ := spread 18 8 (Nat.mod (Nat.shiftRight packed_T2a (Nat.mul 2880 i)) (Nat.pow 2 2880))
noncomputable def tier_T2a : KnotTier := ⟨3,67,160,xs_T2a,knot_T2a,ceilKnot_T2a,cum_T2a,cap3WithInv inv1000 inv125⟩
def xs_T3b : List ℕ := [792,568,956,936,778,958,784,376,856,488,496,592,598,952,994,588,868,736,876,948,928,698,756,584,848,752,656,536,864,944,878,986,648,396,392,368,552,758,728,676,748,456,296,556,872,974,192,176,388,664,578,668,336,794,288,744,528,384,912,352]
def knot_T3b (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0xfa3d4f03ace6384dc35cd2334c830cbe2e4b42bcaa294a026c962448c21c821f4781cc6e1a46417c5a1545012c461043c0dc320b42808c1e064168501183c0dc320b42809824088200781c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 (Nat.mul 10 i)) 1024
def ceilKnot_T3b (r : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0x5757575757575757575757575757575757575756565656565656565656565656565656565656565555555555555555555555555555555555555555545454545454545454545454545454545454545453535353535353535353535353535353535353535252525252525252525252525252525252525252515151515151515151515151515151515151515150505050505050505050505050505050505050504f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a49494949494949494949494949494949494949494848484848484848484848484848484848484848474747474747474747474747474747474747474746464646464646464646464646464646464646464545454545454545454545454545454545454545444444444444444444444444444444444444444443434343434343434343434343434343434343434242424242424242424242424242424242424242414141414141414141414141414141414141414140404040404040404040404040404040404040403f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a39393939393939393939393939393939393939393838383838383838383838383838383838383838373737373737373737373737373737373737373736363636363636363636363636363636363636363535353535353535353535353535353535353535343434343434343434343434343434343434343433333333333333333333333333333333333333333232323232323232323232323232323232323232313131313131313131313131313131313131313130303030303030303030303030303030303030302f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2a2a2a2a2a2a2a2a2a2a29292929292929292929282828282828282828282727272727272727272726262626262525252525242424242423232323232222212120201f1f1e1e1d1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 (Nat.mul 8 r)) 256
def packed_T3b : ℕ := 0x8036a00da8036a00da8036a00da4731200da5e6511cc48036979948036a00da4731200da5e65200da8036979945e65200da4731200da8036a00da5e65200da473111cc48036a00da8036a00da8036a00da8036979944731200da5e65179948036979945e6511cc4803691cc48036a00da8036a00da8036a00da473111cc48036979948036a00da7dc81f7fe7e555f8037e2a9f60446541f4b75d36117657e03976cf7da79f74c465f1f6e05d041f8187d4a977055cd9df76a46bc9f9ac7d801f8e85c2e9f596468b9185a7e3e5f8087d92df9077eb41f6067dcb9710e46125f9015d9d172f87dfa5735e5d4e518a27e211165e7ead9f8e47df49f9ab7e439f8e5469f918277d619742e7d9d5f7fc7a7ddecd47c3fdedef7b971eb6c44dfde9755b7c111f97b5a1701d7b3a5ed7e45389eb755b379edb87aeb16d435afa1ec764529decc57af79ecd2598cdecb04564d130a7baf5ed1a7b181ef237bac9eb827baa56872451bdeffd5b67d69bb7af096bcc5b191137e7b6d90fcf7c679ed837bdc1ef077c695f1ee4518911a57a8316b7c7beadee9078455e38a792cde19f79445defd43025e2575a5d50c3278aa569bd78549e414438c1e35759e65e29f78bbd67b759049e1164404de39d78345e37257f69e1e94406d0ec6790f5e66c78d79e3e7792e1df1279635613743ef9e3675a681621e78de965fc588390eb079491079d7a351e32478f25e39f79c61e73e442310bca77eb964b279535e51c75b9dd955768cdd76776b15d5b941aa5d7a55868d0808762f161be75059d89542639d83057b8dd7a1769f15e0657575d7b442ea5d97875f55d914562cdd82542695091176b49da3b76199d6e276ac1d4267684d594542d89dabd57e1558f0765515da0566490a977653d02f077651d8a3766b5d9f177801dd4a42cfd063674c215c4e77565d8737344dd13573409ca9074245caa7405fdcf8656bb102877367159c371841cc0f409bdd1b056329cb3e74af9555756129ccf240d05cf527307dcd4053e4dcdc54114d01a773ff1ceec73ef9cb3074159c7d5735c5532d40e35d02b5618151ee73e99572b5433504d173974ff6674889cf8673349cf8774b99d1a5410c50084722cd541174455cdb3709b9c691716d1c3b67133dc3093f555c527545f4fcb370771543a6f4c1c3303f95dc4d854321c07e720b150b054aadc6d83fe11c34c70a0dc328522a5c1f33ffb0fc16718c1c6e971481bf7e712c5bd27719ad4b4d3f71dc833546c9490c715a54f0f52d2cfff97140cfb3772185c6d071209c3a5726a5c8f840848fc306fa1d4b8b71915c5896e781bdb96f2bdb9276e725b7103daedb9d652ab0f7f56de914e346d619b9ae3e00dba6a51e11b8566f19149be52acdb9753e2c1b93e6de55b93e50255b9633e360f6706f6bdbbad6e625b6866ef2db4a76f27944fb3ddcdbc2f5288541ad6ecfd4a0d51848fb156ecf4f81d6fdddbc0a6e111b9047025dbf263ec10f6ca6cb5d45976ededbb476b561b0d06c325afa76bea1ac843bf9db07350970f33d6bce144bc6a719adee3cb9dac084fef9adb96c5cd405b515c1b03b3c2a9aeeb6c01daf724e219b0593cee0ef8b6cf11b0436bf41ad426c195ac3d6bf093e273c0e5b42b509e5397f6c8bd411e4e7c4f45f6c628f4eb6d2d9af916bde9aeb16da4db5503d0d0f4566acb93e526c6a5af8c68891a6b669895a2c369329a16a3a895a5c74edf8edbc68e29400367e65a50c3b581a3544e4ada13b69bd538f44edb9a33d3a5a9a64f692f9a7704d11da4013bfc8ea596a711a56469719a3846a04da02569869379b3a759aa7e4ede532fd69bc53b6c4d0eceed16a220f2056ad69a5636921da5136a8e1a9023b120efd767f29351b69e19a882656ad9de966305986766bb19790389f19afb4c8d0e99a66d553414645cd984939ad19b194c7359885673452d664d045967d3799198da665e9965a4a8d19d3f39e7ce46867e999a7966f9999116768d978b661d92db3393099fce4c0b12dc7676b5337e4a2d8e7db66e08ece7679ad9a0166cdd9cef6736d9c0939114eae9659e12f4d67d819a7463ce594bf641f18d8864a198c2b37b818f634a638e11e647852ec462925905d387f590ab4a5ad8fc564e352a204b4498fce36af19210637818ee848ff191c838ae4deb264e4d900f642c5903f64fdd8a686427925c93831597004b105267c648392bf2492e4e52164ff8e5ab6541d90d7646f9918864875935e38554e4ba6370528b764c6592f26138588ee6214185b46209183e93663184a648580dcb4614e5259760b25845936fbd84a0485f58511622d521b048d05881e3555d8584618e184d446ca1860837b04d96f621758603618cd853361c998200625d11d843734d8c5e48a391dbd6171d2176479a4df3061f74dfa462a05895061e398706625a98c2336ff0e07a610e51eb8622ed876e5eee57fd8605497a685f3d579fc350297cb046afcd5ec5f2391e525ea657b1535eed7b5046ef57aa95f8b11ccd46b817bce3458d7cb65eead7c6c44f917af03638cd50b5f9317ea85f31d7ca45f73177835fc09169635fd97ff047331177a5f68519e445e88da265f624d836608657ead5ef917bee5fa25801d35cd8da2f5e2f517875f8cd7e845bb1973da5d65170fe5cc0d6f6c336ad709444a7ccf7c5c5d918405bcf56e2d343c56fd9450bd72095c6c913a444b8571143359d70495cd25707343319721c3477ccd9c5ce99733b5c39d73bd5cde96f2b5cd390e8c34f99757644e610d9d5cac511ee43c7cd4b45d4bcd34e5de09736a5cce171ea5d6b5774d34b14d4fd5ba0510b95d6b573dd595316bd05a455644a5a37d614631c15679343b88c7c9595790fc6586ad632b329ad6949436fd671a5a0c90cc24312965ad31e25674f598cd665540c59695533204c8745a8d1699c59e01697d59fd163e7599f507e633a9969bd4320d06025a4450bb740bf0cd225ad7ccce65ae81693759d3d676c5a2e56b8d332c4d0d95932d08985a72d67595725d5f5957d615cb85794d5a2830af55f3a41e78c1fd56e1108ea55e915af031b755d3e418855cba57e1106ee416355c3d311895c765767d5c373ee295e9b324c0c174581015f7e571295d9d578c15a0b57ca5001f31c69629341980ff7257dc902c93eebcc7a558390c84558d915f1f5799d5f1c583a562e7325c0c9c755ea8ffc7584bd5d3f54c6556fb559f9500d550814e862fadd52d54022cba955415103575384551d03074554783fb05514255cc4fd4d3f8055286301a1543e54c2553bd3cea952d1307c8bd205537153c254445515d556914d3455608f9e530499560d3f9b8f7b7556acfd443d94cc23555660c42356211551954c8154585612d596d310b8c5ae52df0f76155cad542751bd94ac452ea1471551eb1474a2e0054a293da04b72551838f95c5104d46412ea0d48323e0ad436853408f5e53db994a422eee547a8524c5471b3b20d48732f228b7fb52ee54b2452529463352925431c53060f3ba2ddc94d833d4a4efa0533a4f5e33bcb0bc5b52a48be365344d4a5e521094b3f5396d4eb32efd8c1ee51034ef305340d4b314fbd941d8508b93cf24ee013dbd2cc4540213c804b30a4eec4f4be4e6853f3d2d6413cb23bfbd3a5750948ef503c1893e572cb553c784f4b53d4139cd13d142de58b3035068540884fab93ad14fb0d36c74ff40ebbc2c4e141743bcdce8f55075cf04b3a644b6c34fc90bb06514ed3f924f3a1403950341426d2d898bc504e37ce86550b3d41d74c61137e24cd5531e84c4bd32012a3a1341339cb4abf84ca48e7b44ae7930762be59335f3954530034d970e4e93acb532d32ae3d30ee4ce1d2ebe3717d359e2bb38af274ed3534314d12933d24ce0931a74c8e0e4d42ae7937a639354e2094e3d4e89f37694afcd4d27cb2ce4e2bd34724cf9937744ca9934092b24cb42c4bd14e1eb4dd4532d84a4f12c124aaa92a1a49bf928922900928bb37f64a5fa4a8b8e2c248c71291e2a4092909371cd292f4b6f4e09c38add28462a3d52a564a1dd27ea35c5929db2a720a95b4c64d28bb4aa912aba4b27125e14a43cddae299d92edd386d0dc944b568e0d536534ad454b41caa6c4c06d2a784a7f12d8e4a8792cdd2a614acd4497a0d8c74b4f52a6e4769520804867d20b2474a11fea277e91e4c35cb49f2c47bd0dc7e46e991f4e28ba11df3355dd1e9a48924d5d2363c51d682897d1f6f47e751d9e33e81203729530a2ae49a651eb547f011fe44814d1b03489ccd3e528ff126a335b9cd32748c64d897346b8a7db48a54a2bd499351f8c480b92392485fd23e72959ca5fe46b9cd28f48e5d20ce453ad1820463c51412451e913ca26a0113a833f3898f345f80d33c4419917ca27aa115793384114fc45988d0a8347591122277cd15bb44a7514303224d160e282389e2a46d6114d245dc1146745e150f9545ee4cd5327bcd1a35344b8ccc246254d1d732bdca05b464c49b234705d1392454ad1aa545b6d1aff281bc9df944d34ce8f46a75165c42a210be9432550a54429950a50257c9092e31ec093fd430e0cacb422110aeb262910a703161109e743048c7ee31c6d0a2e261390cc442ce508d130a810bc826878985d43c110a7e430b90aa842f1d06ed43a1cc50926a8d10a731d44c3624354cc84e316d49a6c435c89312440850a0842f250eac433750f9d26ad0984342644c65543e6d0ac44048902e74067d0133401e5009623e70ffeb2ff588e8c403bcbfc03fdd9004b23a6100562faf5006740430bf2d2f9bcff03240d901a43fbccfecf2ea40ffb824790909f40a3100f0409ed0004406a4fd9c40bf8bd3f250b9025f2f6a4bc5540bf8bea92faa491f4408708ecc40c44ffff3f6dd021c40175025f24a8891253fd24bd1540acd00b43d448f6e63e5d0f99d3ddccf6d822990f4a22e194888c3deb0ba393d79cf5da23440f4c82e474f7573d378b98a2db04f657235e0f8573d824f5872c708f65223a588a923e620f8863dd98f78e3e3d0f4563e2bcb43823390fb272e3a0b4983e3f8b6512def08d2b3dbb888f13ed58f8bd3d924f9bc3e414fa6f23f288c9b3cff0b7413e9fcf6c13ab30ec963bf40ec753b4f0eb0b214a0e8fa2ce90830c3b4c8b5cd3b118ed2622044ec2e2c9acedfd3aad4b1592c064ea2f21b08ee713a824ea312a394ebef21f1084983b948ec903b074eda13bcc8e94f3ba10ad08219f8ef872c59cab733b2c4b1022c55c87c53ba6885f73cc70ed293b14cee123c998f2f6224a886503a4acaf433c84ceeab3828ce1d438a68e30138ff0e0711f39ce1e62b2907fa438a38ad57382b8e231206ece2402aed8e2e538750aa6629f40e0f72002ce2ea3823cdf5f289a8e335208147d3c38e90e53838c50e26238b78dfc3397e0a4a21fc78e5692ab94a382392c0a913294e482ef38d6480f63a164e26a38be4e26e39eb8e74420ddc831037a7ca7f73a2b4e34335bfcd97635bb8d654367f0d5241db54d6ac29c487a153607ca6e034850d9e11f00cd8f428e24d72e36640a40328cacd4621e82cd9683551cd76d270a4d79e1f3c4787e36968d95435f20d67e36788d22d368209d081dd2cd9c3289a49b2336a98a36d27b387df73636c7dfe37cfcd7d735c90d8d037970dc961ed8c7dd9347e4a0eb37978d91f32cf0cf793228cca3834334cc721bfe4ce482798073e73331c9b4030c0ccb551db64d1e026da4cb46345dc98932777ccb5a1be30cd7132d7cc9c024a2ccf561d81c727a33feccee333920cbdc3359cc8df32fd495561c754cfc92632893ee341e09ac324b7c7634331b478a6340f0cea733420cf2934910d0821c7e077f73200c985d34fa0cb8730f18c62b305dcc28d31498c30a1b534c52925d186d5b302e497242ea1cc3bf1c47cc5ea24f1cc0aa32108959c262ecc4921b008c3eb2fd9cc13222f78c1e41c7446cac31c3cc65330f50c175311bcbb38315008ec21b45cc62e253f08c8f31a28950923eb4719a31354725232190c621308d4c43f32028c71a1be2872552f5d08f7131c44c4e72e19cbb1e2e7f8b9f32ebd8b8d019968bacc23cd067f32dac48fd72c8e8b98f1a75cb89f226dcb8552f5a08d3223f5cba00196dcb7b12d8b4b67c20f5cb9e41b38066ed2ff04b9fb2ddb4b92d2e6dcb3de2ecec87f31a604bce222fe484e52f3888e192222c6b3b2e2b06cde2f4a0bbef2e20cba152fa78be4e1a2206b232c80c87ec2f6d4b9bb2b824af3c2b980ada32bf60acf3180b8b086224cc60822b814883029d7cb05119064ad6d20920ae322cb908695228a8ae1e1802caf832b668ae7e1f15cadc11a0f862c12d678ae122b914af862c32caa452bf0482c619450b29a21b407d692d09087311fd2c64472c04067202d0c0b0972bb58af982d1b8b532194f865a12a98c80b52c560af65288fca37b29038a41d2907ca39f16e44a5561fbd85ac22868080cb2782ca5ab17caca25a1eb90a2ab2a0bc7cf61f830a30c17064a50728d30a31e1dd24a443186e05d6a2aa14a3422949ca4e029f3ca0e9297ec7b9a186c0aac01f77c75c12a2187fc61e0d85f2f2992c60d72a1fca71d29578a5152a3d0a9dc18050620527d6c76d32a5e8a58e25e149c2925df099032640c96d1151049b7c1e08857202651c773a242b49c2115b909baa1d1d498dd2756c746d1dd0895a21507c99a12582895641b8749b8e16b9057e427c5c985826c00991a27b249625264c0731a169bc9ecb1d540711827e747a1f1bfb459eb270345cc9278cc9bf9266349beb270309d2d167b05d4225998720027b789a4623af88fd623f2c8f7f23d748e1f13f6c8f641b39c5038241186f702288091d714f5090b71ad44902324bcc6e151bd988fc2143b89055232888cb619d7c92141589c51b724adc8e1923ff48f3624fa88aaf245646b991522496a91bae068dd2502c704b1a63455fe246c8568b24d4891f7244649065246b494541586856ea235e46b052518091fb217a885d821c4084a520fb0832612cac844c19d4c4c41210a868c5208cc879b139f88777191ec853b21ba8671d19ad085251301086d320de8842e17b8c8521141844b9d2206084912159c84092253080dd2250c641d1382c8a0519900611421b9867e519588514c2205052c5226908a9d21730860a224d08bd513f5052a520d5862e321ce0876d1eb487b5f1fd007c311e22c7a2e11ad07ba1179ec48f51f0d05f7c1e7647cb4128907bdb1773c79981f1685f00177887b49111607c4c1ea907a2815ec47bf912d5044a81f5a87d2b1ef7c7aae1f5ec78551f6dc5c47119fc7f93178d459c11fa4c5e28173944c1c1ed384d98201987fad1ef407b821fb587fd5126684ee11e2a85b281f8487c771bc48714b1cad8704c1bcc46e160fdb06ef9160ec414d1c5dc5ac91ba4872fa10e4c72d915f486fc31c3b0580715b046e910fcd0707c1bf2070541473471a1117903df41ce6871bc1bf3c72761cf7c6d5c1c4bc54531007c7217160e451e81ce9c590a15b9446021cd904a881e1b073781c60c722a1d33075cf10a7848b31bc78543f1cd4c742718e6c674719a24645419a1062a60db4c65851486439291977c4eef185d464d10f7e46aee1434865351a17c4f8a13c7c64810dcd4651c18fc063c8119546b2f0f69039f61aa646878197cc68641995c651c18c784bf50ef1c6805139b44aa11a74450ca11ce03d041a1f441e91aa14696819f2468f5199ac68780e850436f194c04ad31a49c64fe173645df1174845be61729459db0cad45d5012fdc33a416c4c4b0415dbc5dc50e2205fc4124885ac317ff04b64122b05a580d3ac5c86164105b1a0ffc85eb60e920339a183985e3c16da85d5d17cfc5a1716ddc44090d4bc5f7312ca0442317e0c4a1e1083038421836c3b3718c145fa4174a8613017d3460a30db783b4b1630042c9179585cf414204545e1556850c814b144fe50b91c51a210aa42bce1419c430d13620532b0c890542710178502615c404064102bc53640c750524b140f051da0dd5453820cde82fff1582852581429451db151804dbd14be83c920c8fc5597104683b3f1558442380ea2c329214e58338015d04550f14e2856ec15a5457ca0c72c3633136ec3a4715768524411ddc4ac212a58469411d60463509cac49360eb3425ff11c103b3a10d7448ab0ae984b150e7d44353132083b6f0e98c487c0bb9047f7113d4471e0c31446fa0b7982d931313049a012084468b12d0840fe1298836360ad9c4a910ea4833b51329c3cea0d4f82d24129402a08136c44b4e11e084c97133284e2a0b4642fd81199433351268c4b7a0fb9c4012108983e9a0ecec3d750895c3efe0cc9821690eecc33f60e6bc3fb2098f83c330c78c3a7a103fc32cb0caa83fbe0a4ac3c1e0ed7c3b4f0a7bc3e6c09e902745106843dff0f2a43b670f9e0375c0fcb02d6209f0c403d0cb602a82107b4343c0b5a427f80f894237f1092841030f7084150102e8424a0a8182a0a0ed6c2c3d1015c3f540cc5437dc0d3dc31730c4cc2ec906c1c333e0aa701a320c5502ab80b4f4329808148337f0a14830f90cf4c2b5b0b244338f091e432840bf4c3031085cc33c7086d022990e99c322c0ca54337f0d0f030750ca30271a0804035d80abf8239c0e1f02e8808d5c22460d4ec1c430e0b8355f0c7f437ae0cee835350896022430ca98275e0c88433240bd642fb20c4742e0d0afdc2b0b063c42e9609a2417d80b4dc28860a9842e4007ce02c5c095242d050bdb427650a9302f5f08c342f720b36c2c9207bac2e8b07ab020cd0d17c2c350b53c2ef30c1102ab50b75c247e06ff0326e09f3821d70cce02926081a421080c5841a190cddc2eed0ba5c33380c60031c6081481df70b9a023ef0b9cc2d910a2d428df0b1242a6b097a42741058f4281e0834c158c0a4d4237b0944429dd0719027f607d0829ad0a90423fe08c902b1708818296b09c8c27cd06a7c29f3070141c920bd1c26f90a5202a030aaa0267b0a5dc1fd5065a02dc6095541db30b2c42496072001e770b02016560b8dc2b3b0a98c2c5e0ad3c2dbc07c701b5d0a3d01e100ac34291608cbc23dd0a08823080845c2129050cc237a0795c1303088ec21a30855c25cd06b80241007440244f092b4204b07af822c10748825430882c24850656023fe05d741aea0a640211d0908824dd097302083096841d7705f50281f082601a8c09ae42290067601c3d0a278138c0a7d426ff08e0027c40979c27fd07650177c08cb81bfe09584260007bc41f0108b381e0b06d541cc7043dc1e3106a50100307a0c1f6e0773c20c10599c1e24064901f17079941a93068081d5a06db8202f072bc1f61051b81fc5057b4154a08e301cbf076501e2c086401acd085cc16c30507022f806ea815bb086c41e5a05ba0191109088108e094ec207d07940219f08828234706d3014460758c18400813c20660730c1cd307ce81bbf05e60192103fac1c05066b00f33073241cd0066641fe20569c1c00061101df1071d41a05064281ab806a701e25068341b9004f181d1905448148b07ec419bb06d901c2e07e301843075ec163304f00214006aa014c7081b41d460541816d0086381050087f01ed107080206507cb81f3b066fc13da06cd417b00755c1d64062dc1bd7072a81a230581014f903d4c190905a980db306f3c185405a641c94052bc190405a4c1b350659c16c305630184805b8c19db0598418b8044c81baf0492c11620764c178d0654018a0072a0172706b1414c6040801f8205a64133b076741a4f04a4814d2077f80ce707aa81b31063481d9706dc81c4b05ba011ba0644416f006e2419ac05900189d06de816e304f4813d103b3015b0054a00d03064dc16900533419f204b6c150c04fcc17fe058b4157b0559015280580816d30520416bb03ef818e30455c10800680414e905cf8167b069141287065d4126603db01c6e056d41323069c018cd045e81415069bc0cd8071b0178905eb019b2061281b67058f81052059f015c00686417e1050a81553063b8143f0493011e3035fc1372043c80c8305d94142104d3c17820487c13960432414a604d0c1269046e813c004d281473049ac143d035fc16e3043dc0e3505edc131b05460138105f0c1137058bc0fe6031b819ea04c7c0f8305d2814820393011ed060bc0b170641013bd05440178405b9019e704c140f220549812a50636c150b04e68152b05b78131d04130105d033bc12e003d880c6b059dc139d04b54165204228130604174140a04ce411d3043e812d004c8814430483c12ad034dc15b103bfc0e050511c129105290136f0584c0f390522c0f8602fec192c048d40f0305bd01326037e010af05b7c0aab05ed0136304f601774055d017bf04b040f0d052a012510609c13fb048c8144105818114503e680f35032cc1154037a00bff057ac129d045d415ce04228125c037e812ba042ac10e003f2410a804b9813e30413c12250343414610395c0dbd04f64117904c1011750513c0d8904e0c0e1502f9c16140464c0e6d0584812420358010a30588c0a0b05db811b3048c0138e04f00164b04ad40dc904c4811d20555c13750474812910538010d903da80f050326c1154037a00bdc0529c120d043f413ce04204125c036c8124a03e2c10cc03ea4100604578135303fd410a502fb413f1037f40c4304ed40f9304c10109504f7c0d3504ac40da9029b41596045cc0e55058481242033c0107f0574c097f054b811630483012ee04c0014fb046740d9104c48117e0544411b50408810bd049800f9e034a80d4c031ec0f92033680abc04e0411c503ee412bc03b040f9603650104c0386c107203e6c0e74044e81133034dc0fa502fb410b5037b40aff0422c0e3c042c80f2104b7c0bcd042e40d73029b413ad042840e0f04cc0105c03180103f0518c097f04fc0103d042481202047801363045240d4904150116c044a8111f03f20109f048000d9e034a80c4c02fbc0ede031680a5c04d4410a503d3412b003a140f8c03500101c037c41072038840e74044a810b50339c0f8d02edc10b5037b40a57041ec0dec03f080ea3048f40bcd040a40ccb02414132d042840c2904cc0105c031000f7b05144083f04f30103d0424811300442012a3044a40cb9040601070042e810ef03aa00f6f03cc00c3602e300a6202a7c0e6a0306809dc04384100b03afc11b003a140eb402dc00fac0357c1015033140d42044a80f9502ff40ee502b340fcf037b40a07037840bc8039680e1903cf40b0f037f40b5c023e41231041440b17048500f9402f240e8b047c40827048f00f9d03be810e004030111b044a40c5903c300e72040480fb7034b80f3303ac80bd602d500a3202a1c0d7a02f6809c4043240fab036fc1000038640e3602cc00fac0353c0ffd02a140d42041d80ec302e740e0d029b40fcf0371409f3037840bc8038a80da903c4c0adf0371c0b5c0237411a10402409d7043100e9402ea40e830432c0747048f00edd039a810b0040301079043140c51039f00e1203bc80e73033f00f27037480b5602bd008f2025e40cd802e88095b041440ed3032640f7002d000df002cc00dfc032e40e05029240cf203f980e7d029f40db3027140eaf0363c09f3035840b20036f80cd703ae40a1f0329c0b5c020d41131036040983040d00e4c02c640d090423c0729046f80dcf032a80fa203a480fb9040140bca038880e12035c80dd1033f00f27037480b5602bd008f2025e40cd802e88095b041440ed3032640f7002d000df002cc00dfc032e40e05029240cf203f980e7d029f40db3027140eaf0363c09f3035840b20036f80cd703ae40a1f0329c0b5c020d41131036040983040d00e4c02c640d090423c0729046f80dcf032a80fa203a480fb9040140bca038880e12035c80dd102e500d6703358095e029000732025e40a9802e88095b03a840ed3029880e5802d000cd802cc00c8202cfc0e05029240b7803f980c3d027380ceb027140d580363c09f30314c09d0030380bc903424092a02fcc0b5c020d40efa036040983036b00e4c02c640d090381c0729041f80b9802d680df2033f40e99040140bca030a80e12031680ce102d900d370335808bc027400732025e40a8c02e7008fb035440e01029700e5802a600c1802c180c3c02bac0e05028e40b4203c380c3d027380ceb026740cda0347c09630310c09a002fa80bc9033a4080402fcc0afa01f840e7c03364097f036b00e2e02bec0c290371c0729041f80b8e02b880dba033bc0e9903ef40aaa030480e04031080ce102d180b510316008940260007320249408cc029f006c40350c0d89029700dda029800b1c024380a8c0282c0dc9024840b12032180c19025780c5b025d40bba0323c081f02fa40990027a80ac9032fc076402eb408ba01a980e4403244083f02db00cea029bc0bc70365c072903f700a9e02b880c9a033bc0e4503954082202b480b7c02f080c8702d100b190316008640248006c20244408cc029f006b40308c0d09029700dd0029800b10021f80966026340b890222c0a8202a380c13025780c3d0209409ba02edc07f702d640970027780a27032d4076402eb408ba017380d5403144076d02d500cea029bc0bab03624066903ea80924029480c88032cc0e4502f34080202ab80b5802f080c4102d100b190316008640248006c20244408cc029f006b40308c0d09029700dd0029800b10021f80966026340b890222c0a8202a380c13025780c3d0209409ba02edc07f702d640970027780a27032d4076402eb408ba017380d5403144076d02d500cea029bc0bab03624066903ea80924029480c88032cc0e4502f34080202ab80b5802f080c4102d100b1903088085601fe8067c022f4087c02868066c02eac0ccd029700da0026200910020d80906026340b890222c0a78028380c13025780a8d01f9409a802a5c07d302a1c0934026b809e7032d406c202e6c0882017180d4e02f04076d02d100ca40291c0b6f036240659039680904028800c58032cc0da302db407d2028780b3002d480b51029b00a1902a88071201fe8065e021b0082c026b8065a02bac0b89028c80d200247009100201808c00248409d901fec096a027cc0b53022300a1d01f44094e0250007a202a1c0894025a0098d0303406200296c085a016700b680290406ed02c200c440249c0b27033e40651037e80886027a80bb60323c0b6302d5407c2027b00ae8027600b01028c00977029c006b201f5805ce02130082c026b8065a02ad40ab1028880bfa023f008e001e9807c001dc409d901e6c084a0259c0a6302230099f0184408de025000736029ec07f2025a0089d02e5405f00294406da014c00ac80278406cd02c200c44022bc0aa7033e40651032000886026e80b860307c0b1d02ce4077a027b00a28027600a2f020e008c801fa005c2019b8047e02130067c026b8065a021f80ab1022880a3a023f0079001e9806b2018b409d901e6c070a0259c09280193008870184406e60250007360266806780216807c50277004a0022f006da014c00a000278406cd026380c44022bc0aa702b08065102be007d2020280a6602cbc08e602ce4077a020180a28021c00837020e008c801fa005c2019b8047e02130067c026b8065a021f80ab1022880a3a023f0079001e9806b2018b409d901e6c070a0259c09280193008870184406e60250007360266806780216807c50277004a0022f006da014c00a000278406cd026380c44022bc0aa702b08065102be007d2020280a6602cbc08e602ce4077a020180a28021c0083701c6008c801b68057c014a804240206c06540256805ea01c100a790200809ca02390069001c680622018b4094901cec06d801fb40778018f00837017c406b60199c05df01ed005520206807c502230047c01fa80676014c009b0025c40685025780c080221c0a8402748055c029e006fa01de80a66028bc085002408072601ef809880219007d701c6008b8017a804c8012a803fa0200c05e40244805ea01bd0092901f4008ea01970068001c2805a4018ac083b01cec06d801e040778018180817016a405060190c05df018d0050201ff807bb022300410018e8067201220093801e2c065d024280b78020cc0a0c02748055c0276006e801aa00a540275407c002018072601ef8097c01f9806b70175007e6015e803cc011b803360200c045c01b4805ea019d80743019a007ee0197005cc019a00464011ac0604019f805b801e0405fe0151806f70140404a20190c05df017b004bc018f805bb01b700398016e806180122007f40194005f401c4808f0017f00a0c01fb0055c02250058001720081402094073002018072601a98091001c380603017500744013a803cc011b8033601f6c038a014480482019580743019a007b60185005ae0156803c200e4c06040198005780162405f20111806a30140402f2017bc039f017b0048c01460047701b100368016a8049e011800774017c005ca0166006b0017f009bc01f20053c02090056e01720066402064070001f38052e019f0072a016380603017500744013a803cc011b8033601f6c038a014480482019580743019a007b60185005ae0156803c200e4c06040198005780162405f20111806a30140402f2017bc039f017b0048c01460047701b100368016a8049e011800774017c005ca0166006b0017f009bc01f20053c02090056e01720066402064070001f38052e019f0072a0163806030151005f4011b0039601158033601aec038a013080442017a8070d0182006360125005ae0146803b200ccc0586016200566014a40582010f005a30140402f20162c037701780048c014600457019d002f801600049e0113006d20163805220166006740174808e401e60052401e9004de01660054401fa4058601e1804fe019f0062a014d0060301000036c009d002e200a9801e601aec028e01308044201208070d0104003ae01250044601468022a00a100586016200422014a4047400b08036c0140401e40162c037701180034c01118031c01238020800f40049e0113005b20163805220107806740174808e4017a00524016f8038e011e0042c018c0041e01e1804fe014b0062a00fc0046e00f2803540098802e2009c001c601a4c028e0126803ca010a0068d00f800336011d003020146801fa00a1004ae011a00422012f403d200a48036c01284015400c0c031300ef8031a00e18031c010d001d800f18049e010b005b20145804c200f78066c0174808dc0175805100142802fe00e60042c01380041c0190804d6010b0062a00f80043200ce80318007a801a20090001260117001f800c48034c00e60044d00a70031800f9002f2012b801d0006c8034600e40026201000037800888034200fb4015400bac02fb00df802ba00ad001f600ed801d800c78045600e10037201098043200b400474011a80603014d004bf0135002c800ae002b200cc003440153c043400de005ca00d40040e00ce80318007a801a20090001260117001f800c48034c00e60044d00a70031800f9002f2012b801d0006c8034600e40026201000037800888034200fb4015400bac02fb00df802ba00ad001f600ed801d800c78045600e10037201098043200b400474011a80603014d004bf0135002c800ae002b200cc003440153c043400de005ca00d40040e007e801200037001220048000e001170015800858034c00b00031200680012000f900142009b80144003c801f60093002020100001780072001da00960010c00bac02fb007380176006d00166008d8016c005b802a600e1002e2008b8024c0084002fa009c8060300bd004bf00a5001e80092001da009f002000153c043400960034200b00025e0046801200033000f80038000e000bd00156006000310003000198005a8012000bd0011200878012c003a001c0006f0013000c40015800540017a00948010000a8c02b30043800f6006a8013400658014800478029200b400168008700228007f801ec008f0037b00750039f0075001b8005c00180007f8017000e7c03c800948030600740022e000780012001800050001c00080003f000360048001180024000c0000a80012003f0007000258006c001e000e0003f000700046000320024000360028800c0006c001c00024000c00016800b40011801000028000d2006c00090004800150001f801800050001440016801680016800d80040000f0001f800e0005a0018800288010e003c0007e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def cum_T3b (i : ℕ) : ℕ := spread 18 8 (Nat.mod (Nat.shiftRight packed_T3b (Nat.mul 1080 i)) (Nat.pow 2 1080))
noncomputable def tier_T3b : KnotTier := ⟨3,87,60,xs_T3b,knot_T3b,ceilKnot_T3b,cum_T3b,cap3WithInv inv1000 inv125⟩
def xs_T3a : List ℕ := [976,996,998,988,896,888,776,968,796,688,798,788,978,768,576,696,992,898,984,596]
def knot_T3a (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0x3e8f7bd4f2bc0edbace8b98e3b84deb70d9b5cd4b48cfb34cab20c5b0cc0af8bbae4b6ad0b1abcacaa8a7a94a2a809da6c98a5893a448ea3089a1c84a087f9f47a9e0759cc709b86b9a4669906197c5c96857954529404d92c48918439043e8f0398dc348c82f8b42a8a02588c208781b8641685013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 (Nat.mul 10 i)) 1024
def ceilKnot_T3a (r : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0xacacacacacacacacacababababababababababaaaaaaaaaaaaaaaaaaaaa9a9a9a9a9a9a9a9a9a9a8a8a8a8a8a8a8a8a8a8a7a7a7a7a7a7a7a7a7a7a6a6a6a6a6a6a6a6a6a6a5a5a5a5a5a5a5a5a5a5a4a4a4a4a4a4a4a4a4a4a3a3a3a3a3a3a3a3a3a3a2a2a2a2a2a2a2a2a2a2a1a1a1a1a1a1a1a1a1a1a0a0a0a0a0a0a0a0a0a09f9f9f9f9f9f9f9f9f9f9e9e9e9e9e9e9e9e9e9e9d9d9d9d9d9d9d9d9d9d9c9c9c9c9c9c9c9c9c9c9b9b9b9b9b9b9b9b9b9b9a9a9a9a9a9a9a9a9a9a999999999999999999999898989898989898989897979797979797979797969696969696969696969595959595959595959594949494949494949494939393939393939393939292929292929292929291919191919191919191909090909090909090908f8f8f8f8f8f8f8f8f8f8e8e8e8e8e8e8e8e8e8e8d8d8d8d8d8d8d8d8d8d8c8c8c8c8c8c8c8c8c8c8b8b8b8b8b8b8b8b8b8b8a8a8a8a8a8a8a8a8a8a898989898989898989898888888888888888888887878787878787878787868686868686868686868585858585858585858584848484848484848484838383838383838383838282828282828282828281818181818181818181808080808080808080807f7f7f7f7f7f7f7f7f7f7e7e7e7e7e7e7e7e7e7e7d7d7d7d7d7d7d7d7d7d7c7c7c7c7c7c7c7c7c7c7b7b7b7b7b7b7b7b7b7b7a7a7a7a7a7a7a7a7a7a797979797979797979797878787878787878787877777777777777777777767676767676767676767575757575757575757574747474747474747474737373737373737373737272727272727272727271717171717171717171707070707070707070706f6f6f6f6f6f6f6f6f6f6e6e6e6e6e6e6e6e6e6e6d6d6d6d6d6d6d6d6d6d6c6c6c6c6c6c6c6c6c6c6b6b6b6b6b6b6b6b6b6b6a6a6a6a6a6a6a6a6a6a696969696969696969696868686868686868686867676767676767676767666666666666666666666565656565656565656564646464646464646464636363636363636363636262626262626262626261616161616161616161606060606060606060605f5f5f5f5f5f5f5f5f5f5e5e5e5e5e5e5e5e5e5e5d5d5d5d5d5d5d5d5d5d5c5c5c5c5c5c5c5c5c5c5b5b5b5b5b5b5b5b5b5b5a5a5a5a5a5a5a5a5a5a595959595959595959595858585858585858585857575757575757575757565656565656565656565555555555555555555554545454545454545454535353535353535353535252525252525252525251515151515151515151504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 (Nat.mul 8 r)) 256
def packed_T3a : ℕ := 0x5e65200da4731200da8036a00da803691cc45e6511cc48036979948036a00da8036a00da5e6511cc45e65200da5df61fd5246921fddc7ed21fda67f37d1a8f5e1cd18887f0a978d77ef59fe8e7ece9fb4a5df8519bc5dc55fdf05cc19f90245fcdf9e87dfb9f7787dae115f15d56d14287e00574f37d8e1f90c7db35f8565d24916e85cb7df7a85bf21f65d45815f5667cac1f1be7cb4914655c8a1108f7cbcd71e67c679f4a67c6fdf49e5c36114d25c00df3b05a8a1f1d74542dede47b269ed887b9b90f855b9e10c1a7bc656e4a7b411f0f57b4ddefcb5b511116b5a6edefee59e39ec834487de91679f41e6427a2590b585ae1d081a7a70d6b6e79acdebd3797edea5f5a1550cb3599e9e976589dde9d543e71e4fc7842de2ed78c8107de5a19502c6795e968d47891de79178245e5735991d08f358935e6045809de39143349df09773a5dd8d77621040e59350feb77823166f57745de34f77285e14358d4907195814ddfb656ea1df8742989d9dd759edd9fd76519022a586c0fad976fb961907673dde2975fe5dc0a57c19047457541db3455fc1d9764226dd4b3743fdd50174b40fe1f57808f8a575c4d5f84744c5da2b74785d78256d290366568d1d5a054a31d46c40fd9cf9d72ef5cdab734f0fb4355fa8f4e9746815a9472d0dd2f772b15d2da55750fe26550a1cd6253d39cf8140371cb847197dcb1f72728f78d555d0f37d735f957a871ce5d01371c65cd2454a38fbb4549f9c9d652569cabd3f511c5ef7097dc71871688f40f54818f019726b153ac70a25c973708a5c9ec5399cf80653609c46751a6dc5cc3e899c26f6f695c33c70440f12e53cb8ed7d70b3550ea6f17dc4396f141c4b052d7cf62a52889bf554ffbdc1e03dab1bdd96e3b5beab6eda8ee3d53230ea9f6f3dd4b296dc0dc0d46e3a9beae52198f4b451df1bc224ef21bbb23caa1b8026d685b6196d460ec7151bb8e7f46d49d489d6c6ddbb2e6d231b9bc50de8f1065116db74c4e315b7823b829b3776b9edb2c16c660ea6150a54e6eb6c66544306bce5b75a6c3f1b1b14fecceeb25030db31a4dc4db1303ab6dae7d6a82dac6f6aaf4e87d4fd14e44d6afb541ee6a425b2446af25add34f6acebce4f97dadf64ce6dab2c39f99a91f68cc9a6a4696c8e4b44ee48e205699cd3f01691f9ad0669255a7be4ec00ea384e965a8a04c66da42539a91a25167a01a21e67fd0e2524ddcce02d68a4d3bfd67dc1a87a67cfda27a4da40e7b04db25a35a4af399da338cf19be6662019a5166b38de004bf48dbf36766533fd66a719efc665d59e344bfd4e34b4c43d9bcd4a9259a3e38255982464e71975f656d8dc824bcf8d9d56601530f2653f59c7a64ffd98b24bc2ce0094bba998e9496dd95ce375a194b663c5190d7642f8da1e4b1bcd5dd651792c0e63519966c63ed5953a4ae84dbd14a839935548981916136f39904662ee98b8763160d78e4a030d20c63c612983624c191e462cb58fce49ed8d8de49c018da1475318bd5367718c6c612ed889561d08d374491f8ce7f62921229f616718ddd61a7d8a6c49340d4ac48561897a4688184ab35ebd85045ff3583ad602ecd0d447b90cab7608691f0e5f77985655fac58590479e0d1bc4761580d845bbd817935b55817a5e8017f225f1f8ce6447168c7cf5f9d91bc15e69d82c25e9e17fdf46c38cd5c463857d0c450097bbb352a57c525d4b979005db00cc5a46188c4405ea4119cc5d39d7dfa5d7117b6345cd4c9aa45d2576e243fa1778734ced76b45b8c5736c5cd70c98a45178c1fa5d6c115355c29d79965c459763144e14c68644eb172aa434f171e43428971165a0dd6e1c5b4b0c6f244444c1745c34913595a52575585ac8d70db44008c4b0440d16dda41df16bb6333556b6e58f51665859ed0c45e4341cbe2c5aac10da95937d6ef6590316b5f427c8c174425a1666e410e9698b32d856663574c1631458be8bfde42654bb00595e90c355844d6b5057c9166bb41f80bef041999643c3fe7164e331fd5618d566f95d95574c0be7c41970b8db58639068d56ec5669e56f49632b41134bbd2407695e313f36960ce3159d5e6b552415a2355fd0ba0141068b7b556cb9027955e156106555455ecf4067cb9c83ff2d5a293dcf15bd2305b5587153ad15673549d0b85d40464b64155ad8fe7a541455dab541e559a73fc78b75a3e6c1566a3d27d55f82fb85539752591505d53338b73d3e67cb3ec54288fc2452605576b5288555e53e7c0b5923d7f54f923bee950542e81d4e9f50c494bf152ae0b4893d5f4b0a953780f7f151765532d51c354f943d980b37f3cdb14b283b90149da2dcc149454fdb948b1517f8b33a3cd84af35523bcf641500c14cd3504dd4b603cd20b1113c41146503ab7944d82d10d450d4e35143ae506f8ae533c3c8ae6750c1cf3564eae1472c4eab543913c180af653b2353ff6399a93f292c7a53fd74d2513e704f170ad7d3b220ac5d4f89ceffa4d90941984df6d3d073ab24ae1d3ad853c4637a3d39132bd1537d34c4a933cd4da88aa0938e90a76b4de0cea294c8b93a8a4cf0d38cd3932caabd3959535f33759134962b0f134834ad1930e14c5c4a73038834a3b54c8b4e73c4b54937004b5cd31dd38a88a76938ddd329d3647130ce2a67d2f894a1f929e14a8e0a34637a5ca1514b4b4e1b249f4d31244a6492d91383f4a3fd37a7d2de53564d2d232a13d291949019245b49728a066364ec9eab4a024debe48de52d0648ec1295537208a05a3693128cd3479d285d2997d22a747cbd2064485089e7a35b249b3e48efcd91a47a9d289a478892445364c89cbb35291252233bd92205288211eb3466451a92469989c8b3491896964757cd4bb463612172459791f4f352449a2b34aad1f4232e291d2327bd11a5144ee116a745874996d340b09192462a0cff844fe91d9944c5519923474c960733b051bb7324ed1809274f9162643d6110a9447749591334348f9645228cd2a438b91701439e514e83387c93753319117193130d127526ee9113842ad50b05435b49405322348d5843d50c99842a911247428cd0e143281c90f931fc5110f30b4d0b2e262690dce412d50679417f48fe8315448bba426acc580411790c0741465095831f408f41312a50bcd2f14d030a24b55042e3fb790077402ac8c342f9a487ce406b8bde43f34903113f4e903df2fdb88a492f60501eb2e8bcff5823dbcffee3e530fd433f7c4896a2f0ac84903f998bc9e3e4e900c53e4c8fe4f2f1d087db2eb2cff012d3f4fb082342cfb053d798f70a3e19486642e08c816b3eca0b89c3d378fb723d4e8fa712e1d886152d6acf8af2c8a4f82422914f7013c2a0f1503d0dc845a2d66c7ef53d364b6293bfa8f70c3bb00f6b92d77084912cdd8f4b72b128f39e21e0cf0b13aa38ed5a3bafc817e2cba87c933bf7cb1fd3a6e0f3a23a688f0db2cbf0824d2b6d4f0622a4f8ed0020fbceb9439710e6143a4bc7e9e2bac879e53aafcaeac39170ee8038ab8eb6f2b2e87e332a8e0e9ea291c0ea521fe84e639376dce2063953c7c862a7fc76a739c44aba338490ea9637a18e5892a6747bc629714e6e228970e4001ee48e1ab36654dca637c78798329dcc7419387d4aa0336a68e6543696ce15929b247a9629034e09427b64dff61def4de1734874d7cb367c476762959c71eb3705ca53f35b74e0353541cdb592911079ec28540dbf726b04d8701db04d78133284d2cf3544c73da283186eba3632ca2a33401cdc37342ccd6d127de8782227670d66325030d3661cd44d0dc31e2ccb28340b46fb42629c6ac8350549ccc32a5cd38432cb4d217261d472ca25c4ccdc12447cce531c2b8cd5e308b4c89c32c906d6f25ec468b8338ac9a5231818d0a031bc4cc6125c906f3c2578cca3522facc98f1b980c8042fb84c4c6316e867b4253f064283279096d430188c97a306c8c98f2502c6b342448cc47922390c5bb1b298c3d62e89cc0ea3065066502435c60d731270939a2eda8c4402f180c45323e6c67f9234f8bf67207c0c1cf1acc0bee62d868bcd92f618625a235bc5c9a2fd708de22dd38c0b42e580bd1a22d5464ca22628bc061f874bca31a2fcb9842cb38b4472dc4c5f69220dc596a2dcc88bad2c750bb0e2d258b82821d105fca21bc0b7301ecbcb87319864b5802b2f0b0ed2c97c5b34213f4572c2c988872c2b63cb64f2c048b043211085bba20c1cb3551e558b32118dc4aebf2a130aa9b2b44c57de205dc53f82b3f884c02a48cb1392af50ac652063c575020160ae311d6ecad1d187fca82928aeca4d32a1f4562e1efbc4fe22a0c080d02939cad4129830a6a61f66c54641eea8a9cf1d08ca74318090a20727824a04d288bc528f1e4504eb22895c7e3c27a84a8b528074a1621ec4452f21e248a4891ba6ca0c1171dc9c3525df099152722c504a1cc384b6226f1c77ac262b4a0732647c9ccd1d5ec4ffe1cb189e2b1b30c9ce11635c975824a609623262244e1e1c1304a6a25dac74462513c9df125444974b1ce844da11c0f89b471a07c9871151bc93c923a508fc1252144cda1b19446ae2504c6e842380497582453c93971bd804a3b1ae6096571966092a9146648fbf22ce88a7123fa449ae1a65c441e236dc6c4f2268c92d022e188e2b1b11048251a3b490a31854c8d1d1395c8c1b211a887c02264c477a19cec42862220465e92158c8ed02192889271a914463318dc88d39177c4853912bec83c81fdf082d820d1c459618294402e2061461f21f7b486581fa48844b18b9443ff17cd88497169348207122847ed21e33c7ee220344446a175b83f3e1fb545f501ec6c82a41ef087dc7178cc418816a1480cb15ef47b0b114487ade1cff478c01e4684396168d83d4e1eb385d701d7087ddc1db80794b16c5c3f2a1648c7aa1150a076d7105f077081b59072501d59c400615e243c9a1d2085a3e1c3e877e51c4787335161543d7a15a4075fa144d0704f0ff58702a19da86d001c27c3e06148803aef1c3f858121acd073a71b2e86ddf150c03ade14a60712a12a986a210f40868be1898063dc1b11c3aa01341436451b040518119d806c4c19da869131313037c612d5468d211e8067890f0b4651c16ef060981988437af12af03243195085051187f468a6182e8646f12f6034d0122e066a010dd062e10e520608e162a85a9c17bb8342e1212c2ea7183384b1516e0063b01741860f1123303068111585f681001060650ddd05cd614df0572a16830314e114342cae16f68464615f005e18160705c951141c2cf51078c5b600e9e05b690d5805670137485359154e02d881044c2a44160404142147e05ac714f0857701081429460f13c57540dfcc55a70cdb451f8122084d4313a742b250eb08274c146d03f3412c1c54871344053ae0f59c25e60e39c507c0cba850030c1f04e1610b70490312c88266a0dfe022f2136243ab411a88509f123844dca0eb5422620d7804bbb0c4a049ed0b92847260fce045c311f08246c0d5cc203e1234c389b10a204a4510d4c49960dd5c1f680cd5c46e30b37c44eb0b38041860e4b041e91102821800c8ac1dc010ffc35240f5c844170f98442e90cb9c1ba30b88c419f0a42c3f4d0a78c3de80d3b03cab0f3801f4f0bc801c860f56c31f80e1b03e830e6583c5f0bb281aef0b55c3def085bc393709684373e0c4f033250da401dca09ff818060d3c02bfc0cfc837770d06436d80a85818970a16c37ff07f14343e085dc32fa0ad6030390c79819bc0924014cc0c0a828e20c0b033ed0bc042fe8097b016500987c34a906df430760776c2dd20a1682a0d0af2016f20822412680ae30239a0ad202ede0b02c2c6808d20137a082f42f1806d942f320776c2cd20a128297d0adb816a20802c125c0ae3023920ac482e6e0ae6c2c6808b98130e081d42ec806b542ed2076942c5a0a05028ed0a9f8168907ccc12400a69823120a9002df00a7ac2c380889812f6080142e5c067d42e54073f42aaa0a05027ed0a578166d07c4c11ec0a45822b20a6802df00a66c2b780869811fa07b942cdc067102d94073f42a50098b8269d0a0f8166d07ae411ec09f5822730a0802d1e09f6c2a34084a011fa07aec2bb6067102d94073f42a50098b8269d0a0f8166d07ae411ec09f5822730a0802d1e09f6c2a34084a011fa07aec2bb6064402d6a06dd42a50098b826650a06814b407964118a09f2021e709fa82cf609f442a340838011b40795c2b76063502d6a06dd42a500984026530a03813040752c116609e3021e709f182cf009c7429ee082181160078bc2b68063502c2f06dd428a009180253b098a013040752c11660994421e709ae02bb00968c28fe082181160078bc2a00062002c2f06d14288208f882487098a012cc0732c114e09784213f09ae02ac00944c282c082181118074cc2a00062002c2f06d14288208f882487098a012cc0732c114e09784213f09ae02ac00944c282c082181118074cc2a00061002bd506d14273208f0824870983012a8071ec11460961c213f09ae02ac009334270c0812810d0070cc2a0005c142a9506d14263608db824370939812a8070f011460910c1f08096f02a3008eb426c60805010d0068ec298005b142a63068942510089b8242709398129c06f1010920904c1d48096f029c008bb426c607ff010ac065ec295005b142a1b0667825020876023a909098125406e50109208b0c1d48092f0291e084f425f407ef010ac065ec28e405b142a1b0667825020876023a909098125406e50109208b0c1d48092f0291e084f425f407ef010ac065ec28e405b1429670667823ea081c0226e08998125406e5010920871c1d4808db0283d07f0c23b407ef010ac065ec277c0596427b70667822ca080e8226408830125406e50104a085241d4808b28280b07a74233607c501004064cc27220564427990618c22ac080e82164084d0120306bb00ff0084641c580894826eb079942336079400f980606c26820552427690608c225807f802140080d0120306bb00fb8084641bec0834826bb0799422b8079400f5005e2c26820552427690608c225807f802140080d0120306bb00fb8084641bec0834826bb0799422b8079400f5005e2c26820552426970604c21d807d4021100805811db06b980fa4084341b6c0832026bb079942248078680f4405cac25c205434257705f2c21a007d1820a0078c011bf067180f950823c1b0007c602659077e42236074a80f2905b2c256e05434256505efc212807c582070078801133067180f9507ebc1aa007b6025090766421a6071a80f1105aac24de0543423fd05efc2010079881ef6070a01133067180f95076dc1aa007620232306c4420aa071a80f1105aac239a0543423fd05efc2010079881ef6070a01133067180f95076dc1aa007620232306c4420aa071a80f1105aac239a050442283057fc1f50078c81e7606ea81133066880f020755419dc074b822c306b2c2062071380ea80587c230a04ffc22330537c1f20078c81dd406bd8111b05ef00ede073a419b2074b8228d0661c204a06eb00df405864228c04d0821c70537c1e1206fc81c9406858111b059e00ede06e941949070b8210d0634c1dc2068c80df40566c20cc0472020e70495c1ddc069081b6e06618111b056e00c9e06c94176306cf81f9305f4c1dc2063c80df40559420a20472020e70495c1ddc069081b6e06618111b056e00c9e06c94176306cf81f9305f4c1dc2063c80df40559420a20472020b70495c1ddc069081b3e065581117056a00c9e06c4c176306c681f7305f141dc2063980df4055942092047201f4f0495c1ba506534197e061681117056a00c9e069f41763069081deb05adc1c09063980df4055941f42045a01edf047ac1b0306174197e06128108b056a00c56069f415e3067481deb05adc1bd9063980ddc052941f42043f01edf046441ac705cdc18e806128104f050800c41067b4159b067481d190595c1a5f05bb80dc1051141e34043f01edf046441ac705cdc18e806128104f050800c41067b4159b067481d190595c1a5f05bb80dc1051141e340406c1d5f0464419d705a5c184805f30104f04be80c41066c41433065c01ca1057f4195f054d40dc104cdc1d8003f541c5f043441967059ec183005be8104f04b400af1066c413b505fd81c7105794190b054bc0d9104c341d7403d741c0503f0c17ed054ec17c005be8104f04ae00ac4064e4132505fd81bf105554178b0544c0d5b049941ce403c0c1c05038ec17e30530c17ae057e80f5f04ae0097405e24128f05fd81bbb0549416d7052cc0b9b0464c1c8a03c0c1c05038ec17e30530c17ae057e80f5f04ae0097405e24128f05fd81bbb0549416d7052cc0b9b0464c1c8a038ac1bc90382c17d30500c16ce057b00f5f048a0093405b9c11e705fb01b1b0529c16470511c0b7b0446c1c2a0380c1a4903730171304d841688055700f4d04780092a057ac119f05db81adf04f5415b70502c0b690436c1bf80380c1a3103500170704d841608054b00e99046a008da0572c119f05ab81adf04f5415b704fcc0b690436c1b3803734195903500168904904150c04eb00e99043a008da0536c117b052b8199b04a54143704dec0b69042ac1a6003734195903500168904904150c04eb00e99043a008da0536c117b052b8199b04a54143704dec0b69042ac1a60033d4185d02c24154904704147c04de80e6f0426007fa0529410370517818c3049ac13d704bec0ac103ebc19b8033b4175d02c241529046fc144404c380d97041d007fa0512c102704c6818530472413cd04a3c0ac103eac199c033b4160d02c241475041bc12f4042180d97041d007fa04ad810270410416d3043a0124504a3c0ac103eac17ec0339c160d02b8414750418c11b003fd80cd70405007fa049d81015040c41523041a0122d047bc0a7103e3417ec0339c160d02b8414750418c11b003fd80cd70405007fa049d81015040c41523041a0122d047bc0a7103e3417ec0337c145d029d413f50418c114003d500c9703fa807fa048f80fcd03ecc14d30413011ed047840a1103d5417bc030c0130d029d4131d03f8c10e6039180c9703f0007fa044c00e9203b0c143103998117d046f80a11038f4172c02c4012b3026c412b103e8c0f66036980c7703d00078a043800df203a8c13b103958107d045f80a1103874152c028e011b3025201245038a40e6a032d80c1d03a00076003a800d620354c1261033580e970441809db03574145a028e011b3025201245038a40e6a032d80c1d03a00076003a800d620354c1261033580e970441809db03574145a028e010db0252010dd031c00be202f900c1d03a000760032a00d6203060107b02d380d5c0441809db035741181027a010db024f010dd030f80be002ed00c1d037a8073002ee00d4e03030107102c480d0203fe0097b03484116f026e0107901f50107102c780be002c90094403528073002ee00d1602ef0107102c480bb203d10097b03384116f026e0107901ef0101702bd00b6802c900914034a8073002ea00cc202ef00fbd02b880b3403c10094b030e4107f026e0107901ef0101702bd00b6802c900914034a8073002ea00cc202ef00fbd02b880b3403c10094b030e4107f026e00ffb01dd00f87027500b6802b4008fc03458073002e280bc202e100fbd02b600a5403c10090b02de4107f026500dfb01d400ef7025900b4a0260008ee03068072902d680ba2029780f8702ab809f2038b0090502d74104f023500ddd018300ecd01f900b1a0260008d603008065102a680962029780ef70293809720361008bd028740fff023500b04018300d7d01bd009ca01e2008d6030080651025e8096201f580d470233808dc0361008bd028740edf023500b04018300d7d01bd009ca01e2008d6030080651025e8096201f580d470233808dc0361008bd028740edf022f00a14018300ced01930090a01dd8085802f0805a202438093e01f200c27020b008640355007a5028040dff020b008c4017d00c8d017c808ec01d90085802b18054201e50091a01db80be101eb807c20355006e5026540df501db00874017d00bb5014a806f401bb00858020f8054201a60084201b7809a101c8806d2029ec06e5024740b6d01d200824016f00b99013d006dc013b005d0020f8051201a6007fa01b78097d01c880678029ec06a5022c40b3d01d200824016f00b99013d006dc013b005d0020f8051201a6007fa01b78097d01c880678029ec06a5022c40b3d01b2006fe016c009990121006dc0129805b0020800502019d0079a01ab008bd01c280628029a4069d021c40aad01b200476016c006c000db0056200e6005b002080050201610079a013180782015680430029a4069d021c4087601aa004680168005d000c7004d200d60051001d8004fe01490071a0129805d2010e80420028a40681020c40786016b003d80132005a000be003c400be004a4015a004c80101005d601098045800de803f001e84063901d6405a0016b003d80132005a000be003c400be004a4015a004c80101005d601098045800de803f001e84063901d6405a000c9001f20132003180094002a400a3004a400fb804c800ec003f000e10038000bf002f4015a8063901200045c00c1801c200e10028800910029200940048000b8004800080003ba00b40032600a4002d000e100561011b803ba0043801200090000a20051000d20054001f80070001f800600017a006c001260080001b000900028800798017a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def cum_T3a (i : ℕ) : ℕ := spread 18 8 (Nat.mod (Nat.shiftRight packed_T3a (Nat.mul 360 i)) (Nat.pow 2 360))
noncomputable def tier_T3a : KnotTier := ⟨3,172,20,xs_T3a,knot_T3a,ceilKnot_T3a,cum_T3a,cap3WithInv inv1000 inv125⟩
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
def knot_T2b_chk : PLift (0 < 25 ∧ xs_T2b.length = 160 ∧ knot_T2b 0 = 0 ∧ knot_T2b 1 = 1 ∧ knot_T2b 25 = 1000 ∧ (∀ i < 25, knot_T2b i < knot_T2b (i + 1)) ∧ (∀ i < 25, 0 < i → knot_T2b (i + 1) ≤ 2 * knot_T2b i) ∧ (∀ r < 1000, ceilKnot_T2b r ≤ 25 ∧ r ≤ knot_T2b (ceilKnot_T2b r) ∧ (0 < r → knot_T2b (ceilKnot_T2b r) ≤ 2 * r)) ∧ (∀ j < 160, (xs_T2b.getD j 0) % 2 = 0 ∧ (xs_T2b.getD j 0) % 5 ≠ 0)) := ⟨by decide +kernel⟩
theorem knot_T2b_ok : 0 < 25 ∧ xs_T2b.length = 160 ∧ knot_T2b 0 = 0 ∧ knot_T2b 1 = 1 ∧ knot_T2b 25 = 1000 ∧ (∀ i < 25, knot_T2b i < knot_T2b (i + 1)) ∧ (∀ i < 25, 0 < i → knot_T2b (i + 1) ≤ 2 * knot_T2b i) ∧ (∀ r < 1000, ceilKnot_T2b r ≤ 25 ∧ r ≤ knot_T2b (ceilKnot_T2b r) ∧ (0 < r → knot_T2b (ceilKnot_T2b r) ≤ 2 * r)) ∧ (∀ j < 160, (xs_T2b.getD j 0) % 2 = 0 ∧ (xs_T2b.getD j 0) % 5 ≠ 0) := knot_T2b_chk.down
theorem valid_T2b : ValidTier tier_T2b := by
  obtain ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,hxs⟩ := knot_T2b_ok
  refine ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,fun u _ j _ => cap3WithInv_le inv1000 inv125 u _,fun u hu y hy j hj hxy => cap3WithInv_sound inv1000 inv125 inv1000_ok inv125_ok hu hy (hxs j hj).1 (hxs j hj).2 hxy,?_⟩
  simpa only [tier_T2b,hL] using checkCum3_sound inv1000 inv125 xs_T2b knot_T2b cum_T2b 25 hk0 (fun i hi => (hks i hi).le) cum_T2b_ok
theorem bnds_T2b : Bnds tier_T2b := by unfold Bnds; decide +kernel
def cum_T2a_chk : PLift (checkCum3 inv1000 inv125 xs_T2a knot_T2a cum_T2a 67 = true) := ⟨by decide +kernel⟩
theorem cum_T2a_ok : checkCum3 inv1000 inv125 xs_T2a knot_T2a cum_T2a 67 = true := cum_T2a_chk.down
def knot_T2a_chk : PLift (0 < 67 ∧ xs_T2a.length = 160 ∧ knot_T2a 0 = 0 ∧ knot_T2a 1 = 1 ∧ knot_T2a 67 = 1000 ∧ (∀ i < 67, knot_T2a i < knot_T2a (i + 1)) ∧ (∀ i < 67, 0 < i → knot_T2a (i + 1) ≤ 2 * knot_T2a i) ∧ (∀ r < 1000, ceilKnot_T2a r ≤ 67 ∧ r ≤ knot_T2a (ceilKnot_T2a r) ∧ (0 < r → knot_T2a (ceilKnot_T2a r) ≤ 2 * r)) ∧ (∀ j < 160, (xs_T2a.getD j 0) % 2 = 0 ∧ (xs_T2a.getD j 0) % 5 ≠ 0)) := ⟨by decide +kernel⟩
theorem knot_T2a_ok : 0 < 67 ∧ xs_T2a.length = 160 ∧ knot_T2a 0 = 0 ∧ knot_T2a 1 = 1 ∧ knot_T2a 67 = 1000 ∧ (∀ i < 67, knot_T2a i < knot_T2a (i + 1)) ∧ (∀ i < 67, 0 < i → knot_T2a (i + 1) ≤ 2 * knot_T2a i) ∧ (∀ r < 1000, ceilKnot_T2a r ≤ 67 ∧ r ≤ knot_T2a (ceilKnot_T2a r) ∧ (0 < r → knot_T2a (ceilKnot_T2a r) ≤ 2 * r)) ∧ (∀ j < 160, (xs_T2a.getD j 0) % 2 = 0 ∧ (xs_T2a.getD j 0) % 5 ≠ 0) := knot_T2a_chk.down
theorem valid_T2a : ValidTier tier_T2a := by
  obtain ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,hxs⟩ := knot_T2a_ok
  refine ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,fun u _ j _ => cap3WithInv_le inv1000 inv125 u _,fun u hu y hy j hj hxy => cap3WithInv_sound inv1000 inv125 inv1000_ok inv125_ok hu hy (hxs j hj).1 (hxs j hj).2 hxy,?_⟩
  simpa only [tier_T2a,hL] using checkCum3_sound inv1000 inv125 xs_T2a knot_T2a cum_T2a 67 hk0 (fun i hi => (hks i hi).le) cum_T2a_ok
theorem bnds_T2a : Bnds tier_T2a := by unfold Bnds; decide +kernel
def cum_T3b_chk : PLift (checkCum3 inv1000 inv125 xs_T3b knot_T3b cum_T3b 87 = true) := ⟨by decide +kernel⟩
theorem cum_T3b_ok : checkCum3 inv1000 inv125 xs_T3b knot_T3b cum_T3b 87 = true := cum_T3b_chk.down
def knot_T3b_chk : PLift (0 < 87 ∧ xs_T3b.length = 60 ∧ knot_T3b 0 = 0 ∧ knot_T3b 1 = 1 ∧ knot_T3b 87 = 1000 ∧ (∀ i < 87, knot_T3b i < knot_T3b (i + 1)) ∧ (∀ i < 87, 0 < i → knot_T3b (i + 1) ≤ 2 * knot_T3b i) ∧ (∀ r < 1000, ceilKnot_T3b r ≤ 87 ∧ r ≤ knot_T3b (ceilKnot_T3b r) ∧ (0 < r → knot_T3b (ceilKnot_T3b r) ≤ 2 * r)) ∧ (∀ j < 60, (xs_T3b.getD j 0) % 2 = 0 ∧ (xs_T3b.getD j 0) % 5 ≠ 0)) := ⟨by decide +kernel⟩
theorem knot_T3b_ok : 0 < 87 ∧ xs_T3b.length = 60 ∧ knot_T3b 0 = 0 ∧ knot_T3b 1 = 1 ∧ knot_T3b 87 = 1000 ∧ (∀ i < 87, knot_T3b i < knot_T3b (i + 1)) ∧ (∀ i < 87, 0 < i → knot_T3b (i + 1) ≤ 2 * knot_T3b i) ∧ (∀ r < 1000, ceilKnot_T3b r ≤ 87 ∧ r ≤ knot_T3b (ceilKnot_T3b r) ∧ (0 < r → knot_T3b (ceilKnot_T3b r) ≤ 2 * r)) ∧ (∀ j < 60, (xs_T3b.getD j 0) % 2 = 0 ∧ (xs_T3b.getD j 0) % 5 ≠ 0) := knot_T3b_chk.down
theorem valid_T3b : ValidTier tier_T3b := by
  obtain ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,hxs⟩ := knot_T3b_ok
  refine ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,fun u _ j _ => cap3WithInv_le inv1000 inv125 u _,fun u hu y hy j hj hxy => cap3WithInv_sound inv1000 inv125 inv1000_ok inv125_ok hu hy (hxs j hj).1 (hxs j hj).2 hxy,?_⟩
  simpa only [tier_T3b,hL] using checkCum3_sound inv1000 inv125 xs_T3b knot_T3b cum_T3b 87 hk0 (fun i hi => (hks i hi).le) cum_T3b_ok
theorem bnds_T3b : Bnds tier_T3b := by unfold Bnds; decide +kernel
def cum_T3a_chk : PLift (checkCum3 inv1000 inv125 xs_T3a knot_T3a cum_T3a 172 = true) := ⟨by decide +kernel⟩
theorem cum_T3a_ok : checkCum3 inv1000 inv125 xs_T3a knot_T3a cum_T3a 172 = true := cum_T3a_chk.down
def knot_T3a_chk : PLift (0 < 172 ∧ xs_T3a.length = 20 ∧ knot_T3a 0 = 0 ∧ knot_T3a 1 = 1 ∧ knot_T3a 172 = 1000 ∧ (∀ i < 172, knot_T3a i < knot_T3a (i + 1)) ∧ (∀ i < 172, 0 < i → knot_T3a (i + 1) ≤ 2 * knot_T3a i) ∧ (∀ r < 1000, ceilKnot_T3a r ≤ 172 ∧ r ≤ knot_T3a (ceilKnot_T3a r) ∧ (0 < r → knot_T3a (ceilKnot_T3a r) ≤ 2 * r)) ∧ (∀ j < 20, (xs_T3a.getD j 0) % 2 = 0 ∧ (xs_T3a.getD j 0) % 5 ≠ 0)) := ⟨by decide +kernel⟩
theorem knot_T3a_ok : 0 < 172 ∧ xs_T3a.length = 20 ∧ knot_T3a 0 = 0 ∧ knot_T3a 1 = 1 ∧ knot_T3a 172 = 1000 ∧ (∀ i < 172, knot_T3a i < knot_T3a (i + 1)) ∧ (∀ i < 172, 0 < i → knot_T3a (i + 1) ≤ 2 * knot_T3a i) ∧ (∀ r < 1000, ceilKnot_T3a r ≤ 172 ∧ r ≤ knot_T3a (ceilKnot_T3a r) ∧ (0 < r → knot_T3a (ceilKnot_T3a r) ≤ 2 * r)) ∧ (∀ j < 20, (xs_T3a.getD j 0) % 2 = 0 ∧ (xs_T3a.getD j 0) % 5 ≠ 0) := knot_T3a_chk.down
theorem valid_T3a : ValidTier tier_T3a := by
  obtain ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,hxs⟩ := knot_T3a_ok
  refine ⟨hR,hL,hk0,hk1,hkR,hks,hkd,hc,fun u _ j _ => cap3WithInv_le inv1000 inv125 u _,fun u hu y hy j hj hxy => cap3WithInv_sound inv1000 inv125 inv1000_ok inv125_ok hu hy (hxs j hj).1 (hxs j hj).2 hxy,?_⟩
  simpa only [tier_T3a,hL] using checkCum3_sound inv1000 inv125 xs_T3a knot_T3a cum_T3a 172 hk0 (fun i hi => (hks i hi).le) cum_T3a_ok
theorem bnds_T3a : Bnds tier_T3a := by unfold Bnds; decide +kernel
theorem lower_bound {K : ℕ} (h1 : 9 ≤ K) (h2 : K ≤ 11) : 94 * 9 ^ (K - 2) ≤ digitProductSum (10 ^ K - 4) := by
  have key (n v : ℕ) (hn : 0 < n) (d2 : 2 * (n / 2) = n) (d4 : 4 * (n / 4) = n) (a : n / 2 ≠ n / 4) (b : n ≠ n / 2)
      (c : n ≠ n / 4) (e : v ≤ dpq n + (dpq (n / 2) + dpq (n / 4))) : v ≤ digitProductSum n := by
    change _ ≤ ∑ d ∈ n.divisors, dp d
    have sub : ({n, n / 2, n / 4} : Finset ℕ) ⊆ n.divisors := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      refine Nat.mem_divisors.mpr ⟨?_, hn.ne'⟩
      rcases hx with rfl | rfl | rfl
      · exact dvd_rfl
      · exact ⟨2, by omega⟩
      · exact ⟨4, by omega⟩
    refine le_trans ?_ (sum_le_sum_of_subset sub)
    rw [sum_insert (by simp [b, c]), sum_insert (by simp [a]), sum_singleton, ← dpq_eq, ← dpq_eq, ← dpq_eq]
    exact e
  interval_cases K
  · exact key 999999996 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact key 9999999996 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · exact key 99999999996 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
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
theorem partition_ok : ∀ r < 1000, r % 100 ∈ tier_T1.xs ∨ r ∈ tier_T2b.xs ∨ r ∈ tier_T2a.xs ∨ r ∈ tier_T3b.xs ∨
    r ∈ tier_T3a.xs := by decide +kernel
theorem record_of_cov {k : ℕ} (hk : 9 ≤ k) (hk' : k ≤ 11)
    (hc1 : Cov tier_T1 k 1000 (10 ^ (k - 2))) (hc2b : Cov tier_T2b k 100 (10 ^ (k - 3)))
    (hc2a : Cov tier_T2a k 100 (10 ^ (k - 3))) (hc3b : Cov tier_T3b k 100 (10 ^ (k - 3)))
    (hc3a : Cov tier_T3a k 100 (10 ^ (k - 3))) : recordAt (10 ^ k - 4) := by
  have hbig : 10 ^ 5 ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by omega, ?_⟩
  intro n np hlt
  apply lt_of_lt_of_le _ (lower_bound hk hk')
  by_cases hsmall : n < 10 ^ 5
  · exact tiny_bound hk np hsmall
  have hM1 : tier_T1.M = 100 := by decide
  have hM2b : tier_T2b.M = 1000 := by decide
  have hM2a : tier_T2a.M = 1000 := by decide
  have hM3b : tier_T3b.M = 1000 := by decide
  have hM3a : tier_T3a.M = 1000 := by decide
  have h100_eq : 10 ^ (k - 2) * 100 = 10 ^ k := by
    rw [show (100 : ℕ) = 10 ^ 2 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  have h1000_eq : 10 ^ (k - 3) * 1000 = 10 ^ k := by
    rw [show (1000 : ℕ) = 10 ^ 3 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hlt2 : n / 100 < 10 ^ (k - 2) := (Nat.div_lt_iff_lt_mul (by decide : 0 < 100)).mpr (by omega)
  have hlt3 : n / 1000 < 10 ^ (k - 3) := (Nat.div_lt_iff_lt_mul (by decide : 0 < 1000)).mpr (by omega)
  have hge2 : 1000 ≤ n / 100 := by omega
  have hge3 : 100 ≤ n / 1000 := by omega
  rcases partition_ok (n % 1000) (Nat.mod_lt n (by decide)) with h1 | h2b | h2a | h3b | h3a
  · rw [Nat.mod_mod_of_dvd n (by decide : 100 ∣ 1000)] at h1
    exact hc1 n (by rwa [hM1]) (by rwa [hM1]) hlt (by rwa [hM1])
  · exact hc2b n (by rwa [hM2b]) (by rwa [hM2b]) hlt (by rwa [hM2b])
  · exact hc2a n (by rwa [hM2a]) (by rwa [hM2a]) hlt (by rwa [hM2a])
  · exact hc3b n (by rwa [hM3b]) (by rwa [hM3b]) hlt (by rwa [hM3b])
  · exact hc3a n (by rwa [hM3a]) (by rwa [hM3a]) hlt (by rwa [hM3a])
abbrev N := Tr.leaf
abbrev R := Tr.run
abbrev X := Tr.cut
abbrev F := Tr.exc
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert9_T1_0 : PLift (items tier_T1 9 [(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,6,R 6 0 N),(4000000,9,R 9 2101321 N),(1000000,9,R 9 2434194 N),(800000,8,R 6 74835 (X 780000 (R 2 2 N) (X 19000 (R 2 2 N) (R 2 2 N)))),(200000,9,R 9 898780 N),(500000,8,R 8 369810 N),(200000,8,R 8 631889 N),(200000,9,R 9 5130533 N),(70000,7,R 2 19 (R 5 1162 N)),(30000,9,R 9 3037541 N),(300000,7,R 7 74897 N),(300000,8,R 6 116451 (X 180000 (R 2 2 N) (X 100000 (R 2 2 N) (R 2 2 N)))),(100000,9,R 9 5130597 N),(100000,9,R 9 3033381 N),(40000,7,R 7 74833 N),(50000,9,R 9 5162788 N),(10000,9,R 9 3069805 N),(60000,8,R 6 104090 (X 44000 (R 2 2 N) (X 13400 (R 2 2 N) (R 2 2 N)))),(10000,9,R 9 5130524 N),(20000,9,R 9 3042221 N),(9000,9,R 9 945070 N),(900,9,R 9 5138798 N),(90,9,R 9 3042157 N),(9,9,R 9 3041710 N),(1,8,R 8 379179 (F [(47,[193,2625]),(51,[193,321]),(53,[449,25665]),(57,[321,5057]),(58,[193,833]),(59,[1217,8385,14657,101057])])),(300000,7,R 7 74963 N),(300000,8,R 5 18733 (X 280000 (R 3 11 N) (R 3 11 N))),(100000,9,R 9 3033445 N),(80000,9,R 9 5130012 N),(20000,9,R 9 3074990 N),(80000,9,R 9 3038061 N),(10000,9,R 9 5139310 N),(9000,9,R 9 3074478 N),(900,9,R 9 3042157 N),(90,9,R 9 3042158 N),(9,9,R 9 3042158 N),(1,9,R 9 3000596 (F [(45,[322]),(47,[193,179393]),(51,[193,321,833,3393]),(53,[705]),(57,[321]),(58,[193,449,1217,51777,196289]),(59,[1857,3777])])),(60000,8,R 8 379042 N),(20000,9,R 9 3042230 N),(9000,9,R 9 3042230 N),(900,9,R 9 3038126 N),(90,9,R 9 3042158 N),(9,9,R 9 5106542 N),(1,9,R 9 3037029 (F [(53,[833,3905,6465]),(59,[])])),(8000,9,R 9 3042222 N),(900,9,R 9 3042158 N),(90,9,R 9 3042158 N),(9,9,R 9 3042158 N),(1,8,R 8 379692 (F [(53,[705,60993]),(58,[193,12353]),(59,[449,1089,1473])])),(800,9,R 9 3038061 N),(90,9,R 9 3042157 N),(9,9,R 9 3042157 N),(1,9,R 9 5134628 (F [(53,[4673,8769]),(59,[8129])])),(80,9,R 9 3038061 N),(9,9,R 9 3042157 N),(1,9,R 9 5134628 (F [(53,[705,12609]),(59,[95297])])),(8,9,R 9 3038061 N),(1,8,R 8 641836 (F [(53,[450,6465]),(59,[6977])])),(1,8,R 8 379692 (F [(47,[705]),(53,[]),(57,[321,5697,92609,99393]),(58,[]),(59,[])]))] 1000 10000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert9_T2b_0 : PLift (items tier_T2b 9 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,6,R 6 0 N),(700000,9,R 9 4457171 N),(80000,9,R 9 2360530 N),(20000,8,R 8 295075 N),(60000,9,R 9 2360620 N),(20000,8,R 8 295076 N),(10000,8,R 8 295067 N),(9000,9,R 9 2360693 N),(1000,9,R 9 2360677 N)] 100 1000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert9_T2a_0 : PLift (items tier_T2a 9 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,6,R 6 0 N),(400000,9,R 9 2101248 N),(100000,8,R 8 336530 N),(80000,8,R 6 75410 (X 47000 (R 2 2 N) (R 2 2 N))),(20000,7,R 7 70801 N),(30000,7,R 7 42129 N),(30000,7,R 7 79002 N),(20000,7,R 7 79067 N),(20000,7,R 4 1261 (X 19000 (R 3 19 N) (R 3 19 N))),(30000,7,R 7 79002 N),(20000,7,R 7 79004 N),(20000,8,R 6 108259 (X 19700 (R 2 2 N) (R 2 2 N))),(20000,8,R 4 1900 (X 14400 (R 4 154 N) (X 4700 (R 4 154 N) (R 4 145 N)))),(9000,8,R 6 108397 (X 5800 (R 2 2 N) (X 1100 (R 2 2 N) (X 112 (R 2 2 N) (X 1458 (R 2 2 N) (X 440 (R 2 2 N) (R 2 2 N))))))),(900,8,R 6 108397 (X 680 (R 2 1 N) (X 100 (R 2 2 N) (X 110 (R 2 2 N) (R 2 0 N))))),(80,8,R 6 108324 (X 67 (R 2 2 N) (X 3 (R 2 2 N) (R 2 0 N)))),(10,9,R 9 5060965 N),(7,9,R 9 2701677 N),(1,7,R 7 79068 (F [(4,[130])])),(1,8,R 8 632611 (F [(4,[130])])),(1,8,R 8 632675 (F [(4,[130,195,106689])])),(30000,8,R 4 1827 (X 17600 (R 4 154 N) (X 2600 (R 4 154 N) (R 4 146 N)))),(20000,8,R 4 1900 (X 9000 (R 4 90 N) (X 3200 (R 4 154 N) (X 5600 (R 4 154 N) (R 4 90 N))))),(7000,7,R 4 1261 (X 5200 (R 3 19 N) (R 3 11 N))),(3000,8,R 3 374 (X 2900 (R 5 1235 N) (X 98 (R 5 722 N) (R 5 723 N)))),(10000,7,R 4 1253 (X 8900 (R 3 19 N) (R 3 11 N))),(5000,7,R 7 46244 N),(4000,8,R 4 1900 (X 3000 (R 4 154 N) (R 4 90 N))),(1000,9,R 9 2964406 N),(9000,8,R 4 1909 (X 7800 (R 4 90 N) (X 740 (R 4 154 N) (X 450 (R 4 90 N) (R 4 89 N))))),(700,7,R 7 79005 N),(300,8,R 8 632702 N),(9000,8,R 5 9588 (X 7500 (R 3 19 N) (X 620 (R 3 19 N) (X 870 (R 3 11 N) (R 3 11 N))))),(1000,9,R 9 5061038 N)] 100 1000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert9_T3b_0 : PLift (items tier_T3b 9 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,6,R 6 0 N),(400000,9,R 9 4493897 N),(60000,7,R 7 37385 N),(40000,8,R 8 599690 N),(60000,8,R 8 599113 N),(40000,8,R 3 219 (X 36000 (R 5 1243 N) (R 5 1163 N))),(20000,7,R 7 42705 N),(30000,7,R 7 79570 N),(20000,7,R 4 1772 (X 11100 (R 3 19 N) (R 3 18 N))),(10000,8,R 6 111908 (X 9900 (R 2 2 N) (R 2 2 N))),(10000,7,R 4 1755 (X 8900 (R 3 18 N) (R 3 19 N))),(8000,8,R 6 112356 (X 5800 (R 2 2 N) (X 1100 (R 2 2 N) (X 1080 (R 2 2 N) (R 2 2 N))))),(2000,8,R 2 54 (X 1960 (R 6 9885 N) (R 6 9949 N))),(40000,8,R 5 14108 (X 37000 (R 3 19 N) (R 3 19 N))),(30000,8,R 5 14180 (X 18000 (R 3 19 N) (X 4900 (R 3 19 N) (X 4800 (R 3 19 N) (X 1370 (R 3 19 N) (X 920 (R 3 19 N) (R 3 19 N))))))),(6000,7,R 7 74971 N),(4000,8,R 4 1899 (X 3900 (R 4 155 N) (R 4 155 N))),(10000,7,R 4 1772 (X 7800 (R 3 19 N) (X 1100 (R 3 19 N) (X 1000 (R 3 19 N) (R 3 19 N))))),(9000,8,R 5 14189 (X 6000 (R 3 19 N) (X 1480 (R 3 19 N) (X 690 (R 3 19 N) (X 790 (R 3 19 N) (R 3 19 N)))))),(900,8,R 6 112429 (X 790 (R 2 2 N) (X 100 (R 2 2 N) (R 2 2 N)))),(90,8,R 6 112492 (X 79 (R 2 2 N) (X 10 (R 2 2 N) (R 2 2 N)))),(8,9,R 9 5094317 N),(1,8,R 8 636708 (F [(1,[131,449]),(5,[129,3009,9665,10433,24897]),(6,[134,223937,257217]),(8,[131]),(14,[129]),(16,[130,8897]),(20,[132,45377])])),(1,9,R 9 5093733 (F [(1,[132,194,833,1473]),(5,[129,193,705,833,1089]),(6,[131,194,3393]),(8,[132,195,450,1089,2625,3905]),(9,[136]),(14,[129,193,82625]),(16,[130,193,8385]),(20,[131,194])])),(30000,7,R 4 1772 (X 15600 (R 3 11 N) (X 5400 (R 3 19 N) (R 3 11 N)))),(20000,8,R 5 14180 (X 5800 (R 3 11 N) (X 1000 (R 3 19 N) (X 2800 (R 3 19 N) (X 440 (R 3 19 N) (X 7460 (R 3 19 N) (X 1470 (R 3 19 N) (R 3 11 N)))))))),(9000,8,R 5 14189 (X 3800 (R 3 11 N) (X 1360 (R 3 19 N) (X 730 (R 3 19 N) (X 320 (R 3 19 N) (X 970 (R 3 19 N) (X 600 (R 3 11 N) (X 200 (R 3 11 N) (X 20 (R 3 19 N) (X 890 (R 3 11 N) (R 3 11 N))))))))))),(900,8,R 5 14189 (X 610 (R 3 19 N) (X 180 (R 3 11 N) (X 34 (R 3 11 N) (R 3 11 N))))),(90,8,R 3 374 (X 76 (R 5 723 N) (X 8 (R 5 1243 N) (R 5 659 N)))),(6,8,R 8 374646 N),(1,8,R 8 374590 (F [(13,[131,194])])),(1,8,R 8 374582 (F [(3,[132,193,3009,11585,150465]),(13,[139,1217]),(17,[131,1473])])),(1,8,R 8 636790 (F [(0,[131]),(3,[131,833,38465]),(7,[131]),(11,[135,450,17217,36417]),(13,[131,705,4545]),(17,[132,2753])])),(1,8,R 8 636726 (F [(0,[132,1089,29249]),(1,[132,193,705,1985,5697,42177]),(3,[134,449]),(7,[132,193,451]),(8,[132,193,3777,16449,84417]),(11,[131,193]),(13,[132,193]),(17,[131,193,10049])])),(10000,8,R 5 14125 (X 8900 (R 3 11 N) (R 3 19 N))),(7000,8,R 4 1900 (X 5800 (R 4 91 N) (X 870 (R 4 155 N) (R 4 154 N)))),(1000,8,R 4 1909 (X 890 (R 4 154 N) (X 100 (R 4 155 N) (R 4 155 N)))),(1000,8,R 3 374 (X 990 (R 5 1235 N) (R 5 1243 N))),(500,7,R 7 79068 N),(400,8,R 3 374 (X 290 (R 5 723 N) (X 28 (R 5 1243 N) (R 5 715 N)))),(80,9,R 9 5094334 N),(10,8,R 8 636779 N),(8,9,R 9 5094334 N),(1,8,R 8 636790 (F [(0,[131,193,5057]),(1,[131,1217,16449]),(2,[130]),(3,[131,193,449,5697]),(4,[129,705,34625]),(5,[129,12609]),(7,[131,449,7233,16065,39489]),(10,[133,3777]),(12,[129,1985,3009]),(31,[129,1217,77889])])),(1,8,R 8 636799 (F [(0,[132,127809]),(1,[132,18113]),(2,[130,194,833,17345]),(3,[134,1217,4545]),(4,[129,1473,12737]),(5,[129,449,1857,2625,7233,33345]),(7,[132,197313]),(10,[131,449]),(12,[129,6977]),(14,[129]),(30,[129,193,705,833]),(31,[129,193,449,1089])])),(7000,8,R 5 14189 (X 5900 (R 3 11 N) (X 860 (R 3 19 N) (R 3 11 N)))),(1000,8,R 3 374 (X 890 (R 5 731 N) (X 108 (R 5 1243 N) (R 5 1243 N)))),(1000,8,R 5 14189 (X 880 (R 3 19 N) (X 78 (R 3 19 N) (R 3 11 N)))),(900,8,R 4 1909 (X 690 (R 4 154 N) (X 79 (R 4 155 N) (X 29 (R 4 155 N) (X 10 (R 4 155 N) (X 81 (R 4 155 N) (X 6 (R 4 155 N) (R 4 91 N)))))))),(70,8,R 6 112493 (X 68 (R 2 2 N) (R 2 2 N))),(9,8,R 8 636790 N),(1,8,R 8 636725 (F [(1,[132]),(16,[130])])),(8,8,R 8 636788 N),(1,8,R 8 636716 (F [(1,[131]),(8,[131,11457]),(16,[130,705,12353])])),(1,8,R 8 636725 (F [(1,[134]),(8,[133,4289,6593]),(16,[130,449])])),(6,8,R 1 4 (R 7 79599 N)),(1,8,R 8 636716 (F [(1,[131,193,705,2369,2753,150849]),(8,[131,193,32577]),(16,[130,194,449,8385])])),(1,8,R 8 636716 (F [(1,[137,450]),(4,[129,449,705,10433]),(6,[131]),(8,[133,1089]),(16,[130])])),(1,8,R 8 636797 (F [(1,[131,833,1473]),(2,[130,195,2625]),(4,[129,102849]),(6,[134]),(8,[131,449,705]),(16,[130,1857]),(30,[129,193,705,3777,6209,167745])])),(1,9,R 9 5094326 (F [(1,[132,194]),(2,[130,705]),(4,[129,193,6465,72257,92609]),(6,[131,194]),(8,[132,194,1473,17345,70593]),(9,[135,1089,1473,8385,9665]),(10,[131,198]),(16,[130,193,705,833,44865,52673]),(30,[129,449,40385])])),(5000,7,R 4 1772 (X 3600 (R 3 11 N) (X 520 (R 3 19 N) (R 3 11 N)))),(800,7,R 4 1773 (X 780 (R 3 19 N) (R 3 11 N))),(200,8,R 8 636798 N),(1000,7,R 7 46821 N),(900,8,R 4 1909 (X 780 (R 4 90 N) (X 86 (R 4 155 N) (R 4 90 N)))),(90,8,R 4 1909 (X 79 (R 4 154 N) (X 10 (R 4 91 N) (R 4 90 N)))),(8,8,R 8 636789 N),(1,9,R 9 5094390 (F [(0,[131,193,449])])),(1,8,R 8 374646 (F [(0,[132]),(1,[132,234177]),(2,[130,194]),(3,[134,4673]),(4,[129,2625,155073]),(5,[129]),(12,[129,3009,14529]),(14,[129,1089])])),(900,8,R 6 112493 (X 820 (R 2 2 N) (R 2 2 N))),(90,8,R 7 636780 (X 89 (R 1 0 N) (R 1 0 N))),(9,8,R 8 636797 N),(1,9,R 9 5094390 (F [(1,[132,196,449])])),(700,8,R 1 6 (X 580 (R 7 46814 N) (X 20 (R 7 79599 N) (R 7 46811 N)))),(90,8,R 6 112493 (X 88 (R 2 2 N) (R 2 1 N))),(9,9,R 9 5093887 N),(1,8,R 8 636733 (F [(0,[132,2369,3009]),(1,[132]),(2,[130,195,65345]),(3,[135,115265]),(4,[129]),(5,[129,3777]),(12,[129,449,8385,27713,80577]),(14,[129])])),(100,9,R 9 5094390 N),(70,8,R 3 310 (X 69 (R 5 731 N) (R 5 714 N))),(9,9,R 9 5093887 N),(1,8,R 8 374582 (F [(0,[132,449,2753,5697,149313]),(1,[132,449]),(2,[130,194,1217,56129,106689]),(3,[133,123585]),(4,[129,449,127553]),(5,[129,1985,4289]),(12,[129]),(14,[129,833,1217,29505])])),(10,8,R 8 374591 N),(6,8,R 8 636733 N),(1,8,R 8 374582 (F [(0,[131,193,1857,3393]),(2,[130,449,6977,35009,38337]),(3,[131,193,60225]),(4,[129,705,4673]),(5,[129,25665]),(11,[132,449,17729]),(12,[129])])),(1,9,R 9 5093813 (F [(0,[133]),(1,[135,3009,7233,94145]),(2,[130,194,1473]),(3,[132,449,1089]),(4,[129,833,1217,1859,5313]),(6,[131]),(7,[134,449,83009,110145]),(10,[131,1473,56129]),(11,[131,705,5697]),(12,[129]),(13,[137,1857])])),(1,9,R 9 2996661 (F [(0,[131,833,12609]),(1,[131,195]),(2,[130,705,1090,1217]),(3,[131,11585]),(4,[129,193,2369,6465,6593,27713]),(5,[129,193,450]),(6,[134,196,1473]),(7,[131,193,833,3905]),(8,[131,194,2625]),(9,[131,3393]),(10,[133,194,449,1985]),(11,[135,193]),(12,[129,193]),(13,[131,193]),(14,[129,193,1217,31937]),(15,[130,16833]),(16,[130,193,705,1985]),(17,[132,193,705]),(18,[130,1473]),(19,[130,833]),(21,[129,7233]),(22,[130])])),(1,9,R 9 5093878 (F [(0,[132,194,705,1217,9537,14273]),(1,[132,1089,10049]),(2,[130,31169]),(3,[134,194,833,5313,102977]),(4,[129,8129,12353]),(5,[129,6849,20289]),(6,[131,449,4545,10433,98753]),(7,[132,7233]),(8,[132,28097]),(9,[139,1217,1985,53057]),(10,[131,3777]),(11,[131,2369]),(12,[129,833]),(13,[132,449]),(14,[129,449]),(15,[130,193,449,156225]),(16,[130,449,1217,22209]),(17,[131,1985]),(18,[130,193,131393]),(19,[130,193,14657]),(21,[129,4673]),(22,[130,196,449,17345,104129]),(30,[129,102209]),(31,[129])]))] 100 1000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert9_T3a_0 : PLift (items tier_T3a 9 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,6,R 6 0 N),(300000,9,R 9 2097216 N),(80000,8,R 8 266305 N),(20000,6,R 6 8200 N),(60000,8,R 6 108690 (X 56000 (R 2 2 N) (R 2 2 N))),(30000,7,R 5 9434 (X 19000 (R 2 2 N) (X 1080 (R 2 2 N) (X 9820 (R 2 2 N) (R 2 1 N))))),(9000,7,R 5 10002 (X 7800 (R 2 2 N) (X 940 (R 2 2 N) (R 2 2 N)))),(1000,8,R 6 121124 (X 990 (R 2 1 N) (R 2 2 N))),(40000,7,R 7 38026 N),(30000,7,R 7 79002 N),(20000,7,R 5 15140 (X 9800 (R 2 2 N) (X 230 (R 2 2 N) (X 9870 (R 2 2 N) (R 2 2 N))))),(6000,7,R 7 75027 N),(4000,8,R 8 641380 N),(20000,7,R 7 79643 N),(30000,8,R 6 108827 (X 20800 (R 2 2 N) (R 2 2 N))),(10000,8,R 5 22820 (X 8900 (R 3 19 N) (X 1080 (R 3 19 N) (R 3 19 N)))),(10000,7,R 4 1819 (X 8900 (R 3 19 N) (R 3 19 N))),(9000,8,R 5 18715 (X 5800 (R 3 19 N) (X 590 (R 3 19 N) (X 1390 (R 3 19 N) (X 270 (R 3 19 N) (X 940 (R 3 19 N) (R 3 18 N))))))),(900,7,R 5 14628 (X 780 (R 2 2 N) (X 28 (R 2 2 N) (R 2 2 N)))),(90,7,R 5 15140 (X 78 (R 2 2 N) (X 4 (R 2 2 N) (R 2 2 N)))),(8,8,R 8 645477 N),(1,7,R 7 80164 (F [(0,[136]),(1,[130,449]),(2,[129,193,1089,1985,2369,3777,7233]),(3,[130])])),(1,7,R 7 80173 (F [(0,[131,195,449]),(1,[130]),(2,[129]),(3,[130,193,10433,18753,87105])])),(5000,7,R 1 3 (R 6 9362 N)),(5000,8,R 5 22957 (X 4800 (R 3 19 N) (R 3 19 N))),(7000,8,R 5 18861 (X 4700 (R 3 19 N) (X 1200 (R 3 19 N) (X 144 (R 3 19 N) (R 3 18 N))))),(900,7,R 5 14637 (X 780 (R 2 2 N) (X 110 (R 2 2 N) (R 2 1 N)))),(90,7,R 5 15149 (X 84 (R 2 2 N) (R 2 1 N))),(8,7,R 7 80685 N),(1,9,R 9 5131044 (F [(0,[135])])),(1,7,R 7 80172 (F [(0,[131,194,152513]),(1,[130,1473]),(2,[129]),(3,[130,193,5697,6209])])),(1000,8,R 6 117164 (X 980 (R 2 2 N) (R 2 2 N))),(700,7,R 4 2348 (X 560 (R 3 19 N) (X 104 (R 3 19 N) (R 3 18 N)))),(90,7,R 5 14619 (X 78 (R 2 2 N) (X 6 (R 2 2 N) (R 2 2 N)))),(9,8,R 8 641397 N),(1,7,R 7 80676 (F [(0,[131,194,1473]),(1,[130,14529,39617,91073]),(2,[129,3393]),(3,[130,193,833,3777,7233,49217])])),(100,8,R 5 18796 (X 99 (R 3 19 N) (R 3 19 N))),(70,8,R 6 117028 (X 58 (R 2 1 N) (X 2 (R 2 2 N) (R 2 1 N)))),(8,8,R 8 641388 N),(1,8,R 8 640804 (F [(0,[133,78273]),(2,[129,193,450,833,2369])])),(1,8,R 8 641452 (F [(0,[131,196]),(1,[130]),(2,[129,2753,10049,11457,21185])])),(10,8,R 8 641407 N),(6,8,R 8 641461 N),(1,8,R 8 641380 (F [(0,[132,1217,5057]),(1,[130,115265]),(16,[134,193])])),(1,7,R 7 80165 (F [(0,[131,194]),(1,[130,449,154689]),(2,[129,3009]),(3,[130,193]),(4,[131,4545,10049]),(5,[134,1217]),(6,[132,1473]),(7,[132,449,705,1089]),(16,[131,3777,54593,127169])])),(1,7,R 7 47404 (F [(0,[138,449,14913,30657]),(1,[130,193,18753]),(2,[129]),(3,[130,1089,1857]),(4,[132,1985,3905,8769,12353]),(5,[131,193,833,2625]),(6,[131]),(7,[131]),(8,[130,31169,31937,52673]),(10,[129,193,150849]),(12,[129,193,2369,68417,215745]),(16,[132,833]),(18,[131,195,19905])])),(1,4,R 4 0 (F [(0,[131,83009]),(1,[130,5697,92609,99393]),(2,[129,193,449,3777,7233,182849]),(3,[130,47553]),(4,[131,193]),(5,[132,1985]),(6,[133,194,64577,176193]),(7,[133,193,106689]),(8,[130]),(9,[131,11458,199745]),(10,[129,833]),(11,[130,193,449,1217,27585,74433]),(12,[129,1217,5057]),(13,[131]),(14,[131,256833]),(15,[132,37953]),(16,[131,194,705,4673,6465,8769]),(17,[129]),(18,[132,449,1473]),(19,[130,194,705,3009,3393,51905])])),(30000,7,R 7 79579 N),(10000,7,R 7 79580 N),(20000,8,R 5 18660 (X 19000 (R 3 19 N) (R 3 19 N))),(9000,7,R 5 14628 (X 7900 (R 2 2 N) (X 1000 (R 2 2 N) (R 2 2 N)))),(1000,8,R 4 2485 (X 990 (R 4 155 N) (R 4 92 N))),(9000,8,R 5 18860 (X 7900 (R 3 19 N) (X 1000 (R 3 19 N) (R 3 19 N)))),(1000,9,R 9 5164534 N),(5000,7,R 1 4 (R 6 9946 N)),(3000,9,R 9 5131701 N),(1000,8,R 5 18861 (X 990 (R 3 19 N) (R 3 19 N))),(900,8,R 5 22957 (X 890 (R 3 19 N) (R 3 19 N))),(90,8,R 8 645485 N),(9,8,R 8 645421 N),(1,8,R 8 645485 (F [(2,[129,193,2369,8129]),(3,[130,39233]),(5,[132])])),(6000,8,R 6 117037 (X 5800 (R 2 2 N) (R 2 2 N))),(700,7,R 7 79643 N),(300,9,R 9 5163949 N),(600,7,R 7 79579 N),(400,9,R 9 5164469 N),(500,7,R 7 79058 N),(300,9,R 9 5163949 N),(100,8,R 8 645484 N),(90,8,R 6 121133 (X 89 (R 2 2 N) (R 2 2 N))),(9,8,R 8 641397 N),(1,8,R 8 641389 (F [(2,[129,193,833]),(3,[130,1473,51905]),(5,[132])])),(600,8,R 6 121122 (X 580 (R 2 2 N) (R 2 2 N))),(50,7,R 7 78994 N),(50,9,R 9 5163885 N),(90,8,R 6 117092 (X 89 (R 2 2 N) (R 2 2 N))),(10,9,R 9 5131182 N),(80,9,R 9 5131694 N),(10,8,R 8 645421 N),(9,9,R 9 5131694 N),(1,8,R 8 641397 (F [(2,[129,193,1089,14273]),(3,[130,836]),(5,[132,1217])])),(60,8,R 5 18788 (X 58 (R 3 19 N) (R 3 19 N))),(9,9,R 9 5163876 N),(1,7,R 7 80165 (F [(3,[130,193,4673,8769])])),(9,9,R 9 5131190 N),(1,8,R 8 641389 (F [(0,[131,449]),(2,[129]),(3,[130,13505]),(5,[132,193,12737])])),(8,9,R 9 5131182 N),(1,8,R 8 641389 (F [(0,[132,1089]),(2,[129,1217,3905,10049,158273]),(3,[130,1473,70977]),(5,[131,193,2369])])),(1,7,R 7 80164 (F [(0,[131]),(1,[130,1089]),(2,[129,193,2369]),(3,[130,33345]),(4,[131,193,834]),(5,[135,449]),(6,[132,194,449,2369,3777,26177]),(7,[132,193,28737]),(9,[131,833,2625]),(11,[130,193]),(17,[129,6593,9665])])),(5,8,R 8 641324 N),(1,7,R 7 80164 (F [(0,[131,705,1857,4673]),(3,[130])])),(1,8,R 8 641325 (F [(0,[132,194]),(2,[129,4673,109377,230849]),(3,[130,193,705])])),(1,8,R 8 641314 (F [(0,[131]),(1,[130,193]),(2,[129,2753,15297]),(3,[130,4545]),(4,[131,450]),(5,[134,193,2625]),(6,[132,1217,94785,127937]),(7,[132]),(9,[131]),(11,[130]),(17,[129])])),(1,9,R 9 5131116 (F [(0,[136,119873,120129]),(1,[130,833]),(2,[129,193,41409]),(3,[130,449,94145]),(4,[132,193,4673,7233,145473]),(5,[131]),(6,[131,196]),(7,[131,193,706,5057,251073]),(9,[133,1217]),(11,[130,193,833,143169,165057]),(17,[129])])),(1,6,R 6 0 (F [(0,[131,193,2753,4546,11073]),(1,[130,449,3393,18113,137153]),(2,[129,1985]),(3,[130,193,2369,10049]),(4,[131,18753,38337,41025]),(5,[132]),(6,[133,833]),(7,[133,449]),(8,[130,193,206657]),(9,[131,193,449,1857,1985,3777,6465]),(10,[129,1473]),(11,[130,1089,12737]),(12,[129,1857,3905,8129,128193]),(13,[131,173633]),(14,[131,449]),(15,[132]),(16,[131,1089,3009,6593,87489]),(17,[129,193,449,3009,6849]),(18,[132,833,36929]),(19,[130])])),(20000,7,R 4 1828 (X 15800 (R 3 11 N) (X 4000 (R 3 11 N) (R 3 11 N)))),(10000,7,R 7 47388 N),(10000,8,R 5 22957 (X 5900 (R 3 11 N) (X 680 (R 3 19 N) (X 2720 (R 3 19 N) (X 680 (R 3 11 N) (R 3 19 N)))))),(10000,8,R 5 22957 (X 7400 (R 3 11 N) (X 590 (R 3 11 N) (X 52 (R 3 19 N) (X 1938 (R 3 19 N) (R 3 11 N)))))),(2000,7,R 1 4 (R 6 9890 N)),(5000,8,R 5 22957 (X 2900 (R 3 19 N) (X 880 (R 3 19 N) (X 200 (R 3 11 N) (X 24 (R 3 19 N) (R 3 19 N)))))),(2000,8,R 4 2485 (X 780 (R 4 156 N) (X 210 (R 4 157 N) (X 12 (R 4 157 N) (X 888 (R 4 92 N) (R 4 91 N)))))),(700,8,R 5 22957 (X 520 (R 3 19 N) (X 96 (R 3 19 N) (R 3 11 N)))),(60,7,R 7 47397 N),(40,8,R 8 645566 N),(100,7,R 4 2869 (X 80 (R 3 19 N) (R 3 11 N))),(40,7,R 7 80172 N),(30,8,R 1 5 (X 24 (R 7 80695 N) (R 7 80164 N))),(6,8,R 8 379244 N),(1,7,R 7 47395 (F [(0,[132,449,1218]),(6,[131,705,14913])])),(1,7,R 7 47396 (F [(0,[131,3393]),(6,[132,193])])),(1,8,R 8 641380 (F [(0,[133,193,705]),(6,[131,8129,24513,157889])])),(1,8,R 8 383412 (F [(0,[131,1985,20289]),(6,[136,450,6593,47553])])),(8,8,R 8 645421 N),(1,8,R 8 383340 (F [(0,[132,2369,22977])])),(1,8,R 8 641388 (F [(0,[131,705,16833]),(3,[130,5057,6209]),(6,[132,193,259265])])),(4,8,R 8 645485 N),(1,7,R 7 47900 (F [(0,[133,1473,4545]),(6,[131,833,46529])])),(1,8,R 8 383204 (F [(0,[131,1217,2625]),(6,[135,193])])),(1,8,R 8 383341 (F [(0,[132,193,1857,10433]),(3,[130,195]),(6,[131])])),(1,8,R 8 383349 (F [(0,[131,449,4289,21185,49473]),(1,[130,194]),(3,[130,17345]),(6,[132,31169])])),(1,8,R 8 383340 (F [(0,[138,1089]),(1,[130,706,20289]),(2,[129,193,449]),(3,[130,833]),(4,[132,194,112193,243393]),(5,[131]),(6,[131,193,705]),(7,[131,194,3905]),(8,[130,71873]),(14,[132,1985]),(16,[132,193,147009])])),(1,8,R 8 641388 (F [(0,[131,194,833]),(1,[130,1089]),(2,[129,12225]),(3,[130,193,109377]),(4,[131]),(5,[132]),(6,[133,1217,19905]),(7,[133]),(8,[130,195,449,20033,259649]),(9,[131,198,6209,108609]),(11,[130,705]),(14,[131,1474]),(16,[131,449,1857,25409,95297])])),(9000,8,R 4 2412 (X 7900 (R 4 156 N) (X 1000 (R 4 156 N) (R 4 157 N)))),(1000,9,R 9 5164022 N),(4000,7,R 5 14628 (X 3800 (R 2 1 N) (R 2 2 N))),(3000,8,R 4 2485 (X 1900 (R 4 156 N) (X 147 (R 4 157 N) (R 4 92 N)))),(700,8,R 6 121124 (X 590 (R 2 2 N) (X 16 (R 2 2 N) (R 2 1 N)))),(100,9,R 9 5164470 N),(100,8,R 1 3 (R 7 80172 N)),(80,9,R 9 5131254 N),(10,8,R 8 645411 N),(8,9,R 9 5131254 N),(1,8,R 8 645485 (F [(0,[135]),(1,[130,833,8897,17217,32193]),(2,[129,193,26945]),(3,[130,54977]),(6,[131,193,212673])])),(1,8,R 8 641316 (F [(0,[131,194,17345]),(1,[130,1217,5697]),(2,[129,2753,36929]),(3,[130,193,449,69569]),(4,[131,2625]),(5,[132,8385]),(6,[133,833,5057]),(7,[133,705,6465]),(8,[130,194]),(10,[129,93377]),(12,[129,2625,6209])])),(900,8,R 5 18797 (X 890 (R 3 11 N) (R 3 11 N))),(90,8,R 7 645484 (X 89 (R 1 0 N) (R 1 0 N))),(9,9,R 9 5164461 N),(1,8,R 8 641388 (F [(0,[131,20289]),(1,[130,193,833]),(2,[129]),(3,[130]),(4,[131,449]),(5,[132,193,3393]),(7,[133,1473,2625]),(12,[129,193,705,1089])])),(700,8,R 4 2485 (X 580 (R 4 92 N) (X 42 (R 4 157 N) (R 4 155 N)))),(20,7,R 7 79058 N),(60,9,R 9 5164022 N),(10,8,R 6 121131 (R 2 1 N)),(8,9,R 9 5164022 N),(1,8,R 8 641389 (F [(0,[134,833,2625]),(1,[130,705,15425]),(2,[129,193,2369]),(3,[130,449,1474,1857,145985]),(4,[132,195,1473,1985,203585]),(6,[131,193,705,2370,173505]),(10,[129,705,219713])])),(1,9,R 9 5130605 (F [(0,[131,196,3009,3393,38849]),(1,[130,449]),(2,[129,1089]),(3,[130,193,12609]),(4,[131,1089,24257]),(5,[132,1985,8769]),(6,[133]),(7,[133,449,17729])])),(90,8,R 5 22893 (X 89 (R 3 11 N) (R 3 11 N))),(9,9,R 9 5164462 N),(1,8,R 8 645419 (F [(0,[131,705,6593]),(1,[130,193,1217,2753,8129,50369]),(2,[129,449,705,153153,170177]),(3,[130]),(4,[131,188993]),(5,[132,193,705,10689]),(7,[134,4545,5697,155073])])),(70,8,R 3 438 (X 59 (R 5 740 N) (X 7 (R 5 1260 N) (R 5 1235 N)))),(7,8,R 8 645493 N),(1,7,R 7 80685 (F [(0,[131,1857,16833]),(1,[130,194,41793]),(2,[129,2753,70593]),(6,[132])])),(1,8,R 8 645494 (F [(0,[133,14529]),(1,[130]),(2,[129,193,1217,19649]),(6,[131,193,449])])),(1,8,R 8 383332 (F [(0,[131,194,2753]),(1,[130,67137]),(2,[129,1473,1985]),(3,[130,193,833]),(4,[131,449]),(5,[132,12353]),(6,[137]),(7,[134,706]),(8,[130,196,1217]),(10,[129,449,3009,10433]),(12,[129,6977,91713,200769])]))] 100 979980 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert9_T3a_1 : PLift (items tier_T3a 9 [(9,9,R 9 5164022 N),(1,8,R 8 641315 (F [(0,[131,449]),(1,[130,193,4545,43329,108737]),(2,[129,833,6593]),(3,[130,127553]),(4,[131,12609]),(5,[135,193,1089,1473,3905,6849]),(6,[132]),(7,[132]),(9,[131,9537])])),(6,8,R 8 645566 N),(1,8,R 8 641389 (F [(0,[132,449,24257]),(1,[130,705,21185]),(2,[129,193]),(3,[130,11585,12609]),(4,[133,194,1217,5057,145089]),(5,[131,833,155073,248897]),(6,[131,193,705,27713])])),(1,8,R 8 645420 (F [(0,[131,194]),(1,[130]),(2,[129,449,1217]),(3,[130,193]),(4,[131]),(5,[134]),(6,[132,1089,12609]),(7,[132]),(8,[130,194,146369]),(10,[129,833,166977]),(12,[129,1985,41025])])),(1,6,R 6 0 (F [(0,[136,705]),(1,[130,193,1473]),(2,[129,705]),(3,[130,58049]),(4,[132,2753]),(5,[131,193,705]),(6,[131]),(7,[131,833,3778,173249]),(8,[130,449,1089,1217]),(9,[133]),(10,[129,193,1859,2369,11585]),(11,[130,22209]),(12,[129,193,449]),(13,[132,194,449]),(14,[132,193,2369]),(15,[131,195,21569]),(16,[132,449]),(17,[129,1089,149697]),(18,[131,194,53697]),(19,[130,5313])])),(1,6,R 6 0 (F [(0,[131]),(1,[130,8385]),(2,[129,193,3393]),(3,[130,705]),(4,[131,193]),(5,[132,449,4289,4673,114497]),(6,[133,195,449,1985]),(7,[133,193]),(8,[130]),(9,[131]),(10,[129,128193]),(11,[130,193]),(12,[129,170433]),(13,[131,705,6465]),(14,[131]),(15,[132,833]),(16,[131,195,26177]),(17,[129,1217,5057]),(18,[132]),(19,[130,194,4673,16449,92865])])),(4000,7,R 1 4 (R 6 9883 N)),(3000,8,R 4 2485 (X 2800 (R 4 92 N) (R 4 156 N))),(900,8,R 4 2485 (X 890 (R 4 157 N) (R 4 92 N))),(90,8,R 8 379262 N),(9,8,R 8 383358 N),(1,8,R 8 645420 (F [(0,[131,12737]),(1,[130,193]),(2,[129]),(3,[130]),(4,[131,833,6593]),(5,[132,193]),(7,[133]),(9,[131,835,4289,53697])])),(900,8,R 1 6 (X 890 (R 7 80174 N) (R 7 47919 N))),(90,8,R 8 645567 N),(9,8,R 8 645503 N),(1,8,R 8 645411 (F [(0,[131]),(1,[130]),(2,[129,193,449,4289]),(3,[130]),(4,[131,193,4545,29505,80577]),(5,[132,1089,12609]),(7,[133,193,705,22209,172737]),(9,[131]),(17,[129])])),(700,8,R 4 2412 (X 680 (R 4 157 N) (R 4 157 N))),(90,8,R 5 22956 (X 89 (R 3 11 N) (R 3 19 N))),(9,9,R 9 5163950 N),(1,8,R 8 641380 (F [(0,[131,705,1089,48065,56385]),(1,[130,193,7233]),(2,[129,705,22593]),(3,[130,213185]),(4,[131,10433,27713,112193]),(5,[132,193,449,705]),(7,[133,33345])])),(90,8,R 1 6 (X 89 (R 7 47918 N) (R 7 80695 N))),(8,8,R 1 4 (R 7 80678 N)),(1,8,R 8 641388 (F [(2,[129,705,2625,11457]),(3,[130,833]),(4,[132,449]),(5,[131,193,705,2369]),(7,[131,6209])])),(1,8,R 8 641316 (F [(0,[131,833,8129,9537,32193]),(1,[130]),(2,[129,193,1985,2369,5313,110913]),(3,[130,449,705]),(4,[131,193]),(5,[132,7233,38465,58305]),(7,[134,193]),(9,[131,1857,1985]),(17,[129,833,1473,8897])])),(70,8,R 6 121197 (X 68 (R 2 1 N) (R 2 2 N))),(9,9,R 9 5164526 N),(1,8,R 8 641388 (F [(0,[131]),(1,[130,193]),(2,[129,449,3777]),(3,[130,3009]),(4,[131,22209]),(5,[132,193]),(7,[134,5057,6593,121665]),(12,[129,193,833,1985,25665,65345]),(13,[131,194,1089,2625])])),(8,8,R 8 379254 N),(1,8,R 8 383341 (F [(0,[132,10433]),(2,[129,23873]),(3,[130]),(4,[133,833]),(5,[131,193,449]),(7,[131,1985])])),(1,9,R 9 5131117 (F [(0,[131,12737,17985,141633]),(1,[130]),(2,[129,193,11585]),(3,[130,833]),(4,[131,193,449,78785]),(5,[138,22977,172353]),(7,[132,193,705,1089,3393,133185]),(9,[131,2753]),(13,[131,14273])])),(6,8,R 8 383404 N),(1,8,R 8 645494 (F [(0,[132,194,1217,31169,47553]),(2,[129,2753,11073]),(3,[130,193,2625])])),(1,9,R 9 5163364 (F [(0,[131,705]),(1,[130,193,833]),(2,[129,705,1857,24897,255297]),(3,[130,449,251457]),(4,[131,1985,4289]),(5,[134,193,705,1217]),(6,[132,18753]),(7,[132,4673]),(9,[131,17345]),(12,[129,193,9665]),(13,[131,195])])),(1,6,R 6 0 (F [(0,[135,2754,3009,5697]),(1,[130,449,3777]),(2,[129,193]),(3,[130,705]),(4,[132,193]),(5,[131,1985,39617]),(6,[131,194,833,24897,174017]),(7,[131,193,449,4289,17985,20033]),(8,[130]),(9,[133,449,14273]),(10,[129,1473,5697]),(11,[130,193,2369,3009]),(12,[129,1091,3393,121665]),(13,[132,706,3905,5313,6465]),(14,[132,449]),(15,[131,23873]),(16,[132,194]),(17,[129,449]),(18,[131,833,1857]),(19,[130,194,46913])])),(1,6,R 6 0 (F [(0,[131,193,449,14657]),(1,[130]),(2,[129,833,1089,59457,154305]),(3,[130,193,3905]),(4,[131,1089]),(5,[132,92865]),(6,[133,2625]),(7,[133]),(8,[130,193,1857,22593]),(9,[131,193,5697]),(10,[129,8129]),(11,[130,1217,197697]),(12,[129,706,1217,8897,99137]),(13,[131,91457]),(14,[131,4545,6465]),(15,[132,449,56129]),(16,[131]),(17,[129,193,2369,31169]),(18,[132,35009]),(19,[130,11457])])),(5000,8,R 5 22957 (X 3800 (R 3 11 N) (X 260 (R 3 19 N) (R 3 11 N)))),(900,8,R 4 2485 (X 690 (R 4 92 N) (X 102 (R 4 157 N) (X 8 (R 4 157 N) (R 4 92 N))))),(90,8,R 1 6 (X 78 (R 7 80685 N) (X 4 (R 7 80695 N) (R 7 80684 N)))),(7,8,R 8 645566 N),(1,8,R 8 379245 (F [(0,[131]),(1,[130,194,449,3905]),(3,[130])])),(1,8,R 8 645485 (F [(0,[136,449,6465]),(1,[130,3009]),(2,[129,193]),(3,[130,25665]),(6,[131,193]),(8,[130,834,36033,167489])])),(1,8,R 8 645485 (F [(0,[131,196]),(1,[130,15297]),(2,[129,449]),(3,[130,193,1217,82497,216897]),(4,[131,1857,132033,133185]),(6,[133,12737,14657,43713]),(8,[130,194,705,17345])])),(800,7,R 7 80172 N),(200,9,R 9 5164470 N),(700,8,R 4 2485 (X 590 (R 4 156 N) (X 72 (R 4 157 N) (R 4 153 N)))),(80,9,R 9 5164526 N),(10,8,R 8 641316 N),(8,9,R 9 5164014 N),(1,8,R 8 645484 (F [(0,[134,71873]),(1,[130]),(2,[129,193,449,1857,6465]),(3,[130,3393]),(6,[131,193,833,3393,5313,46529])])),(1,8,R 8 379172 (F [(0,[131,194,1985,3777]),(1,[130]),(2,[129,834,10049]),(3,[130,193]),(4,[131,1217,26817]),(5,[132,22209]),(6,[133]),(7,[133,705]),(8,[130,198,449]),(10,[129,16065]),(12,[129,449,20289])])),(80,7,R 1 5 (R 6 10012 N)),(20,9,R 9 3067390 N),(70,8,R 5 22893 (X 59 (R 3 11 N) (X 9 (R 3 19 N) (R 3 11 N)))),(8,9,R 9 5163958 N),(1,8,R 8 645485 (F [(0,[133,3393,11585,208065]),(1,[130,449]),(2,[129,193])])),(1,9,R 9 3033956 (F [(0,[131,194,449,4545,10690]),(1,[130,833]),(2,[129]),(3,[130,193]),(4,[131]),(5,[132,10433]),(6,[135,1985,2753]),(7,[134,1089,8897])])),(10,9,R 9 3067390 N),(6,8,R 8 645485 N),(1,8,R 8 645485 (F [(0,[132,2753]),(1,[130,3393]),(2,[129,193])])),(1,8,R 8 641316 (F [(0,[131,195,5313]),(1,[130,1857,20033]),(2,[129]),(3,[130,193,833,1089,6849,225089]),(4,[131,450,6977]),(5,[134]),(6,[132]),(7,[132,705,1473,6465,156225]),(8,[130,194]),(10,[129,450]),(12,[129])])),(1,8,R 8 641388 (F [(0,[135,833]),(1,[130,193,1985]),(2,[129]),(3,[130,449,242753]),(4,[132]),(5,[131,193,1473]),(6,[131,6465,22593,223937]),(7,[131,8769]),(8,[130,1473,3905,10433,69825]),(10,[129,193,3393]),(11,[130,1217]),(12,[129,193,1217,6465]),(17,[129,833])])),(1,6,R 6 0 (F [(0,[131,17729]),(1,[130,449,83009]),(2,[129,193,4545]),(3,[130,1985,6465]),(4,[131,193,22977]),(5,[132,21569]),(6,[133,194,1217,17345,43073]),(7,[133,193,449,1857,5313,39489]),(8,[130]),(9,[131,449,1089,20289,211649]),(10,[129,15425,78273,108353]),(11,[130,193,16833]),(12,[129,11073,25665]),(13,[131]),(14,[131,449]),(15,[132,2625,40385,154305]),(16,[131,194,705,1473]),(17,[129,449,5697,19649,166977]),(18,[132,8897]),(19,[130,195,705])])),(700,8,R 5 18732 (X 690 (R 3 11 N) (R 3 11 N))),(60,7,R 7 80155 N),(40,9,R 9 3066878 N),(90,8,R 8 645565 N),(9,8,R 8 641407 N),(1,8,R 8 383340 (F [(0,[131,2753,53697,221505]),(1,[130,1218]),(2,[129,193,6849]),(3,[130]),(4,[131,193,1857]),(5,[132,450,3905]),(7,[136,193,705,20289,23873])])),(70,7,R 5 15149 (X 68 (R 2 1 N) (R 2 1 N))),(10,9,R 9 5164031 N),(9,9,R 9 5164534 N),(1,8,R 8 383341 (F [(0,[131]),(1,[130,6593,20289]),(2,[129,193,41409]),(3,[130,82113]),(4,[131,193]),(5,[134,833,3009,3777,27713]),(7,[132,193,184257])])),(7,8,R 8 383421 N),(1,8,R 8 641324 (F [(0,[131,3905,5057]),(1,[130,193,1089,12225]),(2,[129,1217,119745]),(3,[130,63809]),(4,[131,833]),(5,[135,193,450]),(7,[132])])),(1,9,R 9 5131117 (F [(0,[134,169409]),(1,[130]),(2,[129,193,31937]),(3,[130,833,123585]),(4,[132,193,449,68033,179009]),(5,[131]),(6,[131,194]),(7,[131,193,705,4545,14273,15297]),(9,[133])])),(1,6,R 6 0 (F [(0,[131,193,833]),(1,[130,31937]),(2,[129]),(3,[130,193,449,204225,238529]),(4,[131,6209]),(5,[132,1857,6465]),(6,[133]),(7,[133,1089,3393]),(8,[130,193,251073]),(9,[131,193,119105]),(10,[129,1089,19905]),(11,[130]),(12,[129,106817]),(13,[131,833,2625]),(14,[131]),(15,[132,1089]),(16,[131]),(17,[129,193,834,1217]),(18,[132]),(19,[130,449,20033])])),(500,7,R 4 2869 (X 380 (R 3 11 N) (X 24 (R 3 19 N) (R 3 11 N)))),(90,8,R 1 6 (X 78 (R 7 80677 N) (X 2 (R 7 80175 N) (R 7 80676 N)))),(6,8,R 8 641324 N),(1,8,R 8 645420 (F [(0,[132,193,449]),(1,[130,3905,6849])])),(1,9,R 9 5163876 (F [(0,[131,833,1985]),(1,[130,197]),(6,[132,16833])])),(1,8,R 8 645420 (F [(0,[135,143169,223425]),(1,[130,705,4289,13505,102849]),(2,[129,193,1473]),(3,[130]),(4,[132,194]),(6,[131,193,705,1089,4545,200769]),(8,[130,449,1857,31937,157889])])),(1,8,R 8 641389 (F [(0,[131,194,58817]),(1,[130]),(2,[129,35649]),(3,[130,193,77889]),(4,[131,204225]),(5,[132,449]),(6,[133,449,78657,232385]),(7,[133,25665]),(8,[130,194,833,1089]),(10,[129,5057])])),(100,9,R 9 5164014 N),(70,8,R 4 2485 (X 68 (R 4 93 N) (R 4 153 N))),(8,9,R 9 5163502 N),(1,8,R 8 645484 (F [(0,[133,449,1089,6593,163137]),(1,[130,1473]),(2,[129,193,2369,29505]),(3,[130,834]),(6,[131,193,2369,3905])])),(1,9,R 9 3066724 (F [(0,[131,195,833,29633,49217]),(1,[130,1089,3905]),(2,[129,449,2625,51777,137793]),(3,[130,193,1857,38849]),(4,[131,4289]),(5,[132,36545]),(6,[134,6209]),(7,[135,705,4545,4673,8769])])),(10,9,R 9 5164534 N),(6,8,R 8 641397 N),(1,8,R 8 645484 (F [(0,[132,8897]),(1,[130,705,1089,1985]),(2,[129,193]),(3,[130,24513]),(6,[131,193,705])])),(1,8,R 8 645348 (F [(0,[131,194]),(1,[130]),(2,[129]),(3,[130,193,449,1985,2753]),(4,[131,42177]),(5,[135,54593]),(6,[132]),(7,[132,833,1857]),(8,[130,195,51777]),(10,[129]),(12,[129])])),(1,8,R 8 645484 (F [(0,[134,705]),(1,[130,193,449,3393,4545,202433]),(2,[129,705,20033]),(3,[130,70977]),(4,[132,1857,3778,39617]),(5,[131,193,705]),(6,[131,1473,2625]),(7,[131,449,1090,10433,24257]),(8,[130,145985]),(10,[129,193,1089,6465,6849,58049]),(11,[130,6209]),(12,[129,193,2369]),(17,[129,449,23873])])),(1,6,R 6 0 (F [(0,[131,449]),(1,[130,833,4289,22209,52929]),(2,[129,193,1857]),(3,[130,705,1089,1217,6593,43713]),(4,[131,193]),(5,[132]),(6,[133,194]),(7,[133,193]),(8,[130,234177]),(9,[131]),(10,[129,1217,18753]),(11,[130,193,833,1473]),(12,[129]),(13,[131,706]),(14,[131,6593,63809,77889]),(15,[132,449,1473,8769,181313]),(16,[131,194,9665]),(17,[129,137025]),(18,[132,5057,14273,227009]),(19,[130,194,2625])])),(40,7,R 7 46291 N),(40,9,R 9 5164030 N),(9,8,R 8 383358 N),(1,8,R 8 383340 (F [(0,[131,97985]),(1,[130,449,1985,53697,87873]),(2,[129,193,2369]),(3,[130,8385,9665]),(4,[131,193,1217]),(5,[133]),(7,[132,193,449,705,6209,178497])])),(8,9,R 9 3066879 N),(1,9,R 9 3066725 (F [(0,[133]),(1,[130,1089,14273,14913,18113]),(2,[129,193,450]),(3,[130,706]),(4,[132,193,8385]),(5,[131,1857,4289]),(6,[131,195]),(7,[131,193]),(9,[134,1473])])),(1,6,R 6 0 (F [(0,[131,193,1473]),(1,[130,3009,37953]),(2,[129,5057,15297]),(3,[130,193,2369,42305,218049]),(4,[131,31425]),(5,[132,833,14273]),(6,[135,1217]),(7,[134]),(8,[130,193,449]),(9,[131,193,4673]),(10,[129,6465,36545]),(11,[130]),(12,[129,450,705,1985]),(13,[131,449]),(14,[131,833]),(15,[132,3393]),(16,[131,449,834]),(17,[129,193,2753,6593,12225,12609]),(18,[132,2753]),(19,[130,6465])])),(50,7,R 5 15149 (X 39 (R 2 1 N) (X 8 (R 2 2 N) (R 2 1 N)))),(7,8,R 8 645493 N),(1,8,R 8 379245 (F [(0,[131]),(1,[130,194,3393])])),(1,8,R 8 383341 (F [(0,[134,1857]),(1,[130]),(2,[129,193,12609]),(3,[130,449,22337]),(6,[131,193])]))] 979980 999959 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert9_T3a_2 : PLift (items tier_T3a 9 [(1,8,R 8 645485 (F [(0,[131,194,32193]),(1,[130,449]),(2,[129]),(3,[130,193,2625]),(4,[131,833,6977]),(6,[133,1473,18753]),(7,[133,449,1217,3009]),(8,[130,195,705,41793,82497])])),(10,9,R 9 3066862 N),(6,8,R 8 645493 N),(1,8,R 8 645493 (F [(0,[132]),(1,[130]),(2,[129,193,24513])])),(1,8,R 8 645411 (F [(0,[131,194,16065]),(1,[130]),(2,[129]),(3,[130,193]),(4,[131]),(5,[133,450,833]),(6,[132,449,12353]),(7,[132,705]),(8,[130,194,8769]),(10,[129,4673,163137,171969]),(12,[129,1089])])),(1,8,R 8 645421 (F [(0,[133]),(1,[130,193]),(2,[129,1089,5057]),(3,[130]),(4,[132,449,1089]),(5,[131,193]),(6,[131,9665,16449,206145]),(7,[131,1217,60609]),(8,[130,6593,13505]),(10,[129,193,449,833,2369]),(11,[130,8897]),(12,[129,193,3905]),(17,[129,64833])])),(1,6,R 6 0 (F [(0,[131]),(1,[130,2625]),(2,[129,193,60225]),(3,[130,449,4673,8769,228545]),(4,[131,193,1985,3009]),(5,[132]),(6,[136,195,12737,46529]),(7,[134,193,833,10689,153537]),(8,[130,14657]),(9,[131]),(10,[129,1857]),(11,[130,193,5057]),(12,[129]),(13,[131,67905]),(14,[131,1089,1217]),(15,[132,4673]),(16,[131,197,705,6465,29633]),(17,[129,10433]),(18,[132,1089,6209,9665,16065]),(19,[130,194,449,705,6209,238017])])),(7,8,R 8 379245 N),(1,7,R 7 80165 (F [(0,[131,833,1857,8385,161985]),(1,[130,193,449,171329]),(2,[129,4289,4545]),(3,[130]),(4,[131]),(5,[132,193,3393]),(7,[136,449])])),(1,9,R 9 3066221 (F [(0,[132,449,162753,224705]),(1,[130]),(2,[129,193,53697]),(3,[130]),(4,[133,193,95937]),(5,[131,59969]),(6,[131,194,202433]),(7,[131,193,705,29889]),(9,[132,1089,2625])])),(1,6,R 6 0 (F [(0,[131,193,5313,15425,133313]),(1,[130]),(2,[129,449,1473,69569,182849]),(3,[130,193,1217,10689]),(4,[131]),(5,[135]),(6,[132,1089]),(7,[132,223425]),(8,[130,193,833,3393]),(9,[131,193,6465]),(10,[129,1217]),(11,[130,449,111809]),(12,[129,833]),(13,[131,1473,2753,13505,38337]),(14,[131]),(15,[134,22593]),(16,[131]),(17,[129,193,2369,35649]),(18,[133,449,24257]),(19,[130,2753])])),(4,8,R 8 383340 N),(1,8,R 8 645485 (F [(0,[133]),(1,[130,449,705,833]),(2,[129,193,10689,19905,205377])])),(1,8,R 8 383341 (F [(0,[131,195,449]),(1,[130]),(2,[129,1089,224705]),(3,[130,193,65345]),(4,[131,1089,41025]),(6,[135,833]),(7,[134,8129]),(8,[130,194])])),(1,6,R 6 0 (F [(0,[132,705,4289,8769,39617]),(1,[130,193]),(2,[129,450,706,834,31937]),(3,[130,117185]),(4,[133,9665]),(5,[131,193,705,2625]),(6,[131,111809]),(7,[131]),(8,[130]),(9,[132,38465]),(10,[129,193]),(11,[130,449,20289]),(12,[129,193]),(13,[133,194]),(14,[133,193,1089,1473]),(15,[131,194]),(16,[134,2753]),(17,[129,1473,3393]),(18,[131,194,449,1089,8129,58817]),(19,[130])])),(1,6,R 6 0 (F [(0,[131]),(1,[130,31937]),(2,[129,193,10049]),(3,[130,705,15297]),(4,[131,193,59457]),(5,[134,3905]),(6,[132,194]),(7,[132,193,1217]),(8,[130,449,4545]),(9,[131,15425,32577,65217]),(10,[129,8769,55233]),(11,[130,193,14913]),(12,[129,451,54977,108609]),(13,[131,449,705,6465]),(14,[131]),(15,[136,35649]),(16,[131,194,449]),(17,[129]),(18,[133]),(19,[130,195,833,1089])])),(1,6,R 6 0 (F [(0,[137,193,41793,63809]),(1,[130,1857,6209]),(2,[129]),(3,[130,193,91713]),(4,[132,833]),(5,[131,449,1089,6849]),(6,[131,449,87489]),(7,[131,1473,4673]),(8,[130,193]),(9,[133,193,834]),(10,[129,2753]),(11,[130,3777]),(12,[129,705,3009,28097,140993]),(13,[132]),(14,[132,1217,6465]),(15,[131,3009]),(16,[132,1985]),(17,[129,193,9537]),(18,[131,6593]),(19,[130])])),(1,6,R 6 0 (F [(0,[131,1089,50369]),(1,[]),(2,[]),(3,[130,833,21185]),(4,[131,449,13505]),(5,[132,193,1473,2369]),(6,[133]),(7,[133,705,3777,11457,17217]),(8,[130,1473]),(9,[131]),(10,[129,193,449,1985]),(11,[130,6465]),(12,[129,193,24513]),(13,[131,193]),(14,[131,194,1857]),(15,[132,193,5057,19649,54977]),(16,[131,31937]),(17,[129,146369]),(18,[132,193,1985]),(19,[130,3905])]))] 999959 1000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert10_T1_0 : PLift (items tier_T1 10 [(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,4,R 4 0 N),(9000000,7,R 7 0 N),(30000000,9,R 9 0 N),(10000000,9,R 9 4497993 N),(7000000,8,R 8 262145 N),(3000000,8,R 8 300178 N),(5000000,8,R 8 561225 N),(3000000,8,R 8 333466 N),(2000000,10,R 4 2339 (X 1900000 (R 6 9371 N) (R 6 10020 N))),(3000000,7,R 7 42049 N),(2000000,7,R 7 74386 N),(2000000,8,R 8 341723 N),(1000000,9,R 9 5125404 N),(600000,7,R 7 74888 N),(400000,9,R 9 3029284 N),(700000,7,R 7 79571 N),(300000,10,R 6 187253 (X 290000 (R 4 73 N) (R 4 92 N))),(2000000,7,R 7 74769 N),(2000000,7,R 4 1820 (R 3 18 N)),(2000000,8,R 5 22747 (X 1800000 (R 3 19 N) (R 3 10 N))),(1000000,10,R 6 150381 (X 970000 (R 4 155 N) (R 4 155 N))),(700000,7,R 7 79059 N),(300000,9,R 9 3037549 N),(600000,7,R 5 13523 (X 480000 (R 2 1 N) (X 41000 (R 2 2 N) (R 2 2 N)))),(400000,10,R 5 23926 (X 390000 (R 5 1259 N) (X 9900 (R 5 731 N) (R 5 750 N)))),(600000,8,R 6 116450 (X 480000 (R 2 1 N) (X 100000 (R 2 2 N) (R 2 1 N)))),(300000,10,R 4 3446 (X 190000 (R 6 5932 N) (X 100000 (R 6 5915 N) (R 6 5942 N)))),(90000,10,R 5 23925 (X 89000 (R 5 733 N) (R 5 742 N))),(9000,10,R 5 23926 (X 8900 (R 5 1252 N) (R 5 741 N))),(900,10,R 6 216437 (X 890 (R 4 89 N) (R 4 92 N))),(90,10,R 6 216437 (X 89 (R 4 89 N) (R 4 92 N))),(8,9,R 9 3042157 N),(1,9,R 9 3028763 (F [(45,[323]),(47,[833]),(51,[321]),(53,[193,1473,2753,3777]),(57,[193,321,1217]),(58,[449,14913,87873,257217]),(59,[705])])),(1,9,R 9 936228 (F [(45,[322,2753,94785]),(47,[193,14529]),(51,[193,321,6209]),(53,[]),(57,[321,449,2625]),(58,[193]),(59,[9665,33473])])),(3000000,8,R 8 640667 N),(2000000,8,R 4 2339 (X 1800000 (R 4 91 N) (R 4 92 N))),(1000000,9,R 9 3033372 N),(1000000,10,R 5 19244 (X 990000 (R 5 741 N) (R 5 741 N))),(500000,7,R 1 4 (R 6 9883 N)),(500000,10,R 3 438 (X 490000 (R 7 47981 N) (R 7 48055 N))),(600000,8,R 5 18659 (X 580000 (R 3 11 N) (R 3 18 N))),(300000,10,R 3 438 (X 290000 (R 7 47534 N) (R 7 48054 N))),(90000,10,R 4 3446 (X 89000 (R 6 5989 N) (R 6 6006 N))),(9000,10,R 10 24604022 N),(900,10,R 10 24599990 N),(90,10,R 10 41119158 N),(9,10,R 10 24604086 N),(1,7,R 7 80084 (F [(35,[3009]),(40,[193,705,833]),(41,[]),(45,[322]),(46,[449,41409]),(47,[193,2369,10689,12609,173505]),(51,[193,321]),(52,[]),(53,[705,1217,8385,14657,101057]),(57,[321,5697,59969]),(58,[193,1089,9537]),(59,[19649,208449])])),(500000,7,R 7 47388 N),(300000,10,R 4 3446 (X 290000 (R 6 5932 N) (X 9900 (R 6 5923 N) (R 6 5942 N)))),(90000,10,R 3 438 (X 89000 (R 7 47453 N) (R 7 47535 N))),(9000,10,R 4 3446 (X 8900 (R 6 5924 N) (R 6 5942 N))),(900,10,R 10 24341942 N),(90,9,R 9 3042806 N),(8,9,R 9 3037549 N),(1,8,R 8 380204 (F [(53,[193,2369]),(59,[705,18113,22593])])),(1,9,R 9 936228 (F [(45,[322,1473,4545]),(47,[193]),(51,[193,321,449,156225]),(53,[31169,221505]),(57,[321,4673,12737]),(58,[193,100545]),(59,[450,5697,37953,247233])])),(80000,10,R 3 438 (X 79000 (R 7 46893 N) (R 7 47534 N))),(9000,9,R 9 3042295 N),(900,10,R 10 40852926 N),(90,10,R 10 24075710 N),(8,9,R 9 3037549 N),(1,8,R 8 379693 (F [(53,[193,8897]),(59,[449,6465,95169])])),(1,9,R 9 3041637 (F [(53,[705]),(59,[127937])])),(8000,9,R 9 3009463 N),(900,9,R 9 3042231 N),(90,9,R 9 3042231 N),(8,9,R 9 3037029 N),(1,8,R 8 379692 (F [(53,[193,449]),(59,[705,1217,49217])])),(1,8,R 8 641835 (F [(47,[193,2369]),(53,[1985,16065]),(57,[321,59457]),(58,[193]),(59,[])])),(800,10,R 10 24337782 N),(90,9,R 9 3042231 N),(8,9,R 9 3037541 N),(1,8,R 8 379692 (F [(53,[193,1985,2369]),(59,[4673,8769,19649,208449])])),(1,8,R 8 379691 (F [(47,[193,449,1473]),(53,[705,1857]),(57,[321,2625]),(58,[193,1217]),(59,[])])),(80,10,R 3 381 (R 7 47533 N)),(8,9,R 9 3037029 N),(1,8,R 8 379628 (F [(53,[193,1217]),(59,[706,261057])])),(1,8,R 8 641828 (F [(47,[193,1857]),(53,[]),(57,[321,449,1089,1473]),(58,[193]),(59,[28097])])),(7,9,R 9 3037469 N),(1,9,R 9 3037533 (F [(59,[6465,209345])])),(1,9,R 9 3037541 (F [(53,[705,53697]),(57,[321,83265]),(59,[4545,77633])])),(1,9,R 9 3033372 (F [(41,[193]),(45,[193,322,449,3777,7233,182849]),(47,[3009,231233]),(51,[321,3393]),(52,[193,18113]),(53,[449]),(57,[321,1985]),(58,[]),(59,[])]))] 1000 100000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert10_T2b_0 : PLift (items tier_T2b 10 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,7,R 7 0 N),(6000000,10,R 10 35660873 N),(1000000,9,R 9 4457819 N),(600000,9,R 9 4457755 N),(300000,9,R 9 4457820 N),(100000,9,R 9 2360684 N),(300000,9,R 9 2360547 N),(200000,9,R 9 2360612 N),(100000,9,R 9 2360748 N),(100000,8,R 8 557212 N),(100000,9,R 9 2360693 N),(100000,9,R 9 2360621 N),(40000,9,R 9 2360621 N),(20000,9,R 9 2360631 N),(30000,10,R 3 438 (X 23000 (R 7 36886 N) (R 7 36883 N))),(6000,9,R 9 2360686 N),(4000,9,R 9 2360631 N)] 100 10000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert10_T2a_0 : PLift (items tier_T2a 10 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,7,R 7 0 N),(4000000,9,R 9 4793482 N),(700000,8,R 8 299081 N),(300000,7,R 7 70738 N),(400000,7,R 7 45641 N),(400000,7,R 7 78994 N),(200000,7,R 7 74970 N),(200000,7,R 7 74906 N),(300000,7,R 7 79011 N),(200000,7,R 7 79075 N),(200000,8,R 5 10084 (X 120000 (R 3 19 N) (R 3 19 N))),(100000,8,R 5 9581 (X 92000 (R 3 19 N) (R 3 18 N))),(300000,7,R 4 1251 (X 104000 (R 3 19 N) (R 3 19 N))),(100000,7,R 7 79004 N),(200000,8,R 8 632547 N),(100000,8,R 5 10020 (X 97000 (R 3 18 N) (R 3 18 N))),(100000,8,R 8 632621 N),(100000,8,R 5 10084 (X 77000 (R 3 18 N) (X 3200 (R 3 19 N) (X 18800 (R 3 18 N) (R 3 19 N))))),(60000,8,R 4 1900 (X 42000 (R 4 154 N) (R 4 146 N))),(30000,8,R 5 10093 (X 9700 (R 3 18 N) (X 290 (R 3 18 N) (X 22 (R 3 19 N) (X 11388 (R 3 18 N) (X 6500 (R 3 18 N) (X 640 (R 3 19 N) (R 3 18 N)))))))),(9000,8,R 5 10093 (X 5800 (R 3 18 N) (X 1100 (R 3 18 N) (X 202 (R 3 19 N) (X 1338 (R 3 18 N) (X 450 (R 3 18 N) (R 3 10 N))))))),(900,8,R 5 10093 (X 590 (R 3 10 N) (X 100 (R 3 18 N) (X 22 (R 3 18 N) (X 135 (R 3 18 N) (X 42 (R 3 18 N) (R 3 18 N))))))),(80,10,R 7 641900 (X 67 (R 3 19 N) (X 5 (R 3 18 N) (R 3 18 N)))),(10,9,R 9 5061558 N),(6,9,R 9 2701741 N),(1,7,R 7 79076 (F [(2,[131,194,2369]),(4,[130,193,449])])),(1,8,R 8 632684 (F [(4,[130])])),(1,8,R 8 632628 (F [(4,[130,705,1217,29249])])),(1,9,R 9 5061029 (F [(4,[130,195])])),(200000,8,R 5 10036 (X 178000 (R 3 19 N) (R 3 11 N))),(100000,7,R 7 46309 N),(100000,8,R 5 10093 (X 76000 (R 3 19 N) (R 3 11 N))),(100000,8,R 5 10093 (X 47000 (R 3 19 N) (X 22000 (R 3 19 N) (X 10400 (R 3 19 N) (X 950 (R 3 19 N) (R 3 11 N)))))),(90000,8,R 5 10093 (X 19600 (R 3 11 N) (X 1080 (R 3 19 N) (X 18720 (R 3 19 N) (X 5800 (R 3 19 N) (X 12600 (R 3 19 N) (X 2100 (R 3 19 N) (X 680 (R 3 19 N) (X 9120 (R 3 19 N) (X 4100 (R 3 19 N) (X 4000 (R 3 11 N) (X 2300 (R 3 19 N) (X 7300 (R 3 11 N) (X 2200 (R 3 19 N) (R 3 11 N))))))))))))))),(2000,7,R 7 46244 N),(8000,9,R 9 5061119 N),(50000,7,R 7 79084 N),(50000,8,R 5 10093 (X 38000 (R 3 19 N) (R 3 11 N))),(70000,8,R 5 10029 (X 41000 (R 3 19 N) (X 12800 (R 3 19 N) (X 4000 (R 3 19 N) (X 1320 (R 3 19 N) (X 1950 (R 3 19 N) (X 7730 (R 3 19 N) (R 3 11 N)))))))),(20000,9,R 9 5057463 N),(9000,8,R 5 10093 (X 7000 (R 3 19 N) (X 980 (R 3 11 N) (X 186 (R 3 19 N) (R 3 11 N))))),(1000,9,R 9 2964479 N),(70000,8,R 5 10093 (X 53000 (R 3 19 N) (X 6900 (R 3 19 N) (X 3600 (R 3 19 N) (X 4300 (R 3 19 N) (R 3 19 N)))))),(10000,8,R 3 374 (X 8000 (R 5 1235 N) (R 5 1235 N))),(10000,9,R 9 5061630 N),(9000,9,R 9 5057471 N),(1000,9,R 9 5061631 N),(60000,8,R 3 374 (X 58000 (R 5 722 N) (R 5 1235 N))),(30000,9,R 9 5060543 N),(7000,8,R 6 108397 (X 6800 (R 2 1 N) (R 2 1 N))),(3000,10,R 10 40488886 N)] 100 10000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert10_T3b_0 : PLift (items tier_T3b 10 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,7,R 7 0 N),(3000000,9,R 9 0 N),(1000000,9,R 9 2400841 N),(600000,8,R 8 336970 N),(400000,8,R 8 636194 N),(600000,8,R 6 75411 (X 490000 (R 2 2 N) (R 2 2 N))),(300000,7,R 5 14043 (X 280000 (R 2 2 N) (R 2 2 N))),(100000,8,R 8 632475 N),(200000,7,R 7 46812 N),(300000,7,R 5 14043 (X 230000 (R 2 2 N) (R 2 2 N))),(100000,7,R 4 1763 (X 96000 (R 3 19 N) (R 3 19 N))),(100000,7,R 5 14043 (X 96000 (R 2 2 N) (R 2 2 N))),(90000,7,R 5 14052 (X 78000 (R 2 2 N) (R 2 2 N))),(10000,8,R 5 14180 (X 9900 (R 3 19 N) (R 3 19 N))),(100000,7,R 4 1772 (X 79000 (R 3 19 N) (X 20000 (R 3 19 N) (R 3 19 N)))),(50000,7,R 5 14043 (X 27000 (R 2 2 N) (R 2 2 N))),(40000,8,R 5 14180 (X 24000 (R 3 19 N) (X 6600 (R 3 19 N) (R 3 19 N)))),(5000,7,R 7 79579 N),(5000,9,R 9 5094390 N),(300000,7,R 5 14043 (X 170000 (R 2 2 N) (R 2 2 N))),(100000,7,R 7 79596 N),(200000,8,R 4 1899 (X 180000 (R 4 155 N) (R 4 147 N))),(100000,8,R 5 14189 (X 79000 (R 3 19 N) (X 17700 (R 3 19 N) (R 3 19 N)))),(60000,7,R 7 79588 N),(40000,8,R 3 374 (X 38000 (R 5 1243 N) (X 1900 (R 5 1235 N) (R 5 1243 N)))),(40000,7,R 7 79578 N),(60000,8,R 5 14125 (X 49000 (R 3 19 N) (X 10000 (R 3 19 N) (R 3 19 N)))),(60000,7,R 4 1773 (X 48000 (R 3 19 N) (X 11000 (R 3 19 N) (R 3 19 N)))),(30000,8,R 5 14189 (X 9900 (R 3 19 N) (X 3700 (R 3 19 N) (X 6300 (R 3 19 N) (X 1470 (R 3 19 N) (X 7530 (R 3 19 N) (R 3 19 N))))))),(9000,8,R 5 14189 (X 6900 (R 3 19 N) (X 900 (R 3 19 N) (X 500 (R 3 19 N) (X 690 (R 3 19 N) (R 3 19 N)))))),(900,8,R 5 14189 (X 690 (R 3 19 N) (X 100 (R 3 19 N) (X 84 (R 3 19 N) (X 25 (R 3 19 N) (R 3 19 N)))))),(80,8,R 6 112493 (X 76 (R 2 2 N) (R 2 2 N))),(10,9,R 9 5094325 N),(8,9,R 9 5094334 N),(1,9,R 9 5094317 (F [(1,[131,705,16065,21185,78785]),(6,[134,449]),(8,[131]),(14,[129,449]),(16,[130,449]),(20,[132])])),(1,9,R 9 5061557 (F [(1,[132,194,449]),(5,[129,193,1473]),(6,[131,194,1089,50369]),(8,[132,195,1985]),(9,[139,103745,173505]),(14,[129,193]),(16,[130,193]),(20,[131,194,31937])])),(200000,7,R 4 1772 (X 136000 (R 3 19 N) (X 62000 (R 3 11 N) (R 3 11 N)))),(100000,7,R 7 46308 N),(100000,8,R 5 14189 (X 58000 (R 3 11 N) (X 16400 (R 3 19 N) (X 23600 (R 3 11 N) (R 3 11 N))))),(100000,8,R 5 14189 (X 68000 (R 3 11 N) (X 19200 (R 3 19 N) (X 12600 (R 3 19 N) (R 3 11 N))))),(40000,7,R 4 1773 (X 20800 (R 3 19 N) (X 17000 (R 3 11 N) (R 3 19 N)))),(50000,8,R 3 374 (X 17800 (R 5 731 N) (X 2400 (R 5 1243 N) (X 11400 (R 5 1243 N) (X 6200 (R 5 731 N) (X 2000 (R 5 731 N) (X 200 (R 5 1243 N) (X 8900 (R 5 1243 N) (R 5 1227 N))))))))),(9000,8,R 3 374 (X 5600 (R 5 723 N) (X 1000 (R 5 1243 N) (X 1160 (R 5 1243 N) (X 300 (R 5 1243 N) (R 5 1243 N)))))),(900,8,R 4 1909 (X 580 (R 4 91 N) (X 68 (R 4 155 N) (X 130 (R 4 155 N) (X 30 (R 4 91 N) (R 4 91 N)))))),(60,8,R 3 310 (X 58 (R 5 723 N) (R 5 1243 N))),(20,9,R 9 5094398 N),(10,8,R 8 636734 N),(6,9,R 9 2997239 N),(1,8,R 8 636798 (F [(0,[131]),(3,[131,14657,61889]),(7,[131,194,4289,54593,149313]),(11,[132,194]),(13,[131,194,449,833,48065,124865]),(17,[134,194,706,11585,48705])])),(1,8,R 8 636726 (F [(0,[133,193,449,705,5313]),(1,[135,449,4673,20289,29633]),(3,[132,193]),(7,[134,1090]),(8,[133,15425]),(11,[131]),(13,[139]),(17,[131,449]),(25,[131])])),(1,9,R 9 5094326 (F [(0,[131,2625,22593]),(1,[131]),(3,[131,705]),(7,[131]),(8,[131,450,6977]),(11,[135,8385]),(13,[131,3905,9665]),(17,[132,1089,4673]),(25,[133,194])])),(1,9,R 9 2996662 (F [(0,[132]),(1,[132,193]),(3,[134,82625]),(6,[131,193,5313,15425]),(7,[132,193,705]),(8,[132,193,47553]),(10,[131,193,213953]),(11,[131,193,4289,110145,222017]),(13,[132,193,5697,92609,99393]),(17,[131,193,1217,5057]),(25,[131,449,10433])])),(60000,7,R 7 79581 N),(40000,8,R 3 374 (X 29000 (R 5 1243 N) (X 10000 (R 5 1235 N) (R 5 1243 N)))),(30000,7,R 7 79580 N),(40000,8,R 3 374 (X 28000 (R 5 1235 N) (X 6400 (R 5 1243 N) (R 5 1243 N)))),(9000,8,R 4 1909 (X 7700 (R 4 155 N) (X 290 (R 4 91 N) (X 550 (R 4 155 N) (R 4 155 N))))),(1000,9,R 9 5093878 N),(9000,8,R 5 14189 (X 7800 (R 3 19 N) (X 530 (R 3 19 N) (X 560 (R 3 11 N) (X 88 (R 3 19 N) (R 3 11 N)))))),(1000,9,R 9 5093823 N),(3000,7,R 7 79580 N),(5000,9,R 9 5094399 N),(1000,8,R 3 374 (X 990 (R 5 1235 N) (R 5 1243 N))),(800,9,R 9 5094335 N),(100,8,R 8 636790 N),(80,9,R 9 5094391 N),(10,8,R 8 636790 N),(8,9,R 9 5094391 N),(1,9,R 9 5094327 (F [(0,[131,193,1473,4545]),(1,[131,1089,39489]),(2,[130,705]),(3,[131,193,449,833,2753,15425,27713]),(4,[129]),(5,[129]),(7,[131,449]),(10,[133,3393]),(12,[129,833])])),(1,9,R 9 5094335 (F [(0,[132,705,1089]),(1,[132]),(2,[130,194]),(3,[134]),(4,[129,1217]),(5,[129,449,8129]),(7,[132,2369]),(10,[131,449,1985]),(12,[129,2369,73793]),(31,[129,193,449,1857,3009,12353,56769])])),(50000,7,R 4 1773 (X 42000 (R 3 19 N) (R 3 19 N))),(20000,8,R 5 14189 (X 8900 (R 3 11 N) (X 3500 (R 3 19 N) (X 5500 (R 3 11 N) (X 2000 (R 3 19 N) (X 99 (R 3 11 N) (R 3 19 N))))))),(9000,8,R 3 374 (X 7200 (R 5 1243 N) (X 780 (R 5 731 N) (X 24 (R 5 1243 N) (R 5 731 N))))),(1000,9,R 9 5094391 N),(2000,7,R 7 46794 N),(7000,9,R 9 5094391 N),(1000,9,R 9 5094326 N),(7000,8,R 4 1909 (X 5800 (R 4 90 N) (X 540 (R 4 155 N) (X 620 (R 4 155 N) (R 4 154 N))))),(800,8,R 3 374 (X 790 (R 5 731 N) (R 5 1243 N))),(200,9,R 9 5094326 N),(200,7,R 7 79562 N),(700,9,R 9 5094391 N),(100,9,R 9 5094326 N),(700,8,R 4 1909 (X 590 (R 4 155 N) (X 44 (R 4 155 N) (X 63 (R 4 155 N) (R 4 91 N))))),(80,9,R 9 5093806 N),(20,9,R 9 5094326 N),(20,7,R 7 78554 N),(70,9,R 9 5094391 N),(10,9,R 9 5094326 N),(70,9,R 9 5094335 N),(9,9,R 9 5094335 N),(1,8,R 8 374582 (F [(1,[132]),(4,[129,834,251585]),(6,[131,1089,2753]),(8,[132,833,4545,6209]),(16,[130,1217])])),(8,9,R 9 5094390 N),(1,8,R 8 636789 (F [(1,[131]),(6,[132,449]),(8,[131]),(16,[130,449,705,94145])])),(1,9,R 9 5094318 (F [(1,[134,449,3393]),(6,[131,17217]),(8,[133,99393]),(16,[130,19649])])),(6,9,R 9 5094334 N),(1,8,R 8 636798 (F [(1,[131,193,449,705,1857,1985,3777,6465]),(8,[131,193]),(16,[130,194,9537])])),(1,9,R 9 5094325 (F [(1,[135,12225]),(6,[131,4673]),(8,[133,449,215873]),(16,[130,56385])])),(1,9,R 9 5094326 (F [(1,[131]),(2,[130,195,204993]),(4,[129]),(6,[134,833,3009,26177,39617]),(8,[131,705,18753,38337,41025]),(9,[131,194,1217,8129]),(16,[130,1217,6209,54849,100289])])),(1,9,R 9 5094335 (F [(1,[132,194,133185]),(2,[130,449,705,3393,18113,137153]),(4,[129,193]),(6,[131,194]),(8,[132,194,1217]),(9,[136,15297]),(16,[130,193,705,2369,10049]),(30,[129,1089,4545,49217])])),(50000,8,R 5 14189 (X 28000 (R 3 11 N) (X 11000 (R 3 19 N) (X 980 (R 3 11 N) (X 88 (R 3 19 N) (R 3 11 N)))))),(9000,8,R 4 1909 (X 6900 (R 4 155 N) (X 1080 (R 4 154 N) (X 184 (R 4 155 N) (R 4 90 N))))),(1000,9,R 9 5094391 N),(10000,8,R 5 14189 (X 9900 (R 3 19 N) (R 3 19 N))),(2000,7,R 7 46300 N),(6000,9,R 9 5094391 N),(1000,8,R 8 636733 N),(200,7,R 7 79587 N),(700,9,R 9 5094327 N),(90,9,R 9 5094327 N),(8,9,R 9 5093878 N),(1,9,R 9 5094382 (F [(0,[131,193,3393,25409]),(1,[131,122433]),(2,[130,250689]),(3,[131,193,4289,11457]),(4,[129,133313]),(7,[131,1089,256065]),(12,[129,28097])])),(1,9,R 9 5094327 (F [(0,[132,449]),(1,[132,449,705,6849]),(2,[130,196,16065]),(3,[134,2369,23873]),(4,[129,449]),(5,[129,3393,13505,15297,119489]),(12,[129,1473,8129,35649,196289])])),(9000,8,R 3 374 (X 7900 (R 5 1243 N) (X 900 (R 5 1243 N) (R 5 731 N)))),(900,8,R 3 374 (X 880 (R 5 1243 N) (R 5 731 N))),(90,8,R 3 374 (X 88 (R 5 1243 N) (R 5 1243 N))),(9,9,R 9 5094334 N),(1,9,R 9 5094382 (F [(1,[132,196]),(6,[131,195]),(8,[132,194]),(9,[135,449,1985]),(16,[130,193])])),(5000,8,R 5 14189 (X 3600 (R 3 11 N) (X 390 (R 3 11 N) (X 74 (R 3 19 N) (R 3 11 N))))),(700,8,R 8 636789 N),(300,9,R 9 5093879 N),(1000,8,R 8 374580 N),(900,9,R 9 5093878 N),(90,9,R 9 5093878 N),(9,10,R 10 40751103 N),(1,9,R 9 5094326 (F [(0,[132,705]),(1,[132,2625,179009]),(2,[130,194,449,1217,56129,152385]),(3,[134]),(4,[129,834,1089,26945]),(5,[129,133697]),(7,[132]),(12,[129])])),(1000,9,R 9 5094391 N),(600,9,R 9 2996663 N),(100,7,R 7 79590 N),(90,9,R 9 5093814 N),(9,10,R 10 40755199 N),(1,9,R 9 5094326 (F [(0,[132,1473,14657]),(1,[132,705,1089]),(2,[130,194,6977,21185]),(3,[135,449]),(4,[129,1857,225729]),(5,[129,10433]),(7,[132,449,2369,12353]),(12,[129,1217,2369])]))] 100 9999800 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert10_T3b_1 : PLift (items tier_T3b 10 [(100,9,R 9 5093815 N),(70,9,R 9 2996735 N),(8,9,R 9 2996662 N),(1,9,R 9 2996663 (F [(0,[131,193]),(4,[129,1473,2753])])),(1,9,R 9 5093814 (F [(0,[132,705,3393]),(1,[132,16833]),(2,[130,195,12225]),(3,[133,2369]),(4,[129]),(5,[129,53057,138305,178625]),(6,[131,154689]),(7,[132,1217,1473,2625]),(10,[131,833,1089]),(12,[129,449,1089])])),(10,9,R 9 5093815 N),(6,9,R 9 2996734 N),(1,9,R 9 5093814 (F [(0,[131,193,76865]),(1,[131,5697]),(2,[130,2369]),(3,[131,193,3905,8897,10049,20033]),(4,[129]),(7,[131,3777]),(11,[132,6977]),(13,[131,705])])),(1,9,R 9 5094399 (F [(0,[133,3777]),(1,[135,706]),(2,[130,194,833,2753]),(3,[132]),(4,[129]),(5,[129,1089,1217,3009,23873,56513]),(11,[131,833,1473,5057]),(12,[129])])),(1,9,R 9 5094389 (F [(0,[131,450,136385]),(1,[131,194,449]),(2,[130,39233,78785,212033]),(3,[131,185793]),(4,[129,193,449,706]),(5,[129,193,7233,29889]),(6,[134,194,54593]),(7,[131,193,1217]),(8,[131,196,5057]),(9,[131,33473]),(10,[133,194,6209,19905,73665]),(11,[135,193,140993]),(12,[129,193,44225]),(13,[131,193,12609]),(14,[129,193]),(15,[130,83393]),(16,[130,193]),(17,[132,193,449,833,3777]),(18,[130,449,1089]),(19,[130]),(21,[129,5057,6593]),(22,[130,705,1217]),(25,[133]),(30,[129,4673]),(31,[129])])),(1,9,R 9 2996662 (F [(0,[132,194]),(1,[132,833,22977]),(2,[130,15297]),(3,[134,195,1857,27585,29633]),(4,[129,1985]),(5,[129,833,2625]),(6,[131]),(7,[132,3905]),(8,[132,449,705,145473,228545]),(9,[137,1089,5057]),(10,[131,6466,11585,43329]),(11,[131,705,1217,1985]),(12,[129]),(13,[132]),(14,[129,1857,8897]),(15,[130,193,1857,103617]),(16,[130]),(17,[131]),(18,[130,193,2625]),(19,[130,193]),(21,[129,833,6465]),(22,[130,194,8385,18753]),(23,[133]),(24,[131,2753]),(25,[131]),(30,[129,705,1857]),(31,[129,3905]),(37,[129,449,37953]),(50,[129])]))] 9999800 10000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert10_T3a_0 : PLift (items tier_T3a 10 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,7,R 7 0 N),(3000000,9,R 9 4793490 N),(800000,9,R 9 4531346 N),(200000,6,R 6 8777 N),(400000,7,R 7 74898 N),(200000,7,R 7 74899 N),(300000,8,R 6 112411 (X 190000 (R 2 2 N) (X 11400 (R 2 2 N) (X 97600 (R 2 2 N) (R 2 1 N))))),(90000,7,R 5 14115 (X 78000 (R 2 2 N) (X 6400 (R 2 2 N) (R 2 2 N)))),(10000,9,R 9 5131181 N),(400000,8,R 8 599633 N),(200000,7,R 7 74890 N),(200000,7,R 4 1827 (X 158000 (R 3 19 N) (X 40000 (R 3 19 N) (R 3 19 N)))),(100000,7,R 4 2267 (X 89000 (R 3 18 N) (R 3 19 N))),(60000,7,R 4 1235 (X 58000 (R 3 18 N) (R 3 19 N))),(40000,8,R 4 2412 (X 39000 (R 4 155 N) (R 4 157 N))),(100000,7,R 7 70289 N),(100000,7,R 7 79652 N),(100000,6,R 6 9288 N),(200000,7,R 5 15140 (X 107000 (R 2 2 N) (R 2 2 N))),(60000,7,R 1 4 (R 6 9947 N)),(40000,8,R 6 121253 (X 39000 (R 2 2 N) (R 2 2 N))),(100000,7,R 4 2341 (X 89000 (R 3 19 N) (R 3 19 N))),(50000,7,R 6 79643 (X 48000 (R 1 0 N) (R 1 0 N))),(40000,8,R 5 22884 (X 13400 (R 3 19 N) (X 14400 (R 3 19 N) (X 2800 (R 3 19 N) (X 9300 (R 3 19 N) (R 3 18 N)))))),(9000,8,R 6 121197 (X 7800 (R 2 2 N) (X 230 (R 2 2 N) (R 2 2 N)))),(900,8,R 5 22884 (X 780 (R 3 19 N) (X 64 (R 3 19 N) (R 3 19 N)))),(90,8,R 6 121253 (X 79 (R 2 2 N) (X 5 (R 2 2 N) (R 2 2 N)))),(8,8,R 8 641462 N),(1,8,R 8 641381 (F [(0,[137,449,705,3393,238913]),(1,[130,3905,152897]),(2,[129,193,705,2625]),(3,[130,33473])])),(1,8,R 8 641397 (F [(0,[131,196,1089]),(1,[130]),(2,[129,449]),(3,[130,193,705,194369])])),(40000,7,R 7 74451 N),(50000,8,R 6 121124 (X 39000 (R 2 2 N) (X 1040 (R 2 2 N) (X 9860 (R 2 2 N) (R 2 2 N))))),(6000,7,R 7 79643 N),(4000,9,R 9 5163885 N),(50000,7,R 5 14628 (X 19800 (R 2 2 N) (X 5200 (R 2 2 N) (X 17400 (R 2 2 N) (R 2 2 N))))),(20000,8,R 5 22957 (X 9800 (R 3 19 N) (X 740 (R 3 19 N) (R 3 19 N)))),(9000,8,R 5 22884 (X 6800 (R 3 19 N) (X 1120 (R 3 19 N) (X 390 (R 3 19 N) (R 3 19 N))))),(900,8,R 5 18788 (X 780 (R 3 19 N) (X 52 (R 3 19 N) (R 3 19 N)))),(90,8,R 6 117101 (X 79 (R 2 2 N) (X 9 (R 2 2 N) (R 2 2 N)))),(9,9,R 9 5131767 N),(1,8,R 8 641453 (F [(0,[131,194,833,141249,247233]),(1,[130]),(2,[129,3009]),(3,[130,193,1089])])),(10000,10,R 6 154989 (X 8900 (R 4 156 N) (X 1000 (R 4 156 N) (R 4 156 N)))),(7000,8,R 5 18861 (X 5600 (R 3 19 N) (X 1020 (R 3 19 N) (R 3 18 N)))),(900,8,R 6 121124 (X 780 (R 2 2 N) (X 100 (R 2 2 N) (R 2 2 N)))),(90,8,R 6 117028 (X 79 (R 2 2 N) (X 1 (R 2 2 N) (R 2 2 N)))),(9,9,R 9 5163950 N),(1,8,R 8 641388 (F [(0,[131,194,6209]),(1,[130,449,1089]),(2,[129,3777,17217]),(3,[130,193,705])])),(500,7,R 7 78554 N),(500,9,R 9 5131182 N),(700,8,R 6 121197 (X 580 (R 2 2 N) (X 25 (R 2 2 N) (R 2 1 N)))),(60,7,R 7 79644 N),(40,9,R 9 5131775 N),(100,9,R 9 5131758 N),(70,8,R 6 117164 (X 58 (R 2 1 N) (X 2 (R 2 2 N) (R 2 1 N)))),(9,9,R 9 5131767 N),(1,8,R 8 641461 (F [(0,[131,194,6849,31937,133185]),(1,[130]),(2,[129,18753]),(7,[134,1473,56129])])),(10,9,R 9 5131774 N),(6,9,R 9 5131694 N),(1,8,R 8 641461 (F [(0,[132]),(1,[130,205889]),(2,[129,193,449,2625,5313,14273,16065]),(16,[134,193,833,18753])])),(1,9,R 9 5130020 (F [(0,[131,194,127809]),(1,[130]),(2,[129]),(3,[130,193,3905,4545]),(4,[131,705,152513]),(5,[134,1985]),(6,[132,38849]),(7,[132]),(16,[131,449]),(18,[133,705])])),(1,9,R 9 5131620 (F [(0,[138]),(1,[130,193,705,12353]),(2,[129]),(3,[130]),(4,[132]),(5,[131,193,449,36417]),(6,[131,449,705,115265]),(7,[131,834,3009]),(8,[130,19649]),(16,[132,1089]),(18,[131,194,2753])])),(1,4,R 4 0 (F [(0,[131,4545,144065]),(1,[130,1985]),(2,[129,193,10049]),(3,[130,3393]),(4,[131,193,450]),(5,[132]),(6,[133,195,3393]),(7,[133,193]),(8,[130,12737,193217,213057]),(9,[131,235073]),(10,[129,450,1857,22977]),(11,[130,193,705,39489]),(12,[129,1089,1473]),(13,[131,12353]),(14,[131,10433]),(15,[132,833,2369,3905]),(16,[131,196,2369]),(17,[129,705]),(18,[132,44225]),(19,[130,194,178625])])),(300000,7,R 4 1819 (X 260000 (R 3 19 N) (R 3 19 N))),(100000,8,R 8 641316 N),(200000,8,R 5 18797 (X 180000 (R 3 19 N) (X 19000 (R 3 19 N) (R 3 19 N)))),(90000,8,R 6 117101 (X 79000 (R 2 2 N) (X 10000 (R 2 2 N) (X 990 (R 2 2 N) (R 2 2 N))))),(5000,7,R 7 79571 N),(5000,9,R 9 5164462 N),(60000,7,R 5 15140 (X 59000 (R 2 2 N) (R 2 2 N))),(30000,8,R 5 18861 (X 25000 (R 3 19 N) (X 4900 (R 3 19 N) (R 3 19 N)))),(6000,7,R 7 80147 N),(4000,9,R 9 5131767 N),(70000,8,R 5 18788 (X 59000 (R 3 19 N) (X 10000 (R 3 19 N) (X 990 (R 3 19 N) (R 3 19 N))))),(8000,7,R 5 14564 (X 7900 (R 2 2 N) (R 2 2 N))),(2000,9,R 9 5163950 N),(4000,7,R 7 78994 N),(6000,8,R 3 438 (X 5900 (R 5 1251 N) (R 5 1260 N))),(9000,8,R 3 438 (X 8800 (R 5 1260 N) (R 5 1260 N))),(900,8,R 4 2485 (X 890 (R 4 156 N) (R 4 157 N))),(90,9,R 9 5163438 N),(9,9,R 9 5131182 N),(1,8,R 8 641316 (F [(0,[131,449,137025]),(1,[130,19649]),(2,[129,193,31169,103745,120257]),(3,[130,705,1217]),(4,[131,193,14529]),(5,[132,833,2625,17345,246465]),(7,[133,193,49217]),(9,[131]),(17,[129,6593])])),(20000,7,R 7 78554 N),(40000,8,R 5 18797 (X 29000 (R 3 19 N) (X 10000 (R 3 19 N) (X 990 (R 3 19 N) (R 3 19 N))))),(20000,10,R 3 438 (X 9900 (R 7 80174 N) (X 184 (R 7 80695 N) (X 9716 (R 7 80687 N) (R 7 80623 N))))),(5000,7,R 7 79131 N),(4000,10,R 3 438 (X 3200 (R 7 80695 N) (R 7 80678 N))),(900,8,R 4 2421 (X 890 (R 4 156 N) (R 4 157 N))),(90,8,R 4 2421 (X 89 (R 4 156 N) (R 4 157 N))),(9,9,R 9 5163438 N),(1,8,R 8 645494 (F [(2,[129,193,449]),(3,[130]),(5,[132,22337,59457,110913])])),(3000,7,R 7 79131 N),(5000,10,R 3 438 (X 3700 (R 7 80174 N) (X 520 (R 7 80695 N) (X 770 (R 7 80695 N) (R 7 80686 N))))),(900,10,R 3 438 (X 800 (R 7 80695 N) (R 7 80685 N))),(90,9,R 9 5164462 N),(9,9,R 9 5131182 N),(1,8,R 8 645494 (F [(2,[129,193]),(3,[130,705]),(4,[131,193,53697]),(5,[132,6977])])),(800,10,R 3 438 (X 680 (R 7 80175 N) (X 38 (R 7 80175 N) (X 81 (R 7 80175 N) (R 7 80695 N))))),(90,10,R 3 438 (X 88 (R 7 80183 N) (R 7 80693 N))),(9,9,R 9 5164030 N),(1,9,R 9 5131108 (F [(0,[131,16833]),(2,[129,193,3009,8897]),(3,[130]),(4,[131,193,833,3393,23489,94913]),(5,[132,449,4289,48065,102209]),(7,[134,193,238529]),(9,[131,833,1089,14657])])),(60,8,R 4 2485 (X 58 (R 4 156 N) (R 4 157 N))),(9,9,R 9 5127085 N),(1,8,R 8 645485 (F [(3,[130,193,6977,31937])])),(9,9,R 9 5164526 N),(1,8,R 8 641397 (F [(0,[131,833,37953]),(1,[130,193,449,1089,152385,169409]),(2,[129]),(3,[130]),(4,[131]),(5,[132,193,1217,3777]),(7,[134,449,8129,20289,31937])])),(7,9,R 9 5163372 N),(1,8,R 8 645429 (F [(3,[130,193,56129])])),(1,8,R 8 641325 (F [(0,[132,705,9665,11585,119745]),(2,[129,449,705,833,4289,14657,18753]),(3,[130]),(4,[133]),(5,[131,193,705]),(7,[131,4545]),(9,[132,1473,11073,23873,24257]),(11,[130,449,100545])])),(1,8,R 8 641388 (F [(0,[131,1473]),(1,[130,1217,3393,5057]),(2,[129,193,1985]),(3,[130,705,39233]),(4,[131,193,12353,19649]),(5,[135]),(6,[132,194,3905]),(7,[132,193]),(9,[131,1857,1985,11457]),(11,[130,193,1089]),(17,[129,3905,5697])])),(5,9,R 9 5131116 N),(1,8,R 8 641325 (F [(0,[131,1089,2753,26817,235073]),(3,[130])])),(1,9,R 9 5164398 (F [(0,[132,194]),(3,[130,193,1217,119105])])),(1,8,R 8 641388 (F [(0,[131,1217,4289]),(1,[130,193,705,1985,10049]),(2,[129]),(3,[130]),(4,[131,5057]),(5,[134,193,449,1473,22977,51905]),(6,[132,450,705]),(7,[132,833]),(9,[131,705,6465]),(11,[130,18753,45377]),(17,[129])])),(1,6,R 6 0 (F [(0,[137,5697]),(1,[130,11457]),(2,[129,193,95937]),(3,[130,1985,20289]),(4,[132,193,449]),(5,[131,1217,2625,4674,17345]),(6,[131,197]),(7,[131,193,1089,1857]),(8,[130,51777]),(9,[133,3393,8897]),(10,[129,449,1089,5697]),(11,[130,193,705]),(12,[129,12609]),(13,[132,3777]),(14,[132,31425]),(15,[131,833,1090,2369]),(16,[132,195,1473,2369]),(17,[129,705]),(18,[131,41153]),(19,[130,194,4673])])),(1,6,R 6 0 (F [(0,[131,193,705,30657]),(1,[130,833]),(2,[129,705,147905]),(3,[130,193,449,1089]),(4,[131,1857]),(5,[132,705,6209]),(6,[133]),(7,[133]),(8,[130,193,39233]),(9,[131,193,5697]),(10,[129,17729]),(11,[130,833]),(12,[129]),(13,[131]),(14,[131,174785]),(15,[132]),(16,[131]),(17,[129,193]),(18,[132,48705,53697,56385]),(19,[130,449])])),(100000,7,R 7 46291 N),(100000,8,R 5 14563 (X 58000 (R 3 11 N) (X 31000 (R 3 19 N) (X 10000 (R 3 11 N) (R 3 11 N))))),(100000,7,R 4 2340 (X 89000 (R 3 11 N) (R 3 11 N))),(50000,7,R 5 15140 (X 39000 (R 2 2 N) (X 2900 (R 2 2 N) (R 2 1 N)))),(50000,8,R 3 438 (X 10000 (R 5 1260 N) (X 32000 (R 5 1260 N) (X 7800 (R 5 1251 N) (R 5 1251 N))))),(50000,7,R 7 46884 N),(50000,8,R 4 2485 (X 29000 (R 4 156 N) (X 5500 (R 4 157 N) (X 15100 (R 4 157 N) (R 4 155 N))))),(40000,8,R 5 22893 (X 34000 (R 3 19 N) (X 5900 (R 3 19 N) (R 3 19 N)))),(30000,8,R 4 2485 (X 15800 (R 4 92 N) (X 4000 (R 4 156 N) (X 340 (R 4 157 N) (X 9760 (R 4 156 N) (R 4 153 N)))))),(6000,8,R 8 645557 N),(4000,9,R 9 5131255 N),(10000,8,R 4 2421 (X 7800 (R 4 92 N) (X 1100 (R 4 157 N) (R 4 92 N))))] 100 9590000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert10_T3a_1 : PLift (items tier_T3a 10 [(7000,8,R 4 2485 (X 4900 (R 4 157 N) (X 1000 (R 4 157 N) (X 230 (R 4 157 N) (R 4 92 N))))),(600,8,R 8 641453 N),(400,9,R 9 5164534 N),(1000,8,R 5 22957 (X 790 (R 3 11 N) (X 100 (R 3 11 N) (R 3 11 N)))),(700,8,R 4 2485 (X 490 (R 4 92 N) (X 100 (R 4 156 N) (X 26 (R 4 157 N) (R 4 92 N))))),(60,8,R 8 645549 N),(40,9,R 9 5164023 N),(100,8,R 5 22957 (X 79 (R 3 11 N) (X 10 (R 3 19 N) (R 3 11 N)))),(60,9,R 9 5164543 N),(10,8,R 8 645556 N),(6,8,R 8 645557 N),(1,7,R 7 47405 (F [(0,[132,1089,103745]),(6,[131,833,181569])])),(1,8,R 8 379180 (F [(0,[131,42305]),(6,[132,193,189633])])),(1,8,R 8 383413 (F [(0,[133,193,449,71873]),(6,[131])])),(1,9,R 9 5163438 (F [(0,[131,1217]),(6,[136,10049])])),(8,8,R 8 645565 N),(1,8,R 8 383341 (F [(0,[132]),(3,[130,10689]),(6,[131,449])])),(1,8,R 8 379244 (F [(0,[131,1985,4673,28737,75585]),(3,[130]),(4,[131,194,449,1089,6209]),(5,[135,3009]),(6,[132,193,833]),(7,[132,195])])),(4,9,R 9 5164462 N),(1,8,R 8 379180 (F [(0,[133,705,834]),(6,[131,3009])])),(1,8,R 8 383277 (F [(0,[131,1857]),(3,[130,705]),(6,[135,193,449])])),(1,8,R 8 379181 (F [(0,[132,193,11073,13505]),(1,[130]),(3,[130,195,2625]),(4,[133,450]),(6,[131]),(7,[131,1089]),(14,[133,5057,14273]),(16,[134,2753])])),(1,9,R 9 3033957 (F [(0,[131,3905,200769]),(1,[130,194]),(3,[130,449,1089,1217,10049]),(4,[131]),(5,[134,194,833]),(6,[132]),(7,[132,705,1473,27713]),(14,[131,193,833]),(16,[131,833,6593])])),(1,6,R 6 0 (F [(0,[138,1217,38465,52545]),(1,[130,449]),(2,[129,193]),(3,[130]),(4,[132,194,14913,22977,51009]),(5,[131,1473,14529]),(6,[131,193]),(7,[131,194,449,3393]),(8,[130,1473,3777]),(9,[133,449,2369]),(10,[129,833,2753]),(11,[130,194,4289,5057,5313,38849]),(12,[129]),(13,[132,14657]),(14,[132,449,17985]),(15,[131]),(16,[132,193,1857]),(17,[129,449]),(18,[131,2369,58817]),(19,[130,193,1217,87105])])),(1,6,R 6 0 (F [(0,[131,194,449,3777,7233,182849]),(1,[130,15297,147777]),(2,[129]),(3,[130,193]),(4,[131,1985]),(5,[132,1217]),(6,[133,2625]),(7,[133,833]),(8,[130,198,14529]),(9,[131,195,1090,1857]),(10,[129,2369]),(11,[130,54593,65985,174657]),(12,[129,1857]),(13,[131,6849,59969]),(14,[131,2369,36417]),(15,[132,449]),(16,[131,705,1474]),(17,[129,193]),(18,[132,6209]),(19,[130,705,5697,6209,8129,12737])])),(70000,7,R 4 2861 (X 68000 (R 3 19 N) (R 3 11 N))),(20000,8,R 4 2485 (X 19000 (R 4 157 N) (R 4 157 N))),(10000,10,R 3 438 (X 9900 (R 7 80174 N) (R 7 80687 N))),(50000,8,R 5 22884 (X 37000 (R 3 11 N) (X 2900 (R 3 19 N) (X 400 (R 3 19 N) (R 3 11 N))))),(10000,9,R 9 5131255 N),(10000,8,R 5 18797 (X 9900 (R 3 11 N) (R 3 11 N))),(9000,10,R 3 438 (X 7600 (R 7 80695 N) (X 410 (R 7 80695 N) (R 7 80684 N)))),(800,9,R 9 5164030 N),(100,8,R 5 18797 (X 99 (R 3 11 N) (R 3 11 N))),(80,9,R 9 5164022 N),(10,8,R 8 379245 N),(8,9,R 9 5164022 N),(1,9,R 9 3066725 (F [(0,[136,705,1857]),(1,[130]),(2,[129,193,449,707,8769,81729]),(3,[130]),(4,[132,194,1217,5313]),(5,[131,705]),(6,[131,193,2753]),(7,[131,196])])),(1,8,R 8 383341 (F [(0,[131,194]),(1,[130,833]),(2,[129,1217,8129]),(3,[130,193,705,2369,38337,213953]),(4,[131]),(5,[132,3009]),(6,[133]),(7,[133,6593,8897]),(8,[130,194,449,4545]),(10,[129]),(12,[129,449,15297]),(17,[129,193])])),(9000,8,R 3 374 (X 7900 (R 5 739 N) (X 1000 (R 5 740 N) (R 5 1260 N)))),(900,8,R 3 438 (X 890 (R 5 748 N) (R 5 1252 N))),(90,9,R 9 5163950 N),(9,9,R 9 5163950 N),(1,8,R 8 645493 (F [(0,[131]),(1,[130,193,449]),(2,[129,8769]),(3,[130,17217]),(4,[131]),(5,[132,193,1217,1985,2753]),(7,[133,449]),(12,[129,193,705,2369,8129])])),(3000,7,R 6 79132 (X 2600 (R 1 0 N) (R 1 0 N))),(3000,9,R 9 5131255 N),(1000,8,R 5 22829 (X 990 (R 3 11 N) (R 3 11 N))),(800,9,R 9 5164535 N),(100,8,R 8 383413 N),(80,9,R 9 5164022 N),(10,8,R 8 379253 N),(8,9,R 9 5164022 N),(1,9,R 9 5163877 (F [(0,[135,28737]),(1,[130]),(2,[129,193]),(3,[130,1473,6849]),(4,[132,195,449,1473,11457,50369]),(5,[131,1217]),(6,[131,193]),(7,[131,194])])),(1,8,R 8 383341 (F [(0,[131,195,8769,29889,45377]),(1,[130,1985]),(2,[129]),(3,[130,193,449]),(4,[131,2369]),(5,[132]),(6,[133,1089,16833]),(7,[133]),(8,[130,194,833,202433]),(10,[129,1857,13505]),(12,[129,833]),(17,[129,193])])),(900,8,R 4 2485 (X 880 (R 4 157 N) (R 4 156 N))),(90,9,R 9 5164462 N),(9,9,R 9 3066806 N),(1,8,R 8 645549 (F [(0,[131,3393]),(1,[130,193,93377]),(2,[129,1217,18753]),(3,[130,1089,91073]),(4,[131,449,3777]),(5,[132,193]),(7,[133,237377])])),(600,9,R 9 5164527 N),(100,8,R 8 645485 N),(80,9,R 9 5164527 N),(10,8,R 8 379253 N),(8,9,R 9 5164534 N),(1,9,R 9 5130605 (F [(0,[134,705,73793]),(1,[130,833]),(2,[129,193,705,4545]),(3,[130,449,1089,1985]),(4,[132,194]),(5,[131,705]),(6,[131,193]),(7,[131,194,1473,12225])])),(1,8,R 8 383277 (F [(0,[131,194,56385]),(1,[130,449]),(2,[129,6977]),(3,[130,193,705]),(4,[131,95297]),(5,[132,1473,18753]),(6,[133,833]),(7,[133,449,5697,24257,83009]),(8,[130,195,1473,7233]),(10,[129,2369,6849]),(12,[129]),(17,[129,193,449,1217,59457])])),(90,8,R 3 438 (X 89 (R 5 1252 N) (R 5 1260 N))),(9,9,R 9 5163958 N),(1,8,R 8 645429 (F [(0,[131]),(1,[130,193]),(2,[129,449]),(3,[130,4290]),(4,[131,127169]),(5,[132,193]),(7,[134,1089])])),(60,9,R 9 5164030 N),(10,8,R 8 645485 N),(8,9,R 9 5131255 N),(1,9,R 9 3066733 (F [(0,[133,6977]),(1,[130,58049]),(2,[129,193,2625,16449]),(3,[130,5313,50369]),(4,[132,194]),(5,[131,449]),(6,[131,193,449]),(7,[131,195,833])])),(1,8,R 8 383285 (F [(0,[131,194,1857]),(1,[130]),(2,[129]),(3,[130,193,2369]),(4,[131,449]),(5,[132,3905,10433,14657,17217]),(6,[136,3009]),(7,[134]),(8,[130,194,35009]),(10,[129,449,52545]),(12,[129,1474])])),(9,9,R 9 5164030 N),(1,9,R 9 5131109 (F [(0,[131,449,182849]),(1,[130,193,9665]),(2,[129]),(3,[130,4545,214977]),(4,[131]),(5,[135,193,833]),(6,[132,1473]),(7,[132,12225,102465,128193]),(9,[131])])),(6,9,R 9 5164542 N),(1,9,R 9 5163885 (F [(0,[132,449,705]),(1,[130,3777]),(2,[129,193,705,1473,16833]),(3,[130,16449]),(4,[133,196]),(5,[131,705,8769,32577,102209]),(6,[131,193,1217,14913]),(7,[131,194,3905])])),(1,8,R 8 645493 (F [(0,[131,195]),(1,[130]),(2,[129,449,7233,36033]),(3,[130,193,705]),(4,[131,833,2369]),(5,[134,1089]),(6,[132,2625,10049]),(7,[132,11457,13505]),(8,[130,194,22977]),(10,[129,4545,89537]),(12,[129])])),(1,6,R 6 0 (F [(0,[137,1089,1473]),(1,[130,193]),(2,[129]),(3,[130,833]),(4,[132,46913]),(5,[131,193,82497]),(6,[131]),(7,[131]),(8,[130,449,9537,10433]),(9,[133,8129,58305,169409]),(10,[129,193,3905,23489]),(11,[130]),(12,[129,193,449,705]),(13,[132,194,449,1857]),(14,[132,193,3009,5313,12737,16833]),(15,[131,194,27585]),(16,[132,449,25409]),(17,[129,147009]),(18,[131,194,22209]),(19,[130,2625,6977])])),(1,6,R 6 0 (F [(0,[131,833,15297]),(1,[130,1089]),(2,[129,193]),(3,[130,1473,9537]),(4,[131,193,1473,3905]),(5,[132,449,6849]),(6,[133,194,449]),(7,[133,193,705,1217,2369,2753,19649]),(8,[130,2753]),(9,[131]),(10,[129,3009]),(11,[130,193,162753]),(12,[129,24897]),(13,[131,833,3393]),(14,[131]),(15,[132,1857]),(16,[131,194,1985,72257,248897]),(17,[129,833]),(18,[132]),(19,[130,195,77889])])),(60000,8,R 4 2485 (X 54000 (R 4 156 N) (X 5900 (R 4 92 N) (R 4 156 N)))),(10000,9,R 9 5164534 N),(9000,8,R 3 438 (X 7900 (R 5 1252 N) (X 510 (R 5 1260 N) (X 580 (R 5 1251 N) (R 5 1260 N))))),(900,9,R 9 5164030 N),(90,9,R 9 5164534 N),(9,9,R 9 5164542 N),(1,8,R 8 645557 (F [(0,[131,449,705]),(1,[130,193]),(2,[129,705]),(3,[130]),(4,[131,833]),(5,[132,193,705,1089,2369,4545,26817]),(7,[133,1473,15297]),(9,[131,833,3905])])),(8000,9,R 9 5131254 N),(1000,9,R 9 3066871 N),(900,9,R 9 5164031 N),(90,9,R 9 5164023 N),(9,9,R 9 5164023 N),(1,9,R 9 5163877 (F [(0,[131,106817]),(1,[130,4673]),(2,[129,193,1985]),(3,[130,705]),(4,[131,193,449,6977,31169,70977]),(5,[132,5057,9665]),(7,[133,193,1089]),(9,[131,1857,1985,5697])])),(7000,10,R 4 3509 (X 6700 (R 6 10085 N) (R 6 10086 N)))] 9590000 9897000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert10_T3a_2 : PLift (items tier_T3a 10 [(900,9,R 9 5164470 N),(90,9,R 9 5163958 N),(9,9,R 9 5163958 N),(1,9,R 9 5131109 (F [(0,[131,1857]),(1,[130,193,5313]),(2,[129,1089,1473]),(3,[130]),(4,[131,1089,129089]),(5,[132,193,449]),(6,[133,449]),(7,[133,3009,43329]),(9,[131,1217,10049])])),(800,9,R 9 5163958 N),(100,9,R 9 3066871 N),(90,9,R 9 5164031 N),(9,9,R 9 5164031 N),(1,9,R 9 5163877 (F [(0,[131]),(1,[130]),(2,[129,193,17985,37953]),(3,[130,6593]),(4,[131,193,1857]),(5,[132]),(7,[133,193,705,833,3905]),(9,[131,4289])])),(700,10,R 4 3509 (X 680 (R 6 10021 N) (R 6 10021 N))),(90,9,R 9 5163958 N),(9,9,R 9 5163958 N),(1,9,R 9 5131173 (F [(0,[131,705,1217,2625]),(1,[130,193,5057,14913]),(2,[129,705]),(3,[130,833,38337]),(4,[131,449]),(5,[132,193,706]),(7,[133,154689])])),(80,9,R 9 5163958 N),(10,9,R 9 5164023 N),(8,9,R 9 3066798 N),(1,9,R 9 3066724 (F [(0,[133,705]),(2,[129,705]),(3,[130,449,8385,26177]),(4,[132,1857,22209]),(5,[131,193,705,10433]),(7,[131,260673]),(9,[134])])),(1,9,R 9 3033965 (F [(0,[131,2753,81857]),(1,[130,449,82113]),(2,[129,193,1857,3393]),(3,[130,705]),(4,[131,193,3009]),(5,[132]),(7,[134,193,449,2369]),(9,[131,449,1217,2625])])),(70,9,R 9 5164031 N),(9,9,R 9 5131262 N),(1,9,R 9 3033957 (F [(0,[131,1473]),(1,[130,193,12225]),(2,[129,4545]),(3,[130,1089]),(4,[131,13505]),(5,[132,193,2369]),(6,[138,12353]),(7,[134,33473]),(9,[131,12609,38337]),(12,[129,193,449]),(13,[131,194,449,215745])])),(8,9,R 9 5163958 N),(1,9,R 9 5163877 (F [(0,[132,87489]),(1,[130,193]),(2,[129,1089]),(3,[130,1217]),(4,[133,449,1089]),(5,[131,193]),(7,[131,26177]),(9,[132,189249]),(13,[133,194,2369,14657,259649])])),(1,6,R 6 0 (F [(0,[131,1217]),(1,[130,833,1985]),(2,[129,193,3905]),(3,[130,450]),(4,[131,193]),(5,[135,2625,17345]),(6,[132,196]),(7,[132,193,705,190145]),(8,[130,4545]),(9,[131,21569,59969,250817]),(10,[129]),(11,[130,193,833]),(12,[129]),(13,[131,18113,70977,252353]),(14,[131,1089]),(15,[134,51009]),(16,[131,195,3393,58817,60225]),(17,[129,1857]),(18,[133,1089,74945]),(19,[130,194,450,1217,5057,239297])])),(6,9,R 9 5163949 N),(1,8,R 8 383340 (F [(0,[132,194,5313,8385]),(1,[130,1473,11585]),(2,[129,3009]),(3,[130,193,449,1089,3393]),(4,[133,4545,7233]),(5,[131,152897]),(6,[131,2625,3393,13505,172737]),(7,[131,1217,11073]),(9,[132,195,10433]),(12,[129]),(13,[133])])),(1,9,R 9 5163877 (F [(0,[131,705]),(1,[130,193,449,152385]),(2,[129,705,36417]),(3,[130,4289,188097]),(4,[131]),(5,[134,193,705]),(6,[132,21569]),(7,[132,449]),(9,[131,449,27713,35649,46913]),(11,[130]),(12,[129,193,833]),(13,[131,195])])),(1,6,R 6 0 (F [(0,[136,449]),(1,[130,8129]),(2,[129,193]),(3,[130,705]),(4,[132,193,3393,23873]),(5,[131,833,1857]),(6,[131,194]),(7,[131,193,5313]),(8,[130,33473]),(9,[133,1089,81729]),(10,[129]),(11,[130,193]),(12,[129,14913,100545]),(13,[132,705]),(14,[132,833]),(15,[131,449]),(16,[132,194,833,6465]),(17,[129]),(18,[131]),(19,[130,194,3009])])),(1,6,R 6 0 (F [(0,[131,193]),(1,[130]),(2,[129,449,4289,120129]),(3,[130,193,24257]),(4,[131,65345]),(5,[132,54593]),(6,[133,1089,104769]),(7,[133]),(8,[130,193,17985,37953]),(9,[131,193]),(10,[129,833,5313,21569]),(11,[130,450,41793]),(12,[129,705,1985]),(13,[131]),(14,[131]),(15,[132,20033]),(16,[131,6977]),(17,[129,193,11457]),(18,[132,450,146753]),(19,[130,4289,8385,26817,43073])])),(30000,7,R 5 15140 (X 19800 (R 2 1 N) (X 1680 (R 2 2 N) (R 2 1 N)))),(20000,8,R 4 2485 (X 9800 (R 4 157 N) (X 580 (R 4 157 N) (R 4 157 N)))),(7000,8,R 5 22957 (X 5800 (R 3 11 N) (X 210 (R 3 19 N) (R 3 11 N)))),(1000,9,R 9 5164023 N),(1000,8,R 6 121197 (X 990 (R 2 1 N) (R 2 1 N))),(900,10,R 3 438 (X 780 (R 7 80687 N) (X 28 (R 7 80687 N) (R 7 80677 N)))),(60,8,R 5 22957 (X 59 (R 3 19 N) (R 3 19 N))),(20,9,R 9 5164527 N),(10,8,R 1 5 (R 7 80679 N)),(7,9,R 9 5164023 N),(1,9,R 9 5164396 (F [(0,[131,9537,38465]),(1,[130,194,833,5057]),(3,[130]),(6,[132,99393])])),(1,8,R 8 645493 (F [(0,[137]),(1,[130,4545,123713]),(2,[129,193,1089]),(3,[130,10049]),(4,[132,195,1090]),(6,[131,193,449,834]),(8,[130,705,3009,49217])])),(1,9,R 9 3066724 (F [(0,[131,195,70977]),(1,[130]),(2,[129,833,165057]),(3,[130,193,4673]),(4,[131,450,705,7233]),(5,[132,1857]),(6,[133]),(7,[133,3905,5697]),(8,[130,194,1985]),(14,[131,1089,1217,5057,6209,32193]),(16,[131])])),(10000,10,R 3 438 (X 9800 (R 7 47919 N) (R 7 80695 N))),(6000,9,R 9 5131255 N),(1000,8,R 8 641388 N),(800,9,R 9 5131262 N),(100,8,R 8 379245 N),(80,9,R 9 5131254 N),(10,8,R 8 379245 N),(8,9,R 9 5164022 N),(1,9,R 9 3066725 (F [(0,[135,705,2369]),(1,[130,449,3393]),(2,[129,193,705,1217,95169]),(3,[130,7233]),(4,[132,194,6209,51777,56513]),(5,[131,705,833]),(6,[131,193]),(7,[131,194,452])])),(1,8,R 8 641388 (F [(0,[131,194,449]),(1,[130,3777]),(2,[129]),(3,[130,193,705,16065]),(4,[131]),(5,[132]),(6,[133,17985]),(7,[133,35649]),(8,[130,195,1217,3009,19649,21569]),(10,[129,833,26817]),(12,[129,1473]),(17,[129,193,1857])])),(800,8,R 8 645484 N),(200,10,R 10 41316351 N),(600,9,R 9 5131254 N),(100,8,R 8 641324 N),(80,9,R 9 5164014 N),(10,8,R 8 379245 N),(8,9,R 9 5164014 N),(1,9,R 9 3066724 (F [(0,[134,449,8769]),(1,[130]),(2,[129,193,833]),(3,[130]),(4,[132,194,12225,31425,47297]),(5,[131]),(6,[131,193,120129]),(7,[131,195])])),(1,8,R 8 379245 (F [(0,[131,194,5697]),(1,[130,2625,2754]),(2,[129,449]),(3,[130,193,2369]),(4,[131,705,3009,11585]),(5,[132,11457]),(6,[133]),(7,[133,3777,67137]),(8,[130,194]),(10,[129,5697,6209,8769]),(12,[129,5057,185409])])),(40,7,R 7 79059 N),(60,10,R 10 24535038 N),(60,9,R 9 5131190 N),(10,8,R 8 641324 N),(8,9,R 9 5164014 N),(1,9,R 9 3066724 (F [(0,[133,705,9665]),(1,[130,833,1089]),(2,[129,193,705]),(3,[130,449,1217]),(4,[132,197]),(5,[131,705,11457]),(6,[131,193]),(7,[131,194,120129])])),(1,8,R 8 379245 (F [(0,[131,195,1217,44865,222017]),(1,[130,449,16834]),(2,[129]),(3,[130,193,705]),(4,[131]),(5,[132,165953]),(6,[139,833]),(7,[134,449]),(8,[130,194,4673]),(10,[129]),(12,[129,1985])])),(10,10,R 10 24539070 N),(6,9,R 9 5131190 N),(1,9,R 9 5163885 (F [(0,[132,1473,2369,26945,111425]),(1,[130]),(2,[129,193,4545,41409]),(3,[130,833,3905]),(4,[133,194,1857]),(6,[131,193]),(7,[131,194])])),(1,8,R 8 641389 (F [(0,[131,194,833]),(1,[130]),(2,[129,1857,4289,25409]),(3,[130,193,1217,1473,24513]),(4,[131,705,1473,1985]),(5,[134,449]),(6,[132,450]),(7,[132,1089,2753]),(8,[130,195,2753,14529]),(10,[129,1089,1217,197313]),(12,[129])])),(1,6,R 6 0 (F [(0,[136,1217,60993,137793]),(1,[130,193,705,8769,11585,195137]),(2,[129,38849,177089,190145]),(3,[130,1089,3009,22209]),(4,[132,449,56769]),(5,[131,193,1985]),(6,[131,705,4673,6593]),(7,[131,33473,53697,181953]),(8,[130]),(9,[133,706]),(10,[129,193,449,705,3777,6977,214977]),(11,[130]),(12,[129,193,25665]),(13,[132,195,27713]),(14,[132,193]),(15,[131,194,3905]),(16,[132,17217]),(17,[129,3393]),(18,[131,196,1858]),(19,[130,1217,14913])])),(1,6,R 6 0 (F [(0,[131]),(1,[130,6849]),(2,[129,193]),(3,[130,449]),(4,[131,193,91073]),(5,[132,1217,6977]),(6,[133,194,47553]),(7,[133,193]),(8,[130,833,1857]),(9,[131,2754,28353,97473]),(10,[129,4673]),(11,[130,193,705,2369,16449]),(12,[129,833,3777]),(13,[131]),(14,[131,18753]),(15,[132,4545,10433]),(16,[131,194,7233,20033,250817]),(17,[129,706]),(18,[132,16833]),(19,[130,194,449,152385])])),(7000,8,R 4 2421 (X 6800 (R 4 92 N) (R 4 93 N))),(600,7,R 7 80676 N),(400,10,R 10 24535038 N),(900,9,R 9 5164030 N),(90,9,R 9 5164022 N),(9,9,R 9 5164022 N),(1,8,R 8 641388 (F [(0,[131,29249]),(1,[130]),(2,[129,193,1217]),(3,[130,705]),(4,[131,193,8769]),(5,[132,449,1857,3393]),(7,[133,193,4673]),(9,[131]),(17,[129,30657])])),(700,8,R 4 2421 (X 680 (R 4 156 N) (R 4 156 N))),(90,8,R 4 2421 (X 89 (R 4 156 N) (R 4 157 N))),(9,9,R 9 5163950 N),(1,8,R 8 645485 (F [(0,[131,833,3393,8769]),(1,[130,193,705,3777]),(2,[129,1090,1858]),(3,[130,449,5313,33473]),(4,[131,1089,2625,8897]),(5,[132,193,103617]),(7,[133,4545])])),(90,9,R 9 5164030 N),(9,9,R 9 3066870 N),(1,9,R 9 5163876 (F [(0,[131,449,8897]),(1,[130]),(2,[129,193,833,36417]),(3,[130]),(4,[131,193,88385]),(5,[132]),(7,[134,193]),(9,[131])])),(70,8,R 4 2485 (X 69 (R 4 157 N) (R 4 156 N))),(9,9,R 9 5131246 N)] 9897000 9989979 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert10_T3a_3 : PLift (items tier_T3a 10 [(1,8,R 8 641397 (F [(0,[131,11457]),(1,[130,193,170177]),(2,[129]),(3,[130,1473,2753]),(4,[131,833,1473,1985,12737,43329]),(5,[132,193,449,6593]),(7,[134,2625,17217])])),(9,9,R 9 5164030 N),(1,9,R 9 5163877 (F [(0,[131,3777,4289]),(1,[130,449]),(2,[129,193]),(3,[130,705,19649,20289,149313]),(4,[131,193]),(5,[137,1089,9537]),(7,[132,193,449]),(9,[131,449])])),(7,9,R 9 5164014 N),(1,9,R 9 5163885 (F [(0,[131,449,36929]),(1,[130,193,705]),(2,[129]),(3,[130]),(4,[131]),(5,[134,193,833]),(6,[132,705,1089]),(7,[132,145089])])),(1,6,R 6 0 (F [(0,[135,69825]),(1,[130,1857]),(2,[129,193,449,15425]),(3,[130]),(4,[132,193,3009]),(5,[131]),(6,[131,194]),(7,[131,193]),(8,[130,1089,48449]),(9,[133]),(10,[129,833,17217,53057,110273]),(11,[130,193,449,705]),(12,[129,29249,62913]),(13,[132,4545,10433]),(14,[132]),(15,[131]),(16,[132,194,1985,2625]),(17,[129,705,1089]),(18,[131,449,197697]),(19,[130,196])])),(1,6,R 6 0 (F [(0,[131,193,705,2625,35649,106049]),(1,[130,8769]),(2,[129,705,1473,3393]),(3,[130,193]),(4,[131,28097,38465]),(5,[132,705,3777,14913]),(6,[133,4673]),(7,[133,833,1217]),(8,[130,193,449,12737,16065,152385]),(9,[131,193,6465,51009]),(10,[129,1985]),(11,[130,6849,42177]),(12,[129,449]),(13,[131,449,1473,2753,3905,189249]),(14,[131,1857]),(15,[132]),(16,[131,449]),(17,[129,193,145985]),(18,[132,1985,5057,6977,149697]),(19,[130,2753])])),(5000,8,R 4 2485 (X 3800 (R 4 92 N) (X 270 (R 4 157 N) (R 4 92 N)))),(900,10,R 3 438 (X 780 (R 7 80167 N) (X 24 (R 7 80695 N) (R 7 80669 N)))),(40,7,R 7 80164 N),(40,9,R 9 5164031 N),(10,8,R 1 5 (R 7 47911 N)),(7,9,R 9 5164030 N),(1,8,R 8 645484 (F [(0,[131,3009,5697]),(1,[130,195,2369]),(2,[129,449]),(3,[130,1985,12225]),(4,[131]),(6,[132,3905,47297]),(8,[130,3393])])),(1,8,R 8 645494 (F [(0,[136]),(1,[130,1473,3905,28737,253889]),(2,[129,193]),(3,[130]),(4,[132,194,833]),(6,[131,193,1089,36929]),(8,[130,449,6593]),(10,[129,6209,10433])])),(1,9,R 9 3066221 (F [(0,[131,194,14273]),(1,[130]),(2,[129,2625,6977]),(3,[130,193,833,2753]),(4,[131,6465,41409]),(5,[132,449,7233]),(6,[133,449,10433]),(7,[133]),(8,[130,194,1089,149313]),(14,[131]),(16,[131,705,178625])])),(1000,10,R 10 24534974 N),(600,9,R 9 5164470 N),(100,8,R 8 641324 N),(80,9,R 9 5164014 N),(10,8,R 8 379245 N),(8,9,R 9 5164014 N),(1,9,R 9 5163365 (F [(0,[134,705,1473]),(1,[130,2625]),(2,[129,193,706]),(3,[130]),(4,[132,196,39489]),(5,[131,450,705]),(6,[131,193,449]),(7,[131,194])])),(1,8,R 8 383341 (F [(0,[131,195]),(1,[130,1857,9665]),(2,[129,140993]),(3,[130,193,705,1473,83009,162497]),(4,[131,449,1473,2369,12353,69569]),(5,[132]),(6,[133]),(7,[133,833,2753,29249,78273]),(8,[130,194,2753,3393,14913,33473]),(10,[129,449,17217]),(12,[129,7233,236865])])),(100,10,R 10 24535039 N),(60,9,R 9 5163958 N),(10,8,R 8 641324 N),(8,9,R 9 5164014 N),(1,9,R 9 3066213 (F [(0,[133,2369,82497]),(1,[130]),(2,[129,193,449,63425]),(3,[130,8129]),(4,[132,194,22337]),(5,[131,1985,48065]),(6,[131,193]),(7,[131,194,4673])])),(1,8,R 8 383277 (F [(0,[131,194]),(1,[130,3393]),(2,[129,8385]),(3,[130,193,9665]),(4,[131]),(5,[132,833,1089,2625]),(6,[135,224705]),(7,[134,1217,31937]),(8,[130,195,450,1857]),(10,[129,36417]),(12,[129,449])])),(9,9,R 9 5163950 N),(1,8,R 8 645485 (F [(0,[131,834]),(1,[130,193,9537]),(2,[129,52673,145217,171329]),(3,[130,450]),(4,[131]),(5,[139,193,1857]),(7,[132,1474])])),(6,9,R 9 5163958 N),(1,9,R 9 3066733 (F [(0,[132,705,252353]),(1,[130,833,5057,6593]),(2,[129,193,705,6209,29633,215873]),(3,[130,449]),(4,[133,194]),(6,[131,193,1473,4546,229953]),(7,[131,195,6849])])),(1,8,R 8 645421 (F [(0,[131,194,1089]),(1,[130,449,64833]),(2,[129,11585,41153]),(3,[130,193,705,14529]),(4,[131]),(5,[134,32577]),(6,[132,833,1857,19649]),(7,[132,449,6209,6977]),(8,[130,194]),(10,[129,1985]),(12,[129,25409])])),(1,6,R 6 0 (F [(0,[135,449,1985,37953,38849]),(1,[130,193,1089]),(2,[129,833]),(3,[130,24513,47297]),(4,[132,14529,84417,133569]),(5,[131,193,4289,6465]),(6,[131,24257]),(7,[131,1218,23489]),(8,[130]),(9,[133]),(10,[129,193]),(11,[130]),(12,[129,193,705]),(13,[132,194]),(14,[132,193,3905,5057]),(15,[131,195,449,5697]),(16,[132]),(17,[129]),(18,[131,194,1473,149825,165057]),(19,[130])])),(1,6,R 6 0 (F [(0,[131,130497]),(1,[130,1473,20033]),(2,[129,193,449,5057,66113,186689]),(3,[130,3009,7233]),(4,[131,193,2625,10049]),(5,[132,59969]),(6,[133,197,29633,177729]),(7,[133,193,705,1985]),(8,[130,3905,12609]),(9,[131]),(10,[129]),(11,[130,193,450,46913]),(12,[129,2625,21185]),(13,[131,187329]),(14,[131,1217]),(15,[132,2369,6465]),(16,[131,195,2369,4673]),(17,[129,6465,122433]),(18,[132,451,55233,135105]),(19,[130,194,833,1985,12737,221633])])),(400,7,R 7 46875 N),(400,10,R 10 24535039 N),(90,9,R 9 3066870 N),(9,9,R 9 5163510 N),(1,9,R 9 5163876 (F [(0,[131,833,221633]),(1,[130,1089,12353]),(2,[129,193]),(3,[130,449,705,228545]),(4,[131,193,4545]),(5,[132,52545]),(7,[136,193]),(9,[131,6593,62145])])),(70,8,R 5 22893 (X 69 (R 3 11 N) (R 3 19 N))),(9,9,R 9 5163950 N),(1,8,R 8 645492 (F [(0,[131,1217,113729]),(1,[130,193,6209]),(2,[129,449,1089]),(3,[130]),(4,[131,1089,108353]),(5,[132,193,1473,2753,22209,38849]),(7,[135])])),(9,9,R 9 5164022 N),(1,9,R 9 5131109 (F [(0,[131]),(1,[130,3009,29249]),(2,[129,193,170945]),(3,[130,833,203585]),(4,[131,193,449]),(5,[134]),(7,[132,193,705]),(9,[131,1089])])),(7,9,R 9 5163950 N),(1,8,R 8 645485 (F [(0,[131,705,13505,22337,98753]),(1,[130,193,833,11457]),(2,[129,705,10433]),(3,[130,449,1217,5697,14273,60609]),(4,[131,43073]),(5,[135,193,705]),(6,[132,2753]),(7,[132])])),(1,6,R 6 0 (F [(0,[134,1217,3905,10433,52929]),(1,[130,450,52673]),(2,[129,193]),(3,[130,705,104769]),(4,[132,193,206657]),(5,[131,141249]),(6,[131,195,833]),(7,[131,193,449]),(8,[130,4289]),(9,[133,449]),(10,[129,1857,8129]),(11,[130,193,1985,6465]),(12,[129,1473,8769,78657,82625]),(13,[132,705]),(14,[132,449,12737]),(15,[131,2369,50369]),(16,[132,199,2369]),(17,[129,450]),(18,[131,833,2625]),(19,[130,194,1089,1217,19649,179265])])),(1,6,R 6 0 (F [(0,[131,193,450,152385,228545]),(1,[130]),(2,[129,833]),(3,[130,193]),(4,[131,6977]),(5,[132,1089,1217]),(6,[133]),(7,[133,2625]),(8,[130,193]),(9,[131,193,26177]),(10,[129,6466,16449,122049]),(11,[130]),(12,[129,705,6209]),(13,[131,5697,12609]),(14,[131,1473]),(15,[132,449]),(16,[131]),(17,[129,193,1473]),(18,[132,3777]),(19,[130,6465,67265])])),(500,8,R 3 365 (X 380 (R 5 739 N) (X 40 (R 5 1260 N) (R 5 739 N)))),(80,9,R 9 5164030 N),(10,8,R 8 645485 N),(8,9,R 9 5164527 N),(1,8,R 8 645501 (F [(0,[135,18113]),(1,[130,1217]),(2,[129,193]),(3,[130]),(6,[131,193]),(8,[130,705])])),(1,9,R 9 5163885 (F [(0,[131,194,28737]),(1,[130]),(2,[129]),(3,[130,193,449,1090,11073,152385]),(4,[131,705,833,3777]),(5,[132,3393,137793]),(6,[133,2753,69825]),(7,[133,1473,1857,27585,69569]),(8,[130,195,16833])])),(100,9,R 9 3066879 N),(60,9,R 9 5164470 N),(10,8,R 8 645420 N),(8,9,R 9 5164526 N),(1,9,R 9 3066213 (F [(0,[133,705,36417]),(1,[130,1985,56769]),(2,[129,193,705,1089]),(3,[130,122433]),(4,[132,194,1089,6593]),(5,[131,705,1217,6209]),(6,[131,193,833]),(7,[131,195,2625])])),(1,8,R 8 379245 (F [(0,[131,194,87489]),(1,[130]),(2,[129,833,49473]),(3,[130,193,705,1985,2369]),(4,[131]),(5,[132,449,12609]),(6,[134,449,3905,17729,84545]),(7,[135]),(8,[130,194]),(10,[129]),(12,[129,47297])])),(9,9,R 9 5163950 N),(1,8,R 8 645485 (F [(0,[131,705,1857]),(1,[130,193,449]),(2,[129,705]),(3,[130]),(4,[131,24513]),(5,[134,193,705]),(7,[132,449,18753])])),(6,9,R 9 5163958 N),(1,9,R 9 5163885 (F [(0,[132,833,1217,1986,168513]),(1,[130,449]),(2,[129,193]),(3,[130]),(4,[133,195]),(6,[131,193,8897,11585]),(7,[131,194,449,8385,19905,31169])])),(1,8,R 8 645421 (F [(0,[131,198,449,25409,39489]),(1,[130]),(2,[129,1473]),(3,[130,193]),(4,[131,705,2369,3393]),(5,[135,1217,8897]),(6,[132,6977]),(7,[132,1985,20289]),(8,[130,194]),(10,[129]),(12,[129,69953,114497,163649])])),(1,6,R 6 0 (F [(0,[134,2625]),(1,[130,193,705]),(2,[129,449,5313,74945]),(3,[130,5697,119745]),(4,[132,35009]),(5,[131,193,1089,12225]),(6,[131,705,4289,23873]),(7,[131]),(8,[130,833]),(9,[133,705,1473,51905,97473]),(10,[129,193,705]),(11,[130,449]),(12,[129,193,833,21569]),(13,[132,194,161985]),(14,[132,193]),(15,[131,194]),(16,[132,27713]),(17,[129,1986,4545,8129,36929]),(18,[131,194,449,176193]),(19,[130,1473,114113])])),(1,6,R 6 0 (F [(0,[131,1090,1473,11073,69569]),(1,[130]),(2,[129,193]),(3,[130,97985]),(4,[131,193,14273]),(5,[132,833]),(6,[133,194,5057,13505,133313]),(7,[133,193,2369]),(8,[130,449,2625]),(9,[131,206657]),(10,[129]),(11,[130,193,705,1217,3777]),(12,[129,449,1217,22337]),(13,[131,449,70977]),(14,[131,833]),(15,[132]),(16,[131,194,449,833,41025,152385]),(17,[129,705,2753,108609]),(18,[132,2753]),(19,[130,196])])),(80,10,R 10 41312254 N),(9,9,R 9 3066878 N),(1,9,R 9 5163365 (F [(0,[131,1985]),(1,[130,2625,166977]),(2,[129,193,449,1473]),(3,[130,705,14273,21185,197057]),(4,[131,193,4289]),(5,[133,213057]),(7,[132,193,1857,21569]),(9,[131,28097])])),(7,9,R 9 5163950 N),(1,8,R 8 645429 (F [(0,[131]),(1,[130,193,705]),(2,[129,1089,17217]),(3,[130]),(4,[131,1089]),(5,[133,193,99137]),(7,[132,8897,42177])])),(1,9,R 9 3066798 (F [(0,[133,3009,19905]),(1,[130]),(2,[129,193]),(3,[130]),(4,[132,193,833,9665]),(5,[131,449]),(6,[131,194,449]),(7,[131,193,1217,1473,10049])])),(1,6,R 6 0 (F [(0,[131,193,705]),(1,[130,58817]),(2,[129,705]),(3,[130,193,833,41025]),(4,[131,449,1985]),(5,[132,705,1473]),(6,[135]),(7,[134,181953]),(8,[130,193,1473]),(9,[131,193]),(10,[129,449,11457]),(11,[130]),(12,[129]),(13,[131]),(14,[131,1217,4545,15297,248129]),(15,[132,47297]),(16,[131,41153]),(17,[129,193]),(18,[132]),(19,[130,1089,1857,10049])])),(50,8,R 4 2485 (X 39 (R 4 92 N) (X 9 (R 4 157 N) (R 4 155 N)))),(8,9,R 9 5164030 N),(1,8,R 8 645493 (F [(0,[134,449]),(1,[130]),(2,[129,193,1473,2753,10689]),(3,[130,1857,114497]),(4,[132,195]),(6,[131,193]),(8,[130,1985,29889])])),(1,9,R 9 5131109 (F [(0,[131,196,38337]),(1,[130,833,1217]),(2,[129,449,77889]),(3,[130,193,5057,172353,250689]),(4,[131,4673,8769]),(5,[132,3009]),(6,[133,1089,6849,9537,73793]),(7,[133,6977]),(8,[130,194,3777]),(16,[131,705,110145])])),(10,9,R 9 3066879 N),(6,9,R 9 5163502 N),(1,9,R 9 5163438 (F [(0,[132,705,2369,10433]),(1,[130,3009,4289]),(2,[129,193,706,2625]),(6,[131,193,1089,1985])])),(1,8,R 8 641389 (F [(0,[131,194]),(1,[130,1473]),(2,[129]),(3,[130,193,449,705,833]),(4,[131,1857]),(5,[133]),(6,[132,11585]),(7,[132,3777,8129,15297,22337]),(8,[130,197,1089,38849,63809]),(10,[129]),(12,[129])])),(1,6,R 6 0 (F [(0,[133,833,36033]),(1,[130,193,450,1217,31425,116673]),(2,[129,1857]),(3,[130,28353]),(4,[132]),(5,[131,193,46913]),(6,[131,5313]),(7,[131,449,16449]),(8,[130,8385,141249]),(9,[134,449,3009]),(10,[129,193,101313]),(11,[130]),(12,[129,193,705]),(13,[132,199,834,1217,5697]),(14,[132,193,449]),(15,[131,194,21185]),(16,[132]),(17,[129,450,833]),(18,[131,195,8129]),(19,[130])])),(1,6,R 6 0 (F [(0,[131,450,182849]),(1,[130,16449,122049]),(2,[129,193]),(3,[130]),(4,[131,193,2753,5057,11073,45377]),(5,[132]),(6,[136,194]),(7,[134,193,705]),(8,[130]),(9,[131]),(10,[129,52929]),(11,[130,193,2369]),(12,[129,3905,8897,31425,76865]),(13,[131,1089,19649]),(14,[131]),(15,[132,449]),(16,[131,194]),(17,[129,3393,4673,8769]),(18,[132,1217,1857]),(19,[130,194,17985,37953,106689])])),(8,9,R 9 3067391 N),(1,6,R 6 0 (F [(0,[132,202433]),(1,[130]),(2,[129,193,11585,29249]),(3,[130,705,34625]),(4,[133,193]),(5,[131,2625,17345]),(6,[131,194,43713]),(7,[131,193,250305]),(8,[130,450,6209]),(9,[132]),(10,[129,20033,22977]),(11,[130,193,4289,7233]),(12,[129,449,19649]),(13,[133,449,705,24897]),(14,[133,1473]),(15,[131,3393,58305]),(16,[136,194,450,6465,56129]),(17,[129,1473]),(18,[131]),(19,[130,195,833,8897])]))] 9989979 9999989 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert10_T3a_4 : PLift (items tier_T3a 10 [(1,6,R 6 0 (F [(0,[131,193]),(1,[130,14913,17217]),(2,[129]),(3,[130,193]),(4,[131,833]),(5,[135,449,4545,12225,52673]),(6,[132,450]),(7,[132,1089,3009,3393]),(8,[130,193,1985]),(9,[131,193,833,46529]),(10,[129,1089,9665,31425,253889]),(11,[130,1217,19905]),(12,[129,705,1217]),(13,[131,3777]),(14,[131,9537,23489]),(15,[134,1089]),(16,[131]),(17,[129,193,5313,43073]),(18,[133,121665]),(19,[130,12737,16065])])),(4,8,R 8 645437 N),(1,9,R 9 5163877 (F [(0,[133,62145]),(1,[130]),(2,[129,193,449]),(4,[132,194]),(6,[131,193,174657])])),(1,9,R 9 3066725 (F [(0,[131,194]),(1,[130,1985,92865]),(2,[129]),(3,[130,193,151745]),(4,[131,705]),(5,[132]),(6,[135,2625,20289]),(7,[134]),(8,[130,194,449,3009]),(16,[131,449,1857,83265])])),(1,6,R 6 0 (F [(0,[132]),(1,[130,193,705,39617]),(2,[129]),(3,[130,1985,4545]),(4,[133]),(5,[131,193,449,95937]),(6,[131,449,705]),(7,[131,833]),(8,[130]),(9,[132,705,1857,4673]),(10,[129,193,705,6849]),(11,[130,43329]),(12,[129,193,1857]),(13,[133,194,1089]),(14,[133,193]),(15,[131,195,22977]),(16,[134,36033]),(17,[129]),(18,[131,194]),(19,[130,2625])])),(1,6,R 6 0 (F [(0,[131,208065]),(1,[130,1217]),(2,[129,193,18753]),(3,[130]),(4,[131,193,449]),(5,[134,11073]),(6,[132,195,1473]),(7,[132,193]),(8,[130]),(9,[131]),(10,[129,449]),(11,[130,193,705,1089]),(12,[129,16833]),(13,[131,1217,88385]),(14,[131,48065]),(15,[136,834,2369]),(16,[131,195,1089,2369,5697,52929]),(17,[129,705]),(18,[133,49473]),(19,[130,194,41793])])),(1,6,R 6 0 (F [(0,[141,193,705,4545,33345]),(1,[130,833]),(2,[129,705]),(3,[130,193,451,2753]),(4,[132]),(5,[131,705,3905]),(6,[131,1857,124865]),(7,[131]),(8,[130,193,8129]),(9,[133,193,6465,28737,147009]),(10,[129]),(11,[130,833,1473]),(12,[129,1089,3393,73793]),(13,[132]),(14,[132]),(15,[131,1473,5313,30657,87489]),(16,[132,3009]),(17,[129,193,3009,92865]),(18,[131,1217,68417]),(19,[130,450,79937])])),(1,6,R 6 0 (F [(0,[131]),(1,[]),(2,[]),(3,[130,707]),(4,[131,1089,1217,24257]),(5,[132,193,90177]),(6,[133,833,4289]),(7,[133,450]),(8,[130,10433,229185]),(9,[131,449]),(10,[129,193,3777]),(11,[130]),(12,[129,193]),(13,[131,193,705,2369]),(14,[131,194,450]),(15,[132,193,102465]),(16,[131]),(17,[129,449]),(18,[132,193,833,1473,41025,69569]),(19,[130])]))] 9999989 10000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T1_0 : PLift (items tier_T1 11 [(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,4,R 4 0 N),(9000000,4,R 4 0 N),(90000000,7,R 7 0 N),(300000000,10,R 10 16777216 N),(70000000,8,R 8 262208 N),(30000000,8,R 8 585 N),(70000000,8,R 8 565834 N),(30000000,9,R 9 5059794 N),(40000000,7,R 7 37513 N),(30000000,8,R 8 599186 N),(20000000,8,R 5 18724 (X 19000000 (R 3 9 N) (X 990000 (R 3 8 N) (R 3 10 N)))),(6000000,7,R 7 69713 N),(4000000,9,R 9 936236 N),(30000000,7,R 7 42130 N),(20000000,7,R 7 79067 N),(20000000,9,R 9 5125915 N),(7000000,7,R 7 74962 N),(3000000,9,R 9 5126428 N),(7000000,7,R 7 46291 N),(3000000,9,R 9 3037541 N),(7000000,8,R 8 641242 N),(3000000,10,R 3 438 (X 2900000 (R 7 47405 N) (R 7 47542 N))),(20000000,7,R 7 74962 N),(20000000,8,R 3 292 (R 5 1236 N)),(20000000,8,R 5 18732 (X 14800000 (R 3 19 N) (X 5100000 (R 3 11 N) (R 3 10 N)))),(5000000,7,R 7 79051 N),(5000000,10,R 7 1235821 (X 4900000 (R 3 19 N) (R 3 19 N))),(8000000,8,R 5 18595 (X 7900000 (R 3 19 N) (R 3 11 N))),(2000000,10,R 7 1268589 (X 1900000 (R 3 9 N) (X 99000 (R 3 16 N) (R 3 19 N)))),(4000000,7,R 7 46291 N),(4000000,9,R 9 5130605 N),(2000000,10,R 3 438 (X 1900000 (R 7 48045 N) (X 99000 (R 7 47964 N) (R 7 80830 N)))),(4000000,7,R 5 14556 (X 3900000 (R 2 2 N) (R 2 2 N))),(4000000,10,R 5 23925 (X 2900000 (R 5 1252 N) (X 300000 (R 5 1254 N) (R 5 1253 N)))),(400000,7,R 7 45779 N),(600000,10,R 3 438 (X 590000 (R 7 47461 N) (R 7 47551 N))),(700000,9,R 9 3037549 N),(200000,10,R 10 24342463 N),(90000,10,R 3 438 (X 89000 (R 7 80294 N) (R 7 47551 N))),(9000,10,R 10 41123774 N),(900,10,R 10 24346558 N),(90,10,R 10 41119679 N),(8,10,R 10 24337782 N),(1,9,R 9 936228 (F [(45,[323]),(47,[1473,2753]),(51,[321,10689]),(53,[193]),(57,[193,321,833,5057,34625]),(58,[1089]),(59,[10049,12353,23873])])),(1,8,R 8 379683 (F [(40,[193,5313]),(45,[322,1857,132417]),(46,[]),(47,[193]),(51,[193,321,449,94913]),(52,[16065]),(53,[11585]),(57,[321,1217,5697]),(58,[193,135233,241089,241217]),(59,[449,833,1089,3009,31425,161345])])),(30000000,8,R 5 18659 (X 22000000 (R 3 18 N) (R 3 11 N))),(20000000,8,R 3 301 (X 18000000 (R 5 733 N) (R 5 740 N))),(7000000,7,R 7 46364 N),(3000000,9,R 9 3033372 N),(6000000,7,R 7 46876 N),(4000000,10,R 6 220469 (X 3900000 (R 4 82 N) (R 4 92 N))),(6000000,8,R 8 379172 N),(3000000,10,R 5 23925 (X 2900000 (R 5 740 N) (R 5 750 N))),(900000,10,R 6 187765 (X 890000 (R 4 82 N) (R 4 93 N))),(30000,7,R 7 79057 N),(70000,10,R 10 24608767 N),(5000000,8,R 5 22755 (X 4900000 (R 3 19 N) (R 3 11 N))),(3000000,10,R 5 23925 (X 2900000 (R 5 741 N) (R 5 750 N))),(800000,9,R 9 3070309 N),(200000,10,R 10 24608767 N),(800000,10,R 10 24599925 N),(30000,7,R 7 46290 N),(70000,10,R 10 24604671 N),(30000,7,R 7 79058 N),(60000,10,R 10 24608767 N),(9000,10,R 10 24346623 N),(900,10,R 10 24608703 N),(80,9,R 9 3042222 N),(9,10,R 10 24595829 N),(1,9,R 9 5097764 (F [(41,[]),(45,[322,4289]),(47,[449,3009]),(51,[321,53697,193217]),(53,[193]),(57,[193,321]),(58,[1217]),(59,[705])])),(8,10,R 10 24337781 N),(1,9,R 9 3033380 (F [(40,[]),(41,[]),(45,[323,449,11457]),(47,[705]),(51,[321,1089,8897,127169]),(53,[193,450,5313]),(57,[193,321,36417]),(58,[2753]),(59,[15297])])),(1,8,R 8 645410 (F [(35,[449,3777,3905,4673]),(40,[193,705]),(41,[833,8769,10433,25409,54977]),(45,[322,1473,2369]),(46,[]),(47,[193,221249]),(51,[193,321,1217,36545,49473,50369]),(52,[450,1089,1857,4545,12609,18753]),(53,[705,9665,33473]),(57,[321,833]),(58,[193,1985]),(59,[])])),(3000000,7,R 7 46803 N),(4000000,10,R 5 23925 (X 3900000 (R 5 740 N) (R 5 741 N))),(900000,10,R 5 23925 (X 890000 (R 5 739 N) (R 5 742 N))),(30000,7,R 7 46283 N),(70000,10,R 10 24342463 N),(800000,10,R 5 23926 (X 790000 (R 5 739 N) (R 5 733 N))),(90000,10,R 5 23862 (X 89000 (R 5 731 N) (R 5 1254 N))),(4000,7,R 7 46291 N),(6000,12,R 12 1558183935 N),(80000,10,R 6 220532 (X 79000 (R 4 81 N) (R 4 92 N))),(8000,9,R 9 3037029 N),(2000,10,R 10 24346623 N),(8000,9,R 9 3042222 N),(1000,10,R 10 24346623 N)] 1000 998999000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T1_1 : PLift (items tier_T1 11 [(900,12,R 12 1558183935 N),(80,9,R 9 3042222 N),(9,9,R 9 3042230 N),(1,9,R 9 935716 (F [(45,[322,449,12353]),(47,[705,1857]),(51,[321]),(53,[193,449,27713,91329]),(57,[193,321]),(58,[]),(59,[])])),(8,9,R 9 3042222 N),(1,9,R 9 935716 (F [(45,[323,833,62145]),(47,[81729]),(51,[321,449]),(53,[193,1217,2369,8385,14657,101057]),(57,[193,321]),(58,[]),(59,[449,137025])])),(1,9,R 9 3033372 (F [(41,[449,705]),(45,[322]),(47,[193,833,1089,6209]),(51,[193,321]),(52,[]),(53,[]),(57,[321,1985]),(58,[193,449,119745]),(59,[26817,44865])])),(700000,10,R 6 216437 (X 690000 (R 4 146 N) (R 4 91 N))),(50000,7,R 7 47315 N),(50000,10,R 10 24346559 N),(80000,10,R 6 220469 (X 79000 (R 4 81 N) (R 4 92 N))),(10000,12,R 12 1558183935 N),(9000,12,R 12 1558183935 N),(900,12,R 12 1558183935 N),(80,9,R 9 3042222 N),(9,9,R 9 3042230 N),(1,9,R 9 3037549 (F [(53,[193,3009,5313]),(59,[705,1089])])),(8,9,R 9 3042222 N),(1,9,R 9 5097252 (F [(45,[323]),(47,[449,705,5057,91329]),(51,[321,2625]),(53,[193,833,12737,189249]),(57,[193,321]),(58,[84545]),(59,[1857,3777,6465])])),(1,9,R 9 3032860 (F [(41,[1473,3393,43713]),(45,[322]),(47,[193]),(51,[193,321,1089,5313]),(52,[44865]),(53,[705,4545]),(57,[321,78785]),(58,[193,6593,20033]),(59,[])])),(80000,10,R 10 24342527 N),(3000,7,R 7 46290 N),(6000,10,R 10 41123775 N),(900,10,R 10 24346559 N),(90,10,R 10 24346559 N),(8,9,R 9 3041710 N),(1,9,R 9 5130012 (F [(45,[323,1858,5057]),(47,[]),(51,[321,10049]),(53,[193]),(57,[193,321,18753,167745]),(58,[]),(59,[3393,90177])])),(1,9,R 9 5097244 (F [(41,[705,10689]),(45,[322,449,2369]),(47,[193,81857]),(51,[193,321,60993]),(52,[39617]),(53,[449,1090,12609]),(57,[321,3777,4673,8385]),(58,[193,833,1217]),(59,[20033,77889])])),(8000,10,R 10 24342463 N),(900,10,R 10 24346559 N),(90,10,R 10 24346559 N),(8,9,R 9 3041710 N),(1,9,R 9 5097756 (F [(45,[323,1217]),(47,[705,141633]),(51,[321,12609]),(53,[193,2369,53057]),(57,[193,321,449]),(58,[15297,242753]),(59,[31937])])),(1,9,R 9 5097244 (F [(41,[1089]),(45,[322,1985,6977]),(47,[193,449]),(51,[193,321]),(52,[833]),(53,[705,1217]),(57,[321,28097,65345]),(58,[193,1473,10433,26177]),(59,[8897])])),(800,10,R 10 24342463 N),(90,10,R 10 41119743 N),(8,9,R 9 3038126 N),(1,8,R 8 641835 (F [(47,[]),(53,[193,49473]),(57,[193,321,833,62529]),(58,[1217,3777]),(59,[1089])])),(1,9,R 9 5097244 (F [(41,[705]),(45,[322]),(47,[193,119745]),(51,[193,321,449,165057]),(52,[12225,24897]),(53,[]),(57,[321]),(58,[193]),(59,[449,833,1985])])),(80,10,R 10 24342462 N),(8,9,R 9 5135278 N),(1,9,R 9 3032860 (F [(45,[323,449,1089]),(47,[705]),(51,[321]),(53,[193,449]),(57,[193,321]),(58,[1473,3009,29633]),(59,[4289,6465,185409])])),(1,9,R 9 3032348 (F [(41,[833]),(45,[322,2369,26177]),(47,[193,1217,16833,102209]),(51,[193,321,14913,87105]),(52,[449]),(53,[705,1473,1985]),(57,[321,833,5313]),(58,[193]),(59,[9665])])),(7,9,R 9 3042149 N),(1,9,R 9 3041637 (F [(53,[193,2369]),(59,[449,3905,15297])])),(1,8,R 8 379107 (F [(41,[449,705]),(45,[323]),(46,[]),(47,[193,833,64833]),(51,[193,321,120129]),(52,[]),(53,[56513]),(54,[129,321,449]),(57,[321,1089]),(58,[193,449]),(59,[2753,22337])])),(1,8,R 8 379684 (F [(41,[193,1857]),(45,[193,322,10049]),(46,[]),(47,[705,163137]),(51,[321,2753,21569,71873,78657]),(52,[193]),(53,[]),(57,[321,449,6209,12353]),(58,[]),(59,[])]))] 998999000 1000000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T2b_0 : PLift (items tier_T2b 11 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,4,R 4 0 N),(9000000,7,R 7 0 N),(40000000,10,R 10 0 N),(10000000,9,R 9 262144 N),(10000000,9,R 9 263305 N),(7000000,9,R 9 4457755 N),(3000000,9,R 9 4457756 N),(2000000,8,R 8 295066 N),(2000000,8,R 8 557211 N),(2000000,8,R 8 557210 N),(1000000,8,R 8 557228 N),(2000000,9,R 9 4457773 N),(600000,9,R 9 4457837 N),(400000,10,R 4 2997 (X 330000 (R 6 8706 N) (R 6 4610 N))),(2000000,9,R 9 2360620 N),(1000000,8,R 8 295075 N),(1000000,9,R 9 2360748 N),(1000000,9,R 9 4457765 N),(700000,9,R 9 2360686 N),(300000,9,R 9 4457983 N),(1000000,9,R 9 4457829 N),(500000,9,R 9 2360678 N),(300000,9,R 9 2360631 N),(200000,10,R 10 35663231 N),(500000,9,R 9 4457846 N),(300000,9,R 9 4457967 N),(200000,10,R 10 35663230 N),(200000,10,R 10 18886014 N),(200000,10,R 10 18885502 N),(100000,9,R 9 4457774 N),(50000,10,R 10 18886590 N),(10000,10,R 10 35663871 N),(20000,10,R 10 18886527 N),(10000,9,R 9 4457959 N),(4000,10,R 10 35662782 N),(2000,10,R 10 35663871 N),(2000,10,R 10 18886015 N),(1000,9,R 9 4457831 N),(700,10,R 10 35663871 N),(200,10,R 10 35663871 N),(60,10,R 10 18886655 N),(20,10,R 10 18885566 N),(10,9,R 9 2360623 N),(4,10,R 10 18885566 N),(1,9,R 9 4457775 (F [(4,[130,193,56513])])),(1,9,R 9 4457775 (F [(4,[130,1473,2625])])),(1,9,R 9 4457783 (F [(4,[130,5057]),(19,[130,59457,181313])])),(1,9,R 9 2360695 (F [(4,[130,195]),(19,[130,449,4289,36417])])),(1,9,R 9 4457967 (F [(4,[130,449]),(7,[130,7233]),(17,[130,193,9537,178497]),(19,[130,193])])),(1,9,R 9 4457967 (F [(4,[130,705,2369]),(7,[130,194]),(17,[130,2753,5057,135233,222017]),(19,[130])])),(100000,9,R 9 2360623 N),(70000,10,R 10 18886655 N),(9000,10,R 10 18886526 N),(900,10,R 10 18885054 N),(90,10,R 10 18885054 N),(8,10,R 10 18885054 N),(1,9,R 9 2360623 (F [(4,[130,833,222017])])),(1,9,R 9 2360687 (F [(4,[130,1217,1985,112577])])),(10000,9,R 9 2360623 N),(7000,10,R 10 18886591 N),(900,10,R 10 18885054 N),(90,10,R 10 18885054 N),(8,10,R 10 18885566 N),(1,9,R 9 2360623 (F [(4,[130])])),(1,9,R 9 2360751 (F [(4,[130,705,70209])])),(1000,9,R 9 2360623 N),(700,10,R 10 35662783 N),(90,10,R 10 18885054 N),(8,10,R 10 18885566 N),(1,9,R 9 2360623 (F [(4,[130,3777,8769,13505])])),(1,9,R 9 2360751 (F [(4,[130,449,2369])])),(100,9,R 9 2360623 N),(60,10,R 10 35662783 N),(20,10,R 10 35663871 N),(10,9,R 9 2360623 N),(6,10,R 10 18885567 N),(1,9,R 9 2360695 (F [(4,[130,2753])])),(1,9,R 9 2360695 (F [(4,[130]),(17,[130,6593,11457])])),(1,9,R 9 2360823 (F [(4,[130,193,17729,49217]),(17,[130,21569]),(19,[130,1857,3393])])),(1,9,R 9 4457839 (F [(4,[130,6593]),(9,[130]),(17,[130,196,449,1857]),(19,[130,194,3777])])),(80000,10,R 10 18885502 N),(20000,10,R 10 35662783 N),(50000,10,R 10 35663871 N),(9000,10,R 10 18885567 N),(900,10,R 10 35663743 N),(90,10,R 10 35663743 N),(8,10,R 10 18886079 N),(1,9,R 9 2360623 (F [(4,[130,1089,8129,46913])])),(1,9,R 9 2360687 (F [(4,[130,2753,5057,39489])])),(20000,10,R 10 18885567 N),(10000,9,R 9 2360830 N),(2000,9,R 9 2360623 N),(4000,10,R 10 18886591 N),(3000,10,R 10 18886591 N),(600,10,R 10 18886015 N),(300,10,R 10 18885567 N),(60,10,R 10 18885503 N),(20,10,R 10 18885502 N),(10,9,R 9 2360750 N),(6,10,R 10 18885503 N),(1,9,R 9 4457837 (F [(4,[130,193]),(7,[130]),(17,[130,449]),(19,[130,1089,16449])])),(1,9,R 9 2360814 (F [(4,[130,833]),(17,[130,194,2369]),(19,[130,196,10433,27713])])),(1,9,R 9 4457967 (F [(0,[129,1985]),(4,[130,4673]),(17,[130])])),(1,9,R 9 2360695 (F [(0,[129]),(4,[130,193,449,1089,1857,36545]),(17,[130])]))] 100 100000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T2a_0 : PLift (items tier_T2a 11 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,4,R 4 0 N),(9000000,7,R 7 0 N),(30000000,10,R 10 16777728 N),(10000000,9,R 9 4530761 N),(6000000,8,R 8 631369 N),(4000000,8,R 8 632594 N),(5000000,8,R 5 9873 (X 3200000 (R 3 11 N) (R 3 18 N))),(3000000,7,R 7 79067 N),(2000000,7,R 5 13476 (X 1900000 (R 2 2 N) (R 2 2 N))),(2000000,7,R 7 79084 N),(2000000,7,R 7 74898 N),(2000000,7,R 4 1196 (X 1780000 (R 3 19 N) (R 3 19 N))),(1000000,7,R 7 79066 N),(1000000,8,R 8 632612 N),(1000000,7,R 3 219 (X 690000 (R 4 154 N) (R 4 154 N))),(800000,7,R 5 13549 (X 270000 (R 2 2 N) (X 420000 (R 2 2 N) (X 107000 (R 2 2 N) (R 2 2 N))))),(200000,7,R 3 238 (X 196000 (R 4 154 N) (R 4 154 N))),(1000000,7,R 7 79003 N),(2000000,7,R 7 79013 N),(1000000,7,R 4 1261 (X 890000 (R 3 19 N) (R 3 19 N))),(1000000,7,R 7 79003 N),(1000000,7,R 7 79077 N),(500000,7,R 7 79068 N),(500000,9,R 9 5060973 N),(500000,7,R 7 79068 N),(500000,8,R 4 1909 (X 480000 (R 4 146 N) (X 19000 (R 4 146 N) (R 4 154 N)))),(700000,7,R 5 13549 (X 490000 (R 2 2 N) (X 184000 (R 2 2 N) (R 2 2 N)))),(300000,8,R 6 108397 (X 99000 (R 2 2 N) (X 1210 (R 2 2 N) (X 157790 (R 2 2 N) (X 31000 (R 2 2 N) (X 10000 (R 2 2 N) (R 2 2 N))))))),(600000,8,R 4 1909 (X 102000 (R 4 154 N) (X 278000 (R 4 154 N) (X 19700 (R 4 154 N) (X 620 (R 4 154 N) (X 189680 (R 4 154 N) (R 4 146 N))))))),(300000,10,R 5 23981 (X 97000 (R 5 1234 N) (X 3300 (R 5 1235 N) (X 116700 (R 5 1235 N) (X 62000 (R 5 1235 N) (X 10000 (R 5 1235 N) (X 10000 (R 5 1234 N) (X 990 (R 5 1234 N) (R 5 1235 N))))))))),(90000,10,R 6 122221 (X 48000 (R 4 154 N) (X 20000 (R 4 154 N) (X 1980 (R 4 154 N) (X 220 (R 4 154 N) (X 11500 (R 4 154 N) (X 6200 (R 4 154 N) (X 1000 (R 4 154 N) (R 4 154 N))))))))),(9000,10,R 6 122221 (X 5900 (R 4 154 N) (X 1000 (R 4 154 N) (X 260 (R 4 154 N) (X 1310 (R 4 146 N) (X 430 (R 4 154 N) (R 4 153 N))))))),(900,10,R 6 118125 (X 590 (R 4 154 N) (X 100 (R 4 146 N) (X 22 (R 4 146 N) (X 135 (R 4 146 N) (X 42 (R 4 146 N) (R 4 146 N))))))),(80,10,R 4 3509 (X 67 (R 6 9372 N) (X 5 (R 6 9885 N) (R 6 9362 N)))),(8,9,R 9 5060973 N),(1,8,R 8 632557 (F [(4,[130])])),(1,8,R 8 632628 (F [(4,[130,17345])])),(6,10,R 10 23711166 N),(1,8,R 8 632628 (F [(2,[131,194,705,1217,1985]),(4,[130,193])])),(1,8,R 8 632629 (F [(2,[132,6209,17985]),(4,[130,6593])])),(1,9,R 9 5061029 (F [(2,[131,3393,8385]),(4,[130,3393]),(5,[137,193,26177])])),(1,9,R 9 5060973 (F [(2,[133,193]),(4,[130,195,449,152385]),(5,[131,40385]),(71,[129,195,705,29249])])),(1000000,7,R 7 79077 N),(500000,7,R 4 1253 (X 360000 (R 3 19 N) (R 3 10 N))),(500000,8,R 8 370477 N),(1000000,8,R 4 1900 (X 590000 (R 4 154 N) (X 300000 (R 4 154 N) (R 4 90 N)))),(600000,8,R 5 10093 (X 480000 (R 3 11 N) (X 94000 (R 3 19 N) (R 3 19 N)))),(400000,8,R 4 1909 (X 340000 (R 4 154 N) (R 4 90 N))),(600000,8,R 4 1909 (X 300000 (R 4 154 N) (X 128000 (R 4 154 N) (X 161000 (R 4 154 N) (R 4 90 N))))),(400000,8,R 3 374 (X 188000 (R 5 1235 N) (X 11800 (R 5 1235 N) (X 200 (R 5 1235 N) (R 5 722 N))))),(400000,8,R 3 374 (X 196000 (R 5 723 N) (X 5900 (R 5 1235 N) (X 192100 (R 5 1235 N) (R 5 722 N))))),(300000,8,R 3 374 (X 164000 (R 5 1235 N) (X 34000 (R 5 1234 N) (X 3300 (R 5 1235 N) (X 87700 (R 5 1235 N) (R 5 722 N)))))),(200000,8,R 3 374 (X 59000 (R 5 1235 N) (X 1000 (R 5 1235 N) (X 38000 (R 5 1235 N) (X 3400 (R 5 1235 N) (X 57600 (R 5 1235 N) (X 20400 (R 5 1235 N) (X 590 (R 5 1234 N) (X 69 (R 5 1235 N) (R 5 722 N)))))))))),(70000,8,R 3 374 (X 36000 (R 5 723 N) (X 6000 (R 5 1235 N) (X 13800 (R 5 1234 N) (X 3800 (R 5 1234 N) (X 410 (R 5 1235 N) (X 9890 (R 5 1235 N) (R 5 721 N)))))))),(20000,8,R 4 1909 (X 6500 (R 4 154 N) (X 3200 (R 4 154 N) (X 440 (R 4 154 N) (X 6460 (R 4 154 N) (X 2300 (R 4 154 N) (R 4 90 N))))))),(9000,8,R 3 374 (X 3800 (R 5 1234 N) (X 980 (R 5 1235 N) (X 1000 (R 5 1234 N) (X 290 (R 5 1235 N) (X 1290 (R 5 1235 N) (X 450 (R 5 1235 N) (X 230 (R 5 1235 N) (X 740 (R 5 723 N) (X 210 (R 5 723 N) (R 5 721 N))))))))))),(900,9,R 9 5056959 N),(90,9,R 9 5061567 N),(8,9,R 9 5061631 N),(1,9,R 9 5061558 (F [(2,[131,833]),(6,[131,1985]),(7,[131,193,6977,65217]),(9,[131,449,121665]),(18,[132,193,705,1089,79937])])),(1,9,R 9 5061038 (F [(2,[133,194,1089]),(3,[131,193,60225,70977,245313]),(6,[133,193,4545,144065]),(7,[132]),(9,[133,193,4289]),(18,[131]),(20,[132,195,833]),(24,[131,196,449,5057])])),(400000,7,R 7 79086 N),(400000,9,R 9 5061047 N),(200000,9,R 9 5056950 N),(500000,8,R 2 54 (X 260000 (R 6 9884 N) (X 120000 (R 6 9885 N) (X 29000 (R 6 9884 N) (X 89000 (R 6 9885 N) (R 6 5779 N)))))),(200000,8,R 3 374 (X 78000 (R 5 1234 N) (X 20000 (R 5 1234 N) (X 21000 (R 5 1235 N) (X 70000 (R 5 1234 N) (R 5 722 N)))))),(40000,8,R 5 10100 (X 32000 (R 3 19 N) (X 6900 (R 3 19 N) (R 3 19 N)))),(60000,9,R 9 5061631 N),(80000,9,R 9 5061622 N),(20000,9,R 9 5061631 N),(90000,10,R 10 40492543 N),(9000,9,R 9 2964479 N),(900,9,R 9 2964471 N),(90,9,R 9 2964479 N),(8,9,R 9 2960311 N),(1,9,R 9 5057462 (F [(1,[130,193,145985]),(7,[131,449,73665])])),(1,9,R 9 5061047 (F [(1,[130,449,1473])])),(400000,8,R 4 1909 (X 370000 (R 4 154 N) (X 29000 (R 4 154 N) (R 4 90 N)))),(200000,8,R 4 1909 (X 99000 (R 4 90 N) (X 27000 (R 4 154 N) (X 43000 (R 4 154 N) (X 26000 (R 4 154 N) (X 4900 (R 4 154 N) (R 4 154 N))))))),(100000,9,R 9 5061559 N),(80000,9,R 9 5060543 N),(20000,9,R 9 5057527 N),(80000,9,R 9 5061623 N),(10000,9,R 9 5061055 N),(10000,9,R 9 5061566 N),(70000,9,R 9 5057471 N),(10000,9,R 9 5061567 N),(9000,9,R 9 5061567 N),(1000,9,R 9 5060542 N),(1000,7,R 7 79085 N),(7000,9,R 9 5061631 N),(1000,10,R 10 40493055 N),(800,9,R 9 5060543 N),(100,10,R 10 40493055 N),(80,9,R 9 5061567 N),(9,9,R 9 5061623 N),(1,9,R 9 5056437 (F [(2,[132,1089]),(3,[131,2753,5697,20033])])),(8,10,R 10 40492543 N),(1,9,R 9 5057454 (F [(2,[131,449,705,9665]),(3,[132,833])])),(1,9,R 9 5057462 (F [(2,[133,193,21569]),(3,[131,193,451,4673]),(4,[130,194,138305]),(12,[129,29889,170177])])),(500000,8,R 3 374 (X 280000 (R 5 1235 N) (X 118000 (R 5 1235 N) (X 9400 (R 5 1235 N) (R 5 1235 N))))),(100000,9,R 9 5061566 N),(200000,9,R 9 5061631 N),(40000,7,R 7 79085 N),(60000,9,R 9 5061559 N),(60000,9,R 9 5061046 N),(30000,9,R 9 5061111 N),(9000,9,R 9 5061039 N),(900,9,R 9 2963966 N),(90,9,R 9 2963966 N),(9,10,R 10 23711166 N),(1,9,R 9 5061055 (F [(1,[130,194]),(10,[129,194,4545]),(11,[129,193]),(12,[129,193,2369,5697,15425]),(13,[129,1473,32577]),(27,[129,49473])]))] 100 100000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T3b_0 : PLift (items tier_T3b 11 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,4,R 4 0 N),(9000000,7,R 7 0 N),(30000000,10,R 10 18874953 N),(7000000,7,R 7 33352 N),(3000000,7,R 7 69697 N),(4000000,7,R 7 37449 N),(3000000,7,R 7 38545 N),(3000000,8,R 3 219 (X 2800000 (R 5 1179 N) (R 5 1243 N))),(4000000,8,R 8 337489 N),(3000000,7,R 7 79067 N),(2000000,7,R 5 14043 (X 990000 (R 2 2 N) (X 13100 (R 2 2 N) (X 886900 (R 2 2 N) (R 2 2 N))))),(1000000,8,R 8 632676 N),(1000000,6,R 6 9362 N),(1000000,7,R 7 46828 N),(3000000,8,R 6 112420 (X 2200000 (R 2 2 N) (X 790000 (R 2 2 N) (R 2 2 N)))),(1000000,7,R 4 1773 (X 790000 (R 3 19 N) (X 190000 (R 3 19 N) (R 3 19 N)))),(1000000,7,R 4 1764 (X 890000 (R 3 19 N) (R 3 19 N))),(900000,8,R 6 112420 (X 580000 (R 2 2 N) (X 19800 (R 2 2 N) (X 570 (R 2 2 N) (X 189630 (R 2 2 N) (X 25000 (R 2 2 N) (R 2 2 N))))))),(100000,9,R 9 5094317 N),(400000,7,R 7 75410 N),(600000,7,R 5 14061 (X 540000 (R 2 2 N) (X 59000 (R 2 2 N) (R 2 2 N)))),(600000,7,R 4 1773 (X 260000 (R 3 19 N) (X 320000 (R 3 19 N) (X 19800 (R 3 19 N) (R 3 19 N))))),(200000,9,R 9 5094317 N),(100000,7,R 5 14052 (X 89000 (R 2 2 N) (X 10000 (R 2 2 N) (R 2 2 N)))),(90000,8,R 6 112493 (X 58000 (R 2 1 N) (X 16400 (R 2 2 N) (X 5500 (R 2 2 N) (X 3200 (R 2 2 N) (R 2 2 N)))))),(9000,7,R 4 1773 (X 6600 (R 3 19 N) (X 1640 (R 3 19 N) (R 3 19 N)))),(400,7,R 7 79579 N),(600,9,R 9 5094399 N),(2000000,7,R 7 79587 N),(1000000,7,R 7 79571 N),(1000000,7,R 4 1773 (X 890000 (R 3 19 N) (X 107000 (R 3 19 N) (R 3 19 N)))),(1000000,7,R 7 79580 N),(1000000,8,R 5 14189 (X 890000 (R 3 19 N) (R 3 19 N))),(500000,7,R 7 79588 N),(500000,8,R 5 14189 (X 380000 (R 3 19 N) (X 57000 (R 3 19 N) (X 62000 (R 3 19 N) (R 3 19 N))))),(900000,8,R 5 14189 (X 580000 (R 3 19 N) (X 88000 (R 3 19 N) (X 98000 (R 3 19 N) (X 23000 (R 3 19 N) (X 17400 (R 3 19 N) (X 72600 (R 3 19 N) (X 10000 (R 3 19 N) (X 4000 (R 3 19 N) (R 3 19 N)))))))))),(40000,7,R 7 79066 N),(60000,9,R 9 5094327 N),(700000,8,R 5 14180 (X 490000 (R 3 19 N) (X 190000 (R 3 19 N) (R 3 19 N)))),(300000,8,R 4 1909 (X 99000 (R 4 155 N) (X 1000 (R 4 155 N) (X 118000 (R 4 155 N) (X 71000 (R 4 155 N) (X 10000 (R 4 155 N) (X 990 (R 4 154 N) (R 4 155 N)))))))),(600000,8,R 5 14189 (X 380000 (R 3 19 N) (X 60000 (R 3 19 N) (X 134000 (R 3 19 N) (X 15000 (R 3 19 N) (X 10000 (R 3 19 N) (R 3 19 N))))))),(300000,8,R 3 374 (X 97000 (R 5 1243 N) (X 2900 (R 5 1235 N) (X 202 (R 5 1243 N) (X 97898 (R 5 1243 N) (X 3000 (R 5 1243 N) (X 78000 (R 5 1243 N) (X 10000 (R 5 1243 N) (X 10000 (R 5 1243 N) (X 990 (R 5 1235 N) (R 5 1243 N))))))))))),(90000,8,R 3 374 (X 59000 (R 5 1235 N) (X 9000 (R 5 1243 N) (X 5600 (R 5 1243 N) (X 6300 (R 5 1243 N) (X 290 (R 5 1243 N) (X 8610 (R 5 1243 N) (X 1100 (R 5 1235 N) (R 5 1243 N))))))))),(9000,8,R 4 1909 (X 6700 (R 4 155 N) (X 680 (R 4 155 N) (X 610 (R 4 155 N) (X 84 (R 4 155 N) (X 816 (R 4 155 N) (X 100 (R 4 154 N) (R 4 155 N)))))))),(900,10,R 4 3509 (X 690 (R 6 9948 N) (X 90 (R 6 9949 N) (X 64 (R 6 9949 N) (X 55 (R 6 9948 N) (R 6 9948 N)))))),(80,10,R 4 3509 (X 69 (R 6 9948 N) (X 7 (R 6 9949 N) (R 6 9949 N)))),(10,9,R 9 5094335 N),(7,9,R 9 5094334 N),(1,9,R 9 5094253 (F [(1,[135,833,1089,1857,1985,226497]),(6,[131]),(8,[133]),(9,[132,20289]),(14,[129]),(16,[130,705]),(20,[131])])),(1,9,R 9 5094382 (F [(1,[131,1473]),(5,[129,120129]),(6,[134]),(8,[131]),(9,[131,194]),(14,[129,1985,6593]),(16,[130,834,5057]),(20,[132,450,1089,70977])])),(1,9,R 9 5094382 (F [(1,[132,194]),(4,[129,193,833,1089]),(5,[129,193,705]),(6,[131,194]),(8,[132,195,833,1473,41025,69569]),(9,[137,449,1473]),(10,[131,194,705,12737]),(12,[129,193,1857,3777,143169,250817]),(14,[129,193,1473,4289]),(15,[130,4545,46017]),(16,[130,193,2625]),(20,[131,194]),(21,[129,449])])),(1000000,7,R 7 46804 N),(1000000,8,R 4 1900 (X 580000 (R 4 91 N) (X 400000 (R 4 91 N) (R 4 90 N)))),(1000000,7,R 4 1773 (X 890000 (R 3 11 N) (R 3 11 N))),(600000,8,R 4 1909 (X 570000 (R 4 91 N) (X 29000 (R 4 91 N) (R 4 91 N)))),(400000,8,R 3 374 (X 350000 (R 5 1243 N) (X 48000 (R 5 723 N) (R 5 731 N)))),(700000,8,R 5 14180 (X 480000 (R 3 19 N) (X 110000 (R 3 19 N) (X 63000 (R 3 19 N) (R 3 19 N))))),(300000,8,R 3 374 (X 105000 (R 5 1243 N) (X 185000 (R 5 731 N) (R 5 731 N)))),(500000,8,R 4 1909 (X 196000 (R 4 91 N) (X 20400 (R 4 155 N) (X 159600 (R 4 155 N) (X 23000 (R 4 155 N) (X 1000 (R 4 155 N) (R 4 91 N))))))),(50000,8,R 4 1900 (X 29000 (R 4 155 N) (R 4 89 N))),(50000,9,R 9 5094382 N),(100000,8,R 4 1909 (X 89000 (R 4 91 N) (R 4 154 N))),(60000,8,R 8 636798 N),(40000,9,R 9 5094398 N),(100000,8,R 3 374 (X 78000 (R 5 731 N) (X 9700 (R 5 1243 N) (R 5 1243 N)))),(20000,7,R 5 14061 (X 19600 (R 2 1 N) (R 2 2 N))),(50000,8,R 3 374 (X 27000 (R 5 731 N) (X 8800 (R 5 731 N) (X 4000 (R 5 1235 N) (X 198 (R 5 723 N) (X 6 (R 5 1243 N) (R 5 723 N))))))),(20000,10,R 4 3509 (X 7800 (R 6 5852 N) (X 2000 (R 6 5852 N) (X 198 (R 6 9947 N) (X 30 (R 6 9949 N) (X 8872 (R 6 5852 N) (R 6 5787 N))))))),(9000,10,R 4 3509 (X 4900 (R 6 5853 N) (X 880 (R 6 9884 N) (X 360 (R 6 9948 N) (X 1380 (R 6 9949 N) (X 260 (R 6 5852 N) (X 200 (R 6 9884 N) (X 20 (R 6 9949 N) (X 980 (R 6 9948 N) (R 6 5723 N)))))))))),(900,10,R 3 438 (X 580 (R 7 79598 N) (X 60 (R 7 79591 N) (X 138 (R 7 79591 N) (X 22 (R 7 79599 N) (R 7 79598 N)))))),(20,8,R 8 370476 N),(40,9,R 9 5093887 N),(10,8,R 1 4 (R 7 79591 N)),(8,9,R 9 5094391 N),(1,9,R 9 5094382 (F [(0,[131,1089]),(3,[131]),(7,[131,194,1985]),(11,[133,194,449,2369,3009,8897,12609]),(13,[131,195]),(17,[132,195,2625])])),(1,9,R 9 5093814 (F [(0,[132,193]),(1,[132]),(3,[133,193,450,3777,12225,115905]),(7,[132,449,212033]),(8,[132,705,9665]),(11,[131,705,111425]),(13,[132,18113,232385]),(17,[131])])),(10,9,R 9 5094391 N),(4,9,R 9 5094399 N),(1,9,R 9 2997239 (F [(13,[131,1473,4673,10049])])),(1,9,R 9 2996662 (F [(0,[132,1089,2625]),(3,[133,833,165953]),(7,[132,2753,3905,19649]),(11,[131]),(13,[132,449,1857,108609]),(17,[131,1985,4545])])),(1,9,R 9 5094326 (F [(0,[131,450,1473]),(1,[131,193,449,42305]),(3,[131,51905,83649]),(7,[131,194,67265]),(8,[131,193]),(10,[132,193]),(11,[132,194,32193,35009,155073]),(13,[131,194]),(17,[134,194,449,6209,24897,40385]),(25,[132,705,1217,2753])])),(1,9,R 9 2996654 (F [(0,[133,193,190145]),(1,[135,73793]),(3,[132,193,16449,32577]),(6,[131,2753]),(7,[134]),(8,[133,449,78785]),(10,[131,833,8897]),(11,[131,38849,53697]),(13,[139,7234,234945]),(17,[131,3393,41153]),(20,[131]),(25,[131]),(27,[133,2369])])),(1,9,R 9 2996662 (F [(0,[131,3905]),(1,[131]),(3,[131,179009]),(6,[134,1089]),(7,[131,1089]),(8,[131,7233,43073]),(9,[131,193]),(10,[133,8385]),(11,[135]),(13,[131,705,833]),(17,[132,1857]),(20,[132,80577]),(25,[133,194,450]),(27,[131,194,833,6849]),(36,[131,189249])])),(1,9,R 9 2997174 (F [(0,[132,1217,11457]),(1,[132,193,705,22337]),(2,[130,449]),(3,[134]),(6,[131,193,834]),(7,[132,193,38465]),(8,[132,193,3393]),(9,[137,1217]),(10,[131,193]),(11,[131,193,449]),(13,[132,193,1985]),(15,[130,8769,14657]),(16,[130,194,1217,12609,31425,92865]),(17,[131,193,1089,1473]),(20,[131,193,450]),(25,[131]),(27,[132,450,26817]),(36,[134,1473])])),(600000,8,R 4 1900 (X 580000 (R 4 91 N) (R 4 90 N))),(200000,9,R 9 5094390 N),(100000,8,R 4 1845 (X 99000 (R 4 154 N) (R 4 155 N))),(100000,9,R 9 5093823 N),(500000,8,R 4 1909 (X 360000 (R 4 155 N) (X 38000 (R 4 154 N) (X 6900 (R 4 155 N) (X 94100 (R 4 155 N) (R 4 154 N)))))),(100000,9,R 9 5093815 N),(100000,8,R 4 1909 (X 89000 (R 4 155 N) (X 10800 (R 4 155 N) (R 4 155 N)))),(70000,8,R 4 1909 (X 58000 (R 4 155 N) (X 4200 (R 4 155 N) (R 4 155 N)))),(10000,9,R 9 5093815 N),(10000,9,R 9 5094390 N),(9000,9,R 9 5093815 N),(900,9,R 9 5094398 N),(90,9,R 9 5094398 N),(9,9,R 9 5094399 N),(1,9,R 9 5094326 (F [(0,[132,705,1473]),(1,[132,193]),(3,[134]),(4,[129,195,833,5697]),(7,[132,193]),(10,[131,193,133313]),(17,[131,193,1857,6977])])),(90000,10,R 4 3509 (X 76000 (R 6 9948 N) (X 2900 (R 6 9947 N) (X 3100 (R 6 9949 N) (X 6900 (R 6 9948 N) (X 470 (R 6 9949 N) (R 6 9948 N))))))),(9000,10,R 4 3509 (X 7800 (R 6 9948 N) (X 520 (R 6 9949 N) (X 570 (R 6 9947 N) (X 88 (R 6 9949 N) (R 6 9947 N)))))),(900,9,R 9 5094399 N),(90,10,R 10 40754687 N),(8,9,R 9 5094398 N),(1,9,R 9 5093813 (F [(1,[131,193,49473]),(8,[131,193,705,14529])])),(1,9,R 9 5093814 (F [(1,[132,449,1089,2753,9665]),(8,[132,1857,17985,38849,79169]),(16,[130,706,1217])])),(30000,7,R 7 79599 N),(40000,9,R 9 5094399 N),(9000,9,R 9 5094391 N),(900,9,R 9 5094327 N),(90,9,R 9 5094327 N),(9,9,R 9 5094399 N),(1,9,R 9 5094326 (F [(0,[132,12737,32577]),(1,[132,193,705,8385]),(3,[134,449,833,1089,2625]),(4,[129,194,1857,2753]),(7,[132,193,450]),(10,[131,193]),(11,[131,193]),(17,[131,193,230849])])),(10000,9,R 9 5094399 N),(7000,9,R 9 5094335 N),(900,9,R 9 5094327 N),(90,9,R 9 5094398 N),(9,9,R 9 5094335 N),(1,9,R 9 2997183 (F [(0,[132,449,705,3393]),(1,[132,193,449]),(3,[134])]))] 100 97998000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T3b_1 : PLift (items tier_T3b 11 [(1000,9,R 9 5094327 N),(700,9,R 9 5094391 N),(90,9,R 9 5094327 N),(9,9,R 9 5094399 N),(1,9,R 9 2997183 (F [(0,[132]),(1,[132,193,705,3777,5057]),(3,[135,8129,11073])])),(100,9,R 9 5094327 N),(70,9,R 9 5094391 N),(8,9,R 9 5094334 N),(1,9,R 9 5094326 (F [(0,[131,19905,83649]),(1,[131,82497]),(3,[131,78785]),(7,[131]),(10,[144,449]),(11,[133,1985]),(13,[131,3905])])),(1,9,R 9 5094326 (F [(0,[132,705,833,1857,41153,147009]),(1,[132,193,26177]),(3,[133]),(4,[129,194,1473]),(5,[129,194,1217,10049]),(7,[132,193,833,25665,29249,54849]),(10,[131,193]),(11,[131,193,58305]),(12,[129,195,25409,72257,259137]),(13,[132,193,449]),(17,[131,193,73665])])),(10,9,R 9 5094327 N),(6,9,R 9 2997246 N),(1,9,R 9 5094382 (F [(0,[131,1217]),(1,[131,1474]),(3,[131,1473]),(7,[131]),(10,[132,1857]),(11,[132]),(13,[131,705,833]),(17,[134,14657])])),(1,9,R 9 5094399 (F [(0,[133,3009,41025]),(1,[135,193,705]),(3,[132,1985]),(5,[129,196]),(7,[134,193,1089,4289,8769,209345]),(10,[131,193,3905,9537])])),(1,9,R 9 5094391 (F [(0,[131,193,2369,38337]),(1,[131,14657,29889]),(2,[130,166977]),(3,[131,193,449,79169]),(4,[129,705]),(5,[129,1217]),(6,[134]),(7,[131,449,5313,22593]),(9,[131,449,6593]),(10,[133,2369,12737]),(11,[135,1473]),(12,[129]),(13,[131,3393,114113]),(17,[132,1089]),(31,[129,9537])])),(1,9,R 9 5094399 (F [(0,[132]),(1,[132,8769]),(2,[130,195]),(3,[134,3905,13505,17345,28097]),(4,[129]),(5,[129,449,87105]),(6,[131]),(7,[132,1217,3393,24513]),(8,[132,705]),(9,[137,194,127937]),(10,[131,449]),(11,[131,706]),(12,[129]),(13,[132]),(14,[129,833,1090]),(16,[130,7233]),(17,[131,2625,6849]),(21,[129,193]),(30,[129,193,705,68417]),(31,[129,193,449])])),(500000,8,R 5 14189 (X 370000 (R 3 11 N) (X 29000 (R 3 11 N) (X 3200 (R 3 19 N) (X 85800 (R 3 19 N) (X 11800 (R 3 19 N) (R 3 11 N))))))),(100000,8,R 4 1909 (X 69000 (R 4 91 N) (X 29000 (R 4 155 N) (X 1900 (R 4 154 N) (R 4 155 N))))),(90000,8,R 4 1909 (X 68000 (R 4 91 N) (X 3100 (R 4 155 N) (X 17900 (R 4 155 N) (R 4 154 N))))),(10000,9,R 9 5094390 N),(70000,8,R 5 14189 (X 49000 (R 3 19 N) (X 8800 (R 3 11 N) (X 1100 (R 3 19 N) (X 1080 (R 3 19 N) (X 240 (R 3 19 N) (X 8580 (R 3 19 N) (X 1020 (R 3 19 N) (R 3 11 N))))))))),(4000,7,R 7 79596 N),(6000,9,R 9 5094391 N),(10000,9,R 9 5094398 N),(9000,10,R 4 3509 (X 7800 (R 6 9949 N) (X 400 (R 6 9949 N) (X 790 (R 6 9949 N) (R 6 9948 N))))),(900,9,R 9 5094335 N),(90,9,R 9 5094391 N),(9,9,R 9 5094399 N),(1,9,R 9 5094326 (F [(0,[132,193,833]),(1,[132,56129]),(6,[131,10433]),(9,[137,6593,34625,221633]),(10,[131,705,1473,16065])])),(50000,7,R 4 1773 (X 47000 (R 3 19 N) (R 3 11 N))),(30000,10,R 10 40755199 N),(9000,9,R 9 5094334 N),(1000,10,R 10 40755199 N),(9000,9,R 9 5094383 N),(200,7,R 7 79578 N),(800,10,R 10 40755199 N),(10000,7,R 7 79578 N),(60000,10,R 3 438 (X 46000 (R 7 79599 N) (X 4200 (R 7 79599 N) (X 8700 (R 7 79598 N) (X 1070 (R 7 79599 N) (R 7 79598 N)))))),(6000,8,R 5 14189 (X 5600 (R 3 19 N) (X 290 (R 3 19 N) (R 3 19 N)))),(2000,9,R 9 5094391 N),(1000,9,R 9 5094382 N),(900,9,R 9 5093815 N),(60,8,R 8 636717 N),(40,10,R 10 40755199 N),(2000,7,R 7 46811 N),(6000,10,R 10 40755199 N),(900,9,R 9 5094334 N),(100,10,R 10 40755199 N),(900,9,R 9 5094327 N),(80,9,R 9 5093806 N),(20,10,R 10 40755199 N),(7000,10,R 3 438 (X 5800 (R 7 79598 N) (X 340 (R 7 79599 N) (X 750 (R 7 79590 N) (R 7 79599 N))))),(800,9,R 9 5094399 N),(100,9,R 9 5094318 N),(90,9,R 9 5094398 N),(9,9,R 9 5094327 N),(1,9,R 9 5094382 (F [(1,[132,833,16449]),(6,[131,1089,1985])])),(200,7,R 7 46811 N),(600,9,R 9 5094399 N),(80,9,R 9 5093806 N),(20,10,R 10 40755199 N),(90,9,R 9 5094398 N),(9,9,R 9 5094398 N),(1,9,R 9 5093814 (F [(1,[132,449]),(6,[131,5057,19649]),(9,[134,194])])),(700,10,R 3 438 (X 580 (R 7 79590 N) (X 35 (R 7 79599 N) (X 74 (R 7 79590 N) (R 7 79599 N))))),(80,9,R 9 5094399 N),(10,9,R 9 5094382 N),(9,9,R 9 5094391 N),(1,9,R 9 5094326 (F [(1,[132,1857]),(6,[131,4289])])),(70,9,R 9 5094334 N),(9,9,R 9 5094398 N),(1,8,R 8 374653 (F [(1,[132,193,3393,12737,18113,44225]),(6,[131,193,833,4545,71489,256065]),(8,[132,193,2625]),(9,[134]),(16,[130,194,19905,119873])])),(9,9,R 9 5094327 N),(1,9,R 9 5094374 (F [(1,[133]),(8,[134,449,67905]),(16,[130,706,39233])])),(9,9,R 9 5094391 N),(1,9,R 9 5094327 (F [(1,[132,1089])])),(60,9,R 9 5094399 N),(9,9,R 9 5094391 N),(1,8,R 8 374645 (F [(1,[133,193,12225]),(6,[131,193]),(8,[134,193,1857,33345]),(9,[132,449,10433]),(16,[130,194,1473,5697,6593])])),(8,10,R 10 40755199 N),(1,9,R 9 5093814 (F [(1,[131,193]),(6,[133,193,449,2753,3393,8129,32577]),(8,[131,193,1089]),(16,[130,195,451])])),(1,9,R 9 5094326 (F [(1,[132,449,1985,2625,3009]),(4,[129,449]),(6,[131]),(8,[132]),(9,[133]),(16,[130]),(17,[131,449,2370])])),(7,9,R 9 5094335 N),(1,8,R 8 374646 (F [(1,[132,193]),(6,[131,193]),(8,[132,193,449,705]),(9,[133,1857]),(16,[130,194])])),(1,9,R 9 5094318 (F [(1,[131,833]),(6,[132,1089,11585]),(8,[131,47553]),(9,[131]),(16,[130,705,1985,20289])])),(1,9,R 9 2997175 (F [(1,[134,128193]),(6,[131]),(8,[133]),(9,[132,194,1985]),(16,[130,833,60609])])),(5,9,R 9 5094335 N),(1,9,R 9 5094382 (F [(1,[132,10433,82113]),(8,[132,1089,5697,24897])]))] 97998000 98999996 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T3b_2 : PLift (items tier_T3b 11 [(1,9,R 9 5094382 (F [(1,[131,193,705,5697]),(6,[132,193,833,10689]),(8,[131,193]),(16,[130,194,6977]),(17,[134,193,1217])])),(1,9,R 9 5094335 (F [(1,[135,4289]),(4,[129,705,17729]),(6,[131,60225]),(8,[133]),(16,[130])])),(1,9,R 9 5094399 (F [(1,[131,229953]),(2,[130,195,3777]),(3,[131]),(4,[129,9537,25409,30657,111809]),(6,[134,75585]),(8,[131,705,1857]),(9,[131,194]),(10,[133,449,4545,145985,174657]),(16,[130,58305]),(17,[132,2753,8769]),(20,[132]),(30,[129,193,705])])),(1,9,R 9 5094399 (F [(1,[132,194,2369,168513]),(2,[130,705,833]),(3,[134,1089,10049]),(4,[129,193,3009]),(5,[129,193,1857,182465]),(6,[131,194,449,1857,106433,260673]),(8,[132,194,23489]),(9,[138,833]),(10,[131,196,3009]),(12,[129,193]),(14,[129,193,449,17729]),(15,[130,449]),(16,[130,193,449,705,1089]),(17,[131,193,706,30657]),(18,[130]),(20,[131,195,1217]),(21,[129,1089]),(24,[131]),(26,[131,1985]),(30,[129,833,3393]),(31,[129,2625]),(32,[133,705]),(51,[130,1857])])),(200000,8,R 4 1909 (X 198000 (R 4 154 N) (R 4 90 N))),(200000,9,R 9 5094334 N),(100000,8,R 6 112493 (X 98000 (R 2 2 N) (R 2 2 N))),(60000,9,R 9 5094390 N),(20000,9,R 9 5094327 N),(10000,8,R 6 112493 (X 9800 (R 2 2 N) (R 2 2 N))),(9000,9,R 9 5094399 N),(900,9,R 9 2997247 N),(90,9,R 9 5094391 N),(8,9,R 9 5094327 N),(1,9,R 9 5094326 (F [(0,[131,449,24897]),(1,[131,450,3393,10433]),(2,[130,193,1089,36033]),(3,[131]),(7,[131,1473,2369,2753,25409,54849]),(11,[135,126657]),(13,[131,1217,1985,46913])])),(1,9,R 9 5094382 (F [(0,[132]),(1,[132,193,1089,58817]),(2,[130]),(3,[134,8129]),(6,[131,193,32193]),(7,[132,193]),(8,[132,193,449,2369]),(10,[131,193]),(11,[131,193]),(13,[132,193,39489,70593,195137]),(17,[131,193])])),(40000,7,R 7 79579 N),(60000,9,R 9 5094326 N),(10000,7,R 7 46299 N),(60000,9,R 9 5094399 N),(8000,9,R 9 5094334 N),(2000,10,R 10 40755199 N),(10000,9,R 9 5094398 N),(6000,9,R 9 5094334 N),(2000,10,R 10 40755199 N),(1000,9,R 9 5094326 N),(700,9,R 9 5093815 N),(100,9,R 9 5094399 N),(100,9,R 9 5093814 N),(60,9,R 9 5093814 N),(20,9,R 9 5094399 N),(10,9,R 9 5093814 N),(7,9,R 9 5094399 N),(1,9,R 9 5094391 (F [(0,[133,705,163137])])),(1,9,R 9 5094399 (F [(0,[131,193,833,2625,5313]),(1,[131]),(2,[130,449,1217,2625,8897]),(3,[131,193,705]),(4,[129,17985]),(5,[129,705,1089,5313,37569]),(7,[131,833]),(12,[129,1857,6465,14273,15425,20289])])),(1,9,R 9 5094399 (F [(0,[132,1217,1985,3393]),(1,[132,1473,10433]),(2,[130,194]),(3,[134,449,834,1473,14273,16449]),(4,[129]),(5,[129]),(6,[131,90177]),(7,[132,449,705]),(8,[132]),(9,[138,194,449,1217]),(10,[131]),(11,[131,91457]),(12,[129,834,8385]),(14,[129,21185])])),(40000,7,R 7 79589 N),(40000,9,R 9 5094327 N),(10000,9,R 9 5094398 N),(8000,9,R 9 5094327 N),(1000,9,R 9 5093815 N),(800,9,R 9 5093815 N),(100,9,R 9 5094398 N),(80,9,R 9 5093815 N),(10,9,R 9 5094327 N),(8,9,R 9 5094327 N),(1,9,R 9 5094326 (F [(1,[131,1089]),(6,[134,1473,20289]),(8,[131,449]),(9,[131,195,14273,69825,121665]),(10,[133,3393,6465,41153,58049]),(16,[130])])),(1,9,R 9 5094399 (F [(1,[132,196]),(4,[129,193,1985,2369]),(6,[131,195,833]),(8,[132,194,68417]),(9,[136,3009,155969,218049]),(12,[129,193,450]),(16,[130,193])])),(50000,10,R 4 3509 (X 36000 (R 6 5852 N) (X 3900 (R 6 9948 N) (X 340 (R 6 9949 N) (R 6 5787 N))))),(9000,10,R 3 438 (X 6900 (R 7 79591 N) (X 1080 (R 7 79590 N) (X 580 (R 7 79599 N) (R 7 79580 N))))),(900,9,R 9 5094399 N),(90,9,R 9 5093887 N),(8,9,R 9 5094335 N),(1,9,R 9 5094382 (F [(0,[131,1217,1473]),(2,[130,193,10689]),(3,[131,449,3009,62145]),(7,[131,449]),(11,[135]),(13,[131,705,18113,55233])])),(1,9,R 9 5093870 (F [(0,[132,2369,129857]),(1,[132,193,705,833]),(2,[130]),(3,[134]),(6,[131,193,7233]),(7,[132,193]),(10,[131,193,449,2369,6593]),(11,[131,193,1089,8385]),(13,[132,193])])),(10000,9,R 9 5093870 N),(8000,10,R 10 40751103 N),(1000,9,R 9 5093806 N),(800,10,R 10 40751103 N),(100,9,R 9 5093806 N),(80,10,R 10 40751103 N),(10,9,R 9 5093806 N),(8,10,R 10 40751103 N),(1,9,R 9 5093887 (F [(0,[131,193]),(1,[131,5313]),(2,[130,92097,163649]),(3,[131,193,1089,1985,3905]),(4,[129,705,6465,223425]),(5,[129,450,2369,33473]),(7,[131,3009]),(12,[129,9537,29249])])),(1,9,R 9 5093887 (F [(0,[132]),(1,[132,1857,4545,54977,226113]),(2,[130,194,1089,17729,23489,102849]),(3,[134]),(4,[129]),(5,[129]),(6,[131,449]),(7,[132]),(10,[131,833,44225]),(11,[131,705,1473,131393]),(12,[129,1217,3009,5697,12353,208577]),(14,[129,449,2369,4545,11457])])),(9000,9,R 9 5094399 N),(900,9,R 9 5093879 N),(90,9,R 9 5093879 N),(9,9,R 9 5093887 N),(1,9,R 9 5093879 (F [(1,[132,194]),(4,[129,193,11585]),(6,[131,194,1985]),(8,[132,195]),(9,[135,1218]),(16,[130,193,705,1217])])),(5000,8,R 3 374 (X 3800 (R 5 731 N) (X 560 (R 5 1243 N) (R 5 722 N)))),(900,9,R 9 5093815 N),(90,9,R 9 5093815 N),(8,9,R 9 2996663 N),(1,9,R 9 5093815 (F [(0,[131,1089,2753])])),(1,9,R 9 5094391 (F [(0,[132,833])])),(1000,9,R 9 5093813 N),(200,7,R 7 46820 N),(600,9,R 9 5094399 N),(100,9,R 9 5093806 N),(20,7,R 7 46813 N),(60,9,R 9 5093887 N),(10,9,R 9 5093806 N),(8,10,R 10 40751103 N),(1,9,R 9 5093887 (F [(0,[131,193,1217,2369,31425]),(1,[131,833,55233]),(2,[130]),(3,[131,193,705]),(4,[129,4545,5313,12353]),(5,[129,705,833,5697]),(7,[131,11073]),(12,[129,24257])])),(1,9,R 9 5094335 (F [(0,[132,3905]),(1,[132]),(2,[130,195]),(3,[134,12353,95297]),(4,[129,6977,48449]),(5,[129,12225]),(6,[131]),(7,[132,705,3009]),(10,[131,2753,154305]),(11,[131,154689]),(12,[129,450]),(14,[129])]))] 98999996 99998000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T3b_3 : PLift (items tier_T3b 11 [(900,9,R 9 5093879 N),(90,9,R 9 2996663 N),(9,9,R 9 5094327 N),(1,9,R 9 5093879 (F [(1,[132,194,833,2369,28353,208577]),(4,[129,193]),(6,[131,194,14273]),(9,[134,127937]),(16,[130,193])])),(500,8,R 3 374 (X 380 (R 5 1235 N) (X 76 (R 5 1243 N) (R 5 722 N)))),(90,9,R 9 2996663 N),(8,9,R 9 5093886 N),(1,9,R 9 5093815 (F [(0,[131])])),(1,9,R 9 5093879 (F [(0,[132,96705])])),(100,9,R 9 2996661 N),(80,10,R 10 40754687 N),(10,9,R 9 5093806 N),(8,10,R 10 40751103 N),(1,9,R 9 5093887 (F [(0,[131,193]),(1,[131]),(2,[130]),(3,[131,193]),(4,[129,706]),(5,[129,1473,49473]),(7,[131,60609]),(12,[129,449,1089,2625,38849])])),(1,9,R 9 5093887 (F [(0,[132,26177]),(1,[132,77889]),(2,[130,194,450,1857,52545,152385]),(3,[135,26945]),(4,[129]),(5,[129,1089]),(6,[131,5697]),(7,[132,1857,27585,43073,47553]),(10,[131,6209,65985]),(11,[131,449,705,5057]),(12,[129,67905]),(14,[129])])),(90,9,R 9 5093879 N),(9,9,R 9 5094327 N),(1,9,R 9 5093814 (F [(1,[132,195,3777,8129]),(4,[129,193,2369]),(6,[131,196]),(8,[132,194,1217]),(9,[133]),(10,[131,194,449,82625]),(12,[129,193,10689]),(16,[130,193,705,2625,3009]),(18,[130]),(21,[129,1473,3905,18753])])),(50,8,R 3 374 (X 38 (R 5 723 N) (X 2 (R 5 1243 N) (R 5 722 N)))),(8,9,R 9 5094398 N),(1,9,R 9 5093815 (F [(0,[131,43713,225729])])),(1,9,R 9 5093879 (F [(0,[132,1089,2369,16833])])),(10,9,R 9 5093813 N),(7,9,R 9 5094391 N),(1,9,R 9 2996663 (F [(0,[134,705,833])])),(1,9,R 9 5094391 (F [(0,[131,193,449]),(1,[131,449,170049]),(2,[130,1473]),(3,[131,193,705,833,51009]),(4,[129,449]),(5,[129,705,2369,2753,7233,8385,12353]),(7,[131]),(11,[133,1217]),(12,[129,833,4289,6465,28353,82113])])),(1,9,R 9 5094399 (F [(0,[132]),(1,[132,91457]),(2,[130,194,3009,124865]),(3,[133,17345]),(4,[129]),(5,[129]),(6,[131,1089,1473]),(7,[132,705,1089,20033]),(10,[131]),(11,[131]),(12,[129]),(14,[129,2369])])),(9,10,R 10 40751103 N),(1,9,R 9 5094399 (F [(1,[134,194,3393,26177]),(4,[129,193,833,10689,22337]),(6,[131,194]),(8,[133,197,833,3905]),(9,[132,450]),(16,[130,193]),(18,[130])])),(5,10,R 10 23977983 N),(1,9,R 9 5094326 (F [(0,[132,1473]),(1,[132,193,705,6977]),(2,[130,450,3905,14913]),(3,[133,3009]),(7,[132,193]),(11,[131,193,449,5313,119745,245313]),(13,[132,193,79937])])),(1,9,R 9 5093815 (F [(0,[131,193,2369,2625,10689]),(1,[131]),(2,[130,2625,4289,4673]),(3,[131,193,450,101313]),(4,[129,705,6465,19905]),(5,[129]),(6,[132,1089]),(7,[131,449,1089,1217]),(10,[132,2369]),(11,[132]),(12,[129]),(13,[131,21569])])),(1,9,R 9 2996662 (F [(0,[133,2753,110273]),(1,[135]),(2,[130,196]),(3,[132,100289]),(4,[129]),(5,[129,449,6209]),(6,[131]),(7,[134,6209,165825]),(8,[133,705,11585,41153,156225]),(9,[132,194]),(10,[131,449,38337]),(11,[131,705,1217,108353]),(12,[129]),(13,[141]),(14,[129,833,8897,58817]),(15,[130]),(16,[130]),(17,[131,1089,1857]),(18,[130,17217]),(19,[130]),(21,[129,193]),(22,[130]),(23,[132,193,5313]),(25,[131,193])])),(1,9,R 9 5093887 (F [(0,[131]),(1,[131,194,2369,3010]),(2,[130,705,833,25665]),(3,[131]),(4,[129,193]),(5,[129,193,1985,26817]),(6,[134,194,449]),(7,[131,193]),(8,[131,194]),(9,[131,833]),(10,[133,195,167745]),(11,[135,193,834]),(12,[129,193,1473,22209]),(13,[131,193,449,17217]),(14,[129,193,450,1089,103745]),(15,[130,449,135233]),(16,[130,193,449,705,9537,32577,91329]),(17,[132,193,705,1473]),(18,[130,10049]),(19,[130,11073,11457,22593,146369]),(21,[129,4289]),(22,[130,449,1089,3009,78657,232769]),(23,[131,39489,43073]),(25,[133,14913]),(30,[129,833,16449,81857]),(31,[129]),(37,[129,705]),(50,[129,3393])])),(1,9,R 9 5094326 (F [(0,[132,195,449,705,48065,256193]),(1,[132,449,1217]),(2,[130,3393]),(3,[134,194,5057]),(4,[129,450,5057]),(5,[129,6593]),(6,[131]),(7,[132]),(8,[132,2753,5697]),(9,[137]),(10,[131,31169]),(11,[131,1857]),(12,[129,2753]),(13,[132,37953]),(14,[129]),(15,[130,193]),(16,[130,3777]),(17,[131,449,833]),(18,[130,193,450,4673]),(19,[130,193,1217]),(20,[131,6977]),(21,[129,54849,238913]),(22,[130,194,36417]),(23,[133,4673]),(24,[131,449]),(25,[131,2369,6593,44865]),(26,[131,1473,8385]),(27,[132]),(28,[131,194]),(29,[131,834]),(30,[129,1089]),(31,[129,1217,3777,11073,22209,47553]),(33,[130,194,706,3777]),(34,[133,1986,16449]),(35,[131,1089,4289,39233]),(37,[129,1217,25665]),(39,[130]),(43,[130]),(45,[129,450,2369]),(50,[129,1985,149313]),(51,[130]),(53,[129,1473])]))] 99998000 100000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T3a_0 : PLift (items tier_T3a 11 [(900,4,R 4 0 N),(9000,4,R 4 0 N),(90000,4,R 4 0 N),(900000,4,R 4 0 N),(9000000,7,R 7 0 N),(20000000,10,R 10 0 N),(8000000,8,R 8 262144 N),(2000000,6,R 6 4096 N),(5000000,7,R 7 32769 N),(3000000,7,R 7 70738 N),(2000000,7,R 7 70281 N),(4000000,8,R 8 632979 N),(2000000,7,R 7 79579 N),(2000000,7,R 4 731 (X 1760000 (R 3 19 N) (R 3 19 N))),(1000000,7,R 5 9426 (X 890000 (R 2 2 N) (R 2 2 N))),(900000,7,R 5 14115 (X 590000 (R 2 2 N) (X 176000 (R 2 2 N) (X 34000 (R 2 2 N) (X 99000 (R 2 2 N) (R 2 1 N)))))),(80000,7,R 5 13019 (X 69000 (R 2 2 N) (X 10000 (R 2 2 N) (R 2 2 N)))),(20000,9,R 9 5164470 N),(3000000,7,R 7 74377 N),(2000000,7,R 4 1227 (R 3 19 N)),(2000000,7,R 5 14108 (X 1900000 (R 2 2 N) (R 2 2 N))),(500000,7,R 7 74897 N),(500000,7,R 5 14115 (X 490000 (R 2 2 N) (R 2 2 N))),(1000000,8,R 5 22820 (X 890000 (R 3 18 N) (R 3 19 N))),(300000,6,R 6 9234 N),(600000,7,R 4 2339 (X 380000 (R 3 19 N) (X 193000 (R 3 19 N) (X 26000 (R 3 18 N) (R 3 19 N))))),(100000,9,R 9 5164398 N),(1000000,7,R 7 74449 N),(1000000,8,R 8 645477 N),(1000000,7,R 7 74369 N),(2000000,7,R 4 2860 (X 980000 (R 3 19 N) (X 50000 (R 3 19 N) (X 930000 (R 3 19 N) (R 3 19 N))))),(900000,7,R 4 2861 (X 590000 (R 3 19 N) (X 100000 (R 3 19 N) (X 142000 (R 3 19 N) (R 3 19 N))))),(100000,8,R 5 18861 (X 99000 (R 3 19 N) (R 3 19 N))),(1000000,8,R 5 22957 (X 880000 (R 3 19 N) (R 3 19 N))),(500000,7,R 5 14115 (X 380000 (R 2 2 N) (X 34000 (R 2 2 N) (R 2 1 N)))),(400000,8,R 4 2485 (X 137000 (R 4 157 N) (X 141000 (R 4 156 N) (X 21000 (R 4 155 N) (X 1470 (R 4 157 N) (X 98530 (R 4 155 N) (R 4 153 N))))))),(90000,8,R 5 22957 (X 68000 (R 3 19 N) (X 10000 (R 3 19 N) (X 1980 (R 3 19 N) (X 52 (R 3 19 N) (R 3 19 N)))))),(9000,8,R 5 22957 (X 7600 (R 3 19 N) (X 760 (R 3 19 N) (R 3 19 N)))),(900,8,R 5 22957 (X 780 (R 3 19 N) (X 52 (R 3 19 N) (R 3 19 N)))),(90,8,R 3 438 (X 79 (R 5 1260 N) (X 5 (R 5 1260 N) (R 5 1244 N)))),(8,9,R 9 5131766 N),(1,8,R 8 645557 (F [(0,[139,1217,54849,149697]),(1,[130,26177]),(2,[129,193,36929]),(3,[130,3905,17729])])),(1,9,R 9 5164332 (F [(0,[131,195]),(1,[130,2369,3009,11073]),(2,[129,1089,22337,129089,208577]),(3,[130,193,1857,5057,5313]),(4,[131,449,833,1089]),(5,[132,1217,63809]),(6,[133,70209]),(7,[133,705,4289]),(9,[131,194,833])])),(500000,7,R 4 1820 (R 3 18 N)),(400000,8,R 6 121197 (X 290000 (R 2 2 N) (X 9900 (R 2 2 N) (X 400 (R 2 2 N) (X 98700 (R 2 2 N) (R 2 2 N)))))),(60000,7,R 7 80156 N),(40000,9,R 9 5163958 N),(500000,8,R 6 117101 (X 250000 (R 2 2 N) (X 182000 (R 2 2 N) (R 2 2 N)))),(200000,8,R 3 438 (X 92000 (R 5 1252 N) (X 7900 (R 5 1251 N) (X 1280 (R 5 1260 N) (R 5 1251 N))))),(30000,7,R 1 3 (R 6 9817 N)),(60000,8,R 5 22957 (X 38000 (R 3 19 N) (X 11000 (R 3 19 N) (X 990 (R 3 19 N) (X 32 (R 3 19 N) (R 3 19 N)))))),(9000,8,R 5 22957 (X 7800 (R 3 19 N) (X 198 (R 3 19 N) (X 4 (R 3 19 N) (R 3 19 N))))),(900,8,R 4 2485 (X 780 (R 4 156 N) (X 38 (R 4 156 N) (R 4 155 N)))),(90,8,R 3 438 (X 79 (R 5 1252 N) (X 1 (R 5 1252 N) (R 5 1243 N)))),(8,9,R 9 5131758 N),(1,8,R 8 645548 (F [(0,[137]),(1,[130,1090,1985]),(2,[129,193,10433,26177]),(3,[130]),(4,[132,194,8129,31425]),(6,[131,193,8385])])),(1,9,R 9 5131044 (F [(0,[131,194,10433]),(1,[130,27713]),(2,[129]),(3,[130,193,1985]),(4,[131]),(5,[132,449]),(6,[133,450,12737]),(7,[133,833,1473])])),(70000,7,R 5 14044 (X 59000 (R 2 2 N) (R 2 2 N))),(30000,10,R 4 3509 (X 26000 (R 6 10022 N) (R 6 10022 N))),(70000,8,R 4 2485 (X 48000 (R 4 156 N) (X 11200 (R 4 156 N) (X 790 (R 4 156 N) (X 122 (R 4 157 N) (R 4 155 N)))))),(9000,8,R 6 121197 (X 6900 (R 2 2 N) (X 1080 (R 2 2 N) (X 67 (R 2 2 N) (R 2 2 N))))),(900,8,R 6 117101 (X 780 (R 2 2 N) (X 31 (R 2 2 N) (R 2 2 N)))),(90,8,R 5 18861 (X 79 (R 3 19 N) (X 5 (R 3 19 N) (R 3 19 N)))),(9,9,R 9 5131767 N),(1,9,R 9 5126436 (F [(0,[131,194]),(1,[130,833,1217,33345]),(2,[129,19905]),(3,[130,193,449,6465,59969]),(4,[131,92097,94145]),(5,[132,152513]),(6,[133]),(7,[133,705])])),(9000,7,R 5 14637 (X 7800 (R 2 2 N) (X 840 (R 2 2 N) (X 350 (R 2 2 N) (R 2 2 N))))),(600,7,R 7 79643 N),(400,9,R 9 5131630 N),(7000,8,R 4 2485 (X 5000 (R 4 156 N) (X 990 (R 4 156 N) (X 106 (R 4 157 N) (R 4 154 N))))),(900,8,R 6 117101 (X 780 (R 2 2 N) (X 100 (R 2 2 N) (R 2 2 N)))),(90,8,R 6 121197 (X 79 (R 2 2 N) (X 1 (R 2 2 N) (R 2 2 N)))),(9,9,R 9 5131774 N),(1,9,R 9 5130020 (F [(0,[131,195,1473,114369]),(1,[130,1857,2369]),(2,[129,449,14273,181953]),(3,[130,193,1218,10433,17729,26177]),(4,[131,29249,36545]),(5,[132,3009]),(6,[133]),(7,[133,1089])])),(400,7,R 1 3 (R 6 9881 N)),(600,9,R 9 5131766 N),(700,8,R 4 2485 (X 580 (R 4 156 N) (X 36 (R 4 156 N) (R 4 153 N)))),(90,8,R 6 117164 (X 78 (R 2 2 N) (X 6 (R 2 2 N) (R 2 2 N)))),(9,9,R 9 5131774 N),(1,9,R 9 5126436 (F [(0,[131,194,8385]),(1,[130,1089,5313]),(2,[129]),(3,[130,193,3009]),(4,[131,1217]),(5,[132,4289,211137]),(6,[133,833]),(7,[133,705,1857])])),(80,7,R 4 2340 (X 78 (R 3 19 N) (R 3 19 N))),(20,9,R 9 5131758 N),(70,8,R 3 438 (X 58 (R 5 1251 N) (X 2 (R 5 1252 N) (R 5 1236 N)))),(8,9,R 9 5131758 N),(1,8,R 8 641252 (F [(0,[133,53697]),(1,[130,449,256065]),(2,[129,193,3393,5057,23489]),(3,[130,1473,34625,65985,99777]),(4,[132,194,1473]),(5,[131,20289,48705]),(6,[131,193,3009,79937]),(7,[131,195,450,833]),(16,[132,193])])),(1,9,R 9 5130532 (F [(0,[131,194,449,3778]),(1,[130,1985]),(2,[129,3009]),(3,[130,193,30657]),(4,[131,97985,110913,241217]),(5,[132]),(6,[136,16449,36417,136769]),(7,[134,70209]),(16,[131,1089,9665]),(18,[132,2625,4289,17729])])),(9,9,R 9 5131262 N),(1,8,R 8 641316 (F [(0,[131,1857]),(1,[130,193,6593,33473]),(2,[129]),(3,[130,1089,2625,5697]),(4,[131,1217]),(5,[135,193,449,833,3777]),(6,[132,449,47297]),(7,[132,70593]),(16,[131,833,13505]),(18,[133,195])])),(6,9,R 9 5131767 N),(1,8,R 8 641388 (F [(0,[132]),(1,[130]),(2,[129,193]),(3,[130,92865]),(4,[133,195]),(5,[131,449,1217,147777]),(6,[131,193,449,6465]),(7,[131,194,3777]),(16,[134,193,1089]),(18,[131,1985])])),(1,8,R 8 641389 (F [(0,[131,196,1986]),(1,[130,2369]),(2,[129,5697]),(3,[130,193,6465,8129]),(4,[131,449,833]),(5,[134]),(6,[132]),(7,[132,706,10689]),(8,[130,194,12225,149313]),(16,[131,7233]),(18,[133,36417,45377])])),(1,4,R 4 0 (F [(0,[138]),(1,[130,193]),(2,[129,1089,1473,6465,43713,94913]),(3,[130,449,833,229953]),(4,[132,1089,6977,7233]),(5,[131,193,5697]),(6,[131]),(7,[131,1985]),(8,[130,6465]),(9,[133]),(10,[129,193,3009]),(11,[130,1217]),(12,[129,193,1217]),(13,[132,194,1473,221889]),(14,[132,193]),(15,[131,194]),(16,[132]),(17,[129]),(18,[131,194]),(19,[130,449,1985,74945])])),(1,4,R 4 0 (F [(0,[131,833]),(1,[130,449,6209,12353]),(2,[129,193,10433,26177]),(3,[130,2753,21569,71873,78657]),(4,[131,193,18113]),(5,[132,3905]),(6,[133,194,1217,145089]),(7,[133,193,449,152385]),(8,[130]),(9,[131,449,1473]),(10,[129,64577]),(11,[130,193,41409]),(12,[129]),(13,[131,833,6977,106049]),(14,[131,449,1089]),(15,[132,5057]),(16,[131,194,705,2625,17345]),(17,[129,449,833,1986]),(18,[132,1089]),(19,[130,196,705,1473])])),(2000000,7,R 5 13523 (X 1200000 (R 2 2 N) (R 2 2 N))),(1000000,7,R 7 79579 N),(600000,7,R 7 79579 N),(400000,8,R 8 641316 N),(1000000,7,R 7 80164 N),(500000,7,R 7 79059 N),(500000,8,R 5 18796 (X 490000 (R 3 19 N) (R 3 19 N))),(400000,7,R 7 79643 N),(500000,8,R 6 121197 (X 380000 (R 2 2 N) (X 97000 (R 2 2 N) (X 22000 (R 2 2 N) (X 990 (R 2 2 N) (R 2 2 N)))))),(90000,8,R 6 121195 (X 79000 (R 2 2 N) (X 10000 (R 2 2 N) (R 2 2 N)))),(10000,9,R 9 3034623 N),(500000,7,R 5 14619 (X 480000 (R 2 2 N) (R 2 2 N))),(300000,8,R 5 22957 (X 190000 (R 3 19 N) (X 100000 (R 3 19 N) (X 9900 (R 3 19 N) (X 99 (R 3 19 N) (R 3 19 N)))))),(100000,8,R 3 374 (X 99000 (R 5 1252 N) (R 5 1252 N))),(90000,8,R 4 2485 (X 79000 (R 4 156 N) (X 10000 (R 4 157 N) (X 990 (R 4 156 N) (R 4 157 N))))),(7000,7,R 6 80164 (X 6900 (R 1 0 N) (R 1 0 N))),(3000,10,R 10 41316351 N),(400000,7,R 5 14100 (X 380000 (R 2 2 N) (R 2 2 N))),(300000,8,R 5 22957 (X 280000 (R 3 19 N) (X 19000 (R 3 19 N) (R 3 19 N)))),(80000,8,R 6 121125 (X 79000 (R 2 2 N) (R 2 2 N))),(20000,10,R 10 41050110 N),(90000,8,R 4 2485 (X 89000 (R 4 156 N) (X 990 (R 4 156 N) (R 4 157 N)))),(3000,7,R 7 78994 N),(7000,9,R 9 5164535 N),(80000,9,R 9 5131759 N),(10000,9,R 9 5164023 N),(9000,9,R 9 5164535 N),(900,9,R 9 5164542 N),(90,9,R 9 5164030 N),(9,9,R 9 5164030 N),(1,9,R 9 5131109 (F [(0,[131]),(1,[130]),(2,[129,193,449,833]),(3,[130]),(4,[131,193,139457]),(5,[132]),(7,[133,193,705,1473]),(9,[131])])),(300000,7,R 5 14115 (X 260000 (R 2 2 N) (R 2 2 N))),(300000,8,R 3 438 (X 180000 (R 5 1244 N) (X 100000 (R 5 1251 N) (X 19000 (R 5 1251 N) (R 5 1252 N))))),(90000,8,R 6 121197 (X 78000 (R 2 2 N) (X 10000 (R 2 2 N) (X 1980 (R 2 2 N) (R 2 2 N))))),(9000,8,R 6 117100 (X 7900 (R 2 2 N) (X 1000 (R 2 2 N) (R 2 2 N)))),(1000,10,R 10 41316351 N),(60000,7,R 7 80165 N),(30000,9,R 9 5163446 N),(9000,8,R 4 2421 (X 8800 (R 4 156 N) (R 4 156 N))),(900,9,R 9 5163949 N),(90,9,R 9 5163949 N),(9,9,R 9 5131182 N),(1,9,R 9 5131109 (F [(0,[131]),(1,[130,193,449,1857,5697]),(2,[129,1473]),(3,[130,12225]),(4,[131,1217,90177]),(5,[132,193,2369]),(7,[133,449])])),(70000,8,R 6 117037 (X 68000 (R 2 2 N) (R 2 2 N)))] 100 89870000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T3a_1 : PLift (items tier_T3a 11 [(9000,8,R 6 121133 (X 7900 (R 2 2 N) (X 1000 (R 2 2 N) (R 2 2 N)))),(1000,10,R 10 41312255 N),(3000,6,R 6 9818 N),(7000,9,R 9 5164022 N),(9000,10,R 3 438 (X 8900 (R 7 80174 N) (R 7 80175 N))),(900,9,R 9 5164030 N),(90,9,R 9 5164534 N),(9,9,R 9 5164022 N),(1,9,R 9 5131109 (F [(0,[131,23489]),(1,[130,1473]),(2,[129,193,1089]),(3,[130]),(4,[131,193,449,1092,2753,9537]),(5,[132,30657,76865]),(7,[133,193,63425]),(9,[131])])),(60000,8,R 5 18797 (X 48000 (R 3 19 N) (X 10000 (R 3 19 N) (X 1900 (R 3 19 N) (R 3 19 N))))),(4000,7,R 7 79067 N),(6000,10,R 10 41050111 N),(9000,10,R 5 23925 (X 7900 (R 5 1252 N) (X 1000 (R 5 1251 N) (R 5 1252 N)))),(900,8,R 4 2485 (X 880 (R 4 156 N) (R 4 157 N))),(90,8,R 4 2421 (X 88 (R 4 156 N) (R 4 157 N))),(9,9,R 9 5163950 N),(1,9,R 9 5163373 (F [(0,[131,1473]),(1,[130,193,12737]),(2,[129,449]),(3,[130]),(4,[131,3777,6593]),(5,[132,193,6465,12353]),(7,[133,1217,18753])])),(7000,8,R 6 117100 (X 6800 (R 2 2 N) (R 2 2 N))),(700,7,R 5 14620 (X 690 (R 2 2 N) (R 2 2 N))),(300,10,R 10 41316351 N),(1000,9,R 9 5131254 N),(900,10,R 3 438 (X 890 (R 7 80685 N) (R 7 80175 N))),(90,9,R 9 5164534 N),(9,9,R 9 5164022 N),(1,9,R 9 5130605 (F [(0,[131,4289]),(1,[130,833,5057]),(2,[129,193,4673]),(3,[130,451]),(4,[131,193,1217,16065]),(5,[132]),(7,[133,193,706,2625]),(9,[131,3777,5697])])),(6000,8,R 5 18797 (X 4900 (R 3 19 N) (X 1000 (R 3 19 N) (X 99 (R 3 19 N) (R 3 19 N))))),(400,7,R 7 79123 N),(600,10,R 10 41050111 N),(600,7,R 7 80677 N),(300,9,R 9 5131694 N),(90,8,R 4 2485 (X 88 (R 4 156 N) (R 4 157 N))),(9,9,R 9 5163950 N),(1,8,R 8 645493 (F [(0,[131]),(1,[130,193,8769]),(2,[129,1217]),(3,[130,833]),(4,[131,449,84929]),(5,[132,193,2625,38465]),(7,[133])])),(700,7,R 4 2349 (X 590 (R 3 19 N) (X 90 (R 3 19 N) (R 3 19 N)))),(40,7,R 7 78547 N),(60,10,R 10 41316351 N),(100,9,R 9 5164022 N),(90,10,R 3 438 (X 89 (R 7 80685 N) (R 7 80687 N))),(9,9,R 9 5131263 N),(1,9,R 9 5131117 (F [(0,[131]),(1,[130,39233,42177]),(2,[129,193]),(3,[130,1985]),(4,[131,193,833,39617,41025,46529]),(5,[132,449,84417]),(7,[133,193,1217,1857]),(9,[131,833,6593])])),(600,10,R 6 122221 (X 580 (R 4 156 N) (R 4 156 N))),(40,7,R 7 78555 N),(60,10,R 10 41050111 N),(90,10,R 5 19829 (X 79 (R 5 1251 N) (X 10 (R 5 1251 N) (R 5 1260 N)))),(9,9,R 9 5163958 N),(1,8,R 8 645557 (F [(0,[131]),(1,[130,193,120129]),(2,[129,6593]),(3,[130,450,14913,52929,152513]),(4,[131,3393,13505]),(5,[132,193,2369]),(7,[133,833])])),(70,9,R 9 5131117 N),(9,9,R 9 5131190 N),(1,9,R 9 5130020 (F [(0,[131,195]),(3,[130,193]),(4,[131,1217,101057]),(5,[132,1473,22337]),(6,[133,20033]),(7,[133]),(9,[131,194])])),(10,9,R 9 5164022 N),(8,9,R 9 5164461 N),(1,9,R 9 5130597 (F [(0,[133,833]),(2,[129]),(3,[130,1985,73665]),(4,[132,1217]),(5,[131,193]),(7,[131,451,1089,1857]),(9,[134,449,3393,83393,186177])])),(1,9,R 9 5131117 (F [(0,[131,449]),(1,[130,7233,12737]),(2,[129,193,1217,69953]),(3,[130,1089]),(4,[131,193,1857,4289,11585]),(5,[132,3777,15425]),(7,[134,193,705]),(9,[131]),(17,[129,1473])])),(40,8,R 8 641316 N),(20,9,R 9 5127086 N),(9,9,R 9 5131255 N),(1,9,R 9 5163950 (F [(3,[130,193])])),(8,9,R 9 5131190 N),(1,9,R 9 5163373 (F [(0,[133,194]),(2,[129,4545,100545]),(3,[130,193]),(4,[132,3009,9537]),(5,[131]),(6,[131,1857]),(7,[131,1985,2369,5313])])),(1,9,R 9 5130605 (F [(0,[131,63425]),(1,[130,193]),(2,[129]),(3,[130,1217,3905,8385]),(4,[131]),(5,[132,193,449,833,1089]),(6,[136,449,182849]),(7,[134,232769]),(9,[131]),(11,[130])])),(7,9,R 9 5164462 N),(1,8,R 8 645421 (F [(0,[131,195]),(2,[129,1857]),(3,[130,193,1473]),(4,[131,449,833,1473,1985,2625]),(5,[132]),(7,[136,705,1217,2753]),(9,[131,194,833,16065])])),(1,9,R 9 5163884 (F [(0,[132]),(2,[129]),(3,[130,449,833]),(4,[133,8385]),(5,[131,193,1985]),(6,[131,22337]),(7,[131]),(9,[132,8769]),(11,[130,3393])])),(1,6,R 6 0 (F [(0,[131,833,12225,47297]),(1,[130,449]),(2,[129,193,103233]),(3,[130,3009,11073,28737]),(4,[131,193]),(5,[135]),(6,[132,194]),(7,[132,193,449,24257]),(8,[130,1857,13505]),(9,[131,449,2753,10433,29889,31425]),(10,[129,135105,208193]),(11,[130,193,128193]),(12,[129,18113]),(13,[131,833]),(14,[131,449]),(15,[134,16065,150849,152129]),(16,[131,194,705,3905]),(17,[129,449,833,83393]),(18,[133,29505]),(19,[130,195,705])])),(5,9,R 9 5131190 N),(1,9,R 9 5163949 (F [(0,[131,705,27585,95937,101313]),(3,[130,450,2369])])),(1,8,R 8 641325 (F [(0,[132,194]),(1,[130,449,833]),(2,[129,2626,2753,39489,64577]),(3,[130,193,706,1857]),(4,[133,5313]),(5,[131,1089,8897,59969]),(6,[131,9537]),(7,[131,450,52545]),(9,[132,194,449,81857]),(11,[130,833,38337,94785,124865]),(17,[129,193,449,1217])])),(1,6,R 6 0 (F [(0,[131,449,1089]),(1,[130,193]),(2,[129,11585,12225]),(3,[130,31169]),(4,[131,110145]),(5,[134,193,6465]),(6,[132,833,12353]),(7,[132,9537]),(8,[130,21569]),(9,[131]),(10,[129,193,3393,223425]),(11,[130]),(12,[129,193,705,3009,48449]),(13,[131,194]),(14,[131,193,28097]),(15,[136,195,449,1217,3009,133313]),(16,[131,214977]),(17,[129,33473]),(18,[133,194,833,4289]),(19,[130,21185])])),(1,6,R 6 0 (F [(0,[144,2753,6977,18753]),(1,[130,1089]),(2,[129,193,449,833]),(3,[130,1217]),(4,[132,193,241857]),(5,[131,5313]),(6,[131,196,3905]),(7,[131,193,705,28737]),(8,[130]),(9,[133]),(10,[129,1217,1473,251073]),(11,[130,193,449,4289,6593,6849,92865]),(12,[129]),(13,[132]),(14,[132]),(15,[131,6465]),(16,[132,195,90177]),(17,[129,3905,6465]),(18,[131,449,7233,11073,14657,22977]),(19,[130,194])])),(1,6,R 6 0 (F [(0,[131,193,1217,4673]),(1,[130,3905,157377]),(2,[129]),(3,[130,193]),(4,[131]),(5,[132,1857,7233]),(6,[133]),(7,[133,20033,146369,251457]),(8,[130,193,449,63425,65217,67905]),(9,[131,193,2369,9665]),(10,[129]),(11,[130]),(12,[129,449]),(13,[131,449]),(14,[131,3009,17985]),(15,[132]),(16,[131,449]),(17,[129,193,149697]),(18,[132,2369,11457,26817,129729]),(19,[130,833,1217])])),(1000000,7,R 7 46875 N),(1000000,8,R 5 18861 (X 680000 (R 3 11 N) (X 270000 (R 3 11 N) (X 49000 (R 3 11 N) (R 3 11 N))))),(1000000,7,R 4 2357 (X 780000 (R 3 11 N) (X 180000 (R 3 11 N) (R 3 19 N)))),(500000,7,R 4 2860 (X 360000 (R 3 11 N) (X 76000 (R 3 19 N) (R 3 11 N)))),(100000,9,R 9 3066806 N),(300000,8,R 5 22957 (X 198000 (R 3 19 N) (X 5900 (R 3 19 N) (R 3 11 N)))),(100000,8,R 3 438 (X 89000 (R 5 1252 N) (X 10800 (R 5 1252 N) (X 198 (R 5 739 N) (R 5 1260 N))))),(600000,8,R 5 22884 (X 500000 (R 3 19 N) (R 3 19 N))),(200000,8,R 3 438 (X 188000 (R 5 1252 N) (X 11800 (R 5 740 N) (R 5 1252 N)))),(200000,8,R 4 2485 (X 178000 (R 4 157 N) (X 20000 (R 4 92 N) (R 4 92 N)))),(200000,7,R 5 15149 (X 198000 (R 2 2 N) (R 2 2 N))),(200000,8,R 4 2421 (X 188000 (R 4 156 N) (R 4 156 N))),(200000,8,R 3 438 (X 138000 (R 5 740 N) (X 50000 (R 5 1260 N) (X 11000 (R 5 1260 N) (X 980 (R 5 740 N) (R 5 1260 N)))))),(100000,8,R 5 22893 (X 89000 (R 3 19 N) (X 10800 (R 3 11 N) (R 3 19 N)))),(10000,7,R 7 79058 N),(50000,9,R 9 5164022 N),(30000,8,R 5 22957 (X 19800 (R 3 19 N) (X 320 (R 3 19 N) (R 3 11 N)))),(6000,8,R 8 645484 N),(4000,9,R 9 5164535 N),(50000,7,R 5 14619 (X 48000 (R 2 1 N) (R 2 1 N))),(50000,8,R 3 374 (X 28000 (R 5 1251 N) (X 1970 (R 5 1260 N) (X 30 (R 5 1260 N) (X 19000 (R 5 740 N) (X 990 (R 5 740 N) (R 5 740 N))))))),(70000,8,R 3 438 (X 38000 (R 5 739 N) (X 10000 (R 5 1260 N) (X 7800 (R 5 740 N) (X 4000 (R 5 1260 N) (X 210 (R 5 1260 N) (X 9890 (R 5 1252 N) (R 5 1244 N)))))))),(6000,9,R 9 5164462 N),(3000,8,R 5 22957 (X 1980 (R 3 19 N) (X 59 (R 3 19 N) (R 3 11 N)))),(600,8,R 8 645420 N),(400,9,R 9 5164535 N),(10000,8,R 3 438 (X 7800 (R 5 1260 N) (X 640 (R 5 1260 N) (X 1540 (R 5 740 N) (R 5 1251 N)))))] 89870000 95990000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T3a_2 : PLift (items tier_T3a 11 [(7000,10,R 4 3509 (X 4800 (R 6 10086 N) (X 980 (R 6 10084 N) (X 210 (R 6 10085 N) (X 38 (R 6 10086 N) (R 6 10021 N)))))),(600,9,R 9 5163950 N),(300,8,R 4 2485 (X 220 (R 4 157 N) (R 4 91 N))),(60,8,R 8 641388 N),(40,9,R 9 5164543 N),(1000,8,R 3 438 (X 780 (R 5 740 N) (X 68 (R 5 1260 N) (X 150 (R 5 1252 N) (R 5 1252 N))))),(700,10,R 3 438 (X 560 (R 7 80687 N) (X 56 (R 7 80687 N) (R 7 80677 N)))),(90,10,R 4 3509 (X 60 (R 6 10086 N) (X 29 (R 6 10086 N) (R 6 9955 N)))),(9,9,R 9 5164543 N),(1,8,R 8 645421 (F [(0,[131,2625,7233,83009,127809]),(1,[130,196]),(2,[129]),(3,[130,1217]),(4,[131,449,706,833,4673]),(5,[132,195]),(6,[133,4545]),(7,[133,5313])])),(40,7,R 7 80139 N),(60,10,R 4 3509 (X 48 (R 6 10086 N) (R 6 10086 N))),(50,8,R 4 2485 (X 38 (R 4 92 N) (X 2 (R 4 157 N) (R 4 153 N)))),(9,9,R 9 5164543 N),(1,8,R 8 645429 (F [(0,[131]),(6,[133,193,449,1985])])),(10,9,R 9 5131190 N),(6,9,R 9 5164526 N),(1,8,R 8 379245 (F [(0,[132]),(6,[131,705]),(14,[135,197,449,17345,104129])])),(1,8,R 8 379254 (F [(0,[131,450,1089,36545]),(6,[132,193,14913,46529])])),(1,9,R 9 5131190 (F [(0,[133,193,706,69569]),(6,[131,833])])),(1,9,R 9 5131117 (F [(0,[131,26945,156225]),(1,[130,194]),(2,[129,833,2369,127937]),(3,[130,705,1985]),(4,[131,2753]),(5,[132,194,13505]),(6,[136,2369]),(7,[134]),(14,[131,193,1217]),(16,[131,449])])),(8,9,R 9 5164542 N),(1,8,R 8 645549 (F [(0,[132,6209,92993]),(3,[130]),(4,[133,449]),(5,[131,196]),(6,[131]),(7,[131,835])])),(1,9,R 9 3066221 (F [(0,[131,705,6849]),(3,[130,449,1217,2369,4673]),(4,[131,194]),(5,[135,705,2625,37569,181313]),(6,[132,193,5057]),(7,[132,195,72257]),(9,[131,1857,18753,28097,205889]),(14,[131])])),(4,9,R 9 5164023 N),(1,9,R 9 5163885 (F [(0,[133,1089]),(6,[131,449,1217,17217]),(14,[132,194,2369])])),(1,9,R 9 3066286 (F [(0,[131]),(6,[135,193,31169])])),(1,9,R 9 5131117 (F [(0,[132,193,833,1473,1985,8129,108737]),(1,[130,1857,4673]),(3,[130,197,450]),(4,[133]),(5,[131,3393]),(6,[131,2625,22337]),(7,[131]),(14,[133,705,24257]),(16,[134,4289,91073])])),(1,6,R 6 0 (F [(0,[131,9665]),(1,[130,194,449]),(2,[129,40385]),(3,[130,1473,12353]),(4,[131,705,1473]),(5,[134,194,24513]),(6,[132]),(7,[132,451,1089,1217,1985,111809]),(8,[130,4289]),(9,[131,449]),(10,[129,196,1089]),(11,[130,101057]),(12,[129,194,43713]),(13,[131,193,3009,11585]),(14,[131,193,450,1857,22977]),(15,[136,193,1089,50369]),(16,[131,5057,8129,23489,208577]),(17,[129,449,12609]),(18,[133,193,705]),(19,[130,1985,2625])])),(1,6,R 6 0 (F [(0,[138,449,42177]),(1,[130,705]),(2,[129,193]),(3,[130,1089,2753,76865]),(4,[132,194,3009,211265]),(5,[131]),(6,[131,193,705]),(7,[131,194,1857]),(8,[130,833,3393]),(9,[133,705]),(10,[129,705,17345]),(11,[130,194]),(12,[129,833]),(13,[132,106817]),(14,[132,1217,4545]),(15,[131,449,27585]),(16,[132,193,83265]),(17,[129,1985]),(18,[131]),(19,[130,193])])),(1,6,R 6 0 (F [(0,[131,194,10049]),(1,[130,3777,4545,83393]),(2,[129,449,5313,8897,9537,255297]),(3,[130,193,127937]),(4,[131,1857,6977,25665]),(5,[132,833,5057,34625]),(6,[133,14529]),(7,[133]),(8,[130,195]),(9,[131,195]),(10,[129,71489]),(11,[130,449,706,9665]),(12,[129,2369,84545]),(13,[131,3905,15425]),(14,[131,833]),(15,[132,6593]),(16,[131,833,16449,19905]),(17,[129,193,705]),(18,[132,449,94913]),(19,[130])])),(600000,8,R 5 22956 (X 590000 (R 3 11 N) (R 3 11 N))),(200000,8,R 3 438 (X 190000 (R 5 1252 N) (X 9900 (R 5 1251 N) (R 5 1260 N)))),(100000,9,R 9 5164023 N),(90000,9,R 9 5131255 N),(9000,9,R 9 5159926 N),(900,9,R 9 5131190 N),(90,9,R 9 5131190 N),(9,9,R 9 3034102 N),(1,9,R 9 5131109 (F [(0,[131,705]),(1,[130,193]),(2,[129,705,1985,4289]),(3,[130]),(4,[131,2625]),(5,[132,193,705,1217]),(6,[133]),(7,[133,36545,143297,151745]),(9,[131,1985,22209,48449,95297])])),(500000,8,R 4 2485 (X 360000 (R 4 156 N) (X 39000 (R 4 157 N) (X 5800 (R 4 157 N) (R 4 156 N))))),(80000,9,R 9 5163958 N),(20000,9,R 9 5164535 N),(100000,9,R 9 5131254 N),(70000,8,R 2 54 (X 58000 (R 6 10021 N) (X 2070 (R 6 10086 N) (R 6 10018 N)))),(6000,8,R 8 641388 N),(4000,10,R 10 41312255 N),(10000,9,R 9 5131190 N),(7000,8,R 4 2485 (X 5900 (R 4 156 N) (X 360 (R 4 157 N) (R 4 92 N)))),(1000,10,R 10 41312255 N),(1000,9,R 9 5131182 N),(700,8,R 3 438 (X 670 (R 5 1260 N) (R 5 1235 N))),(100,10,R 10 41316351 N),(100,9,R 9 5163886 N),(60,8,R 8 641398 N),(20,10,R 10 41316351 N),(10,9,R 9 5163438 N),(7,9,R 9 5164527 N),(1,9,R 9 5163950 (F [(0,[131]),(1,[130,195,1857]),(2,[129,1473,5697])])),(1,9,R 9 5163885 (F [(0,[137]),(1,[130,449]),(2,[129,193,833]),(3,[130]),(4,[132,194]),(5,[131,5697,49217]),(6,[131,193,11073]),(7,[131,195,449,9537]),(8,[130]),(10,[129]),(12,[129,705,12353,33473])])),(1,6,R 6 0 (F [(0,[131,194,449,1473,31425]),(1,[130]),(2,[129,26945,53057]),(3,[130,193]),(4,[131]),(5,[132]),(6,[133]),(7,[133,705,1857,3905]),(8,[130,194]),(9,[131,194]),(10,[129]),(11,[130,1089,13505]),(12,[129,162497]),(13,[131,2625,17345]),(14,[131,1985]),(15,[132,449,4289]),(16,[131,1089]),(17,[129,193,4673]),(18,[132,17729,134337]),(19,[130,833,225729])])),(80000,9,R 9 3034103 N),(10000,9,R 9 5164023 N),(9000,10,R 10 41312254 N),(900,10,R 10 41312190 N),(90,9,R 9 3067383 N),(9,10,R 10 41312190 N),(1,9,R 9 5131053 (F [(0,[131,1089,5313]),(1,[130,193,1985]),(2,[129,2625,2753,12353,16833,35009]),(3,[130,449]),(4,[131]),(5,[132,193,3777]),(6,[133,20033]),(7,[133]),(9,[131]),(12,[129,193,705,31169,103745,120257]),(13,[131,194]),(15,[132,194,11073])])),(50000,8,R 5 22957 (X 38000 (R 3 11 N) (X 1980 (R 3 11 N) (X 920 (R 3 19 N) (R 3 11 N))))),(8000,9,R 9 5164462 N),(2000,9,R 9 5164023 N),(10000,9,R 9 5163958 N),(7000,8,R 4 2485 (X 5800 (R 4 92 N) (X 220 (R 4 157 N) (R 4 92 N)))),(600,8,R 8 645420 N),(400,10,R 10 41316350 N),(1000,9,R 9 5164462 N),(700,8,R 3 374 (X 680 (R 5 1260 N) (R 5 1236 N))),(100,10,R 10 41312255 N),(100,9,R 9 5163438 N),(70,8,R 3 438 (X 68 (R 5 1260 N) (R 5 724 N))),(10,10,R 10 41316351 N)] 95990000 97979980 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T3a_3 : PLift (items tier_T3a 11 [(10,9,R 9 5164398 N),(7,9,R 9 5164030 N),(1,9,R 9 5130597 (F [(0,[131,449,1473,1985,3009,6977,30657]),(1,[130,194,8385]),(2,[129,1089,2369]),(3,[130,3777,227649]),(4,[131,705,1089,4673,16449,223425]),(5,[134,194,92993]),(6,[132,2369]),(7,[132,2625,17345])])),(1,9,R 9 5163885 (F [(0,[136,250305]),(1,[130,705,12737]),(2,[129,193,449,53697]),(3,[130,1217,1473,129729]),(4,[132,197,833,1473,5697,60609]),(5,[131,68417]),(6,[131,193,706]),(7,[131,194,1985]),(8,[130]),(10,[129,705,1217,6465]),(12,[129,3393,6593,158529,231873])])),(1,6,R 6 0 (F [(0,[131,195,1217,99393]),(1,[130,2369,81857]),(2,[129,7233,14657]),(3,[130,193,833,3905]),(4,[131]),(5,[132,33473,99137]),(6,[133,48449]),(7,[133]),(8,[130,194,449]),(9,[131,194]),(10,[129,5057,175425]),(11,[130,705]),(12,[129,449,50369]),(13,[131,451,186689]),(14,[131]),(15,[132,97473]),(16,[131,449,102209]),(17,[129,193,705,1985]),(18,[132]),(19,[130,1089,1217,6593,10433])])),(6000,7,R 7 80685 N),(3000,9,R 9 5164535 N),(900,9,R 9 3066871 N),(90,9,R 9 3066871 N),(9,10,R 10 41316222 N),(1,9,R 9 5163438 (F [(0,[131,705,21185]),(1,[130,193,449]),(2,[129,705]),(3,[130]),(4,[131]),(5,[132,193,705,114113]),(7,[133,449,26177])])),(5000,8,R 6 121197 (X 3800 (R 2 1 N) (X 870 (R 2 2 N) (R 2 1 N)))),(700,7,R 5 15149 (X 660 (R 2 2 N) (R 2 1 N))),(300,9,R 9 5164543 N),(1000,9,R 9 5163950 N),(700,8,R 4 2485 (X 580 (R 4 92 N) (X 26 (R 4 157 N) (R 4 155 N)))),(100,10,R 10 41316351 N),(100,9,R 9 5163950 N),(80,10,R 10 41316351 N),(10,9,R 9 5163438 N),(7,9,R 9 5164030 N),(1,9,R 9 5163365 (F [(0,[131]),(1,[130,194]),(2,[129,8769,56385]),(3,[130,705]),(4,[131,15297]),(5,[134,194,449]),(6,[132,449,1473]),(7,[132,833,11073,13505])])),(1,8,R 8 645493 (F [(0,[135,1857,2753,3009]),(1,[130]),(2,[129,193,101313]),(3,[130,31169]),(4,[132,194,449]),(5,[131,3777]),(6,[131,193]),(7,[131,194,5697,8385]),(8,[130,30657]),(10,[129,449]),(12,[129,706])])),(1,6,R 6 0 (F [(0,[131,194]),(1,[130,833]),(2,[129]),(3,[130,193,449,4673,42177]),(4,[131]),(5,[132,149697]),(6,[133,9665]),(7,[133,705,1217]),(8,[130,195]),(9,[131,196]),(10,[129]),(11,[130,833,1857]),(12,[129,1089,2369,203969]),(13,[131,7233,154689]),(14,[131]),(15,[132,4673,100545]),(16,[131]),(17,[129,193,3393,8897]),(18,[132,1473]),(19,[130,449,3777,56513])])),(600,7,R 7 80677 N),(300,9,R 9 5164015 N),(90,9,R 9 5164015 N),(9,10,R 10 24534974 N),(1,9,R 9 5163885 (F [(0,[131,1217]),(1,[130,193]),(2,[129,1857]),(3,[130,43073,127937]),(4,[131,449,6209]),(5,[132,193,3009,104129]),(6,[133]),(7,[133,52545,54593]),(9,[131,12225,40385])])),(500,8,R 6 121197 (X 390 (R 2 2 N) (X 90 (R 2 2 N) (R 2 1 N)))),(100,9,R 9 5164031 N),(100,9,R 9 5163950 N),(70,8,R 4 2485 (X 58 (R 4 92 N) (X 4 (R 4 157 N) (R 4 155 N)))),(10,10,R 10 41316351 N),(10,9,R 9 5163950 N),(7,9,R 9 5164542 N),(1,9,R 9 5163365 (F [(0,[131,1217,3393]),(1,[130,195,28097,47297,179009]),(2,[129]),(3,[130,5057,11585]),(4,[131,449,705,833,146369]),(5,[135,196]),(6,[132]),(7,[132])])),(1,8,R 8 641397 (F [(0,[134,17729]),(1,[130,705]),(2,[129,193,1473]),(3,[130,449,833]),(4,[132,194]),(5,[131,1217,3009]),(6,[131,193,705,4545]),(7,[131,195]),(8,[130]),(10,[129,705,78657]),(12,[129,1986,3777])])),(1,6,R 6 0 (F [(0,[131,194,833,64833]),(1,[130,449]),(2,[129,9665]),(3,[130,193,2753]),(4,[131,22977,34625]),(5,[132]),(6,[133]),(7,[133,449]),(8,[130,194,14657,40385]),(9,[131,194,450,1473]),(10,[129,11585]),(11,[130,705,6977]),(12,[129,3905,12225,20289]),(13,[131,834,1089]),(14,[131,449]),(15,[132,9665,152897]),(16,[131,1857]),(17,[129,193,449,705,833,36929]),(18,[132,2625,39233]),(19,[130,1473,12225,134337,170049])])),(90,9,R 9 5164543 N),(9,10,R 10 41316286 N),(1,9,R 9 5163877 (F [(0,[131,705,1985,7233,16449,79169]),(1,[130,193]),(2,[129,449,705,833]),(3,[130]),(4,[131,3905,99777]),(5,[132,193,706,10049]),(6,[135]),(7,[134,1217,1473]),(9,[131]),(13,[131,194]),(15,[132,194,2625])])),(30,7,R 7 80164 N),(30,10,R 10 41316351 N),(10,9,R 9 5163950 N),(7,9,R 9 5164535 N),(1,9,R 9 5130605 (F [(0,[131,3905,81857]),(1,[130,194,1089,4673,24897]),(2,[129,833,2369]),(3,[130,705]),(4,[131]),(5,[133,194,6593]),(6,[132,2369]),(7,[132])])),(1,6,R 6 0 (F [(0,[133]),(1,[130,1473]),(2,[129,193]),(3,[130,11585]),(4,[132,195]),(5,[131,449]),(6,[131,193,449]),(7,[131,194,22337,27713]),(8,[130]),(9,[134]),(10,[129,17345,54977]),(11,[130,195,5313,21569]),(12,[129,705,6849]),(13,[132,36929]),(14,[132]),(15,[131,2753]),(16,[132,193,3009,152513]),(17,[129,3009,5057]),(18,[131,6977]),(19,[130,193,833,12737])])),(1,6,R 6 0 (F [(0,[131,196,109377]),(1,[130,1217,2371]),(2,[129]),(3,[130,193]),(4,[131,449,833,43329]),(5,[132,29889]),(6,[136,145089]),(7,[134,705,1089,4545]),(8,[130,194]),(9,[131,194,833,4289,5057,8385,9665]),(10,[129,449,1089]),(11,[130,12353,28353]),(12,[129,3393]),(13,[131,1218,8129]),(14,[131,24257]),(15,[132,1089]),(16,[131]),(17,[129,193]),(18,[132,6209]),(19,[130,6209])])),(8,9,R 9 5164014 N),(1,9,R 9 5130605 (F [(0,[132,194,32193]),(1,[130,449,833]),(2,[129,17729]),(3,[130,193,705,3393,8897,11457,36033]),(4,[133,69953]),(5,[131,1217,24897]),(6,[131,3393]),(7,[131,449]),(9,[132,194,449])])),(1,9,R 9 5163885 (F [(0,[131,449]),(1,[130,193,43713]),(2,[129,1089]),(3,[130,19905]),(4,[131,1089,2625,3009]),(5,[135,193]),(6,[132,833]),(7,[132,4673,16833]),(9,[131,3905]),(13,[131,194,1857]),(15,[134,196,449])])),(5,9,R 9 5164015 N),(1,9,R 9 5163373 (F [(0,[131]),(1,[130,194,449,9665,19649]),(2,[129]),(4,[131,705,2753,29505]),(5,[132,194,97985]),(6,[135,103233]),(7,[134,449,18753,37953,80577])])),(1,6,R 6 0 (F [(0,[132,449,4673,70593]),(1,[130,705]),(2,[129,193]),(3,[130]),(4,[133,194,14529,67137,91457]),(5,[131]),(6,[131,193,705,10689,64577,140993]),(7,[131,194,1089]),(8,[130,833]),(9,[132,707,48449]),(10,[129,705,1089,1473,6465]),(11,[130,194,23489,96705]),(12,[129,833]),(13,[133]),(14,[133]),(15,[131,449,1089,1985]),(16,[134,193,74945]),(17,[129,182849]),(18,[131]),(19,[130,193,6465,62145])])),(1,6,R 6 0 (F [(0,[131,194]),(1,[130,36033]),(2,[129,449,1985,3393,4673]),(3,[130,193,1089]),(4,[131,78657]),(5,[134,833,1857]),(6,[132]),(7,[132]),(8,[130,198,41153]),(9,[131,195,1985]),(10,[129,133569]),(11,[130,449,705,2753]),(12,[129,2369,36545,54593,174017]),(13,[131,2625,17345,24257,186177]),(14,[131,833,4545]),(15,[136,54977]),(16,[131,833]),(17,[129,193,706]),(18,[133,449,3905]),(19,[130,6849])])),(1,6,R 6 0 (F [(0,[140,705,5697]),(1,[130,193,1217,4545,6209,8897,28737]),(2,[129,705,2625,223937]),(3,[130,3777]),(4,[132,36417]),(5,[131,193,705,65345]),(6,[131,1473,141249]),(7,[131]),(8,[130,449]),(9,[133,9537]),(10,[129,193,833,5697,10049]),(11,[130]),(12,[129,193,449]),(13,[132,197,449,1217]),(14,[132,193]),(15,[131,194,19905,108609,165057]),(16,[132,449,2753]),(17,[129,11585,18753]),(18,[131,195,4289,34625]),(19,[130,39233])])),(1,6,R 6 0 (F [(0,[131,1857,2369]),(1,[130]),(2,[129,193]),(3,[130,705,31425,61889]),(4,[131,193,4673]),(5,[132,449,17985,51009,250049]),(6,[133,194,449]),(7,[133,193,833,33345]),(8,[130,1985]),(9,[131,1089,5697,20289]),(10,[129]),(11,[130,193,1473,4289,22593]),(12,[129]),(13,[131,705]),(14,[131]),(15,[132,1473,3777,10433]),(16,[131,194]),(17,[129]),(18,[132,1218,11585]),(19,[130,194,5057])])),(500000,8,R 5 22957 (X 480000 (R 3 11 N) (R 3 19 N))),(100000,8,R 3 374 (X 89000 (R 5 1251 N) (X 10000 (R 5 739 N) (R 5 1260 N)))),(70000,8,R 8 641389 N),(30000,9,R 9 5164031 N),(50000,7,R 5 14628 (X 48000 (R 2 1 N) (R 2 2 N))),(30000,9,R 9 5164031 N),(4000,7,R 1 4 (R 6 9891 N)),(6000,9,R 9 5164535 N),(8000,9,R 9 5164542 N),(1000,9,R 9 5164023 N),(800,9,R 9 5164022 N),(100,9,R 9 5164023 N),(80,9,R 9 5164030 N),(10,9,R 9 5164535 N),(8,9,R 9 5164542 N),(1,8,R 8 383350 (F [(0,[139,194,449]),(1,[130,8129,82497]),(2,[129,79169]),(3,[130,193,11585]),(4,[132,94913]),(5,[131,50369]),(6,[131]),(7,[131,705]),(9,[133,194])])),(1,6,R 6 0 (F [(0,[131,20033]),(1,[130,193]),(2,[129,449,16065]),(3,[130,12737]),(4,[131,834]),(5,[132,193,2753,4289,4673]),(6,[133,1857]),(7,[133,1090]),(8,[130,51009]),(9,[131,833]),(10,[129,193,1089]),(11,[130,449,6849,23873]),(12,[129,193]),(13,[131,194,2369]),(14,[131,193,3777]),(15,[132,195,1089,1217]),(16,[131,14657,30657]),(17,[129]),(18,[132,194,449]),(19,[130,4673,8897])])),(40000,7,R 7 47387 N),(40000,9,R 9 5164543 N),(9000,9,R 9 5164030 N),(900,9,R 9 5164534 N),(90,9,R 9 5164022 N),(9,9,R 9 5164022 N),(1,9,R 9 3066725 (F [(0,[131,8385]),(2,[129,1218]),(3,[130,833]),(4,[131,10689]),(5,[132,193]),(7,[133,1473,3393]),(9,[131,5697]),(13,[131,195,449,1857])])),(8000,9,R 9 5164023 N)] 97979980 98898000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T3a_4 : PLift (items tier_T3a 11 [(900,9,R 9 5164022 N),(90,9,R 9 5164022 N),(9,9,R 9 5164022 N),(1,9,R 9 5163877 (F [(0,[131,449,1857]),(2,[129,6593,20033]),(3,[130,23489]),(4,[131]),(5,[132,193,833,45377]),(7,[133,94785]),(9,[131,3777,5057])])),(800,9,R 9 5164030 N),(90,9,R 9 5164022 N),(9,9,R 9 5164534 N),(1,9,R 9 5163877 (F [(0,[131,62145]),(2,[129,4545]),(3,[130,6977,68033]),(4,[131,450,2753,75969]),(5,[132,193,232385]),(7,[134]),(9,[131,36545,52545])])),(80,9,R 9 5164030 N),(9,9,R 9 5164534 N),(1,9,R 9 5163877 (F [(0,[131]),(2,[129,1985,2625,52545]),(3,[130]),(4,[131]),(5,[135,193,449,1089,3009]),(7,[132,833,65345]),(9,[131,1857,1985])])),(8,9,R 9 5164534 N),(1,8,R 8 645492 (F [(0,[136,1218,8897]),(1,[130,193,4289]),(2,[129]),(3,[130,449,1473,1985]),(4,[132,1473]),(5,[131,193,47553]),(7,[131,1857,2753,32577]),(9,[133,4545,38337]),(17,[129,1089])])),(1,6,R 6 0 (F [(0,[131,238529]),(1,[130,449]),(2,[129,193,154689]),(3,[130]),(4,[131,193,1857,70209]),(5,[132,1217]),(6,[133,194,12353]),(7,[133,193,449,705]),(8,[130,833,3393]),(9,[131,449,108737]),(10,[129]),(11,[130,193]),(12,[129,833,104769]),(13,[131]),(14,[131,449,22209,22977]),(15,[132,8769,23489]),(16,[131,194,8385,37569]),(17,[129,449]),(18,[132,54593]),(19,[130,195,23873,60225,166977])])),(60000,9,R 9 5164030 N),(10000,9,R 9 5164542 N),(9000,10,R 10 41312255 N),(900,9,R 9 5164031 N),(90,9,R 9 5164023 N),(9,10,R 10 41312254 N),(1,9,R 9 5163877 (F [(0,[131,705,833,103617]),(1,[130,193,1217]),(2,[129,705,9537]),(3,[130]),(4,[131,6849]),(5,[132,193,449,706,1473,9665,44865]),(6,[133,449,1089,2625]),(7,[133,5057]),(9,[131]),(13,[131,194,835,1217]),(15,[132,194,1985,6209])])),(2000,7,R 7 78995 N),(6000,9,R 9 5164031 N),(900,9,R 9 5164030 N),(90,9,R 9 5164022 N),(9,9,R 9 5164022 N),(1,9,R 9 3033957 (F [(0,[131,156609]),(2,[129,449]),(3,[130,1985]),(4,[131,9537]),(5,[132,193,8129,10049,18753,22593]),(7,[133,1857,29633]),(9,[131,1217]),(13,[131,194,2625,3905])])),(800,9,R 9 3066871 N),(90,9,R 9 5164022 N),(9,9,R 9 5164022 N),(1,9,R 9 5131109 (F [(0,[131,705]),(2,[129,705,1089,4289,15297]),(3,[130,449]),(4,[131,1089,1857,78785]),(5,[132,193,705,41793]),(7,[134,33345]),(9,[131])])),(80,9,R 9 5164030 N),(9,9,R 9 5164534 N),(1,9,R 9 5131109 (F [(0,[131,10433,44225]),(2,[129,24897]),(3,[130]),(4,[131,449]),(5,[141,193]),(7,[132,1217]),(9,[131,4673,77633])])),(8,9,R 9 5164030 N),(1,8,R 8 383348 (F [(0,[135,705]),(1,[130,193,449]),(2,[129,705,4545,5057,11073]),(3,[130]),(4,[132]),(5,[131,193,705,12609,67265,115905]),(7,[131,449]),(9,[133,449,34625]),(17,[129,449,1217])])),(1,9,R 9 3066798 (F [(0,[131,449]),(1,[130]),(2,[129,193]),(3,[130,705]),(4,[131,193,35649]),(5,[132,833,1857,197313]),(7,[133,193]),(9,[131,2753,6849])])),(2000,7,R 1 4 (R 6 9883 N)),(5000,10,R 3 438 (X 4800 (R 7 80687 N) (R 7 80695 N))),(900,10,R 10 41316350 N),(90,9,R 9 3066879 N),(9,10,R 10 41312254 N),(1,9,R 9 3066733 (F [(0,[131,3393,12225,22593,221633]),(1,[130,193,449,78273]),(2,[129]),(3,[130,1089,1217,4545,6977]),(4,[131,4290]),(5,[132,193]),(6,[133,833,17217]),(7,[133,449]),(9,[131,449,1473]),(13,[131,197]),(15,[132,194])])),(800,9,R 9 5164031 N),(90,9,R 9 5164030 N),(9,9,R 9 5164030 N),(1,9,R 9 5131182 (F [(3,[130,1857]),(4,[131,833]),(5,[132,193,450,11585]),(7,[136,1089,12225])])),(80,9,R 9 5164527 N),(9,9,R 9 5164030 N),(1,9,R 9 5131109 (F [(0,[131,1473]),(2,[129]),(3,[130,5057]),(4,[131]),(5,[134,193,1217,1857,4289]),(7,[132,6209,12609]),(9,[131])])),(8,9,R 9 5164542 N),(1,9,R 9 5163885 (F [(0,[134,1089,1985]),(1,[130,193]),(2,[129]),(3,[130,9537,152385]),(4,[132,449]),(5,[131,193,3905]),(7,[131,7233,52929]),(9,[133])])),(1,6,R 6 0 (F [(0,[131,2369,245313]),(1,[130,833,1089,1217,2625,14913,39489]),(2,[129,193,140993]),(3,[130,449,5313,12737]),(4,[131,193,47297,124865,183105]),(5,[132,91713]),(6,[133,194,51777]),(7,[133,193,705,1985,3777]),(8,[130]),(9,[131]),(10,[129]),(11,[130,193,833]),(12,[129,18753]),(13,[131,1217,3393,5697]),(14,[131,56769]),(15,[132,26177,193217]),(16,[131,194,14273]),(17,[129,12353]),(18,[132]),(19,[130,194,449,1985,66497])])),(700,10,R 3 438 (X 680 (R 7 80175 N) (R 7 80687 N))),(90,10,R 10 41312254 N),(9,10,R 10 41312254 N),(1,9,R 9 3066733 (F [(0,[131,449,705]),(1,[130,193]),(2,[129,705]),(3,[130,2625]),(4,[131,1217,5057,48449]),(5,[132,193,705]),(6,[133,5313]),(7,[133,8129,10433,12737,48065]),(9,[131]),(13,[131,194,1985,2369,24257,202433]),(15,[132,195,449,3905,4545])])),(80,9,R 9 3066879 N),(9,9,R 9 5164030 N),(1,9,R 9 5131109 (F [(0,[131,833,3905]),(2,[129]),(3,[130,35649,222017]),(4,[131]),(5,[133,193]),(7,[132,449]),(9,[131,451,2753,3777]),(13,[131,195,833,5698])])),(8,9,R 9 3066871 N),(1,9,R 9 5163877 (F [(0,[133,705,2753]),(1,[130,193,36929]),(2,[129,450,705,833]),(3,[130,29633,34625]),(4,[132]),(5,[131,193,705,1089]),(6,[131,42177]),(7,[131,1985,69569]),(9,[134]),(13,[132,194,6977])])),(1,6,R 6 0 (F [(0,[131,1089]),(1,[130]),(2,[129,193,47297,150465]),(3,[130,705,1217]),(4,[131,193,28353]),(5,[132]),(6,[135,194]),(7,[134,193]),(8,[130,449]),(9,[131]),(10,[129,1217]),(11,[130,193,11073]),(12,[129,452]),(13,[131,449,705]),(14,[131,21569]),(15,[132,47553]),(16,[131,194,449,17217]),(17,[129,1985,70977,75969,77633]),(18,[132]),(19,[130,195,833])])),(60,9,R 9 5164014 N),(10,9,R 9 5164015 N),(8,9,R 9 5164022 N),(1,9,R 9 3066733 (F [(0,[133,195,1473,38337]),(1,[130,2369,3393]),(2,[129,65985]),(3,[130,193,65217]),(4,[132,449,833,3777,8897]),(5,[131]),(6,[131,171329]),(7,[131,705,69953]),(9,[134,194,833]),(12,[129]),(13,[132,5697,58049])])),(1,6,R 6 0 (F [(0,[131,17985]),(1,[130,193]),(2,[129,13505]),(3,[130,449,833,1473,2753]),(4,[131,1473,2625]),(5,[132,193,75585]),(6,[136,36929]),(7,[134]),(8,[130]),(9,[131,53697,99777]),(10,[129,193]),(11,[130,1217]),(12,[129,193,1089,1217,2625,8385]),(13,[131,194,3905,157889]),(14,[131,193,13505]),(15,[132,194,12609]),(16,[131,20289,22209]),(17,[129]),(18,[132,194,95937]),(19,[130,449,41793])])),(8,10,R 10 41312254 N),(1,6,R 6 0 (F [(0,[132,449,15425]),(1,[130,193,1857]),(2,[129,2625]),(3,[130,1089]),(4,[133]),(5,[131,193]),(6,[131,833,89537]),(7,[131,3009,17985]),(8,[130,3905]),(9,[132]),(10,[129,193,29505,176193]),(11,[130]),(12,[129,193,705,95937]),(13,[133,194,10689]),(14,[133,193]),(15,[131,195,449]),(16,[136,1985,4289]),(17,[129,14657,76865]),(18,[131,194,833,1217]),(19,[130])])),(1,6,R 6 0 (F [(0,[131,4545]),(1,[130]),(2,[129,193,449,833]),(3,[130,3777,12353]),(4,[131,193,1217,108353]),(5,[135,10049,134337,150209]),(6,[132,196,16449]),(7,[132,193,705,8769,25665,218433]),(8,[130,4289]),(9,[131]),(10,[129,1985]),(11,[130,193,449,213953]),(12,[129,7233]),(13,[131]),(14,[131,1857]),(15,[134]),(16,[131,195,51777]),(17,[129,69953]),(18,[133,449,1985]),(19,[130,194,3393])])),(6,9,R 9 5131262 N),(1,9,R 9 5131117 (F [(0,[132,194]),(1,[130]),(2,[129,450]),(3,[130,193]),(4,[133,106049]),(5,[131,833,1217,225857]),(6,[131]),(7,[131]),(9,[132,195,8897,15425]),(12,[129,1089,2369,12737]),(13,[133,1857])])),(1,6,R 6 0 (F [(0,[131,705]),(1,[130,193]),(2,[129,705,1089]),(3,[130,4673,25665]),(4,[131,1089,40385,61889,76353]),(5,[134,193,705,7234,234945]),(6,[132,3777]),(7,[132]),(8,[130,449,1985]),(9,[131]),(10,[129,193,833,6209,6465]),(11,[130]),(12,[129,193,450]),(13,[131,195,449,6849]),(14,[131,193]),(15,[136,194,1857,4673]),(16,[131,449,3009,5697,6209]),(17,[129,3009,127169]),(18,[133,195,22337,25409,52929]),(19,[130,6465])])),(1,6,R 6 0 (F [(0,[137,2369,5057,5313,51009]),(1,[130,29633]),(2,[129,193]),(3,[130,705,13505,205377,212673]),(4,[132,193]),(5,[131,449]),(6,[131,194,449]),(7,[131,193,833,12737,24897]),(8,[130]),(9,[133]),(10,[129,1857,215873]),(11,[130,193,1217,1985,10689]),(12,[129,1217]),(13,[132,706,6209]),(14,[132,1089]),(15,[131]),(16,[132,194]),(17,[129]),(18,[131,1089,17217]),(19,[130,194,8129,36033])])),(1,6,R 6 0 (F [(0,[131,193]),(1,[130,14529]),(2,[129,1473,43073]),(3,[130,193]),(4,[131,449]),(5,[132]),(6,[133,1217,3905]),(7,[133,52673,89537,171969]),(8,[130,193]),(9,[131,193,122433]),(10,[129,449,73793]),(11,[130,143553]),(12,[129,706,147905]),(13,[131,1473,2753]),(14,[131,2625]),(15,[132,833,7233,11457]),(16,[131,77889]),(17,[129,193,3905]),(18,[132,3393]),(19,[130,1089,2753])]))] 98898000 99000000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T3a_5 : PLift (items tier_T3a 11 [(300000,8,R 5 22884 (X 198000 (R 3 19 N) (X 10200 (R 3 19 N) (R 3 11 N)))),(60000,8,R 8 645484 N),(40000,9,R 9 5164014 N),(100000,8,R 4 2485 (X 94000 (R 4 157 N) (R 4 157 N))),(60000,9,R 9 5131255 N),(10000,8,R 8 645420 N),(8000,8,R 3 374 (X 7800 (R 5 1260 N) (R 5 1252 N))),(2000,9,R 9 5164543 N),(10000,8,R 3 374 (X 9600 (R 5 1252 N) (R 5 1252 N))),(7000,9,R 9 5164031 N),(600,8,R 8 645548 N),(400,9,R 9 5164535 N),(1000,8,R 4 2485 (X 960 (R 4 156 N) (R 4 157 N))),(700,9,R 9 5164023 N),(60,8,R 8 645484 N),(40,9,R 9 5164031 N),(100,8,R 3 374 (X 98 (R 5 1260 N) (R 5 1260 N))),(70,9,R 9 5164023 N),(9,9,R 9 5164543 N),(1,9,R 9 5163885 (F [(0,[131,449,1473,7233]),(1,[130,195,705,46529]),(2,[129]),(3,[130,12737,51777]),(4,[131,12353,18753]),(6,[136,705,48449])])),(10,9,R 9 5164022 N),(6,9,R 9 5164022 N),(1,9,R 9 5163885 (F [(0,[132,193,1217]),(1,[130,1473,3905,43073]),(3,[130,194]),(4,[133,2369,28097]),(6,[131,449,4545,55233])])),(1,9,R 9 5163950 (F [(0,[131]),(1,[130,194,202433]),(2,[129,240705]),(3,[130]),(6,[132,256065])])),(1,9,R 9 3066733 (F [(0,[141]),(1,[130,1857]),(2,[129,193,23873]),(3,[130,449,2625,43329]),(4,[132,196]),(5,[131,833,1089]),(6,[131,193]),(7,[131,194,2369,5697,30657,56129]),(8,[130,65217,165825]),(14,[132,834]),(16,[132,193,833,3393,38465])])),(1,6,R 6 0 (F [(0,[131,195,1089]),(1,[130,449]),(2,[129]),(3,[130,193,4289]),(4,[131,92993,110273]),(5,[132,12225,12738,52673]),(6,[133]),(7,[133,449,12353]),(8,[130,194,705]),(9,[131,194,449,43073]),(10,[129,833]),(11,[130,1217]),(12,[129,1217,146753]),(13,[131,36929,234177]),(14,[131,449,705,1857,6977]),(15,[132,1985]),(16,[131,3009,34625,42177,47553]),(17,[129,193,449,3009]),(18,[132,51905,70209]),(19,[130])])),(90000,9,R 9 5164535 N),(9000,9,R 9 5164526 N),(900,9,R 9 5163958 N),(90,9,R 9 3066806 N),(9,9,R 9 3066870 N),(1,9,R 9 5163885 (F [(0,[131]),(1,[130,193,10689]),(2,[129,35649]),(3,[130,29889,194625]),(4,[131,449,14529,154305,208193]),(5,[132,193]),(6,[133,833,12737,41153,119873]),(7,[133])])),(50000,8,R 5 22957 (X 39000 (R 3 19 N) (X 7700 (R 3 19 N) (R 3 11 N)))),(6000,7,R 5 15149 (X 5900 (R 2 1 N) (R 2 2 N))),(4000,9,R 9 5164031 N),(10000,9,R 9 5164454 N),(6000,8,R 8 645501 N),(2000,10,R 10 41316351 N),(1000,9,R 9 5164398 N),(400,7,R 1 5 (R 6 10083 N)),(400,10,R 10 41312255 N),(100,9,R 9 5163886 N),(80,10,R 10 41312255 N),(10,9,R 9 5163886 N),(8,10,R 10 41316351 N),(1,8,R 8 641397 (F [(0,[136,449,5697]),(1,[130]),(2,[129,193,1473,5057,11457]),(3,[130,21185]),(4,[132,194]),(5,[131,32577]),(6,[131,193]),(7,[131,194,833,1090,3905]),(8,[130,1217]),(10,[129,1089,5697]),(12,[129,705])])),(1,6,R 6 0 (F [(0,[131,194,2625]),(1,[130,6977,14657]),(2,[129,449]),(3,[130,193,1089,2753]),(4,[131]),(5,[132]),(6,[133,4289,4673,5313]),(7,[133,705,92865]),(8,[130,195]),(9,[131,196,1473,5697]),(10,[129,39233]),(11,[130,449,5057]),(12,[129,59969]),(13,[131,212417]),(14,[131,8129,231873]),(15,[132,833]),(16,[131,6465,6593,17217]),(17,[129,193,1217,2369]),(18,[132,449,24897]),(19,[130,1473,11585])])),(9000,9,R 9 3066871 N),(900,9,R 9 3066863 N),(90,9,R 9 3067390 N),(9,10,R 10 41312182 N),(1,9,R 9 5163885 (F [(0,[131,12353,23873]),(1,[130,193,1473,60609]),(2,[129,833,1985]),(3,[130,450,3777,92993]),(4,[131,2753]),(5,[132,193,2369,29505]),(6,[133,220737]),(7,[133,14657,22337]),(9,[131,1857,1985])])),(2000,7,R 1 4 (R 6 10011 N)),(4000,9,R 9 5131255 N),(1000,9,R 9 5163949 N),(800,10,R 10 41312254 N),(100,9,R 9 5163886 N),(80,10,R 10 41312254 N),(10,9,R 9 5163886 N),(8,10,R 10 41312254 N),(1,8,R 8 645485 (F [(0,[135,834,1089,2625]),(1,[130]),(2,[129,193,18113,174785]),(3,[130]),(4,[132,194]),(5,[131,449]),(6,[131,193,449]),(7,[131,195]),(8,[130]),(10,[129,1474,6465]),(12,[129,1217])])),(1,6,R 6 0 (F [(0,[131,194,1857]),(1,[130,1089,3393,4289,11073,152897]),(2,[129]),(3,[130,193,16833]),(4,[131,449,26817,60993]),(5,[132]),(6,[133,1217,232769]),(7,[133]),(8,[130,194,705,1985,2625]),(9,[131,194,31169]),(10,[129,449,3777,52545]),(11,[130,2753]),(12,[129]),(13,[131]),(14,[131,706]),(15,[132]),(16,[131,92097]),(17,[129,193,8769]),(18,[132]),(19,[130,11457,20289])])),(900,9,R 9 5164022 N),(90,9,R 9 3066878 N),(9,10,R 10 41312182 N),(1,9,R 9 3066733 (F [(0,[131,833]),(1,[130,193]),(2,[129,8769]),(3,[130,1473]),(4,[131,1473,1857]),(5,[132,193,449,12737]),(6,[133,449,26945,52545,82497]),(7,[133,2753]),(9,[131])])),(600,9,R 9 5164023 N),(100,9,R 9 5163949 N),(80,10,R 10 41312254 N),(10,9,R 9 5131118 N),(8,10,R 10 41312254 N),(1,8,R 8 645549 (F [(0,[134,54593,67905,110273]),(1,[130]),(2,[129,193,27585]),(3,[130,32577]),(4,[132,195,449,133185]),(5,[131,20289]),(6,[131,193]),(7,[131,194,2369,88385]),(8,[130,8897,78273]),(10,[129,449]),(12,[129,705,39617])])),(1,6,R 6 0 (F [(0,[131,196]),(1,[130,833]),(2,[129]),(3,[130,193,451,1217]),(4,[131]),(5,[132,1089,3777,6593,11073,22337]),(6,[133,15297]),(7,[133,705,87105]),(8,[130,194,155969]),(9,[131,194]),(10,[129,1217]),(11,[130,833]),(12,[129,11457]),(13,[131,2753,31425]),(14,[131]),(15,[132,2625,5697,12609]),(16,[131,14529,95553]),(17,[129,193]),(18,[132,143169]),(19,[130,450,2753])])),(90,9,R 9 3066870 N),(9,10,R 10 41312182 N),(1,9,R 9 5131117 (F [(0,[131,449]),(1,[130,193,149697]),(2,[129,1857]),(3,[130,8897,13505,36033,96705]),(4,[131,43713]),(5,[132,193,834,5057]),(6,[135,1218,8385]),(7,[134,8129]),(9,[131,9665])])),(60,9,R 9 5131255 N),(10,9,R 9 5163949 N),(8,10,R 10 41312254 N),(1,8,R 8 645485 (F [(0,[133,3009,63425]),(1,[130]),(2,[129,193]),(3,[130,6849]),(4,[132,194]),(5,[131,5057,10689]),(6,[131,193,1473,3777,22209]),(7,[131,194,1217,12737]),(8,[130,449,1089,69569]),(10,[129,833,12225]),(12,[129,449,11457,16065])])),(1,6,R 6 0 (F [(0,[131,194,19649,50369]),(1,[130]),(2,[129,18113]),(3,[130,193]),(4,[131]),(5,[132,449,20033]),(6,[136,449,14529]),(7,[134,833]),(8,[130,196,705]),(9,[131,195]),(10,[129]),(11,[130,1473,14657,100289,193473]),(12,[129,8129,58049]),(13,[131,2625,17345]),(14,[131,705,1217]),(15,[132,1473,6977,40385,252353]),(16,[131]),(17,[129,193,2369]),(18,[132]),(19,[130])])),(9,10,R 10 41312246 N)] 99000000 99799989 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T3a_6 : PLift (items tier_T3a 11 [(1,9,R 9 3066733 (F [(0,[131,7233]),(1,[130,193,449,1985]),(2,[129,12609,45377]),(3,[130,1217]),(4,[131,4289]),(5,[135,193,2369,3905]),(6,[132]),(7,[132,449,26945]),(9,[131,449,6849,14913])])),(6,9,R 9 5131255 N),(1,8,R 8 645484 (F [(0,[132,67137]),(1,[130,449,8129,61889]),(2,[129,193,833,4289,25665]),(3,[130,2625]),(4,[133,194]),(5,[131,21569]),(6,[131,193]),(7,[131,197,450]),(8,[130,30657]),(10,[129]),(12,[129,705,8385,18113]),(14,[133,450,10049]),(16,[134,193,1473,2369])])),(1,6,R 6 0 (F [(0,[131,194,449,74433]),(1,[130,106817,153153]),(2,[129,2753]),(3,[130,193,5697]),(4,[131]),(5,[134]),(6,[132,3009,104129]),(7,[132,705,1218]),(8,[130,194,5313]),(9,[131,194,4673,26817]),(10,[129]),(11,[130,213057]),(12,[129,48065]),(13,[131,1090]),(14,[131]),(15,[136,449,3905,24897,150209]),(16,[131,6465]),(17,[129,193,12225,109377]),(18,[133]),(19,[130,833])])),(1,6,R 6 0 (F [(0,[137]),(1,[130,193]),(2,[129,449,3009]),(3,[130]),(4,[132,833,6209]),(5,[131,193,1857,187329]),(6,[131]),(7,[131]),(8,[130,5057,63425]),(9,[133,833,28737]),(10,[129,193]),(11,[130,449,1089,16833]),(12,[129,193,29505]),(13,[132,194,2369]),(14,[132,193,1217]),(15,[131,195,202817]),(16,[132,1089]),(17,[129,19905]),(18,[131,194,449,58305]),(19,[130])])),(1,6,R 6 0 (F [(0,[131,2753]),(1,[130]),(2,[129,193]),(3,[130,833]),(4,[131,193]),(5,[132,40385]),(6,[133,195,2625]),(7,[133,193]),(8,[130,449,24513]),(9,[131]),(10,[129,1473]),(11,[130,193,5313,183105]),(12,[129,449,1089,1985]),(13,[131,449,5697]),(14,[131]),(15,[132]),(16,[131,195,449,705]),(17,[129,3393,3777]),(18,[132]),(19,[130,194,705,10689,22209])])),(40000,7,R 7 47396 N),(30000,9,R 9 5164022 N),(9000,9,R 9 3066879 N),(900,9,R 9 3066878 N),(90,9,R 9 3067382 N),(9,9,R 9 3034103 N),(1,9,R 9 5163886 (F [(0,[131,1217,133313]),(1,[130,193,449,18753,29505]),(2,[129,41409]),(3,[130,8385]),(4,[131]),(5,[132,193,20289]),(7,[133,449,10433,92097,121665])])),(8000,9,R 9 5164022 N),(600,7,R 7 80164 N),(400,9,R 9 5164543 N),(800,9,R 9 5164014 N),(100,9,R 9 5164543 N),(60,7,R 7 47909 N),(30,10,R 10 41316351 N),(8,9,R 9 5163958 N),(1,8,R 8 645421 (F [(0,[135,2753]),(1,[130,193,1857,7233]),(2,[129,1089,145473]),(3,[130,833,6209]),(4,[132,1089,14529]),(5,[131,193,26817]),(7,[131]),(9,[133,1217,6465,20033]),(17,[129])])),(1,9,R 9 5163949 (F [(0,[131,833]),(1,[130,108353,173249]),(2,[129,193]),(3,[130]),(4,[131,193,32577]),(5,[132,449]),(7,[133,193,705,4545,36929,147777]),(9,[131,14657])])),(7000,9,R 9 5164031 N),(900,9,R 9 5131255 N),(90,9,R 9 3066863 N),(9,10,R 10 41316278 N),(1,9,R 9 5163885 (F [(0,[131,6849]),(1,[130,193]),(2,[129,12225,28353]),(3,[130]),(4,[131,4673,64833]),(5,[132,193,23873,62529]),(6,[133,1089,17985,38337,69825]),(7,[133,833,1217,1985]),(9,[131,12353])])),(800,9,R 9 5164022 N),(100,9,R 9 5164031 N),(20,7,R 7 79122 N),(70,10,R 10 41312255 N),(9,10,R 10 41312255 N),(1,9,R 9 5163949 (F [(0,[131,1217,3393]),(1,[130,4673]),(2,[129,193,450,6849,71489,181953]),(3,[130,1089,11457,81729]),(4,[131,193,29889]),(5,[132,25665,102977]),(7,[133,193]),(9,[131,2625])])),(700,9,R 9 5131255 N),(90,9,R 9 5131255 N),(9,10,R 10 41316342 N),(1,9,R 9 5163885 (F [(0,[131,102465]),(1,[130,193]),(2,[129]),(3,[130]),(4,[131,833]),(5,[132,193,449]),(6,[133,450]),(7,[133]),(9,[131,833,156225])])),(80,9,R 9 5164014 N),(10,9,R 9 5164031 N),(8,9,R 9 5163958 N),(1,8,R 8 641389 (F [(0,[133]),(1,[130,193,6593,10689,24257,81729]),(2,[129]),(3,[130]),(4,[132,449]),(5,[131,193,8385]),(7,[131]),(9,[134,1473,4289,6977]),(17,[129])])),(1,9,R 9 3066286 (F [(0,[131,1473,70977]),(1,[130,833,3777,6977]),(2,[129,193,10689,41025]),(3,[130,449]),(4,[131,193,1985,208577]),(5,[132]),(7,[134,193,706,1089,1217]),(9,[131,52929])])),(70,9,R 9 5164023 N),(9,10,R 10 41312255 N),(1,9,R 9 5131117 (F [(0,[131]),(1,[130,193,1217]),(2,[129,451,834,2625]),(3,[130,8897]),(4,[131,150209]),(5,[132,193,16065]),(6,[139,27585]),(7,[134]),(9,[131,35009,257729]),(13,[131,194,1217,163137])])),(8,9,R 9 5164014 N),(1,9,R 9 5163373 (F [(0,[132]),(1,[130,193]),(2,[129]),(3,[130,59457]),(4,[133,3905]),(5,[131,193,449,1217]),(6,[131,449,1089,5697,45377,106433]),(7,[131,833,3777,84929]),(9,[132])])),(1,6,R 6 0 (F [(0,[131]),(1,[130,8897]),(2,[129,193,1474,66113]),(3,[130,6209,44225]),(4,[131,193,450,27713]),(5,[135,5313]),(6,[132,194]),(7,[132,193,212033]),(8,[130,1089,1985]),(9,[131,161345]),(10,[129,450,21185]),(11,[130,193,2369]),(12,[129]),(13,[131,1473,2753,22977]),(14,[131]),(15,[134,833]),(16,[131,194,706,70209]),(17,[129,1089,16449]),(18,[133]),(19,[130,194,705,2753])])),(7,10,R 10 41316351 N),(1,6,R 6 0 (F [(0,[131]),(1,[130,193,48705]),(2,[129,43329]),(3,[130,449,166977]),(4,[131,44865,219713]),(5,[134,193,1089]),(6,[132]),(7,[132]),(8,[130,3009]),(9,[131,6465,7233]),(10,[129,193]),(11,[130,22337]),(12,[129,193,706]),(13,[131,194,8769]),(14,[131,193,25665]),(15,[137,194]),(16,[131]),(17,[129]),(18,[133,194,3009]),(19,[130,449,14273])])),(1,6,R 6 0 (F [(0,[136,1089,11585]),(1,[130,449,1217]),(2,[129,193,3777]),(3,[130]),(4,[132,193]),(5,[131,69953]),(6,[131,194,1857,2625]),(7,[131,193,449,705,1473,6977]),(8,[130,833,9665]),(9,[133,449,112577]),(10,[129,2753,24513]),(11,[130,193]),(12,[129,833]),(13,[132,1217,29633,41409,70209]),(14,[132,449,5057,119105]),(15,[131,65985]),(16,[132,194]),(17,[129,449,4545]),(18,[131,39617,81857]),(19,[130,196,71489])])),(1,6,R 6 0 (F [(0,[131,193,449]),(1,[130,1089]),(2,[129,3905,5057]),(3,[130,193]),(4,[131]),(5,[132,833,1473]),(6,[133]),(7,[133,16065,28737]),(8,[130,193,1473,54849]),(9,[131,193,6209,143169]),(10,[129]),(11,[130]),(12,[129]),(13,[131,3393,12225]),(14,[131,833,165057]),(15,[132,450,22593]),(16,[131,833,4289]),(17,[129,193]),(18,[132,1217,56769]),(19,[130,2625])])),(20000,7,R 7 80165 N),(20000,9,R 9 5164534 N),(10000,8,R 5 22893 (X 9600 (R 3 19 N) (X 390 (R 3 11 N) (R 3 19 N)))),(7000,9,R 9 5164023 N),(900,8,R 3 438 (X 780 (R 5 740 N) (X 36 (R 5 1260 N) (R 5 1243 N)))),(100,9,R 9 5164031 N),(1000,8,R 3 374 (X 980 (R 5 1260 N) (R 5 1252 N))),(700,9,R 9 5131255 N),(90,9,R 9 5164022 N),(10,9,R 9 5164543 N),(100,9,R 9 5163958 N),(70,9,R 9 5164023 N),(9,9,R 9 5164543 N),(1,9,R 9 5163438 (F [(0,[131]),(1,[130,194]),(2,[129,1858,78273]),(6,[136])])),(10,9,R 9 5164526 N),(6,9,R 9 5131254 N),(1,9,R 9 5131182 (F [(0,[132,193,449]),(1,[130]),(6,[131])])),(1,8,R 8 645501 (F [(0,[131,7233,14273,25409,79937]),(1,[130,195,3010]),(2,[129,449,62913,68033]),(3,[130,2753,114369]),(4,[131,705,109377]),(6,[132]),(8,[130])])),(1,6,R 6 0 (F [(0,[137,1473,1985]),(1,[130,705,834,2625]),(2,[129,193,111425,127937]),(3,[130,3905]),(4,[132,194,32193]),(5,[131,5313]),(6,[131,193,705,1089]),(7,[131,195]),(8,[130,449,4673]),(9,[133,705]),(10,[129,705,8897]),(11,[130,194,833]),(12,[129,449,2369]),(13,[132,449]),(14,[132,3777,14657]),(15,[131]),(16,[132,193,449,108737]),(17,[129,115265]),(18,[131,5697]),(19,[130,193,26945])])),(1,6,R 6 0 (F [(0,[131,194,42305]),(1,[130]),(2,[129,136769]),(3,[130,193,1473]),(4,[131,1473,37569]),(5,[132,449]),(6,[133,449,833,1857]),(7,[133,1985,255297]),(8,[130,194,1089,3393]),(9,[131,194,3009]),(10,[129]),(11,[130,705,66497]),(12,[129,8129]),(13,[131,6465]),(14,[131]),(15,[132,5697]),(16,[131,3777]),(17,[129,193,705,1089,2625]),(18,[132,833]),(19,[130,1985])])),(9000,9,R 9 3066870 N),(900,9,R 9 5163510 N),(90,9,R 9 5163510 N),(9,10,R 10 41308086 N),(1,9,R 9 5163877 (F [(0,[131,449,705]),(1,[130,193,58817]),(2,[129,705,15425]),(3,[130]),(4,[131,833]),(5,[132,193,705]),(6,[133]),(7,[133,79937]),(9,[131,833,261825])])),(6000,9,R 9 5164543 N)] 99799989 99976000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T3a_7 : PLift (items tier_T3a 11 [(1000,9,R 9 5163949 N),(400,7,R 7 80676 N),(400,10,R 10 41312255 N),(100,9,R 9 5163886 N),(80,10,R 10 41312255 N),(10,9,R 9 5163886 N),(7,9,R 9 5164030 N),(1,9,R 9 3066733 (F [(0,[131,14657,199617]),(1,[130,194,2625]),(2,[129,2369,64577]),(4,[131,450,8769]),(5,[134,194]),(6,[132,2369,6209]),(7,[132,1089,4673,6465])])),(1,8,R 8 645429 (F [(0,[135,43713,59457,78785]),(1,[130,3009]),(2,[129,193]),(3,[130,449,1089]),(4,[132,195,97985]),(5,[131,72257,191937,236225]),(6,[131,193,1473,6465]),(7,[131,194]),(8,[130,833,12737,172097,229953]),(10,[129,22209,39233]),(12,[129,705,833,6465])])),(1,6,R 6 0 (F [(0,[131,196]),(1,[130,449,2369,147009]),(2,[129,48065]),(3,[130,193,6465,22593]),(4,[131]),(5,[132,833,32577]),(6,[133,6593]),(7,[133,449,705,127553]),(8,[130,194]),(9,[131,194,449,8129,67137,95297]),(10,[129]),(11,[130,1473]),(12,[129]),(13,[131,5697,75969]),(14,[131,449,833,8897,11073]),(15,[132,1217,1473]),(16,[131,833,180417]),(17,[129,193,449,41793]),(18,[132]),(19,[130,5313,6849,28353])])),(900,9,R 9 5164022 N),(90,9,R 9 3066878 N),(9,10,R 10 41312182 N),(1,9,R 9 5163885 (F [(0,[131]),(1,[130,193,1857]),(2,[129,3777,5057]),(3,[130,449,6977]),(4,[131,251457]),(5,[132,193,4546,6465,261825]),(6,[133]),(7,[133]),(9,[131,2753,26177])])),(600,9,R 9 5164031 N),(100,9,R 9 5131181 N),(80,10,R 10 41312255 N),(10,9,R 9 5163886 N),(8,10,R 10 41312255 N),(1,8,R 8 645429 (F [(0,[134,3777]),(1,[130,449,705,1217]),(2,[129,193]),(3,[130,32193]),(4,[132,194,51009]),(5,[131,1857]),(6,[131,193,705,833,11073]),(7,[131,194,449,26817]),(8,[130]),(10,[129,705,2625,6465,11457]),(12,[129,3905,60225])])),(1,6,R 6 0 (F [(0,[131,194,449]),(1,[130]),(2,[129,833,1473]),(3,[130,193]),(4,[131,16065,18113]),(5,[132]),(6,[133,22977,24257]),(7,[133,1089,33345]),(8,[130,196]),(9,[131,195]),(10,[129,1089]),(11,[130,705]),(12,[129,1985,6849,10433]),(13,[131,1473,227009]),(14,[131]),(15,[132,449,1090]),(16,[131]),(17,[129,193,706,2369,18753]),(18,[132,1217,30657,48449,58049]),(19,[130,29633])])),(90,9,R 9 5163510 N),(9,10,R 10 41312182 N),(1,9,R 9 3066733 (F [(0,[131,705,14529]),(1,[130,193,1089]),(2,[129,705,180417]),(3,[130,7233]),(4,[131,227649]),(5,[132,193,705]),(6,[135]),(7,[134,833]),(9,[131])])),(60,9,R 9 5164023 N),(10,9,R 9 5163949 N),(8,10,R 10 41312255 N),(1,8,R 8 645429 (F [(0,[133]),(1,[130]),(2,[129,193]),(3,[130,19649,52673]),(4,[132,194,449,4673,17217]),(5,[131,1217,3393,138305]),(6,[131,193,14273,194625]),(7,[131,196]),(8,[130]),(10,[129,449,2753]),(12,[129,707,1089,1858,2369,4545])])),(1,6,R 6 0 (F [(0,[131,194,5313,26817]),(1,[130,833,1473]),(2,[129,1089,34625]),(3,[130,193,449,3777,46529]),(4,[131,1089]),(5,[132]),(6,[138]),(7,[134,705,221249]),(8,[130,194]),(9,[131,194,4545]),(10,[129]),(11,[130,833,58305]),(12,[129,110273]),(13,[131,4289]),(14,[131,3009,183105]),(15,[132]),(16,[131,6465,7233]),(17,[129,193,6977,32577]),(18,[132]),(19,[130,449])])),(9,10,R 10 41312126 N),(1,9,R 9 5163885 (F [(0,[131]),(1,[130,193]),(2,[129,449,1857,115265]),(3,[130]),(4,[131]),(5,[135,193]),(6,[132,2626]),(7,[132]),(9,[131,1089,6465,83649])])),(6,9,R 9 5164023 N),(1,8,R 8 383341 (F [(0,[132,1217]),(1,[130,705,182465]),(2,[129,193,450,1089]),(3,[130]),(4,[133,195,833,1089,12353,173633]),(5,[131]),(6,[131,193,705]),(7,[131,194]),(8,[130]),(10,[129,705]),(12,[129,5057]),(14,[133,5313]),(16,[134,193,2625])])),(1,6,R 6 0 (F [(0,[131,195,2625,2753,6593,163137]),(1,[130,2369,5697,18113]),(2,[129]),(3,[130,193,833,235329]),(4,[131,202817]),(5,[134,1217]),(6,[132,154689]),(7,[132,3393,22593]),(8,[130,194,449]),(9,[131,194,3777]),(10,[129,1473]),(11,[130,705]),(12,[129,450]),(13,[131,449,5057,6465]),(14,[131,1089]),(15,[137,1985]),(16,[131,449,4289,6977,9665,103617]),(17,[129,193,705]),(18,[133,1089,41153]),(19,[130,1857,16449])])),(1,6,R 6 0 (F [(0,[136,705,833,7233]),(1,[130,193,73665]),(2,[129,705,1985,6849]),(3,[130,1857]),(4,[132,9537]),(5,[131,193,449,705,24897]),(6,[131,449]),(7,[131,112193]),(8,[130,2625,4289]),(9,[133,1985,16065]),(10,[129,193]),(11,[130,218433]),(12,[129,193,14657,77889]),(13,[132,194,833]),(14,[132,193,6465,8385]),(15,[131,194]),(16,[132]),(17,[129,833,4673,9665]),(18,[131,194,150465]),(19,[130,1089,9665])])),(1,6,R 6 0 (F [(0,[131]),(1,[130]),(2,[129,193,46017,141249]),(3,[130,705]),(4,[131,193,449,5313,14913]),(5,[132,1089,24257]),(6,[133,194,1473,5697]),(7,[133,193]),(8,[130]),(9,[131]),(10,[129,449]),(11,[130,193,1218,6465]),(12,[129,1217,83265]),(13,[131,705]),(14,[131,3777]),(15,[132,2753]),(16,[131,194]),(17,[129]),(18,[132,12353]),(19,[130,195])])),(7000,9,R 9 3066870 N),(900,9,R 9 5164030 N),(90,9,R 9 3066878 N),(9,9,R 9 3066359 N),(1,9,R 9 3066733 (F [(0,[131,3777]),(1,[130,193]),(2,[129,6465,52929]),(3,[130]),(4,[131,206657]),(5,[132,193,449]),(6,[133,450,1217]),(7,[133,220737]),(9,[131])])),(800,9,R 9 5164014 N),(100,9,R 9 5164031 N),(90,10,R 10 41316351 N),(9,10,R 10 41316351 N),(1,9,R 9 5131181 (F [(0,[131,5057]),(1,[130]),(2,[129,193,1473,255297]),(3,[130]),(4,[131,193]),(5,[132]),(7,[133,193,705,833,21569]),(9,[131,1089,9537])])),(700,9,R 9 3066870 N),(90,9,R 9 3066863 N),(9,10,R 10 41312246 N),(1,9,R 9 5163885 (F [(0,[131,705]),(1,[130,193,8385,15297]),(2,[129,705,2753]),(3,[130,833,1217,13505,18753,104769]),(4,[131,449,1985]),(5,[132,193,705,2369,36033]),(6,[133,1089,71873]),(7,[133,28737,46017]),(9,[131])])),(80,9,R 9 5164014 N),(10,9,R 9 5164031 N),(8,9,R 9 3066862 N),(1,8,R 8 645485 (F [(0,[133,705,1473,36033]),(1,[130,193,833,5057,12737]),(2,[129,705]),(3,[130,449,1089]),(4,[132,199745]),(5,[131,193,705]),(7,[131]),(9,[134]),(17,[129,2753,3393,6977,20033,41153])])),(1,9,R 9 5164461 (F [(0,[131,37953]),(1,[130,450]),(2,[129,193]),(3,[130,705,1473,6977]),(4,[131,193,1474]),(5,[132,4673]),(7,[134,193,449,2625,3905,9665,12609]),(9,[131,449])])),(70,9,R 9 5163510 N),(9,10,R 10 41316222 N),(1,9,R 9 3066725 (F [(0,[131,1089,1857]),(1,[130,193,2753,138305]),(2,[129,9665]),(3,[130,3393]),(4,[131,4545,4673]),(5,[132,193,47553]),(6,[135,3393,6977]),(7,[134]),(9,[131]),(13,[131,195,451,35649,155073])])),(8,9,R 9 5164014 N),(1,9,R 9 5163885 (F [(0,[132,6593]),(1,[130,193,1985,8129]),(2,[129,1473,3393]),(3,[130]),(4,[133,449]),(5,[131,193]),(7,[131]),(9,[132,6465,92865])])),(1,9,R 9 5163438 (F [(0,[131]),(1,[130,833,25665]),(2,[129,193,41409]),(3,[130,449,1217,1985,16833]),(4,[131,193]),(5,[137,13505]),(7,[132,193,705]),(9,[131,1473,5057,97985])])),(7,9,R 9 5164015 N),(1,9,R 9 3066733 (F [(0,[131,705,10049,38849]),(1,[130,193,450,1089]),(2,[129,705]),(3,[130,9537]),(4,[131]),(5,[134,193,705,15297]),(6,[132]),(7,[132,449,1217,1473,11585]),(9,[131,449,127809]),(13,[131,194])])),(1,6,R 6 0 (F [(0,[135,451]),(1,[130]),(2,[129,193]),(3,[130,706,38337]),(4,[132,193,3777,47297]),(5,[131,833,1473,10433,20289,51777]),(6,[131,195]),(7,[131,193,12225]),(8,[130,1473]),(9,[133]),(10,[129,7233,183105]),(11,[130,193,3905,6465]),(12,[129,1985]),(13,[132,705,1857,199745]),(14,[132,833,1217,6849,11457,84545]),(15,[131,449,2625]),(16,[132,196,833]),(17,[129,96705]),(18,[131]),(19,[130,194,192705])])),(1,6,R 6 0 (F [(0,[131,193,3009]),(1,[130]),(2,[129,449]),(3,[130,193]),(4,[131]),(5,[132,199617]),(6,[133,2753,4545,9537]),(7,[133,1089,24513]),(8,[130,193]),(9,[131,193,2369,6593,53697,83393]),(10,[129,833,1089,6465,59457,154305]),(11,[130,449,3009]),(12,[129,705]),(13,[131]),(14,[131]),(15,[132,1089,1857]),(16,[131,1473]),(17,[129,193,4673,26945]),(18,[132,449,2369]),(19,[130,6465])])),(4000,9,R 9 3066878 N),(1000,8,R 6 121197 (X 990 (R 2 2 N) (R 2 2 N))),(700,9,R 9 5164022 N),(100,9,R 9 5164031 N),(100,9,R 9 5163438 N),(60,9,R 9 5163950 N),(20,10,R 10 41312255 N),(10,9,R 9 5163950 N),(7,9,R 9 5164031 N),(1,9,R 9 5131182 (F [(0,[131,449,1089]),(1,[130,194,6593]),(2,[129,833,1857,4545]),(6,[132])])),(1,9,R 9 3066725 (F [(0,[136,5313]),(1,[130,1089,6465,21185]),(2,[129,193,449]),(3,[130,60993,121665]),(4,[132,194]),(5,[131]),(6,[131,193,1217,63425]),(7,[131,194]),(8,[130]),(14,[132,1473]),(16,[132,193,3905,4545])])),(1,6,R 6 0 (F [(0,[131,194]),(1,[130,2753,3009,29249]),(2,[129,17217,120129]),(3,[130,193,14273]),(4,[131,833,1985,10433]),(5,[132]),(6,[133,7233]),(7,[133,3905]),(8,[130,199,449,705,1857]),(9,[131,195,833,1217,23489]),(10,[129,8897]),(11,[130]),(12,[129,449,2369]),(13,[131,449,4673]),(14,[131,705,47297]),(15,[132,8769]),(16,[131,449,1217,6849,38849,92609]),(17,[129,193]),(18,[132]),(19,[130])]))] 99976000 99996000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T3a_8 : PLift (items tier_T3a 11 [(900,9,R 9 3066862 N),(90,9,R 9 5163958 N),(9,10,R 10 41312118 N),(1,9,R 9 5163877 (F [(0,[131,97473,124737]),(1,[130,193,1473,78657]),(2,[129,450,39617]),(3,[130,9665,36417]),(4,[131,70209]),(5,[132,193,1089,102465]),(6,[133]),(7,[133,3009]),(9,[131,6209,16449])])),(600,9,R 9 5164031 N),(100,9,R 9 5163949 N),(80,10,R 10 41312255 N),(10,9,R 9 5163886 N),(8,10,R 10 41312255 N),(1,8,R 8 645429 (F [(0,[134]),(1,[130,5057]),(2,[129,193,13505,81857]),(3,[130,1217,8129]),(4,[132,194]),(5,[131,834,1089,1985,18753,30657]),(6,[131,193]),(7,[131,198,3009,6209,240705]),(8,[130,452,41153]),(10,[129,1217]),(12,[129,449,705])])),(1,6,R 6 0 (F [(0,[131,194,1089,1219,2753,17729]),(1,[130]),(2,[129]),(3,[130,193,12353,32577]),(4,[131]),(5,[132,449]),(6,[133,450,5697]),(7,[133,705]),(8,[130,194]),(9,[131,194,250817]),(10,[129,833,1473,65345]),(11,[130]),(12,[129,4545]),(13,[131,1858,23873]),(14,[131]),(15,[132]),(16,[131]),(17,[129,193]),(18,[132]),(19,[130,1217,39489])])),(90,9,R 9 3066870 N),(9,10,R 10 41312246 N),(1,9,R 9 3066733 (F [(0,[131,833,16834]),(1,[130,193,3905,48065]),(2,[129]),(3,[130,449,8385,121665]),(4,[131]),(5,[132,193,2625,14913]),(6,[138]),(7,[134]),(9,[131,1217])])),(60,9,R 9 5164023 N),(10,9,R 9 5163949 N),(8,10,R 10 41312255 N),(1,8,R 8 645429 (F [(0,[133,449]),(1,[130,21569,174017]),(2,[129,193,1985]),(3,[130,1857,68033]),(4,[132,195,28353]),(5,[131]),(6,[131,193]),(7,[131,194,1473,91457]),(8,[130,37569]),(10,[129,4673,6465,8769]),(12,[129,3009,52545])])),(1,6,R 6 0 (F [(0,[131,195]),(1,[130,2369]),(2,[129,450,127937]),(3,[130,193,4289,7233,12737]),(4,[131]),(5,[132,1473,2753]),(6,[135,6209]),(7,[134]),(8,[130,194,705,833,1473]),(9,[131,194,5313]),(10,[129,83265]),(11,[130,449,22593]),(12,[129,833,9665]),(13,[131,1089]),(14,[131,705,17985]),(15,[132]),(16,[131,8897]),(17,[129,193,8385,177089]),(18,[132,449]),(19,[130,3393])])),(9,10,R 10 41312126 N),(1,9,R 9 3066733 (F [(0,[131,1217,3009,62529]),(1,[130,193,8129,229313]),(2,[129,17730,23873,111809]),(3,[130,833]),(4,[131,450]),(5,[138,193,34625]),(6,[132,1857]),(7,[132,1089,6977]),(9,[131])])),(6,9,R 9 5164023 N),(1,8,R 8 383341 (F [(0,[132,2625,26817]),(1,[130]),(2,[129,193,17985]),(3,[130,22337]),(4,[133,194,449]),(5,[131,195905]),(6,[131,193,6465,59969]),(7,[131,194,1217,1857,15425]),(8,[130,18113]),(10,[129,449,20289,37953]),(12,[129,705,1985,6465]),(14,[133]),(16,[134,193,11073])])),(1,6,R 6 0 (F [(0,[131,194,8385]),(1,[130,833]),(2,[129,3777]),(3,[130,193,449,6465,205377,235073]),(4,[131,1857,6849]),(5,[134]),(6,[132,2753]),(7,[132,705,92097]),(8,[130,195,2625,9665,22209,27585]),(9,[131,195,214209]),(10,[129,9537]),(11,[130,833,1089]),(12,[129,2369,8769,180417,223937]),(13,[131]),(14,[131,1217]),(15,[135,15297,44865]),(16,[131,1089]),(17,[129,193,12737,16065]),(18,[133,37953]),(19,[130,449,3905])])),(1,6,R 6 0 (F [(0,[135]),(1,[130,193,449]),(2,[129,1857,6465]),(3,[130]),(4,[132,8897,15425]),(5,[131,193,3393]),(6,[131,833,1985]),(7,[131,449]),(8,[130,6465]),(9,[133,449,6977]),(10,[129,193]),(11,[130,6209]),(12,[129,193,1089,1473]),(13,[132,195,25665]),(14,[132,193,449,167489]),(15,[131,194,10049,24897]),(16,[132,53057]),(17,[129,449,21185,26945]),(18,[131,195,834]),(19,[130])])),(1,6,R 6 0 (F [(0,[131,449,2369]),(1,[130,6977]),(2,[129,193,834,1089,115265,206145]),(3,[130,127937]),(4,[131,193,1089,8769]),(5,[132,12737,19649]),(6,[133,194]),(7,[133,193,4673,20289]),(8,[130]),(9,[131]),(10,[129]),(11,[130,193]),(12,[129,11585]),(13,[131,1985,3777]),(14,[131,1473,12225,48705,239297]),(15,[132,450,23873]),(16,[131,194,706,62145]),(17,[129,1473,51777,70977,155073]),(18,[132,1857,236865]),(19,[130,194,705])])),(700,9,R 9 5164014 N),(90,9,R 9 3066878 N),(9,9,R 9 3034103 N),(1,9,R 9 3066733 (F [(0,[131,1473,8769,14273]),(1,[130,193,14529]),(2,[129,11585,30657]),(3,[130,199745]),(4,[131,110913]),(5,[132,193,833,41025]),(6,[133,18753,24513]),(7,[133,6849]),(9,[131,1857,22337])])),(80,9,R 9 3066862 N),(10,9,R 9 5164031 N),(8,9,R 9 5163502 N),(1,8,R 8 645421 (F [(0,[133,2625]),(1,[130,193,5313,26945]),(2,[129]),(3,[130,14273,16065,23489,77889]),(4,[132,833]),(5,[131,193,449,6593,74433]),(7,[131,1473,14529]),(9,[137,833,3905,10433,96705]),(17,[129,1217])])),(1,9,R 9 5163949 (F [(0,[131,99393]),(1,[130,13505,22209]),(2,[129,193]),(3,[130,833]),(4,[131,193,449,3009]),(5,[132,1473,3393,11457]),(7,[136,193,705]),(9,[131])])),(70,9,R 9 5164014 N),(9,10,R 10 41312126 N),(1,9,R 9 5163885 (F [(0,[131,449]),(1,[130,193,17729]),(2,[129,4545]),(3,[130,1985,111425]),(4,[131,2753,4289,91073,195137]),(5,[132,193,5057]),(6,[134,1089,234945]),(7,[135]),(9,[131,6977,67137])])),(8,9,R 9 3066862 N),(1,9,R 9 5131117 (F [(0,[132,73793]),(1,[130,193,1217]),(2,[129]),(3,[130]),(4,[133]),(5,[131,193,1089,119105]),(7,[131,3905,5313]),(9,[132])])),(1,9,R 9 5164398 (F [(0,[131,1089]),(1,[130,2625,21569,59969,123585]),(2,[129,193]),(3,[130,3393,78785]),(4,[131,193,833,16449]),(5,[134,450,15425]),(7,[132,193,10433,17729]),(9,[131,833,8897])])),(7,9,R 9 5164015 N),(1,9,R 9 3066221 (F [(0,[131]),(1,[130,193,3905]),(2,[129,70977]),(3,[130]),(4,[131,449]),(5,[135,193,1217,6209,6465,89537]),(6,[132,1473,33345]),(7,[132,1985]),(9,[131,211137]),(13,[131,196,6593,8385])])),(1,6,R 6 0 (F [(0,[134,1857,2369,42305,140993]),(1,[130,833]),(2,[129,193,3393]),(3,[130,449,2753,6849]),(4,[132,193,122433]),(5,[131,12225,56129]),(6,[131,194]),(7,[131,193,707,37953]),(8,[130,7233]),(9,[133,2625]),(10,[129,6593]),(11,[130,193,834,1473]),(12,[129]),(13,[132]),(14,[132,103617]),(15,[131,1474,6465,11457,83649]),(16,[132,194,3777]),(17,[129,1985,6465]),(18,[131]),(19,[130,194,449,3009,5313])])),(1,6,R 6 0 (F [(0,[131,193]),(1,[130,449,4289,8769]),(2,[129]),(3,[130,193]),(4,[131]),(5,[132]),(6,[133,833,4673]),(7,[133,449,91329]),(8,[130,193,5057]),(9,[131,193,450]),(10,[129]),(11,[130,1217,1857,26177]),(12,[129,1217,28737]),(13,[131,1089]),(14,[131,449,158273]),(15,[132,8897]),(16,[131]),(17,[129,193,449]),(18,[132,833,1473]),(19,[130])])),(400,9,R 9 5164022 N),(100,8,R 6 121197 (X 99 (R 2 1 N) (R 2 2 N))),(60,9,R 9 5163438 N),(20,9,R 9 5164031 N),(10,9,R 9 5163438 N),(7,9,R 9 5164023 N),(1,9,R 9 5163942 (F [(0,[131,12353]),(1,[130,194,10689]),(2,[129,1089,118209]),(6,[132,833,32577])])),(1,9,R 9 3066725 (F [(0,[135,4289,4545]),(1,[130,705,1473,1985,15297]),(2,[129,193,833,10689]),(3,[130]),(4,[132,195,1217,84929]),(5,[131,449]),(6,[131,193,449,705,16065]),(7,[131,194,2369,3905]),(8,[130,8385]),(14,[132,1089,18113]),(16,[132,193,179265])])),(1,6,R 6 0 (F [(0,[131,195]),(1,[130]),(2,[129,1217,67265]),(3,[130,193,1985]),(4,[131,449]),(5,[132]),(6,[133]),(7,[133]),(8,[130,194]),(9,[131,194]),(10,[129,449,1857,39617]),(11,[130,705]),(12,[129,184769]),(13,[131]),(14,[131]),(15,[132]),(16,[131,29505]),(17,[129,193,705,6977,8897]),(18,[132,47297,82625]),(19,[130,833,1089,22337])])),(90,9,R 9 3066862 N),(9,10,R 10 41312118 N),(1,9,R 9 5163877 (F [(0,[131,705,1217,3393,35009,132033]),(1,[130,193,450,10433,26177,163265]),(2,[129,705,1089]),(3,[130]),(4,[131,1089]),(5,[132,193,705,2753,60609]),(6,[134]),(7,[138,449]),(9,[131,449])])),(60,9,R 9 5131263 N),(10,9,R 9 5163949 N),(8,10,R 10 41316351 N),(1,8,R 8 641397 (F [(0,[133]),(1,[130,833]),(2,[129,193,449,48065]),(3,[130]),(4,[132,194]),(5,[131,10433,181569]),(6,[131,193,1089]),(7,[131,194]),(8,[130,1985,3009,3905,5313,216897]),(10,[129]),(12,[129,705,1218,4673,8769,80577])])),(1,6,R 6 0 (F [(0,[131,194]),(1,[130]),(2,[129,14657,16065,32577,109377]),(3,[130,193,22209,36929]),(4,[131]),(5,[132,1857]),(6,[134,833,1217,1473]),(7,[135,705]),(8,[130,195,449,1089]),(9,[131,195,3393,46017]),(10,[129,3777]),(11,[130,1985,23489]),(12,[129,449]),(13,[131,450,56385]),(14,[131,8385]),(15,[132,2753,12225,18113,172097]),(16,[131,449]),(17,[129,193,1089,2369,9665,24257,29633]),(18,[132,833,2625]),(19,[130,9665])])),(9,10,R 10 41312126 N),(1,9,R 9 5163885 (F [(0,[131,26177]),(1,[130,193,1089]),(2,[129,1217,212673]),(3,[130,449,1473,2625]),(4,[131,1473]),(5,[134,193,2369,3009]),(6,[132,3905,6977]),(7,[132,833,93377]),(9,[131])])),(6,9,R 9 5164535 N),(1,8,R 8 383341 (F [(0,[132]),(1,[130,705]),(2,[129,193,1857]),(3,[130,449,833]),(4,[133,194,2753,48449]),(5,[131,1473,15297]),(6,[131,193,705,1985]),(7,[131,195,28353]),(8,[130,1089,1473,81857]),(10,[129,705,6465,135105]),(12,[129]),(14,[133,7233]),(16,[136,193,2369])])),(1,6,R 6 0 (F [(0,[131,194,833]),(1,[130,450]),(2,[129]),(3,[130,193,94145]),(4,[131,150849]),(5,[135,14529]),(6,[132,4545]),(7,[132,449,8129]),(8,[130,194,10433]),(9,[131,194,449]),(10,[129]),(11,[130,705,1217]),(12,[129,1217]),(13,[131,833,1985]),(14,[131,449,11073]),(15,[134,2625,5057]),(16,[131,1473,20289]),(17,[129,193,450,705,833]),(18,[133,1858]),(19,[130,3009])])),(1,6,R 6 0 (F [(0,[134,450,705]),(1,[130,193]),(2,[129,705]),(3,[130,24897]),(4,[132]),(5,[131,193,705]),(6,[131,1217,14657]),(7,[131,71873]),(8,[130,1857,3777,12225,14529,21569]),(9,[133,4673]),(10,[129,193,31425,82625]),(11,[130,2753]),(12,[129,193,82113]),(13,[132,194,1089,2370,3393,36033]),(14,[132,193]),(15,[131,196,449,6593,12353,70977]),(16,[132,34625,60225]),(17,[129]),(18,[131,194,8129]),(19,[130,83265])])),(1,6,R 6 0 (F [(0,[131,3777,4289]),(1,[130]),(2,[129,193,449,11073]),(3,[130,706]),(4,[131,193]),(5,[132,16833]),(6,[133,195,6849]),(7,[133,193]),(8,[130,833]),(9,[131,1217,67265]),(10,[129]),(11,[130,193,449,1089]),(12,[129,833,29889]),(13,[131,705]),(14,[131,16065]),(15,[132]),(16,[131,196,1089,1217,2625,2753,17345]),(17,[129,1857]),(18,[132,449,43329]),(19,[130,194,92097])])),(70,9,R 9 3066862 N),(9,9,R 9 5164015 N),(1,9,R 9 3066733 (F [(0,[131]),(1,[130,193,1857]),(2,[129]),(3,[130,12609]),(4,[131,449,16065]),(5,[132,193]),(6,[133]),(7,[133]),(9,[131,1089,1473])])),(8,9,R 9 3066862 N),(1,8,R 8 645485 (F [(0,[132,833,10049,46017]),(1,[130,193,449]),(2,[129,28737,79169]),(3,[130,1217,140993]),(4,[137]),(5,[131,193,1473]),(7,[131,449]),(9,[132,449,5313,14529]),(17,[129,449,833])])),(1,9,R 9 5163886 (F [(0,[131,449,1217,227009]),(1,[130]),(2,[129,193,3009,28353]),(3,[130]),(4,[131,193,28737,147777,257217]),(5,[133,1089,23489]),(7,[132,193,705,5057,38465,255297]),(9,[131,7233,212673])])),(7,9,R 9 5164542 N),(1,9,R 9 3066221 (F [(0,[131,705,1857,15425]),(1,[130,193,1474,20033]),(2,[129,449,706,833]),(3,[130,3009,6593]),(4,[131]),(5,[133,193,705]),(6,[132,1089]),(7,[132,4673,16065,22209,62913]),(9,[131,2753]),(13,[131,194,10049,14529])])),(1,6,R 6 0 (F [(0,[133,120257]),(1,[130]),(2,[129,193]),(3,[130,705,239297]),(4,[132,193]),(5,[131]),(6,[131,194,6977,16833]),(7,[131,193]),(8,[130,449,1089]),(9,[134,43713]),(10,[129,20289,84929]),(11,[130,193,1857]),(12,[129,449,2753,3777,91329,126273]),(13,[132,449,705]),(14,[132]),(15,[131,22593,23489]),(16,[132,194,449]),(17,[129,1089,167745]),(18,[131]),(19,[130,195,833,4545,10689])])),(1,6,R 6 0 (F [(0,[131,193,5313,16065]),(1,[130]),(2,[129,3394,5697]),(3,[130,193,6209]),(4,[131,835,21569]),(5,[132,449,53697]),(6,[135,449]),(7,[134]),(8,[130,193]),(9,[131,193,833,12609,18113]),(10,[129]),(11,[130,46529]),(12,[129,705]),(13,[131,97473]),(14,[131,3905]),(15,[132,1985]),(16,[131,11073,184257]),(17,[129,193]),(18,[132]),(19,[130])])),(40,9,R 9 5164014 N)] 99996000 99999940 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert11_T3a_9 : PLift (items tier_T3a 11 [(10,8,R 8 645493 N),(7,9,R 9 5164023 N),(1,9,R 9 5131246 (F [(0,[131,1985]),(1,[130,195,1217])])),(1,9,R 9 3066725 (F [(0,[134,1089]),(1,[130,449,4673,8769]),(2,[129,193,10049]),(3,[130]),(4,[132,194,102849]),(5,[131]),(6,[131,193]),(7,[131,195,449,833,1985]),(8,[130,8897,146753]),(14,[132,449,2753,6209]),(16,[132,193,1473,1857,6849])])),(1,6,R 6 0 (F [(0,[131,194,449]),(1,[130,1089,25409]),(2,[129]),(3,[130,193]),(4,[131,1217,215745]),(5,[132,3393]),(6,[133,19649,33473]),(7,[133]),(8,[130,194,705]),(9,[131,194,1857]),(10,[129,4545,94145]),(11,[130,6593]),(12,[129,1857]),(13,[131]),(14,[131,705,12609,14273]),(15,[132,452,833]),(16,[131,14657,28353]),(17,[129,193,1985]),(18,[132,3777,5697]),(19,[130])])),(9,9,R 9 3066878 N),(1,9,R 9 5163373 (F [(0,[131,103617]),(1,[130,193,52929]),(2,[129]),(3,[130,10049,12738,257345]),(4,[131,1857,2625,3777]),(5,[133,193,450,833,4289]),(6,[132,449,1217]),(7,[132]),(9,[131])])),(6,9,R 9 5131263 N),(1,8,R 8 645485 (F [(0,[132,3777]),(1,[130,1089,1217,36417]),(2,[129,193]),(3,[130]),(4,[134,196,10049]),(5,[131,449]),(6,[131,193,449,16449]),(7,[131,194,6849,19649]),(8,[130]),(10,[129,1857,71489]),(12,[129,705,1473,24257]),(14,[135,1985]),(16,[133,193])])),(1,6,R 6 0 (F [(0,[131,195,4673,6209]),(1,[130,2369,5313]),(2,[129]),(3,[130,193,15425]),(4,[131,449,833]),(5,[133,3009,52673]),(6,[132,58817]),(7,[132,705,23489]),(8,[130,194,18113]),(9,[131,194,833,44225]),(10,[129,449]),(11,[130]),(12,[129,8897]),(13,[131,2625,17345,22593,203969]),(14,[131,1473,106817]),(15,[133,3393,47553]),(16,[131,6465]),(17,[129,193,1473,126273]),(18,[137,1217]),(19,[130])])),(1,6,R 6 0 (F [(0,[133]),(1,[130,193]),(2,[129,2625,3905,4673,8769,127937]),(3,[130,449,835,29633,224705]),(4,[132,1217]),(5,[131,193]),(6,[131,133697]),(7,[131,1089,3393,4545]),(8,[130]),(9,[134]),(10,[129,193,1089,28737]),(11,[130]),(12,[129,193]),(13,[132,194]),(14,[132,193,28097,48449]),(15,[131,194,1089,8385,49217,51905]),(16,[132,5313]),(17,[129]),(18,[131,194]),(19,[130,449,1857])])),(1,6,R 6 0 (F [(0,[131,833,6593]),(1,[130,449,226497]),(2,[129,193,1217]),(3,[130,1090,1857,5314,27713]),(4,[131,193]),(5,[132]),(6,[136,194]),(7,[134,193,449,1473,67905,195137]),(8,[130,9537]),(9,[131,450]),(10,[129]),(11,[130,193]),(12,[129]),(13,[131,833,3009]),(14,[131,449]),(15,[132,28737]),(16,[131,194,705,173249]),(17,[129,449,833]),(18,[132,19905]),(19,[130,195,705])])),(7,9,R 9 3066878 N),(1,9,R 9 5163885 (F [(0,[131,449,9665]),(1,[130,193]),(2,[129,7233,152513]),(3,[130,2753]),(4,[131]),(5,[132,193]),(6,[134,835,48065,60609]),(7,[136,71489]),(9,[131,6465])])),(1,6,R 6 0 (F [(0,[132,1985,8129]),(1,[130]),(2,[129,193,450,833,1089,5697]),(3,[130]),(4,[133,193,1089,145985]),(5,[131]),(6,[131,195,1217,3777,10689,158273]),(7,[131,193,705]),(8,[130,132033]),(9,[132,1857,32577]),(10,[129]),(11,[130,193,449]),(12,[129,1857,23489]),(13,[133]),(14,[133]),(15,[131,241857]),(16,[136,195,58305]),(17,[129]),(18,[131,449,1475]),(19,[130,194])])),(1,6,R 6 0 (F [(0,[131,193]),(1,[130,1473]),(2,[129,11457,29505]),(3,[130,193,4289]),(4,[131]),(5,[135,5697,12737]),(6,[132]),(7,[132,1985]),(8,[130,193,449,12225]),(9,[131,193,1217,2369]),(10,[129]),(11,[130,9665]),(12,[129,450,3905]),(13,[131,449,39617,106049,111425]),(14,[131,1089,2625,22209]),(15,[134]),(16,[131,449,1217,3393,8129]),(17,[129,193,14913,56129]),(18,[133,1089,2369]),(19,[130,833,1985])])),(4,9,R 9 3066870 N),(1,9,R 9 5164470 (F [(0,[133,450]),(1,[130,705,3009]),(2,[129,193]),(6,[131,193,705,18113])])),(1,6,R 6 0 (F [(0,[131,194,1473]),(1,[130,1217,1857]),(2,[129,449,221249]),(3,[130,193,8385]),(4,[131]),(5,[132,834,9537]),(6,[135]),(7,[134,1089]),(8,[130,195,1985,237377]),(9,[131,197]),(10,[129,1089]),(11,[130,449,705,4673]),(12,[129,2369]),(13,[131,1217,6465]),(14,[131,833,27713]),(15,[132,1089]),(16,[131,833,23873]),(17,[129,193,705]),(18,[132,449]),(19,[130])])),(1,6,R 6 0 (F [(0,[132,706]),(1,[130,193,52545,84929]),(2,[129,705,34625]),(3,[130,1089,1473,3393,6209]),(4,[133,1473]),(5,[131,193,705,14913]),(6,[131,3393,5057]),(7,[131]),(8,[130,449]),(9,[132,3009,3905,4289]),(10,[129,193,833]),(11,[130,1985,48065]),(12,[129,193,449]),(13,[133,195,449,149697]),(14,[133,193,1857,4545,6465]),(15,[131,194]),(16,[134,449,10049]),(17,[129]),(18,[131,196,1217]),(19,[130,8129])])),(1,6,R 6 0 (F [(0,[131,2369]),(1,[130,4545]),(2,[129,193]),(3,[130,705]),(4,[131,193,1217,87489]),(5,[134,449]),(6,[132,194,449,2625,60993,162497]),(7,[132,193,833,1857]),(8,[130]),(9,[131]),(10,[129]),(11,[130,193,6465]),(12,[129,4673,123585]),(13,[131,705]),(14,[131]),(15,[136,59457]),(16,[131,194]),(17,[129,5697,6593]),(18,[133,54849]),(19,[130,194])])),(1,6,R 6 0 (F [(0,[138,193,12609,23873,28353]),(1,[130,2753]),(2,[129,1217]),(3,[130,193,5057,127937]),(4,[132,450,1857,1985,3393,171329]),(5,[131]),(6,[131]),(7,[131,218433]),(8,[130,193,6849,10689]),(9,[133,193,1089,3777,62529,68033]),(10,[129,451,6465]),(11,[130,5697]),(12,[129,705]),(13,[132]),(14,[132]),(15,[131,833,96705]),(16,[132]),(17,[129,193,45377]),(18,[131]),(19,[130,2625,6465])])),(1,6,R 6 0 (F [(0,[131,7233]),(1,[]),(2,[]),(3,[130,449,22977,23489]),(4,[131]),(5,[132,193,1985,19905]),(6,[133,1089,88385]),(7,[133,705]),(8,[130,1217,26817]),(9,[131]),(10,[129,193,10689]),(11,[130,833]),(12,[129,193,1473,3009]),(13,[131,193,16833,52929]),(14,[131,197,5313]),(15,[132,193,3009,25409]),(16,[131]),(17,[129,6210,8129]),(18,[132,193,4545,46913]),(19,[130,449])]))] 99999940 100000000 = true) := ⟨by decide +kernel⟩
theorem cov9_T1 : Cov tier_T1 9 1000 (10 ^ (9 - 2)) := (items_sound valid_T1 bnds_T1 _ _ _ cert9_T1_0.down)
theorem cov9_T2b : Cov tier_T2b 9 100 (10 ^ (9 - 3)) := (items_sound valid_T2b bnds_T2b _ _ _ cert9_T2b_0.down)
theorem cov9_T2a : Cov tier_T2a 9 100 (10 ^ (9 - 3)) := (items_sound valid_T2a bnds_T2a _ _ _ cert9_T2a_0.down)
theorem cov9_T3b : Cov tier_T3b 9 100 (10 ^ (9 - 3)) := (items_sound valid_T3b bnds_T3b _ _ _ cert9_T3b_0.down)
theorem cov9_T3a : Cov tier_T3a 9 100 (10 ^ (9 - 3)) := (items_sound valid_T3a bnds_T3a _ _ _ cert9_T3a_0.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert9_T3a_1.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert9_T3a_2.down)
theorem cov10_T1 : Cov tier_T1 10 1000 (10 ^ (10 - 2)) := (items_sound valid_T1 bnds_T1 _ _ _ cert10_T1_0.down)
theorem cov10_T2b : Cov tier_T2b 10 100 (10 ^ (10 - 3)) := (items_sound valid_T2b bnds_T2b _ _ _ cert10_T2b_0.down)
theorem cov10_T2a : Cov tier_T2a 10 100 (10 ^ (10 - 3)) := (items_sound valid_T2a bnds_T2a _ _ _ cert10_T2a_0.down)
theorem cov10_T3b : Cov tier_T3b 10 100 (10 ^ (10 - 3)) := (items_sound valid_T3b bnds_T3b _ _ _ cert10_T3b_0.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert10_T3b_1.down)
theorem cov10_T3a : Cov tier_T3a 10 100 (10 ^ (10 - 3)) := (items_sound valid_T3a bnds_T3a _ _ _ cert10_T3a_0.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert10_T3a_1.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert10_T3a_2.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert10_T3a_3.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert10_T3a_4.down)
theorem cov11_T1 : Cov tier_T1 11 1000 (10 ^ (11 - 2)) := (items_sound valid_T1 bnds_T1 _ _ _ cert11_T1_0.down) |>.join (items_sound valid_T1 bnds_T1 _ _ _ cert11_T1_1.down)
theorem cov11_T2b : Cov tier_T2b 11 100 (10 ^ (11 - 3)) := (items_sound valid_T2b bnds_T2b _ _ _ cert11_T2b_0.down)
theorem cov11_T2a : Cov tier_T2a 11 100 (10 ^ (11 - 3)) := (items_sound valid_T2a bnds_T2a _ _ _ cert11_T2a_0.down)
theorem cov11_T3b : Cov tier_T3b 11 100 (10 ^ (11 - 3)) := (items_sound valid_T3b bnds_T3b _ _ _ cert11_T3b_0.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert11_T3b_1.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert11_T3b_2.down) |>.join (items_sound valid_T3b bnds_T3b _ _ _ cert11_T3b_3.down)
theorem cov11_T3a : Cov tier_T3a 11 100 (10 ^ (11 - 3)) := (items_sound valid_T3a bnds_T3a _ _ _ cert11_T3a_0.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert11_T3a_1.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert11_T3a_2.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert11_T3a_3.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert11_T3a_4.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert11_T3a_5.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert11_T3a_6.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert11_T3a_7.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert11_T3a_8.down) |>.join (items_sound valid_T3a bnds_T3a _ _ _ cert11_T3a_9.down)
end A093C
open A093C
theorem OMA.solution : OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R2.H2 := by
  intro K h1 h2
  interval_cases K
  · exact record_of_cov (by norm_num) (by norm_num) cov9_T1 cov9_T2b cov9_T2a cov9_T3b cov9_T3a
  · exact record_of_cov (by norm_num) (by norm_num) cov10_T1 cov10_T2b cov10_T2a cov10_T3b cov10_T3a
  · exact record_of_cov (by norm_num) (by norm_num) cov11_T1 cov11_T2b cov11_T2a cov11_T3b cov11_T3a
