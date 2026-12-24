import OMAReductions.R_oeis_a179812_R1

-- Step oeis-a179812.R1.H2: hypothesis H2 of reduction oeis-a179812.R1
-- Finite certificate. Write a nonsquare x as r*r + t with 1 <= t <= 2r (r = isqrt x, 10 <= r <= 999).
-- From g0 = ceil(x^7 (2r^2+t) / (2r)) >= isqrt(x^15), three Newton steps and a -1 correction give s;
-- the kernel checks s*s + C <= x^15 < (s+1)^2, which forces s = Nat.sqrt (x^15).

namespace OMA.A179812H2

def st (y g : ℕ) : ℕ := (g + y / g) / 2

def fin (y s : ℕ) : Bool :=
  Nat.ble (s * s + 30037885135088) y && Nat.blt y ((s + 1) * (s + 1))

def fix (y g : ℕ) : ℕ := cond (Nat.blt y (g * g)) (g - 1) g

def chk2 (y g : ℕ) : Bool := fin y (fix y (st y (st y (st y g))))

def chk1 (x r t : ℕ) : Bool :=
  chk2 (x ^ 15) ((x ^ 7 * (2 * r * r + t) + 2 * r - 1) / (2 * r))

def leaf (r t : ℕ) : Bool :=
  Nat.beq t 0 || Nat.blt (2 * r) t || Nat.ble 1000000 (r * r + t) || chk1 (r * r + t) r t

def dcT (d : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) leaf
    (fun d ih r lo => ih r lo && ih r (lo + 2 ^ d)) d

def rr (d n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih r => dcT d r 0 && ih (r + 1)) n


def P (x : ℕ) : Prop := 30037885135088 ≤ x ^ 15 - (Nat.sqrt (x ^ 15)) ^ 2

theorem fin_sound {y s : ℕ} (h : fin y s = true) :
    30037885135088 ≤ y - (Nat.sqrt y) ^ 2 := by
  simp only [fin, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  have hs : s = Nat.sqrt y := Nat.eq_sqrt.mpr ⟨by omega, h.2⟩
  subst hs
  rw [sq]
  omega

theorem leaf_sound {r t : ℕ} (h : leaf r t = true) (h1 : 1 ≤ t) (h2 : t ≤ 2 * r)
    (h3 : r * r + t < 1000000) : P (r * r + t) := by
  simp only [leaf, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
  rcases h with ((h | h) | h) | h
  · omega
  · omega
  · omega
  · exact fin_sound h

theorem dcT_sound : ∀ d r lo, dcT d r lo = true → ∀ t, lo ≤ t → t < lo + 2 ^ d → leaf r t = true
  | 0, r, lo, h, t, h1, h2 => by
    have : t = lo := by simp at h2; omega
    subst this; exact h
  | d+1, r, lo, h, t, h1, h2 => by
    have h' : (dcT d r lo && dcT d r (lo + 2 ^ d)) = true := h
    simp only [Bool.and_eq_true] at h'
    rw [pow_succ] at h2
    by_cases ht : t < lo + 2 ^ d
    · exact dcT_sound d r lo h'.1 t h1 ht
    · exact dcT_sound d r (lo + 2 ^ d) h'.2 t (by omega) (by omega)

theorem rr_sound (d : ℕ) : ∀ n r0, rr d n r0 = true → ∀ r, r0 ≤ r → r < r0 + n → dcT d r 0 = true
  | 0, r0, _, r, h1, h2 => absurd h2 (by omega)
  | n+1, r0, h, r, h1, h2 => by
    have h' : (dcT d r0 0 && rr d n (r0 + 1)) = true := h
    simp only [Bool.and_eq_true] at h'
    by_cases hr : r = r0
    · subst hr; exact h'.1
    · exact rr_sound d n (r0 + 1) h'.2 r (by omega) (by omega)

def QR (a b : ℕ) : Prop :=
  ∀ r, a ≤ r → r < b → ∀ t, 1 ≤ t → t ≤ 2 * r → r * r + t < 1000000 → P (r * r + t)

theorem QR_mk (d a n : ℕ) (h : rr d n a = true) (hd : 2 * (a + n) ≤ 2 ^ d) : QR a (a + n) := by
  intro r h1 h2 t t1 t2 t3
  have hr := rr_sound d n a h r h1 h2
  have hpos : 2 * r < 2 ^ d := by omega
  exact leaf_sound (dcT_sound d r 0 hr t (Nat.zero_le _) (by omega)) t1 t2 t3

theorem QR_trans {a b c : ℕ} (h1 : QR a b) (h2 : QR b c) : QR a c := by
  intro r ha hc
  by_cases hb : r < b
  · exact h1 r ha hb
  · exact h2 r (by omega) hc

set_option maxRecDepth 100000 in
private noncomputable def c0 : PLift (rr 5 6 10 = true) := ⟨by decide +kernel⟩
theorem q0 : QR 10 16 := QR_mk 5 10 6 c0.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c1 : PLift (rr 6 16 16 = true) := ⟨by decide +kernel⟩
theorem q1 : QR 16 32 := QR_mk 6 16 16 c1.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c2 : PLift (rr 7 32 32 = true) := ⟨by decide +kernel⟩
theorem q2 : QR 32 64 := QR_mk 7 32 32 c2.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c3 : PLift (rr 8 62 64 = true) := ⟨by decide +kernel⟩
theorem q3 : QR 64 126 := QR_mk 8 64 62 c3.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c4 : PLift (rr 8 2 126 = true) := ⟨by decide +kernel⟩
theorem q4 : QR 126 128 := QR_mk 8 126 2 c4.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c5 : PLift (rr 9 31 128 = true) := ⟨by decide +kernel⟩
theorem q5 : QR 128 159 := QR_mk 9 128 31 c5.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c6 : PLift (rr 9 31 159 = true) := ⟨by decide +kernel⟩
theorem q6 : QR 159 190 := QR_mk 9 159 31 c6.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c7 : PLift (rr 9 31 190 = true) := ⟨by decide +kernel⟩
theorem q7 : QR 190 221 := QR_mk 9 190 31 c7.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c8 : PLift (rr 9 31 221 = true) := ⟨by decide +kernel⟩
theorem q8 : QR 221 252 := QR_mk 9 221 31 c8.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c9 : PLift (rr 9 4 252 = true) := ⟨by decide +kernel⟩
theorem q9 : QR 252 256 := QR_mk 9 252 4 c9.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c10 : PLift (rr 10 15 256 = true) := ⟨by decide +kernel⟩
theorem q10 : QR 256 271 := QR_mk 10 256 15 c10.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c11 : PLift (rr 10 15 271 = true) := ⟨by decide +kernel⟩
theorem q11 : QR 271 286 := QR_mk 10 271 15 c11.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c12 : PLift (rr 10 15 286 = true) := ⟨by decide +kernel⟩
theorem q12 : QR 286 301 := QR_mk 10 286 15 c12.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c13 : PLift (rr 10 15 301 = true) := ⟨by decide +kernel⟩
theorem q13 : QR 301 316 := QR_mk 10 301 15 c13.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c14 : PLift (rr 10 15 316 = true) := ⟨by decide +kernel⟩
theorem q14 : QR 316 331 := QR_mk 10 316 15 c14.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c15 : PLift (rr 10 15 331 = true) := ⟨by decide +kernel⟩
theorem q15 : QR 331 346 := QR_mk 10 331 15 c15.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c16 : PLift (rr 10 15 346 = true) := ⟨by decide +kernel⟩
theorem q16 : QR 346 361 := QR_mk 10 346 15 c16.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c17 : PLift (rr 10 15 361 = true) := ⟨by decide +kernel⟩
theorem q17 : QR 361 376 := QR_mk 10 361 15 c17.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c18 : PLift (rr 10 15 376 = true) := ⟨by decide +kernel⟩
theorem q18 : QR 376 391 := QR_mk 10 376 15 c18.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c19 : PLift (rr 10 15 391 = true) := ⟨by decide +kernel⟩
theorem q19 : QR 391 406 := QR_mk 10 391 15 c19.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c20 : PLift (rr 10 15 406 = true) := ⟨by decide +kernel⟩
theorem q20 : QR 406 421 := QR_mk 10 406 15 c20.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c21 : PLift (rr 10 15 421 = true) := ⟨by decide +kernel⟩
theorem q21 : QR 421 436 := QR_mk 10 421 15 c21.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c22 : PLift (rr 10 15 436 = true) := ⟨by decide +kernel⟩
theorem q22 : QR 436 451 := QR_mk 10 436 15 c22.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c23 : PLift (rr 10 15 451 = true) := ⟨by decide +kernel⟩
theorem q23 : QR 451 466 := QR_mk 10 451 15 c23.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c24 : PLift (rr 10 15 466 = true) := ⟨by decide +kernel⟩
theorem q24 : QR 466 481 := QR_mk 10 466 15 c24.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c25 : PLift (rr 10 15 481 = true) := ⟨by decide +kernel⟩
theorem q25 : QR 481 496 := QR_mk 10 481 15 c25.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c26 : PLift (rr 10 15 496 = true) := ⟨by decide +kernel⟩
theorem q26 : QR 496 511 := QR_mk 10 496 15 c26.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c27 : PLift (rr 10 1 511 = true) := ⟨by decide +kernel⟩
theorem q27 : QR 511 512 := QR_mk 10 511 1 c27.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c28 : PLift (rr 11 7 512 = true) := ⟨by decide +kernel⟩
theorem q28 : QR 512 519 := QR_mk 11 512 7 c28.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c29 : PLift (rr 11 7 519 = true) := ⟨by decide +kernel⟩
theorem q29 : QR 519 526 := QR_mk 11 519 7 c29.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c30 : PLift (rr 11 7 526 = true) := ⟨by decide +kernel⟩
theorem q30 : QR 526 533 := QR_mk 11 526 7 c30.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c31 : PLift (rr 11 7 533 = true) := ⟨by decide +kernel⟩
theorem q31 : QR 533 540 := QR_mk 11 533 7 c31.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c32 : PLift (rr 11 7 540 = true) := ⟨by decide +kernel⟩
theorem q32 : QR 540 547 := QR_mk 11 540 7 c32.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c33 : PLift (rr 11 7 547 = true) := ⟨by decide +kernel⟩
theorem q33 : QR 547 554 := QR_mk 11 547 7 c33.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c34 : PLift (rr 11 7 554 = true) := ⟨by decide +kernel⟩
theorem q34 : QR 554 561 := QR_mk 11 554 7 c34.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c35 : PLift (rr 11 7 561 = true) := ⟨by decide +kernel⟩
theorem q35 : QR 561 568 := QR_mk 11 561 7 c35.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c36 : PLift (rr 11 7 568 = true) := ⟨by decide +kernel⟩
theorem q36 : QR 568 575 := QR_mk 11 568 7 c36.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c37 : PLift (rr 11 7 575 = true) := ⟨by decide +kernel⟩
theorem q37 : QR 575 582 := QR_mk 11 575 7 c37.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c38 : PLift (rr 11 7 582 = true) := ⟨by decide +kernel⟩
theorem q38 : QR 582 589 := QR_mk 11 582 7 c38.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c39 : PLift (rr 11 7 589 = true) := ⟨by decide +kernel⟩
theorem q39 : QR 589 596 := QR_mk 11 589 7 c39.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c40 : PLift (rr 11 7 596 = true) := ⟨by decide +kernel⟩
theorem q40 : QR 596 603 := QR_mk 11 596 7 c40.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c41 : PLift (rr 11 7 603 = true) := ⟨by decide +kernel⟩
theorem q41 : QR 603 610 := QR_mk 11 603 7 c41.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c42 : PLift (rr 11 7 610 = true) := ⟨by decide +kernel⟩
theorem q42 : QR 610 617 := QR_mk 11 610 7 c42.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c43 : PLift (rr 11 7 617 = true) := ⟨by decide +kernel⟩
theorem q43 : QR 617 624 := QR_mk 11 617 7 c43.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c44 : PLift (rr 11 7 624 = true) := ⟨by decide +kernel⟩
theorem q44 : QR 624 631 := QR_mk 11 624 7 c44.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c45 : PLift (rr 11 7 631 = true) := ⟨by decide +kernel⟩
theorem q45 : QR 631 638 := QR_mk 11 631 7 c45.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c46 : PLift (rr 11 7 638 = true) := ⟨by decide +kernel⟩
theorem q46 : QR 638 645 := QR_mk 11 638 7 c46.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c47 : PLift (rr 11 7 645 = true) := ⟨by decide +kernel⟩
theorem q47 : QR 645 652 := QR_mk 11 645 7 c47.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c48 : PLift (rr 11 7 652 = true) := ⟨by decide +kernel⟩
theorem q48 : QR 652 659 := QR_mk 11 652 7 c48.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c49 : PLift (rr 11 7 659 = true) := ⟨by decide +kernel⟩
theorem q49 : QR 659 666 := QR_mk 11 659 7 c49.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c50 : PLift (rr 11 7 666 = true) := ⟨by decide +kernel⟩
theorem q50 : QR 666 673 := QR_mk 11 666 7 c50.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c51 : PLift (rr 11 7 673 = true) := ⟨by decide +kernel⟩
theorem q51 : QR 673 680 := QR_mk 11 673 7 c51.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c52 : PLift (rr 11 7 680 = true) := ⟨by decide +kernel⟩
theorem q52 : QR 680 687 := QR_mk 11 680 7 c52.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c53 : PLift (rr 11 7 687 = true) := ⟨by decide +kernel⟩
theorem q53 : QR 687 694 := QR_mk 11 687 7 c53.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c54 : PLift (rr 11 7 694 = true) := ⟨by decide +kernel⟩
theorem q54 : QR 694 701 := QR_mk 11 694 7 c54.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c55 : PLift (rr 11 7 701 = true) := ⟨by decide +kernel⟩
theorem q55 : QR 701 708 := QR_mk 11 701 7 c55.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c56 : PLift (rr 11 7 708 = true) := ⟨by decide +kernel⟩
theorem q56 : QR 708 715 := QR_mk 11 708 7 c56.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c57 : PLift (rr 11 7 715 = true) := ⟨by decide +kernel⟩
theorem q57 : QR 715 722 := QR_mk 11 715 7 c57.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c58 : PLift (rr 11 7 722 = true) := ⟨by decide +kernel⟩
theorem q58 : QR 722 729 := QR_mk 11 722 7 c58.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c59 : PLift (rr 11 7 729 = true) := ⟨by decide +kernel⟩
theorem q59 : QR 729 736 := QR_mk 11 729 7 c59.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c60 : PLift (rr 11 7 736 = true) := ⟨by decide +kernel⟩
theorem q60 : QR 736 743 := QR_mk 11 736 7 c60.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c61 : PLift (rr 11 7 743 = true) := ⟨by decide +kernel⟩
theorem q61 : QR 743 750 := QR_mk 11 743 7 c61.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c62 : PLift (rr 11 7 750 = true) := ⟨by decide +kernel⟩
theorem q62 : QR 750 757 := QR_mk 11 750 7 c62.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c63 : PLift (rr 11 7 757 = true) := ⟨by decide +kernel⟩
theorem q63 : QR 757 764 := QR_mk 11 757 7 c63.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c64 : PLift (rr 11 7 764 = true) := ⟨by decide +kernel⟩
theorem q64 : QR 764 771 := QR_mk 11 764 7 c64.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c65 : PLift (rr 11 7 771 = true) := ⟨by decide +kernel⟩
theorem q65 : QR 771 778 := QR_mk 11 771 7 c65.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c66 : PLift (rr 11 7 778 = true) := ⟨by decide +kernel⟩
theorem q66 : QR 778 785 := QR_mk 11 778 7 c66.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c67 : PLift (rr 11 7 785 = true) := ⟨by decide +kernel⟩
theorem q67 : QR 785 792 := QR_mk 11 785 7 c67.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c68 : PLift (rr 11 7 792 = true) := ⟨by decide +kernel⟩
theorem q68 : QR 792 799 := QR_mk 11 792 7 c68.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c69 : PLift (rr 11 7 799 = true) := ⟨by decide +kernel⟩
theorem q69 : QR 799 806 := QR_mk 11 799 7 c69.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c70 : PLift (rr 11 7 806 = true) := ⟨by decide +kernel⟩
theorem q70 : QR 806 813 := QR_mk 11 806 7 c70.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c71 : PLift (rr 11 7 813 = true) := ⟨by decide +kernel⟩
theorem q71 : QR 813 820 := QR_mk 11 813 7 c71.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c72 : PLift (rr 11 7 820 = true) := ⟨by decide +kernel⟩
theorem q72 : QR 820 827 := QR_mk 11 820 7 c72.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c73 : PLift (rr 11 7 827 = true) := ⟨by decide +kernel⟩
theorem q73 : QR 827 834 := QR_mk 11 827 7 c73.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c74 : PLift (rr 11 7 834 = true) := ⟨by decide +kernel⟩
theorem q74 : QR 834 841 := QR_mk 11 834 7 c74.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c75 : PLift (rr 11 7 841 = true) := ⟨by decide +kernel⟩
theorem q75 : QR 841 848 := QR_mk 11 841 7 c75.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c76 : PLift (rr 11 7 848 = true) := ⟨by decide +kernel⟩
theorem q76 : QR 848 855 := QR_mk 11 848 7 c76.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c77 : PLift (rr 11 7 855 = true) := ⟨by decide +kernel⟩
theorem q77 : QR 855 862 := QR_mk 11 855 7 c77.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c78 : PLift (rr 11 7 862 = true) := ⟨by decide +kernel⟩
theorem q78 : QR 862 869 := QR_mk 11 862 7 c78.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c79 : PLift (rr 11 7 869 = true) := ⟨by decide +kernel⟩
theorem q79 : QR 869 876 := QR_mk 11 869 7 c79.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c80 : PLift (rr 11 7 876 = true) := ⟨by decide +kernel⟩
theorem q80 : QR 876 883 := QR_mk 11 876 7 c80.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c81 : PLift (rr 11 7 883 = true) := ⟨by decide +kernel⟩
theorem q81 : QR 883 890 := QR_mk 11 883 7 c81.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c82 : PLift (rr 11 7 890 = true) := ⟨by decide +kernel⟩
theorem q82 : QR 890 897 := QR_mk 11 890 7 c82.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c83 : PLift (rr 11 7 897 = true) := ⟨by decide +kernel⟩
theorem q83 : QR 897 904 := QR_mk 11 897 7 c83.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c84 : PLift (rr 11 7 904 = true) := ⟨by decide +kernel⟩
theorem q84 : QR 904 911 := QR_mk 11 904 7 c84.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c85 : PLift (rr 11 7 911 = true) := ⟨by decide +kernel⟩
theorem q85 : QR 911 918 := QR_mk 11 911 7 c85.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c86 : PLift (rr 11 7 918 = true) := ⟨by decide +kernel⟩
theorem q86 : QR 918 925 := QR_mk 11 918 7 c86.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c87 : PLift (rr 11 7 925 = true) := ⟨by decide +kernel⟩
theorem q87 : QR 925 932 := QR_mk 11 925 7 c87.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c88 : PLift (rr 11 7 932 = true) := ⟨by decide +kernel⟩
theorem q88 : QR 932 939 := QR_mk 11 932 7 c88.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c89 : PLift (rr 11 7 939 = true) := ⟨by decide +kernel⟩
theorem q89 : QR 939 946 := QR_mk 11 939 7 c89.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c90 : PLift (rr 11 7 946 = true) := ⟨by decide +kernel⟩
theorem q90 : QR 946 953 := QR_mk 11 946 7 c90.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c91 : PLift (rr 11 7 953 = true) := ⟨by decide +kernel⟩
theorem q91 : QR 953 960 := QR_mk 11 953 7 c91.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c92 : PLift (rr 11 7 960 = true) := ⟨by decide +kernel⟩
theorem q92 : QR 960 967 := QR_mk 11 960 7 c92.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c93 : PLift (rr 11 7 967 = true) := ⟨by decide +kernel⟩
theorem q93 : QR 967 974 := QR_mk 11 967 7 c93.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c94 : PLift (rr 11 7 974 = true) := ⟨by decide +kernel⟩
theorem q94 : QR 974 981 := QR_mk 11 974 7 c94.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c95 : PLift (rr 11 7 981 = true) := ⟨by decide +kernel⟩
theorem q95 : QR 981 988 := QR_mk 11 981 7 c95.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c96 : PLift (rr 11 7 988 = true) := ⟨by decide +kernel⟩
theorem q96 : QR 988 995 := QR_mk 11 988 7 c96.down (by norm_num)
set_option maxRecDepth 100000 in
private noncomputable def c97 : PLift (rr 11 5 995 = true) := ⟨by decide +kernel⟩
theorem q97 : QR 995 1000 := QR_mk 11 995 5 c97.down (by norm_num)

theorem allQR : QR 10 1000 := QR_trans (QR_trans (QR_trans (QR_trans (QR_trans (QR_trans (q0) (QR_trans (q1) (q2))) (QR_trans (q3) (QR_trans (q4) (q5)))) (QR_trans (QR_trans (q6) (QR_trans (q7) (q8))) (QR_trans (q9) (QR_trans (q10) (q11))))) (QR_trans (QR_trans (QR_trans (q12) (QR_trans (q13) (q14))) (QR_trans (q15) (QR_trans (q16) (q17)))) (QR_trans (QR_trans (q18) (QR_trans (q19) (q20))) (QR_trans (q21) (QR_trans (q22) (q23)))))) (QR_trans (QR_trans (QR_trans (QR_trans (q24) (QR_trans (q25) (q26))) (QR_trans (q27) (QR_trans (q28) (q29)))) (QR_trans (QR_trans (q30) (QR_trans (q31) (q32))) (QR_trans (q33) (QR_trans (q34) (q35))))) (QR_trans (QR_trans (QR_trans (q36) (QR_trans (q37) (q38))) (QR_trans (q39) (QR_trans (q40) (q41)))) (QR_trans (QR_trans (q42) (QR_trans (q43) (q44))) (QR_trans (QR_trans (q45) (q46)) (QR_trans (q47) (q48))))))) (QR_trans (QR_trans (QR_trans (QR_trans (QR_trans (q49) (QR_trans (q50) (q51))) (QR_trans (q52) (QR_trans (q53) (q54)))) (QR_trans (QR_trans (q55) (QR_trans (q56) (q57))) (QR_trans (q58) (QR_trans (q59) (q60))))) (QR_trans (QR_trans (QR_trans (q61) (QR_trans (q62) (q63))) (QR_trans (q64) (QR_trans (q65) (q66)))) (QR_trans (QR_trans (q67) (QR_trans (q68) (q69))) (QR_trans (q70) (QR_trans (q71) (q72)))))) (QR_trans (QR_trans (QR_trans (QR_trans (q73) (QR_trans (q74) (q75))) (QR_trans (q76) (QR_trans (q77) (q78)))) (QR_trans (QR_trans (q79) (QR_trans (q80) (q81))) (QR_trans (q82) (QR_trans (q83) (q84))))) (QR_trans (QR_trans (QR_trans (q85) (QR_trans (q86) (q87))) (QR_trans (q88) (QR_trans (q89) (q90)))) (QR_trans (QR_trans (q91) (QR_trans (q92) (q93))) (QR_trans (QR_trans (q94) (q95)) (QR_trans (q96) (q97)))))))

theorem all (x : ℕ) (h1 : 101 ≤ x) (h2 : x < 1000000) (hns : ¬ IsSquare x) : P x := by
  have hr1 : 10 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by omega)
  have hr2 : Nat.sqrt x < 1000 := Nat.sqrt_lt.mpr (by omega)
  have hle := Nat.sqrt_le x
  have hlt := Nat.lt_succ_sqrt x
  set r := Nat.sqrt x
  have hne : x ≠ r * r := fun h => hns ⟨r, h⟩
  have hlt' : x < r * r + 2 * r + 1 := by
    have : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by ring
    simp only [Nat.succ_eq_add_one] at hlt
    omega
  have := allQR r hr1 hr2 (x - r * r) (by omega) (by omega) (by omega)
  rwa [show r * r + (x - r * r) = x by omega] at this

end OMA.A179812H2

theorem OMA.solution : OMA.R_oeis_a179812_R1.H2 := by
  intro x h1 h2 hns
  exact OMA.A179812H2.all x h1 (by norm_num at h2; omega) hns
