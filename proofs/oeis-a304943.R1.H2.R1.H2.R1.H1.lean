import OMAReductions.R_oeis_a304943_R1_H2_R1_H2_R1

/-!
For each input a small list of tribonacci offsets supplies an odd positive
difference. For a difference m at most 100000, any prime whose square divides
m lies below 317. The gcd of m with the square of a checked prime product
can therefore detect a repeated prime divisor.
-/

namespace A304943Certificate

open OMA.S_oeis_a304943

private def shield : ℕ := 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210

private def screen (p : ℕ) : Bool :=
  if p.Prime then decide (p ∣ shield ∧ ¬ p * p ∣ shield) else true

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem checkedShield : (List.range 317).all screen = true := by decide

private theorem shield_for {p : ℕ} (h : p.Prime) (hb : p < 317) :
    p ∣ shield ∧ ¬ p * p ∣ shield := by
  have tested := List.all_eq_true.mp checkedShield p (List.mem_range.mpr hb)
  rw [screen, if_pos h] at tested
  exact of_decide_eq_true tested

private theorem squarefree_of_screen {m : ℕ} (hp : 0 < m) (hm : m ≤ 100000)
    (hg : m.gcd (shield * shield) ∣ shield) : Squarefree m := by
  refine Nat.squarefree_iff_prime_squarefree.mpr (fun p prime hpow => ?_)
  have hpBound : p < 317 := by
    by_contra! h
    have hlarge : 317 * 317 ≤ p * p := Nat.mul_le_mul h h
    have hsmall := Nat.le_of_dvd hp hpow
    omega
  obtain ⟨hl, hh⟩ := shield_for prime hpBound
  exact hh ((Nat.dvd_gcd hpow (Nat.mul_dvd_mul hl hl)).trans hg)

private def options : List (ℕ × ℕ) :=
  [(2, 1), (4, 2), (5, 4), (6, 7), (7, 13), (8, 24), (9, 44), (10, 81),
   (11, 149), (12, 274), (13, 504)]

private theorem tabulated : options.all (fun a => decide (trib a.1 = a.2)) = true := by decide

private def good (n t : ℕ) : Bool :=
  decide (0 < t ∧ t < n ∧ (n - t) % 2 = 1 ∧ (n - t).gcd (shield * shield) ∣ shield)

private def check (n : ℕ) : Bool := options.any (fun o => good n o.2)

private theorem check_sound {n : ℕ} (h : check n = true) (hn : n ≤ 100000) :
    ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k) := by
  obtain ⟨⟨k, t⟩, hmem, hgood⟩ := List.any_eq_true.mp h
  have ht : trib k = t := of_decide_eq_true (List.all_eq_true.mp tabulated (k, t) hmem)
  have hchecks : 0 < t ∧ t < n ∧ (n - t) % 2 = 1 ∧ (n - t).gcd (shield * shield) ∣ shield :=
    of_decide_eq_true hgood
  refine ⟨k, ?_⟩
  rw [ht]
  exact ⟨hchecks.1, hchecks.2.1, Nat.odd_iff.mpr hchecks.2.2.1,
    squarefree_of_screen (by omega) (by omega) hchecks.2.2.2⟩

private def checkBlock (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => check n && checkBlock (n + 1) k

private theorem checkBlock_sound {s len n : ℕ} (h : checkBlock s len = true)
    (hl : s ≤ n) (hh : n < s + len) : check n = true := by
  induction len generalizing s with
  | zero => omega
  | succ len ih =>
    simp only [checkBlock, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hl with rfl | hl
    · exact h.1
    · exact ih h.2 (by omega) (by omega)

private def Coverage (start len : ℕ) : Prop :=
  ∀ n, start ≤ n → n < start + len → check n = true

private theorem piece (start len : ℕ) (h : checkBlock start len = true) : Coverage start len :=
  fun _ hl hh => checkBlock_sound h hl hh

private theorem append (start left right : ℕ) (hl : Coverage start left)
    (hr : Coverage (start + left) right) : Coverage start (left + right) := by
  intro n hn hmax
  rcases lt_or_ge n (start + left) with h | h
  · exact hl n hn h
  · exact hr n h (by omega)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block0 : Coverage 451 256 :=
  piece 451 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block1 : Coverage 707 256 :=
  piece 707 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block2 : Coverage 963 256 :=
  piece 963 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block3 : Coverage 1219 256 :=
  piece 1219 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block4 : Coverage 1475 256 :=
  piece 1475 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block5 : Coverage 1731 256 :=
  piece 1731 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block6 : Coverage 1987 256 :=
  piece 1987 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block7 : Coverage 2243 256 :=
  piece 2243 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block8 : Coverage 2499 256 :=
  piece 2499 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block9 : Coverage 2755 256 :=
  piece 2755 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block10 : Coverage 3011 256 :=
  piece 3011 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block11 : Coverage 3267 256 :=
  piece 3267 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block12 : Coverage 3523 256 :=
  piece 3523 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block13 : Coverage 3779 256 :=
  piece 3779 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block14 : Coverage 4035 256 :=
  piece 4035 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block15 : Coverage 4291 256 :=
  piece 4291 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block16 : Coverage 4547 256 :=
  piece 4547 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block17 : Coverage 4803 256 :=
  piece 4803 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block18 : Coverage 5059 256 :=
  piece 5059 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block19 : Coverage 5315 256 :=
  piece 5315 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block20 : Coverage 5571 256 :=
  piece 5571 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block21 : Coverage 5827 256 :=
  piece 5827 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block22 : Coverage 6083 256 :=
  piece 6083 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block23 : Coverage 6339 256 :=
  piece 6339 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block24 : Coverage 6595 256 :=
  piece 6595 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block25 : Coverage 6851 256 :=
  piece 6851 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block26 : Coverage 7107 256 :=
  piece 7107 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block27 : Coverage 7363 256 :=
  piece 7363 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block28 : Coverage 7619 256 :=
  piece 7619 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block29 : Coverage 7875 256 :=
  piece 7875 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block30 : Coverage 8131 256 :=
  piece 8131 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block31 : Coverage 8387 256 :=
  piece 8387 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block32 : Coverage 8643 256 :=
  piece 8643 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block33 : Coverage 8899 256 :=
  piece 8899 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block34 : Coverage 9155 256 :=
  piece 9155 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block35 : Coverage 9411 256 :=
  piece 9411 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block36 : Coverage 9667 256 :=
  piece 9667 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block37 : Coverage 9923 256 :=
  piece 9923 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block38 : Coverage 10179 256 :=
  piece 10179 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block39 : Coverage 10435 256 :=
  piece 10435 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block40 : Coverage 10691 256 :=
  piece 10691 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block41 : Coverage 10947 256 :=
  piece 10947 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block42 : Coverage 11203 256 :=
  piece 11203 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block43 : Coverage 11459 256 :=
  piece 11459 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block44 : Coverage 11715 256 :=
  piece 11715 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block45 : Coverage 11971 256 :=
  piece 11971 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block46 : Coverage 12227 256 :=
  piece 12227 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block47 : Coverage 12483 256 :=
  piece 12483 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block48 : Coverage 12739 256 :=
  piece 12739 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block49 : Coverage 12995 256 :=
  piece 12995 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block50 : Coverage 13251 256 :=
  piece 13251 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block51 : Coverage 13507 256 :=
  piece 13507 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block52 : Coverage 13763 256 :=
  piece 13763 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block53 : Coverage 14019 256 :=
  piece 14019 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block54 : Coverage 14275 256 :=
  piece 14275 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block55 : Coverage 14531 256 :=
  piece 14531 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block56 : Coverage 14787 256 :=
  piece 14787 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block57 : Coverage 15043 256 :=
  piece 15043 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block58 : Coverage 15299 256 :=
  piece 15299 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block59 : Coverage 15555 256 :=
  piece 15555 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block60 : Coverage 15811 256 :=
  piece 15811 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block61 : Coverage 16067 256 :=
  piece 16067 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block62 : Coverage 16323 256 :=
  piece 16323 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block63 : Coverage 16579 256 :=
  piece 16579 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block64 : Coverage 16835 256 :=
  piece 16835 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block65 : Coverage 17091 256 :=
  piece 17091 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block66 : Coverage 17347 256 :=
  piece 17347 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block67 : Coverage 17603 256 :=
  piece 17603 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block68 : Coverage 17859 256 :=
  piece 17859 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block69 : Coverage 18115 256 :=
  piece 18115 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block70 : Coverage 18371 256 :=
  piece 18371 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block71 : Coverage 18627 256 :=
  piece 18627 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block72 : Coverage 18883 256 :=
  piece 18883 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block73 : Coverage 19139 256 :=
  piece 19139 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block74 : Coverage 19395 256 :=
  piece 19395 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block75 : Coverage 19651 256 :=
  piece 19651 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block76 : Coverage 19907 256 :=
  piece 19907 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block77 : Coverage 20163 256 :=
  piece 20163 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block78 : Coverage 20419 256 :=
  piece 20419 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block79 : Coverage 20675 256 :=
  piece 20675 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block80 : Coverage 20931 256 :=
  piece 20931 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block81 : Coverage 21187 256 :=
  piece 21187 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block82 : Coverage 21443 256 :=
  piece 21443 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block83 : Coverage 21699 256 :=
  piece 21699 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block84 : Coverage 21955 256 :=
  piece 21955 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block85 : Coverage 22211 256 :=
  piece 22211 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block86 : Coverage 22467 256 :=
  piece 22467 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block87 : Coverage 22723 256 :=
  piece 22723 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block88 : Coverage 22979 256 :=
  piece 22979 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block89 : Coverage 23235 256 :=
  piece 23235 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block90 : Coverage 23491 256 :=
  piece 23491 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block91 : Coverage 23747 256 :=
  piece 23747 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block92 : Coverage 24003 256 :=
  piece 24003 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block93 : Coverage 24259 256 :=
  piece 24259 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block94 : Coverage 24515 256 :=
  piece 24515 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block95 : Coverage 24771 256 :=
  piece 24771 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block96 : Coverage 25027 256 :=
  piece 25027 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block97 : Coverage 25283 256 :=
  piece 25283 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block98 : Coverage 25539 256 :=
  piece 25539 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block99 : Coverage 25795 256 :=
  piece 25795 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block100 : Coverage 26051 256 :=
  piece 26051 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block101 : Coverage 26307 256 :=
  piece 26307 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block102 : Coverage 26563 256 :=
  piece 26563 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block103 : Coverage 26819 256 :=
  piece 26819 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block104 : Coverage 27075 256 :=
  piece 27075 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block105 : Coverage 27331 256 :=
  piece 27331 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block106 : Coverage 27587 256 :=
  piece 27587 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block107 : Coverage 27843 256 :=
  piece 27843 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block108 : Coverage 28099 256 :=
  piece 28099 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block109 : Coverage 28355 256 :=
  piece 28355 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block110 : Coverage 28611 256 :=
  piece 28611 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block111 : Coverage 28867 256 :=
  piece 28867 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block112 : Coverage 29123 256 :=
  piece 29123 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block113 : Coverage 29379 256 :=
  piece 29379 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block114 : Coverage 29635 256 :=
  piece 29635 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block115 : Coverage 29891 256 :=
  piece 29891 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block116 : Coverage 30147 256 :=
  piece 30147 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block117 : Coverage 30403 256 :=
  piece 30403 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block118 : Coverage 30659 256 :=
  piece 30659 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block119 : Coverage 30915 256 :=
  piece 30915 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block120 : Coverage 31171 256 :=
  piece 31171 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block121 : Coverage 31427 256 :=
  piece 31427 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block122 : Coverage 31683 256 :=
  piece 31683 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block123 : Coverage 31939 256 :=
  piece 31939 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block124 : Coverage 32195 256 :=
  piece 32195 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block125 : Coverage 32451 256 :=
  piece 32451 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block126 : Coverage 32707 256 :=
  piece 32707 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block127 : Coverage 32963 256 :=
  piece 32963 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block128 : Coverage 33219 256 :=
  piece 33219 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block129 : Coverage 33475 256 :=
  piece 33475 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block130 : Coverage 33731 256 :=
  piece 33731 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block131 : Coverage 33987 256 :=
  piece 33987 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block132 : Coverage 34243 256 :=
  piece 34243 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block133 : Coverage 34499 256 :=
  piece 34499 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block134 : Coverage 34755 256 :=
  piece 34755 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block135 : Coverage 35011 256 :=
  piece 35011 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block136 : Coverage 35267 256 :=
  piece 35267 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block137 : Coverage 35523 256 :=
  piece 35523 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block138 : Coverage 35779 256 :=
  piece 35779 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block139 : Coverage 36035 256 :=
  piece 36035 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block140 : Coverage 36291 256 :=
  piece 36291 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block141 : Coverage 36547 256 :=
  piece 36547 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block142 : Coverage 36803 256 :=
  piece 36803 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block143 : Coverage 37059 256 :=
  piece 37059 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block144 : Coverage 37315 256 :=
  piece 37315 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block145 : Coverage 37571 256 :=
  piece 37571 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block146 : Coverage 37827 256 :=
  piece 37827 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block147 : Coverage 38083 256 :=
  piece 38083 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block148 : Coverage 38339 256 :=
  piece 38339 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block149 : Coverage 38595 256 :=
  piece 38595 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block150 : Coverage 38851 256 :=
  piece 38851 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block151 : Coverage 39107 256 :=
  piece 39107 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block152 : Coverage 39363 256 :=
  piece 39363 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block153 : Coverage 39619 256 :=
  piece 39619 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block154 : Coverage 39875 256 :=
  piece 39875 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block155 : Coverage 40131 256 :=
  piece 40131 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block156 : Coverage 40387 256 :=
  piece 40387 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block157 : Coverage 40643 256 :=
  piece 40643 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block158 : Coverage 40899 256 :=
  piece 40899 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block159 : Coverage 41155 256 :=
  piece 41155 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block160 : Coverage 41411 256 :=
  piece 41411 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block161 : Coverage 41667 256 :=
  piece 41667 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block162 : Coverage 41923 256 :=
  piece 41923 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block163 : Coverage 42179 256 :=
  piece 42179 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block164 : Coverage 42435 256 :=
  piece 42435 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block165 : Coverage 42691 256 :=
  piece 42691 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block166 : Coverage 42947 256 :=
  piece 42947 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block167 : Coverage 43203 256 :=
  piece 43203 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block168 : Coverage 43459 256 :=
  piece 43459 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block169 : Coverage 43715 256 :=
  piece 43715 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block170 : Coverage 43971 256 :=
  piece 43971 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block171 : Coverage 44227 256 :=
  piece 44227 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block172 : Coverage 44483 256 :=
  piece 44483 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block173 : Coverage 44739 256 :=
  piece 44739 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block174 : Coverage 44995 256 :=
  piece 44995 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block175 : Coverage 45251 256 :=
  piece 45251 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block176 : Coverage 45507 256 :=
  piece 45507 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block177 : Coverage 45763 256 :=
  piece 45763 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block178 : Coverage 46019 256 :=
  piece 46019 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block179 : Coverage 46275 256 :=
  piece 46275 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block180 : Coverage 46531 256 :=
  piece 46531 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block181 : Coverage 46787 256 :=
  piece 46787 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block182 : Coverage 47043 256 :=
  piece 47043 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block183 : Coverage 47299 256 :=
  piece 47299 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block184 : Coverage 47555 256 :=
  piece 47555 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block185 : Coverage 47811 256 :=
  piece 47811 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block186 : Coverage 48067 256 :=
  piece 48067 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block187 : Coverage 48323 256 :=
  piece 48323 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block188 : Coverage 48579 256 :=
  piece 48579 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block189 : Coverage 48835 256 :=
  piece 48835 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block190 : Coverage 49091 256 :=
  piece 49091 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block191 : Coverage 49347 256 :=
  piece 49347 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block192 : Coverage 49603 256 :=
  piece 49603 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block193 : Coverage 49859 256 :=
  piece 49859 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block194 : Coverage 50115 256 :=
  piece 50115 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block195 : Coverage 50371 256 :=
  piece 50371 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block196 : Coverage 50627 256 :=
  piece 50627 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block197 : Coverage 50883 256 :=
  piece 50883 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block198 : Coverage 51139 256 :=
  piece 51139 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block199 : Coverage 51395 256 :=
  piece 51395 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block200 : Coverage 51651 256 :=
  piece 51651 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block201 : Coverage 51907 256 :=
  piece 51907 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block202 : Coverage 52163 256 :=
  piece 52163 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block203 : Coverage 52419 256 :=
  piece 52419 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block204 : Coverage 52675 256 :=
  piece 52675 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block205 : Coverage 52931 256 :=
  piece 52931 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block206 : Coverage 53187 256 :=
  piece 53187 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block207 : Coverage 53443 256 :=
  piece 53443 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block208 : Coverage 53699 256 :=
  piece 53699 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block209 : Coverage 53955 256 :=
  piece 53955 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block210 : Coverage 54211 256 :=
  piece 54211 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block211 : Coverage 54467 256 :=
  piece 54467 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block212 : Coverage 54723 256 :=
  piece 54723 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block213 : Coverage 54979 256 :=
  piece 54979 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block214 : Coverage 55235 256 :=
  piece 55235 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block215 : Coverage 55491 256 :=
  piece 55491 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block216 : Coverage 55747 256 :=
  piece 55747 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block217 : Coverage 56003 256 :=
  piece 56003 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block218 : Coverage 56259 256 :=
  piece 56259 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block219 : Coverage 56515 256 :=
  piece 56515 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block220 : Coverage 56771 256 :=
  piece 56771 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block221 : Coverage 57027 256 :=
  piece 57027 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block222 : Coverage 57283 256 :=
  piece 57283 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block223 : Coverage 57539 256 :=
  piece 57539 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block224 : Coverage 57795 256 :=
  piece 57795 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block225 : Coverage 58051 256 :=
  piece 58051 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block226 : Coverage 58307 256 :=
  piece 58307 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block227 : Coverage 58563 256 :=
  piece 58563 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block228 : Coverage 58819 256 :=
  piece 58819 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block229 : Coverage 59075 256 :=
  piece 59075 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block230 : Coverage 59331 256 :=
  piece 59331 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block231 : Coverage 59587 256 :=
  piece 59587 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block232 : Coverage 59843 256 :=
  piece 59843 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block233 : Coverage 60099 256 :=
  piece 60099 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block234 : Coverage 60355 256 :=
  piece 60355 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block235 : Coverage 60611 256 :=
  piece 60611 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block236 : Coverage 60867 256 :=
  piece 60867 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block237 : Coverage 61123 256 :=
  piece 61123 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block238 : Coverage 61379 256 :=
  piece 61379 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block239 : Coverage 61635 256 :=
  piece 61635 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block240 : Coverage 61891 256 :=
  piece 61891 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block241 : Coverage 62147 256 :=
  piece 62147 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block242 : Coverage 62403 256 :=
  piece 62403 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block243 : Coverage 62659 256 :=
  piece 62659 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block244 : Coverage 62915 256 :=
  piece 62915 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block245 : Coverage 63171 256 :=
  piece 63171 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block246 : Coverage 63427 256 :=
  piece 63427 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block247 : Coverage 63683 256 :=
  piece 63683 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block248 : Coverage 63939 256 :=
  piece 63939 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block249 : Coverage 64195 256 :=
  piece 64195 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block250 : Coverage 64451 256 :=
  piece 64451 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block251 : Coverage 64707 256 :=
  piece 64707 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block252 : Coverage 64963 256 :=
  piece 64963 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block253 : Coverage 65219 256 :=
  piece 65219 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block254 : Coverage 65475 256 :=
  piece 65475 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block255 : Coverage 65731 256 :=
  piece 65731 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block256 : Coverage 65987 256 :=
  piece 65987 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block257 : Coverage 66243 256 :=
  piece 66243 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block258 : Coverage 66499 256 :=
  piece 66499 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block259 : Coverage 66755 256 :=
  piece 66755 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block260 : Coverage 67011 256 :=
  piece 67011 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block261 : Coverage 67267 256 :=
  piece 67267 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block262 : Coverage 67523 256 :=
  piece 67523 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block263 : Coverage 67779 256 :=
  piece 67779 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block264 : Coverage 68035 256 :=
  piece 68035 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block265 : Coverage 68291 256 :=
  piece 68291 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block266 : Coverage 68547 256 :=
  piece 68547 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block267 : Coverage 68803 256 :=
  piece 68803 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block268 : Coverage 69059 256 :=
  piece 69059 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block269 : Coverage 69315 256 :=
  piece 69315 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block270 : Coverage 69571 256 :=
  piece 69571 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block271 : Coverage 69827 256 :=
  piece 69827 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block272 : Coverage 70083 256 :=
  piece 70083 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block273 : Coverage 70339 256 :=
  piece 70339 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block274 : Coverage 70595 256 :=
  piece 70595 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block275 : Coverage 70851 256 :=
  piece 70851 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block276 : Coverage 71107 256 :=
  piece 71107 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block277 : Coverage 71363 256 :=
  piece 71363 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block278 : Coverage 71619 256 :=
  piece 71619 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block279 : Coverage 71875 256 :=
  piece 71875 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block280 : Coverage 72131 256 :=
  piece 72131 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block281 : Coverage 72387 256 :=
  piece 72387 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block282 : Coverage 72643 256 :=
  piece 72643 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block283 : Coverage 72899 256 :=
  piece 72899 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block284 : Coverage 73155 256 :=
  piece 73155 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block285 : Coverage 73411 256 :=
  piece 73411 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block286 : Coverage 73667 256 :=
  piece 73667 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block287 : Coverage 73923 256 :=
  piece 73923 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block288 : Coverage 74179 256 :=
  piece 74179 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block289 : Coverage 74435 256 :=
  piece 74435 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block290 : Coverage 74691 256 :=
  piece 74691 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block291 : Coverage 74947 256 :=
  piece 74947 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block292 : Coverage 75203 256 :=
  piece 75203 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block293 : Coverage 75459 256 :=
  piece 75459 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block294 : Coverage 75715 256 :=
  piece 75715 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block295 : Coverage 75971 256 :=
  piece 75971 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block296 : Coverage 76227 256 :=
  piece 76227 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block297 : Coverage 76483 256 :=
  piece 76483 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block298 : Coverage 76739 256 :=
  piece 76739 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block299 : Coverage 76995 256 :=
  piece 76995 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block300 : Coverage 77251 256 :=
  piece 77251 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block301 : Coverage 77507 256 :=
  piece 77507 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block302 : Coverage 77763 256 :=
  piece 77763 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block303 : Coverage 78019 256 :=
  piece 78019 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block304 : Coverage 78275 256 :=
  piece 78275 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block305 : Coverage 78531 256 :=
  piece 78531 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block306 : Coverage 78787 256 :=
  piece 78787 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block307 : Coverage 79043 256 :=
  piece 79043 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block308 : Coverage 79299 256 :=
  piece 79299 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block309 : Coverage 79555 256 :=
  piece 79555 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block310 : Coverage 79811 256 :=
  piece 79811 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block311 : Coverage 80067 256 :=
  piece 80067 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block312 : Coverage 80323 256 :=
  piece 80323 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block313 : Coverage 80579 256 :=
  piece 80579 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block314 : Coverage 80835 256 :=
  piece 80835 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block315 : Coverage 81091 256 :=
  piece 81091 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block316 : Coverage 81347 256 :=
  piece 81347 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block317 : Coverage 81603 256 :=
  piece 81603 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block318 : Coverage 81859 256 :=
  piece 81859 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block319 : Coverage 82115 256 :=
  piece 82115 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block320 : Coverage 82371 256 :=
  piece 82371 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block321 : Coverage 82627 256 :=
  piece 82627 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block322 : Coverage 82883 256 :=
  piece 82883 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block323 : Coverage 83139 256 :=
  piece 83139 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block324 : Coverage 83395 256 :=
  piece 83395 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block325 : Coverage 83651 256 :=
  piece 83651 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block326 : Coverage 83907 256 :=
  piece 83907 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block327 : Coverage 84163 256 :=
  piece 84163 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block328 : Coverage 84419 256 :=
  piece 84419 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block329 : Coverage 84675 256 :=
  piece 84675 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block330 : Coverage 84931 256 :=
  piece 84931 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block331 : Coverage 85187 256 :=
  piece 85187 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block332 : Coverage 85443 256 :=
  piece 85443 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block333 : Coverage 85699 256 :=
  piece 85699 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block334 : Coverage 85955 256 :=
  piece 85955 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block335 : Coverage 86211 256 :=
  piece 86211 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block336 : Coverage 86467 256 :=
  piece 86467 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block337 : Coverage 86723 256 :=
  piece 86723 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block338 : Coverage 86979 256 :=
  piece 86979 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block339 : Coverage 87235 256 :=
  piece 87235 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block340 : Coverage 87491 256 :=
  piece 87491 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block341 : Coverage 87747 256 :=
  piece 87747 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block342 : Coverage 88003 256 :=
  piece 88003 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block343 : Coverage 88259 256 :=
  piece 88259 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block344 : Coverage 88515 256 :=
  piece 88515 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block345 : Coverage 88771 256 :=
  piece 88771 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block346 : Coverage 89027 256 :=
  piece 89027 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block347 : Coverage 89283 256 :=
  piece 89283 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block348 : Coverage 89539 256 :=
  piece 89539 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block349 : Coverage 89795 256 :=
  piece 89795 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block350 : Coverage 90051 256 :=
  piece 90051 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block351 : Coverage 90307 256 :=
  piece 90307 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block352 : Coverage 90563 256 :=
  piece 90563 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block353 : Coverage 90819 256 :=
  piece 90819 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block354 : Coverage 91075 256 :=
  piece 91075 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block355 : Coverage 91331 256 :=
  piece 91331 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block356 : Coverage 91587 256 :=
  piece 91587 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block357 : Coverage 91843 256 :=
  piece 91843 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block358 : Coverage 92099 256 :=
  piece 92099 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block359 : Coverage 92355 256 :=
  piece 92355 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block360 : Coverage 92611 256 :=
  piece 92611 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block361 : Coverage 92867 256 :=
  piece 92867 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block362 : Coverage 93123 256 :=
  piece 93123 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block363 : Coverage 93379 256 :=
  piece 93379 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block364 : Coverage 93635 256 :=
  piece 93635 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block365 : Coverage 93891 256 :=
  piece 93891 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block366 : Coverage 94147 256 :=
  piece 94147 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block367 : Coverage 94403 256 :=
  piece 94403 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block368 : Coverage 94659 256 :=
  piece 94659 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block369 : Coverage 94915 256 :=
  piece 94915 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block370 : Coverage 95171 256 :=
  piece 95171 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block371 : Coverage 95427 256 :=
  piece 95427 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block372 : Coverage 95683 256 :=
  piece 95683 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block373 : Coverage 95939 256 :=
  piece 95939 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block374 : Coverage 96195 256 :=
  piece 96195 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block375 : Coverage 96451 256 :=
  piece 96451 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block376 : Coverage 96707 256 :=
  piece 96707 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block377 : Coverage 96963 256 :=
  piece 96963 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block378 : Coverage 97219 256 :=
  piece 97219 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block379 : Coverage 97475 256 :=
  piece 97475 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block380 : Coverage 97731 256 :=
  piece 97731 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block381 : Coverage 97987 256 :=
  piece 97987 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block382 : Coverage 98243 256 :=
  piece 98243 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block383 : Coverage 98499 256 :=
  piece 98499 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block384 : Coverage 98755 256 :=
  piece 98755 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block385 : Coverage 99011 256 :=
  piece 99011 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block386 : Coverage 99267 256 :=
  piece 99267 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block387 : Coverage 99523 256 :=
  piece 99523 256 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block388 : Coverage 99779 222 :=
  piece 99779 222 (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem allBlocks : Coverage 451 99550 :=
  (append 451 49664 49886 (append 451 24832 24832 (append 451 12288 12544 (append 451 6144 6144 (append 451 3072 3072 (append 451 1536 1536 (append 451 768 768 (append 451 256 512 block0 (append 707 256 256 block1 block2)) (append 1219 256 512 block3 (append 1475 256 256 block4 block5))) (append 1987 768 768 (append 1987 256 512 block6 (append 2243 256 256 block7 block8)) (append 2755 256 512 block9 (append 3011 256 256 block10 block11)))) (append 3523 1536 1536 (append 3523 768 768 (append 3523 256 512 block12 (append 3779 256 256 block13 block14)) (append 4291 256 512 block15 (append 4547 256 256 block16 block17))) (append 5059 768 768 (append 5059 256 512 block18 (append 5315 256 256 block19 block20)) (append 5827 256 512 block21 (append 6083 256 256 block22 block23))))) (append 6595 3072 3072 (append 6595 1536 1536 (append 6595 768 768 (append 6595 256 512 block24 (append 6851 256 256 block25 block26)) (append 7363 256 512 block27 (append 7619 256 256 block28 block29))) (append 8131 768 768 (append 8131 256 512 block30 (append 8387 256 256 block31 block32)) (append 8899 256 512 block33 (append 9155 256 256 block34 block35)))) (append 9667 1536 1536 (append 9667 768 768 (append 9667 256 512 block36 (append 9923 256 256 block37 block38)) (append 10435 256 512 block39 (append 10691 256 256 block40 block41))) (append 11203 768 768 (append 11203 256 512 block42 (append 11459 256 256 block43 block44)) (append 11971 256 512 block45 (append 12227 256 256 block46 block47)))))) (append 12739 6144 6400 (append 12739 3072 3072 (append 12739 1536 1536 (append 12739 768 768 (append 12739 256 512 block48 (append 12995 256 256 block49 block50)) (append 13507 256 512 block51 (append 13763 256 256 block52 block53))) (append 14275 768 768 (append 14275 256 512 block54 (append 14531 256 256 block55 block56)) (append 15043 256 512 block57 (append 15299 256 256 block58 block59)))) (append 15811 1536 1536 (append 15811 768 768 (append 15811 256 512 block60 (append 16067 256 256 block61 block62)) (append 16579 256 512 block63 (append 16835 256 256 block64 block65))) (append 17347 768 768 (append 17347 256 512 block66 (append 17603 256 256 block67 block68)) (append 18115 256 512 block69 (append 18371 256 256 block70 block71))))) (append 18883 3072 3328 (append 18883 1536 1536 (append 18883 768 768 (append 18883 256 512 block72 (append 19139 256 256 block73 block74)) (append 19651 256 512 block75 (append 19907 256 256 block76 block77))) (append 20419 768 768 (append 20419 256 512 block78 (append 20675 256 256 block79 block80)) (append 21187 256 512 block81 (append 21443 256 256 block82 block83)))) (append 21955 1536 1792 (append 21955 768 768 (append 21955 256 512 block84 (append 22211 256 256 block85 block86)) (append 22723 256 512 block87 (append 22979 256 256 block88 block89))) (append 23491 768 1024 (append 23491 256 512 block90 (append 23747 256 256 block91 block92)) (append 24259 512 512 (append 24259 256 256 block93 block94) (append 24771 256 256 block95 block96))))))) (append 25283 12288 12544 (append 25283 6144 6144 (append 25283 3072 3072 (append 25283 1536 1536 (append 25283 768 768 (append 25283 256 512 block97 (append 25539 256 256 block98 block99)) (append 26051 256 512 block100 (append 26307 256 256 block101 block102))) (append 26819 768 768 (append 26819 256 512 block103 (append 27075 256 256 block104 block105)) (append 27587 256 512 block106 (append 27843 256 256 block107 block108)))) (append 28355 1536 1536 (append 28355 768 768 (append 28355 256 512 block109 (append 28611 256 256 block110 block111)) (append 29123 256 512 block112 (append 29379 256 256 block113 block114))) (append 29891 768 768 (append 29891 256 512 block115 (append 30147 256 256 block116 block117)) (append 30659 256 512 block118 (append 30915 256 256 block119 block120))))) (append 31427 3072 3072 (append 31427 1536 1536 (append 31427 768 768 (append 31427 256 512 block121 (append 31683 256 256 block122 block123)) (append 32195 256 512 block124 (append 32451 256 256 block125 block126))) (append 32963 768 768 (append 32963 256 512 block127 (append 33219 256 256 block128 block129)) (append 33731 256 512 block130 (append 33987 256 256 block131 block132)))) (append 34499 1536 1536 (append 34499 768 768 (append 34499 256 512 block133 (append 34755 256 256 block134 block135)) (append 35267 256 512 block136 (append 35523 256 256 block137 block138))) (append 36035 768 768 (append 36035 256 512 block139 (append 36291 256 256 block140 block141)) (append 36803 256 512 block142 (append 37059 256 256 block143 block144)))))) (append 37571 6144 6400 (append 37571 3072 3072 (append 37571 1536 1536 (append 37571 768 768 (append 37571 256 512 block145 (append 37827 256 256 block146 block147)) (append 38339 256 512 block148 (append 38595 256 256 block149 block150))) (append 39107 768 768 (append 39107 256 512 block151 (append 39363 256 256 block152 block153)) (append 39875 256 512 block154 (append 40131 256 256 block155 block156)))) (append 40643 1536 1536 (append 40643 768 768 (append 40643 256 512 block157 (append 40899 256 256 block158 block159)) (append 41411 256 512 block160 (append 41667 256 256 block161 block162))) (append 42179 768 768 (append 42179 256 512 block163 (append 42435 256 256 block164 block165)) (append 42947 256 512 block166 (append 43203 256 256 block167 block168))))) (append 43715 3072 3328 (append 43715 1536 1536 (append 43715 768 768 (append 43715 256 512 block169 (append 43971 256 256 block170 block171)) (append 44483 256 512 block172 (append 44739 256 256 block173 block174))) (append 45251 768 768 (append 45251 256 512 block175 (append 45507 256 256 block176 block177)) (append 46019 256 512 block178 (append 46275 256 256 block179 block180)))) (append 46787 1536 1792 (append 46787 768 768 (append 46787 256 512 block181 (append 47043 256 256 block182 block183)) (append 47555 256 512 block184 (append 47811 256 256 block185 block186))) (append 48323 768 1024 (append 48323 256 512 block187 (append 48579 256 256 block188 block189)) (append 49091 512 512 (append 49091 256 256 block190 block191) (append 49603 256 256 block192 block193)))))))) (append 50115 24832 25054 (append 50115 12288 12544 (append 50115 6144 6144 (append 50115 3072 3072 (append 50115 1536 1536 (append 50115 768 768 (append 50115 256 512 block194 (append 50371 256 256 block195 block196)) (append 50883 256 512 block197 (append 51139 256 256 block198 block199))) (append 51651 768 768 (append 51651 256 512 block200 (append 51907 256 256 block201 block202)) (append 52419 256 512 block203 (append 52675 256 256 block204 block205)))) (append 53187 1536 1536 (append 53187 768 768 (append 53187 256 512 block206 (append 53443 256 256 block207 block208)) (append 53955 256 512 block209 (append 54211 256 256 block210 block211))) (append 54723 768 768 (append 54723 256 512 block212 (append 54979 256 256 block213 block214)) (append 55491 256 512 block215 (append 55747 256 256 block216 block217))))) (append 56259 3072 3072 (append 56259 1536 1536 (append 56259 768 768 (append 56259 256 512 block218 (append 56515 256 256 block219 block220)) (append 57027 256 512 block221 (append 57283 256 256 block222 block223))) (append 57795 768 768 (append 57795 256 512 block224 (append 58051 256 256 block225 block226)) (append 58563 256 512 block227 (append 58819 256 256 block228 block229)))) (append 59331 1536 1536 (append 59331 768 768 (append 59331 256 512 block230 (append 59587 256 256 block231 block232)) (append 60099 256 512 block233 (append 60355 256 256 block234 block235))) (append 60867 768 768 (append 60867 256 512 block236 (append 61123 256 256 block237 block238)) (append 61635 256 512 block239 (append 61891 256 256 block240 block241)))))) (append 62403 6144 6400 (append 62403 3072 3072 (append 62403 1536 1536 (append 62403 768 768 (append 62403 256 512 block242 (append 62659 256 256 block243 block244)) (append 63171 256 512 block245 (append 63427 256 256 block246 block247))) (append 63939 768 768 (append 63939 256 512 block248 (append 64195 256 256 block249 block250)) (append 64707 256 512 block251 (append 64963 256 256 block252 block253)))) (append 65475 1536 1536 (append 65475 768 768 (append 65475 256 512 block254 (append 65731 256 256 block255 block256)) (append 66243 256 512 block257 (append 66499 256 256 block258 block259))) (append 67011 768 768 (append 67011 256 512 block260 (append 67267 256 256 block261 block262)) (append 67779 256 512 block263 (append 68035 256 256 block264 block265))))) (append 68547 3072 3328 (append 68547 1536 1536 (append 68547 768 768 (append 68547 256 512 block266 (append 68803 256 256 block267 block268)) (append 69315 256 512 block269 (append 69571 256 256 block270 block271))) (append 70083 768 768 (append 70083 256 512 block272 (append 70339 256 256 block273 block274)) (append 70851 256 512 block275 (append 71107 256 256 block276 block277)))) (append 71619 1536 1792 (append 71619 768 768 (append 71619 256 512 block278 (append 71875 256 256 block279 block280)) (append 72387 256 512 block281 (append 72643 256 256 block282 block283))) (append 73155 768 1024 (append 73155 256 512 block284 (append 73411 256 256 block285 block286)) (append 73923 512 512 (append 73923 256 256 block287 block288) (append 74435 256 256 block289 block290))))))) (append 74947 12544 12510 (append 74947 6144 6400 (append 74947 3072 3072 (append 74947 1536 1536 (append 74947 768 768 (append 74947 256 512 block291 (append 75203 256 256 block292 block293)) (append 75715 256 512 block294 (append 75971 256 256 block295 block296))) (append 76483 768 768 (append 76483 256 512 block297 (append 76739 256 256 block298 block299)) (append 77251 256 512 block300 (append 77507 256 256 block301 block302)))) (append 78019 1536 1536 (append 78019 768 768 (append 78019 256 512 block303 (append 78275 256 256 block304 block305)) (append 78787 256 512 block306 (append 79043 256 256 block307 block308))) (append 79555 768 768 (append 79555 256 512 block309 (append 79811 256 256 block310 block311)) (append 80323 256 512 block312 (append 80579 256 256 block313 block314))))) (append 81091 3072 3328 (append 81091 1536 1536 (append 81091 768 768 (append 81091 256 512 block315 (append 81347 256 256 block316 block317)) (append 81859 256 512 block318 (append 82115 256 256 block319 block320))) (append 82627 768 768 (append 82627 256 512 block321 (append 82883 256 256 block322 block323)) (append 83395 256 512 block324 (append 83651 256 256 block325 block326)))) (append 84163 1536 1792 (append 84163 768 768 (append 84163 256 512 block327 (append 84419 256 256 block328 block329)) (append 84931 256 512 block330 (append 85187 256 256 block331 block332))) (append 85699 768 1024 (append 85699 256 512 block333 (append 85955 256 256 block334 block335)) (append 86467 512 512 (append 86467 256 256 block336 block337) (append 86979 256 256 block338 block339)))))) (append 87491 6144 6366 (append 87491 3072 3072 (append 87491 1536 1536 (append 87491 768 768 (append 87491 256 512 block340 (append 87747 256 256 block341 block342)) (append 88259 256 512 block343 (append 88515 256 256 block344 block345))) (append 89027 768 768 (append 89027 256 512 block346 (append 89283 256 256 block347 block348)) (append 89795 256 512 block349 (append 90051 256 256 block350 block351)))) (append 90563 1536 1536 (append 90563 768 768 (append 90563 256 512 block352 (append 90819 256 256 block353 block354)) (append 91331 256 512 block355 (append 91587 256 256 block356 block357))) (append 92099 768 768 (append 92099 256 512 block358 (append 92355 256 256 block359 block360)) (append 92867 256 512 block361 (append 93123 256 256 block362 block363))))) (append 93635 3072 3294 (append 93635 1536 1536 (append 93635 768 768 (append 93635 256 512 block364 (append 93891 256 256 block365 block366)) (append 94403 256 512 block367 (append 94659 256 256 block368 block369))) (append 95171 768 768 (append 95171 256 512 block370 (append 95427 256 256 block371 block372)) (append 95939 256 512 block373 (append 96195 256 256 block374 block375)))) (append 96707 1536 1758 (append 96707 768 768 (append 96707 256 512 block376 (append 96963 256 256 block377 block378)) (append 97475 256 512 block379 (append 97731 256 256 block380 block381))) (append 98243 768 990 (append 98243 256 512 block382 (append 98499 256 256 block383 block384)) (append 99011 512 478 (append 99011 256 256 block385 block386) (append 99523 256 222 block387 block388)))))))))

theorem finite : OMA.R_oeis_a304943_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh
  exact check_sound (allBlocks n hl (by omega)) hh

end A304943Certificate

theorem OMA.solution : OMA.R_oeis_a304943_R1_H2_R1_H2_R1.H1 := A304943Certificate.finite
