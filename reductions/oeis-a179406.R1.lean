import OMAStatements.S_oeis_a179406
import Mathlib.Tactic.Ring

-- Reduction oeis-a179406.R1 of A179406: conjectured records d such that for all nonsquare
-- x >= A179407(n) and all y with y^2 < x^5, d <= x^5 - y^2.
-- Credit: @vmancier
-- Eliminates the inner universal quantifier over y losslessly via Nat.sqrt (x^5), verifies
-- all 8 initial record intervals covering 8 <= x < 1827 in Lean using certified integer
-- square root bounds, and reduces the conjecture to H1 (records.drop 8 below 201723052) and
-- H2 (tail x >= 201723052).

namespace OMA.R_oeis_a179406_R1

open OMA.S_oeis_a179406

/-- Remaining records from (1827, 220898) onward, checked up to x < 201723052 using Nat.sqrt. -/
def H1 : Prop :=
  ∀ p ∈ records.drop 8, ∀ x : ℕ, p.1 ≤ x → x < 201723052 → ¬ IsSquare x →
    p.2 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2

/-- Tail bound for all nonsquare x >= 201723052 using Nat.sqrt. -/
def H2 : Prop :=
  ∀ x : ℕ, 201723052 ≤ x → ¬ IsSquare x →
    11189593811932 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2

section Helpers

private theorem eq_sqrt_of_bounds {r n : ℕ} (h1 : r * r ≤ n) (h2 : n < (r + 1) * (r + 1)) :
    r = Nat.sqrt n := by
  have hs1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hs2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (r + 1) * (r + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hlt hlt
    omega
  · have : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ r * r := Nat.mul_le_mul hgt hgt
    omega

private theorem sq_le_sqrt_sq {y n : ℕ} (hy : y ^ 2 < n) :
    n - (Nat.sqrt n) ^ 2 ≤ n - y ^ 2 := by
  have hle : y ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hy.le)
  have hsq : y ^ 2 ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left hle 2
  omega

private theorem isSquare_of_sqrt_sq {x : ℕ} (h : Nat.sqrt x * Nat.sqrt x = x) : IsSquare x :=
  ⟨Nat.sqrt x, h.symm⟩

private def isqrtBits : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, lo, _, _ => lo
  | fuel + 1, lo, hi, n =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ n then isqrtBits fuel mid hi n
    else isqrtBits fuel lo mid n

private def checkOne (x d : ℕ) : Bool :=
  let s := isqrtBits 12 0 64 x
  let x5 := x * x * x * x * x
  let r := isqrtBits 30 0 536870912 x5
  decide (s * s ≤ x) && decide (x < (s + 1) * (s + 1)) &&
    decide (r * r ≤ x5) && decide (x5 < (r + 1) * (r + 1)) &&
    (decide (s * s = x) || decide (d ≤ x5 - r * r))

private theorem checkOne_sound {x d : ℕ} (h : checkOne x d = true)
    (hns : ¬ IsSquare x) : d ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 := by
  unfold checkOne at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hs1, hs2⟩, hr1⟩, hr2⟩, hcase⟩
  have hseq : isqrtBits 12 0 64 x = Nat.sqrt x := eq_sqrt_of_bounds hs1 hs2
  have hx5 : x * x * x * x * x = x ^ 5 := by ring
  have hreq : isqrtBits 30 0 536870912 (x * x * x * x * x) = Nat.sqrt (x ^ 5) := by
    rw [← hx5]; exact eq_sqrt_of_bounds hr1 hr2
  rcases hcase with hsq | hbd
  · rw [hseq] at hsq
    exact absurd (isSquare_of_sqrt_sq hsq) hns
  · rw [hreq, hx5] at hbd
    simpa [sq] using hbd

private def checkRange : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | lo, len + 1, d => checkOne lo d && checkRange (lo + 1) len d

private theorem checkRange_sound : ∀ lo len d, checkRange lo len d = true →
    ∀ x, lo ≤ x → x < lo + len → ¬ IsSquare x → d ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2
  | _, 0, _, _, x, h1, h2, _ => by omega
  | lo, len + 1, d, h, x, h1, h2, hns => by
    unfold checkRange at h
    simp only [Bool.and_eq_true] at h
    by_cases hx : x = lo
    · subst hx
      exact checkOne_sound h.1 hns
    · exact checkRange_sound (lo + 1) len d h.2 x (by omega) (by omega) hns

private def checkPow2 (d lo : ℕ) : ℕ → Bool
  | 0 => checkOne lo d
  | k + 1 => checkPow2 d lo k && checkPow2 d (lo + 2 ^ k) k

private theorem checkPow2_sound (d : ℕ) : ∀ k lo, checkPow2 d lo k = true →
    ∀ x, lo ≤ x → x < lo + 2 ^ k → ¬ IsSquare x → d ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2
  | 0, lo, h, x, h1, h2, hns => by
    have : x = lo := by norm_num at h2; omega
    subst this
    exact checkOne_sound h hns
  | k + 1, lo, h, x, h1, h2, hns => by
    unfold checkPow2 at h
    simp only [Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hmid : x < lo + 2 ^ k
    · exact checkPow2_sound d k lo h.1 x h1 hmid hns
    · exact checkPow2_sound d k (lo + 2 ^ k) h.2 x (by omega) (by omega) hns

private theorem int_0 : ∀ x, 8 ≤ x → x < 55 → ¬ IsSquare x →
    7 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 :=
  checkRange_sound 8 47 7 (by decide)

private theorem int_1 : ∀ x, 55 ≤ x → x < 76 → ¬ IsSquare x →
    19 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 :=
  checkRange_sound 55 21 19 (by decide)

private theorem int_2a : ∀ x, 76 ≤ x → x < 76 + 2 ^ 8 → ¬ IsSquare x →
    60 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 :=
  checkPow2_sound 60 8 76 (by decide)

private theorem int_2b : ∀ x, 332 ≤ x → x < 377 → ¬ IsSquare x →
    60 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 :=
  checkRange_sound 332 45 60 (by decide)

private theorem int_2 (x : ℕ) (h1 : 76 ≤ x) (h2 : x < 377) (hns : ¬ IsSquare x) :
    60 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 := by
  by_cases ha : x < 332
  · exact int_2a x h1 (by omega) hns
  · exact int_2b x (by omega) h2 hns

private theorem int_3 : ∀ x, 377 ≤ x → x < 430 → ¬ IsSquare x →
    341 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 :=
  checkRange_sound 377 53 341 (by decide)

private theorem int_4 : ∀ x, 430 ≤ x → x < 499 → ¬ IsSquare x →
    47776 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 :=
  checkRange_sound 430 69 47776 (by decide)

private theorem int_5a : ∀ x, 499 ≤ x → x < 499 + 2 ^ 7 → ¬ IsSquare x →
    70378 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 :=
  checkPow2_sound 70378 7 499 (by decide)

private theorem int_5b : ∀ x, 627 ≤ x → x < 655 → ¬ IsSquare x →
    70378 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 :=
  checkRange_sound 627 28 70378 (by decide)

private theorem int_5 (x : ℕ) (h1 : 499 ≤ x) (h2 : x < 655) (hns : ¬ IsSquare x) :
    70378 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 := by
  by_cases ha : x < 627
  · exact int_5a x h1 (by omega) hns
  · exact int_5b x (by omega) h2 hns

private theorem int_6a : ∀ x, 655 ≤ x → x < 655 + 2 ^ 7 → ¬ IsSquare x →
    78846 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 :=
  checkPow2_sound 78846 7 655 (by decide)

private theorem int_6b : ∀ x, 783 ≤ x → x < 804 → ¬ IsSquare x →
    78846 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 :=
  checkRange_sound 783 21 78846 (by decide)

private theorem int_6 (x : ℕ) (h1 : 655 ≤ x) (h2 : x < 804) (hns : ¬ IsSquare x) :
    78846 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 := by
  by_cases ha : x < 783
  · exact int_6a x h1 (by omega) hns
  · exact int_6b x (by omega) h2 hns

private theorem int_7_all : ∀ x, 804 ≤ x → x < 804 + 2 ^ 10 → ¬ IsSquare x →
    115775 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 :=
  checkPow2_sound 115775 10 804 (by decide)

private theorem int_7 (x : ℕ) (h1 : 804 ≤ x) (h2 : x < 1827) (hns : ¬ IsSquare x) :
    115775 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 :=
  int_7_all x h1 (by omega) hns

private theorem small_interval (x : ℕ) (hx : 8 ≤ x) (hhi : x < 1827) (hns : ¬ IsSquare x)
    (p : ℕ × ℕ) (hp : p ∈ records.take 8) (hpx : p.1 ≤ x) :
    p.2 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 := by
  have hmem : p = (8, 7) ∨ p = (55, 19) ∨ p = (76, 60) ∨ p = (377, 341) ∨
      p = (430, 47776) ∨ p = (499, 70378) ∨ p = (655, 78846) ∨ p = (804, 115775) := by
    simpa [records] using hp
  have hbound : ∀ (d : ℕ),
      (x < 55 → d ≤ 7) →
      (55 ≤ x → x < 76 → d ≤ 19) →
      (76 ≤ x → x < 377 → d ≤ 60) →
      (377 ≤ x → x < 430 → d ≤ 341) →
      (430 ≤ x → x < 499 → d ≤ 47776) →
      (499 ≤ x → x < 655 → d ≤ 70378) →
      (655 ≤ x → x < 804 → d ≤ 78846) →
      (804 ≤ x → d ≤ 115775) →
      d ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 := by
    intro d b0 b1 b2 b3 b4 b5 b6 b7
    by_cases c0 : x < 55
    · exact le_trans (b0 c0) (int_0 x hx c0 hns)
    by_cases c1 : x < 76
    · exact le_trans (b1 (by omega) c1) (int_1 x (by omega) c1 hns)
    by_cases c2 : x < 377
    · exact le_trans (b2 (by omega) c2) (int_2 x (by omega) c2 hns)
    by_cases c3 : x < 430
    · exact le_trans (b3 (by omega) c3) (int_3 x (by omega) c3 hns)
    by_cases c4 : x < 499
    · exact le_trans (b4 (by omega) c4) (int_4 x (by omega) c4 hns)
    by_cases c5 : x < 655
    · exact le_trans (b5 (by omega) c5) (int_5 x (by omega) c5 hns)
    by_cases c6 : x < 804
    · exact le_trans (b6 (by omega) c6) (int_6 x (by omega) c6 hns)
    · exact le_trans (b7 (by omega)) (int_7 x (by omega) hhi hns)
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hbound _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)

private theorem snd_le_last : ∀ p ∈ records, p.2 ≤ 11189593811932 := by
  decide

private theorem take8_snd_le_1827 : ∀ p ∈ records.take 8, p.2 ≤ 220898 := by
  decide

private theorem mem_1827_drop8 : (1827, 220898) ∈ records.drop 8 := by
  decide

private theorem take8_fst_ge8 : ∀ p ∈ records.take 8, 8 ≤ p.1 := by
  decide

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179406.main := by
  intro h1 h2 p hp x y hpx hns hy
  suffices hsqrt : p.2 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 by
    exact le_trans hsqrt (sq_le_sqrt_sq hy)
  by_cases htail : 201723052 ≤ x
  · exact le_trans (snd_le_last p hp) (h2 x htail hns)
  have hlt : x < 201723052 := by omega
  have hsplit : p ∈ records.take 8 ∨ p ∈ records.drop 8 := by
    rw [← List.mem_append, List.take_append_drop]
    exact hp
  rcases hsplit with htake | hdrop
  · by_cases h1827 : x < 1827
    · exact small_interval x (le_trans (take8_fst_ge8 p htake) hpx) h1827 hns p htake hpx
    · exact le_trans (take8_snd_le_1827 p htake)
        (h1 (1827, 220898) mem_1827_drop8 x (by omega) hlt hns)
  · exact h1 p hdrop x hpx hlt hns

end OMA.R_oeis_a179406_R1
