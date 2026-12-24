import OMAStatements.S_mo_185229
import Mathlib

open OMA.S_mo_185229

namespace OMA.P_mo_185229

lemma divTwo (x : ℤ) : 2 ∣ x * (x + 1) := by
  have h := Int.mod_modEq x 2
  have e := h.mul (h.add (Int.ModEq.refl 1))
  have b : 0 ≤ x % 2 ∧ x % 2 < 2 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  apply Int.modEq_zero_iff_dvd.mp
  apply e.symm.trans
  generalize x % 2 = r at b ⊢
  obtain ⟨lo, hi⟩ := b
  interval_cases r <;> decide

lemma divTwoSub (x : ℤ) : 2 ∣ x * (x - 1) := by
  convert divTwo (x - 1) using 1 <;> ring

lemma divSix (x : ℤ) : 6 ∣ (x - 1) * x * (x + 1) := by
  have h := Int.mod_modEq x 6
  have e := ((h.sub (Int.ModEq.refl 1)).mul h).mul (h.add (Int.ModEq.refl 1))
  have b : 0 ≤ x % 6 ∧ x % 6 < 6 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  apply Int.modEq_zero_iff_dvd.mp
  apply e.symm.trans
  generalize x % 6 = r at b ⊢
  obtain ⟨lo, hi⟩ := b
  interval_cases r <;> decide

lemma divTwentyFour (x : ℤ) : 24 ∣ (x - 1) * x * (x + 1) * (x + 2) := by
  have h := Int.mod_modEq x 24
  have e := (((h.sub (Int.ModEq.refl 1)).mul h).mul (h.add (Int.ModEq.refl 1))).mul (h.add (Int.ModEq.refl 2))
  have b : 0 ≤ x % 24 ∧ x % 24 < 24 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  apply Int.modEq_zero_iff_dvd.mp
  apply e.symm.trans
  generalize x % 24 = r at b ⊢
  obtain ⟨lo, hi⟩ := b
  interval_cases r <;> decide

lemma divFour (x : ℤ) : 4 ∣ x * x * (x * x - 5) := by
  have h := Int.mod_modEq x 4
  have e := (h.mul h).mul ((h.mul h).sub (Int.ModEq.refl 5))
  have b : 0 ≤ x % 4 ∧ x % 4 < 4 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  apply Int.modEq_zero_iff_dvd.mp
  apply e.symm.trans
  generalize x % 4 = r at b ⊢
  obtain ⟨lo, hi⟩ := b
  interval_cases r <;> decide

lemma parity (S : SurfaceHRRData) : 2 ∣ S.L2 - S.LK := S.wu_parity

def rr (S : SurfaceHRRData) : ℚ := ((S.L2 : ℚ) - S.LK) / 2 + S.chiO

def poly (S : SurfaceHRRData) (n : ℚ) : ℚ :=
  rr S * (rr S + 1) / 2 - n * n * (((S.L2 : ℚ) - S.LK) / 2)
  + (n - 1) * n * (n + 1) / 6 * S.LK
  - (n - 1) * n * (n + 1) * (n + 2) / 24 * S.K2
  + n * n * (n * n - 5) / 4 * S.chiO

lemma castChi (S : SurfaceHRRData) : (chiL S : ℚ) = rr S := by
  unfold chiL rr
  simp only [Int.cast_add, Int.cast_div_charZero (parity S), Int.cast_sub, Int.cast_ofNat]

lemma castUniversal (S : SurfaceHRRData) (n : ℤ) : (universalChi S n : ℚ) = poly S n := by
  unfold universalChi poly
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Int.cast_div_charZero (parity S), Int.cast_div_charZero (divTwo (chiL S)),
    Int.cast_div_charZero (divSix n), Int.cast_div_charZero (divTwentyFour n),
    Int.cast_div_charZero (divFour n), castChi]
  norm_num

lemma sumOne (n : ℕ) : sumNat n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, ih, Nat.cast_succ]

lemma sumLin (n : ℕ) : sumNat n (fun j => j) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => norm_num [sumNat]
  | succ n ih => simp only [sumNat, ih, Nat.cast_succ]; ring

lemma sumSq (n : ℕ) (a b : ℚ) :
    sumNat n (fun j => a * (j : ℚ) * j + b * j) =
      a * n * ((n : ℚ) - 1) * (2 * n - 1) / 6 + b * n * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => norm_num [sumNat]
  | succ n ih => simp only [sumNat, ih, Nat.cast_succ]; ring

lemma sumCongr (n : ℕ) (f g : ℕ → ℚ) (h : ∀ j < n, f j = g j) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat, sumNat, ih (fun j hj => h j (by omega)), h n (by omega)]

lemma symTop (S : SurfaceHRRData) (r : ℕ) :
    (chSymOmega S r).ch2 =
      (((S.K2 : ℚ) - 4 * S.c2) / 2) * ((r : ℚ) + 1) * r * (2 * ((r : ℚ) + 1) - 1) / 6
      + ((r : ℚ) * S.c2) * ((r : ℚ) + 1) * r / 2 := by
  unfold chSymOmega
  dsimp only
  rw [sumCongr (r + 1) _ (fun j => (((S.K2 : ℚ) - 4 * S.c2) / 2) * (j : ℚ) * j
      + ((r : ℚ) * S.c2) * j) (by
    intro j hj
    rw [Nat.cast_sub (by omega : j ≤ r)]
    ring), sumSq, Nat.cast_succ]
  ring

lemma hrrLineSym (S : SurfaceHRRData) (b : ℤ) (r : ℕ) :
    hrrSurface S (chMul (chLine S 2 b) (chSymOmega S r)) =
      ((r : ℚ) + 1) * (S.chiO + 2 * S.L2 + (2 * (b : ℚ) - 1) * S.LK
        + ((b : ℚ) * b - b) / 2 * S.K2)
      + ((r : ℚ) + 1) * r / 2 * (2 * S.LK + ((b : ℚ) - 1 / 2) * S.K2)
      + (chSymOmega S r).ch2 := by
  unfold hrrSurface chMul tdSurface chLine
  simp only [Int.cast_ofNat]
  change _ + _ + _ + _ + _ = _
  have hr : (chSymOmega S r).rk = (r : ℚ) + 1 := by simp [chSymOmega, sumOne]
  have hl : (chSymOmega S r).c1L = 0 := rfl
  have hk : (chSymOmega S r).c1K = ((r : ℚ) + 1) * r / 2 := by
    change sumNat (r + 1) (fun j => j) = _
    rw [sumLin, Nat.cast_succ]
    ring
  rw [hr, hl, hk]
  ring

lemma jump (S : SurfaceHRRData) (k : ℤ) :
    poly S k - poly S ((k : ℚ) - 2) = chiExcep S k := by
  have hN : (S.c2 : ℚ) = 12 * S.chiO - S.K2 := by
    have h : S.c2 = 12 * S.chiO - S.K2 := by linarith [S.noether]
    exact_mod_cast h
  unfold chiExcep
  split
  · rename_i hk
    have hr : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have hrq : ((-k).toNat : ℚ) = -(k : ℚ) := by exact_mod_cast hr
    rw [hrrLineSym, symTop, hN, hrq]
    norm_num [poly, rr]
    <;> ring
  · split
    · rename_i hk h
      subst k
      norm_num [poly, rr] <;> ring
    · rename_i hk hk'
      have hr : ((k - 2).toNat : ℤ) = k - 2 := Int.toNat_of_nonneg (by omega)
      have hrq : ((k - 2).toNat : ℚ) = (k : ℚ) - 2 := by exact_mod_cast hr
      rw [hrrLineSym, symTop, hN, hrq]
      push_cast
      unfold poly rr
      ring

def system (S : SurfaceHRRData) : HilbertTwoSystem S where
  chiHilb := universalChi S
  chi_zero := by simp [universalChi]
  chi_neg_one := by
    apply Int.cast_injective (α := ℚ)
    rw [castUniversal, Int.cast_div_charZero (divTwoSub (chiL S))]
    push_cast
    rw [castChi]
    unfold poly rr
    ring
  equiv_jump k := by
    simp only [Int.cast_sub, Int.cast_ofNat, castUniversal]
    exact jump S k

lemma unique (S : SurfaceHRRData) (H : HilbertTwoSystem S) (n : ℤ) :
    H.chiHilb n = universalChi S n := by
  have step (k : ℤ) : H.chiHilb k - H.chiHilb (k - 2) =
      universalChi S k - universalChi S (k - 2) := by
    exact Int.cast_injective (α := ℚ) ((H.equiv_jump k).trans ((system S).equiv_jump k).symm)
  suffices h : H.chiHilb n = universalChi S n ∧ H.chiHilb (n - 1) = universalChi S (n - 1) from h.1
  refine Int.inductionOn' n 0 ?_ ?_ ?_
  · exact ⟨H.chi_zero.trans (system S).chi_zero.symm,
      H.chi_neg_one.trans (system S).chi_neg_one.symm⟩
  · intro k _ hk
    have e := step (k + 1)
    rw [show k + 1 - 2 = k - 1 by omega, hk.2, sub_left_inj] at e
    exact ⟨e, by simpa only [show k + 1 - 1 = k by omega] using hk.1⟩
  · intro k _ hk
    refine ⟨hk.2, ?_⟩
    have e := step k
    rw [hk.1, sub_right_inj] at e
    simpa only [show k - 1 - 1 = k - 2 by omega] using e

lemma value (S : SurfaceHRRData) (H : HilbertTwoSystem S) (n : ℤ) :
    (H.chiHilb n : ℚ) = poly S n := by rw [unique, castUniversal]

lemma scaled (S : SurfaceHRRData) (H : HilbertTwoSystem S) (n : ℤ) :
    24 * H.chiHilb n =
      12 * chiL S * (chiL S + 1)
      - 12 * n * n * (S.L2 - S.LK)
      + 4 * n * (n * n - 1) * S.LK
      - (n - 1) * n * (n + 1) * (n + 2) * S.K2
      + 6 * n * n * (n * n - 5) * S.chiO := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [value, castChi]
  unfold poly
  ring

lemma planeParity (d : ℤ) : 2 ∣ d * d - -3 * d := by
  obtain ⟨m, hm⟩ := divTwo d
  refine ⟨m + d, ?_⟩
  linarith

end OMA.P_mo_185229

open OMA.P_mo_185229

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_185229.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a b
    dsimp only
    refine ⟨?_, ?_, ?_⟩ <;> apply Int.cast_injective (α := ℚ) <;>
      simp only [Int.cast_div_charZero (divTwo _), Int.cast_div_charZero (divTwoSub _),
        Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] <;> ring
  · exact fun S => ⟨⟨system S⟩, fun H n => ⟨unique S H n, scaled S H n⟩⟩
  · intro S
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨S.chiO, S.K2, S.c2, S.noether, S.K2 - 2 * S.LK + S.L2, S.K2 - S.LK, ?_⟩,
        rfl, rfl, rfl, rfl⟩
      obtain ⟨m, hm⟩ := S.wu_parity
      exact ⟨m, by linarith⟩
    · intro H
      have e := H.equiv_jump 1
      norm_num [chiExcep] at e
      exact Int.cast_injective (α := ℚ) (sub_eq_zero.mp e)
    · intro T H HT ho hk hl hm n
      apply Int.cast_injective (α := ℚ)
      rw [value, value]
      push_cast
      have hlq : (T.L2 : ℚ) = S.K2 - 2 * S.LK + S.L2 := by exact_mod_cast hl
      have hmq : (T.LK : ℚ) = S.K2 - S.LK := by exact_mod_cast hm
      simp only [poly, rr, ho, hk, hlq, hmq]
      ring
  · intro S H dS n ho hk
    simpa only [ho, hk, mul_one] using scaled S H n
  · intro d
    refine ⟨⟨⟨1, 9, 3, by decide, d * d, -3 * d, planeParity d⟩, rfl, rfl, rfl, rfl⟩, ?_⟩
    intro S H ho hk hl hm
    have hp (n : ℤ) : 8 * H.chiHilb n =
        (d + n + 1) * (d + n + 2) * (d * d - 2 * d * n + 3 * d - n * n - 3 * n + 4) := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [value]
      simp only [poly, rr, ho, hk, hl, hm]
      push_cast
      ring
    refine ⟨hp, ?_, ?_, ?_⟩
    · have hdiv : 2 ∣ (d + 1) * (d + 2) := by convert divTwo (d + 1) using 1 <;> ring
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_div_charZero hdiv]
      have h := congrArg (fun z : ℤ => (z : ℚ)) (hp (-d))
      push_cast at h ⊢
      linarith
    · nlinarith [hp (-d - 1)]
    · nlinarith [hp (-d - 2)]
  · intro S H n ho hk hm
    dsimp only
    have hp : 8 * H.chiHilb n = (S.L2 - 2 * n * n + 6) * (S.L2 - 2 * n * n + 4) := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [value]
      norm_num [poly, rr, ho, hk, hm]
      <;> ring
    refine ⟨hp, ?_⟩
    have hdiv : 2 ∣ S.L2 - 2 * n * n := by
      obtain ⟨m, he⟩ := S.wu_parity
      exact ⟨m - n * n, by linarith⟩
    apply Int.cast_injective (α := ℚ)
    have hprod : 2 ∣ ((S.L2 - 2 * n * n) / 2 + 3) * ((S.L2 - 2 * n * n) / 2 + 2) := by
      convert divTwoSub ((S.L2 - 2 * n * n) / 2 + 3) using 1 <;> ring
    rw [Int.cast_div_charZero hprod]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_div_charZero hdiv]
    have h := congrArg (fun z : ℤ => (z : ℚ)) hp
    push_cast at h
    linarith
  · intro S H n ho hk hm
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [value]
    norm_num [poly, rr, ho, hk, hm]
    <;> ring
