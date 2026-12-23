import OMAReductions.R_oeis_a272617_R1

/-!
For a modulus p with 10^6 = 1, the sandwich recurrence acts on the
residues of the index, the concatenation, and ten to the full length.
Six steps keep the length residue and make the concatenation update
affine in the index. Iterating six p steps gives the identity modulo p.
The resulting finite checks identify two full digit-width families
where every term is divisible by 7 or 13. The concatenation recurrence
and digit bounds use the method of BulletproofXXII in reduction R1
of this step, the merged work from PR 119548.
-/

namespace OMA.R_oeis_a272617_R1_H2_R2

open OMA.S_oeis_a272617 Function

set_option maxRecDepth 4096 in
set_option maxHeartbeats 24000000 in
private theorem width_divisibility :
    (∀ n k : ℕ, (Nat.digits 10 n).length = 15 + 42 * k → 7 ∣ a n) ∧
    (∀ n k : ℕ, (Nat.digits 10 n).length = 21 + 78 * k → 13 ∣ a n) := by
  let width (n : ℕ) : ℕ := (Nat.digits 10 n).length

  let block (n : ℕ) : List ℕ :=
    (List.range n).reverse.map (· + 1) ++ (List.range n).map (· + 1)

  have block_succ (n : ℕ) : block (n + 1) = (n + 1) :: (block n ++ [n + 1]) := by
    simp [block, List.range_succ, List.reverse_append]

  have fold_add_start (l : List ℕ) (x y : ℕ) :
      l.foldl (fun acc m => acc * 10 ^ width m + m) (x + y) =
        x * 10 ^ (l.map width).sum + l.foldl (fun acc m => acc * 10 ^ width m + m) y := by
    induction l generalizing x y with
    | nil => simp
    | cons m l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, pow_add]
      rw [show (x + y) * 10 ^ width m + m = x * 10 ^ width m + (y * 10 ^ width m + m) by ring,
        ih, mul_assoc]

  have sum_block (n : ℕ) : (block n |>.map width).sum = 2 *
      (((List.range n).map (· + 1)).map width).sum := by
    simp [block, List.map_reverse, two_mul]

  have value_succ (n : ℕ) :
      a (n + 1) = (n + 1) * 10 ^ ((block n |>.map width).sum + width (n + 1)) +
        a n * 10 ^ width (n + 1) + (n + 1) := by
    change ((block (n + 1)).foldl (fun acc m => acc * 10 ^ width m + m) 0) = _
    rw [block_succ, List.foldl_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [zero_mul, zero_add]
    rw [show n + 1 = (n + 1) + 0 by omega, fold_add_start, pow_add]
    change ((n + 1 + 0) * 10 ^ (List.map width (block n)).sum + a n) *
      10 ^ width (n + 1 + 0) + (n + 1 + 0) = _
    simp only [Nat.add_zero]
    ring

  let D (n : ℕ) : ℕ := (((List.range n).map (· + 1)).map width).sum

  have D_succ (n : ℕ) : D (n + 1) = D n + width (n + 1) := by
    simp [D, List.range_succ]

  have a_succ (n : ℕ) :
      a (n + 1) = (n + 1) * 10 ^ (2 * D n + width (n + 1)) +
        a n * 10 ^ width (n + 1) + (n + 1) := by
    have h := value_succ n
    rw [sum_block] at h
    exact h

  let State (p : ℕ) := ZMod p × ZMod p × ZMod p

  let point (p n : ℕ) : State p := (n, a n, (10 : ZMod p) ^ (2 * D n))

  let step {p : ℕ} (q : ZMod p) (s : State p) : State p :=
    (s.1 + 1, q * s.2.1 + (s.1 + 1) * (1 + q * s.2.2), q ^ 2 * s.2.2)

  have point_succ (p n d : ℕ) (hd : width (n + 1) = d) :
      point p (n + 1) = step ((10 : ZMod p) ^ d) (point p n) := by
    apply Prod.ext
    · simp [point, step]
    · apply Prod.ext
      · dsimp [point, step]
        rw [a_succ, hd]
        push_cast
        rw [pow_add]
        ring
      · dsimp [point, step]
        rw [D_succ, hd, Nat.mul_add, pow_add, mul_comm 2 d, pow_mul (10 : ZMod p) d]
        ring

  have point_advance (p n k d : ℕ) (h : ∀ j, n < j → j ≤ n + k → width j = d) :
      point p (n + k) = (step ((10 : ZMod p) ^ d))^[k] (point p n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n + (k + 1) = (n + k) + 1 by omega,
        point_succ p (n + k) d (h _ (by omega) (by omega)),
        Function.iterate_succ_apply' (step ((10 : ZMod p) ^ d)) k]
      exact congrArg _ (ih (fun j hj hj' => h j hj (by omega)))

  let bias {p : ℕ} (q P : ZMod p) : ZMod p := ((step q)^[6] (0, 0, P)).2.1

  let slope {p : ℕ} (q P : ZMod p) : ZMod p :=
    ((step q)^[6] (1, 0, P)).2.1 - bias q P

  have step_six_formula {p : ℕ} (q r v P : ZMod p) :
      (step q)^[6] (r, v, P) =
        (r + 6, q ^ 6 * v + slope q P * r + bias q P, q ^ 12 * P) := by
    apply Prod.ext
    · simp only [iterate_succ_apply', iterate_zero_apply, step]
      ring
    · apply Prod.ext
      · simp only [slope, bias, iterate_succ_apply', iterate_zero_apply, step]
        ring
      · simp only [iterate_succ_apply', iterate_zero_apply, step]
        ring

  have step_period_general {p : ℕ} (q : ZMod p) (hq : q ^ 6 = 1) (s : State p) :
      (step q)^[6 * p] s = s := by
    have hp : q ^ 12 = 1 := by rw [show 12 = 6 * 2 by decide, pow_mul, hq, one_pow]
    rcases s with ⟨r, v, P⟩
    have hiter (t : ℕ) :
        ((step q)^[6])^[t] (r, v, P) =
          (r + 6 * (t : ZMod p),
            v + (t : ZMod p) * (slope q P * r + bias q P) +
              3 * slope q P * (t : ZMod p) * ((t : ZMod p) - 1), P) := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [iterate_succ_apply', ih, step_six_formula, hq, hp, one_mul, one_mul]
        apply Prod.ext
        · push_cast; ring
        · apply Prod.ext
          · push_cast; ring
          · rfl
    rw [Function.iterate_mul, hiter]
    simp

  have step_period (p d : ℕ) (h10 : (10 : ZMod p) ^ 6 = 1) (s : State p) :
      (step ((10 : ZMod p) ^ d))^[6 * p] s = s := by
    apply step_period_general
    rw [← pow_mul, mul_comm d, pow_mul, h10, one_pow]

  have step_reduced (p d t : ℕ) (h10 : (10 : ZMod p) ^ 6 = 1) (s : State p) :
      (step ((10 : ZMod p) ^ d))^[t] s =
        (step ((10 : ZMod p) ^ d))^[t % (6 * p)] s := by
    have hmul (k : ℕ) : (step ((10 : ZMod p) ^ d))^[(6 * p) * k] s = s := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, step_period p d h10, ih]
    conv_lhs => rw [← Nat.mod_add_div t (6 * p)]
    rw [Function.iterate_add_apply, hmul]

  let endOf (w : ℕ) : ℕ := 10 ^ w - 1

  have endOf_step (w : ℕ) : endOf w + 9 * 10 ^ w = endOf (w + 1) := by
    simp only [endOf, pow_succ]
    have : 0 < (10 : ℕ) ^ w := by positivity
    omega

  have width_eq {n d : ℕ} (hd : 0 < d) (lo : endOf (d - 1) < n) (hi : n ≤ endOf d) :
      width n = d := by
    simp only [endOf] at lo hi
    have hp (k : ℕ) : 0 < 10 ^ k := by positivity
    have hlo : 10 ^ (d - 1) ≤ n := by have := hp (d - 1); omega
    have hhi : n < 10 ^ d := by have := hp d; omega
    have hl := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 hlo
    have hu := (Nat.digits_length_le_iff (by decide : 1 < 10) n).2 hhi
    dsimp only [width]
    omega

  have width_bounds {n : ℕ} (hn : 0 < n) :
      0 < width n ∧ endOf (width n - 1) < n ∧ n ≤ endOf (width n) := by
    have wpos : 0 < width n := by
      change 0 < (Nat.digits 10 n).length
      exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
    have hlo := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mp
      (show width n - 1 < width n by omega)
    have hhi := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 10)
    have ht : 0 < 10 ^ (width n - 1) := by positivity
    change n < 10 ^ width n at hhi
    exact ⟨wpos, by unfold endOf; omega, by unfold endOf; omega⟩

  let blockMap (p w : ℕ) : State p → State p :=
    (step ((10 : ZMod p) ^ (w + 1)))^[(9 * 10 ^ w) % (6 * p)]

  have block_advance (p w : ℕ) (h10 : (10 : ZMod p) ^ 6 = 1) :
      point p (endOf (w + 1)) = blockMap p w (point p (endOf w)) := by
    have hs : ∀ j, endOf w < j → j ≤ endOf w + 9 * 10 ^ w → width j = w + 1 := by
      intro j hj hj'
      rw [endOf_step] at hj'
      exact width_eq (d := w + 1) (by omega)
        (by simpa using hj) hj'
    rw [← endOf_step, point_advance p (endOf w) (9 * 10 ^ w) (w + 1) hs,
      step_reduced p (w + 1) (9 * 10 ^ w) h10]

  have ten_pow_period (p : ℕ) (h10 : (10 : ZMod p) ^ 6 = 1) :
      (10 : ZMod p) ^ (6 * p) = 1 := by rw [pow_mul, h10, one_pow]

  have blockMap_period (p w : ℕ) (hw : 0 < w)
      (h10 : (10 : ZMod p) ^ 6 = 1) (hc : 90 * 10 ^ (6 * p) ≡ 90 [MOD (6 * p)]) :
      blockMap p (w + 6 * p) = blockMap p w := by
    have hq : (10 : ZMod p) ^ (w + 6 * p + 1) = (10 : ZMod p) ^ (w + 1) := by
      rw [show w + 6 * p + 1 = (w + 1) + 6 * p by omega, pow_add, ten_pow_period p h10, mul_one]
    have hstep : (9 * 10 ^ (w + 6 * p)) % (6 * p) = (9 * 10 ^ w) % (6 * p) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
      change 9 * 10 ^ (j + 1 + 6 * p) % (6 * p) = 9 * 10 ^ (j + 1) % (6 * p)
      rw [show 9 * 10 ^ (j + 1 + 6 * p) = 10 ^ j * (90 * 10 ^ (6 * p)) by simp [pow_add]; ring,
        show 9 * 10 ^ (j + 1) = 10 ^ j * 90 by simp [pow_add]; ring]
      exact hc.mul_left _
    simp only [blockMap, hq, hstep]

  let endState (p k : ℕ) : State p :=
    Nat.rec (point p (endOf 1)) (fun i s => blockMap p (i + 1) s) k

  have point_end_eq (p k : ℕ) (h10 : (10 : ZMod p) ^ 6 = 1) :
      point p (endOf (k + 1)) = endState p k := by
    induction k with
    | zero => rfl
    | succ k ih => exact (block_advance p (k + 1) h10).trans (congrArg _ ih)

  have endState_period (p k : ℕ) (h10 : (10 : ZMod p) ^ 6 = 1)
      (hc : 90 * 10 ^ (6 * p) ≡ 90 [MOD (6 * p)]) (h0 : endState p (6 * p) = endState p 0) :
      endState p (k + 6 * p) = endState p k := by
    induction k with
    | zero => simpa only [zero_add] using h0
    | succ k ih =>
      rw [show k + 1 + 6 * p = (k + 6 * p) + 1 by omega]
      change blockMap p (k + 6 * p + 1) (endState p (k + 6 * p)) =
        blockMap p (k + 1) (endState p k)
      rw [show k + 6 * p + 1 = (k + 1) + 6 * p by omega,
        blockMap_period p (k + 1) (by omega) h10 hc, ih]

  have endState_period_mul (p k t : ℕ) (h10 : (10 : ZMod p) ^ 6 = 1)
      (hc : 90 * 10 ^ (6 * p) ≡ 90 [MOD (6 * p)]) (h0 : endState p (6 * p) = endState p 0) :
      endState p (k + (6 * p) * t) = endState p k := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, endState_period p _ h10 hc h0, ih]

  have step_neg_preserves {p : ℕ} (s : State p) (h : s.2 = (0, 1)) :
      (step (-1) s).2 = (0, 1) := by
    rcases s with ⟨r, v, q⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [step]

  have iter_neg_preserves {p : ℕ} (s : State p) (h : s.2 = (0, 1)) (k : ℕ) :
      ((step (-1))^[k] s).2 = (0, 1) := by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [Function.iterate_succ_apply']; exact step_neg_preserves _ ih

  have dvd_of_width (p r n k : ℕ) (h10 : (10 : ZMod p) ^ 6 = 1)
      (hc : 90 * 10 ^ (6 * p) ≡ 90 [MOD (6 * p)]) (h0 : endState p (6 * p) = endState p 0)
      (hseed : (endState p r).2 = (0, 1)) (hneg : (10 : ZMod p) ^ (r + 2) = -1)
      (hw : width n = r + 2 + (6 * p) * k) :
      p ∣ a n := by
    let d := r + 2 + (6 * p) * k
    let b := endOf (d - 1)
    have hn : 0 < n := by
      by_contra! h
      have : n = 0 := by omega
      simp [this, width] at hw
      omega
    have hbounds := width_bounds hn
    have hlo : b < n := by
      have hs : endOf (width n - 1) < n := hbounds.2.1
      simpa only [hw, b, d] using hs
    have hhi : n ≤ endOf d := by
      have hs : n ≤ endOf (width n) := hbounds.2.2
      simpa only [hw, d] using hs
    have hb : (point p b).2 = (0, 1) := by
      rw [show b = endOf (r + (6 * p) * k + 1) by dsimp [b, d]; congr 1; omega,
          point_end_eq p _ h10, endState_period_mul p r k h10 hc h0, hseed]
    have hq : (10 : ZMod p) ^ d = -1 := by
      dsimp [d]
      rw [pow_add, pow_mul, ten_pow_period p h10, one_pow, mul_one, hneg]
    have hbn : b + (n - b) = n := by omega
    have hsame : ∀ j, b < j → j ≤ b + (n - b) → width j = d := by
      intro j hj hj'
      apply width_eq (d := d) (by dsimp [d]; omega) hj
      exact hhi.trans' (by simpa only [hbn] using hj')
    have hp := point_advance p b (n - b) d hsame
    rw [hbn, hq] at hp
    have hnstate : (point p n).2 = (0, 1) := hp ▸ iter_neg_preserves (point p b) hb _
    have hz : (a n : ZMod p) = 0 := congrArg Prod.fst hnstate
    exact (ZMod.natCast_eq_zero_iff (a n) p).mp hz

  have value_7_0 : endState 7 0 = (2, 5, 1) := by decide

  have value_7_6 : endState 7 6 = (2, 6, 1) := by
    change blockMap 7 6 (blockMap 7 5 (blockMap 7 4 (blockMap 7 3 (blockMap 7 2 (blockMap 7 1 (endState 7 0)))))) = _
    rw [value_7_0]
    decide

  have value_7_12 : endState 7 12 = (2, 0, 1) := by
    change blockMap 7 12 (blockMap 7 11 (blockMap 7 10 (blockMap 7 9 (blockMap 7 8 (blockMap 7 7 (endState 7 6)))))) = _
    rw [value_7_6]
    decide

  have value_7_13 : endState 7 13 = (1, 0, 1) := by
    change blockMap 7 13 (endState 7 12) = _
    rw [value_7_12]
    decide

  have value_7_18 : endState 7 18 = (2, 1, 1) := by
    change blockMap 7 18 (blockMap 7 17 (blockMap 7 16 (blockMap 7 15 (blockMap 7 14 (endState 7 13))))) = _
    rw [value_7_13]
    decide

  have value_7_24 : endState 7 24 = (2, 2, 1) := by
    change blockMap 7 24 (blockMap 7 23 (blockMap 7 22 (blockMap 7 21 (blockMap 7 20 (blockMap 7 19 (endState 7 18)))))) = _
    rw [value_7_18]
    decide

  have value_7_30 : endState 7 30 = (2, 3, 1) := by
    change blockMap 7 30 (blockMap 7 29 (blockMap 7 28 (blockMap 7 27 (blockMap 7 26 (blockMap 7 25 (endState 7 24)))))) = _
    rw [value_7_24]
    decide

  have value_7_36 : endState 7 36 = (2, 4, 1) := by
    change blockMap 7 36 (blockMap 7 35 (blockMap 7 34 (blockMap 7 33 (blockMap 7 32 (blockMap 7 31 (endState 7 30)))))) = _
    rw [value_7_30]
    decide

  have value_7_42 : endState 7 42 = (2, 5, 1) := by
    change blockMap 7 42 (blockMap 7 41 (blockMap 7 40 (blockMap 7 39 (blockMap 7 38 (blockMap 7 37 (endState 7 36)))))) = _
    rw [value_7_36]
    decide

  have seven_dvd_of_width (n k : ℕ) (hw : (Nat.digits 10 n).length = 15 + 42 * k) :
      7 ∣ a n :=
    dvd_of_width 7 13 n k (by decide) (by decide)
      (value_7_42.trans value_7_0.symm) (congrArg Prod.snd value_7_13) (by decide) hw

  have value_13_0 : endState 13 0 = (9, 10, 1) := by decide

  have value_13_4 : endState 13 4 = (3, 10, 1) := by
    change blockMap 13 4 (blockMap 13 3 (blockMap 13 2 (blockMap 13 1 (endState 13 0)))) = _
    rw [value_13_0]
    decide

  have value_13_8 : endState 13 8 = (11, 11, 1) := by
    change blockMap 13 8 (blockMap 13 7 (blockMap 13 6 (blockMap 13 5 (endState 13 4)))) = _
    rw [value_13_4]
    decide

  have value_13_12 : endState 13 12 = (9, 12, 1) := by
    change blockMap 13 12 (blockMap 13 11 (blockMap 13 10 (blockMap 13 9 (endState 13 8)))) = _
    rw [value_13_8]
    decide

  have value_13_16 : endState 13 16 = (3, 12, 1) := by
    change blockMap 13 16 (blockMap 13 15 (blockMap 13 14 (blockMap 13 13 (endState 13 12)))) = _
    rw [value_13_12]
    decide

  have value_13_19 : endState 13 19 = (8, 0, 1) := by
    change blockMap 13 19 (blockMap 13 18 (blockMap 13 17 (endState 13 16))) = _
    rw [value_13_16]
    decide

  have value_13_20 : endState 13 20 = (11, 0, 1) := by
    change blockMap 13 20 (endState 13 19) = _
    rw [value_13_19]
    decide

  have value_13_24 : endState 13 24 = (9, 1, 1) := by
    change blockMap 13 24 (blockMap 13 23 (blockMap 13 22 (blockMap 13 21 (endState 13 20)))) = _
    rw [value_13_20]
    decide

  have value_13_28 : endState 13 28 = (3, 1, 1) := by
    change blockMap 13 28 (blockMap 13 27 (blockMap 13 26 (blockMap 13 25 (endState 13 24)))) = _
    rw [value_13_24]
    decide

  have value_13_32 : endState 13 32 = (11, 2, 1) := by
    change blockMap 13 32 (blockMap 13 31 (blockMap 13 30 (blockMap 13 29 (endState 13 28)))) = _
    rw [value_13_28]
    decide

  have value_13_36 : endState 13 36 = (9, 3, 1) := by
    change blockMap 13 36 (blockMap 13 35 (blockMap 13 34 (blockMap 13 33 (endState 13 32)))) = _
    rw [value_13_32]
    decide

  have value_13_40 : endState 13 40 = (3, 3, 1) := by
    change blockMap 13 40 (blockMap 13 39 (blockMap 13 38 (blockMap 13 37 (endState 13 36)))) = _
    rw [value_13_36]
    decide

  have value_13_44 : endState 13 44 = (11, 4, 1) := by
    change blockMap 13 44 (blockMap 13 43 (blockMap 13 42 (blockMap 13 41 (endState 13 40)))) = _
    rw [value_13_40]
    decide

  have value_13_48 : endState 13 48 = (9, 5, 1) := by
    change blockMap 13 48 (blockMap 13 47 (blockMap 13 46 (blockMap 13 45 (endState 13 44)))) = _
    rw [value_13_44]
    decide

  have value_13_52 : endState 13 52 = (3, 5, 1) := by
    change blockMap 13 52 (blockMap 13 51 (blockMap 13 50 (blockMap 13 49 (endState 13 48)))) = _
    rw [value_13_48]
    decide

  have value_13_56 : endState 13 56 = (11, 6, 1) := by
    change blockMap 13 56 (blockMap 13 55 (blockMap 13 54 (blockMap 13 53 (endState 13 52)))) = _
    rw [value_13_52]
    decide

  have value_13_60 : endState 13 60 = (9, 7, 1) := by
    change blockMap 13 60 (blockMap 13 59 (blockMap 13 58 (blockMap 13 57 (endState 13 56)))) = _
    rw [value_13_56]
    decide

  have value_13_64 : endState 13 64 = (3, 7, 1) := by
    change blockMap 13 64 (blockMap 13 63 (blockMap 13 62 (blockMap 13 61 (endState 13 60)))) = _
    rw [value_13_60]
    decide

  have value_13_68 : endState 13 68 = (11, 8, 1) := by
    change blockMap 13 68 (blockMap 13 67 (blockMap 13 66 (blockMap 13 65 (endState 13 64)))) = _
    rw [value_13_64]
    decide

  have value_13_72 : endState 13 72 = (9, 9, 1) := by
    change blockMap 13 72 (blockMap 13 71 (blockMap 13 70 (blockMap 13 69 (endState 13 68)))) = _
    rw [value_13_68]
    decide

  have value_13_76 : endState 13 76 = (3, 9, 1) := by
    change blockMap 13 76 (blockMap 13 75 (blockMap 13 74 (blockMap 13 73 (endState 13 72)))) = _
    rw [value_13_72]
    decide

  have value_13_78 : endState 13 78 = (9, 10, 1) := by
    change blockMap 13 78 (blockMap 13 77 (endState 13 76)) = _
    rw [value_13_76]
    decide

  have thirteen_dvd_of_width (n k : ℕ) (hw : (Nat.digits 10 n).length = 21 + 78 * k) :
      13 ∣ a n :=
    dvd_of_width 13 19 n k (by decide) (by decide)
      (value_13_78.trans value_13_0.symm) (congrArg Prod.snd value_13_19) (by decide) hw
  exact ⟨seven_dvd_of_width, thirteen_dvd_of_width⟩

private theorem prime_excludes_small_divisor {n p : ℕ}
    (hn : 1000 ≤ n) (hp : 1 < p) (hpn : p < 1000) (hprime : (a n).Prime) :
    ¬ p ∣ a n := by
  intro hdiv
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨x, d, _, _, hvalue⟩ := OMA.R_oeis_a272617_R1.a_succ k
  have hlarge : p < a (k + 1) := by omega
  rcases hprime.eq_one_or_self_of_dvd p hdiv with he | he <;> omega

/-- The widths allowing both moduli, restricted to the two surviving residue tests. -/
def H1 : Prop := ∀ n : ℕ, 1000 ≤ n → n % 6 = 1 → n % 5 ≠ 0 →
  (Nat.digits 10 n).length % 6 = 3 →
  (Nat.digits 10 n).length % 42 ≠ 15 →
  (Nat.digits 10 n).length % 78 ≠ 21 → ¬ (a n).Prime

/-- The other decimal widths are independent of these two divisibility tests. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → n % 6 = 1 → n % 5 ≠ 0 →
  (Nat.digits 10 n).length % 6 ≠ 3 → ¬ (a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a272617_R1.H2 := by
  intro h1 h2 n hn h6 h5 hprime
  let d := (Nat.digits 10 n).length
  by_cases hwidth : d % 6 = 3
  · have h7 : d % 42 ≠ 15 := by
      intro h
      have hrepr : d = 15 + 42 * (d / 42) := by
        have hh := Nat.mod_add_div d 42
        omega
      exact prime_excludes_small_divisor hn (by decide : 1 < 7) (by decide) hprime
        (width_divisibility.1 n (d / 42) hrepr)
    have h13 : d % 78 ≠ 21 := by
      intro h
      have hrepr : d = 21 + 78 * (d / 78) := by
        have hh := Nat.mod_add_div d 78
        omega
      exact prime_excludes_small_divisor hn (by decide : 1 < 13) (by decide) hprime
        (width_divisibility.2 n (d / 78) hrepr)
    exact h1 n hn h6 h5 hwidth h7 h13 hprime
  · exact h2 n hn h6 h5 hwidth hprime

end OMA.R_oeis_a272617_R1_H2_R2

