import OMAReductions.R_oeis_a262922_R1_H1_R1
import Mathlib
import Mathlib.Tactic.FieldSimp

-- Step oeis-a262922.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a262922.R1.H1.R1
-- (the prime-power period case of the reset-free branch of A262922).
-- Credit: @Takagi-Masao

/-!
Step `oeis-a262922.R1.H1.R1.H1` of A262922.

The step says: a reset-free quasi-periodic tail (`R >= 4`, all slopes positive)
with a prime-power period `T = p^k` is impossible.  The proof has three parts:

* `reset_free_four_seeds` (from the merged reduction `oeis-a262922.R2`) turns the
  affine data into one of the four seed words `R, R+2, 2R, 2R+2`;
* for `p >= 5` a division forces four consecutive additions, contradicting the
  four-step bound (the argument of `PrimePower.lean`);
* for `p = 3` and `p = 2` the word is forced into an explicit short pattern and
  the seed arithmetic contradicts `R >= 4` (`ThreeK.lean`, `ThreeKFull.lean`,
  `TwoKFull.lean`).

The helper lemmas of `oeis-a262922.R2` and of the merged `R1` reduction are
reproduced here because a step's file may import only its own reduction.
-/

namespace A262922

open OMA.S_oeis_a262922



theorem affine_dvd_implies_proportional {a b c d N : ℕ} (hb : 0 < b)
    (h : ∀ k ≥ N, a + k * b ∣ c + k * d) : b * c = d * a := by
  let determinant := (b : ℤ) * c - (d : ℤ) * a
  let k := N + determinant.natAbs + 1
  have hk : N ≤ k := by dsimp [k]; omega
  have hcast : ((a : ℤ) + k * b) ∣ (c : ℤ) + k * d := by
    exact_mod_cast h k hk
  have hleft : ((a : ℤ) + k * b) ∣ determinant := by
    have h₁ := dvd_mul_of_dvd_right hcast (b : ℤ)
    have h₂ := dvd_mul_right ((a : ℤ) + k * b) (d : ℤ)
    have hdet : (b : ℤ) * ((c : ℤ) + k * d) - ((a : ℤ) + k * b) * d = determinant := by
      unfold determinant
      ring
    rw [← hdet]
    exact h₁.sub h₂
  have hnat : a + k * b ∣ determinant.natAbs := by
    have hdvd := Int.natAbs_dvd_natAbs.mpr hleft
    rw [show (a : ℤ) + k * b = ((a + k * b : ℕ) : ℤ) by push_cast; rfl] at hdvd
    simpa only [Int.natAbs_natCast] using hdvd
  by_contra hne
  have hd : determinant ≠ 0 := by
    intro hz
    exact hne (by exact_mod_cast sub_eq_zero.mp hz)
  have hlarge : determinant.natAbs < a + k * b := by
    have hmul := Nat.le_mul_of_pos_right k hb
    dsimp [k] at *
    omega
  exact (not_le_of_gt hlarge) (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hnat)
theorem affine_lane_gcd_or_reset {a b c d n T R : ℕ}
    (hc : 0 < c) (hn : 0 < n)
    (hstep : ∀ k : ℕ, c + k * d =
      if (a + k * b).gcd (n + k * T) = 1
      then (a + k * b) + (n + k * T) + R
      else (a + k * b) / (a + k * b).gcd (n + k * T)) :
    (∃ g, ∀ k, (a + k * b).gcd (n + k * T) = g) ∨
    (0 < b ∧ d = 0 ∧ T * a = b * n) := by
  let g (k : ℕ) := (a + k * b).gcd (n + k * T)
  have gpos (k : ℕ) : 0 < g k := Nat.gcd_pos_of_pos_right _ (by omega)
  have divide (k : ℕ) (hk : g k ≠ 1) : a + k * b = (c + k * d) * g k := by
    have he := hstep k
    change c + k * d = if g k = 1 then _ else _ at he
    rw [if_neg hk] at he
    rw [he, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  by_cases hadd : d = b + T ∧ c = a + n + R
  · left
    refine ⟨1, fun k => ?_⟩
    by_contra hk
    have hg := gpos k
    have hmul := divide k hk
    have hle := Nat.le_mul_of_pos_right (c + k * d) hg
    obtain ⟨hd, hca⟩ := hadd
    nlinarith
  have add_unique (i j : ℕ) (hi : g i = 1) (hj : g j = 1) : i = j := by
    have add_eq (k : ℕ) (hk : g k = 1) :
        c + k * d = (a + k * b) + (n + k * T) + R := by
      have he := hstep k
      change c + k * d = if g k = 1 then _ else _ at he
      rwa [if_pos hk] at he
    have h₁ := add_eq i hi
    have h₂ := add_eq j hj
    have hmul : ((i : ℤ) - j) * ((d : ℤ) - b - T) = 0 := by
      zify at h₁ h₂
      linear_combination h₁ - h₂
    rcases mul_eq_zero.mp hmul with hz | hz
    · omega
    · have hd : d = b + T := by omega
      exact (hadd ⟨hd, by rw [hd] at h₁; nlinarith⟩).elim
  obtain ⟨N, hN⟩ : ∃ N, ∀ k ≥ N, g k ≠ 1 := by
    by_cases ha : ∃ i, g i = 1
    · obtain ⟨i, hi⟩ := ha
      exact ⟨i + 1, fun k hk h => by have := add_unique i k hi h; omega⟩
    · exact ⟨0, fun k _ h => ha ⟨k, h⟩⟩
  by_cases hd : 0 < d
  · have hdet : d * a = b * c := affine_dvd_implies_proportional hd (N := N)
      (fun k hk => ⟨g k, divide k (hN k hk)⟩)
    have hgN := gpos N
    have hNne := hN N le_rfl
    have hNmul := divide N hNne
    have hcancel : (c + N * d) * (d * g N) = (c + N * d) * b := by
      linear_combination d * hNmul.symm + hdet
    have hfactor : d * g N = b := Nat.eq_of_mul_eq_mul_left (by omega) hcancel
    have hbase : a = c * g N := by
      rw [← hfactor] at hNmul
      nlinarith only [hNmul]
    left
    refine ⟨g N, fun k => ?_⟩
    have hx : a + k * b = (c + k * d) * g N := by rw [hbase, ← hfactor]; ring
    have hk : g k ≠ 1 := by
      intro hg
      have hr := hstep k
      change c + k * d = if g k = 1 then _ else _ at hr
      rw [if_pos hg] at hr
      have hle := Nat.le_mul_of_pos_right (c + k * d) hgN
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) ((divide k hk).symm.trans hx)
  · have hd0 : d = 0 := by omega
    by_cases hb : 0 < b
    · right
      refine ⟨hb, hd0, ?_⟩
      have hdiv (k : ℕ) (hk : N ≤ k) : a + k * b ∣ c * n + k * (c * T) := by
        have he := divide k (hN k hk)
        simp only [hd0, mul_zero, add_zero] at he
        rw [he, show c * n + k * (c * T) = c * (n + k * T) by ring]
        exact Nat.mul_dvd_mul_left c (Nat.gcd_dvd_right _ _)
      have hz := affine_dvd_implies_proportional hb hdiv
      have hcancel : c * (T * a) = c * (b * n) := by linear_combination -hz
      exact Nat.eq_of_mul_eq_mul_left hc hcancel
    · have hb0 : b = 0 := by omega
      left
      refine ⟨g N, fun k => ?_⟩
      have hx : a = c * g N := by
        simpa [hb0, hd0] using divide N (hN N le_rfl)
      have hk : g k ≠ 1 := by
        intro hg
        have hr := hstep k
        change c + k * d = if g k = 1 then _ else _ at hr
        rw [if_pos hg, hb0, hd0] at hr
        have hle := Nat.le_mul_of_pos_right c (gpos N)
        omega
      have hh : a = c * g k := by simpa [hb0, hd0] using divide k hk
      exact Nat.eq_of_mul_eq_mul_left hc (hh.symm.trans hx)
theorem affine_of_second_differences {a : ℕ → ℕ} {T N x : ℕ}
    (h : ∀ n ≥ N, a (n + 2 * T) + a n = 2 * a (n + T)) (hx : N ≤ x) :
    ∀ k : ℕ, a (x + k * T) = a x + k * (a (x + T) - a x) := by
  have iter (k : ℕ) :
      (a (x + k * T) : ℤ) = a x + (k : ℤ) * ((a (x + T) : ℤ) - a x) := by
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k hk hk1 =>
      have he := h (x + k * T) (by omega)
      rw [show x + k * T + T = x + (k + 1) * T by ring,
        show x + k * T + 2 * T = x + (k + 2) * T by ring] at he
      zify at he
      push_cast at hk1 ⊢
      linarith
  have hmono : a x ≤ a (x + T) := by
    by_contra! hlt
    have hneg : (a (x + T) : ℤ) - a x ≤ -1 := by omega
    have hmul := mul_le_mul_of_nonneg_left hneg (show 0 ≤ (a x + 1 : ℤ) by positivity)
    have hk := iter (a x + 1)
    push_cast at hk
    have hpos : (0 : ℤ) ≤ a (x + (a x + 1) * T) := by positivity
    linarith
  intro k
  have hk := iter k
  rw [← Nat.cast_sub hmono] at hk
  exact_mod_cast hk
theorem fixed_gcd_int {a b n T g : ℕ}
    (hg : 0 < g) (h : ∀ k : ℕ, (a + k * b).gcd (n + k * T) = g) (k : ℤ) :
    ((a : ℤ) + k * b).gcd ((n : ℤ) + k * T) = g := by
  have fixed (j : ℕ) :
      (g : ℤ) ∣ (a : ℤ) + j * b ∧ (g : ℤ) ∣ (n : ℤ) + j * T := by
    exact ⟨by exact_mod_cast (h j ▸ Nat.gcd_dvd_left (a + j * b) (n + j * T)),
      by exact_mod_cast (h j ▸ Nat.gcd_dvd_right (a + j * b) (n + j * T))⟩
  have h0 := fixed 0
  have h1 := fixed 1
  simp only [Nat.cast_zero, zero_mul, add_zero] at h0
  simp only [Nat.cast_one, one_mul] at h1
  have hb : (g : ℤ) ∣ (b : ℤ) := by
    simpa using h1.1.sub h0.1
  have hT : (g : ℤ) ∣ (T : ℤ) := by
    simpa using h1.2.sub h0.2
  let d := ((a : ℤ) + k * b).gcd ((n : ℤ) + k * T)
  change d = g
  apply Nat.dvd_antisymm _ (Int.dvd_gcd
    (h0.1.add (dvd_mul_of_dvd_right hb k)) (h0.2.add (dvd_mul_of_dvd_right hT k)))
  have lift (c : ℕ) (hc : 0 < c) (hA : (c : ℤ) ∣ (a : ℤ) + k * b)
      (hB : (c : ℤ) ∣ (n : ℤ) + k * T) : c ∣ g := by
    let j := (k + (c : ℤ) * (k.natAbs + 1)).toNat
    have hcast : (j : ℤ) = k + (c : ℤ) * (k.natAbs + 1) := by
      apply Int.toNat_of_nonneg
      have hkg : -(k.natAbs : ℤ) ≤ k := by rcases Int.natAbs_eq k with h' | h' <;> omega
      have hle := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ c by omega)
        (show (0 : ℤ) ≤ k.natAbs + 1 by positivity)
      linarith
    rw [← h j]
    apply Nat.dvd_gcd
    · apply Int.natCast_dvd_natCast.mp
      push_cast
      rw [hcast, show (a : ℤ) + (k + (c : ℤ) * (k.natAbs + 1)) * b =
        ((a : ℤ) + k * b) + (c : ℤ) * ((k.natAbs + 1) * b) by ring]
      exact hA.add (dvd_mul_right _ _)
    · apply Int.natCast_dvd_natCast.mp
      push_cast
      rw [hcast, show (n : ℤ) + (k + (c : ℤ) * (k.natAbs + 1)) * T =
        ((n : ℤ) + k * T) + (c : ℤ) * ((k.natAbs + 1) * T) by ring]
      exact hB.add (dvd_mul_right _ _)
  have hA : (d : ℤ) ∣ (a : ℤ) + k * b := Int.gcd_dvd_left _ _
  have hB : (d : ℤ) ∣ (n : ℤ) + k * T := Int.gcd_dvd_right _ _
  by_cases hd : d = 0
  · simp only [hd, Nat.cast_zero, zero_dvd_iff] at hA hB
    have hh := lift (g + 1) (by omega)
      (by rw [hA]; exact dvd_zero _) (by rw [hB]; exact dvd_zero _)
    have := Nat.le_of_dvd hg hh
    omega
  · exact lift d (Nat.pos_of_ne_zero hd) hA hB
theorem affine_step_at_origin {a b c d m T K R : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hKT : 0 < K * T)
    (h : ∀ k : ℕ,
      c + k * d = if (a + k * b).gcd (K * T + m + k * T) = 1 then
        a + k * b + (K * T + m + k * T) + R
      else (a + k * b) / (a + k * b).gcd (K * T + m + k * T)) :
    let v := (a : ℤ) - (K : ℤ) * b
    let w := (c : ℤ) - (K : ℤ) * d
    let g := v.gcd (m : ℤ)
    0 < g ∧
      ((g = 1 ∧ w = v + m + R ∧ d = b + T) ∨
       (g ≠ 1 ∧ w * g = v ∧ d * g = b)) := by
  let v := (a : ℤ) - (K : ℤ) * b
  let w := (c : ℤ) - (K : ℤ) * d
  change 0 < v.gcd (m : ℤ) ∧ _
  obtain ⟨g, hg⟩ | hn :=
    affine_lane_gcd_or_reset hc (by omega : 0 < K * T + m) h
  · have hpos : 0 < g := by
      rw [← hg 0]
      exact Nat.gcd_pos_of_pos_right _ (by omega)
    have hgv : v.gcd (m : ℤ) = g := by
      have hg' := fixed_gcd_int hpos hg (-(K : ℤ))
      push_cast at hg'
      rw [show (K : ℤ) * T + m + -↑K * T = (m : ℤ) by ring] at hg'
      simpa [v, sub_eq_add_neg] using hg'
    rw [hgv]
    refine ⟨hpos, ?_⟩
    by_cases hg1 : g = 1
    · have h0 := h 0
      have h1 := h 1
      rw [if_pos ((hg 0).trans hg1)] at h0
      rw [if_pos ((hg 1).trans hg1)] at h1
      simp at h0 h1
      have he : d = b + T := by omega
      refine Or.inl ⟨hg1, ?_, he⟩
      rw [he]
      push_cast
      have h₀ : (c : ℤ) = (a : ℤ) + (K * T + m) + R := by exact_mod_cast h0
      linarith
    · have mul (k : ℕ) : (c + k * d) * g = a + k * b := by
        have he := h k
        rw [if_neg (fun hk => hg1 ((hg k).symm.trans hk))] at he
        have hdvd : g ∣ a + k * b := hg k ▸ Nat.gcd_dvd_left _ _
        rw [he, ← hg k, hg k, Nat.div_mul_cancel hdvd]
      have h0 : c * g = a := by simpa using mul 0
      have h1 : (c + d) * g = a + b := by simpa using mul 1
      have he : d * g = b := by rw [Nat.add_mul, h0] at h1; omega
      refine Or.inr ⟨hg1, ?_, he⟩
      rw [sub_mul, mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, h0, he]
  · omega
private theorem origin_seeds {R x y z : ℤ} (hR : 4 ≤ R) (hx : 0 < x.natAbs)
    (h0 : (x.natAbs = 1 ∧ y = x + R) ∨
      (x.natAbs ≠ 1 ∧ y * (x.natAbs : ℤ) = x))
    (h1 : z = y + 1 + R) :
    z = R ∨ z = R + 2 ∨ z = 2 * R ∨ z = 2 * R + 2 := by
  rcases Int.natAbs_eq x with h | h
  · rcases h0 with ⟨habs, hy⟩ | ⟨_, hy⟩
    · omega
    · have hy1 : y = 1 := by
        have he : (y - 1) * (x.natAbs : ℤ) = 0 := by linear_combination hy + h
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by omega))
      omega
  · rcases h0 with ⟨habs, hy⟩ | ⟨_, hy⟩
    · omega
    · have hy1 : y = -1 := by
        have he : (y - (-1)) * (x.natAbs : ℤ) = 0 := by linear_combination hy + h
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by omega))
      omega
theorem reset_free_four_seeds {R initial T N : ℕ}
    (hR : 4 ≤ R) (hu : 0 < initial) (hT : 0 < T)
    (hqp : ∀ n ≥ N, OMA.S_oeis_a262922.sequence R initial (n + 2 * T) +
      OMA.S_oeis_a262922.sequence R initial n =
        2 * OMA.S_oeis_a262922.sequence R initial (n + T))
    (hpos : ∀ n ≥ N, OMA.S_oeis_a262922.sequence R initial n <
      OMA.S_oeis_a262922.sequence R initial (n + T)) :
    ∃ v s : ℕ → ℕ, (v 0 = R ∨ v 0 = R + 2 ∨ v 0 = 2 * R ∨ v 0 = 2 * R + 2) ∧
      (∀ j, 0 < s j) ∧ (∀ j, s (j + T) = s j) ∧
      (∀ j, v (j + 1) = if (v j).gcd (j + 2) = 1 then v j + (j + 2) + R
        else v j / (v j).gcd (j + 2)) ∧
      (∀ j, if (v j).gcd (j + 2) = 1 then s (j + 1) = s j + T
        else s (j + 1) * (v j).gcd (j + 2) = s j) := by
  let a := OMA.S_oeis_a262922.sequence R initial
  let K := N + 3
  let q := K * T - 2
  have hn : N + 3 ≤ K * T := Nat.le_mul_of_pos_right K hT
  have hq : q + 2 = K * T := by dsimp [q]; omega
  have hprefix (j : ℕ) : N ≤ q + j := by omega
  let s (j : ℕ) := a (q + j + T) - a (q + j)
  let v (j : ℕ) := (a (q + j) : ℤ) - (K : ℤ) * s j
  have hs (j : ℕ) : 0 < s j := Nat.sub_pos_of_lt (hpos (q + j) (hprefix j))
  have positive (z : ℕ) : 0 < a z := by
    induction z with
    | zero => exact hu
    | succ z ih =>
      change 0 < OMA.S_oeis_a262922.sequence R initial (z + 1)
      rw [OMA.S_oeis_a262922.sequence]
      split
      · omega
      · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_right _ (by omega))
  have lane (j k : ℕ) : a (q + j + k * T) = a (q + j) + k * s j :=
    affine_of_second_differences hqp (hprefix j) k
  have transition (j : ℕ) :
      let g := (v j).gcd (j : ℤ)
      0 < g ∧
      ((g = 1 ∧ v (j + 1) = v j + j + R ∧ s (j + 1) = s j + T) ∨
       (g ≠ 1 ∧ v (j + 1) * g = v j ∧ s (j + 1) * g = s j)) := by
    apply affine_step_at_origin (a := a (q + j)) (c := a (q + (j + 1)))
      (b := s j) (d := s (j + 1)) (m := j) (T := T) (K := K) (R := R)
      (positive _) (hs (j + 1)) (by omega)
    intro k
    rw [← lane j k, ← lane (j + 1) k]
    rw [show q + (j + 1) + k * T = q + j + k * T + 1 by omega,
      show K * T + j + k * T = q + j + k * T + 2 by omega]
    exact OMA.S_oeis_a262922.sequence.eq_2 R initial _
  have v2 : v 2 = R ∨ v 2 = (R : ℤ) + 2 ∨ v 2 = 2 * (R : ℤ) ∨
      v 2 = 2 * (R : ℤ) + 2 := by
    have h0 := transition 0
    have h1 := transition 1
    simp only [Nat.cast_zero, Int.gcd_zero_right, add_zero] at h0
    simp only [Nat.cast_one, Int.gcd_one_right, ne_eq, not_true_eq_false, false_and,
      or_false] at h1
    exact origin_seeds (by exact_mod_cast hR) h0.1
      (h0.2.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)) h1.2.2.1
  have vpos (j : ℕ) : 0 < v (j + 2) := by
    induction j with
    | zero => simp only [Nat.zero_add]; omega
    | succ j ih =>
      have hz := transition (j + 2)
      have he : j + 1 + 2 = j + 2 + 1 := by omega
      rw [he]
      rcases hz.2 with ⟨_, hadd, _⟩ | ⟨_, hmul, _⟩
      · omega
      · by_contra! hle
        have hn := mul_nonpos_of_nonpos_of_nonneg hle
          (show (0 : ℤ) ≤ ↑((v (j + 2)).gcd (↑(j + 2))) by positivity)
        omega
  let vals (j : ℕ) := (v (j + 2)).toNat
  have vcast (j : ℕ) : (vals j : ℤ) = v (j + 2) := Int.toNat_of_nonneg (vpos j).le
  have hper (j : ℕ) : s (j + T) = s j := by
    have he := hqp (q + j) (hprefix j)
    change a (q + j + 2 * T) + a (q + j) = 2 * a (q + j + T) at he
    dsimp only [s]
    rw [show q + (j + T) + T = q + j + 2 * T by omega, ← Nat.add_assoc q j T]
    omega
  refine ⟨vals, fun j => s (j + 2), ?_, fun j => hs (j + 2),
    fun j => by simpa only [show j + T + 2 = j + 2 + T by omega] using hper (j + 2),
    ?_, ?_⟩
  · have hv := vcast 0
    rcases v2 with he | he | he | he
    · exact Or.inl (by exact_mod_cast hv.trans he)
    · exact Or.inr (Or.inl (by exact_mod_cast hv.trans he))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast hv.trans he)))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast hv.trans he)))
  · intro j
    have hz := transition (j + 2)
    rw [← vcast j, Int.gcd_natCast_natCast, show j + 2 + 1 = j + 1 + 2 by omega,
      ← vcast (j + 1)] at hz
    rcases hz.2 with ⟨hg, hv, _⟩ | ⟨hg, hv, _⟩
    · rw [if_pos hg]
      exact_mod_cast hv
    · rw [if_neg hg]
      have he : (vals j / (vals j).gcd (j + 2) : ℕ) * (vals j).gcd (j + 2) =
          vals j := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hcast : vals (j + 1) * (vals j).gcd (j + 2) = vals j := by exact_mod_cast hv
      exact Nat.eq_of_mul_eq_mul_right hz.1 (hcast.trans he.symm)
  · intro j
    have hz := transition (j + 2)
    rw [← vcast j, Int.gcd_natCast_natCast, show j + 2 + 1 = j + 1 + 2 by omega] at hz
    rcases hz.2 with ⟨hg, _, hd⟩ | ⟨hg, _, hd⟩
    · rwa [if_pos hg]
    · rwa [if_neg hg]

/-
  A262922 — the arithmetic core of the `T = 3^k` case.

  In a `3^k`-periodic reset-free cycle with natural slopes `α ∈ (0,6]`:
  * any division is by `3`,
  * the division classes are exactly those with `3 ∣ n+2`,
  * the slopes are `(2,3,1)` repeating.

  Hypotheses: `step` and `α` are `T`-periodic with `T = 3^k`; additions raise
  `α` by one; a division by `m` satisfies `α (n+1) * m = α n` with `m ≥ 2`,
  `m ∣ T` and `m ∣ n+2` (the divisor facts for the gcd recurrence); no four
  consecutive additions.
-/


/-- A step of a reset-free word: an addition or a division by `g ≥ 2`. -/
inductive WordStep where
  | add : WordStep
  | div (g : ℕ) : WordStep
  deriving DecidableEq

/-- Any divisor `≥ 2` of `3^k` is divisible by `3`. -/
theorem three_dvd_of_dvd_three_pow {m k : ℕ} (hm : 2 ≤ m) (h : m ∣ 3^k) : 3 ∣ m := by
  obtain ⟨c, hc, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp at hm
    · exact h0
  exact dvd_pow_self 3 (by omega)

/-- **Arithmetic core of the `3^k` case.** -/
theorem word_3k_structure {T k : ℕ} (hT : T = 3 ^ k) (step : ℕ → WordStep) (α : ℕ → ℕ)
    (_hstepT : ∀ n, step (n + T) = step n)
    (_hαT : ∀ n, α (n + T) = α n)
    (hadd : ∀ n, step n = .add → α (n + 1) = α n + 1)
    (hdiv : ∀ (n m : ℕ), step n = .div m → α (n + 1) * m = α n)
    (hdiv2 : ∀ (n m : ℕ), step n = .div m → 2 ≤ m)
    (hdivT : ∀ (n m : ℕ), step n = .div m → m ∣ T)
    (hdivoff : ∀ (n m : ℕ), step n = .div m → m ∣ n + 2)
    (hnofour : ∀ n, ¬ (step n = .add ∧ step (n + 1) = .add ∧
      step (n + 2) = .add ∧ step (n + 3) = .add))
    (hαpos : ∀ n, 0 < α n) (hα6 : ∀ n, α n ≤ 6) :
    (∀ (n m : ℕ), step n = .div m → m = 3) ∧
    (∀ n, step n = .add ↔ ¬ (3 ∣ n + 2)) ∧
    (∀ j, α (3 * j) = 2 ∧ α (3 * j + 1) = 3 ∧ α (3 * j + 2) = 1) := by
  -- a division by `m` forces `3 ∣ n+2`
  have hdiv3 : ∀ (n m : ℕ), step n = .div m → 3 ∣ n + 2 := by
    intro n m h
    have hm2 : 2 ≤ m := hdiv2 n m h
    have hdvd : m ∣ 3 ^ k := by
      have := hdivT n m h
      rwa [hT] at this
    exact (three_dvd_of_dvd_three_pow hm2 hdvd).trans (hdivoff n m h)
  -- a position with `gcd(T, n+2) = 1` (i.e. `¬ 3 ∣ n+2`) is an addition
  -- `¬3 ∣ n+2` forces an addition
  have hadd_of_not : ∀ n, ¬ (3 ∣ n + 2) → step n = .add := by
    intro n hn
    by_contra h
    rcases hs : step n with _ | m
    · exact h hs
    · exact hn (hdiv3 n m hs)
  -- `3 ∣ n+2` forces a division, by the four-step bound
  have hdiv_of_dvd : ∀ n, 3 ∣ n + 2 → ∃ (m : ℕ), step n = .div m := by
    intro n h3
    have hn1 : 1 ≤ n := by omega
    by_contra hcon
    have hnadd : step n = .add := by
      rcases hs : step n with _ | m
      · rfl
      · exact absurd ⟨m, hs⟩ hcon
    have h1 : step (n - 1) = .add := by
      apply hadd_of_not
      have : (n - 1) + 2 = n + 1 := by omega
      rw [this]; omega
    have h2 : step (n + 1) = .add := by
      apply hadd_of_not
      omega
    have h3' : step (n + 2) = .add := by
      apply hadd_of_not
      omega
    have e1 : n - 1 + 1 = n := by omega
    have e2 : n - 1 + 2 = n + 1 := by omega
    have e3 : n - 1 + 3 = n + 2 := by omega
    exact hnofour (n - 1) ⟨h1, by rw [e1]; exact hnadd, by rw [e2]; exact h2, by rw [e3]; exact h3'⟩
  -- any division is by exactly `3`
  have hdiv_eq : ∀ (n m : ℕ), step n = .div m → m = 3 := by
    intro n m h
    have hm2 : 2 ≤ m := hdiv2 n m h
    have hdvd : m ∣ 3 ^ k := by
      have := hdivT n m h
      rwa [hT] at this
    obtain ⟨c, hc, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
    have hα : α (n+1) * 3 ^ c = α n := hdiv n (3^c) h
    have hpos : 0 < α (n+1) := hαpos _
    have hle6 : α n ≤ 6 := hα6 n
    have hc1 : c ≤ 1 := by
      by_contra hcontra
      have h2 : 2 ≤ c := by omega
      have hpow : 9 ≤ 3 ^ c := by
        have h3 : 3 ^ 2 ≤ 3 ^ c := Nat.pow_le_pow_right (by norm_num) h2
        simpa using h3
      nlinarith
    have hc2 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0; simp at hm2
      · exact h0
    have : c = 1 := by omega
    subst this
    norm_num
  constructor
  · exact hdiv_eq
  constructor
  · intro n
    constructor
    · intro h h3
      obtain ⟨m', hm'⟩ := hdiv_of_dvd n h3
      rw [h] at hm'
      exact absurd hm' (by simp)
    · intro hn
      rcases hs : step n with _ | m
      · rfl
      · exact absurd (hdiv3 n m hs) hn
  · intro j
    -- class `3j+1` is a division, by `3`; its slope is `3`
    have hdiv_j : ∃ m, step (3*j+1) = .div m := by
      apply hdiv_of_dvd
      omega
    obtain ⟨m, hm⟩ := hdiv_j
    have hm3 : m = 3 := hdiv_eq _ _ hm
    subst hm3
    have hαj : α (3*j+2) * 3 = α (3*j+1) := hdiv (3*j+1) 3 hm
    have hpos2 : 0 < α (3*j+2) := hαpos _
    have hle6 : α (3*j+1) ≤ 6 := hα6 _
    have h3dvd : α (3*j+1) = 3 ∨ α (3*j+1) = 6 := by
      have h : α (3*j+1) = α (3*j+2) * 3 := hαj.symm
      omega
    -- the two following classes are additions
    have hA1 : step (3*j+2) = .add := by
      apply hadd_of_not
      omega
    have hA2 : step (3*j+3) = .add := by
      apply hadd_of_not
      omega
    have hα2 : α (3*j+3) = α (3*j+2) + 1 := by
      have := hadd (3*j+2) hA1
      simpa using this
    have hα3 : α (3*j+4) = α (3*j+3) + 1 := by
      have := hadd (3*j+3) hA2
      simpa using this
    -- and `3j+4` is again a division, with slope `3`
    obtain ⟨m4, hm4⟩ := hdiv_of_dvd (n := 3*j+4) (by omega)
    have hm43 : m4 = 3 := hdiv_eq _ _ hm4
    subst hm43
    have hα4 : α (3*j+5) * 3 = α (3*j+4) := hdiv (3*j+4) 3 hm4
    have hle4 : α (3*j+4) ≤ 6 := hα6 _
    have hdiv4 : α (3*j+4) = 3 ∨ α (3*j+4) = 6 := by
      have hpos5 : 0 < α (3*j+5) := hαpos _
      have h4 : α (3*j+4) = α (3*j+5) * 3 := hα4.symm
      omega
    -- `α (3j+4) = α (3j+1) + 2`, so `α (3j+1) = 3`
    have hrel : α (3*j+4) = α (3*j+2) + 2 := by omega
    have hα2eq : α (3*j+2) = 1 := by
      have h3d : α (3*j+1) = 3 ∨ α (3*j+1) = 6 := h3dvd
      have h5 : α (3*j+1) = α (3*j+2) * 3 := hαj.symm
      rcases hdiv4 with h4 | h4 <;> omega
    have hα1 : α (3*j+1) = 3 := by
      have h5 : α (3*j+1) = α (3*j+2) * 3 := hαj.symm
      omega
    refine ⟨?_, hα1, hα2eq⟩
    · -- `α (3j) = 2`
      have hA0 : step (3*j) = .add := by
        apply hadd_of_not
        omega
      have := hadd (3*j) hA0
      rw [hα1] at this
      omega

/-
  A262922 — the `T = 3^k` case, end to end.

  `ThreeK.lean` proves the arithmetic core: in a `3^k`-periodic reset-free word
  with natural slopes in `(0,6]`, every divisor is `3`, the division classes are
  exactly `n ≡ 1 (mod 3)` and the slopes are `(2,3,1)` repeating.

  This file supplies the sequence-level inputs:

  * `R2.reset_free_four_seeds` gives the seed value sequence `v` and the scaled
    slope sequence `s = T·α`, with the one-step recursion and `T`-periodicity
    of `s`;
  * the gcd word is `T`-periodic (proved here from the step rules, as in R2);
  * the seed sequence is affine-periodic, `v (j+T) = v j + s j` (proved here by
    a descent on the defect `v (j+T) - v j - s j`);
  * the slopes are bounded, `s j ≤ 6T`;
  * slope integrality `T ∣ s j` follows from the block formula
    `α r · (G−1) = W_r` together with `G = 3^a` and `gcd(3^a − 1, 3) = 1`.

  It then feeds the abstract core and finishes with the excess/seed argument:
  the `e`-recursion has the `3`-periodic fixed point `(2R−6, 3R−9, R−4)`, the
  seed `a(0) ∈ {R, R+2, 2R, 2R+2}` forces `R ∈ {2,4}`, and `R = 4` gives
  `e = 0` on an additive class, contradicting the constant divisor `3`.
-/

open OMA.S_oeis_a262922


/-! ### Sequence-level facts (copied from the merged R1 reduction) -/

theorem odd_before {a m : ℕ} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega

theorem one_step (R u n : ℕ) :
    sequence R u (n+1) ≤ sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence]
  split
  · exact le_rfl
  · exact (Nat.div_le_self _ _).trans (by omega)

theorem contraction {R u n : ℕ} (h : (sequence R u n).gcd (n+2) ≠ 1) :
    2 * sequence R u (n+1) ≤ sequence R u n := by
  rw [OMA.S_oeis_a262922.sequence, if_neg h]
  let g := (sequence R u n).gcd (n+2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have h2 : 2 ≤ g := by dsimp [g] at *; omega
  have hle := Nat.mul_le_mul_right (sequence R u n / g) h2
  exact hle.trans (by simpa only [Nat.mul_comm g] using Nat.div_mul_le_self (sequence R u n) g)

theorem hit_even {R u n : ℕ} (he : 2 ∣ n) :
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧
       (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1) := by
  rintro ⟨h0,h1,h2⟩
  have ha := odd_before h0 (by omega)
  have hc := odd_before h2 (by omega)
  have b : sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h0]
  have c : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h1]
  omega

theorem four_step (R u n : ℕ) :
    2 * sequence R u (n+4) ≤ sequence R u n + 6*(n+R+5) := by
  have b0 := one_step R u n
  have b1 := one_step R u (n+1)
  have b2 := one_step R u (n+2)
  have b3 := one_step R u (n+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at b0 b1 b2 b3
  by_cases h0 : (sequence R u n).gcd (n+2) = 1
  · by_cases h1 : (sequence R u (n+1)).gcd (n+3) = 1
    · by_cases h2 : (sequence R u (n+2)).gcd (n+4) = 1
      · have he : ¬ 2 ∣ n := fun he => hit_even he ⟨h0,h1,h2⟩
        have h3 : (sequence R u (n+3)).gcd (n+5) ≠ 1 :=
          fun h3 => hit_even (n:=n+1) (by omega) ⟨h1,h2,h3⟩
        have hc := contraction (n:=n+3) h3
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
      · have hc := contraction (n:=n+2) h2
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
    · have hc := contraction (n:=n+1) h1
      simp only [Nat.add_assoc, Nat.reduceAdd] at hc
      omega
  · have hc := contraction (n:=n) h0
    omega

theorem growth (R u n : ℕ) : sequence R u n ≤ u + 6*(n+R+6) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
      have h0 := ih k (by omega)
      have h4 := four_step R u k
      omega
    · have h0 : sequence R u 0 = u := rfl
      have h1 := one_step R u 0
      have h2 := one_step R u 1
      have h3 := one_step R u 2
      norm_num only [Nat.reduceAdd] at h1 h2 h3
      interval_cases n <;> omega

theorem positive {u : ℕ} (hu : 0 < u) (R n : ℕ) : 0 < sequence R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

/-- Every four consecutive classes contain a division. -/
theorem no_four_adds {R u : ℕ} (hR : 4 ≤ R) (hu : 0 < u) (n : ℕ) :
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧ (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1 ∧ (sequence R u (n+3)).gcd (n+5) = 1) := by
  rintro ⟨h0, h1, h2, h3⟩
  have e0 : sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h0]
  have e1 : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h1]
  have e2 : sequence R u (n+3) = sequence R u (n+2) + (n+4) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h2]
  have e3 : sequence R u (n+4) = sequence R u (n+3) + (n+5) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h3]
  have h4 := four_step R u n
  have hpos := positive hu R n
  have hval : sequence R u (n+4) = sequence R u n + (4*n + 14 + 4*R) := by omega
  omega

/-! ### The four-seed data -/

/-- The hypotheses on the seed data produced by R2's four-seed lemma. -/
structure Hyp (R T : ℕ) (v s : ℕ → ℕ) : Prop where
  hT : 0 < T
  seed : v 0 = R ∨ v 0 = R + 2 ∨ v 0 = 2 * R ∨ v 0 = 2 * R + 2
  pos : ∀ j, 0 < s j
  per : ∀ j, s (j + T) = s j
  vstep : ∀ j, v (j + 1) = if (v j).gcd (j + 2) = 1 then v j + (j + 2) + R
    else v j / (v j).gcd (j + 2)
  sstep : ∀ j, if (v j).gcd (j + 2) = 1 then s (j + 1) = s j + T
    else s (j + 1) * (v j).gcd (j + 2) = s j

variable {R T : ℕ} {v s : ℕ → ℕ}

/-- The seed sequence is the actual sequence with initial value `v 0`. -/
theorem eq_sequence (H : Hyp R T v s) : ∀ j, sequence R (v 0) j = v j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [OMA.S_oeis_a262922.sequence, ih, H.vstep j]

/-- The gcd word is `T`-periodic (R2's argument, with the data explicit). -/
theorem gcd_periodic (H : Hyp R T v s) :
    ∀ j, (v (j + T)).gcd (j + T + 2) = (v j).gcd (j + 2) := by
  intro j
  let g (n : ℕ) := (v n).gcd (n + 2)
  change g (j + T) = g j
  have step (i : ℕ) := H.sstep i
  change ∀ i, if g i = 1 then s (i + 1) = s i + T else s (i + 1) * g i = s i at step
  have pos (i : ℕ) : 0 < g i := Nat.gcd_pos_of_pos_right _ (by omega)
  have he (i : ℕ) (h : g i ≠ 1) : s (i + 1) ≤ s i := by
    have he := step i
    rw [if_neg h] at he
    rw [← he]
    exact Nat.le_mul_of_pos_right _ (pos i)
  have h0 := step j
  have h1 := step (j + T)
  have hshift : s (j + T + 1) = s (j + 1) := by
    rw [show j + T + 1 = j + 1 + T by omega, H.per]
  by_cases e0 : g j = 1 <;> by_cases e1 : g (j + T) = 1
  · rw [e0, e1]
  · rw [if_pos e0] at h0
    have hh := he (j + T) e1
    rw [hshift, H.per] at hh
    have htr : s (j + 1) ≤ s (j) := hh
    have h0' : s (j + 1) = s j + T := h0
    have hTp : 0 < T := H.hT
    omega
  · rw [if_pos e1] at h1
    have hh := he j e0
    have h1' : s (j + T + 1) = s (j + T) + T := h1
    rw [hshift, H.per] at h1'
    have hTp : 0 < T := H.hT
    omega
  · rw [if_neg e0] at h0
    rw [if_neg e1] at h1
    have h1' : s (j + T + 1) * g (j + T) = s (j + T) := h1
    rw [hshift, H.per] at h1'
    have h0' : s (j + 1) * g j = s j := h0
    exact Nat.eq_of_mul_eq_mul_left (H.pos (j + 1)) (h1'.trans h0'.symm)

/-- The gcd word is periodic under shifts by any multiple of `T`. -/
theorem gcd_periodic_add (H : Hyp R T v s) :
    ∀ n a, (v (n + a * T)).gcd (n + a * T + 2) = (v n).gcd (n + 2) := by
  intro n a
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul]
    rw [show n + (a * T + T) = (n + a * T) + T by omega, gcd_periodic H, ih]

/-- `s` is periodic under shifts by any multiple of `T`. -/
theorem s_per_add (H : Hyp R T v s) : ∀ j a, s (j + a * T) = s j := by
  intro j a
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul]
    rw [show j + (a * T + T) = (j + a * T) + T by omega, H.per, ih]

/-! ### The seed sequence is affine-periodic

The defect `D j = v (j+T) - v j - s j` is multiplied by `1/g` at a division and
unchanged at an addition, so it vanishes at one index exactly when it vanishes
at the next.  Over one period the gcd word has a division, hence
`D (j+T) * M = D j` with `M >= 2`; iterating, `2^k * |D (j+kT)| <= |D j|`,
while a nonzero defect stays nonzero.  So `D` vanishes identically. -/

theorem value_affine_periodic (hR : 4 ≤ R) (H : Hyp R T v s) :
    ∀ j, v (j + T) = v j + s j := by
  set D : ℕ → ℤ := fun j => (v (j + T) : ℤ) - (v j : ℤ) - (s j : ℤ) with hD
  have hTpos : 0 < T := H.hT
  have hgcd := gcd_periodic (R := R) (T := T) H
  have hadd : ∀ j, (v j).gcd (j + 2) = 1 → D (j + 1) = D j := by
    intro j h1
    have hvj := H.vstep j
    have hvT := H.vstep (j + T)
    have hsj := H.sstep j
    have hsT := H.sstep (j + T)
    have h1T : (v (j + T)).gcd (j + T + 2) = 1 := by rw [hgcd j]; exact h1
    rw [if_pos h1] at hvj hsj
    rw [if_pos h1T] at hvT hsT
    simp only [hD]
    rw [show j + 1 + T = j + T + 1 by omega, hvT, hvj, hsj]
    push_cast
    ring
  have hdiv : ∀ j, (v j).gcd (j + 2) ≠ 1 →
      D (j + 1) * ((v j).gcd (j + 2) : ℤ) = D j := by
    intro j h1
    have hvj := H.vstep j
    have hvT := H.vstep (j + T)
    have hsj := H.sstep j
    have hsT := H.sstep (j + T)
    have h1T : (v (j + T)).gcd (j + T + 2) ≠ 1 := by rw [hgcd j]; exact h1
    rw [if_neg h1] at hvj hsj
    rw [if_neg h1T] at hvT hsT
    have e1 : (v (j + T + 1) : ℤ) * ((v j).gcd (j + 2) : ℤ) = (v (j + T) : ℤ) := by
      have h : v (j + T + 1) * (v j).gcd (j + 2) = v (j + T) := by
        have hdvd : (v j).gcd (j + 2) ∣ v (j + T) := by
          rw [← hgcd j]; exact Nat.gcd_dvd_left _ _
        rw [hvT, hgcd j]
        exact Nat.div_mul_cancel hdvd
      exact_mod_cast h
    have e2 : (v (j + 1) : ℤ) * ((v j).gcd (j + 2) : ℤ) = (v j : ℤ) := by
      have h : v (j + 1) * (v j).gcd (j + 2) = v j := by
        rw [hvj]
        exact Nat.div_mul_cancel (Nat.gcd_dvd_left (v j) (j + 2))
      exact_mod_cast h
    have e5 : (s (j + 1) : ℤ) * ((v j).gcd (j + 2) : ℤ) = (s j : ℤ) := by
      exact_mod_cast hsj
    simp only [hD]
    rw [show j + 1 + T = j + T + 1 by omega]
    linear_combination e1 - e2 - e5
  -- `D` vanishes at `j+1` iff at `j`
  have hzero_iff : ∀ j, D (j + 1) = 0 ↔ D j = 0 := by
    intro j
    by_cases h1 : (v j).gcd (j + 2) = 1
    · rw [hadd j h1]
    · constructor
      · intro h
        have := hdiv j h1
        rw [h, zero_mul] at this
        exact this.symm
      · intro h
        have hpos : ((v j).gcd (j + 2) : ℤ) ≠ 0 := by
          have := Nat.gcd_pos_of_pos_right (v j) (by omega : 0 < j + 2)
          omega
        have := hdiv j h1
        rw [h] at this
        exact (mul_eq_zero.mp this).resolve_right hpos
  -- multipliers and the product over a period
  let Mul : ℕ → ℕ → ℤ := fun j i =>
    if (v (j + i)).gcd (j + i + 2) = 1 then 1 else ((v (j + i)).gcd (j + i + 2) : ℤ)
  have hMul_pos : ∀ j i, 1 ≤ Mul j i := by
    intro j i
    unfold Mul
    split
    · norm_num
    · have h := Nat.gcd_pos_of_pos_right (v (j + i)) (by omega : 0 < j + i + 2)
      have : (0:ℤ) < ((v (j + i)).gcd (j + i + 2) : ℤ) := by exact_mod_cast h
      omega
  have hMul_step : ∀ j i, D (j + i + 1) * Mul j i = D (j + i) := by
    intro j i
    unfold Mul
    split
    · next h1 => rw [mul_one]; exact hadd (j + i) h1
    · next h1 => exact hdiv (j + i) h1
  have hprod : ∀ j n, D (j + n) * (∏ i ∈ Finset.range n, Mul j i) = D j := by
    intro j n
    induction n with
    | zero => simp
    | succ n ih =>
      have hindex : j + (n + 1) = j + n + 1 := by omega
      rw [hindex, Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range n, Mul j i),
        ← mul_assoc, hMul_step j n, ih]
  -- a period contains a division
  have hperiod_div : ∀ j, ∃ i, i < T ∧ (v (j + i)).gcd (j + i + 2) ≠ 1 := by
    intro j
    have hv0 : 0 < v 0 := by
      rcases H.seed with h | h | h | h <;> omega
    have hnf := no_four_adds (R := R) (u := v 0) hR hv0 j
    have hex : ∃ m, m < 4 ∧ (v (j + m)).gcd (j + m + 2) ≠ 1 := by
      by_contra hcon
      push Not at hcon
      apply hnf
      have hvseq := eq_sequence (R := R) H
      have e : ∀ m : ℕ, m < 4 → (sequence R (v 0) (j + m)).gcd (j + m + 2) = 1 := by
        intro m hm; rw [hvseq]; exact hcon m hm
      exact ⟨e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)⟩
    obtain ⟨m, _hm4, hgm⟩ := hex
    refine ⟨m % T, Nat.mod_lt _ hTpos, ?_⟩
    have hsplit : j + m = j + (m % T) + (m / T) * T := by
      calc j + m = j + (m % T + T * (m / T)) := by
            rw [Nat.mod_add_div]
        _ = j + (m % T) + (m / T) * T := by ring
    rw [hsplit, gcd_periodic_add (R := R) (T := T) H] at hgm
    exact hgm
  have prod_ge_one : ∀ (j : ℕ) (s : Finset ℕ), (1:ℤ) ≤ ∏ x ∈ s, Mul j x := by
    intro j s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 : (1:ℤ) ≤ Mul j a := hMul_pos j a
      nlinarith [ih]
  have hprod_ge : ∀ j, 2 ≤ ∏ i ∈ Finset.range T, Mul j i := by
    intro j
    obtain ⟨i, hiT, hgi⟩ := hperiod_div j
    have hmem : i ∈ Finset.range T := Finset.mem_range.mpr hiT
    have h2 : (2:ℤ) ≤ Mul j i := by
      unfold Mul
      rw [if_neg hgi]
      have h := Nat.gcd_pos_of_pos_right (v (j + i)) (by omega : 0 < j + i + 2)
      have h2 : (2:ℕ) ≤ (v (j + i)).gcd (j + i + 2) := by omega
      exact_mod_cast h2
    have hsplit : ∏ x ∈ Finset.range T, Mul j x =
        Mul j i * ∏ x ∈ (Finset.range T).erase i, Mul j x := by
      rw [Finset.mul_prod_erase (Finset.range T) (Mul j) hmem]
    rw [hsplit]
    have hrest : (1:ℤ) ≤ ∏ x ∈ (Finset.range T).erase i, Mul j x := prod_ge_one j _
    nlinarith [h2, hrest]
  have hTstep : ∀ j, D (j + T) * (∏ i ∈ Finset.range T, Mul j i) = D j := fun j => hprod j T
  have hprod_nn : ∀ j, (0:ℤ) ≤ ∏ i ∈ Finset.range T, Mul j i := by
    intro j
    apply Finset.prod_nonneg
    intro i _
    linarith [hMul_pos j i]
  -- two-step decay
  have hdecay : ∀ j k, (2:ℕ)^k * (D (j + k * T)).natAbs ≤ (D j).natAbs := by
    intro j k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstepT := hTstep (j + k * T)
      have hMj := hprod_ge (j + k * T)
      have hMnn := hprod_nn (j + k * T)
      have hMj2 : 2 ≤ (∏ i ∈ Finset.range T, Mul (j + k * T) i).natAbs := by
        have hcast : (((∏ i ∈ Finset.range T, Mul (j + k * T) i).natAbs : ℤ)) =
            ∏ i ∈ Finset.range T, Mul (j + k * T) i := by
          simpa using hMnn
        have h2 : (2:ℤ) ≤ ((∏ i ∈ Finset.range T, Mul (j + k * T) i).natAbs : ℤ) := by
          rw [hcast]; exact hMj
        exact_mod_cast h2
      have habs : (D (j + k * T)).natAbs =
          (D (j + k * T + T)).natAbs * (∏ i ∈ Finset.range T, Mul (j + k * T) i).natAbs := by
        rw [← hstepT, Int.natAbs_mul]
      have hindex : j + (k + 1) * T = j + k * T + T := by
        rw [Nat.succ_mul]; omega
      have h1 : 2 * (D (j + k * T + T)).natAbs ≤ (D (j + k * T)).natAbs := by
        rw [habs]
        nlinarith [Nat.zero_le (D (j + k * T + T)).natAbs]
      calc (2:ℕ)^(k+1) * (D (j + (k + 1) * T)).natAbs
          = (2:ℕ)^k * (2 * (D (j + k * T + T)).natAbs) := by
            rw [pow_succ, hindex]; ring
        _ ≤ (2:ℕ)^k * (D (j + k * T)).natAbs := Nat.mul_le_mul_left _ h1
        _ ≤ (D j).natAbs := ih
  -- conclude
  intro j
  by_contra hj
  have hj' : D j ≠ 0 := by
    intro h
    apply hj
    have h' : (v (j + T) : ℤ) - (v j : ℤ) - (s j : ℤ) = 0 := h
    have h2 : (v (j + T) : ℤ) = (v j : ℤ) + (s j : ℤ) := by linarith
    exact_mod_cast h2
  have hkeep : ∀ k, D (j + k * T) ≠ 0 := by
    intro k
    induction k with
    | zero => simpa using hj'
    | succ k ih =>
      intro hzero
      have hindex : j + (k + 1) * T = j + k * T + T := by rw [Nat.succ_mul]; omega
      rw [hindex] at hzero
      have hstepT := hTstep (j + k * T)
      rw [hzero, zero_mul] at hstepT
      exact ih hstepT.symm
  have hbound : ∀ k, (2:ℕ)^k ≤ (D j).natAbs := by
    intro k
    have hd := hdecay j k
    have hpos : 0 < (D (j + k * T)).natAbs := by
      rw [Int.natAbs_pos]
      exact hkeep k
    have h1 : (2:ℕ)^k ≤ (2:ℕ)^k * (D (j + k * T)).natAbs := by
      have h2 := Nat.mul_le_mul_left ((2:ℕ)^k)
        (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos))
      simpa using h2
    omega
  have hlt : (D j).natAbs < 2 ^ ((D j).natAbs + 1) := by
    have h1 := Nat.lt_two_pow_self (n := (D j).natAbs)
    have h2 : 2 ^ ((D j).natAbs) ≤ 2 ^ ((D j).natAbs + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact absurd (hbound ((D j).natAbs + 1)) (not_le.mpr hlt)

/-- **The slope is bounded by `6T`.**  Iterating the affine periodicity, a slope
larger than `6T` would drive the seed sequence past R1's growth bound. -/
theorem slope_bound (hR : 4 ≤ R) (H : Hyp R T v s) : ∀ j, s j ≤ 6 * T := by
  intro j
  have haff := value_affine_periodic (R := R) (T := T) hR H
  have hiter : ∀ k, v (j + k * T) = v j + k * s j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := haff (j + k * T)
      have hindex : j + (k + 1) * T = j + k * T + T := by rw [Nat.succ_mul]; omega
      rw [hindex, h1, ih, s_per_add H j k]
      ring
  by_contra hbig
  push Not at hbig
  have hvseq := eq_sequence (R := R) (T := T) H
  let k := v 0 + 6 * (j + R + 6) + 1
  have hg : v (j + k * T) ≤ v 0 + 6 * ((j + k * T) + R + 6) := by
    have := growth R (v 0) (j + k * T)
    rwa [hvseq] at this
  have hk := hiter k
  have hkj : 0 < k := by dsimp [k]; omega
  -- lower bound: `k * s j >= k * (6T + 1) = 6kT + k`
  have hlow : 6 * T * k + k ≤ v (j + k * T) := by
    rw [hk]
    have h1 : k * (6 * T + 1) ≤ k * s j := Nat.mul_le_mul_left k (by omega)
    have h2 : k * (6 * T + 1) = 6 * T * k + k := by ring
    omega
  -- upper bound from growth
  have hup : v (j + k * T) ≤ v 0 + 6 * (j + R + 6) + 6 * T * k := by
    have h1 : (j + k * T) + R + 6 = (j + R + 6) + T * k := by ring
    rw [h1] at hg
    have h2 : 6 * ((j + R + 6) + T * k) = 6 * (j + R + 6) + 6 * T * k := by ring
    omega
  -- contradiction: `k = v 0 + 6*(j+R+6) + 1`
  have hk2 : k = v 0 + 6 * (j + R + 6) + 1 := rfl
  omega

/-! ### Slope integrality

`α_r = s r / T` is an integer.  The block formula gives `α r * (G − 1) = W_r`
with `G` the product of the divisors and `W_r` the weighted sum of the prefix
products at the additions; every divisor divides `T = 3^k`, so `G = 3^a`, and
`gcd (3^a − 1) (3^k) = 1` forces `3^a − 1 | W_r` and hence `T | s r`. -/

/-- Prefix products of the divisors over the block starting at `r`. -/
def P (v : ℕ → ℕ) (r : ℕ) : ℕ → ℕ := fun n =>
  ∏ i ∈ Finset.range n, (if (v (r + i)).gcd (r + i + 2) = 1 then 1
    else (v (r + i)).gcd (r + i + 2))

/-- Weighted sum over the block of length `n` starting at `r`. -/
def Wt (v : ℕ → ℕ) (r : ℕ) : ℕ → ℕ := fun n =>
  ∑ j ∈ Finset.range n,
    (if (v (r + j)).gcd (r + j + 2) = 1 then P v r j else 0)

/-- The telescoping identity behind the block formula. -/
theorem telescoping (H : Hyp R T v s) (r n : ℕ) :
    P v r n * s (r + n) = s r + T * Wt v r n := by
  induction n with
  | zero => simp [P, Wt]
  | succ n ih =>
    have hstep := H.sstep (r + n)
    have hidx : r + (n + 1) = r + n + 1 := by omega
    by_cases h1 : (v (r + n)).gcd (r + n + 2) = 1
    · rw [if_pos h1] at hstep
      have hP : P v r (n + 1) = P v r n := by
        simp only [P, Finset.prod_range_succ, if_pos h1, mul_one]
      have hW : Wt v r (n + 1) = Wt v r n + P v r n := by
        simp only [Wt, Finset.sum_range_succ, if_pos h1]
      rw [hidx, hP, hW, hstep, mul_add, ih]
      ring
    · rw [if_neg h1] at hstep
      have hP : P v r (n + 1) = P v r n * (v (r + n)).gcd (r + n + 2) := by
        simp only [P, Finset.prod_range_succ, if_neg h1]
      have hW : Wt v r (n + 1) = Wt v r n := by
        simp only [Wt, Finset.sum_range_succ, if_neg h1, add_zero]
      rw [hidx, hP, hW, mul_assoc,
        mul_comm ((v (r + n)).gcd (r + n + 2)) (s (r + n + 1)), hstep]
      exact ih

/-- The divisor at any index divides `T`. -/
theorem div_dvd_T (H : Hyp R T v s) (m : ℕ) : (v m).gcd (m + 2) ∣ T := by
  have h1 : (v m).gcd (m + 2) ∣ m + 2 := Nat.gcd_dvd_right _ _
  have h2 : (v m).gcd (m + 2) ∣ m + T + 2 := by
    rw [← gcd_periodic (R := R) (T := T) H m]
    exact Nat.gcd_dvd_right _ _
  have h3 := Nat.dvd_sub h2 h1
  rwa [show m + T + 2 - (m + 2) = T by omega] at h3

/-- A product of powers of three is a power of three. -/
theorem prod_pow_three {s : Finset ℕ} {f : ℕ → ℕ} (h : ∀ i ∈ s, ∃ c, f i = 3 ^ c) :
    ∃ a, ∏ i ∈ s, f i = 3 ^ a := by
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := h a (by simp)
    obtain ⟨b, hb⟩ := ih (fun i hi => h i (by simp [hi]))
    exact ⟨c + b, by rw [Finset.prod_insert ha, hc, hb, pow_add]⟩

/-- Products of factors `>= 1` are `>= 1`. -/
theorem prod_one_le {s : Finset ℕ} {f : ℕ → ℕ} (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := h a (by simp)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih (fun i hi => h i (by simp [hi]))
    nlinarith

/-- `3 ∤ (3^a - 1)` for `a >= 1`, hence `3^a - 1` is coprime to `3^k`. -/
theorem coprime_pow_three_sub_one {a k : ℕ} (ha : 1 ≤ a) :
    Nat.Coprime (3 ^ a - 1) (3 ^ k) := by
  have h3dvd : (3:ℕ) ∣ 3 ^ a := dvd_pow_self 3 (by omega)
  have h3not : ¬ (3:ℕ) ∣ (3 ^ a - 1) := by
    intro h
    have h1 : (3:ℕ) ∣ 3 ^ a - (3 ^ a - 1) := Nat.dvd_sub h3dvd h
    have h2 : 3 ^ a - (3 ^ a - 1) = 1 := by
      have hpos : 0 < 3 ^ a := pow_pos (by norm_num) a
      omega
    rw [h2] at h1
    omega
  have h3 : Nat.Coprime (3 ^ a - 1) 3 := by
    rw [Nat.coprime_comm]
    exact (Nat.prime_three.coprime_iff_not_dvd).mpr h3not
  exact h3.pow_right k

/-- **Slope integrality: `T` divides every scaled slope `s r`.** -/
theorem integrality (H : Hyp R T v s) (hR : 4 ≤ R) (hT3 : ∃ k, T = 3 ^ k) :
    ∀ r, T ∣ s r := by
  obtain ⟨k, hk⟩ := hT3
  intro r
  -- the block product is a power of three
  have hP3 : ∃ a, P v r T = 3 ^ a := by
    apply prod_pow_three
    intro i _
    by_cases h1 : (v (r + i)).gcd (r + i + 2) = 1
    · exact ⟨0, by simp [h1]⟩
    · have hdvd : (v (r + i)).gcd (r + i + 2) ∣ 3 ^ k := by
        have := div_dvd_T (R := R) (T := T) H (r + i)
        rwa [hk] at this
      obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
      exact ⟨c, by rw [if_neg h1]; exact hc⟩
  obtain ⟨a, hPa⟩ := hP3
  -- a division exists in every block: the product is at least two
  have hdiv : ∃ i, i < T ∧ (v (r + i)).gcd (r + i + 2) ≠ 1 := by
    have hv0 : 0 < v 0 := by rcases H.seed with h | h | h | h <;> omega
    have hnf := no_four_adds (R := R) (u := v 0) hR hv0 r
    have hex : ∃ m, m < 4 ∧ (v (r + m)).gcd (r + m + 2) ≠ 1 := by
      by_contra hcon
      push Not at hcon
      apply hnf
      have hvseq := eq_sequence (R := R) H
      have e : ∀ m : ℕ, m < 4 → (sequence R (v 0) (r + m)).gcd (r + m + 2) = 1 := by
        intro m hm; rw [hvseq]; exact hcon m hm
      exact ⟨e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)⟩
    obtain ⟨m, _hm, hgm⟩ := hex
    refine ⟨m % T, Nat.mod_lt _ H.hT, ?_⟩
    have hsplit : r + m = r + (m % T) + (m / T) * T := by
      calc r + m = r + (m % T + T * (m / T)) := by rw [Nat.mod_add_div]
        _ = r + (m % T) + (m / T) * T := by ring
    rw [hsplit, gcd_periodic_add (R := R) (T := T) H] at hgm
    exact hgm
  have hPge2 : 2 ≤ P v r T := by
    obtain ⟨i, hiT, hgi⟩ := hdiv
    have hmem : i ∈ Finset.range T := Finset.mem_range.mpr hiT
    have hfac : 2 ≤ (if (v (r + i)).gcd (r + i + 2) = 1 then 1
        else (v (r + i)).gcd (r + i + 2)) := by
      rw [if_neg hgi]
      have := Nat.gcd_pos_of_pos_right (v (r + i)) (by omega : 0 < r + i + 2)
      omega
    have hsplit : P v r T = (if (v (r + i)).gcd (r + i + 2) = 1 then 1
        else (v (r + i)).gcd (r + i + 2)) *
        ∏ x ∈ (Finset.range T).erase i,
          (if (v (r + x)).gcd (r + x + 2) = 1 then 1 else (v (r + x)).gcd (r + x + 2)) := by
      rw [P, ← Finset.mul_prod_erase (Finset.range T)
        (fun x => if (v (r + x)).gcd (r + x + 2) = 1 then 1 else (v (r + x)).gcd (r + x + 2)) hmem]
    rw [hsplit]
    have hrest : 1 ≤ ∏ x ∈ (Finset.range T).erase i,
        (if (v (r + x)).gcd (r + x + 2) = 1 then 1 else (v (r + x)).gcd (r + x + 2)) := by
      apply Finset.one_le_prod
      intro x _
      split
      · norm_num
      · exact Nat.gcd_pos_of_pos_right _ (by omega)
    nlinarith
  have ha : 1 ≤ a := by
    by_contra h
    push Not at h
    interval_cases a
    rw [hPa] at hPge2
    norm_num at hPge2
  -- telescoped identity at `n = T`
  have htel := telescoping (R := R) (T := T) H r T
  rw [H.per r] at htel
  have hmul : s r * P v r T = s r + T * Wt v r T := by rw [mul_comm]; exact htel
  -- `Q = 3^a - 1` divides `Wt`
  obtain ⟨Q, hQ⟩ : ∃ Q, P v r T = Q + 1 := ⟨P v r T - 1, by omega⟩
  have hQ3 : Q = 3 ^ a - 1 := by rw [hQ] at hPa; omega
  have hQpos : 0 < Q := by
    rw [hQ3]
    have h1 : 1 < 3 ^ a := by
      calc 1 = 3 ^ 0 := by norm_num
        _ < 3 ^ a := Nat.pow_lt_pow_right (by norm_num) ha
    omega
  have hcop : Nat.Coprime Q T := by
    rw [hQ3, hk]
    exact coprime_pow_three_sub_one ha
  have hQdvd : Q ∣ T * Wt v r T := by
    have hTeq : T * Wt v r T = Q * s r := by
      rw [hQ] at hmul
      nlinarith
    rw [hTeq]
    exact ⟨s r, rfl⟩
  have hQW : Q ∣ Wt v r T := hcop.dvd_of_dvd_mul_left hQdvd
  obtain ⟨c, hc⟩ := hQW
  -- hence `T ∣ s r`
  refine ⟨c, ?_⟩
  rw [hQ, hc] at hmul
  have hQs : Q * s r = Q * (T * c) := by nlinarith
  exact Nat.eq_of_mul_eq_mul_left hQpos hQs

/-! ### The word structure for `T = 3^k`

Feeding the abstract arithmetic core `ThreeK.word_3k_structure` with the data
proved above: the slopes are integers, `T`-periodic, in `(0,6]`, and every
divisor divides both `T` and its class offset. -/

/-- **The reset-free word of a `3^k`-periodic tail is forced.**  Every divisor is
`3`, the division classes are exactly `n ≡ 1 (mod 3)`, and the scaled slopes are
`(2T, 3T, T)` repeating. -/
theorem three_k_word (hR : 4 ≤ R) (hk : ∃ k, T = 3 ^ k) (H : Hyp R T v s) :
    (∀ n, (v n).gcd (n + 2) = 1 ↔ ¬ 3 ∣ n + 2) ∧
    (∀ n, (v n).gcd (n + 2) ≠ 1 → (v n).gcd (n + 2) = 3) ∧
    (∀ j, s (3 * j) = 2 * T ∧ s (3 * j + 1) = 3 * T ∧ s (3 * j + 2) = T) := by
  obtain ⟨k, hk⟩ := hk
  let g : ℕ → ℕ := fun n => (v n).gcd (n + 2)
  let step : ℕ → WordStep := fun n => if g n = 1 then .add else .div (g n)
  let α : ℕ → ℕ := fun n => s n / T
  have hα : ∀ n, s n = T * α n := by
    intro n
    have hdvd := integrality (R := R) (T := T) H hR ⟨k, hk⟩ n
    dsimp only [α]
    rw [mul_comm, Nat.div_mul_cancel hdvd]
  have hstep_per : ∀ n, step (n + T) = step n := by
    intro n
    have h1 : g (n + T) = g n := gcd_periodic (R := R) (T := T) H n
    by_cases h : g n = 1
    · have h2 : g (n + T) = 1 := by rw [h1]; exact h
      unfold step
      rw [if_pos h2, if_pos h]
    · have h2 : g (n + T) ≠ 1 := by rw [h1]; exact h
      unfold step
      rw [if_neg h2, if_neg h, h1]
  have hα_per : ∀ n, α (n + T) = α n := by
    intro n
    have h1 : T * α (n + T) = T * α n := by
      rw [← hα (n + T), ← hα n, H.per n]
    exact Nat.eq_of_mul_eq_mul_left H.hT h1
  have hg_eq : ∀ n, g n = (v n).gcd (n + 2) := fun n => rfl
  have hadd : ∀ n, step n = .add → α (n + 1) = α n + 1 := by
    intro n hn
    have hg1 : g n = 1 := by
      by_contra h
      unfold step at hn
      rw [if_neg h] at hn
      exact absurd hn (by simp)
    have hs := H.sstep n
    rw [if_pos hg1] at hs
    have h1 : T * α (n + 1) = T * (α n + 1) := by
      rw [← hα (n + 1), hs, hα n]
      ring
    exact Nat.eq_of_mul_eq_mul_left H.hT h1
  have hdiv : ∀ n m, step n = .div m → α (n + 1) * m = α n := by
    intro n m hn
    have hne : g n ≠ 1 := by
      intro h
      unfold step at hn
      rw [if_pos h] at hn
      exact absurd hn (by simp)
    have hgm : (v n).gcd (n + 2) = m := by
      unfold step at hn
      rw [if_neg hne] at hn
      simpa using hn
    have hs := H.sstep n
    rw [if_neg hne] at hs
    rw [hgm] at hs
    have h1 : T * (α (n + 1) * m) = T * α n := by
      rw [← mul_assoc, ← hα (n + 1), ← hα n]
      exact hs
    exact Nat.eq_of_mul_eq_mul_left H.hT h1
  have hdiv2 : ∀ n m, step n = .div m → 2 ≤ m := by
    intro n m hn
    have hne : g n ≠ 1 := by
      intro h
      unfold step at hn
      rw [if_pos h] at hn
      exact absurd hn (by simp)
    have hgm : (v n).gcd (n + 2) = m := by
      unfold step at hn
      rw [if_neg hne] at hn
      simpa using hn
    have hpos : 0 < (v n).gcd (n + 2) := Nat.gcd_pos_of_pos_right _ (by omega)
    rw [hgm] at hpos
    have hne' : m ≠ 1 := by rw [← hgm]; exact hne
    omega
  have hdivT : ∀ n m, step n = .div m → m ∣ T := by
    intro n m hn
    have hne : g n ≠ 1 := by
      intro h
      unfold step at hn
      rw [if_pos h] at hn
      exact absurd hn (by simp)
    have hgm : (v n).gcd (n + 2) = m := by
      unfold step at hn
      rw [if_neg hne] at hn
      simpa using hn
    rw [← hgm]
    exact div_dvd_T (R := R) (T := T) H n
  have hdivoff : ∀ n m, step n = .div m → m ∣ n + 2 := by
    intro n m hn
    have hne : g n ≠ 1 := by
      intro h
      unfold step at hn
      rw [if_pos h] at hn
      exact absurd hn (by simp)
    have hgm : (v n).gcd (n + 2) = m := by
      unfold step at hn
      rw [if_neg hne] at hn
      simpa using hn
    rw [← hgm]
    exact Nat.gcd_dvd_right _ _
  have hnofour : ∀ n, ¬ (step n = .add ∧ step (n + 1) = .add ∧
      step (n + 2) = .add ∧ step (n + 3) = .add) := by
    intro n h
    have hg1 : ∀ i, step (n + i) = .add → g (n + i) = 1 := by
      intro i hi
      by_contra hne
      unfold step at hi
      rw [if_neg hne] at hi
      exact absurd hi (by simp)
    have hv0 : 0 < v 0 := by rcases H.seed with h | h | h | h <;> omega
    have hnf := no_four_adds (R := R) (u := v 0) hR hv0 n
    have hvseq := eq_sequence (R := R) H
    have e : ∀ i : ℕ, i < 4 → (sequence R (v 0) (n + i)).gcd (n + i + 2) = 1 := by
      intro i hi
      rw [hvseq]
      have hsi : step (n + i) = .add := by
        match i with
        | 0 => simpa using h.1
        | 1 => simpa using h.2.1
        | 2 => simpa using h.2.2.1
        | 3 => simpa using h.2.2.2
      exact hg1 i hsi
    exact hnf ⟨e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)⟩
  have hαpos : ∀ n, 0 < α n := by
    intro n
    have h1 : 0 < T * α n := by rw [← hα n]; exact H.pos n
    have hne : α n ≠ 0 := by
      intro h
      rw [h, mul_zero] at h1
      exact absurd h1 (by omega)
    exact Nat.pos_of_ne_zero hne
  have hα6 : ∀ n, α n ≤ 6 := by
    intro n
    have h1 : T * α n ≤ T * 6 := by
      rw [← hα n]
      have := slope_bound (R := R) (T := T) hR H n
      omega
    exact Nat.le_of_mul_le_mul_left h1 H.hT
  have hstr := word_3k_structure (T := T) (k := k) hk step α hstep_per hα_per
    hadd hdiv hdiv2 hdivT hdivoff hnofour hαpos hα6
  obtain ⟨hdiv3, hadd_iff, hslopes⟩ := hstr
  refine ⟨?_, ?_, ?_⟩
  · intro n
    constructor
    · intro h1
      have hstep : step n = .add := by
        unfold step
        rw [if_pos h1]
      exact (hadd_iff n).mp hstep
    · intro h3
      have hstep := (hadd_iff n).mpr h3
      unfold step at hstep
      by_contra hne
      rw [if_neg hne] at hstep
      exact absurd hstep (by simp)
  · intro n hn
    have hstep : step n = .div ((v n).gcd (n + 2)) := by
      unfold step
      rw [if_neg hn]
    exact hdiv3 n ((v n).gcd (n + 2)) hstep
  · intro j
    obtain ⟨h1, h2, h3⟩ := hslopes j
    refine ⟨?_, ?_, ?_⟩
    · rw [hα (3 * j), h1, mul_comm]
    · rw [hα (3 * j + 1), h2, mul_comm]
    · rw [hα (3 * j + 2), h3, mul_one]

/-! ### The excess and the seed

The excess `e n = v n − α n * (n+2)` satisfies `e (n+1) = e n + R − 1 − α n` at
an addition and `e (n+1) * g = e n − α n` at a division by `g`.  The word is
`3`-periodic, so the `3`-step map has the `3`-periodic fixed point
`(2R−6, 3R−9, R−4)`; the defect from it is multiplied by `1/3` every three
steps, hence (by `T`-periodicity) vanishes.  The seed
`v 0 = e 0 + 2 α 0 = 2R − 2` forces `R = 2` or `R = 4`, and `R = 4` gives
`e (3j+2) = 0`, i.e. `v (3j+2) = 3j+4`, at an additive class. -/

theorem no_reset_free_three_pow {R initial : ℕ} (hR : 4 ≤ R) (hu : 0 < initial)
    {T N k : ℕ} (hT : 0 < T) (hTk : T = 3 ^ k)
    (hqp : ∀ n ≥ N, sequence R initial (n + 2 * T) + sequence R initial n =
      2 * sequence R initial (n + T))
    (hpos : ∀ n ≥ N, sequence R initial n < sequence R initial (n + T)) : False := by
  obtain ⟨v, s, hseed, hspos, hper, hv, hs⟩ :=
    A262922.reset_free_four_seeds hR hu hT hqp hpos
  let H : Hyp R T v s := ⟨hT, hseed, hspos, hper, hv, hs⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · -- `T = 1`
    subst hk0
    simp only [pow_zero] at hTk
    subst hTk
    have hv0 : 0 < v 0 := by rcases hseed with h | h | h | h <;> omega
    have hvseq := eq_sequence (R := R) H
    have hex : ∃ i, (v i).gcd (i + 2) ≠ 1 := by
      by_contra hcon
      push Not at hcon
      exact no_four_adds (R := R) (u := v 0) hR hv0 0
        ⟨by rw [hvseq]; exact hcon 0, by rw [hvseq]; exact hcon 1,
         by rw [hvseq]; exact hcon 2, by rw [hvseq]; exact hcon 3⟩
    obtain ⟨i, hi⟩ := hex
    have hdvd := div_dvd_T (R := R) H i
    rw [Nat.dvd_one] at hdvd
    exact hi hdvd
  · -- `k >= 1`
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hTmod3 : T % 3 = 0 := by
      rw [hTk, pow_succ]
      exact Nat.mod_eq_zero_of_dvd ⟨3 ^ k', by rw [mul_comm]⟩
    obtain ⟨hadd_iff, hdiv3, hslopes⟩ := three_k_word (R := R) (T := T) hR ⟨k'+1, hTk⟩ H
    -- the slopes are integers
    let α : ℕ → ℕ := fun n => s n / T
    have hα : ∀ n, s n = T * α n := by
      intro n
      have hdvd := integrality (R := R) (T := T) H hR ⟨k'+1, hTk⟩ n
      dsimp only [α]
      rw [Nat.mul_comm, Nat.div_mul_cancel hdvd]
    have hαT : ∀ n, α (n + T) = α n := by
      intro n
      have h1 : T * α (n + T) = T * α n := by rw [← hα (n + T), ← hα n, H.per n]
      exact Nat.eq_of_mul_eq_mul_left H.hT h1
    -- the three slope values
    have hα0 : ∀ j, α (3 * j) = 2 := by
      intro j
      have h := (hslopes j).1
      have h1 : T * α (3 * j) = T * 2 := by rw [← hα (3 * j), h]; ring
      exact Nat.eq_of_mul_eq_mul_left H.hT h1
    have hα1 : ∀ j, α (3 * j + 1) = 3 := by
      intro j
      have h := (hslopes j).2.1
      have h1 : T * α (3 * j + 1) = T * 3 := by rw [← hα (3 * j + 1), h]; ring
      exact Nat.eq_of_mul_eq_mul_left H.hT h1
    have hα2 : ∀ j, α (3 * j + 2) = 1 := by
      intro j
      have h := (hslopes j).2.2
      have h1 : T * α (3 * j + 2) = T * 1 := by rw [← hα (3 * j + 2), h, mul_one]
      exact Nat.eq_of_mul_eq_mul_left H.hT h1
    -- gcd values by residue
    have hg0 : ∀ j, (v (3 * j)).gcd (3 * j + 2) = 1 := by
      intro j; rw [hadd_iff]; omega
    have hg1 : ∀ j, (v (3 * j + 1)).gcd (3 * j + 1 + 2) ≠ 1 := by
      intro j h1
      have h2 := (hadd_iff (3 * j + 1)).mp h1
      omega
    have hg2 : ∀ j, (v (3 * j + 2)).gcd (3 * j + 2 + 2) = 1 := by
      intro j; rw [hadd_iff]; omega
    have hg4 : ∀ j, (v (3 * j + 4)).gcd (3 * j + 4 + 2) ≠ 1 := by
      intro j h1
      have h2 := (hadd_iff (3 * j + 4)).mp h1
      omega
    -- the excess
    let e : ℕ → ℤ := fun n => (v n : ℤ) - (α n : ℤ) * ((n : ℤ) + 2)
    have he_add : ∀ n, (v n).gcd (n + 2) = 1 →
        e (n + 1) = e n + (R : ℤ) - 1 - (α n : ℤ) := by
      intro n h1
      have hv1 : v (n + 1) = v n + (n + 2) + R := by
        rw [H.vstep n]; simp [h1]
      have hs1 : s (n + 1) = s n + T := by
        have := H.sstep n; rw [if_pos h1] at this; exact this
      have ha1 : α (n + 1) = α n + 1 := by
        have h1' : T * α (n + 1) = T * (α n + 1) := by
          rw [← hα (n + 1), hs1, hα n]; ring
        exact Nat.eq_of_mul_eq_mul_left H.hT h1'
      dsimp only [e]
      rw [hv1, ha1]
      push_cast
      ring
    have he_div : ∀ n, (v n).gcd (n + 2) ≠ 1 →
        e (n + 1) * ((v n).gcd (n + 2) : ℤ) = e n - (α n : ℤ) := by
      intro n h1
      have hv1 : v (n + 1) * (v n).gcd (n + 2) = v n := by
        rw [H.vstep n, if_neg h1]
        exact Nat.div_mul_cancel (Nat.gcd_dvd_left (v n) (n + 2))
      have hs1 : s (n + 1) * (v n).gcd (n + 2) = s n := by
        have := H.sstep n; rw [if_neg h1] at this; exact this
      have ha1 : α (n + 1) * (v n).gcd (n + 2) = α n := by
        have h1' : T * (α (n + 1) * (v n).gcd (n + 2)) = T * α n := by
          rw [← mul_assoc, ← hα (n + 1), hs1, hα n]
        exact Nat.eq_of_mul_eq_mul_left H.hT h1'
      have hv1' : (v (n + 1) : ℤ) * ((v n).gcd (n + 2) : ℤ) = (v n : ℤ) := by
        exact_mod_cast hv1
      have ha1' : (α (n + 1) : ℤ) * ((v n).gcd (n + 2) : ℤ) = (α n : ℤ) := by
        exact_mod_cast ha1
      dsimp only [e]
      push_cast
      linear_combination hv1' - ((n : ℤ) + 3) * ha1' 
    -- the periodic excess
    have he_per : ∀ n, e (n + T) = e n := by
      intro n
      have hvT : v (n + T) = v n + s n := value_affine_periodic (R := R) (T := T) hR H n
      have h3 : (s n : ℤ) = (T : ℤ) * (α n : ℤ) := by exact_mod_cast (hα n)
      dsimp only [e]
      rw [hvT, hαT n]
      push_cast
      linear_combination h3
    -- the fixed point and the defect
    let es : ℕ → ℤ := fun n =>
      if n % 3 = 0 then 2 * (R : ℤ) - 6
      else if n % 3 = 1 then 3 * (R : ℤ) - 9 else (R : ℤ) - 4
    let u : ℕ → ℤ := fun n => e n - es n
    have hes0 : ∀ j, es (3 * j) = 2 * (R : ℤ) - 6 := by
      intro j
      dsimp only [es]
      rw [if_pos (show (3 * j) % 3 = 0 by omega)]
    have hes1 : ∀ j, es (3 * j + 1) = 3 * (R : ℤ) - 9 := by
      intro j
      dsimp only [es]
      rw [if_neg (show ¬ (3 * j + 1) % 3 = 0 by omega),
        if_pos (show (3 * j + 1) % 3 = 1 by omega)]
    have hes2 : ∀ j, es (3 * j + 2) = (R : ℤ) - 4 := by
      intro j
      dsimp only [es]
      rw [if_neg (show ¬ (3 * j + 2) % 3 = 0 by omega),
        if_neg (show ¬ (3 * j + 2) % 3 = 1 by omega)]
    have hes_per : ∀ n, es (n + T) = es n := by
      intro n
      dsimp only [es]
      have h : (n + T) % 3 = n % 3 := by
        rw [Nat.add_mod, hTmod3, Nat.add_zero, Nat.mod_mod]
      rw [h]
    have hu_per : ∀ n, u (n + T) = u n := by
      intro n
      dsimp only [u]
      rw [he_per, hes_per]
    -- the three-step relations
    have hstep0 : ∀ j, 3 * u (3 * j + 3) = u (3 * j) := by
      intro j
      have e0 := he_add (3 * j) (hg0 j)
      have e1 := he_div (3 * j + 1) (hg1 j)
      have e2 := he_add (3 * j + 2) (hg2 j)
      have hg : ((v (3 * j + 1)).gcd (3 * j + 1 + 2) : ℤ) = 3 := by
        exact_mod_cast hdiv3 (3 * j + 1) (hg1 j)
      rw [hg] at e1
      rw [show (α (3 * j) : ℤ) = 2 from by exact_mod_cast hα0 j] at e0
      rw [show (α (3 * j + 1) : ℤ) = 3 from by exact_mod_cast hα1 j] at e1
      rw [show (α (3 * j + 2) : ℤ) = 1 from by exact_mod_cast hα2 j] at e2
      have h2 : es (3 * j + 3) = 2 * (R : ℤ) - 6 := by
        rw [show 3 * j + 3 = 3 * (j + 1) by ring]; exact hes0 (j + 1)
      have h3 : es (3 * j) = 2 * (R : ℤ) - 6 := hes0 j
      dsimp only [u]
      rw [h2, h3]
      linarith [e0, e1, e2]
    have hstep1 : ∀ j, 3 * u (3 * j + 1 + 3) = u (3 * j + 1) := by
      intro j
      have e1 := he_div (3 * j + 1) (hg1 j)
      have e2 := he_add (3 * j + 2) (hg2 j)
      have e3 := he_add (3 * j + 3) (hg0 (j + 1))
      have hg : ((v (3 * j + 1)).gcd (3 * j + 1 + 2) : ℤ) = 3 := by
        exact_mod_cast hdiv3 (3 * j + 1) (hg1 j)
      rw [hg] at e1
      rw [show (α (3 * j + 1) : ℤ) = 3 from by exact_mod_cast hα1 j] at e1
      rw [show (α (3 * j + 2) : ℤ) = 1 from by exact_mod_cast hα2 j] at e2
      rw [show (α (3 * j + 3) : ℤ) = 2 from by exact_mod_cast hα0 (j + 1)] at e3
      have h2 : es (3 * j + 1 + 3) = 3 * (R : ℤ) - 9 := by
        rw [show 3 * j + 1 + 3 = 3 * (j + 1) + 1 by ring]; exact hes1 (j + 1)
      have h3 : es (3 * j + 1) = 3 * (R : ℤ) - 9 := hes1 j
      dsimp only [u]
      rw [h2, h3]
      linarith [e1, e2, e3]
    have hstep2 : ∀ j, 3 * u (3 * j + 2 + 3) = u (3 * j + 2) := by
      intro j
      have e0 := he_add (3 * j + 2) (hg2 j)
      have e1 := he_add (3 * j + 3) (hg0 (j + 1))
      have e2 := he_div (3 * j + 4) (hg4 j)
      have hg : ((v (3 * j + 4)).gcd (3 * j + 4 + 2) : ℤ) = 3 := by
        exact_mod_cast hdiv3 (3 * j + 4) (hg4 j)
      rw [hg] at e2
      rw [show (α (3 * j + 2) : ℤ) = 1 from by exact_mod_cast hα2 j] at e0
      rw [show (α (3 * j + 3) : ℤ) = 2 from by exact_mod_cast hα0 (j + 1)] at e1
      rw [show (α (3 * j + 4) : ℤ) = 3 from by exact_mod_cast hα1 (j + 1)] at e2
      have h2 : es (3 * j + 2 + 3) = (R : ℤ) - 4 := by
        rw [show 3 * j + 2 + 3 = 3 * (j + 1) + 2 by ring]; exact hes2 (j + 1)
      have h3 : es (3 * j + 2) = (R : ℤ) - 4 := hes2 j
      dsimp only [u]
      rw [h2, h3]
      linarith [e0, e1, e2]
    -- every step of three divides the defect by three
    have hstep : ∀ n, 3 * u (n + 3) = u n := by
      intro n
      obtain ⟨j, h | h | h⟩ : ∃ j, n = 3 * j ∨ n = 3 * j + 1 ∨ n = 3 * j + 2 := by
        have h3 : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
        have hn : n = 3 * (n / 3) + n % 3 := by have := Nat.div_add_mod n 3; omega
        interval_cases h : n % 3
        · exact ⟨n / 3, Or.inl (by omega)⟩
        · exact ⟨n / 3, Or.inr (Or.inl (by omega))⟩
        · exact ⟨n / 3, Or.inr (Or.inr (by omega))⟩
      · subst h; exact hstep0 j
      · subst h; exact hstep1 j
      · subst h; exact hstep2 j
    -- `m` steps of `+3` multiply the defect by `3^m`
    have hprog : ∀ n m, u (n + 3 * m) * (3 : ℤ) ^ m = u n := by
      intro n m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        have h1 : 3 * u (n + 3 * m + 3) = u (n + 3 * m) := hstep (n + 3 * m)
        calc u (n + 3 * (m + 1)) * ((3 : ℤ) ^ m * 3)
            = (u (n + 3 * m + 3) * 3) * (3 : ℤ) ^ m := by
              rw [show n + 3 * (m + 1) = n + 3 * m + 3 by ring]; ring
          _ = u (n + 3 * m) * (3 : ℤ) ^ m := by rw [mul_comm (u _) 3, h1]
          _ = u n := ih
    -- the defect vanishes
    have hu0 : ∀ n, u n = 0 := by
      intro n
      have hp := hprog n (3 ^ k')
      rw [show 3 * 3 ^ k' = T by rw [hTk, pow_succ]; ring] at hp
      rw [hu_per n] at hp
      have hne : ((3 : ℤ) ^ (3 ^ k') - 1) ≠ 0 := by
        have h2 : (3 : ℤ) ^ 1 ≤ 3 ^ (3 ^ k') :=
          pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ 3 ^ k')
        norm_num at h2 ⊢
        linarith
      have h2 : u n * ((3 : ℤ) ^ (3 ^ k') - 1) = 0 := by
        have h3 : u n * (3 : ℤ) ^ (3 ^ k') = u n := hp
        rw [mul_sub, mul_one, h3, sub_self]
      exact (mul_eq_zero.mp h2).resolve_right hne
    -- the seed
    have he0 : e 0 = 2 * (R : ℤ) - 6 := by
      have := hu0 0
      dsimp only [u] at this
      have h3 : es 0 = 2 * (R : ℤ) - 6 := by
        have := hes0 0; simpa using this
      rw [h3] at this
      linarith
    have ha0 : (α 0 : ℤ) = 2 := by exact_mod_cast hα0 0
    have hv0eq : (v 0 : ℤ) = e 0 + (α 0 : ℤ) * ((0 : ℤ) + 2) := by
      dsimp only [e]; ring
    have hv0n : v 0 = 2 * R - 2 := by
      have h1 : ((v 0 : ℕ) : ℤ) = 2 * (R : ℤ) - 2 := by rw [hv0eq, he0, ha0]; ring
      have h2 : ((2 * R - 2 : ℕ) : ℤ) = 2 * (R : ℤ) - 2 := by
        have h3 : 2 ≤ 2 * R := by omega
        push_cast [h3]; ring
      have : ((v 0 : ℕ) : ℤ) = ((2 * R - 2 : ℕ) : ℤ) := by rw [h1, h2]
      exact_mod_cast this
    have hseedR : R = 2 ∨ R = 4 := by
      rw [hv0n] at hseed
      omega
    have hR4 : R = 4 := by
      rcases hseedR with h | h
      · omega
      · exact h
    -- `R = 4` makes the excess vanish at the additive class `3j+2`
    have hcontr : (v 2).gcd (2 + 2) = 1 := by
      rw [hadd_iff]; omega
    have hu2 : e 2 = 0 := by
      have := hu0 2
      dsimp only [u] at this
      have h3 : es 2 = (R : ℤ) - 4 := by
        have := hes2 0; simpa using this
      rw [h3, hR4] at this
      simpa using this
    have hv2 : v 2 = 4 := by
      have hα2' : α 2 = 1 := by have := hα2 0; simpa using this
      have h2' : (v 2 : ℤ) = 4 := by
        have h := hu2
        dsimp only [e] at h
        rw [show ((2 : ℕ) : ℤ) + 2 = 4 by norm_num, hα2'] at h
        norm_num at h
        linarith
      exact_mod_cast h2'
    rw [hv2] at hcontr
    norm_num at hcontr

/-
  A262922 — the `T = 2^k` case, end to end.

  The `p = 2` case needs its own structure theory (the even-class walk), but
  the first ingredient — slope integrality for a prime-power period — is shared
  with the `3^k` case and is proved here for a general prime `p`.
-/

open OMA.S_oeis_a262922


/-! ### Slope integrality for prime-power periods -/

/-- A product of powers of `p` is a power of `p`. -/
theorem prod_pow_prime {s : Finset ℕ} {f : ℕ → ℕ} {p : ℕ}
    (h : ∀ i ∈ s, ∃ c, f i = p ^ c) : ∃ a, ∏ i ∈ s, f i = p ^ a := by
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := h a (by simp)
    obtain ⟨b, hb⟩ := ih (fun i hi => h i (by simp [hi]))
    exact ⟨c + b, by rw [Finset.prod_insert ha, hc, hb, pow_add]⟩

/-- `p ∤ (p^a - 1)` for `a >= 1`, hence `p^a - 1` is coprime to `p^k`. -/
theorem coprime_prime_pow_sub_one {p a k : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    Nat.Coprime (p ^ a - 1) (p ^ k) := by
  have hpdvd : p ∣ p ^ a := dvd_pow_self p (by omega)
  have hpnot : ¬ p ∣ (p ^ a - 1) := by
    intro h
    have h1 : p ∣ p ^ a - (p ^ a - 1) := Nat.dvd_sub hpdvd h
    have h2 : p ^ a - (p ^ a - 1) = 1 := by
      have hpos : 0 < p ^ a := pow_pos hp.pos a
      omega
    rw [h2] at h1
    exact hp.not_dvd_one h1
  have h3 : Nat.Coprime (p ^ a - 1) p := by
    rw [Nat.coprime_comm]
    exact (hp.coprime_iff_not_dvd).mpr hpnot
  exact h3.pow_right k

theorem integrality_of_prime (H : Hyp R T v s) (hR : 4 ≤ R) {p : ℕ} (hp : p.Prime)
    (hT3 : ∃ k, T = p ^ k) :
    ∀ r, T ∣ s r := by
  obtain ⟨k, hk⟩ := hT3
  intro r
  -- the block product is a power of p
  have hP3 : ∃ a, P v r T = p ^ a := by
    apply prod_pow_prime
    intro i _
    by_cases h1 : (v (r + i)).gcd (r + i + 2) = 1
    · exact ⟨0, by simp [h1]⟩
    · have hdvd : (v (r + i)).gcd (r + i + 2) ∣ p ^ k := by
        have := div_dvd_T (R := R) (T := T) H (r + i)
        rwa [hk] at this
      obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      exact ⟨c, by rw [if_neg h1]; exact hc⟩
  obtain ⟨a, hPa⟩ := hP3
  -- a division exists in every block: the product is at least two
  have hdiv : ∃ i, i < T ∧ (v (r + i)).gcd (r + i + 2) ≠ 1 := by
    have hv0 : 0 < v 0 := by rcases H.seed with h | h | h | h <;> omega
    have hnf := no_four_adds (R := R) (u := v 0) hR hv0 r
    have hex : ∃ m, m < 4 ∧ (v (r + m)).gcd (r + m + 2) ≠ 1 := by
      by_contra hcon
      push Not at hcon
      apply hnf
      have hvseq := eq_sequence (R := R) H
      have e : ∀ m : ℕ, m < 4 → (sequence R (v 0) (r + m)).gcd (r + m + 2) = 1 := by
        intro m hm; rw [hvseq]; exact hcon m hm
      exact ⟨e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)⟩
    obtain ⟨m, _hm, hgm⟩ := hex
    refine ⟨m % T, Nat.mod_lt _ H.hT, ?_⟩
    have hsplit : r + m = r + (m % T) + (m / T) * T := by
      calc r + m = r + (m % T + T * (m / T)) := by rw [Nat.mod_add_div]
        _ = r + (m % T) + (m / T) * T := by ring
    rw [hsplit, gcd_periodic_add (R := R) (T := T) H] at hgm
    exact hgm
  have hPge2 : 2 ≤ P v r T := by
    obtain ⟨i, hiT, hgi⟩ := hdiv
    have hmem : i ∈ Finset.range T := Finset.mem_range.mpr hiT
    have hfac : 2 ≤ (if (v (r + i)).gcd (r + i + 2) = 1 then 1
        else (v (r + i)).gcd (r + i + 2)) := by
      rw [if_neg hgi]
      have := Nat.gcd_pos_of_pos_right (v (r + i)) (by omega : 0 < r + i + 2)
      omega
    have hsplit : P v r T = (if (v (r + i)).gcd (r + i + 2) = 1 then 1
        else (v (r + i)).gcd (r + i + 2)) *
        ∏ x ∈ (Finset.range T).erase i,
          (if (v (r + x)).gcd (r + x + 2) = 1 then 1 else (v (r + x)).gcd (r + x + 2)) := by
      rw [P, ← Finset.mul_prod_erase (Finset.range T)
        (fun x => if (v (r + x)).gcd (r + x + 2) = 1 then 1 else (v (r + x)).gcd (r + x + 2)) hmem]
    rw [hsplit]
    have hrest : 1 ≤ ∏ x ∈ (Finset.range T).erase i,
        (if (v (r + x)).gcd (r + x + 2) = 1 then 1 else (v (r + x)).gcd (r + x + 2)) := by
      apply Finset.one_le_prod
      intro x _
      split
      · norm_num
      · exact Nat.gcd_pos_of_pos_right _ (by omega)
    nlinarith
  have ha : 1 ≤ a := by
    by_contra h
    push Not at h
    interval_cases a
    rw [hPa] at hPge2
    simp at hPge2
  -- telescoped identity at `n = T`
  have htel := telescoping (R := R) (T := T) H r T
  rw [H.per r] at htel
  have hmul : s r * P v r T = s r + T * Wt v r T := by rw [mul_comm]; exact htel
  -- `Q = 3^a - 1` divides `Wt`
  obtain ⟨Q, hQ⟩ : ∃ Q, P v r T = Q + 1 := ⟨P v r T - 1, by omega⟩
  have hQ3 : Q = p ^ a - 1 := by rw [hQ] at hPa; omega
  have hQpos : 0 < Q := by
    rw [hQ3]
    have h1 : 1 < p ^ a := by
      calc 1 = p ^ 0 := by rw [pow_zero]
        _ < p ^ a := Nat.pow_lt_pow_right hp.one_lt ha
    omega
  have hcop : Nat.Coprime Q T := by
    rw [hQ3, hk]
    exact coprime_prime_pow_sub_one hp ha
  have hQdvd : Q ∣ T * Wt v r T := by
    have hTeq : T * Wt v r T = Q * s r := by
      rw [hQ] at hmul
      nlinarith
    rw [hTeq]
    exact ⟨s r, rfl⟩
  have hQW : Q ∣ Wt v r T := hcop.dvd_of_dvd_mul_left hQdvd
  obtain ⟨c, hc⟩ := hQW
  -- hence `T ∣ s r`
  refine ⟨c, ?_⟩
  rw [hQ, hc] at hmul
  have hQs : Q * s r = Q * (T * c) := by nlinarith
  exact Nat.eq_of_mul_eq_mul_left hQpos hQs


/-- **Slope integrality for a prime-power period.** -/
theorem integrality_two (H : Hyp R T v s) (hR : 4 ≤ R) (hT : ∃ k, T = 2 ^ k) :
    ∀ r, T ∣ s r :=
  integrality_of_prime (R := R) (T := T) H hR Nat.prime_two hT

/-! ### The `2^k` structure: odd classes and the even-class walk

When `T = 2^k` every odd class is an addition, so the word is governed by the
even classes `2j` alone: with `A j = α (2j)`, the slope either increases by two
(addition at `2j`) or becomes `A j / m + 1` (division by `m`).  The walk stays
in `{2, 4, 6}`. -/

variable {R T k : ℕ} {v s : ℕ → ℕ}

/-- When `T = 2^k`, every odd class is an addition. -/
theorem odd_add (H : Hyp R T v s) {k : ℕ} (hT2 : T = 2 ^ k)
    (n : ℕ) (hn : ¬ 2 ∣ n) : (v n).gcd (n + 2) = 1 := by
  by_contra hne
  have hdvd : (v n).gcd (n + 2) ∣ T := div_dvd_T (R := R) (T := T) H n
  rw [hT2] at hdvd
  obtain ⟨c, -, hce⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, pow_zero] at hce
      exact absurd hce hne
    · exact h0
  have h2dvd : 2 ∣ (v n).gcd (n + 2) := by
    rw [hce]
    exact dvd_pow_self 2 (by omega)
  have h2n : 2 ∣ n + 2 := h2dvd.trans (Nat.gcd_dvd_right _ _)
  omega

/-- `T * α n = s n` for the integral slope `α n = s n / T`. -/
theorem alpha_mul (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (n : ℕ) :
    T * (s n / T) = s n := by
  have hdvd := integrality_two (R := R) (T := T) H hR ⟨k, hT2⟩ n
  rw [Nat.mul_comm, Nat.div_mul_cancel hdvd]

/-- The integral slopes are positive and at most six. -/
theorem alpha_pos (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (n : ℕ) :
    0 < s n / T := by
  have hm := alpha_mul (R := R) (T := T) H hR hT2 n
  have h1 : 0 < T * (s n / T) := by rw [hm]; exact H.pos n
  rcases Nat.eq_zero_or_pos (s n / T) with h0 | h0
  · rw [h0, mul_zero] at h1; exact absurd h1 (by omega)
  · exact h0

theorem alpha_le (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (n : ℕ) :
    s n / T ≤ 6 := by
  have hm := alpha_mul (R := R) (T := T) H hR hT2 n
  have hb := slope_bound (R := R) (T := T) hR H n
  have h1 : T * (s n / T) ≤ T * 6 := by rw [hm]; omega
  exact Nat.le_of_mul_le_mul_left h1 H.hT

/-- The slope recursion at an addition. -/
theorem alpha_add (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (n : ℕ)
    (h : (v n).gcd (n + 2) = 1) : s (n + 1) / T = s n / T + 1 := by
  have hs1 : s (n + 1) = s n + T := by
    have := H.sstep n; rw [if_pos h] at this; exact this
  apply Nat.eq_of_mul_eq_mul_left H.hT
  rw [alpha_mul (R := R) (T := T) H hR hT2 (n + 1), hs1, mul_add, mul_one,
    alpha_mul (R := R) (T := T) H hR hT2 n]

/-- The slope recursion at a division. -/
theorem alpha_div (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (n : ℕ)
    (h : (v n).gcd (n + 2) ≠ 1) :
    (s (n + 1) / T) * (v n).gcd (n + 2) = s n / T := by
  have hs1 : s (n + 1) * (v n).gcd (n + 2) = s n := by
    have := H.sstep n; rw [if_neg h] at this; exact this
  apply Nat.eq_of_mul_eq_mul_left H.hT
  rw [← mul_assoc, alpha_mul (R := R) (T := T) H hR hT2 (n + 1), hs1,
    alpha_mul (R := R) (T := T) H hR hT2 n]

/-- The even-class step is an addition: `A (j+1) = A j + 2`. -/
theorem A_step_add (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ)
    (h : (v (2 * j)).gcd (2 * j + 2) = 1) :
    s (2 * (j + 1)) / T = s (2 * j) / T + 2 := by
  have h1 := alpha_add (R := R) (T := T) H hR hT2 (2 * j) h
  have hodd : ¬ 2 ∣ 2 * j + 1 := by omega
  have h2 : (v (2 * j + 1)).gcd (2 * j + 1 + 2) = 1 := odd_add (R := R) (T := T) H hT2 _ hodd
  have h3 := alpha_add (R := R) (T := T) H hR hT2 (2 * j + 1) h2
  have hidx : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
  rw [hidx, h3, h1]

/-- The even-class step is a division by `m = gcd (v (2j)) (2j+2)`. -/
theorem A_step_div (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ)
    (h : (v (2 * j)).gcd (2 * j + 2) ≠ 1) :
    (s (2 * (j + 1)) / T) * (v (2 * j)).gcd (2 * j + 2) =
      s (2 * j) / T + (v (2 * j)).gcd (2 * j + 2) := by
  have h1 := alpha_div (R := R) (T := T) H hR hT2 (2 * j) h
  have hodd : ¬ 2 ∣ 2 * j + 1 := by omega
  have h2 : (v (2 * j + 1)).gcd (2 * j + 1 + 2) = 1 := odd_add (R := R) (T := T) H hT2 _ hodd
  have h3 := alpha_add (R := R) (T := T) H hR hT2 (2 * j + 1) h2
  have hidx : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
  rw [hidx, h3, add_mul, one_mul, h1]

/-- An odd `A j` forces the step at `2j` to be an addition. -/
theorem A_odd_add (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ)
    (hodd : ¬ 2 ∣ s (2 * j) / T) : (v (2 * j)).gcd (2 * j + 2) = 1 := by
  by_contra hne
  have hdiv := alpha_div (R := R) (T := T) H hR hT2 (2 * j) hne
  have hdvd : (v (2 * j)).gcd (2 * j + 2) ∣ T := div_dvd_T (R := R) (T := T) H (2 * j)
  rw [hT2] at hdvd
  obtain ⟨c, -, hce⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, pow_zero] at hce
      exact absurd hce hne
    · exact h0
  have h2dvd : 2 ∣ (v (2 * j)).gcd (2 * j + 2) := by
    rw [hce]; exact dvd_pow_self 2 (by omega)
  have h2Aj : 2 ∣ s (2 * j) / T := by
    rw [← hdiv]
    exact dvd_mul_of_dvd_right h2dvd _
  exact hodd h2Aj

/-- The odd-chain: an odd `A j` stays odd and increases by two. -/
theorem A_odd_chain (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ)
    (hodd : ¬ 2 ∣ s (2 * j) / T) :
    ∀ n, s (2 * (j + n)) / T = s (2 * j) / T + 2 * n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    -- `A (j+n)` is odd (it equals `A j + 2n`)
    have hoddn : ¬ 2 ∣ s (2 * (j + n)) / T := by
      rw [ih]; omega
    have hadd := A_odd_add (R := R) (T := T) H hR hT2 (j + n) hoddn
    have hstep := A_step_add (R := R) (T := T) H hR hT2 (j + n) hadd
    rw [show j + (n + 1) = (j + n) + 1 by omega]
    rw [hstep, ih]
    ring

/-- Every even-class slope is even: an odd one would grow past six. -/
theorem A_even (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ) :
    2 ∣ s (2 * j) / T := by
  by_contra hodd
  have hchain := A_odd_chain (R := R) (T := T) H hR hT2 j hodd 3
  have hle := alpha_le (R := R) (T := T) H hR hT2 (2 * (j + 3))
  have hpos := alpha_pos (R := R) (T := T) H hR hT2 (2 * j)
  have h3 : s (2 * (j + 3)) / T = s (2 * j) / T + 6 := by
    have h := hchain
    norm_num at h ⊢
    exact h
  linarith

/-- Every even-class slope is `2`, `4` or `6`. -/
theorem A_cases (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ) :
    s (2 * j) / T = 2 ∨ s (2 * j) / T = 4 ∨ s (2 * j) / T = 6 := by
  obtain ⟨c, hc⟩ := A_even (R := R) (T := T) H hR hT2 j
  have hpos := alpha_pos (R := R) (T := T) H hR hT2 (2 * j)
  have hle := alpha_le (R := R) (T := T) H hR hT2 (2 * j)
  have hc0 : 1 ≤ c := by omega
  have hc3 : c ≤ 3 := by omega
  interval_cases c
  · left; omega
  · right; left; omega
  · right; right; omega

/-- The divisor at an even class divides its slope. -/
theorem m_dvd_A (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ)
    (h : (v (2 * j)).gcd (2 * j + 2) ≠ 1) :
    (v (2 * j)).gcd (2 * j + 2) ∣ s (2 * j) / T := by
  have hdiv := alpha_div (R := R) (T := T) H hR hT2 (2 * j) h
  rw [← hdiv]
  exact dvd_mul_left _ _

/-- The divisor at an even class is a power of two. -/
theorem m_pow_two (H : Hyp R T v s) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ) :
    ∃ c, (v (2 * j)).gcd (2 * j + 2) = 2 ^ c := by
  have hdvd : (v (2 * j)).gcd (2 * j + 2) ∣ T := div_dvd_T (R := R) (T := T) H (2 * j)
  rw [hT2] at hdvd
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨c, hc⟩

/-- From slope `2` the walk goes to `4` (addition) or back to `2` (division by two). -/
theorem A_trans_two (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ)
    (hA : s (2 * j) / T = 2) :
    (s (2 * (j + 1)) / T = 4 ∧ (v (2 * j)).gcd (2 * j + 2) = 1) ∨
    (s (2 * (j + 1)) / T = 2 ∧ (v (2 * j)).gcd (2 * j + 2) = 2) := by
  by_cases h : (v (2 * j)).gcd (2 * j + 2) = 1
  · left
    refine ⟨?_, h⟩
    rw [A_step_add (R := R) (T := T) H hR hT2 j h, hA]
  · right
    have hm := m_dvd_A (R := R) (T := T) H hR hT2 j h
    rw [hA] at hm
    obtain ⟨c, hc⟩ := m_pow_two (R := R) (T := T) H hT2 j
    -- `2^c | 2` and `2^c >= 2` give `c = 1`
    have hc1 : c = 1 := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, pow_zero] at hc; exact absurd hc h
      · have h2 : 2 ^ c ≤ 2 := Nat.le_of_dvd (by norm_num) (hc ▸ hm)
        rcases Nat.lt_or_ge c 2 with hcl | hcl
        · omega
        · have : 4 ≤ 2 ^ c := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) hcl
          omega
    have hstep := A_step_div (R := R) (T := T) H hR hT2 j h
    rw [hA, hc, hc1] at hstep
    norm_num at hstep
    have hfin : s (2 * (j + 1)) / T = 2 := by omega
    exact ⟨hfin, by rw [hc, hc1]; norm_num⟩

/-- No two consecutive even classes are additions (that would give four in a row). -/
theorem no_two_adds (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ) :
    ¬ ((v (2 * j)).gcd (2 * j + 2) = 1 ∧ (v (2 * (j + 1))).gcd (2 * (j + 1) + 2) = 1) := by
  rintro ⟨h1, h2⟩
  have hv0 : 0 < v 0 := by rcases H.seed with h | h | h | h <;> omega
  have hg1 : (v (2 * j + 1)).gcd (2 * j + 1 + 2) = 1 :=
    odd_add (R := R) (T := T) H hT2 _ (by omega)
  have hg3 : (v (2 * (j + 1) + 1)).gcd (2 * (j + 1) + 1 + 2) = 1 :=
    odd_add (R := R) (T := T) H hT2 _ (by omega)
  have hnf := no_four_adds (R := R) (u := v 0) hR hv0 (2 * j)
  have hvseq := eq_sequence (R := R) (T := T) H
  apply hnf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hvseq]; exact h1
  · rw [hvseq]; exact hg1
  · rw [hvseq]; simpa [show 2 * (j + 1) = 2 * j + 2 by ring] using h2
  · rw [hvseq]; simpa [show 2 * (j + 1) + 1 = 2 * j + 3 by ring] using hg3

/-- From slope `4` the walk goes to `6` (addition) or to `2` (division by four). -/
theorem A_trans_four (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ)
    (hA : s (2 * j) / T = 4) :
    (s (2 * (j + 1)) / T = 6 ∧ (v (2 * j)).gcd (2 * j + 2) = 1) ∨
    (s (2 * (j + 1)) / T = 2 ∧ (v (2 * j)).gcd (2 * j + 2) = 4) := by
  by_cases h : (v (2 * j)).gcd (2 * j + 2) = 1
  · left
    refine ⟨?_, h⟩
    rw [A_step_add (R := R) (T := T) H hR hT2 j h, hA]
  · right
    have hm := m_dvd_A (R := R) (T := T) H hR hT2 j h
    rw [hA] at hm
    obtain ⟨c, hc⟩ := m_pow_two (R := R) (T := T) H hT2 j
    -- `2^c | 4`, `2^c >= 2` give `c ∈ {1,2}`
    have hc12 : c = 1 ∨ c = 2 := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, pow_zero] at hc; exact absurd hc h
      · have h2 : 2 ^ c ≤ 4 := by
          rw [hc] at hm
          exact Nat.le_of_dvd (by norm_num) hm
        have h3 : c ≤ 2 := by
          by_contra hlt
          push Not at hlt
          have : 8 ≤ 2 ^ c := by
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
          omega
        omega
    rcases hc12 with hc1 | hc2
    · -- `m = 2` would force slope `3`, impossible
      exfalso
      have hstep := A_step_div (R := R) (T := T) H hR hT2 j h
      rw [hA, hc, hc1] at hstep
      norm_num at hstep
      have hev := A_even (R := R) (T := T) H hR hT2 (j + 1)
      omega
    · have hstep := A_step_div (R := R) (T := T) H hR hT2 j h
      rw [hA, hc, hc2] at hstep
      norm_num at hstep
      have hfin : s (2 * (j + 1)) / T = 2 := by omega
      exact ⟨hfin, by rw [hc, hc2]; norm_num⟩

/-- From slope `6` the walk must divide by two and reach `4`. -/
theorem A_trans_six (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ)
    (hA : s (2 * j) / T = 6) :
    (s (2 * (j + 1)) / T = 4 ∧ (v (2 * j)).gcd (2 * j + 2) = 2) := by
  have hne : (v (2 * j)).gcd (2 * j + 2) ≠ 1 := by
    intro h
    have hstep := A_step_add (R := R) (T := T) H hR hT2 j h
    rw [hA] at hstep
    have := alpha_le (R := R) (T := T) H hR hT2 (2 * (j + 1))
    omega
  have hm := m_dvd_A (R := R) (T := T) H hR hT2 j hne
  rw [hA] at hm
  obtain ⟨c, hc⟩ := m_pow_two (R := R) (T := T) H hT2 j
  -- `2^c | 6` forces `c = 1`
  have hc1 : c = 1 := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, pow_zero] at hc; exact absurd hc hne
    · have h2 : 2 ^ c ≤ 6 := by
        rw [hc] at hm
        exact Nat.le_of_dvd (by norm_num) hm
      have h3 : c ≤ 2 := by
        by_contra hlt
        push Not at hlt
        have : 8 ≤ 2 ^ c := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
        omega
      -- `c = 2` would give `4 | 6`
      rcases Nat.lt_or_ge c 2 with hcl | hcl
      · omega
      · exfalso
        have hc2 : c = 2 := by omega
        rw [hc2] at hc
        rw [hc] at hm
        norm_num at hm
  have hstep := A_step_div (R := R) (T := T) H hR hT2 j hne
  rw [hA, hc, hc1] at hstep
  norm_num at hstep
  have hfin : s (2 * (j + 1)) / T = 4 := by omega
  exact ⟨hfin, by rw [hc, hc1]; norm_num⟩

/-- `α` is `T`-periodic. -/
theorem alpha_per (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (n : ℕ) :
    s (n + T) / T = s n / T := by
  have h1 : T * (s (n + T) / T) = T * (s n / T) := by
    rw [alpha_mul (R := R) (T := T) H hR hT2 (n + T),
      alpha_mul (R := R) (T := T) H hR hT2 n, H.per n]
  exact Nat.eq_of_mul_eq_mul_left H.hT h1

/-- The even-class slopes are `T/2`-periodic. -/
theorem A_per (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (hk : 1 ≤ k)
    (j : ℕ) : s (2 * (j + T / 2)) / T = s (2 * j) / T := by
  have h2T : 2 ∣ T := by rw [hT2]; exact dvd_pow_self 2 (by omega)
  have hTeq : 2 * (T / 2) = T := by rw [mul_comm]; exact Nat.div_mul_cancel h2T
  have hidx : 2 * (j + T / 2) = 2 * j + T := by rw [Nat.mul_add, hTeq]
  rw [hidx]
  exact alpha_per (R := R) (T := T) H hR hT2 (2 * j)

/-- From a `2`-class the walk stays in `{2,4}`: at each step it is at `2`, or at
`4` followed by `2` (a `4` entered by an addition must divide, and `4 -> 6` is an
addition, so it goes to `2`). -/
theorem from_two (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ)
    (hA : s (2 * j) / T = 2) :
    ∀ n, s (2 * (j + n)) / T = 2 ∨
      (s (2 * (j + n)) / T = 4 ∧ s (2 * (j + n + 1)) / T = 2) := by
  intro n
  induction n with
  | zero => left; simpa using hA
  | succ n ih =>
    have hidx : 2 * (j + (n + 1)) = 2 * (j + n + 1) := by ring
    have hidx2 : 2 * (j + (n + 1) + 1) = 2 * (j + n + 1 + 1) := by ring
    rw [hidx, hidx2]
    rcases ih with h2 | ⟨h4, h2'⟩
    · have htrans := A_trans_two (R := R) (T := T) H hR hT2 (j + n) h2
      rcases htrans with ⟨h4n, hadd⟩ | ⟨h2n, hdiv⟩
      · right
        refine ⟨?_, ?_⟩
        · simpa using h4n
        · have hno : (v (2 * (j + n + 1))).gcd (2 * (j + n + 1) + 2) ≠ 1 := by
            intro h1
            exact no_two_adds (R := R) (T := T) H hR hT2 (j + n) ⟨hadd, h1⟩
          have htrans4 := A_trans_four (R := R) (T := T) H hR hT2 (j + n + 1) h4n
          rcases htrans4 with ⟨h6, hadd2⟩ | ⟨h2n2, hdiv2⟩
          · exact absurd hadd2 hno
          · simpa using h2n2
      · left
        simpa using h2n
    · left
      simpa using h2'

/-- Case (Q): once a `6` occurs, the walk alternates `6, 4, 6, 4, ...` (for at
least two even classes per period). -/
theorem six_chain (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (hk2 : 2 ≤ k)
    (j0 : ℕ) (hA : s (2 * j0) / T = 6) :
    ∀ n, s (2 * (j0 + 2 * n)) / T = 6 ∧ s (2 * (j0 + 2 * n + 1)) / T = 4 := by
  intro n
  induction n with
  | zero => exact ⟨by simpa using hA, (A_trans_six (R := R) (T := T) H hR hT2 j0 hA).1⟩
  | succ n ih =>
    obtain ⟨h6, h4⟩ := ih
    have htrans := A_trans_four (R := R) (T := T) H hR hT2 (j0 + 2 * n + 1) h4
    rcases htrans with ⟨h6', hadd⟩ | ⟨h2, hdiv⟩
    · refine ⟨?_, ?_⟩
      · simpa [show 2 * (j0 + 2 * (n + 1)) = 2 * (j0 + 2 * n + 1 + 1) by ring] using h6'
      · have htrans6 := A_trans_six (R := R) (T := T) H hR hT2 (j0 + 2 * n + 2) h6'
        simpa [show 2 * (j0 + 2 * (n + 1) + 1) = 2 * (j0 + 2 * n + 2 + 1) by ring] using htrans6.1
    · exfalso
      -- from the `2`-class the walk stays in `{2,4}`, but `T/2`-periodicity forces `6`
      have hconf := from_two (R := R) (T := T) H hR hT2 (j0 + 2 * n + 2) h2 (T / 2 - 2)
      have hN2 : 2 ≤ T / 2 := by
        rw [hT2]
        have h22 : 2 ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk2
        omega
      have hidx : j0 + 2 * n + 2 + (T / 2 - 2) = j0 + 2 * n + T / 2 := by omega
      rw [hidx] at hconf
      have hper := A_per (R := R) (T := T) H hR hT2 (by omega : 1 ≤ k) (j0 + 2 * n)
      rw [show (j0 + 2 * n) + T / 2 = j0 + 2 * n + T / 2 by ring] at hper
      rw [hper, h6] at hconf
      omega

/-! ### Case (Q): the walk alternates `6,4`

Once a `6` occurs, every even-class slope is `4` or `6`, the walk alternates,
and the gcd word as well as the slope sequence is four-periodic. -/

/-- In case (Q), every even-class slope is `4` or `6`. -/
theorem A_four_six (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (hk2 : 2 ≤ k)
    (j0 : ℕ) (hA : s (2 * j0) / T = 6) :
    ∀ j, s (2 * j) / T = 4 ∨ s (2 * j) / T = 6 := by
  intro j
  have hne : s (2 * j) / T ≠ 2 := by
    intro h2
    obtain ⟨n, hn⟩ : ∃ n, j ≤ j0 + 2 * n := ⟨j, by omega⟩
    have hq := (six_chain (R := R) (T := T) H hR hT2 hk2 j0 hA n).1
    have hconf := from_two (R := R) (T := T) H hR hT2 j h2 (j0 + 2 * n - j)
    rw [show j + (j0 + 2 * n - j) = j0 + 2 * n by omega] at hconf
    rcases hconf with hc | ⟨hc, _⟩ <;> omega
  rcases A_cases (R := R) (T := T) H hR hT2 j with h | h | h
  · exact absurd h hne
  · exact Or.inl h
  · exact Or.inr h

/-- In case (Q), a `6`-class is followed by a `4`-class. -/
theorem A_next_six (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ)
    (h : s (2 * j) / T = 6) : s (2 * (j + 1)) / T = 4 ∧ (v (2 * j)).gcd (2 * j + 2) = 2 :=
  A_trans_six (R := R) (T := T) H hR hT2 j h

/-- In case (Q), a `4`-class is followed by a `6`-class (the alternative `2` is excluded). -/
theorem A_next_four (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (hk2 : 2 ≤ k)
    (j0 : ℕ) (hA : s (2 * j0) / T = 6) (j : ℕ) (h : s (2 * j) / T = 4) :
    s (2 * (j + 1)) / T = 6 ∧ (v (2 * j)).gcd (2 * j + 2) = 1 := by
  have h46 := A_four_six (R := R) (T := T) H hR hT2 hk2 j0 hA (j + 1)
  rcases A_trans_four (R := R) (T := T) H hR hT2 j h with ⟨h6, hadd⟩ | ⟨h2, hdiv⟩
  · exact ⟨h6, hadd⟩
  · exact absurd h46 (by rintro (h' | h') <;> omega)

/-- In case (Q), `A (j+2) = A j`. -/
theorem A_two (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (hk2 : 2 ≤ k)
    (j0 : ℕ) (hA : s (2 * j0) / T = 6) (j : ℕ) :
    s (2 * (j + 2)) / T = s (2 * j) / T := by
  have h46 := A_four_six (R := R) (T := T) H hR hT2 hk2 j0 hA
  rcases h46 j with h4 | h6
  · have h1 := (A_next_four (R := R) (T := T) H hR hT2 hk2 j0 hA j h4).1
    have h2 := (A_next_six (R := R) (T := T) H hR hT2 (j + 1) h1).1
    rw [show 2 * (j + 2) = 2 * (j + 1 + 1) by ring, h2, h4]
  · have h1 := (A_next_six (R := R) (T := T) H hR hT2 j h6).1
    have h2 := (A_next_four (R := R) (T := T) H hR hT2 hk2 j0 hA (j + 1) h1).1
    rw [show 2 * (j + 2) = 2 * (j + 1 + 1) by ring, h2, h6]

/-- In case (Q), the gcd word is four-periodic. -/
theorem g_four (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (hk2 : 2 ≤ k)
    (j0 : ℕ) (hA : s (2 * j0) / T = 6) :
    ∀ n, (v (n + 4)).gcd (n + 4 + 2) = (v n).gcd (n + 2) := by
  intro n
  have h46 := A_four_six (R := R) (T := T) H hR hT2 hk2 j0 hA
  rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hn : n = 2 * j := by omega
    subst hn
    have h2 := A_two (R := R) (T := T) H hR hT2 hk2 j0 hA j
    rcases h46 j with h4 | h6
    · have h1 := (A_next_four (R := R) (T := T) H hR hT2 hk2 j0 hA j h4).2
      have h2' : s (2 * (j + 2)) / T = 4 := by rw [h2]; exact h4
      have h3 := (A_next_four (R := R) (T := T) H hR hT2 hk2 j0 hA (j + 2) h2').2
      rw [h1, show 2 * j + 4 = 2 * (j + 2) by ring, h3]
    · have h1 := (A_next_six (R := R) (T := T) H hR hT2 j h6).2
      have h2' : s (2 * (j + 2)) / T = 6 := by rw [h2]; exact h6
      have h3 := (A_next_six (R := R) (T := T) H hR hT2 (j + 2) h2').2
      rw [h1, show 2 * j + 4 = 2 * (j + 2) by ring, h3]
  · have hn : n = 2 * j + 1 := by omega
    subst hn
    have h1 : (v (2 * j + 1)).gcd (2 * j + 1 + 2) = 1 :=
      odd_add (R := R) (T := T) H hT2 _ (by omega)
    have h3 : (v (2 * (j + 2) + 1)).gcd (2 * (j + 2) + 1 + 2) = 1 :=
      odd_add (R := R) (T := T) H hT2 _ (by omega)
    rw [h1, show 2 * j + 1 + 4 = 2 * (j + 2) + 1 by ring, h3]

/-! ### The excess and its four-periodicity in case (Q) -/

/-- The excess `e n = v n − α n (n+2)`. -/
noncomputable def xs (v s : ℕ → ℕ) (T n : ℕ) : ℤ :=
  (v n : ℤ) - ((s n / T : ℕ) : ℤ) * ((n : ℤ) + 2)

theorem xs_add (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (n : ℕ)
    (h : (v n).gcd (n + 2) = 1) :
    xs v s T (n + 1) = xs v s T n + (R : ℤ) - 1 - ((s n / T : ℕ) : ℤ) := by
  have hv1 : v (n + 1) = v n + (n + 2) + R := by
    rw [H.vstep n]; simp [h]
  have ha1 : s (n + 1) / T = s n / T + 1 := alpha_add (R := R) (T := T) H hR hT2 n h
  dsimp only [xs]
  rw [hv1, ha1]
  push_cast
  ring

theorem xs_div (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (n : ℕ)
    (h : (v n).gcd (n + 2) ≠ 1) :
    xs v s T (n + 1) * ((v n).gcd (n + 2) : ℤ) = xs v s T n - ((s n / T : ℕ) : ℤ) := by
  have hv1 : v (n + 1) * (v n).gcd (n + 2) = v n := by
    rw [H.vstep n, if_neg h]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left (v n) (n + 2))
  have ha1 : (s (n + 1) / T) * (v n).gcd (n + 2) = s n / T :=
    alpha_div (R := R) (T := T) H hR hT2 n h
  have hv1' : (v (n + 1) : ℤ) * ((v n).gcd (n + 2) : ℤ) = (v n : ℤ) := by
    exact_mod_cast hv1
  have ha1' : ((s (n + 1) / T : ℕ) : ℤ) * ((v n).gcd (n + 2) : ℤ) =
      ((s n / T : ℕ) : ℤ) := by
    exact_mod_cast ha1
  have hcast : ((n + 1 : ℕ) : ℤ) + 2 = (n : ℤ) + 3 := by push_cast; ring
  have hL : xs v s T (n + 1) * ((v n).gcd (n + 2) : ℤ) =
      (v (n + 1) : ℤ) * ((v n).gcd (n + 2) : ℤ) -
        (((s (n + 1) / T : ℕ) : ℤ) * ((v n).gcd (n + 2) : ℤ)) * ((n : ℤ) + 3) := by
    dsimp only [xs]
    rw [hcast]
    ring
  have hM : (v (n + 1) : ℤ) * ((v n).gcd (n + 2) : ℤ) -
        (((s (n + 1) / T : ℕ) : ℤ) * ((v n).gcd (n + 2) : ℤ)) * ((n : ℤ) + 3) =
      (v n : ℤ) - ((s n / T : ℕ) : ℤ) * ((n : ℤ) + 3) := by
    rw [hv1', ha1']
  have hR : ((v n : ℤ) - ((s n / T : ℕ) : ℤ) * ((n : ℤ) + 3)) =
      xs v s T n - ((s n / T : ℕ) : ℤ) := by
    dsimp only [xs]
    ring
  rw [hL, hM, hR]

theorem xs_per (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (n : ℕ) :
    xs v s T (n + T) = xs v s T n := by
  have hvT : v (n + T) = v n + s n := value_affine_periodic (R := R) (T := T) hR H n
  have hαT : s (n + T) / T = s n / T := alpha_per (R := R) (T := T) H hR hT2 n
  have h3 : (s n : ℤ) = (T : ℤ) * ((s n / T : ℕ) : ℤ) := by
    have h := alpha_mul (R := R) (T := T) H hR hT2 n
    exact_mod_cast h.symm
  have hcast : ((n + T : ℕ) : ℤ) = (n : ℤ) + (T : ℤ) := by push_cast; ring
  dsimp only [xs]
  rw [hvT, hαT, hcast]
  have hv2 : ((v n + s n : ℕ) : ℤ) = (v n : ℤ) + (s n : ℤ) := by push_cast; ring
  rw [hv2]
  linear_combination h3

/-- If the slope sequence is `+4`-periodic then so is `α` at every offset. -/
theorem alpha_four (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (hk2 : 2 ≤ k)
    (j0 : ℕ) (hA : s (2 * j0) / T = 6) (hbase : s (0 + 4) / T = s 0 / T) :
    ∀ n, s (n + 4) / T = s n / T := by
  intro n
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    have hgn := g_four (R := R) (T := T) H hR hT2 hk2 j0 hA n
    by_cases h1 : (v n).gcd (n + 2) = 1
    · have h1' : (v (n + 4)).gcd (n + 4 + 2) = 1 := by rw [hgn]; exact h1
      have h2 := alpha_add (R := R) (T := T) H hR hT2 n h1
      have h3 := alpha_add (R := R) (T := T) H hR hT2 (n + 4) h1'
      -- `α (n+5) = α (n+4) + 1 = α n + 1 = α (n+1)`
      rw [show n + 1 + 4 = n + 4 + 1 by ring, h3, ih, h2]
    · have h1' : (v (n + 4)).gcd (n + 4 + 2) ≠ 1 := by rw [hgn]; exact h1
      have h2 := alpha_div (R := R) (T := T) H hR hT2 n h1
      have h3 := alpha_div (R := R) (T := T) H hR hT2 (n + 4) h1'
      rw [hgn] at h3
      have hgpos : 0 < (v n).gcd (n + 2) := Nat.gcd_pos_of_pos_right _ (by omega)
      apply Nat.eq_of_mul_eq_mul_right hgpos
      rw [show n + 1 + 4 = (n + 4) + 1 by ring, h3, ih, h2]

/-- The four-step block map of the excess: in phase `(4,5,6,3)` it is
`e ↦ (e + 4R − 25)/2`, in phase `(6,3,4,5)` it is `e ↦ (e + 6R − 36)/2`. -/
theorem case_Q_impossible (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k)
    (hk2 : 2 ≤ k) (j0 : ℕ) (hA : s (2 * j0) / T = 6) : False := by
  have h46 := A_four_six (R := R) (T := T) H hR hT2 hk2 j0 hA
  have h4T : 4 ∣ T := by
    rw [hT2, show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact pow_dvd_pow 2 hk2
  have hT4 : 4 * (T / 4) = T := by rw [mul_comm]; exact Nat.div_mul_cancel h4T
  have hm1 : 1 ≤ T / 4 := by
    have h4 : 4 ≤ T := by
      rw [hT2]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
    omega
  -- `T/4` blocks of four classes
  rcases h46 0 with h40 | h60
  · -- phase `(4,5,6,3)`
    have hg0 : (v 0).gcd (0 + 2) = 1 := (A_next_four (R := R) (T := T) H hR hT2 hk2 j0 hA 0 h40).2
    have hα1 : s 1 / T = 5 := by
      have h := alpha_add (R := R) (T := T) H hR hT2 0 hg0
      rw [h40] at h; exact h
    have hodd1 : (v 1).gcd (1 + 2) = 1 := odd_add (R := R) (T := T) H hT2 1 (by omega)
    have hα2 : s 2 / T = 6 := by
      have h := alpha_add (R := R) (T := T) H hR hT2 1 hodd1
      rw [hα1] at h; exact h
    have hg2 : (v 2).gcd (2 + 2) = 2 := (A_next_six (R := R) (T := T) H hR hT2 1 hα2).2
    have hα3 : s 3 / T = 3 := by
      have h := alpha_div (R := R) (T := T) H hR hT2 2 (by rw [hg2]; omega)
      rw [hg2, hα2] at h
      change s (2 + 1) / T = 3
      omega
    have hodd3 : (v 3).gcd (3 + 2) = 1 := odd_add (R := R) (T := T) H hT2 3 (by omega)
    have hα4 : s 4 / T = 4 := by
      have h := alpha_add (R := R) (T := T) H hR hT2 3 hodd3
      rw [hα3] at h; exact h
    have hbase : s (0 + 4) / T = s 0 / T := by rw [hα4, h40]
    -- the slope and divisor data is four-periodic
    have hαs : ∀ m r, s (4 * m + r) / T = s r / T := by
      intro m r
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 4 * (m + 1) + r = (4 * m + r) + 4 by ring,
          alpha_four (R := R) (T := T) H hR hT2 hk2 j0 hA hbase (4 * m + r), ih]
    have hgs : ∀ m r, (v (4 * m + r)).gcd (4 * m + r + 2) = (v r).gcd (r + 2) := by
      intro m r
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 4 * (m + 1) + r = (4 * m + r) + 4 by ring,
          g_four (R := R) (T := T) H hR hT2 hk2 j0 hA (4 * m + r), ih]
    have hαs0 : ∀ m, s (4 * m) / T = 4 := fun m => by
      have := hαs m 0; simpa [h40] using this
    have hαs1 : ∀ m, s (4 * m + 1) / T = 5 := fun m => by
      have := hαs m 1; simpa [hα1] using this
    have hαs2 : ∀ m, s (4 * m + 2) / T = 6 := fun m => by
      have := hαs m 2; simpa [hα2] using this
    have hαs3 : ∀ m, s (4 * m + 3) / T = 3 := fun m => by
      have := hαs m 3; simpa [hα3] using this
    have hgs0 : ∀ m, (v (4 * m)).gcd (4 * m + 2) = 1 := fun m => by
      have := hgs m 0; simpa [hg0] using this
    have hgs1 : ∀ m, (v (4 * m + 1)).gcd (4 * m + 3) = 1 := fun m => by
      have := hgs m 1; simpa [hodd1] using this
    have hgs2 : ∀ m, (v (4 * m + 2)).gcd (4 * m + 4) = 2 := fun m => by
      have := hgs m 2; simpa [hg2] using this
    have hgs3 : ∀ m, (v (4 * m + 3)).gcd (4 * m + 5) = 1 := fun m => by
      have := hgs m 3; simpa [hodd3] using this
    -- the block map
    have hblock : ∀ n, xs v s T (4 * n + 4) * 2 = xs v s T (4 * n) + 4 * (R : ℤ) - 25 := by
      intro n
      have h1 : xs v s T (4 * n + 1) = xs v s T (4 * n) + (R : ℤ) - 5 := by
        have h := xs_add (R := R) (T := T) H hR hT2 (4 * n) (hgs0 n)
        rw [hαs0 n] at h
        rw [h]; ring
      have h2 : xs v s T (4 * n + 2) = xs v s T (4 * n + 1) + (R : ℤ) - 6 := by
        have h := xs_add (R := R) (T := T) H hR hT2 (4 * n + 1) (hgs1 n)
        rw [hαs1 n] at h
        rw [show 4 * n + 2 = 4 * n + 1 + 1 by ring] at h ⊢
        rw [h]; ring
      have h3 : xs v s T (4 * n + 3) * 2 = xs v s T (4 * n + 2) - 6 := by
        have h := xs_div (R := R) (T := T) H hR hT2 (4 * n + 2) (by rw [hgs2 n]; omega)
        rw [hgs2 n, hαs2 n] at h
        rw [show 4 * n + 3 = 4 * n + 2 + 1 by ring] at h ⊢
        push_cast at h ⊢
        exact h
      have h4 : xs v s T (4 * n + 4) = xs v s T (4 * n + 3) + (R : ℤ) - 4 := by
        have h := xs_add (R := R) (T := T) H hR hT2 (4 * n + 3) (hgs3 n)
        rw [hαs3 n] at h
        rw [show 4 * n + 4 = 4 * n + 3 + 1 by ring] at h ⊢
        rw [h]; ring
      linarith [h1, h2, h3, h4]
    -- iterate
    have hiter : ∀ m, (xs v s T (4 * m) - (4 * (R : ℤ) - 25)) * 2 ^ m =
        (xs v s T 0 - (4 * (R : ℤ) - 25)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hb := hblock m
        have hb' : xs v s T (4 * (m + 1)) * 2 = xs v s T (4 * m) + 4 * (R : ℤ) - 25 := by
          rw [show 4 * (m + 1) = 4 * m + 4 by ring]; exact hb
        have hstep : (xs v s T (4 * (m + 1)) - (4 * (R : ℤ) - 25)) * 2 =
            (xs v s T (4 * m) - (4 * (R : ℤ) - 25)) := by linarith [hb']
        calc (xs v s T (4 * (m + 1)) - (4 * (R : ℤ) - 25)) * 2 ^ (m + 1)
            = ((xs v s T (4 * (m + 1)) - (4 * (R : ℤ) - 25)) * 2) * 2 ^ m := by
              rw [pow_succ]; ring
          _ = (xs v s T (4 * m) - (4 * (R : ℤ) - 25)) * 2 ^ m := by rw [hstep]
          _ = (xs v s T 0 - (4 * (R : ℤ) - 25)) := ih
    -- `e 0 = 4R − 25`
    have hxs0 : xs v s T 0 = 4 * (R : ℤ) - 25 := by
      have hper : xs v s T (4 * (T / 4)) = xs v s T 0 := by
        rw [hT4]
        simpa using xs_per (R := R) (T := T) H hR hT2 0
      have h := hiter (T / 4)
      rw [hper] at h
      have hp2 : (2 : ℤ) ^ (T / 4) ≠ 1 := by
        have h2 : 2 ≤ (2 : ℤ) ^ (T / 4) := by
          calc (2 : ℤ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (T / 4) := pow_le_pow_right₀ (by norm_num) hm1
        omega
      have hz : (xs v s T 0 - (4 * (R : ℤ) - 25)) * ((2 : ℤ) ^ (T / 4) - 1) = 0 := by
        nlinarith [h]
      rcases mul_eq_zero.mp hz with h' | h'
      · linarith
      · exact absurd (by linarith : (2 : ℤ) ^ (T / 4) = 1) hp2
    -- the seed
    have hv0 : (v 0 : ℤ) = 4 * (R : ℤ) - 17 := by
      have : (v 0 : ℤ) = xs v s T 0 + ((s 0 / T : ℕ) : ℤ) * 2 := by
        dsimp only [xs]; ring
      rw [this, hxs0, h40]
      ring
    have hv0n : v 0 = 4 * R - 17 := by
      have h1 : ((4 * R - 17 : ℕ) : ℤ) = 4 * (R : ℤ) - 17 := by
        have hR4 : 4 ≤ R := hR
        push_cast [show 17 ≤ 4 * R by omega]; ring
      have : ((v 0 : ℕ) : ℤ) = ((4 * R - 17 : ℕ) : ℤ) := by rw [hv0, h1]
      exact_mod_cast this
    have hseed := H.seed
    rw [hv0n] at hseed
    omega
  · -- phase `(6,3,4,5)`
    have hα1 : s 1 / T = 3 := by
      have hg0 : (v 0).gcd (0 + 2) = 2 := (A_next_six (R := R) (T := T) H hR hT2 0 h60).2
      have h := alpha_div (R := R) (T := T) H hR hT2 0 (by rw [hg0]; omega)
      rw [hg0, h60] at h
      change s (0 + 1) / T = 3
      omega
    have hodd1 : (v 1).gcd (1 + 2) = 1 := odd_add (R := R) (T := T) H hT2 1 (by omega)
    have hα2 : s 2 / T = 4 := by
      have h := alpha_add (R := R) (T := T) H hR hT2 1 hodd1
      rw [hα1] at h; exact h
    have hg1 : (v 1).gcd (1 + 2) = 1 := hodd1
    -- the `4`-class at `2` is an addition
    have hg2 : (v 2).gcd (2 + 2) = 1 := (A_next_four (R := R) (T := T) H hR hT2 hk2 j0 hA 1 hα2).2
    have hα3 : s 3 / T = 5 := by
      have h := alpha_add (R := R) (T := T) H hR hT2 2 hg2
      rw [hα2] at h; exact h
    have hodd3 : (v 3).gcd (3 + 2) = 1 := odd_add (R := R) (T := T) H hT2 3 (by omega)
    have hα4 : s 4 / T = 6 := by
      have h := alpha_add (R := R) (T := T) H hR hT2 3 hodd3
      rw [hα3] at h; exact h
    have hbase : s (0 + 4) / T = s 0 / T := by rw [hα4, h60]
    have hαs : ∀ m r, s (4 * m + r) / T = s r / T := by
      intro m r
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 4 * (m + 1) + r = (4 * m + r) + 4 by ring,
          alpha_four (R := R) (T := T) H hR hT2 hk2 j0 hA hbase (4 * m + r), ih]
    have hgs : ∀ m r, (v (4 * m + r)).gcd (4 * m + r + 2) = (v r).gcd (r + 2) := by
      intro m r
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 4 * (m + 1) + r = (4 * m + r) + 4 by ring,
          g_four (R := R) (T := T) H hR hT2 hk2 j0 hA (4 * m + r), ih]
    have hαs0 : ∀ m, s (4 * m) / T = 6 := fun m => by
      have := hαs m 0; simpa [h60] using this
    have hαs1 : ∀ m, s (4 * m + 1) / T = 3 := fun m => by
      have := hαs m 1; simpa [hα1] using this
    have hαs2 : ∀ m, s (4 * m + 2) / T = 4 := fun m => by
      have := hαs m 2; simpa [hα2] using this
    have hαs3 : ∀ m, s (4 * m + 3) / T = 5 := fun m => by
      have := hαs m 3; simpa [hα3] using this
    have hgs0 : ∀ m, (v (4 * m)).gcd (4 * m + 2) = 2 := fun m => by
      have := hgs m 0
      rw [show (v 0).gcd (0 + 2) = 2 from (A_next_six (R := R) (T := T) H hR hT2 0 h60).2] at this
      simpa using this
    have hgs1 : ∀ m, (v (4 * m + 1)).gcd (4 * m + 3) = 1 := fun m => by
      have := hgs m 1; simpa [hodd1] using this
    have hgs2 : ∀ m, (v (4 * m + 2)).gcd (4 * m + 4) = 1 := fun m => by
      have := hgs m 2; simpa [hg2] using this
    have hgs3 : ∀ m, (v (4 * m + 3)).gcd (4 * m + 5) = 1 := fun m => by
      have := hgs m 3; simpa [hodd3] using this
    have hblock : ∀ n, xs v s T (4 * n + 4) * 2 = xs v s T (4 * n) + 6 * (R : ℤ) - 36 := by
      intro n
      have h1 : xs v s T (4 * n + 1) * 2 = xs v s T (4 * n) - 6 := by
        have h := xs_div (R := R) (T := T) H hR hT2 (4 * n) (by rw [hgs0 n]; omega)
        rw [hgs0 n, hαs0 n] at h
        push_cast at h ⊢
        exact h
      have h2 : xs v s T (4 * n + 2) = xs v s T (4 * n + 1) + (R : ℤ) - 4 := by
        have h := xs_add (R := R) (T := T) H hR hT2 (4 * n + 1) (hgs1 n)
        rw [hαs1 n] at h
        rw [show 4 * n + 2 = 4 * n + 1 + 1 by ring] at h ⊢
        rw [h]; ring
      have h3 : xs v s T (4 * n + 3) = xs v s T (4 * n + 2) + (R : ℤ) - 5 := by
        have h := xs_add (R := R) (T := T) H hR hT2 (4 * n + 2) (hgs2 n)
        rw [hαs2 n] at h
        rw [show 4 * n + 3 = 4 * n + 2 + 1 by ring] at h ⊢
        rw [h]; ring
      have h4 : xs v s T (4 * n + 4) = xs v s T (4 * n + 3) + (R : ℤ) - 6 := by
        have h := xs_add (R := R) (T := T) H hR hT2 (4 * n + 3) (hgs3 n)
        rw [hαs3 n] at h
        rw [show 4 * n + 4 = 4 * n + 3 + 1 by ring] at h ⊢
        rw [h]; ring
      linarith [h1, h2, h3, h4]
    have hiter : ∀ m, (xs v s T (4 * m) - (6 * (R : ℤ) - 36)) * 2 ^ m =
        (xs v s T 0 - (6 * (R : ℤ) - 36)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hb := hblock m
        have hb' : xs v s T (4 * (m + 1)) * 2 = xs v s T (4 * m) + 6 * (R : ℤ) - 36 := by
          rw [show 4 * (m + 1) = 4 * m + 4 by ring]; exact hb
        have hstep : (xs v s T (4 * (m + 1)) - (6 * (R : ℤ) - 36)) * 2 =
            (xs v s T (4 * m) - (6 * (R : ℤ) - 36)) := by linarith [hb']
        calc (xs v s T (4 * (m + 1)) - (6 * (R : ℤ) - 36)) * 2 ^ (m + 1)
            = ((xs v s T (4 * (m + 1)) - (6 * (R : ℤ) - 36)) * 2) * 2 ^ m := by
              rw [pow_succ]; ring
          _ = (xs v s T (4 * m) - (6 * (R : ℤ) - 36)) * 2 ^ m := by rw [hstep]
          _ = (xs v s T 0 - (6 * (R : ℤ) - 36)) := ih
    have hxs0 : xs v s T 0 = 6 * (R : ℤ) - 36 := by
      have hper : xs v s T (4 * (T / 4)) = xs v s T 0 := by
        rw [hT4]
        simpa using xs_per (R := R) (T := T) H hR hT2 0
      have h := hiter (T / 4)
      rw [hper] at h
      have hp2 : (2 : ℤ) ^ (T / 4) ≠ 1 := by
        have h2 : 2 ≤ (2 : ℤ) ^ (T / 4) := by
          calc (2 : ℤ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (T / 4) := pow_le_pow_right₀ (by norm_num) hm1
        omega
      have hz : (xs v s T 0 - (6 * (R : ℤ) - 36)) * ((2 : ℤ) ^ (T / 4) - 1) = 0 := by
        nlinarith [h]
      rcases mul_eq_zero.mp hz with h' | h'
      · linarith
      · exact absurd (by linarith : (2 : ℤ) ^ (T / 4) = 1) hp2
    -- the seed forces `R = 6`
    have hv0 : (v 0 : ℤ) = 6 * (R : ℤ) - 24 := by
      have : (v 0 : ℤ) = xs v s T 0 + ((s 0 / T : ℕ) : ℤ) * 2 := by
        dsimp only [xs]; ring
      rw [this, hxs0, h60]
      ring
    have hv0n : v 0 = 6 * R - 24 := by
      have h1 : ((6 * R - 24 : ℕ) : ℤ) = 6 * (R : ℤ) - 24 := by
        push_cast [show 24 ≤ 6 * R by omega]; ring
      have : ((v 0 : ℕ) : ℤ) = ((6 * R - 24 : ℕ) : ℤ) := by rw [hv0, h1]
      exact_mod_cast this
    have hR6 : R = 6 := by
      have hseed := H.seed
      rw [hv0n] at hseed
      omega
    -- and then the gcd at the odd class `1` is `3`
    have hxs1 : xs v s T 1 = -3 := by
      have h := xs_div (R := R) (T := T) H hR hT2 0 (by
        rw [show (v 0).gcd (0 + 2) = 2 from (A_next_six (R := R) (T := T) H hR hT2 0 h60).2]
        omega)
      rw [show (v 0).gcd (0 + 2) = 2 from (A_next_six (R := R) (T := T) H hR hT2 0 h60).2,
        h60, hxs0, hR6] at h
      norm_num at h ⊢
      linarith
    have hv1 : v 1 = 6 := by
      have h1 : (v 1 : ℤ) = xs v s T 1 + ((s 1 / T : ℕ) : ℤ) * 3 := by
        dsimp only [xs]; ring
      have h2 : (v 1 : ℤ) = 6 := by rw [h1, hxs1, hα1]; norm_num
      exact_mod_cast h2
    have hg1' : (v 1).gcd (1 + 2) = 3 := by
      rw [hv1]; norm_num
    rw [hg1'] at hodd1
    norm_num at hodd1

/-! ### The `R`-free excess

`xr n = e n − R α n` is `T`-periodic and satisfies the `R`-free recursions
`xr (n+1) = xr n − 1 − α n` at an addition and `xr (n+1) g = xr n − α n` at a
division. -/

/-- The `R`-free excess. -/
noncomputable def xr (v s : ℕ → ℕ) (T R n : ℕ) : ℤ :=
  xs v s T n - (R : ℤ) * ((s n / T : ℕ) : ℤ)

theorem xr_add (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (n : ℕ)
    (h : (v n).gcd (n + 2) = 1) :
    xr v s T R (n + 1) = xr v s T R n - 1 - ((s n / T : ℕ) : ℤ) := by
  have hxs := xs_add (R := R) (T := T) H hR hT2 n h
  have ha := alpha_add (R := R) (T := T) H hR hT2 n h
  dsimp only [xr]
  rw [hxs, ha]
  push_cast
  ring

theorem xr_div (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (n : ℕ)
    (h : (v n).gcd (n + 2) ≠ 1) :
    xr v s T R (n + 1) * ((v n).gcd (n + 2) : ℤ) = xr v s T R n - ((s n / T : ℕ) : ℤ) := by
  have hxs := xs_div (R := R) (T := T) H hR hT2 n h
  have ha := alpha_div (R := R) (T := T) H hR hT2 n h
  have ha' : ((s (n + 1) / T : ℕ) : ℤ) * ((v n).gcd (n + 2) : ℤ) = ((s n / T : ℕ) : ℤ) := by
    exact_mod_cast ha
  dsimp only [xr]
  linear_combination hxs - (R : ℤ) * ha'

theorem xr_per (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (n : ℕ) :
    xr v s T R (n + T) = xr v s T R n := by
  have hxs := xs_per (R := R) (T := T) H hR hT2 n
  have ha := alpha_per (R := R) (T := T) H hR hT2 n
  dsimp only [xr]
  rw [hxs, ha]

/-! ### Case (P): the even-class recursions

When no `6` occurs the even classes carry `A j ∈ {2,4}`, a `4`-class is a
division by `4`, and a `2`-class is either a division by `2` (unit `U₂`) or an
addition (unit `U₄`).  The `R`-free excess `xr` at the even classes then
satisfies `2 xr (j+1) = xr j − 6` (`U₂`), `xr (j+1) = xr j − 7` (first half of
`U₄`) and `4 xr (j+1) = xr j − 12` (`4`-class). -/

theorem A_two_four (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k)
    (hP : ∀ j, s (2 * j) / T ≠ 6) (j : ℕ) :
    s (2 * j) / T = 2 ∨ s (2 * j) / T = 4 := by
  rcases A_cases (R := R) (T := T) H hR hT2 j with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h (hP j)

theorem four_div (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k)
    (hP : ∀ j, s (2 * j) / T ≠ 6) (j : ℕ) (h4 : s (2 * j) / T = 4) :
    (v (2 * j)).gcd (2 * j + 2) = 4 := by
  rcases A_trans_four (R := R) (T := T) H hR hT2 j h4 with ⟨h6, _⟩ | ⟨h2, hdiv⟩
  · exact absurd h6 (hP (j + 1))
  · exact hdiv

/-- A `2`-class with a division by `2` (unit `U₂`). -/
theorem xr_two (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ)
    (h2 : s (2 * j) / T = 2) (hg : (v (2 * j)).gcd (2 * j + 2) = 2) :
    2 * xr v s T R (2 * (j + 1)) = xr v s T R (2 * j) - 6 := by
  have hne : (v (2 * j)).gcd (2 * j + 2) ≠ 1 := by rw [hg]; omega
  -- class `2j`: division by `2`
  have h1 := xr_div (R := R) (T := T) H hR hT2 (2 * j) hne
  rw [hg, h2] at h1
  push_cast at h1
  -- class `2j+1`: an addition with slope `1`
  have hodd : ¬ 2 ∣ 2 * j + 1 := by omega
  have hadd : (v (2 * j + 1)).gcd (2 * j + 1 + 2) = 1 := odd_add (R := R) (T := T) H hT2 _ hodd
  have h2' := xr_add (R := R) (T := T) H hR hT2 (2 * j + 1) hadd
  have hα : s (2 * j + 1) / T = 1 := by
    have h := alpha_div (R := R) (T := T) H hR hT2 (2 * j) hne
    rw [hg, h2] at h
    omega
  rw [hα] at h2'
  have h2'' : 2 * xr v s T R (2 * j + 1 + 1) = 2 * xr v s T R (2 * j + 1) - 4 := by
    push_cast at h2' ⊢
    linarith [h2']
  have hidx : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
  rw [hidx]
  linarith [h1, h2'']

/-- A `4`-class (second half of unit `U₄`). -/
theorem xr_mid (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ)
    (h4 : s (2 * j) / T = 4) (hg : (v (2 * j)).gcd (2 * j + 2) = 4) :
    4 * xr v s T R (2 * (j + 1)) = xr v s T R (2 * j) - 12 := by
  have hne : (v (2 * j)).gcd (2 * j + 2) ≠ 1 := by rw [hg]; omega
  have h1 := xr_div (R := R) (T := T) H hR hT2 (2 * j) hne
  rw [hg, h4] at h1
  push_cast at h1
  have hodd : ¬ 2 ∣ 2 * j + 1 := by omega
  have hadd : (v (2 * j + 1)).gcd (2 * j + 1 + 2) = 1 := odd_add (R := R) (T := T) H hT2 _ hodd
  have h2' := xr_add (R := R) (T := T) H hR hT2 (2 * j + 1) hadd
  have hα : s (2 * j + 1) / T = 1 := by
    have h := alpha_div (R := R) (T := T) H hR hT2 (2 * j) hne
    rw [hg, h4] at h
    omega
  rw [hα] at h2'
  have h2'' : 4 * xr v s T R (2 * j + 1 + 1) = 4 * xr v s T R (2 * j + 1) - 8 := by
    push_cast at h2' ⊢
    linarith [h2']
  have hidx : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
  rw [hidx]
  linarith [h1, h2'']

/-- A `2`-class with an addition (unit `U₄`), first half. -/
theorem xr_four_start (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k)
    (hP : ∀ j, s (2 * j) / T ≠ 6) (j : ℕ)
    (h2 : s (2 * j) / T = 2) (hg : (v (2 * j)).gcd (2 * j + 2) = 1) (h4 : s (2 * (j + 1)) / T = 4) :
    4 * xr v s T R (2 * (j + 2)) = xr v s T R (2 * j) - 19 := by
  -- class `2j`: an addition with slope `2`
  have h1 := xr_add (R := R) (T := T) H hR hT2 (2 * j) hg
  rw [h2] at h1
  push_cast at h1
  -- class `2j+1`: an addition with slope `3`
  have hodd : ¬ 2 ∣ 2 * j + 1 := by omega
  have hadd : (v (2 * j + 1)).gcd (2 * j + 1 + 2) = 1 := odd_add (R := R) (T := T) H hT2 _ hodd
  have h2' := xr_add (R := R) (T := T) H hR hT2 (2 * j + 1) hadd
  have hα1 : s (2 * j + 1) / T = 3 := by
    have h := alpha_add (R := R) (T := T) H hR hT2 (2 * j) hg
    rw [h2] at h
    exact h
  rw [hα1] at h2'
  push_cast at h2'
  have h2'' : xr v s T R (2 * (j + 1)) = xr v s T R (2 * j) - 7 := by
    have h := h2'
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    linarith [h1, h]
  -- class `2j+2`: division by `4`
  have hg4 : (v (2 * (j + 1))).gcd (2 * (j + 1) + 2) = 4 :=
    four_div (R := R) (T := T) H hR hT2 hP (j + 1) h4
  have hne : (v (2 * (j + 1))).gcd (2 * (j + 1) + 2) ≠ 1 := by rw [hg4]; omega
  have h3 := xr_div (R := R) (T := T) H hR hT2 (2 * (j + 1)) hne
  rw [hg4, h4] at h3
  push_cast at h3
  -- class `2j+3`: an addition with slope `1`
  have hodd' : ¬ 2 ∣ 2 * (j + 1) + 1 := by omega
  have hadd' : (v (2 * (j + 1) + 1)).gcd (2 * (j + 1) + 1 + 2) = 1 :=
    odd_add (R := R) (T := T) H hT2 _ hodd'
  have h4' := xr_add (R := R) (T := T) H hR hT2 (2 * (j + 1) + 1) hadd'
  have hα3 : s (2 * (j + 1) + 1) / T = 1 := by
    have h := alpha_div (R := R) (T := T) H hR hT2 (2 * (j + 1)) hne
    rw [hg4, h4] at h
    omega
  rw [hα3] at h4'
  push_cast at h4'
  have h4'' : 4 * xr v s T R (2 * (j + 1) + 1 + 1) = 4 * xr v s T R (2 * (j + 1) + 1) - 8 := by
    linarith [h4']
  have hidx : 2 * (j + 2) = 2 * (j + 1) + 1 + 1 := by ring
  rw [hidx]
  linarith [h2'', h3, h4'']

/-! ### The composition of affine recursions

The generic product-sum formula for iterating `x (j+1) * m j = x j + b j`, and
its two instances in case (P): the `R`-free excess and the slope. -/

theorem comp_affine {m : ℕ → ℕ} {b : ℕ → ℤ} {x : ℕ → ℤ} {N : ℕ}
    (hstep : ∀ j < N, x (j + 1) * (m j : ℤ) = x j + b j) :
    x N * (∏ j ∈ Finset.range N, (m j : ℤ)) =
      x 0 + ∑ j ∈ Finset.range N, b j * (∏ i ∈ Finset.range j, (m i : ℤ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := ih (fun j hj => hstep j (by omega))
    have h2 := hstep N (by omega)
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    calc x (N + 1) * ((∏ j ∈ Finset.range N, (m j : ℤ)) * (m N : ℤ))
        = (x (N + 1) * (m N : ℤ)) * (∏ j ∈ Finset.range N, (m j : ℤ)) := by ring
      _ = (x N + b N) * (∏ j ∈ Finset.range N, (m j : ℤ)) := by rw [h2]
      _ = x N * (∏ j ∈ Finset.range N, (m j : ℤ)) + b N * (∏ j ∈ Finset.range N, (m j : ℤ)) := by ring
      _ = (x 0 + ∑ j ∈ Finset.range N, b j * (∏ i ∈ Finset.range j, (m i : ℤ))) +
            b N * (∏ j ∈ Finset.range N, (m j : ℤ)) := by rw [h1]
      _ = x 0 + (∑ j ∈ Finset.range N, b j * (∏ i ∈ Finset.range j, (m i : ℤ)) +
            b N * (∏ j ∈ Finset.range N, (m j : ℤ))) := by ring

/-! ### Case (P): the even-class maps and their composition -/

/-- One-step version at a `U₄` start: `xr (j+1) = xr j − 7` on the even classes. -/
theorem xr_four_first (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (j : ℕ)
    (h2 : s (2 * j) / T = 2) (hg : (v (2 * j)).gcd (2 * j + 2) = 1) :
    xr v s T R (2 * (j + 1)) = xr v s T R (2 * j) - 7 := by
  have h1 := xr_add (R := R) (T := T) H hR hT2 (2 * j) hg
  rw [h2] at h1
  push_cast at h1
  have hodd : ¬ 2 ∣ 2 * j + 1 := by omega
  have hadd : (v (2 * j + 1)).gcd (2 * j + 1 + 2) = 1 := odd_add (R := R) (T := T) H hT2 _ hodd
  have h2' := xr_add (R := R) (T := T) H hR hT2 (2 * j + 1) hadd
  have hα1 : s (2 * j + 1) / T = 3 := by
    have h := alpha_add (R := R) (T := T) H hR hT2 (2 * j) hg
    rw [h2] at h
    exact h
  rw [hα1] at h2'
  push_cast at h2'
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
  linarith [h1, h2']

/-- The all-`U₂` sub-case of case (P): if every even-class slope is `2` then the
word is `(D₂ A)^{T/2}`, the excess fixed point gives `a(0) = 2R − 2`, and the
seeds force `R ∈ {2,4}`; `R = 4` makes the gcd at the odd class `1` equal to `3`. -/
theorem case_P_all_two (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k)
    (hk1 : 1 ≤ k) (h2all : ∀ j, s (2 * j) / T = 2) : False := by
  -- `T = 2N`, and every even class divides by `2`
  have h2T : 2 ∣ T := by rw [hT2]; exact dvd_pow_self 2 (by omega)
  let N := T / 2
  have hTN : 2 * N = T := by rw [mul_comm]; exact Nat.div_mul_cancel h2T
  have hNpos : 0 < N := by have := hTN; have := H.hT; omega
  -- the even-class step divides by two
  have hdiv : ∀ j, (v (2 * j)).gcd (2 * j + 2) = 2 := by
    intro j
    rcases A_trans_two (R := R) (T := T) H hR hT2 j (h2all j) with ⟨h4, hg⟩ | ⟨h2', hg⟩
    · exact absurd h4 (by rw [h2all (j + 1)]; omega)
    · exact hg
  -- the odd classes are additions with slope `1`
  have hodd : ∀ j, (v (2 * j + 1)).gcd (2 * j + 1 + 2) = 1 := by
    intro j
    exact odd_add (R := R) (T := T) H hT2 _ (by omega)
  have hαodd : ∀ j, s (2 * j + 1) / T = 1 := by
    intro j
    have h := alpha_div (R := R) (T := T) H hR hT2 (2 * j) (by rw [hdiv j]; omega)
    rw [hdiv j, h2all j] at h
    omega
  -- the two-class block map of the excess
  have hblock : ∀ j, (xs v s T (2 * (j + 1)) - (2 * (R : ℤ) - 6)) * 2 =
      (xs v s T (2 * j) - (2 * (R : ℤ) - 6)) := by
    intro j
    have h1 := xs_div (R := R) (T := T) H hR hT2 (2 * j) (by rw [hdiv j]; omega)
    rw [hdiv j, h2all j] at h1
    push_cast at h1
    have h2 := xs_add (R := R) (T := T) H hR hT2 (2 * j + 1) (hodd j)
    rw [hαodd j] at h2
    push_cast at h2
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    linarith [h1, h2]
  -- iterate over the period
  have hiter : ∀ m, (xs v s T (2 * m) - (2 * (R : ℤ) - 6)) * 2 ^ m =
      (xs v s T 0 - (2 * (R : ℤ) - 6)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hb := hblock m
      have hstep : (xs v s T (2 * (m + 1)) - (2 * (R : ℤ) - 6)) * 2 =
          (xs v s T (2 * m) - (2 * (R : ℤ) - 6)) := hb
      calc (xs v s T (2 * (m + 1)) - (2 * (R : ℤ) - 6)) * 2 ^ (m + 1)
          = ((xs v s T (2 * (m + 1)) - (2 * (R : ℤ) - 6)) * 2) * 2 ^ m := by
            rw [pow_succ]; ring
        _ = (xs v s T (2 * m) - (2 * (R : ℤ) - 6)) * 2 ^ m := by rw [hstep]
        _ = (xs v s T 0 - (2 * (R : ℤ) - 6)) := ih
  -- `e 0 = 2R − 6`
  have hxs0 : xs v s T 0 = 2 * (R : ℤ) - 6 := by
    have hper : xs v s T (2 * N) = xs v s T 0 := by
      rw [hTN]; simpa using xs_per (R := R) (T := T) H hR hT2 0
    have h := hiter N
    rw [hper] at h
    have hp2 : (2 : ℤ) ^ N ≠ 1 := by
      have h2 : 2 ≤ (2 : ℤ) ^ N := by
        calc (2 : ℤ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hNpos
      omega
    have hz : (xs v s T 0 - (2 * (R : ℤ) - 6)) * ((2 : ℤ) ^ N - 1) = 0 := by
      nlinarith [h]
    rcases mul_eq_zero.mp hz with h' | h'
    · linarith
    · exact absurd (by linarith : (2 : ℤ) ^ N = 1) hp2
  -- the seed
  have hv0 : v 0 = 2 * R - 2 := by
    have h1 : ((v 0 : ℕ) : ℤ) = 2 * (R : ℤ) - 2 := by
      have h : (v 0 : ℤ) = xs v s T 0 + ((s 0 / T : ℕ) : ℤ) * 2 := by
        dsimp only [xs]; ring
      rw [h, hxs0, h2all 0]
      ring
    have h2 : ((2 * R - 2 : ℕ) : ℤ) = 2 * (R : ℤ) - 2 := by
      push_cast [show 2 ≤ 2 * R by omega]; ring
    have : ((v 0 : ℕ) : ℤ) = ((2 * R - 2 : ℕ) : ℤ) := by rw [h1, h2]
    exact_mod_cast this
  have hseed := H.seed
  rw [hv0] at hseed
  have hR4 : R = 4 := by omega
  -- `R = 4` kills the word at the odd class `1`
  have he1 : xs v s T 1 = 0 := by
    have h1 := xs_div (R := R) (T := T) H hR hT2 0 (by rw [hdiv 0]; omega)
    rw [hdiv 0, h2all 0, hxs0, hR4] at h1
    push_cast at h1
    omega
  have hv1 : v 1 = 3 := by
    have h1 : (v 1 : ℤ) = xs v s T 1 + ((s 1 / T : ℕ) : ℤ) * 3 := by
      dsimp only [xs]; ring
    have h2 : (v 1 : ℤ) = 3 := by rw [h1, he1, hαodd 0]; norm_num
    exact_mod_cast h2
  have hg1 : (v 1).gcd (1 + 2) = 3 := by rw [hv1]; norm_num
  have hodd0 := hodd 0
  rw [show 2 * 0 + 1 = 1 from rfl] at hodd0
  rw [hg1] at hodd0
  norm_num at hodd0

/-- The product telescoping: `∏ m − 1 = Σ (prefix product) * (m − 1)`. -/
theorem prod_sub_one {m : ℕ → ℕ} {N : ℕ} :
    (∏ j ∈ Finset.range N, (m j : ℤ)) - 1 =
      ∑ j ∈ Finset.range N, (∏ i ∈ Finset.range j, (m i : ℤ)) * ((m j : ℤ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have h1 : ((∏ j ∈ Finset.range N, (m j : ℤ)) * (m N : ℤ)) - 1 =
        ((∏ j ∈ Finset.range N, (m j : ℤ)) - 1) + (∏ j ∈ Finset.range N, (m j : ℤ)) * ((m N : ℤ) - 1) := by
      ring
    rw [h1, ih]

/-- In case (P) a `4`-class is preceded by a `2`-class. -/
theorem four_predecessor (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k)
    (hP : ∀ j, s (2 * j) / T ≠ 6) {j : ℕ} (hj : 0 < j) (h4 : s (2 * j) / T = 4) :
    s (2 * (j - 1)) / T = 2 := by
  by_contra hne
  rcases A_two_four (R := R) (T := T) H hR hT2 hP (j - 1) with h2 | h4'
  · exact hne h2
  · -- a `4`-class cannot be followed by a `4`-class
    rcases A_trans_four (R := R) (T := T) H hR hT2 (j - 1) h4' with ⟨h6, _⟩ | ⟨h2, _⟩
    · rw [show j - 1 + 1 = j by omega] at h6
      exact absurd h6 (hP j)
    · rw [show j - 1 + 1 = j by omega] at h2
      exact absurd h2 (by omega)

/-- The even-class multiplier, excess constant and slope constant of case (P). -/
noncomputable def pm (s : ℕ → ℕ) (T j : ℕ) : ℕ :=
  if s (2 * j) / T = 4 then 4 else if s (2 * (j + 1)) / T = 4 then 1 else 2

noncomputable def pb (s : ℕ → ℕ) (T j : ℕ) : ℤ :=
  if s (2 * j) / T = 4 then -12 else if s (2 * (j + 1)) / T = 4 then -7 else -6

/-- The one-step recursion of the `R`-free excess on the even classes, in the
form needed by `comp_affine`. -/
theorem xr_step (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k)
    (hP : ∀ j, s (2 * j) / T ≠ 6) (j : ℕ) :
    xr v s T R (2 * (j + 1)) * (pm s T j : ℤ) = xr v s T R (2 * j) + pb s T j := by
  rcases A_two_four (R := R) (T := T) H hR hT2 hP j with h2 | h4
  · by_cases hnext : s (2 * (j + 1)) / T = 2
    · -- `U₂`
      have hg : (v (2 * j)).gcd (2 * j + 2) = 2 := by
        rcases A_trans_two (R := R) (T := T) H hR hT2 j h2 with ⟨h4', _⟩ | ⟨h2', hg⟩
        · exact absurd h4' (by omega)
        · exact hg
      have h := xr_two (R := R) (T := T) H hR hT2 j h2 hg
      have hp : pm s T j = 2 := by
        dsimp only [pm]
        rw [if_neg (by omega : ¬ s (2 * j) / T = 4),
          if_neg (by omega : ¬ s (2 * (j + 1)) / T = 4)]
      have hb : pb s T j = -6 := by
        dsimp only [pb]
        rw [if_neg (by omega : ¬ s (2 * j) / T = 4),
          if_neg (by omega : ¬ s (2 * (j + 1)) / T = 4)]
      rw [hp, hb]
      push_cast
      linarith [h]
    · -- `U₄`
      have h4' : s (2 * (j + 1)) / T = 4 := by
        rcases A_two_four (R := R) (T := T) H hR hT2 hP (j + 1) with h | h
        · exact absurd h hnext
        · exact h
      have hg : (v (2 * j)).gcd (2 * j + 2) = 1 := by
        rcases A_trans_two (R := R) (T := T) H hR hT2 j h2 with ⟨_, hg⟩ | ⟨h2', _⟩
        · exact hg
        · exact absurd h2' (by omega)
      have h := xr_four_first (R := R) (T := T) H hR hT2 j h2 hg
      have hp : pm s T j = 1 := by
        dsimp only [pm]
        rw [if_neg (by omega : ¬ s (2 * j) / T = 4), if_pos h4']
      have hb : pb s T j = -7 := by
        dsimp only [pb]
        rw [if_neg (by omega : ¬ s (2 * j) / T = 4), if_pos h4']
      rw [hp, hb]
      push_cast
      linarith [h]
  · -- `4`-class
    have hg : (v (2 * j)).gcd (2 * j + 2) = 4 := four_div (R := R) (T := T) H hR hT2 hP j h4
    have h := xr_mid (R := R) (T := T) H hR hT2 j h4 hg
    have hp : pm s T j = 4 := by
      dsimp only [pm]
      rw [if_pos h4]
    have hb : pb s T j = -12 := by
      dsimp only [pb]
      rw [if_pos h4]
    rw [hp, hb]
    push_cast
    linarith [h]

/-- The composition of the even-class excess maps over one period, as a fixed
point equation. -/
theorem xr_comp (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (hk1 : 1 ≤ k)
    (hP : ∀ j, s (2 * j) / T ≠ 6) (s0 : ℕ) :
    xr v s T R (2 * s0) * ((∏ j ∈ Finset.range (T / 2), (pm s T (j + s0) : ℤ)) - 1) =
      ∑ j ∈ Finset.range (T / 2),
        pb s T (j + s0) * (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) := by
  have h2T : 2 ∣ T := by rw [hT2]; exact dvd_pow_self 2 (by omega)
  have hTN : 2 * (T / 2) = T := by rw [mul_comm]; exact Nat.div_mul_cancel h2T
  have hcomp := comp_affine (m := fun j => pm s T (j + s0)) (b := fun j => pb s T (j + s0))
    (x := fun j => xr v s T R (2 * (j + s0))) (N := T / 2)
    (fun j _ => by
      have h := xr_step (R := R) (T := T) H hR hT2 hP (j + s0)
      rw [show j + 1 + s0 = j + s0 + 1 by ring]
      exact h)
  have hper : xr v s T R (2 * (T / 2 + s0)) = xr v s T R (2 * s0) := by
    have hidx : 2 * (T / 2 + s0) = 2 * s0 + T := by
      calc 2 * (T / 2 + s0) = 2 * (T / 2) + 2 * s0 := by ring
        _ = 2 * s0 + T := by rw [hTN]; ring
    rw [hidx]
    exact xr_per (R := R) (T := T) H hR hT2 (2 * s0)
  rw [hper] at hcomp
  have hcomp' : xr v s T R (2 * s0) * (∏ j ∈ Finset.range (T / 2), (pm s T (j + s0) : ℤ)) =
      xr v s T R (2 * s0) + ∑ j ∈ Finset.range (T / 2),
        pb s T (j + s0) * (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) := by
    simpa using hcomp
  calc xr v s T R (2 * s0) * ((∏ j ∈ Finset.range (T / 2), (pm s T (j + s0) : ℤ)) - 1)
      = xr v s T R (2 * s0) * (∏ j ∈ Finset.range (T / 2), (pm s T (j + s0) : ℤ)) -
          xr v s T R (2 * s0) := by rw [mul_sub, mul_one]
    _ = (xr v s T R (2 * s0) +
          ∑ j ∈ Finset.range (T / 2),
            pb s T (j + s0) * (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ))) -
          xr v s T R (2 * s0) := by rw [hcomp']
    _ = ∑ j ∈ Finset.range (T / 2),
          pb s T (j + s0) * (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) := by ring

/-- Pointwise evaluation of the excess constant by cases. -/
theorem pb_eq (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k)
    (hP : ∀ j, s (2 * j) / T ≠ 6) (j : ℕ) :
    pb s T j = -6 * (if s (2 * j) / T = 2 ∧ s (2 * (j + 1)) / T = 2 then (1 : ℤ) else 0)
      - 7 * (if s (2 * j) / T = 2 ∧ s (2 * (j + 1)) / T = 4 then (1 : ℤ) else 0)
      - 12 * (if s (2 * j) / T = 4 then (1 : ℤ) else 0) := by
  rcases A_two_four (R := R) (T := T) H hR hT2 hP j with h2 | h4
  · have h2' : s (2 * j) / T = 2 := h2
    rcases A_two_four (R := R) (T := T) H hR hT2 hP (j + 1) with hn | hn
    · have : pb s T j = -6 := by
        dsimp only [pb]
        rw [if_neg (by omega : ¬ s (2 * j) / T = 4),
          if_neg (by omega : ¬ s (2 * (j + 1)) / T = 4)]
      rw [this]
      simp [h2', hn]
    · have : pb s T j = -7 := by
        dsimp only [pb]
        rw [if_neg (by omega : ¬ s (2 * j) / T = 4), if_pos hn]
      rw [this]
      simp [h2', hn]
  · have : pb s T j = -12 := by
      dsimp only [pb]
      rw [if_pos h4]
    rw [this]
    simp [h4]

/-- Pointwise evaluation of `pm − 1`. -/
theorem pm_eq (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k)
    (hP : ∀ j, s (2 * j) / T ≠ 6) (j : ℕ) :
    (pm s T j : ℤ) - 1 = 1 * (if s (2 * j) / T = 2 ∧ s (2 * (j + 1)) / T = 2 then (1 : ℤ) else 0)
      + 0 * (if s (2 * j) / T = 2 ∧ s (2 * (j + 1)) / T = 4 then (1 : ℤ) else 0)
      + 3 * (if s (2 * j) / T = 4 then (1 : ℤ) else 0) := by
  rcases A_two_four (R := R) (T := T) H hR hT2 hP j with h2 | h4
  · have h2' : s (2 * j) / T = 2 := h2
    rcases A_two_four (R := R) (T := T) H hR hT2 hP (j + 1) with hn | hn
    · have : pm s T j = 2 := by
        dsimp only [pm]
        rw [if_neg (by omega : ¬ s (2 * j) / T = 4),
          if_neg (by omega : ¬ s (2 * (j + 1)) / T = 4)]
      rw [this]
      simp [h2', hn]
    · have : pm s T j = 1 := by
        dsimp only [pm]
        rw [if_neg (by omega : ¬ s (2 * j) / T = 4), if_pos hn]
      rw [this]
      simp [h2', hn]
  · have : pm s T j = 4 := by
      dsimp only [pm]
      rw [if_pos h4]
    rw [this]
    simp [h4]

/-- The weighted sums of the three kinds of even classes. -/
noncomputable def wA2 (s : ℕ → ℕ) (T s0 : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (T / 2),
    (if s (2 * (j + s0)) / T = 2 ∧ s (2 * (j + s0 + 1)) / T = 2 then
      (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0)

noncomputable def wSU (s : ℕ → ℕ) (T s0 : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (T / 2),
    (if s (2 * (j + s0)) / T = 2 ∧ s (2 * (j + s0 + 1)) / T = 4 then
      (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0)

noncomputable def wS4 (s : ℕ → ℕ) (T s0 : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (T / 2),
    (if s (2 * (j + s0)) / T = 4 then
      (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0)

/-- The sum of the excess constants over one period. -/
theorem pb_sum (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k)
    (hP : ∀ j, s (2 * j) / T ≠ 6) (s0 : ℕ) :
    ∑ j ∈ Finset.range (T / 2),
      pb s T (j + s0) * (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) =
      -6 * wA2 s T s0 - 7 * wSU s T s0 - 12 * wS4 s T s0 := by
  have hsplit : ∀ j ∈ Finset.range (T / 2), pb s T (j + s0) *
      (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) =
      (-6 * (if s (2 * (j + s0)) / T = 2 ∧ s (2 * (j + s0 + 1)) / T = 2 then
          (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0)
      - 7 * (if s (2 * (j + s0)) / T = 2 ∧ s (2 * (j + s0 + 1)) / T = 4 then
          (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0)
      - 12 * (if s (2 * (j + s0)) / T = 4 then
          (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0)) := by
    intro j _
    have h := pb_eq (R := R) (T := T) H hR hT2 hP (j + s0)
    have hm : ∀ (c : Prop) [Decidable c],
        (if c then (1 : ℤ) else 0) * (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) =
        (if c then (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0) := by
      intro c _
      split <;> simp
    rw [h]
    rw [sub_mul, sub_mul, mul_assoc, mul_assoc, mul_assoc, hm, hm, hm]
  calc ∑ j ∈ Finset.range (T / 2),
        pb s T (j + s0) * (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ))
      = ∑ j ∈ Finset.range (T / 2),
          (-6 * (if s (2 * (j + s0)) / T = 2 ∧ s (2 * (j + s0 + 1)) / T = 2 then
              (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0)
          - 7 * (if s (2 * (j + s0)) / T = 2 ∧ s (2 * (j + s0 + 1)) / T = 4 then
              (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0)
          - 12 * (if s (2 * (j + s0)) / T = 4 then
              (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0)) :=
        Finset.sum_congr rfl hsplit
    _ = -6 * wA2 s T s0 - 7 * wSU s T s0 - 12 * wS4 s T s0 := by
        rw [wA2, wSU, wS4,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]

/-- The product telescoping in case (P): `G − 1 = wA2 + 3 * wS4`. -/
theorem pm_tel (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k)
    (hP : ∀ j, s (2 * j) / T ≠ 6) (s0 : ℕ) :
    (∏ j ∈ Finset.range (T / 2), (pm s T (j + s0) : ℤ)) - 1 = wA2 s T s0 + 3 * wS4 s T s0 := by
  rw [prod_sub_one (m := fun j => pm s T (j + s0))]
  have hsplit : ∀ j ∈ Finset.range (T / 2),
      (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) * ((pm s T (j + s0) : ℤ) - 1) =
      ((if s (2 * (j + s0)) / T = 2 ∧ s (2 * (j + s0 + 1)) / T = 2 then
          (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0)
      + 3 * (if s (2 * (j + s0)) / T = 4 then
          (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0)) := by
    intro j _
    have hm : ∀ (c : Prop) [Decidable c],
        (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) * (if c then (1 : ℤ) else 0) =
        (if c then (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0) := by
      intro c _
      split <;> simp
    rcases A_two_four (R := R) (T := T) H hR hT2 hP (j + s0) with ha | ha
    · rcases A_two_four (R := R) (T := T) H hR hT2 hP (j + s0 + 1) with hb | hb
      · have hp : pm s T (j + s0) = 2 := by
          dsimp only [pm]
          rw [if_neg (by omega : ¬ s (2 * (j + s0)) / T = 4),
            if_neg (by omega : ¬ s (2 * (j + s0 + 1)) / T = 4)]
        rw [show ((pm s T (j + s0) : ℤ) - 1) = ((2 : ℕ) : ℤ) - 1 by rw [hp]]
        rw [show (if s (2 * (j + s0)) / T = 2 ∧ s (2 * (j + s0 + 1)) / T = 2 then
            (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0) =
            (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) by
          rw [if_pos ⟨ha, hb⟩]]
        rw [show (if s (2 * (j + s0)) / T = 4 then
            (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0) = 0 by
          rw [if_neg (by omega : ¬ s (2 * (j + s0)) / T = 4)]]
        ring
      · have hp : pm s T (j + s0) = 1 := by
          dsimp only [pm]
          rw [if_neg (by omega : ¬ s (2 * (j + s0)) / T = 4), if_pos hb]
        rw [show ((pm s T (j + s0) : ℤ) - 1) = ((1 : ℕ) : ℤ) - 1 by rw [hp]]
        rw [show (if s (2 * (j + s0)) / T = 2 ∧ s (2 * (j + s0 + 1)) / T = 2 then
            (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0) = 0 by
          rw [if_neg (by rintro ⟨h1, h2⟩; omega : ¬ (s (2 * (j + s0)) / T = 2 ∧ s (2 * (j + s0 + 1)) / T = 2))]]
        rw [show (if s (2 * (j + s0)) / T = 4 then
            (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0) = 0 by
          rw [if_neg (by omega : ¬ s (2 * (j + s0)) / T = 4)]]
        ring
    · have hp : pm s T (j + s0) = 4 := by
        dsimp only [pm]
        rw [if_pos ha]
      rw [show ((pm s T (j + s0) : ℤ) - 1) = ((4 : ℕ) : ℤ) - 1 by rw [hp]]
      rw [show (if s (2 * (j + s0)) / T = 2 ∧ s (2 * (j + s0 + 1)) / T = 2 then
          (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0) = 0 by
        rw [if_neg (by rintro ⟨h1, h2⟩; omega : ¬ (s (2 * (j + s0)) / T = 2 ∧ s (2 * (j + s0 + 1)) / T = 2))]]
      rw [show (if s (2 * (j + s0)) / T = 4 then
          (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0) =
          (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) by
        rw [if_pos ha]]
      ring
  calc ∑ j ∈ Finset.range (T / 2),
        (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) * ((pm s T (j + s0) : ℤ) - 1)
      = ∑ j ∈ Finset.range (T / 2),
          ((if s (2 * (j + s0)) / T = 2 ∧ s (2 * (j + s0 + 1)) / T = 2 then
              (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0)
          + 3 * (if s (2 * (j + s0)) / T = 4 then
              (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0)) :=
        Finset.sum_congr rfl hsplit
    _ = wA2 s T s0 + 3 * wS4 s T s0 := by
        rw [wA2, wS4, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- The `4`-classes and the `U₄`-starts carry the same prefix product. -/
theorem wS4_eq_wSU (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (hk1 : 1 ≤ k)
    (hP : ∀ j, s (2 * j) / T ≠ 6) (s0 : ℕ) (hs0 : s (2 * s0) / T = 2) :
    wS4 s T s0 = wSU s T s0 := by
  have h2T : 2 ∣ T := by rw [hT2]; exact dvd_pow_self 2 (by omega)
  have hNpos : 0 < T / 2 := by have := H.hT; omega
  -- the two summands
  have hf0 : (if s (2 * (0 + s0)) / T = 4 then
      (∏ i ∈ Finset.range 0, (pm s T (i + s0) : ℤ)) else 0) = 0 := by
    rw [if_neg (by rw [show 2 * (0 + s0) = 2 * s0 by ring]; omega)]
  -- the pointwise shift: a `4`-class at `k+1` is the successor of the `U₄`-start `k`
  have hpt : ∀ k,
      (if s (2 * (k + 1 + s0)) / T = 4 then
        (∏ i ∈ Finset.range (k + 1), (pm s T (i + s0) : ℤ)) else 0) =
      (if s (2 * (k + s0)) / T = 2 ∧ s (2 * (k + s0 + 1)) / T = 4 then
        (∏ i ∈ Finset.range k, (pm s T (i + s0) : ℤ)) else 0) := by
    intro k
    by_cases h4 : s (2 * (k + 1 + s0)) / T = 4
    · have hpred : s (2 * ((k + 1 + s0) - 1)) / T = 2 :=
        four_predecessor (R := R) (T := T) H hR hT2 hP (by omega) h4
      have hA : s (2 * (k + s0)) / T = 2 := by
        rw [show k + s0 = (k + 1 + s0) - 1 by omega]; exact hpred
      have hA' : s (2 * (k + s0 + 1)) / T = 4 := by
        rw [show k + s0 + 1 = k + 1 + s0 by omega]; exact h4
      have hpm : pm s T (k + s0) = 1 := by
        dsimp only [pm]
        rw [if_neg (by omega : ¬ s (2 * (k + s0)) / T = 4), if_pos hA']
      rw [if_pos h4, if_pos ⟨hA, hA'⟩, Finset.prod_range_succ, hpm]
      push_cast
      ring
    · rw [if_neg h4]
      by_cases hU : s (2 * (k + s0)) / T = 2 ∧ s (2 * (k + s0 + 1)) / T = 4
      · obtain ⟨h1, h2⟩ := hU
        exact absurd (by rw [show k + 1 + s0 = k + s0 + 1 by omega]; exact h2) h4
      · rw [if_neg hU]
  -- the `U₄`-indicator at `N-1` vanishes
  have hlast : (if s (2 * (T / 2 - 1 + s0)) / T = 2 ∧ s (2 * (T / 2 - 1 + s0 + 1)) / T = 4 then
      (∏ i ∈ Finset.range (T / 2 - 1), (pm s T (i + s0) : ℤ)) else 0) = 0 := by
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have hcontra : s (2 * (T / 2 + s0)) / T = 4 := by
      rw [show T / 2 + s0 = T / 2 - 1 + s0 + 1 by omega]
      exact h2
    have hAN : s (2 * (s0 + T / 2)) / T = s (2 * s0) / T :=
      A_per (R := R) (T := T) H hR hT2 hk1 s0
    rw [show T / 2 + s0 = s0 + T / 2 by omega] at hcontra
    rw [hAN, hs0] at hcontra
    exact absurd hcontra (by norm_num)
  rw [wS4, wSU]
  -- shift the first sum
  have hsplit : (∑ j ∈ Finset.range (T / 2),
      (if s (2 * (j + s0)) / T = 4 then
        (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0)) =
      ∑ k ∈ Finset.range (T / 2 - 1),
        (if s (2 * (k + 1 + s0)) / T = 4 then
          (∏ i ∈ Finset.range (k + 1), (pm s T (i + s0) : ℤ)) else 0) := by
    have h := Finset.sum_range_succ' (fun j => (if s (2 * (j + s0)) / T = 4 then
        (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ)) else 0)) (T / 2 - 1)
    rw [show (T / 2 - 1) + 1 = T / 2 by omega, hf0, add_zero] at h
    exact h
  rw [hsplit]
  -- replace the summand pointwise
  rw [Finset.sum_congr rfl (fun k _ => hpt k)]
  -- extend the range back (the last term vanishes)
  have hext : (∑ k ∈ Finset.range (T / 2 - 1),
      (if s (2 * (k + s0)) / T = 2 ∧ s (2 * (k + s0 + 1)) / T = 4 then
        (∏ i ∈ Finset.range k, (pm s T (i + s0) : ℤ)) else 0)) =
      ∑ k ∈ Finset.range (T / 2),
        (if s (2 * (k + s0)) / T = 2 ∧ s (2 * (k + s0 + 1)) / T = 4 then
          (∏ i ∈ Finset.range k, (pm s T (i + s0) : ℤ)) else 0) := by
    have h := Finset.sum_range_succ (fun k => (if s (2 * (k + s0)) / T = 2 ∧
        s (2 * (k + s0 + 1)) / T = 4 then
        (∏ i ∈ Finset.range k, (pm s T (i + s0) : ℤ)) else 0)) (T / 2 - 1)
    rw [show (T / 2 - 1) + 1 = T / 2 by omega] at h
    rw [hlast, add_zero] at h
    exact h.symm
  exact hext

/-- In case (P) with a `4`-class somewhere, a `U₄`-start lies in the period `[s0, s0+N)`. -/
theorem u4_start_in_range (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (hk1 : 1 ≤ k)
    (hP : ∀ j, s (2 * j) / T ≠ 6) (s0 : ℕ) (hs0 : s (2 * s0) / T = 2) (hs0lt : s0 < T / 2)
    (hU4 : ∃ j, s (2 * j) / T = 4) :
    ∃ k, k < T / 2 ∧ s (2 * (k + s0)) / T = 2 ∧ s (2 * (k + s0 + 1)) / T = 4 := by
  have h2T : 2 ∣ T := by rw [hT2]; exact dvd_pow_self 2 (by omega)
  have hTN : 2 * (T / 2) = T := by rw [mul_comm]; exact Nat.div_mul_cancel h2T
  have hNpos : 0 < T / 2 := by have := H.hT; omega
  -- the periodic reduction of `A`
  have hper : ∀ a j, s (2 * (j + a * (T / 2))) / T = s (2 * j) / T := by
    intro a j
    induction a with
    | zero => simp
    | succ a ih =>
      have hidx : j + (a + 1) * (T / 2) = (j + a * (T / 2)) + T / 2 := by ring
      rw [hidx, A_per (R := R) (T := T) H hR hT2 hk1 (j + a * (T / 2)), ih]
  obtain ⟨j, hj4⟩ := hU4
  obtain ⟨j', hj'⟩ : ∃ j', j' < T / 2 ∧ s (2 * j') / T = 4 := by
    refine ⟨j % (T / 2), Nat.mod_lt _ hNpos, ?_⟩
    have h := hper (j / (T / 2)) (j % (T / 2))
    have hmod : j % (T / 2) + j / (T / 2) * (T / 2) = j := by
      rw [mul_comm]
      exact Nat.mod_add_div j (T / 2)
    rw [hmod] at h
    exact h.symm.trans hj4
  -- find the `U₄`-start before the `4`-class
  obtain ⟨m, hm⟩ : ∃ m, m < T / 2 ∧ s (2 * (m + s0)) / T = 4 := by
    by_cases hle : s0 ≤ j'
    · exact ⟨j' - s0, by omega, by rw [show j' - s0 + s0 = j' by omega]; exact hj'.2⟩
    · have hj's : j' < s0 := by omega
      refine ⟨j' + T / 2 - s0, by omega, ?_⟩
      have hcancel : j' + T / 2 - s0 + s0 = j' + T / 2 := by
        rw [Nat.sub_add_cancel]
        omega
      rw [hcancel]
      have h := hper 1 j'
      rw [show j' + 1 * (T / 2) = j' + T / 2 by ring] at h
      rw [h]; exact hj'.2
  have hm1 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      rw [show 2 * (0 + s0) = 2 * s0 by ring, hs0] at hm
      exact absurd hm.2 (by norm_num)
    · exact h0
  refine ⟨m - 1, by omega, ?_, ?_⟩
  · have := four_predecessor (R := R) (T := T) H hR hT2 hP (j := m + s0) (by omega) hm.2
    rw [show (m + s0) - 1 = (m - 1) + s0 by omega] at this
    exact this
  · rw [show (m - 1) + s0 + 1 = m + s0 by omega]
    exact hm.2

/-- **Case (P) with a `4`-class is impossible.** -/
theorem case_P_unit4 (H : Hyp R T v s) (hR : 4 ≤ R) {k : ℕ} (hT2 : T = 2 ^ k) (hk1 : 1 ≤ k)
    (hP : ∀ j, s (2 * j) / T ≠ 6) (hU4 : ∃ j, s (2 * j) / T = 4) : False := by
  have h2T : 2 ∣ T := by rw [hT2]; exact dvd_pow_self 2 (by omega)
  have hTN : 2 * (T / 2) = T := by rw [mul_comm]; exact Nat.div_mul_cancel h2T
  have hNpos : 0 < T / 2 := by have := H.hT; omega
  -- a `2`-class inside the period
  obtain ⟨s0, hs0lt, hs0⟩ : ∃ s0, s0 < T / 2 ∧ s (2 * s0) / T = 2 := by
    rcases A_two_four (R := R) (T := T) H hR hT2 hP 0 with h | h
    · exact ⟨0, hNpos, by simpa using h⟩
    · have h4' : s (2 * (T / 2)) / T = 4 := by
        have hper := A_per (R := R) (T := T) H hR hT2 hk1 0
        rw [show 2 * (0 + T / 2) = 2 * (T / 2) by ring] at hper
        rw [hper]
        simpa using h
      exact ⟨T / 2 - 1, by omega,
        four_predecessor (R := R) (T := T) H hR hT2 hP (j := T / 2) (by omega) h4'⟩
  -- the three identities
  have hfix := xr_comp (R := R) (T := T) H hR hT2 hk1 hP s0
  have hK := pb_sum (R := R) (T := T) H hR hT2 hP s0
  have htel := pm_tel (R := R) (T := T) H hR hT2 hP s0
  have hre := wS4_eq_wSU (R := R) (T := T) H hR hT2 hk1 hP s0 hs0
  -- the fixed point in terms of `wA2` and `wSU`
  have hG : (∏ j ∈ Finset.range (T / 2), (pm s T (j + s0) : ℤ)) - 1 =
      wA2 s T s0 + 3 * wSU s T s0 := by
    rw [htel, hre]
  have hSum : (∑ j ∈ Finset.range (T / 2),
      pb s T (j + s0) * (∏ i ∈ Finset.range j, (pm s T (i + s0) : ℤ))) =
      -6 * wA2 s T s0 - 19 * wSU s T s0 := by
    rw [hK, hre]
    ring
  have hxr : xr v s T R (2 * s0) * (wA2 s T s0 + 3 * wSU s T s0) =
      -6 * wA2 s T s0 - 19 * wSU s T s0 := by
    rw [← hG]
    exact hfix.trans hSum
  have hmain : (xr v s T R (2 * s0) + 6) * (wA2 s T s0 + 3 * wSU s T s0) = -wSU s T s0 := by
    calc (xr v s T R (2 * s0) + 6) * (wA2 s T s0 + 3 * wSU s T s0)
        = xr v s T R (2 * s0) * (wA2 s T s0 + 3 * wSU s T s0) +
            6 * (wA2 s T s0 + 3 * wSU s T s0) := by ring
      _ = (-6 * wA2 s T s0 - 19 * wSU s T s0) + 6 * (wA2 s T s0 + 3 * wSU s T s0) := by rw [hxr]
      _ = -wSU s T s0 := by ring
  -- positivity of `wSU`
  obtain ⟨m, hmlt, hm2, hm4⟩ := u4_start_in_range (R := R) (T := T) H hR hT2 hk1 hP s0 hs0 hs0lt hU4
  have hpos : 0 < wSU s T s0 := by
    rw [wSU]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨m, Finset.mem_range.mpr hmlt, ?_⟩
    · split
      · exact Finset.prod_nonneg fun i _ => by
          dsimp only [pm]
          split
          · norm_num
          · split <;> norm_num
      · exact le_rfl
    · rw [if_pos ⟨hm2, hm4⟩]
      refine Finset.prod_pos fun i _ => ?_
      dsimp only [pm]
      split
      · norm_num
      · split <;> norm_num
  -- the upper bound
  have hA2nn : 0 ≤ wA2 s T s0 := by
    rw [wA2]
    refine Finset.sum_nonneg fun j _ => ?_
    split
    · exact Finset.prod_nonneg fun i _ => by
        dsimp only [pm]
        split
        · norm_num
        · split <;> norm_num
    · exact le_rfl
  have hlt : wSU s T s0 < (∏ j ∈ Finset.range (T / 2), (pm s T (j + s0) : ℤ)) - 1 := by
    rw [hG]
    linarith
  -- divisibility
  have hdvd : ((∏ j ∈ Finset.range (T / 2), (pm s T (j + s0) : ℤ)) - 1) ∣ wSU s T s0 := by
    have h1 : ((∏ j ∈ Finset.range (T / 2), (pm s T (j + s0) : ℤ)) - 1) ∣
        -wSU s T s0 := ⟨xr v s T R (2 * s0) + 6, by linarith [hmain]⟩
    exact dvd_neg.mp h1
  -- contradiction
  obtain ⟨c, hc⟩ := hdvd
  have hG1 : 0 < (∏ j ∈ Finset.range (T / 2), (pm s T (j + s0) : ℤ)) - 1 := by linarith
  have h1 : c ≤ 0 := by nlinarith [hlt, hc, hG1]
  have h2 : 0 < c := by nlinarith [hpos, hc, hG1]
  omega

/-- `T = 1` is impossible (a period-`1` word of divisions would have divisor `1`). -/
theorem period_one_impossible (H : Hyp R T v s) (hR : 4 ≤ R) (hT1 : T = 1) : False := by
  subst hT1
  have hv0 : 0 < v 0 := by rcases H.seed with h | h | h | h <;> omega
  have hex : ∃ i, (v i).gcd (i + 2) ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have hvseq := eq_sequence (R := R) (T := 1) H
    exact no_four_adds (R := R) (u := v 0) hR hv0 0
      ⟨by rw [hvseq]; exact hcon 0, by rw [hvseq]; exact hcon 1,
       by rw [hvseq]; exact hcon 2, by rw [hvseq]; exact hcon 3⟩
  obtain ⟨i, hi⟩ := hex
  have hdvd := div_dvd_T (R := R) (T := 1) H i
  rw [Nat.dvd_one] at hdvd
  exact hi hdvd

/-- `T = 2` is impossible: one even class, whose slope must be `2`, so the word is
`(D₂ A)` repeated — the all-`U₂` case. -/
theorem period_two_impossible (H : Hyp R T v s) (hR : 4 ≤ R) (hT2 : T = 2) : False := by
  subst hT2
  have h2all : ∀ j, s (2 * j) / 2 = 2 := by
    intro j
    have hper1 : s (2 * (j + 1)) / 2 = s (2 * j) / 2 := by
      have h := A_per (R := R) (T := 2) H hR (k := 1) rfl (by norm_num) j
      simpa using h
    rcases A_cases (R := R) (T := 2) H hR (k := 1) rfl j with h2 | h4 | h6
    · exact h2
    · rcases A_trans_four (R := R) (T := 2) H hR (k := 1) rfl j h4 with ⟨h6, _⟩ | ⟨h2', _⟩
      · rw [hper1] at h6; omega
      · rw [hper1] at h2'; omega
    · have h1 := (A_trans_six (R := R) (T := 2) H hR (k := 1) rfl j h6).1
      rw [hper1] at h1; omega
  exact case_P_all_two (R := R) (T := 2) H hR (k := 1) rfl (by norm_num) h2all

/-- **No reset-free quasi-periodic tail has period `T = 2^k`.** -/
theorem no_reset_free_two_pow {R initial : ℕ} (hR : 4 ≤ R) (hu : 0 < initial)
    {T N k : ℕ} (hT : 0 < T) (hTk : T = 2 ^ k)
    (hqp : ∀ n ≥ N, sequence R initial (n + 2 * T) + sequence R initial n =
      2 * sequence R initial (n + T))
    (hpos : ∀ n ≥ N, sequence R initial n < sequence R initial (n + T)) : False := by
  obtain ⟨v, s, hseed, hspos, hper, hv, hs⟩ :=
    A262922.reset_free_four_seeds hR hu hT hqp hpos
  let H : Hyp R T v s := ⟨hT, hseed, hspos, hper, hv, hs⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    simp only [pow_zero] at hTk
    exact period_one_impossible (R := R) (T := T) H hR hTk
  · rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · have hk1' : k = 1 := by omega
      subst hk1'
      have h2 : T = 2 := by rw [hTk]; norm_num
      exact period_two_impossible (R := R) (T := T) H hR h2
    · by_cases hQ : ∃ j, s (2 * j) / T = 6
      · obtain ⟨j0, hj0⟩ := hQ
        exact case_Q_impossible (R := R) (T := T) H hR hTk hk2 j0 hj0
      · push Not at hQ
        by_cases h4 : ∃ j, s (2 * j) / T = 4
        · exact case_P_unit4 (R := R) (T := T) H hR hTk (by omega) hQ h4
        · push Not at h4
          exact case_P_all_two (R := R) (T := T) H hR hTk (by omega) (fun j => by
            rcases A_two_four (R := R) (T := T) H hR hTk hQ j with h | h
            · exact h
            · exact absurd h (h4 j))

/-
  A262922 — the period of a reset-free tail is not a prime power.

  Two cases are new relative to `PeriodDiv6` / `ThreeK`:

  * `p ≥ 5`: a division at class `n` forces `p ∣ n+2`, and then the classes
    `n+1, …, n+p-1` all have offset coprime to `T = p^k`, hence are additions;
    that is `p-1 ≥ 4` consecutive additions, contradicting R1's four-step bound.
    This file formalises exactly this case, completely, at the sequence level.
  * `p = 2` (`T = 2^k`) is the arithmetic core in `TwoK.lean`.

  Hypothesis `hgw` is the conclusion of R2's `reset_free_has_periodic_gcd_word`
  (the gcd word of a reset-free quasi-periodic tail is `T`-periodic).

  The helper lemmas are copied from the merged R1 reduction (as in
  `PeriodDiv6.lean`, where they are private).
-/


open OMA.S_oeis_a262922

private theorem pp_odd_before {a m : ℕ} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega

private theorem pp_one_step (R u n : ℕ) :
    sequence R u (n+1) ≤ sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence]
  split
  · exact le_rfl
  · exact (Nat.div_le_self _ _).trans (by omega)

private theorem pp_contraction {R u n : ℕ} (h : (sequence R u n).gcd (n+2) ≠ 1) :
    2 * sequence R u (n+1) ≤ sequence R u n := by
  rw [OMA.S_oeis_a262922.sequence, if_neg h]
  let g := (sequence R u n).gcd (n+2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have h2 : 2 ≤ g := by dsimp [g] at *; omega
  have hle := Nat.mul_le_mul_right (sequence R u n / g) h2
  exact hle.trans (by simpa only [Nat.mul_comm g] using Nat.div_mul_le_self (sequence R u n) g)

private theorem pp_hit_even {R u n : ℕ} (he : 2 ∣ n) :
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧
       (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1) := by
  rintro ⟨h0,h1,h2⟩
  have ha := pp_odd_before h0 (by omega)
  have hc := pp_odd_before h2 (by omega)
  have b : sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h0]
  have c : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h1]
  omega

private theorem pp_four_step (R u n : ℕ) :
    2 * sequence R u (n+4) ≤ sequence R u n + 6*(n+R+5) := by
  have b0 := pp_one_step R u n
  have b1 := pp_one_step R u (n+1)
  have b2 := pp_one_step R u (n+2)
  have b3 := pp_one_step R u (n+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at b0 b1 b2 b3
  by_cases h0 : (sequence R u n).gcd (n+2) = 1
  · by_cases h1 : (sequence R u (n+1)).gcd (n+3) = 1
    · by_cases h2 : (sequence R u (n+2)).gcd (n+4) = 1
      · have he : ¬ 2 ∣ n := fun he => pp_hit_even he ⟨h0,h1,h2⟩
        have h3 : (sequence R u (n+3)).gcd (n+5) ≠ 1 :=
          fun h3 => pp_hit_even (n:=n+1) (by omega) ⟨h1,h2,h3⟩
        have hc := pp_contraction (n:=n+3) h3
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
      · have hc := pp_contraction (n:=n+2) h2
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
    · have hc := pp_contraction (n:=n+1) h1
      simp only [Nat.add_assoc, Nat.reduceAdd] at hc
      omega
  · have hc := pp_contraction (n:=n) h0
    omega

private theorem pp_sequence_pos {u : ℕ} (hu : 0 < u) (R n : ℕ) : 0 < sequence R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

/-- **No four consecutive additive steps.** -/
private theorem pp_no_four_adds {R u : ℕ} (hR : 4 ≤ R) (hu : 0 < u) (n : ℕ) :
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧ (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1 ∧ (sequence R u (n+3)).gcd (n+5) = 1) := by
  rintro ⟨h0, h1, h2, h3⟩
  have e0 : sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h0]
  have e1 : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h1]
  have e2 : sequence R u (n+3) = sequence R u (n+2) + (n+4) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h2]
  have e3 : sequence R u (n+4) = sequence R u (n+3) + (n+5) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h3]
  have h4 := pp_four_step R u n
  have hpos := pp_sequence_pos hu R n
  have hval : sequence R u (n+4) = sequence R u n + (4*n + 14 + 4*R) := by omega
  omega

/-- If `p` is prime and `m ≥ 2` divides `p^k`, then `p ∣ m`. -/
private theorem pp_prime_dvd_of_dvd_prime_pow {p m k : ℕ} (hp : Nat.Prime p)
    (hm : 2 ≤ m) (h : m ∣ p ^ k) : p ∣ m := by
  obtain ⟨c, _hc, rfl⟩ := (Nat.dvd_prime_pow hp).mp h
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0; simp at hm
  · exact dvd_pow_self p (by omega)

/-- **The period is not `p^k` with `p ≥ 5`.**  In a reset-free tail with
`R ≥ 4` whose gcd word is `T`-periodic with `T = p^k`, `p` prime `≥ 5`, there is
a contradiction. -/
theorem no_period_prime_pow_ge_five {R u T p k : ℕ} (hR : 4 ≤ R) (hu : 0 < u)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hT : T = p ^ k)
    (hgw : ∀ n, (sequence R u (n+T)).gcd (n+T+2) = (sequence R u n).gcd (n+2)) :
    False := by
  -- a constant divisor divides `T`
  have hgT : ∀ n, (sequence R u n).gcd (n+2) ∣ T := by
    intro n
    have h1 : (sequence R u n).gcd (n+2) ∣ (n+2) := Nat.gcd_dvd_right _ _
    have h2' : (sequence R u n).gcd (n+2) ∣ (n+T+2) := by
      have hh := Nat.gcd_dvd_right (sequence R u (n+T)) (n+T+2)
      rwa [hgw n] at hh
    have hsub : (sequence R u n).gcd (n+2) ∣ (n+T+2) - (n+2) := Nat.dvd_sub h2' h1
    have heq : (n+T+2) - (n+2) = T := by omega
    rwa [heq] at hsub
  -- a residue coprime to `T` forces an addition
  have hcop : ∀ n, T.gcd (n+2) = 1 → (sequence R u n).gcd (n+2) = 1 := by
    intro n hn
    have hdiv : (sequence R u n).gcd (n+2) ∣ T.gcd (n+2) :=
      Nat.dvd_gcd (hgT n) (Nat.gcd_dvd_right _ _)
    rw [hn] at hdiv
    exact Nat.dvd_one.mp hdiv
  -- a division exists among the classes `0,1,2,3`
  have hex : ∃ r ≤ 3, (sequence R u r).gcd (r+2) ≠ 1 := by
    by_contra h
    have get : ∀ r, r ≤ 3 → (sequence R u r).gcd (r+2) = 1 := by
      intro r hr
      by_contra hc
      exact h ⟨r, hr, hc⟩
    exact pp_no_four_adds hR hu 0 ⟨get 0 (by omega), get 1 (by omega),
      get 2 (by omega), get 3 (by omega)⟩
  obtain ⟨r, hr3, hgr⟩ := hex
  -- its divisor is `≥ 2` and divides `p^k`, hence is divisible by `p`
  have hg2 : 2 ≤ (sequence R u r).gcd (r+2) := by
    have hpos : 0 < (sequence R u r).gcd (r+2) := Nat.gcd_pos_of_pos_right _ (by omega)
    omega
  have hdvdT : (sequence R u r).gcd (r+2) ∣ p ^ k := by
    have := hgT r
    rwa [hT] at this
  have hpdvd : p ∣ (sequence R u r).gcd (r+2) :=
    pp_prime_dvd_of_dvd_prime_pow hp hg2 hdvdT
  have hpr : p ∣ r + 2 := hpdvd.trans (Nat.gcd_dvd_right _ _)
  -- for `1 ≤ j ≤ 4` the offsets `r+j+2` are coprime to `T = p^k`
  have key : ∀ j, 1 ≤ j → j ≤ 4 → T.gcd (r+j+2) = 1 := by
    intro j hj1 hj4
    have hnot : ¬ p ∣ r + j + 2 := by
      intro h
      have hsub : p ∣ (r + j + 2) - (r + 2) := Nat.dvd_sub h hpr
      have he : (r + j + 2) - (r + 2) = j := by omega
      rw [he] at hsub
      have hle : p ≤ j := Nat.le_of_dvd (by omega) hsub
      omega
    have hdvd : T.gcd (r+j+2) ∣ p ^ k := by rw [← hT]; exact Nat.gcd_dvd_left _ _
    have hdvd2 : T.gcd (r+j+2) ∣ r+j+2 := Nat.gcd_dvd_right _ _
    have hpos : 0 < T.gcd (r+j+2) := Nat.gcd_pos_of_pos_right _ (by omega)
    have hle1 : T.gcd (r+j+2) ≤ 1 := by
      by_contra h
      have h2 : 2 ≤ T.gcd (r+j+2) := by omega
      exact hnot ((pp_prime_dvd_of_dvd_prime_pow hp h2 hdvd).trans hdvd2)
    omega
  -- so four consecutive additions occur
  have a1 : (sequence R u (r+1)).gcd (r+1+2) = 1 := hcop _ (by simpa [Nat.add_assoc] using key 1 (by omega) (by omega))
  have a2 : (sequence R u (r+2)).gcd (r+2+2) = 1 := hcop _ (by simpa [Nat.add_assoc] using key 2 (by omega) (by omega))
  have a3 : (sequence R u (r+3)).gcd (r+3+2) = 1 := hcop _ (by simpa [Nat.add_assoc] using key 3 (by omega) (by omega))
  have a4 : (sequence R u (r+4)).gcd (r+4+2) = 1 := hcop _ (by simpa [Nat.add_assoc] using key 4 (by omega) (by omega))
  exact pp_no_four_adds hR hu (r+1) ⟨a1, by simpa [Nat.add_assoc] using a2,
    by simpa [Nat.add_assoc] using a3, by simpa [Nat.add_assoc] using a4⟩


/-! ### The prime-power case, from the four-seed normalisation

The hypotheses of the step give the affine period `d` explicitly, hence the
second differences vanish and the slopes are positive; `reset_free_four_seeds`
turns the tail into one of the four seed words, and the three arithmetic cases
`p >= 5`, `p = 3`, `p = 2` are closed by `no_period_prime_pow_ge_five`,
`no_reset_free_three_pow` and `no_reset_free_two_pow`. -/

theorem no_reset_free_prime_pow {R u T N p k : ℕ} (d : ℕ → Fin (6*T+1))
    (hR : 4 ≤ R) (hu : 0 < u) (hT : 0 < T) (hp : Nat.Prime p) (hTk : T = p ^ k)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (hpos : ∀ n, 0 < (d n).val) : False := by
  have hqp : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T) := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = N + j := ⟨n - N, by omega⟩
    have h1 := haff j
    have h2 := haff (j + T)
    rw [hper j] at h2
    rw [show N + (j + T) + T = N + j + 2 * T by omega,
      show N + (j + T) = N + j + T by omega] at h2
    omega
  have hposN : ∀ n ≥ N, sequence R u n < sequence R u (n + T) := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = N + j := ⟨n - N, by omega⟩
    have h1 := haff j
    have h2 := hpos j
    rw [h1]
    omega
  obtain ⟨v, s, hseed, hspos, hsper, hvstep, hsstep⟩ :=
    reset_free_four_seeds hR hu hT hqp hposN
  let H : Hyp R T v s := ⟨hT, hseed, hspos, hsper, hvstep, hsstep⟩
  have hv0 : 0 < v 0 := by rcases hseed with h | h | h | h <;> omega
  rcases Nat.lt_or_ge p 3 with hp2 | hp3
  · -- `p = 2`
    have hp_eq : p = 2 := by have := hp.two_le; omega
    subst hp_eq
    exact no_reset_free_two_pow hR hu hT hTk hqp hposN
  · rcases Nat.lt_or_ge p 5 with hp4 | hp5
    · -- `p = 3`
      have hp_eq : p = 3 := by
        have h2 : 2 ≤ p := hp.two_le
        have h4 : p ≠ 4 := by
          intro h
          rw [h] at hp
          exact (by decide : ¬ Nat.Prime 4) hp
        omega
      subst hp_eq
      exact no_reset_free_three_pow hR hu hT hTk hqp hposN
    · -- `p >= 5`
      have hgw : ∀ n, (sequence R (v 0) (n+T)).gcd (n+T+2) =
          (sequence R (v 0) n).gcd (n+2) := by
        intro n
        rw [eq_sequence H (n+T), eq_sequence H n]
        exact gcd_periodic H n
      exact no_period_prime_pow_ge_five hR hv0 hp hp5 hTk hgw

end A262922

/-- The step itself: hypothesis `H1` of the merged reduction
`oeis-a262922.R1.H1.R1`. -/
theorem OMA.solution : OMA.R_oeis_a262922_R1_H1_R1.H1 := by
  intro R u T N p k d hR hu hT hp hTk hdat hpos
  obtain ⟨hper, haff, _hstep, _hslope⟩ := hdat
  exact A262922.no_reset_free_prime_pow d hR hu hT hp hTk hper haff hpos
