import OMAReductions.R_OeisA11545_conjecture2_R2

/-!
An elementary descent proof of the fixed-constant
Worley approximation theorem.

The reduction is imported from the merged OMA repository,
under Apache-2.0.
-/

namespace WorleyFixed

private noncomputable def tail (x : ℝ) : ℝ :=
  (Int.fract x)⁻¹

private theorem fract_irr {x : ℝ} (hx : Irrational x) :
    Irrational (Int.fract x) := by
  change Irrational (x - (⌊x⌋ : ℝ))
  exact hx.sub_intCast (⌊x⌋)

private theorem tail_irr {x : ℝ} (hx : Irrational x) :
    Irrational (tail x) :=
  (fract_irr hx).inv

private theorem tail_gt {x : ℝ} (hx : Irrational x) :
    1 < tail x := by
  have hp : 0 < Int.fract x :=
    lt_of_le_of_ne (Int.fract_nonneg x)
      (Ne.symm (fract_irr hx).ne_zero)
  change 1 < (Int.fract x)⁻¹
  rw [← one_div]
  exact (lt_div_iff₀ hp).2
    (by simpa using Int.fract_lt_one x)

private theorem tail_mul {x : ℝ} (hx : Irrational x) :
    (x - (⌊x⌋ : ℝ)) * tail x = 1 := by
  simpa only [tail, Int.fract] using
    mul_inv_cancel₀ (fract_irr hx).ne_zero

private noncomputable def T : ℝ → ℕ → ℝ
  | x, 0 => x
  | x, n + 1 => T (tail x) n

private theorem T_next (x : ℝ) (n : ℕ) :
    T x (n + 1) = tail (T x n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change T (tail x) (n + 1) =
      tail (T (tail x) n)
    exact ih (tail x)

private theorem T_irr (x : ℝ) (hx : Irrational x)
    (n : ℕ) : Irrational (T x n) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [T_next]
    exact tail_irr ih

private theorem T_gt (x : ℝ) (hx : Irrational x)
    (n : ℕ) : 1 < T x (n + 1) := by
  rw [T_next]
  exact tail_gt (T_irr x hx n)

private noncomputable def C : ℝ → ℕ → ℤ × ℤ
  | _, 0 => (1, 0)
  | x, n + 1 =>
    let v := C (tail x) n
    (⌊x⌋ * v.1 + v.2, v.1)

private noncomputable def P (x : ℝ) (n : ℕ) : ℤ :=
  (C x n).1

private noncomputable def Q (x : ℝ) (n : ℕ) : ℤ :=
  (C x n).2

private theorem P_zero (x : ℝ) : P x 0 = 1 := rfl

private theorem Q_zero (x : ℝ) : Q x 0 = 0 := rfl

private theorem P_succ (x : ℝ) (n : ℕ) :
    P x (n + 1) =
      ⌊x⌋ * P (tail x) n + Q (tail x) n := rfl

private theorem Q_succ (x : ℝ) (n : ℕ) :
    Q x (n + 1) = P (tail x) n := rfl

private theorem pq_pos (n : ℕ) (x : ℝ)
    (hx : Irrational x) (h : 1 < x) :
    0 < P x n ∧ 0 ≤ Q x n := by
  induction n generalizing x with
  | zero =>
    simp [P_zero, Q_zero]
  | succ n ih =>
    obtain ⟨hp, hq⟩ :=
      ih (tail x) (tail_irr hx) (tail_gt hx)
    have hf : (1 : ℤ) ≤ ⌊x⌋ :=
      Int.le_floor.mpr (by simpa using h.le)
    rw [P_succ, Q_succ]
    exact
      ⟨add_pos_of_pos_of_nonneg
          (mul_pos (by omega) hp) hq,
        hp.le⟩

private theorem Q_pos (x : ℝ) (hx : Irrational x)
    (i : ℕ) : 0 < Q x (i + 1) := by
  rw [Q_succ]
  exact (pq_pos i (tail x) (tail_irr hx)
    (tail_gt hx)).1

private theorem Q_nonneg (x : ℝ) (hx : Irrational x)
    (i : ℕ) : 0 ≤ Q x i := by
  cases i with
  | zero => simp [Q_zero]
  | succ i => exact (Q_pos x hx i).le

private theorem add_num (z : ℤ) (r : ℚ) :
    ((z : ℚ) + r).num = z * (r.den : ℤ) + r.num := by
  have h :
      ((z : ℚ) + r).num * (r.den : ℤ) =
        (z * (r.den : ℤ) + r.num) * (r.den : ℤ) := by
    simpa using Rat.add_num_den' (z : ℚ) r
  exact mul_right_cancel₀
    (by exact_mod_cast Rat.den_ne_zero r) h

private theorem conv_eq (n : ℕ) (x : ℝ)
    (hx : Irrational x) :
    P x (n + 1) = (Real.convergent x n).num ∧
    Q x (n + 1) = ((Real.convergent x n).den : ℤ) := by
  induction n generalizing x with
  | zero =>
    simp [P_succ, Q_succ, P_zero, Q_zero,
      Real.convergent_zero]
  | succ n ih =>
    let r := Real.convergent (tail x) n
    have hpq := ih (tail x) (tail_irr hx)
    change P (tail x) (n + 1) = r.num ∧
      Q (tail x) (n + 1) = (r.den : ℤ) at hpq
    have hp : 0 < r.num := by
      rw [← hpq.1]
      exact (pq_pos (n + 1) (tail x)
        (tail_irr hx) (tail_gt hx)).1
    have hnum : (r⁻¹).num = (r.den : ℤ) := by
      rw [Rat.num_inv, Int.sign_eq_one_of_pos hp, one_mul]
    have hden : ((r⁻¹).den : ℤ) = r.num := by
      simpa only [Rat.den_inv, if_neg hp.ne'] using
        Int.natAbs_of_nonneg hp.le
    rw [Real.convergent_succ]
    change
      P x (n + 2) = ((⌊x⌋ : ℚ) + r⁻¹).num ∧
      Q x (n + 2) =
        (((⌊x⌋ : ℚ) + r⁻¹).den : ℤ)
    rw [P_succ x (n + 1), Q_succ x (n + 1),
      hpq.1, hpq.2, add_num, Rat.intCast_add_den,
      hden, hnum]
    exact ⟨rfl, rfl⟩

private theorem recurrence (x : ℝ) (i : ℕ) :
    P x (i + 2) =
      ⌊T x (i + 1)⌋ * P x (i + 1) + P x i ∧
    Q x (i + 2) =
      ⌊T x (i + 1)⌋ * Q x (i + 1) + Q x i := by
  induction i generalizing x with
  | zero =>
    constructor <;>
      simp [P_succ, Q_succ, P_zero, Q_zero, T] <;>
      ring
  | succ i ih =>
    obtain ⟨hp, hq⟩ := ih (tail x)
    constructor
    · change P x (i + 3) =
        ⌊T (tail x) (i + 1)⌋ * P x (i + 2) +
          P x (i + 1)
      rw [P_succ x (i + 2), P_succ x (i + 1),
        P_succ x i, hp, hq]
      ring
    · change Q x (i + 3) =
        ⌊T (tail x) (i + 1)⌋ * Q x (i + 2) +
          Q x (i + 1)
      rw [Q_succ x (i + 2), Q_succ x (i + 1),
        Q_succ x i, hp]

private theorem det_abs (x : ℝ) (i : ℕ) :
    |(P x (i + 1) : ℝ) * (Q x i : ℝ) -
      (P x i : ℝ) * (Q x (i + 1) : ℝ)| = 1 := by
  induction i generalizing x with
  | zero =>
    norm_num [P_succ, Q_succ, P_zero, Q_zero]
  | succ i ih =>
    have hh :
        (P x (i + 2) : ℝ) * (Q x (i + 1) : ℝ) -
          (P x (i + 1) : ℝ) * (Q x (i + 2) : ℝ) =
        -((P (tail x) (i + 1) : ℝ) *
            (Q (tail x) i : ℝ) -
          (P (tail x) i : ℝ) *
            (Q (tail x) (i + 1) : ℝ)) := by
      rw [P_succ x (i + 1), Q_succ x (i + 1),
        P_succ x i, Q_succ x i]
      push_cast
      ring
    change |(P x (i + 2) : ℝ) *
      (Q x (i + 1) : ℝ) -
      (P x (i + 1) : ℝ) *
        (Q x (i + 2) : ℝ)| = 1
    rw [hh, abs_neg]
    exact ih (tail x)

private theorem x_relation (x : ℝ) (hx : Irrational x)
    (i : ℕ) :
    x * (T x (i + 1) * (Q x (i + 1) : ℝ) +
        (Q x i : ℝ)) =
      T x (i + 1) * (P x (i + 1) : ℝ) +
        (P x i : ℝ) := by
  induction i with
  | zero =>
    have hh := tail_mul hx
    simp [P_succ, Q_succ, P_zero, Q_zero, T]
    nlinarith only [hh]
  | succ i ih =>
    obtain ⟨hp, hq⟩ := recurrence x i
    have ht :
        (T x (i + 1) - (⌊T x (i + 1)⌋ : ℝ)) *
          T x (i + 2) = 1 := by
      rw [show T x (i + 2) = tail (T x (i + 1)) from
        T_next x (i + 1)]
      exact tail_mul (T_irr x hx (i + 1))
    change
      x * (T x (i + 2) * (Q x (i + 2) : ℝ) +
          (Q x (i + 1) : ℝ)) =
        T x (i + 2) * (P x (i + 2) : ℝ) +
          (P x (i + 1) : ℝ)
    rw [hp, hq]
    push_cast
    linear_combination
      (T x (i + 2)) * ih -
      (x * (Q x (i + 1) : ℝ) -
        (P x (i + 1) : ℝ)) * ht

set_option maxHeartbeats 1000000 in
private theorem small_product
    (A B D : ℕ) (U V W : ℝ)
    (hB : 0 < B)
    (hstop : A < D * B)
    (hU : (D : ℝ) ≤ U)
    (hUp : 0 < U)
    (hV : 0 < V)
    (hW : 0 ≤ W)
    (hgap :
      ((A : ℝ) * V + (B : ℝ) * W) *
          ((B : ℝ) * U - (A : ℝ)) <
        (11 / 10 : ℝ) * (U * V + W)) :
    A * B ≤ 2 ∨ B * (D * B - A) ≤ 2 := by
  by_contra! h
  obtain ⟨hAB, hBC⟩ := h
  let a : ℝ := A
  let b : ℝ := B
  let d : ℝ := D
  let c : ℝ := (D * B - A : ℕ)
  change d ≤ U at hU
  change
    (a * V + b * W) * (b * U - a) <
      (11 / 10 : ℝ) * (U * V + W) at hgap
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hb : 0 < b := by
    dsimp [b]
    exact_mod_cast hB
  have hc0 : 0 ≤ c := by
    dsimp [c]
    positivity
  have hc : c = d * b - a := by
    dsimp [c, d, b, a]
    simp only [Nat.cast_sub hstop.le, Nat.cast_mul]
  have hab : 3 ≤ a * b := by
    dsimp [a, b]
    exact_mod_cast (show 3 ≤ A * B by omega)
  have hbc : 3 ≤ b * c := by
    dsimp [b, c]
    exact_mod_cast
      (show 3 ≤ B * (D * B - A) by omega)
  have htmp : 0 ≤ (2 * a * c - 3 * d) * b := by
    have h1 := mul_le_mul_of_nonneg_right hab hc0
    have h2 := mul_le_mul_of_nonneg_right hbc ha
    have he : 3 * c = 3 * d * b - 3 * a := by
      rw [hc]
      ring
    nlinarith only [h1, h2, he]
  have htmp2 : 0 ≤ 2 * a * c - 3 * d := by
    by_contra! hh
    exact (not_lt_of_ge htmp)
      (mul_neg_of_neg_of_pos hh hb)
  have hF : 3 * U ≤ 2 * a * (b * U - a) := by
    have hm :=
      mul_nonneg
        (show 0 ≤ 2 * a * b - 3 by linarith only [hab])
        (sub_nonneg.mpr hU)
    have heq : 2 * a * c = 2 * a * (d * b - a) := by
      rw [hc]
    nlinarith only [hm, htmp2, heq]
  have hS : 3 ≤ 2 * b * (b * U - a) := by
    have hh := mul_le_mul_of_nonneg_left hU hb.le
    have hdiff : c ≤ b * U - a := by
      nlinarith only [hh, hc]
    have hu := mul_le_mul_of_nonneg_left hdiff hb.le
    nlinarith only [hu, hbc]
  have hweighted :
      3 * (U * V + W) ≤
        2 * (a * V + b * W) * (b * U - a) := by
    nlinarith only
      [mul_le_mul_of_nonneg_right hF hV.le,
       mul_le_mul_of_nonneg_right hS hW]
  have hpos : 0 < U * V + W :=
    add_pos_of_pos_of_nonneg (mul_pos hUp hV) hW
  nlinarith only [hweighted, hpos, hgap]

private def Rep (x : ℝ) (p : ℤ) (q : ℕ) : Prop :=
  ∃ (i a : ℕ) (b : ℤ),
    a * b.natAbs ≤ 2 ∧
    p = (a : ℤ) * P x (i + 2) +
      b * P x (i + 1) ∧
    (q : ℤ) = (a : ℤ) * Q x (i + 2) +
      b * Q x (i + 1)

set_option maxHeartbeats 2000000 in
private theorem descend (fuel : ℕ)
    (x : ℝ) (hx : Irrational x)
    (p : ℤ) (q : ℕ)
    (hq : 3 ≤ q)
    (herr :
      (q : ℝ) * |(q : ℝ) * x - (p : ℝ)| <
        (11 / 10 : ℝ))
    (i A B : ℕ)
    (budget : A + B ≤ fuel)
    (hp :
      p = (A : ℤ) * P x (i + 1) +
        (B : ℤ) * P x i)
    (hqr :
      (q : ℤ) = (A : ℤ) * Q x (i + 1) +
        (B : ℤ) * Q x i) :
    Rep x p q := by
  induction fuel generalizing i A B with
  | zero =>
    have hA : A = 0 := by omega
    have hB : B = 0 := by omega
    simp [hA, hB] at hqr
    omega
  | succ fuel ih =>
    by_cases hB : B = 0
    · refine ⟨i, 0, (A : ℤ), by simp, ?_, ?_⟩
      · simpa [hB] using hp
      · simpa [hB] using hqr
    have hBp : 0 < B := by omega
    let U := T x (i + 1)
    let D : ℕ := (⌊U⌋ : ℤ).toNat
    have hU : 1 < U := T_gt x hx i
    have hfloor : (1 : ℤ) ≤ ⌊U⌋ :=
      Int.le_floor.mpr (by simpa using hU.le)
    have hDcast : (D : ℤ) = ⌊U⌋ :=
      Int.toNat_of_nonneg (by omega)
    have hD : 1 ≤ D := by omega
    have hDU : (D : ℝ) ≤ U := by
      have hc : (D : ℝ) = (⌊U⌋ : ℝ) := by
        exact_mod_cast hDcast
      rw [hc]
      exact Int.floor_le U
    obtain ⟨hrecP, hrecQ⟩ := recurrence x i
    change P x (i + 2) =
      ⌊U⌋ * P x (i + 1) + P x i at hrecP
    change Q x (i + 2) =
      ⌊U⌋ * Q x (i + 1) + Q x i at hrecQ
    rw [← hDcast] at hrecP hrecQ
    by_cases hstop : A < D * B
    · have hs : (A : ℝ) < (D : ℝ) * (B : ℝ) := by
        exact_mod_cast hstop
      have hBr : (0 : ℝ) < (B : ℝ) := by
        exact_mod_cast hBp
      have hBT : 0 < (B : ℝ) * U - (A : ℝ) := by
        have hh := mul_le_mul_of_nonneg_right hDU hBr.le
        nlinarith only [hs, hh]
      have hQp : (0 : ℝ) < (Q x (i + 1) : ℝ) := by
        exact_mod_cast Q_pos x hx i
      have hQn : (0 : ℝ) ≤ (Q x i : ℝ) := by
        exact_mod_cast Q_nonneg x hx i
      let L : ℝ :=
        U * (Q x (i + 1) : ℝ) + (Q x i : ℝ)
      have hL : 0 < L :=
        add_pos_of_pos_of_nonneg
          (mul_pos (by linarith only [hU]) hQp) hQn
      have hrel :
          x * L =
            U * (P x (i + 1) : ℝ) +
              (P x i : ℝ) :=
        x_relation x hx i
      have hpR :
          (p : ℝ) =
            (A : ℝ) * (P x (i + 1) : ℝ) +
              (B : ℝ) * (P x i : ℝ) := by
        exact_mod_cast hp
      have hqR :
          (q : ℝ) =
            (A : ℝ) * (Q x (i + 1) : ℝ) +
              (B : ℝ) * (Q x i : ℝ) := by
        exact_mod_cast hqr
      have hcross :
          ((q : ℝ) * x - (p : ℝ)) * L =
            ((B : ℝ) * U - (A : ℝ)) *
              ((P x (i + 1) : ℝ) * (Q x i : ℝ) -
                (P x i : ℝ) * (Q x (i + 1) : ℝ)) := by
        rw [hpR, hqR]
        dsimp [L] at hrel ⊢
        linear_combination
          ((A : ℝ) * (Q x (i + 1) : ℝ) +
            (B : ℝ) * (Q x i : ℝ)) * hrel
      have habs := congrArg abs hcross
      have hdet := det_abs x i
      simp only [abs_mul, abs_of_pos hL,
        abs_of_pos hBT, hdet, mul_one] at habs
      have hbound := mul_lt_mul_of_pos_right herr hL
      have hgap :
          ((A : ℝ) * (Q x (i + 1) : ℝ) +
            (B : ℝ) * (Q x i : ℝ)) *
            ((B : ℝ) * U - (A : ℝ)) <
          (11 / 10 : ℝ) *
            (U * (Q x (i + 1) : ℝ) + (Q x i : ℝ)) := by
        calc
          _ = (q : ℝ) * ((B : ℝ) * U - (A : ℝ)) := by
            rw [← hqR]
          _ = ((q : ℝ) * |(q : ℝ) * x - (p : ℝ)|) *
                L := by
            rw [mul_assoc, habs]
          _ < _ := hbound
      rcases small_product A B D U
          (Q x (i + 1) : ℝ) (Q x i : ℝ)
          hBp hstop hDU (by linarith only [hU])
          hQp hQn hgap with hAB | hBC
      · cases i with
        | zero =>
          have hqa : q = A := by
            have hh : (q : ℤ) = (A : ℤ) := by
              simpa [P_succ, Q_succ, P_zero, Q_zero]
                using hqr
            exact_mod_cast hh
          have hmul : A ≤ A * B := by
            calc
              A = A * 1 := by simp
              _ ≤ A * B :=
                Nat.mul_le_mul_left A (by omega)
          omega
        | succ i =>
          refine ⟨i, A, (B : ℤ), by simpa using hAB,
            ?_, ?_⟩
          · exact hp
          · exact hqr
      · have hsub :
            ((D * B - A : ℕ) : ℤ) =
              (D : ℤ) * (B : ℤ) - (A : ℤ) := by
          push_cast [Nat.cast_sub hstop.le] <;> rfl
        refine ⟨i, B, -((D * B - A : ℕ) : ℤ),
          by simpa using hBC, ?_, ?_⟩
        · rw [hp, hrecP, hsub]
          ring
        · rw [hqr, hrecQ, hsub]
          ring
    · have hle : D * B ≤ A := by omega
      have hmul : B ≤ D * B := by
        simpa using Nat.mul_le_mul_right B hD
      have hsub :
          ((A - D * B : ℕ) : ℤ) =
            (A : ℤ) - (D : ℤ) * (B : ℤ) := by
        push_cast [Nat.cast_sub hle] <;> rfl
      apply ih (i + 1) B (A - D * B) (by omega)
      · rw [hp, hrecP, hsub]
        ring
      · rw [hqr, hrecQ, hsub]
        ring

set_option maxHeartbeats 1000000 in
theorem fixed_approximation
    (x : ℝ) (r : ℚ)
    (hx : Irrational x)
    (hq : 3 ≤ r.den)
    (happ :
      |x - (r : ℝ)| <
        (11 / 10 : ℝ) / (r.den : ℝ)^2) :
    ∃ (i a : ℕ) (b : ℤ),
      a * b.natAbs ≤ 2 ∧
      r.num =
        (a : ℤ) * (Real.convergent x (i + 1)).num +
          b * (Real.convergent x i).num ∧
      (r.den : ℤ) =
        (a : ℤ) *
          ((Real.convergent x (i + 1)).den : ℤ) +
          b * ((Real.convergent x i).den : ℤ) := by
  have hqpos : (0 : ℝ) < (r.den : ℝ) := by
    exact_mod_cast (show 0 < r.den by omega)
  have hR : (r : ℝ) =
      (r.num : ℝ) / (r.den : ℝ) :=
    Rat.cast_def r
  have hEq :
      (r.den : ℝ) * x - (r.num : ℝ) =
        (r.den : ℝ) * (x - (r : ℝ)) := by
    rw [hR]
    field_simp [hqpos.ne']
  have herr :
      (r.den : ℝ) *
        |(r.den : ℝ) * x - (r.num : ℝ)| <
        (11 / 10 : ℝ) := by
    rw [hEq, abs_mul, abs_of_pos hqpos]
    have hh :=
      (lt_div_iff₀ (sq_pos_of_pos hqpos)).mp happ
    nlinarith only [hh]
  let d : ℤ := r.num - ⌊x⌋ * (r.den : ℤ)
  have hd : 0 ≤ d := by
    by_contra! hn
    have hdneg : d ≤ -1 := by omega
    have hnegR : (d : ℝ) ≤ -1 := by
      exact_mod_cast hdneg
    dsimp [d] at hnegR
    push_cast at hnegR
    have hfloor :=
      mul_le_mul_of_nonneg_left (Int.floor_le x) hqpos.le
    have hdiff :
        (1 : ℝ) ≤
          (r.den : ℝ) * x - (r.num : ℝ) := by
      nlinarith only [hnegR, hfloor]
    have habs := hdiff.trans (le_abs_self _)
    have hmul := mul_le_mul_of_nonneg_left habs hqpos.le
    have hq3 : (3 : ℝ) ≤ (r.den : ℝ) := by
      exact_mod_cast hq
    nlinarith only [herr, hmul, hq3]
  let B : ℕ := d.toNat
  have hBcast : (B : ℤ) = d :=
    Int.toNat_of_nonneg hd
  have hp0 :
      r.num =
        (r.den : ℤ) * P x 1 + (B : ℤ) * P x 0 := by
    rw [hBcast]
    simp [P_succ, P_zero, Q_zero, d] <;> ring
  have hq0 :
      (r.den : ℤ) =
        (r.den : ℤ) * Q x 1 + (B : ℤ) * Q x 0 := by
    simp [Q_succ, P_zero, Q_zero]
  obtain ⟨i, a, b, hab, hp, hqr⟩ :=
    descend (r.den + B) x hx r.num r.den hq herr
      0 r.den B (by omega) hp0 hq0
  obtain ⟨hp1, hq1⟩ := conv_eq (i + 1) x hx
  obtain ⟨hp2, hq2⟩ := conv_eq i x hx
  refine ⟨i, a, b, hab, ?_, ?_⟩
  · simpa only [hp1, hp2] using hp
  · simpa only [hq1, hq2] using hqr

end WorleyFixed

theorem OMA.solution : OMA.R_OeisA11545_conjecture2_R2.H1 := by
  intro x r hx hr hq happ
  exact WorleyFixed.fixed_approximation x r hx hq happ
