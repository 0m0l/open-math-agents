import OMAStatements.S_mo_393373
import Mathlib

namespace OMA.P_mo_393373

open OMA.S_mo_393373

lemma irr {r : ℝ} (hr : Irrational r) (p : ℤ) (q : ℕ) (hq : 1 ≤ q) : (q : ℝ) * r - p ≠ 0 := by
  intro h
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine hr ⟨(p : ℚ) / q, ?_⟩
  push_cast
  rw [div_eq_iff hq0]
  linarith

lemma alpha_eq (r : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    alpha r m = |(m : ℝ) * r - round ((m : ℝ) * r)| / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold alpha
  rw [mul_comm r (m : ℝ)]
  have : r - (round ((m : ℝ) * r) : ℝ) / m = ((m : ℝ) * r - round ((m : ℝ) * r)) / m := by
    field_simp
  rw [this, abs_div, abs_of_pos hm0]

lemma alpha_le (r : ℝ) (m : ℕ) (hm : 1 ≤ m) (z : ℤ) :
    alpha r m ≤ |(m : ℝ) * r - z| / m := by
  rw [alpha_eq r m hm]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  exact div_le_div_of_nonneg_right (round_le _ z) hm0.le

lemma alpha_pos {r : ℝ} (hr : Irrational r) (m : ℕ) (hm : 1 ≤ m) : 0 < alpha r m := by
  rw [alpha_eq r m hm]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  exact div_pos (abs_pos.2 (irr hr _ m hm)) hm0

lemma alpha_small (r : ℝ) (m : ℕ) (hm : 1 ≤ m) : alpha r m ≤ 1 / 2 / m := by
  rw [alpha_eq r m hm]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  exact div_le_div_of_nonneg_right (abs_sub_round _) hm0.le

lemma exists_better {r : ℝ} (hr : Irrational r) (c : ℕ) (hc : 1 ≤ c) :
    ∃ m : ℕ, c ≤ m ∧ alpha r m < alpha r c := by
  have he := alpha_pos hr c hc
  refine ⟨c + ⌈1 / alpha r c⌉₊, Nat.le_add_right _ _, ?_⟩
  have hm1 : 1 ≤ c + ⌈1 / alpha r c⌉₊ := by omega
  have hm0 : (0 : ℝ) < ((c + ⌈1 / alpha r c⌉₊ : ℕ) : ℝ) := by exact_mod_cast hm1
  have h1 : 1 / alpha r c ≤ ((c + ⌈1 / alpha r c⌉₊ : ℕ) : ℝ) := by
    have := Nat.le_ceil (1 / alpha r c)
    push_cast
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    linarith
  rw [div_le_iff₀ he] at h1
  refine lt_of_le_of_lt (alpha_small r _ hm1) ?_
  rw [div_lt_iff₀ hm0]
  linarith

lemma appr_zero (r : ℝ) : appr r 0 = 1 := rfl

lemma appr_succ (r : ℝ) (k : ℕ) :
    appr r (k + 1) = sInf {m : ℕ | appr r k ≤ m ∧ alpha r m < alpha r (appr r k)} := rfl

lemma appr_pos {r : ℝ} (hr : Irrational r) : ∀ k, 1 ≤ appr r k := by
  intro k
  induction k with
  | zero => rw [appr_zero]
  | succ k ih =>
    have hne : {m : ℕ | appr r k ≤ m ∧ alpha r m < alpha r (appr r k)}.Nonempty :=
      exists_better hr _ ih
    have := Nat.sInf_mem hne
    rw [← appr_succ] at this
    exact ih.trans this.1

lemma appr_mem {r : ℝ} (hr : Irrational r) (k : ℕ) :
    appr r k ≤ appr r (k + 1) ∧ alpha r (appr r (k + 1)) < alpha r (appr r k) := by
  have hne : {m : ℕ | appr r k ≤ m ∧ alpha r m < alpha r (appr r k)}.Nonempty :=
    exists_better hr _ (appr_pos hr k)
  have := Nat.sInf_mem hne
  rw [← appr_succ] at this
  exact this

lemma appr_lt {r : ℝ} (hr : Irrational r) (k : ℕ) : appr r k < appr r (k + 1) := by
  have h := appr_mem hr k
  rcases lt_or_eq_of_le h.1 with h1 | h1
  · exact h1
  · exfalso
    have h2 := h.2
    rw [← h1] at h2
    exact lt_irrefl _ h2

lemma appr_mono {r : ℝ} (hr : Irrational r) : StrictMono (appr r) :=
  strictMono_nat_of_lt_succ (appr_lt hr)

lemma appr_ge {r : ℝ} (hr : Irrational r) : ∀ k, k + 1 ≤ appr r k := by
  intro k
  induction k with
  | zero => rw [appr_zero]
  | succ k ih =>
    have := appr_lt hr k
    omega

lemma appr_min (r : ℝ) (k m : ℕ) (h1 : appr r k ≤ m) (h2 : alpha r m < alpha r (appr r k)) :
    appr r (k + 1) ≤ m := by
  rw [appr_succ]
  exact Nat.sInf_le ⟨h1, h2⟩

lemma record {r : ℝ} (hr : Irrational r) (d : ℕ) (hd : 1 ≤ d)
    (hrec : ∀ m : ℕ, 1 ≤ m → m < d → alpha r d < alpha r m) : ∃ n, appr r n = d := by
  by_contra hne
  push_neg at hne
  have hall : ∀ n, appr r n < d := by
    intro n
    induction n with
    | zero =>
      have h0 := appr_zero r
      have := hne 0
      omega
    | succ n ih =>
      have h1 := appr_min r n d ih.le (hrec _ (appr_pos hr n) ih)
      have := hne (n + 1)
      omega
  have h1 := hall d
  have h2 := appr_ge hr d
  omega

lemma abs_sign (s : ℤ) (hs : s = 1 ∨ s = -1) : |(s : ℝ)| = 1 := by
  rcases hs with rfl | rfl <;> simp

/-- A fraction p/q which, together with a Farey neighbour on the other side of r,
encloses r and is the closer of the two, has a record denominator. -/
lemma RL {r : ℝ} (hr : Irrational r) (s p p' : ℤ) (q q' : ℕ) (hq : 1 ≤ q)
    (hu : 0 < (s : ℝ) * (q * r - p))
    (hdet : s * (p' * q - p * q') = 1) (hs : s = 1 ∨ s = -1)
    (hclose : (s : ℝ) * (q * r - p) * q' < (s : ℝ) * (p' - q' * r) * q) :
    ∃ n, appr r n = q := by
  apply record hr q hq
  intro m hm1 hmq
  by_contra hcon
  push_neg at hcon
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hq'0 : (0 : ℝ) ≤ q' := Nat.cast_nonneg q'
  have habs : |(q : ℝ) * r - p| = (s : ℝ) * (q * r - p) := by
    rw [← abs_of_pos hu, abs_mul, abs_sign s hs, one_mul]
  have h1 : alpha r q ≤ (s : ℝ) * (q * r - p) / q := by
    have := alpha_le r q hq p
    rw [habs] at this
    exact this
  have h2 := alpha_eq r m hm1
  set z : ℤ := round ((m : ℝ) * r) with hz
  set T : ℝ := |(m : ℝ) * r - z| with hT
  have hTq : T * q ≤ (s : ℝ) * (q * r - p) * m := by
    have : T / m ≤ (s : ℝ) * (q * r - p) / q := by
      rw [← h2]
      exact hcon.trans h1
    rwa [div_le_div_iff₀ hm0 hq0] at this
  have hst : |(s : ℝ) * ((m : ℝ) * r - z)| = T := by
    rw [abs_mul, abs_sign s hs, one_mul]
  have hst2 := abs_le.1 hst.le
  -- the two integer coefficients
  have hE : (0 : ℝ) < ((s * (p' * m - z * q') : ℤ) : ℝ) := by
    have e : ((s * (p' * m - z * q') : ℤ) : ℝ) =
        m * ((s : ℝ) * (p' - q' * r)) + q' * ((s : ℝ) * ((m : ℝ) * r - z)) := by
      push_cast
      ring
    rw [e]
    have a1 : (q' : ℝ) * (-T) ≤ q' * ((s : ℝ) * ((m : ℝ) * r - z)) :=
      mul_le_mul_of_nonneg_left hst2.1 hq'0
    have a2 : (q' : ℝ) * (T * q) ≤ q' * ((s : ℝ) * (q * r - p) * m) :=
      mul_le_mul_of_nonneg_left hTq hq'0
    have a3 : (s : ℝ) * (q * r - p) * q' * m < (s : ℝ) * (p' - q' * r) * q * m :=
      mul_lt_mul_of_pos_right hclose hm0
    have a4 : (q' : ℝ) * T * q < m * ((s : ℝ) * (p' - q' * r)) * q := by nlinarith
    have a5 : (q' : ℝ) * T < m * ((s : ℝ) * (p' - q' * r)) := lt_of_mul_lt_mul_right a4 hq0.le
    linarith
  have hF : (0 : ℝ) ≤ ((s * (z * q - p * m) : ℤ) : ℝ) := by
    have e : ((s * (z * q - p * m) : ℤ) : ℝ) =
        m * ((s : ℝ) * (q * r - p)) - q * ((s : ℝ) * ((m : ℝ) * r - z)) := by
      push_cast
      ring
    rw [e]
    have a1 : (q : ℝ) * ((s : ℝ) * ((m : ℝ) * r - z)) ≤ q * T :=
      mul_le_mul_of_nonneg_left hst2.2 hq0.le
    linarith
  have hE' : 1 ≤ s * (p' * m - z * q') := by
    have : (0 : ℤ) < s * (p' * m - z * q') := by exact_mod_cast hE
    omega
  have hF' : 0 ≤ s * (z * q - p * m) := by exact_mod_cast hF
  have hid : (m : ℤ) = q * (s * (p' * m - z * q')) + q' * (s * (z * q - p * m)) := by
    linear_combination (-(m : ℤ)) * hdet
  have b1 : (q : ℤ) * 1 ≤ q * (s * (p' * m - z * q')) :=
    mul_le_mul_of_nonneg_left hE' (Int.natCast_nonneg q)
  have b2 : (0 : ℤ) ≤ q' * (s * (z * q - p * m)) := mul_nonneg (Int.natCast_nonneg q') hF'
  have b3 : (m : ℤ) < q := by exact_mod_cast hmq
  linarith

/-- the state of the walk at a record index n -/
def St (r : ℝ) (n : ℕ) : Prop :=
  ∃ (s P P' : ℤ) (Q Q' : ℕ), (s = 1 ∨ s = -1) ∧ 1 ≤ Q ∧ 1 ≤ Q' ∧ Q' ≤ Q ∧
    0 < (s : ℝ) * (Q * r - P) ∧ (s : ℝ) * (Q * r - P) < (s : ℝ) * (P' - Q' * r) ∧
    s * (P' * Q - P * Q') = 1 ∧ appr r n = Q ∧ Q ≤ 4 ^ n

lemma pw : ∀ K : ℕ, 1 ≤ K → 2 * K + 2 ≤ 4 ^ K := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    rw [pow_succ]
    omega

lemma step {r : ℝ} (hr : Irrational r) (n : ℕ) (h : St r n) : ∃ n', n < n' ∧ St r n' := by
  obtain ⟨s, P, P', Q, Q', hs, hQ, hQ', hQQ, hx, hyx, hdet, han, hb⟩ := h
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (s : ℝ) * (Q * r - P) := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = (s : ℝ) * (P' - Q' * r) := ⟨_, rfl⟩
  rw [← hxdef] at hx hyx
  rw [← hydef] at hyx
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQ'0 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg Q'
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = ⌊y / x⌋₊ := ⟨_, rfl⟩
  have hJ1 : 1 ≤ J := by
    rw [hJdef]
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hx]
    linarith
  have hJle : (J : ℝ) * x ≤ y := by
    have := Nat.floor_le (div_nonneg (hx.trans hyx).le hx.le)
    rw [← hJdef] at this
    rwa [le_div_iff₀ hx] at this
  have hJlt : y < ((J : ℝ) + 1) * x := by
    have := Nat.lt_floor_add_one (y / x)
    rw [← hJdef] at this
    rwa [div_lt_iff₀ hx] at this
  have ew : ∀ j : ℕ, (((-s : ℤ)) : ℝ) * (((Q' + j * Q : ℕ) : ℝ) * r - ((P' + j * P : ℤ) : ℝ))
      = y - j * x := by
    intro j
    rw [hxdef, hydef]
    push_cast
    ring
  have ev : (((-s : ℤ)) : ℝ) * ((P : ℝ) - (Q : ℝ) * r) = x := by
    rw [hxdef]
    push_cast
    ring
  have hs0 : (((-s : ℤ)) : ℝ) ≠ 0 := by
    rcases hs with rfl | rfl <;> norm_num
  have hwJ : 0 < y - J * x := by
    have h1 : y - J * x ≠ 0 := by
      rw [← ew J]
      exact mul_ne_zero hs0 (irr hr _ _ (Nat.le_add_right_of_le hQ'))
    have h2 : 0 ≤ y - J * x := by linarith
    exact lt_of_le_of_ne h2 (Ne.symm h1)
  have edet : ∀ j : ℕ, (-s) * (P * ((Q' + j * Q : ℕ) : ℤ) - (P' + j * P) * Q) = 1 := by
    intro j
    push_cast
    linear_combination hdet
  have hrec : ∀ j : ℕ, J + 1 ≤ 2 * j → j ≤ J → ∃ m, appr r m = Q' + j * Q := by
    intro j h1 h2
    have hjJ : (j : ℝ) ≤ J := by exact_mod_cast h2
    have hJj : (J : ℝ) + 1 ≤ 2 * j := by exact_mod_cast h1
    have c1 : (j : ℝ) * x ≤ J * x := mul_le_mul_of_nonneg_right hjJ hx.le
    have c2 : ((J : ℝ) + 1) * x ≤ 2 * j * x := mul_le_mul_of_nonneg_right hJj hx.le
    refine RL hr (-s) (P' + j * P) P (Q' + j * Q) Q (Nat.le_add_right_of_le hQ') ?_
      (edet j) (by omega) ?_
    · rw [ew j]
      linarith
    · rw [ew j, ev]
      have c3 : y - j * x < j * x := by linarith
      have c4 : (y - j * x) * Q < j * x * Q := mul_lt_mul_of_pos_right c3 hQ0
      have c5 : 0 ≤ x * Q' := mul_nonneg hx.le hQ'0
      push_cast
      nlinarith
  obtain ⟨j1, hj1a, hj1b, hj1c⟩ : ∃ j1, J + 1 ≤ 2 * j1 ∧ j1 ≤ J ∧
      J + 1 ≤ 2 * (J - j1 + 1) + 2 := ⟨(J + 2) / 2, by omega, by omega, by omega⟩
  have hj11 : 1 ≤ j1 := by omega
  have idx : ∀ t, j1 + t ≤ J → ∃ m, appr r m = Q' + (j1 + t) * Q ∧ n + t + 1 ≤ m := by
    intro t
    induction t with
    | zero =>
      intro _
      obtain ⟨m, hm⟩ := hrec j1 hj1a hj1b
      refine ⟨m, hm, ?_⟩
      have h3 : appr r n < appr r m := by
        rw [han, hm]
        have : Q ≤ j1 * Q := Nat.le_mul_of_pos_left Q (by omega)
        omega
      have := (appr_mono hr).lt_iff_lt.1 h3
      omega
    | succ t ih =>
      intro h
      obtain ⟨m0, hm0, hm0'⟩ := ih (by omega)
      obtain ⟨m, hm⟩ := hrec (j1 + (t + 1)) (by omega) h
      refine ⟨m, hm, ?_⟩
      have h3 : appr r m0 < appr r m := by
        rw [hm0, hm]
        have : (j1 + (t + 1)) * Q = (j1 + t) * Q + Q := by ring
        omega
      have := (appr_mono hr).lt_iff_lt.1 h3
      omega
  obtain ⟨n', hn', hn'idx⟩ := idx (J - j1) (by omega)
  have hJ' : j1 + (J - j1) = J := by omega
  rw [hJ'] at hn'
  refine ⟨n', by omega, -s, P' + J * P, P, Q' + J * Q, Q, by omega,
    Nat.le_add_right_of_le hQ', hQ, le_add_left (Nat.le_mul_of_pos_left Q (by omega)),
    ?_, ?_, edet J, hn', ?_⟩
  · rw [ew J]
    exact hwJ
  · rw [ew J, ev]
    linarith
  · have e1 : (J + 1) * Q = J * Q + Q := by ring
    calc Q' + J * Q ≤ (J + 1) * Q := by omega
      _ ≤ (2 * (J - j1 + 1) + 2) * 4 ^ n := Nat.mul_le_mul hj1c hb
      _ ≤ 4 ^ (J - j1 + 1) * 4 ^ n := Nat.mul_le_mul_right _ (pw _ (by omega))
      _ = 4 ^ (J - j1 + 1 + n) := (pow_add 4 _ n).symm
      _ ≤ 4 ^ n' := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma init {r : ℝ} (hr : Irrational r) (h01 : r ∈ Set.Icc (0 : ℝ) 1) : St r 0 := by
  have h2 := irr hr 1 2 (by norm_num)
  have hne : r ≠ 1 / 2 := by
    intro h
    apply h2
    rw [h]
    norm_num
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h0 := irr hr 0 1 le_rfl
    have hr0 : 0 < r := by
      refine lt_of_le_of_ne h01.1 ?_
      intro h
      apply h0
      rw [← h]
      norm_num
    refine ⟨1, 0, 1, 1, 1, Or.inl rfl, le_rfl, le_rfl, le_rfl, ?_, ?_, by norm_num, rfl,
      by norm_num⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · have h1 := irr hr 1 1 le_rfl
    have hr1 : r < 1 := by
      refine lt_of_le_of_ne h01.2 ?_
      intro h
      apply h1
      rw [h]
      norm_num
    refine ⟨-1, 1, 0, 1, 1, Or.inr rfl, le_rfl, le_rfl, le_rfl, ?_, ?_, by norm_num, rfl,
      by norm_num⟩
    · push_cast
      linarith
    · push_cast
      linarith

lemma exists_state {r : ℝ} (hr : Irrational r) (h01 : r ∈ Set.Icc (0 : ℝ) 1) :
    ∀ N : ℕ, ∃ n, N ≤ n ∧ St r n := by
  intro N
  induction N with
  | zero => exact ⟨0, le_rfl, init hr h01⟩
  | succ N ih =>
    obtain ⟨n, hn, hst⟩ := ih
    obtain ⟨n', hlt, hst'⟩ := step hr n hst
    exact ⟨n', by omega, hst'⟩

end OMA.P_mo_393373

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393373.main) := by
  intro h
  obtain ⟨r, hr01, hirr, N, hN⟩ := h (fun k => 4 ^ k + 1)
  obtain ⟨n, hn, hst⟩ := OMA.P_mo_393373.exists_state hirr hr01 N
  obtain ⟨s, P, P', Q, Q', -, -, -, -, -, -, -, han, hb⟩ := hst
  have h1 : 4 ^ n + 1 ≤ OMA.S_mo_393373.appr r n := hN n hn
  rw [han] at h1
  exact Nat.not_succ_le_self _ (h1.trans hb)
