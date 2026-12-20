import OMAStatements.S_mo_353604
import Mathlib

namespace OMA.P353604

open OMA.S_mo_353604 Set

theorem monoOn {a b : ℝ} {f f' : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
  · exact fun x hx => (h x hx).continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact (h x (Ioo_subset_Icc_self hx)).mono Ioo_subset_Icc_self
  · intro x hx
    rw [interior_Icc] at hx
    exact h0 x (Ioo_subset_Icc_self hx)

theorem constOn {a b : ℝ} {f f' : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (h0 : ∀ x ∈ Icc a b, f' x = 0) (hab : a ≤ b) : ∀ x ∈ Icc a b, f x = f a := by
  have m1 := monoOn h (fun x hx => (h0 x hx).ge)
  have m2 := monoOn (f := fun x => -f x) (f' := fun x => -f' x)
    (fun x hx => (h x hx).neg) (fun x hx => by simp [h0 x hx])
  intro x hx
  have ha : a ∈ Icc a b := ⟨le_refl a, hab⟩
  have e1 := m1 ha hx hx.1
  have e2 := m2 ha hx hx.1
  simp only at e2
  linarith

/-- if `v` vanishes on the interval then `y` is constant there -/
theorem y_const {a b : ℝ} {p y v : ℝ → ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt y (v x / p x) (Icc a b) x ∧
      HasDerivWithinAt v (g x) (Icc a b) x)
    (hv : ∀ x ∈ Icc a b, v x = 0) : ∀ x ∈ Icc a b, y x = y a :=
  constOn (fun x hx => (hd x hx).1) (fun x hx => by rw [hv x hx, zero_div]) hab

theorem dir_pos (a b A c : ℝ) (p q w : ℝ → ℝ) (hab : a < b) (hA : 0 < A)
    (hpqw : ∀ x ∈ Icc a b, 0 < w x ∧ p x * w x = A ∧ q x = c * w x) (L : ℝ)
    (hE : Eigen p q w a b L true) : 0 < c + L := by
  obtain ⟨y, v, ⟨x0, hx0, hy0⟩, hd, hbc⟩ := hE
  simp only [if_true] at hbc
  by_contra hneg
  push Not at hneg
  have hp : ∀ x ∈ Icc a b, p x = A / w x := by
    intro x hx
    obtain ⟨hw, hpw, _⟩ := hpqw x hx
    field_simp
    linarith
  let g' : ℝ → ℝ := fun x => v x / p x * v x + y x * (-(q x + L * w x) * y x)
  have hg : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x => y x * v x) (g' x) (Icc a b) x :=
    fun x hx => (hd x hx).1.mul (hd x hx).2
  have hg0 : ∀ x ∈ Icc a b, 0 ≤ g' x := by
    intro x hx
    obtain ⟨hw, _, hq⟩ := hpqw x hx
    simp only [g']
    rw [hp x hx, hq]
    have e : v x / (A / w x) * v x + y x * (-(c * w x + L * w x) * y x) =
        w x * (v x ^ 2 / A + (-(c + L)) * y x ^ 2) := by
      field_simp
    rw [e]
    apply mul_nonneg hw.le
    have : 0 ≤ v x ^ 2 / A := by positivity
    have : 0 ≤ (-(c + L)) * y x ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hmono := monoOn hg hg0
  have ha : a ∈ Icc a b := ⟨le_refl a, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_refl b⟩
  have hzero : ∀ x ∈ Icc a b, y x * v x = 0 := by
    intro x hx
    have h1 := hmono ha hx hx.1
    have h2 := hmono hx hb hx.2
    simp only [hbc.1, hbc.2, zero_mul] at h1 h2
    linarith
  have hv : ∀ x ∈ Icc a b, v x = 0 := by
    intro x hx
    have hz : HasDerivWithinAt (fun x => y x * v x) 0 (Icc a b) x :=
      (hasDerivWithinAt_const x (Icc a b) (0:ℝ)).congr_of_mem (fun z hz => hzero z hz) hx
    have heq := UniqueDiffWithinAt.eq_deriv (Icc a b) (uniqueDiffOn_Icc hab x hx) (hg x hx) hz
    obtain ⟨hw, _, hq⟩ := hpqw x hx
    simp only [g'] at heq
    rw [hp x hx, hq] at heq
    have e : v x / (A / w x) * v x + y x * (-(c * w x + L * w x) * y x) =
        w x * (v x ^ 2 / A + (-(c + L)) * y x ^ 2) := by
      field_simp
    rw [e] at heq
    have h3 : v x ^ 2 / A + (-(c + L)) * y x ^ 2 = 0 := by
      rcases mul_eq_zero.mp heq with h | h
      · linarith
      · exact h
    have h4 : 0 ≤ (-(c + L)) * y x ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h5 : v x ^ 2 / A = 0 := by
      have : 0 ≤ v x ^ 2 / A := by positivity
      linarith
    have : v x ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp h5 with h | h
      · exact h
      · linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have hy := y_const hab.le hd hv x0 hx0
  rw [hbc.1] at hy
  exact hy0 hy

theorem dir_to_neu (a b A c : ℝ) (p q w : ℝ → ℝ) (hab : a < b) (hA : 0 < A)
    (hpqw : ∀ x ∈ Icc a b, 0 < w x ∧ p x * w x = A ∧ q x = c * w x) (L : ℝ)
    (hE : Eigen p q w a b L true) : Eigen p q w a b L false := by
  have hcL := dir_pos a b A c p q w hab hA hpqw L hE
  obtain ⟨y, v, ⟨x0, hx0, hy0⟩, hd, hbc⟩ := hE
  simp only [if_true] at hbc
  set κ := Real.sqrt ((c + L) / A) with hκ
  have hκpos : 0 < κ := Real.sqrt_pos.2 (div_pos hcL hA)
  have hκ2 : κ ^ 2 = (c + L) / A := Real.sq_sqrt (div_pos hcL hA).le
  have hκA : κ * A ≠ 0 := (mul_pos hκpos hA).ne'
  have hp : ∀ x ∈ Icc a b, p x = A / w x := by
    intro x hx
    obtain ⟨hw, hpw, _⟩ := hpqw x hx
    field_simp
    linarith
  refine ⟨fun x => -v x / (κ * A), fun x => κ * A * y x, ?_, fun x hx => ⟨?_, ?_⟩, ?_⟩
  · by_contra hc
    push Not at hc
    have hv : ∀ x ∈ Icc a b, v x = 0 := by
      intro x hx
      have := hc x hx
      rw [div_eq_zero_iff] at this
      rcases this with h | h
      · linarith
      · exact absurd h hκA
    have hy := y_const hab.le hd hv x0 hx0
    rw [hbc.1] at hy
    exact hy0 hy
  · obtain ⟨hw, _, hq⟩ := hpqw x hx
    refine ((hd x hx).2.neg.div_const (κ * A)).congr_deriv ?_
    rw [hp x hx, hq]
    field_simp
    have : c + L = κ ^ 2 * A := by rw [hκ2]; field_simp
    rw [this]
    ring
  · obtain ⟨hw, _, hq⟩ := hpqw x hx
    refine ((hd x hx).1.const_mul (κ * A)).congr_deriv ?_
    rw [hp x hx, hq]
    field_simp
    have : c + L = κ ^ 2 * A := by rw [hκ2]; field_simp
    rw [this]
    ring
  · simp only [Bool.false_eq_true, if_false]
    rw [hbc.1, hbc.2]
    simp

theorem neu_base (a b A c : ℝ) (p q w : ℝ → ℝ) (hab : a < b)
    (hpqw : ∀ x ∈ Icc a b, 0 < w x ∧ p x * w x = A ∧ q x = c * w x) :
    Eigen p q w a b (-c) false := by
  refine ⟨fun _ => 1, fun _ => 0, ⟨a, ⟨le_refl a, hab.le⟩, one_ne_zero⟩,
    fun x hx => ⟨?_, ?_⟩, ?_⟩
  · rw [zero_div]; exact hasDerivWithinAt_const _ _ _
  · obtain ⟨_, _, hq⟩ := hpqw x hx
    have : -(q x + -c * w x) * 1 = 0 := by rw [hq]; ring
    rw [this]; exact hasDerivWithinAt_const _ _ _
  · simp

end OMA.P353604

open OMA.S_mo_353604 OMA.P353604 in
theorem OMA.solution : type_of% @OMA.S_mo_353604.main := by
  intro a b A c p q w hab hA hc hpqw D N hD hN hD0 hDe hNe i
  have hDN : ∀ j, ∃ k, N k = D j := by
    intro j
    have h1 : Eigen p q w a b (D j) true := (hDe (D j)).2 ⟨j, rfl⟩
    exact (hNe (D j)).1 (dir_to_neu a b A c p q w hab hA hpqw (D j) h1)
  obtain ⟨m, hm⟩ : ∃ m, N m = -c := (hNe (-c)).1 (neu_base a b A c p q w hab hpqw)
  have hpos : ∀ j, -c < D j := by
    intro j
    have := dir_pos a b A c p q w hab hA hpqw (D j) ((hDe (D j)).2 ⟨j, rfl⟩)
    linarith
  induction i with
  | zero =>
    obtain ⟨k, hk⟩ := hDN 0
    have : m < k := by
      apply hN.lt_iff_lt.mp
      rw [hm, hk]; exact hpos 0
    calc N (0+1) ≤ N k := hN.monotone (by omega)
      _ = D 0 := hk
  | succ j ih =>
    obtain ⟨k, hk⟩ := hDN (j+1)
    have h1 : N (j+1) < N k := by
      rw [hk]; exact lt_of_le_of_lt ih (hD (Nat.lt_succ_self j))
    have h2 : j + 1 < k := hN.lt_iff_lt.mp h1
    calc N (j+1+1) ≤ N k := hN.monotone (by omega)
      _ = D (j+1) := hk
