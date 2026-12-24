import OMAStatements.S_golombic_homogeneous_limit
import Mathlib

open Filter Set
open scoped Topology

namespace Golomb

lemma take_sum (c : ℕ) : ∀ (l : List ℕ) (k m : ℕ), m ≤ l.sum →
    (((l.zipIdx k).flatMap fun p => List.replicate p.1 (p.2 + c)).take m).sum + m
      = (k + c) * m + ∑ j ∈ Finset.range l.length, (m - (l.take j).sum)
  | [], k, m, h => by
    have : m = 0 := by simpa using h
    subst this; simp
  | a :: l, k, m, h => by
    have h' : m ≤ a + l.sum := by simpa using h
    have ih := take_sum c l (k + 1) (m - a) (by omega)
    rw [List.length_cons, Finset.sum_range_succ', List.zipIdx_cons, List.flatMap_cons,
      List.take_append, List.sum_append]
    simp only [List.length_replicate, List.take_replicate, List.sum_replicate,
      List.take_succ_cons, List.sum_cons, List.take_zero, List.sum_nil, smul_eq_mul, Nat.sub_zero]
    simp only [Nat.sub_sub] at ih
    rcases le_total m a with hm | hm
    · have h0 : m - a = 0 := by omega
      rw [h0] at ih ⊢
      rw [min_eq_left hm]
      have : ∀ j, m - (a + (l.take j).sum) = 0 := fun j => by omega
      simp [this]
      ring
    · rw [min_eq_right hm]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      simp only [Nat.add_sub_cancel_left] at ih ⊢
      nlinarith [ih]

lemma len_sum (c : ℕ) : ∀ (l : List ℕ) (k : ℕ),
    ((l.zipIdx k).flatMap fun p => List.replicate p.1 (p.2 + c)).length = l.sum
  | [], k => by simp
  | a :: l, k => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, len_sum c l (k + 1)]
    simp

structure Sys (L c : ℕ → ℕ) (S : ℕ → ℕ → ℕ) : Prop where
  mono : ∀ n, Monotone (S n)
  zero : ∀ n, S n 0 = 0
  top : ∀ n, S n (L n) = L (n + 1)
  step : ∀ n m, m ≤ L (n + 1) →
    S (n + 1) m + m = c n * m + ∑ j ∈ Finset.range (L n), (m - S n j)

variable {L c : ℕ → ℕ} {S : ℕ → ℕ → ℕ}

lemma Sys.convex (h : Sys L c S) (n j : ℕ) (hj : j ≤ L (n + 1)) :
    L (n + 1) * S (n + 1) j ≤ j * L (n + 2) := by
  have h1 := h.step n j hj
  have h2 := h.step n (L (n + 1)) le_rfl
  rw [h.top] at h2
  have h3 : L (n + 1) * ∑ i ∈ Finset.range (L n), (j - S n i)
      ≤ j * ∑ i ∈ Finset.range (L n), (L (n + 1) - S n i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Nat.mul_sub, Nat.mul_sub, mul_comm j (L (n + 1))]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hj) _
  have h4 : L (n + 1) * (S (n + 1) j + j) =
      L (n + 1) * (c n * j + ∑ i ∈ Finset.range (L n), (j - S n i)) := by rw [h1]
  have h5 : j * (L (n + 2) + L (n + 1)) =
      j * (c n * L (n + 1) + ∑ i ∈ Finset.range (L n), (L (n + 1) - S n i)) := by rw [← h2]
  nlinarith

lemma sum_aux (A : ℕ) : 2 * ∑ j ∈ Finset.range A, (A - j) = A * (A + 1) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    nlinarith

lemma Sys.growth (h : Sys L c S) (n : ℕ) :
    L (n + 1) * L (n + 2) ≤ 2 * L (n + 3) + L (n + 2) := by
  rcases Nat.eq_zero_or_pos (L (n + 1)) with h0 | h0
  · simp [h0]
  have h2 := h.step (n + 1) (L (n + 2)) le_rfl
  rw [h.top] at h2
  have h3 : (∑ j ∈ Finset.range (L (n + 1)), (L (n + 1) - j)) * L (n + 2) ≤
      L (n + 1) * ∑ j ∈ Finset.range (L (n + 1)), (L (n + 2) - S (n + 1) j) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [Nat.mul_sub, Nat.sub_mul]
    exact Nat.sub_le_sub_left (h.convex n i (Finset.mem_range.1 hi).le) _
  have h4 := sum_aux (L (n + 1))
  have h5 : L (n + 1) * ((L (n + 1) + 1) * L (n + 2)) ≤
      L (n + 1) * (2 * (L (n + 3) + L (n + 2))) := by
    have h6 : ∑ j ∈ Finset.range (L (n + 1)), (L (n + 2) - S (n + 1) j)
        ≤ L (n + 3) + L (n + 2) := by
      have : L (n + 1 + 1 + 1) = L (n + 3) := rfl
      have : L (n + 1 + 1) = L (n + 2) := rfl
      have := Nat.zero_le (c (n + 1) * L (n + 2))
      omega
    calc _ = (2 * ∑ j ∈ Finset.range (L (n + 1)), (L (n + 1) - j)) * L (n + 2) := by
            rw [h4]; ring
      _ ≤ 2 * (L (n + 1) * ∑ j ∈ Finset.range (L (n + 1)), (L (n + 2) - S (n + 1) j)) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left _ h3
      _ ≤ 2 * (L (n + 1) * (L (n + 3) + L (n + 2))) := by gcongr
      _ = _ := by ring
  have h6 := Nat.le_of_mul_le_mul_left h5 h0
  nlinarith

lemma Sys.pos (h : Sys L c S) (hu : ∀ B, ∃ n, B < L n) (n : ℕ) : 0 < L n := by
  by_contra h0
  have h0 : L n = 0 := by omega
  have h1 : ∀ i, L (n + i) = 0 := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih =>
      have := h.top (n + i)
      rw [ih, h.zero] at this
      exact this.symm
  obtain ⟨m, hm⟩ := hu (∑ i ∈ Finset.range n, L i)
  rcases lt_or_ge m n with hmn | hmn
  · have := Finset.single_le_sum (f := L) (fun i _ => Nat.zero_le _) (Finset.mem_range.2 hmn)
    omega
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [h1] at hm; omega

lemma Sys.tendsto (h : Sys L c S) (hu : ∀ B, ∃ n, B < L n) : Tendsto L atTop atTop := by
  have hp := h.pos hu
  obtain ⟨n, hn⟩ := hu (L 0 + L 1 + 10)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := by
    rcases n with _ | _ | k
    · omega
    · simp at hn; omega
    · exact ⟨k, rfl⟩
  have h1 : L (k + 2) ≤ 2 * L (k + 3) := by
    have g := h.growth k
    rcases Nat.lt_or_ge (L (k + 1)) 2 with h2 | h2
    · have h3 : L (k + 1) = 1 := by have := hp (k + 1); omega
      have h4 := h.step (k + 1) (L (k + 2)) le_rfl
      rw [h.top, h3] at h4
      simp only [Finset.sum_range_one, h.zero, Nat.sub_zero] at h4
      have h5 : L (k + 3) = c (k + 1) * L (k + 2) := by
        have : L (k + 1 + 1 + 1) = L (k + 3) := rfl
        omega
      have h6 := hp (k + 3)
      have h7 : 0 < c (k + 1) := by
        rcases Nat.eq_zero_or_pos (c (k + 1)) with h | h
        · rw [h] at h5; omega
        · exact h
      nlinarith
    · nlinarith
  have h2 : ∀ i, 5 ≤ L (k + 2 + i) ∧ 5 + i ≤ L (k + 2 + i + 1) := by
    intro i
    induction i with
    | zero =>
      have : L (k + 2 + 0 + 1) = L (k + 3) := rfl
      have : L (k + 2 + 0) = L (k + 2) := rfl
      omega
    | succ i ih =>
      have g := h.growth (k + 1 + i)
      have e1 : k + 1 + i + 1 = k + 2 + i := by omega
      have e2 : k + 1 + i + 2 = k + 2 + i + 1 := by omega
      have e3 : k + 1 + i + 3 = k + 2 + (i + 1) + 1 := by omega
      rw [e1, e2, e3] at g
      have e4 : k + 2 + (i + 1) = k + 2 + i + 1 := by omega
      rw [e4] at g ⊢
      refine ⟨by omega, ?_⟩
      nlinarith [ih.1, ih.2]
  rw [tendsto_atTop]
  intro b
  rw [eventually_atTop]
  refine ⟨k + 3 + b, fun m hm => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
  have := (h2 (b + i)).2
  have e : k + 2 + (b + i) + 1 = k + 3 + b + i := by omega
  rw [e] at this; omega

noncomputable def T (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in (0:ℝ)..1, max (x - f u) 0

lemma T_int {f : ℝ → ℝ} (hf : Monotone f) (x a b : ℝ) :
    IntervalIntegrable (fun u => max (x - f u) 0) MeasureTheory.volume a b :=
  Antitone.intervalIntegrable (fun a b h => max_le_max (by linarith [hf h]) le_rfl)

lemma T_mono {f : ℝ → ℝ} (hf : Monotone f) {x y : ℝ} (hxy : x ≤ y) : T f x ≤ T f y := by
  apply intervalIntegral.integral_mono_on zero_le_one (T_int hf _ _ _) (T_int hf _ _ _)
  intro u _
  exact max_le_max (by linarith) le_rfl

lemma T_lip {f : ℝ → ℝ} (hf : Monotone f) {x y : ℝ} (hxy : x ≤ y) :
    T f y ≤ T f x + (y - x) := by
  have : ∫ u in (0:ℝ)..1, (max (x - f u) 0 + (y - x)) = T f x + (y - x) := by
    rw [intervalIntegral.integral_add (T_int hf _ _ _) (by simp)]
    simp [T]
  rw [← this]
  apply intervalIntegral.integral_mono_on zero_le_one (T_int hf _ _ _)
    ((T_int hf _ _ _).add (by simp))
  intro u _
  apply max_le <;> linarith [le_max_left (x - f u) 0, le_max_right (x - f u) 0]

lemma T_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ T f x :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => le_max_right _ _)

lemma sum_int (g : ℕ → ℝ) (hg : Antitone g) (N : ℕ) :
    ∫ v in (0:ℝ)..N, g ⌊v⌋₊ = ∑ j ∈ Finset.range N, g j := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun v : ℝ => g ⌊v⌋₊) MeasureTheory.volume a b :=
    fun a b => Antitone.intervalIntegrable (fun a b h => hg (Nat.floor_mono h))
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih,
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 N) (hi N _)]
    congr 1
    have : ∫ v in (N:ℝ)..((N + 1 : ℕ) : ℝ), g ⌊v⌋₊ = ∫ v in (N:ℝ)..((N + 1 : ℕ) : ℝ), g N := by
      apply intervalIntegral.integral_congr_ae
      have h1 : ∀ᵐ v : ℝ, v ≠ ((N + 1 : ℕ) : ℝ) :=
        MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton _)
      filter_upwards [h1] with v hv hm
      rw [uIoc_of_le (by push_cast; linarith)] at hm
      have : ⌊v⌋₊ = N := by
        rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg N) hm.1.le)]
        refine ⟨hm.1.le, ?_⟩
        have := lt_of_le_of_ne hm.2 hv
        push_cast at this; exact this
      rw [this]
    rw [this]; simp

noncomputable def F (L : ℕ → ℕ) (S : ℕ → ℕ → ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  (S n ⌊x * L n⌋₊ : ℝ) / L (n + 1)

noncomputable def r (L : ℕ → ℕ) (n : ℕ) : ℝ := (L (n + 2) : ℝ) / (L (n + 1) * L n)

lemma Sys.F_mono (h : Sys L c S) (n : ℕ) : Monotone (F L S n) := by
  intro a b hab
  unfold F
  have : S n ⌊a * L n⌋₊ ≤ S n ⌊b * L n⌋₊ := h.mono n (Nat.floor_mono (by gcongr))
  gcongr

lemma F_nonneg (n : ℕ) (x : ℝ) : 0 ≤ F L S n x := by unfold F; positivity

lemma Sys.F_one (h : Sys L c S) (n : ℕ) (hp : 0 < L (n + 1)) : F L S n 1 = 1 := by
  unfold F
  rw [one_mul, Nat.floor_natCast, h.top]
  have : (0:ℝ) < L (n + 1) := by exact_mod_cast hp
  field_simp

lemma Sys.T_F (h : Sys L c S) (n : ℕ) (hp : 0 < L n) (x : ℝ) :
    T (F L S n) x = (∑ j ∈ Finset.range (L n), max (x - (S n j : ℝ) / L (n + 1)) 0) / L n := by
  have hL : (0:ℝ) < L n := by exact_mod_cast hp
  have hg : Antitone (fun j : ℕ => max (x - (S n j : ℝ) / L (n + 1)) 0) := by
    intro a b hab
    have : S n a ≤ S n b := h.mono n hab
    apply max_le_max _ le_rfl
    apply sub_le_sub_left
    gcongr
  rw [← sum_int _ hg]
  have := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
    (fun v : ℝ => max (x - (S n ⌊v⌋₊ : ℝ) / L (n + 1)) 0) hL.ne'
  unfold T F
  rw [this]
  simp only [zero_mul, one_mul, smul_eq_mul]
  rw [inv_mul_eq_div]

lemma Sys.approx (h : Sys L c S) (hc : ∀ n, c n ≤ 1) (hp : ∀ n, 0 < L n) (n : ℕ) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) :
    |r L n * F L S (n + 1) x - T (F L S n) x| ≤ 1 / L n + 1 / L (n + 1) := by
  have h0 : (0:ℝ) < L n := by exact_mod_cast hp n
  have h1 : (0:ℝ) < L (n + 1) := by exact_mod_cast hp (n + 1)
  have h2 : (0:ℝ) < L (n + 2) := by exact_mod_cast hp (n + 2)
  set m := ⌊x * L (n + 1)⌋₊ with hm
  have hxL : 0 ≤ x * L (n + 1) := mul_nonneg hx.1 h1.le
  have m1 : (m:ℝ) ≤ x * L (n + 1) := Nat.floor_le hxL
  have m2 : x * L (n + 1) < m + 1 := Nat.lt_floor_add_one _
  have m3' : (m:ℝ) ≤ L (n + 1) := by nlinarith [hx.2]
  have m3 : m ≤ L (n + 1) := by exact_mod_cast m3'
  have hs := h.step n m m3
  have hs' : (S (n + 1) m : ℝ) + m = c n * m +
      ∑ j ∈ Finset.range (L n), ((m - S n j : ℕ) : ℝ) := by exact_mod_cast hs
  have e1 : ∀ j, ((m - S n j : ℕ) : ℝ) = L (n + 1) * max ((m:ℝ) / L (n + 1) - (S n j : ℝ) / L (n + 1)) 0 := by
    intro j
    rw [mul_max_of_nonneg _ _ h1.le, mul_zero, mul_sub, mul_div_cancel₀ _ h1.ne',
      mul_div_cancel₀ _ h1.ne']
    rcases le_total (S n j) m with hj | hj
    · have : (S n j : ℝ) ≤ m := by exact_mod_cast hj
      rw [Nat.cast_sub hj, max_eq_left (by linarith)]
    · have : (m : ℝ) ≤ S n j := by exact_mod_cast hj
      rw [Nat.sub_eq_zero_of_le hj, max_eq_right (by linarith)]; simp
  simp_rw [e1] at hs'
  rw [← Finset.mul_sum] at hs'
  have ht := h.T_F n (hp n) ((m:ℝ) / L (n + 1))
  set Z := ∑ j ∈ Finset.range (L n), max ((m:ℝ) / L (n + 1) - (S n j : ℝ) / L (n + 1)) 0
  have e2 : r L n * F L S (n + 1) x = T (F L S n) ((m:ℝ) / L (n + 1))
      - (1 - c n) * (m / L (n + 1)) / L n := by
    rw [ht]
    unfold r F
    rw [← hm]
    have : L (n + 1 + 1) = L (n + 2) := rfl
    rw [this]
    have : (S (n + 1) m : ℝ) = c n * m + L (n + 1) * Z - m := by linarith
    rw [this]
    field_simp
    ring
  have hq : (m:ℝ) / L (n + 1) ≤ x := by rw [div_le_iff₀ h1]; exact m1
  have hq2 : x - (m:ℝ) / L (n + 1) ≤ 1 / L (n + 1) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h1]; linarith
  have hq0 : 0 ≤ (m:ℝ) / L (n + 1) := by positivity
  have l1 := T_mono (h.F_mono n) hq
  have l2 := T_lip (h.F_mono n) hq
  have c1 : (c n : ℝ) ≤ 1 := by exact_mod_cast hc n
  have c0 : (0:ℝ) ≤ c n := Nat.cast_nonneg _
  have b1 : 0 ≤ (1 - c n) * (m / L (n + 1)) / (L n : ℝ) :=
    div_nonneg (mul_nonneg (by linarith) hq0) h0.le
  have b2 : (1 - c n) * (m / L (n + 1)) / (L n : ℝ) ≤ 1 / L n := by
    apply div_le_div_of_nonneg_right _ h0.le
    nlinarith [hx.2]
  have : 0 < 1 / (L n : ℝ) := by positivity
  have : 0 < 1 / (L (n + 1) : ℝ) := by positivity
  rw [e2, abs_le]
  constructor <;> linarith

lemma T_split {f : ℝ → ℝ} (hf : Monotone f) (y s : ℝ) :
    T f y = s * (∫ v in (0:ℝ)..1, max (y - f (s * v)) 0) + ∫ u in s..1, max (y - f u) 0 := by
  have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun u => max (y - f u) 0) s
  rw [this, mul_zero, mul_one]
  exact (intervalIntegral.integral_add_adjacent_intervals (T_int hf _ _ _) (T_int hf _ _ _)).symm

lemma int_aff {f : ℝ → ℝ} (hf : Monotone f) (t x δ : ℝ) :
    ∫ v in (0:ℝ)..1, (t * max (x - f v) 0 + δ) = t * T f x + δ := by
  rw [intervalIntegral.integral_add ((T_int hf _ _ _).const_mul t) (by simp),
    intervalIntegral.integral_const_mul]
  simp [T]

lemma s_facts {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (ht1 : t ≤ 1) :
    0 < t ^ (1 / p) ∧ t ^ (1 / p) ≤ 1 ∧ (t ^ (1 / p)) ^ p = t ∧
      t ^ (1 + 1 / p) = t * t ^ (1 / p) := by
  refine ⟨Real.rpow_pos_of_pos ht _, Real.rpow_le_one ht.le ht1 (by positivity), ?_, ?_⟩
  · rw [← Real.rpow_mul ht.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  · rw [Real.rpow_add ht, Real.rpow_one]

lemma transP {f : ℝ → ℝ} {p δ t x : ℝ} (hf : Monotone f) (hp : 0 < p) (hδ : 0 ≤ δ)
    (H : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, f (t * x) ≤ t ^ p * f x + δ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    t ^ (1 + 1 / p) * T f x - δ ≤ T f (t * x) := by
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    rw [Real.zero_rpow (by positivity)]
    linarith [T_nonneg f (0 * x)]
  obtain ⟨s0, s1, s2, s3⟩ := s_facts hp h0 ht.2
  rw [s3]
  set s := t ^ (1 / p)
  have hms : Monotone (fun v => f (s * v)) := fun a b hab => hf (by gcongr)
  rw [T_split hf (t * x) s]
  have a1 : 0 ≤ ∫ u in s..1, max (t * x - f u) 0 :=
    intervalIntegral.integral_nonneg s1 (fun _ _ => le_max_right _ _)
  have a2 : t * T f x + (-δ) ≤ ∫ v in (0:ℝ)..1, max (t * x - f (s * v)) 0 := by
    rw [← int_aff hf]
    apply intervalIntegral.integral_mono_on zero_le_one
      (((T_int hf _ _ _).const_mul t).add (by simp)) (T_int hms _ _ _)
    intro v hv
    have := H s ⟨s0.le, s1⟩ v hv
    rw [s2] at this
    rcases le_total (x - f v) 0 with h | h
    · rw [max_eq_right h]; linarith [le_max_right (t * x - f (s * v)) 0]
    · rw [max_eq_left h]; linarith [le_max_left (t * x - f (s * v)) 0]
  have a3 := mul_le_mul_of_nonneg_left a2 s0.le
  nlinarith

lemma transQ {f : ℝ → ℝ} {p δ t x : ℝ} (hf : Monotone f) (h0f : ∀ u, 0 ≤ f u) (h1f : f 1 = 1)
    (hp : 0 < p) (hδ : 0 ≤ δ)
    (H : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, t ^ p * f x - δ ≤ f (t * x))
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    T f (t * x) ≤ t ^ (1 + 1 / p) * T f x + δ := by
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    rw [Real.zero_rpow (by positivity)]
    have : T f (0 * x) = 0 := by
      unfold T
      have : ∀ u, max (0 * x - f u) 0 = 0 := fun u => max_eq_right (by linarith [h0f u])
      simp only [this]; simp
    rw [this]; linarith
  obtain ⟨s0, s1, s2, s3⟩ := s_facts hp h0 ht.2
  rw [s3]
  set s := t ^ (1 / p)
  have hms : Monotone (fun v => f (s * v)) := fun a b hab => hf (by gcongr)
  rw [T_split hf (t * x) s]
  have a1 : ∫ u in s..1, max (t * x - f u) 0 ≤ (1 - s) * δ := by
    have : ∫ u in s..1, δ = (1 - s) * δ := by simp
    rw [← this]
    apply intervalIntegral.integral_mono_on s1 (T_int hf _ _ _) (by simp)
    intro u hu
    have := H s ⟨s0.le, s1⟩ 1 ⟨zero_le_one, le_rfl⟩
    rw [s2, h1f, mul_one, mul_one] at this
    have := hf hu.1
    apply max_le _ hδ
    nlinarith [hx.2]
  have a2 : ∫ v in (0:ℝ)..1, max (t * x - f (s * v)) 0 ≤ t * T f x + δ := by
    rw [← int_aff hf]
    apply intervalIntegral.integral_mono_on zero_le_one (T_int hms _ _ _)
      (((T_int hf _ _ _).const_mul t).add (by simp))
    intro v hv
    have := H s ⟨s0.le, s1⟩ v hv
    rw [s2] at this
    have h3 := mul_le_mul_of_nonneg_left (le_max_left (x - f v) 0) h0.le
    have h4 := mul_nonneg h0.le (le_max_right (x - f v) 0)
    apply max_le <;> linarith
  have a3 := mul_le_mul_of_nonneg_left a2 s0.le
  nlinarith

def P (L : ℕ → ℕ) (S : ℕ → ℕ → ℕ) (p : ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
    F L S n (t * x) ≤ t ^ p * F L S n x + δ

def Q (L : ℕ → ℕ) (S : ℕ → ℕ → ℕ) (p : ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
    t ^ p * F L S n x - δ ≤ F L S n (t * x)

lemma ev_succ {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p (n + 1)) : ∀ᶠ n in atTop, p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨N + 1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact hN k (by omega)

lemma Sys.good (h : Sys L c S) (hc : ∀ n, c n ≤ 1) (hp : ∀ n, 0 < L n)
    (hT : Tendsto L atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1 / 3 ≤ r L n ∧
      ∀ x ∈ Icc (0:ℝ) 1, |r L n * F L S (n + 1) x - T (F L S n) x| ≤ ε := by
  have hT' : Tendsto (fun n => (L n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hT
  have e1 : ∀ᶠ n in atTop, 2 / ε ≤ (L n : ℝ) := hT'.eventually_ge_atTop _
  have e2 : ∀ᶠ n in atTop, 2 / ε ≤ (L (n + 1) : ℝ) := (tendsto_add_atTop_nat 1).eventually e1
  have e3 : ∀ᶠ n in atTop, 3 ≤ L n ∧ 1 ≤ n :=
    (hT.eventually_ge_atTop 3).and (eventually_ge_atTop 1)
  filter_upwards [e1, e2, e3] with n h1 h2 h3
  have l0 : (0:ℝ) < L n := by exact_mod_cast hp n
  have l1 : (0:ℝ) < L (n + 1) := by exact_mod_cast hp (n + 1)
  constructor
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have g : (L (k + 1) : ℝ) * L (k + 2) ≤ 2 * L (k + 3) + L (k + 2) := by
      exact_mod_cast h.growth k
    have h3' : (3:ℝ) ≤ L (k + 1) := by exact_mod_cast h3.1
    unfold r
    rw [le_div_iff₀ (by positivity)]
    have l1' : (0:ℝ) < L (k + 2) := l1
    change 1 / 3 * ((L (k + 2) : ℝ) * L (k + 1)) ≤ L (k + 3)
    nlinarith
  · intro x hx
    refine (h.approx hc hp n x hx).trans ?_
    have a1 : 1 / (L n : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hε] at h1
      rw [div_le_iff₀ l0]; linarith
    have a2 : 1 / (L (n + 1) : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hε] at h2
      rw [div_le_iff₀ l1]; linarith
    linarith

lemma mul_mem {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) : t * x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg ht.1 hx.1, mul_le_one₀ ht.2 hx.1 hx.2⟩

lemma upper_aux {r a b A B w d : ℝ} (hr : 1 / 3 ≤ r) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (h1 : |r * a - A| ≤ d) (h2 : |r * b - B| ≤ d) (h : A ≤ w * B + d) : a ≤ w * b + 9 * d := by
  rw [abs_le] at h1 h2
  have hd : 0 ≤ d := by linarith [h1.1, h1.2]
  have k1 : w * B ≤ w * (r * b) + d := by nlinarith [h2.1]
  have k2 : r * (a - w * b) ≤ 3 * d := by nlinarith [h1.2]
  by_contra hcon
  push Not at hcon
  nlinarith

lemma lower_aux {r a b A B w d : ℝ} (hr : 1 / 3 ≤ r) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (h1 : |r * a - A| ≤ d) (h2 : |r * b - B| ≤ d) (h : w * B - d ≤ A) : w * b - 9 * d ≤ a := by
  rw [abs_le] at h1 h2
  have hd : 0 ≤ d := by linarith [h1.1, h1.2]
  have k1 : w * (r * b) - d ≤ w * B := by nlinarith [h2.2]
  have k2 : r * (w * b - a) ≤ 3 * d := by nlinarith [h1.1]
  by_contra hcon
  push Not at hcon
  nlinarith

section
variable (h : Sys L c S) (hc : ∀ n, c n ≤ 1) (hp : ∀ n, 0 < L n) (hT : Tendsto L atTop atTop)
include h hc hp hT

lemma P_one : P L S 1 := by
  intro δ hδ
  apply ev_succ
  filter_upwards [h.good hc hp hT (δ / 9) (by positivity)] with n ⟨hr, hn⟩ t ht x hx
  rw [Real.rpow_one]
  have key : T (F L S n) (t * x) ≤ t * T (F L S n) x + δ / 9 := by
    rw [← int_aff (h.F_mono n)]
    apply intervalIntegral.integral_mono_on zero_le_one (T_int (h.F_mono n) _ _ _)
      (((T_int (h.F_mono n) _ _ _).const_mul t).add (by simp))
    intro v _
    have h3 := mul_le_mul_of_nonneg_left (le_max_left (x - F L S n v) 0) ht.1
    have h4 := mul_nonneg ht.1 (le_max_right (x - F L S n v) 0)
    have h5 : t * F L S n v ≤ F L S n v := mul_le_of_le_one_left (F_nonneg n v) ht.2
    apply max_le <;> linarith
  have := upper_aux hr ht.1 ht.2 (hn _ (mul_mem ht hx)) (hn x hx) key
  linarith

lemma P_step {p : ℝ} (hp0 : 0 < p) (H : P L S p) : Q L S (1 + 1 / p) := by
  intro δ hδ
  apply ev_succ
  filter_upwards [h.good hc hp hT (δ / 9) (by positivity), H (δ / 9) (by positivity)]
    with n ⟨hr, hn⟩ hH t ht x hx
  have key := transP (x := x) (h.F_mono n) hp0 (by positivity) hH ht
  have := lower_aux hr (Real.rpow_nonneg ht.1 _) (Real.rpow_le_one ht.1 ht.2 (by positivity))
    (hn _ (mul_mem ht hx)) (hn x hx) key
  linarith

lemma Q_step {p : ℝ} (hp0 : 0 < p) (H : Q L S p) : P L S (1 + 1 / p) := by
  intro δ hδ
  apply ev_succ
  filter_upwards [h.good hc hp hT (δ / 9) (by positivity), H (δ / 9) (by positivity)]
    with n ⟨hr, hn⟩ hH t ht x hx
  have key := transQ (h.F_mono n) (F_nonneg n) (h.F_one n (hp _)) hp0 (by positivity) hH ht hx
  have := upper_aux hr (Real.rpow_nonneg ht.1 _) (Real.rpow_le_one ht.1 ht.2 (by positivity))
    (hn _ (mul_mem ht hx)) (hn x hx) key
  linarith

omit h hc hp hT in
lemma int_pow {p : ℝ} (hp0 : 0 < p) (d : ℝ) :
    IntervalIntegrable (fun u : ℝ => (1 + d) - u ^ p) MeasureTheory.volume 0 1 ∧
    ∫ u in (0:ℝ)..1, ((1 + d) - u ^ p) = 1 - 1 / (p + 1) + d := by
  have hi : IntervalIntegrable (fun u : ℝ => u ^ p) MeasureTheory.volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine ⟨IntervalIntegrable.sub (by simp) hi, ?_⟩
  rw [intervalIntegral.integral_sub (by simp) hi, integral_rpow (Or.inl (by linarith))]
  rw [Real.zero_rpow (by positivity), Real.one_rpow]
  simp; ring

lemma P_lim {p : ℝ} (hp0 : 0 < p) (H : P L S p) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 1 - 1 / (p + 1) - δ ≤ r L n := by
  filter_upwards [h.good hc hp hT (δ / 2) (by positivity), H (δ / 2) (by positivity)]
    with n ⟨_, hn⟩ hH
  have h1 := hn 1 ⟨zero_le_one, le_rfl⟩
  rw [h.F_one (n + 1) (hp _), mul_one, abs_le] at h1
  obtain ⟨i1, i2⟩ := int_pow hp0 (-(δ / 2))
  have : 1 - 1 / (p + 1) + (-(δ / 2)) ≤ T (F L S n) 1 := by
    rw [← i2]
    apply intervalIntegral.integral_mono_on zero_le_one i1 (T_int (h.F_mono n) _ _ _)
    intro u hu
    have := hH u hu 1 ⟨zero_le_one, le_rfl⟩
    rw [h.F_one n (hp _), mul_one, mul_one] at this
    linarith [le_max_left (1 - F L S n u) 0]
  linarith [h1.1]

lemma Q_lim {p : ℝ} (hp0 : 0 < p) (H : Q L S p) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, r L n ≤ 1 - 1 / (p + 1) + δ := by
  filter_upwards [h.good hc hp hT (δ / 2) (by positivity), H (δ / 2) (by positivity)]
    with n ⟨_, hn⟩ hH
  have h1 := hn 1 ⟨zero_le_one, le_rfl⟩
  rw [h.F_one (n + 1) (hp _), mul_one, abs_le] at h1
  obtain ⟨i1, i2⟩ := int_pow hp0 (δ / 2)
  have : T (F L S n) 1 ≤ 1 - 1 / (p + 1) + δ / 2 := by
    rw [← i2]
    apply intervalIntegral.integral_mono_on zero_le_one (T_int (h.F_mono n) _ _ _) i1
    intro u hu
    have := hH u hu 1 ⟨zero_le_one, le_rfl⟩
    rw [h.F_one n (hp _), mul_one, mul_one] at this
    have := Real.rpow_le_one hu.1 hu.2 hp0.le
    apply max_le <;> linarith
  linarith [h1.2]

omit h hc hp hT in
noncomputable def q : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + 1 / q n

omit h hc hp hT in
lemma q_ge (n : ℕ) : 1 ≤ q n := by
  induction n with
  | zero => simp [q]
  | succ n ih =>
    rw [q]
    have : 0 < 1 / q n := by positivity
    linarith

lemma PQ (k : ℕ) : P L S (q (2 * k)) ∧ Q L S (q (2 * k + 1)) := by
  have pos : ∀ n, 0 < q n := fun n => lt_of_lt_of_le one_pos (q_ge n)
  induction k with
  | zero =>
    have h1 : P L S (q 0) := by rw [q]; exact P_one h hc hp hT
    exact ⟨h1, P_step h hc hp hT (pos 0) h1⟩
  | succ k ih =>
    have h1 : P L S (q (2 * k + 1 + 1)) := Q_step h hc hp hT (pos _) ih.2
    exact ⟨h1, P_step h hc hp hT (pos _) h1⟩

omit h hc hp hT in
lemma q_lim (n : ℕ) : |q n - (1 + Real.sqrt 5) / 2| ≤ (2 / 3) ^ n := by
  have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s1 : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt] <;> norm_num
  have s2 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt'] <;> norm_num
  set φ := (1 + Real.sqrt 5) / 2 with hφ
  have hφ2 : φ = 1 + 1 / φ := by
    have : 0 < φ := by positivity
    field_simp
    rw [hφ]; nlinarith
  have hφ1 : 3 / 2 ≤ φ := by rw [hφ]; linarith
  induction n with
  | zero => simp only [q, pow_zero]; rw [abs_le]; constructor <;> linarith
  | succ n ih =>
    have h1 := q_ge n
    have : q (n + 1) - φ = -(q n - φ) / (q n * φ) := by
      have e : q (n + 1) - φ = (1 + 1 / q n) - (1 + 1 / φ) := by rw [← hφ2, q]
      rw [e]
      field_simp; ring
    rw [this, abs_div, abs_neg, abs_of_pos (show 0 < q n * φ by positivity), pow_succ,
      div_le_iff₀ (by positivity)]
    have : 3 / 2 ≤ q n * φ := by nlinarith
    have h3 : (0:ℝ) < (2 / 3) ^ n := by positivity
    nlinarith

lemma main_lim : Tendsto (r L) atTop (𝓝 ((Real.sqrt 5 - 1) / 2)) := by
  have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s1 : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt] <;> norm_num
  have hl : Tendsto (fun k => 1 - 1 / (q k + 1)) atTop (𝓝 ((Real.sqrt 5 - 1) / 2)) := by
    have h1 : Tendsto q atTop (𝓝 ((1 + Real.sqrt 5) / 2)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) q_lim
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have h2 := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div (h1.add_const 1) (by positivity))
    have e0 : 1 / ((1 + Real.sqrt 5) / 2 + 1) = 1 - (Real.sqrt 5 - 1) / 2 := by
      rw [div_eq_iff (by positivity)]; nlinarith
    rw [e0, sub_sub_cancel] at h2
    exact h2
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually_const_lt ha)
    have h1 := hN (2 * N) (by omega)
    filter_upwards [P_lim h hc hp hT (lt_of_lt_of_le one_pos (q_ge _)) (PQ h hc hp hT N).1
      ((1 - 1 / (q (2 * N) + 1) - a) / 2) (by linarith)] with n hn
    linarith
  · intro a ha
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually_lt_const ha)
    have h1 := hN (2 * N + 1) (by omega)
    filter_upwards [Q_lim h hc hp hT (lt_of_lt_of_le one_pos (q_ge _)) (PQ h hc hp hT N).2
      ((a - (1 - 1 / (q (2 * N + 1) + 1))) / 2) (by linarith)] with n hn
    linarith

end

open OMA.S_golombic_homogeneous_limit

lemma sys (x : State) : Sys (fun n => (deploy^[n] x).entries.length)
    (fun n => if (deploy^[n] x).expSign = 1 then 1 else 0)
    (fun n j => ((deploy^[n] x).entries.take j).sum) where
  mono := by
    intro n a b hab
    exact (List.take_sublist_take_left hab).sum_le_sum (fun _ _ => Nat.zero_le _)
  zero := by intro n; simp
  top := by
    intro n
    simp only [Function.iterate_succ_apply', List.take_length]
    exact (len_sum _ _ 0).symm
  step := by
    intro n m hm
    simp only [Function.iterate_succ_apply'] at hm ⊢
    have hm' : m ≤ (deploy^[n] x).entries.sum := hm.trans (len_sum _ _ 0).le
    have := take_sum (if (deploy^[n] x).expSign = 1 then 1 else 0) _ 0 m hm'
    rw [zero_add] at this
    exact this

lemma sign (x : State) (n : ℕ) : (deploy^[n + 2] x).expSign =
    (deploy^[n + 1] x).expSign * (deploy^[n] x).expSign := by
  simp only [Function.iterate_succ_apply']
  rfl

end Golomb

open Golomb OMA.S_golombic_homogeneous_limit in
theorem OMA.solution : type_of% @OMA.S_golombic_homogeneous_limit.main := by
  intro w s b _ x
  have h := sys x
  by_cases hu : ∀ B, ∃ n, B < (deploy^[n] x).entries.length
  · right
    have hl := main_lim h (fun n => by split_ifs <;> omega) (h.pos hu) (h.tendsto hu)
    refine hl.congr fun n => ?_
    have hs := sign x n
    unfold r γ
    simp only [show n + 3 - 1 = n + 2 by omega, show n + 2 - 1 = n + 1 by omega,
      show n + 1 - 1 = n by omega]
    rw [hs]
    rcases Int.units_eq_one_or (deploy^[n + 1] x).expSign with h1 | h1 <;>
    rcases Int.units_eq_one_or (deploy^[n] x).expSign with h2 | h2 <;>
    rw [h1, h2] <;> simp [neg_div_neg_eq, div_neg, neg_div]
  · left
    push Not at hu
    obtain ⟨B, hB⟩ := hu
    refine ⟨B, fun n _ => ?_⟩
    unfold γ
    simp only [Int.natAbs_mul, Int.units_natAbs, one_mul, Int.natAbs_natCast]
    exact hB _
