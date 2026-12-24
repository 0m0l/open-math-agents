import OMAStatements.S_pemantle_rank_rescaling_class_negative_association

open OMA.S_pemantle_rank_rescaling_class_negative_association

namespace OMA.PemantleAux
open Finset

variable {n : ℕ}

/-- integer valued rank -/
def rk (x : Fin n → Bool) : ℤ := ∑ i, if x i = true then (1 : ℤ) else 0

/-- weighted sum -/
def E (w h : (Fin n → Bool) → ℝ) : ℝ := ∑ x, w x * h x

/-- total mass -/
def M (w : (Fin n → Bool) → ℝ) : ℝ := ∑ x, w x

/-- restriction to `x i = b` -/
def res (i : Fin n) (b : Bool) (w : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => if x i = b then w x else 0

/-- restriction to a level -/
def lev (k : ℤ) (w : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => if rk x = k then w x else 0

/-- unnormalised covariance of `f` and `X i` -/
def cov (u f : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  E (res i true u) f * M (res i false u) - E (res i false u) f * M (res i true u)

lemma alg1 {F1 F0 W1 W0 G1 G0 V1 V0 : ℝ} (hW1 : 0 < W1) (hW0 : 0 < W0)
    (hc : F0 * W1 ≤ F1 * W0) (h1 : F1 * V1 ≤ G1 * W1) (h0 : F0 * V0 ≤ G0 * W0)
    (hp : V0 * W1 ≤ W0 * V1) : (F1 + F0) * (V1 + V0) ≤ (G1 + G0) * (W1 + W0) := by
  obtain ⟨p1, rfl⟩ : ∃ p, F1 = p * W1 := ⟨F1 / W1, by field_simp⟩
  obtain ⟨p0, rfl⟩ : ∃ p, F0 = p * W0 := ⟨F0 / W0, by field_simp⟩
  have hc' : p0 ≤ p1 := by
    have : p0 * (W0 * W1) ≤ p1 * (W0 * W1) := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have h1' : p1 * V1 ≤ G1 := le_of_mul_le_mul_right (by nlinarith : p1 * V1 * W1 ≤ G1 * W1) hW1
  have h0' : p0 * V0 ≤ G0 := le_of_mul_le_mul_right (by nlinarith : p0 * V0 * W0 ≤ G0 * W0) hW0
  have : (p1 * V1 + p0 * V0) * (W1 + W0) ≤ (G1 + G0) * (W1 + W0) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hc') (sub_nonneg.2 hp)]

lemma alg2 {F1 F0 G1 G0 H1 H0 W1 W0 : ℝ} (hW1 : 0 < W1) (hW0 : 0 < W0)
    (h1 : H1 * W1 ≤ F1 * G1) (h0 : H0 * W0 ≤ F0 * G0)
    (hF : F1 * W0 ≤ F0 * W1) (hG : G0 * W1 ≤ G1 * W0) :
    (H1 + H0) * (W1 + W0) ≤ (F1 + F0) * (G1 + G0) := by
  obtain ⟨p1, rfl⟩ : ∃ p, F1 = p * W1 := ⟨F1 / W1, by field_simp⟩
  obtain ⟨p0, rfl⟩ : ∃ p, F0 = p * W0 := ⟨F0 / W0, by field_simp⟩
  obtain ⟨g1, rfl⟩ : ∃ p, G1 = p * W1 := ⟨G1 / W1, by field_simp⟩
  obtain ⟨g0, rfl⟩ : ∃ p, G0 = p * W0 := ⟨G0 / W0, by field_simp⟩
  have hp : p1 ≤ p0 := le_of_mul_le_mul_right (by nlinarith : p1 * (W0 * W1) ≤ p0 * (W0 * W1))
    (by positivity)
  have hg : g0 ≤ g1 := le_of_mul_le_mul_right (by nlinarith : g0 * (W0 * W1) ≤ g1 * (W0 * W1))
    (by positivity)
  have h1' : H1 ≤ p1 * g1 * W1 :=
    le_of_mul_le_mul_right (by nlinarith : H1 * W1 ≤ p1 * g1 * W1 * W1) hW1
  have h0' : H0 ≤ p0 * g0 * W0 :=
    le_of_mul_le_mul_right (by nlinarith : H0 * W0 ≤ p0 * g0 * W0 * W0) hW0
  have : (H1 + H0) * (W1 + W0) ≤ (p1 * g1 * W1 + p0 * g0 * W0) * (W1 + W0) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hg)) (mul_pos hW1 hW0).le]

lemma E_split (i : Fin n) (w h : (Fin n → Bool) → ℝ) :
    E w h = E (res i true w) h + E (res i false w) h := by
  unfold E res
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases x i <;> simp

lemma M_eq (w : (Fin n → Bool) → ℝ) : M w = E w (fun _ => 1) := by simp [M, E]

lemma M_split (i : Fin n) (w : (Fin n → Bool) → ℝ) :
    M w = M (res i true w) + M (res i false w) := by
  simp only [M_eq]; exact E_split i w _

lemma lev_res (k : ℤ) (i : Fin n) (b : Bool) (w : (Fin n → Bool) → ℝ) :
    lev k (res i b w) = res i b (lev k w) := by
  funext x; simp only [lev, res]; split_ifs <;> rfl

lemma res_comm (i j : Fin n) (b c : Bool) (w : (Fin n → Bool) → ℝ) :
    res i b (res j c w) = res j c (res i b w) := by
  funext x; unfold res; split_ifs <;> rfl

lemma res_nonneg {w : (Fin n → Bool) → ℝ} (hw : ∀ x, 0 ≤ w x) (i : Fin n) (b : Bool) (x) :
    0 ≤ res i b w x := by
  unfold res; split_ifs; exacts [hw x, le_rfl]

lemma lev_nonneg {w : (Fin n → Bool) → ℝ} (hw : ∀ x, 0 ≤ w x) (k : ℤ) (x) :
    0 ≤ lev k w x := by
  unfold lev; split_ifs; exacts [hw x, le_rfl]

lemma M_nonneg {w : (Fin n → Bool) → ℝ} (hw : ∀ x, 0 ≤ w x) : 0 ≤ M w :=
  sum_nonneg fun x _ => hw x

lemma M_zero {w : (Fin n → Bool) → ℝ} (hw : ∀ x, 0 ≤ w x) (h : M w = 0) (x) : w x = 0 :=
  (sum_eq_zero_iff_of_nonneg fun x _ => hw x).1 h x (mem_univ x)

lemma E_zero {w : (Fin n → Bool) → ℝ} (hw : ∀ x, 0 ≤ w x) (h : M w = 0) (f) : E w f = 0 :=
  sum_eq_zero fun x _ => by rw [M_zero hw h x, zero_mul]

lemma M_pos {w : (Fin n → Bool) → ℝ} (hw : ∀ x, 0 ≤ w x) {x} (h : 0 < w x) : 0 < M w :=
  lt_of_lt_of_le h (single_le_sum (fun x _ => hw x) (mem_univ x))

/-- size of the support -/
noncomputable def sz (w : (Fin n → Bool) → ℝ) : ℕ := (univ.filter fun x => w x ≠ 0).card

lemma sz_lt {w : (Fin n → Bool) → ℝ} (i : Fin n) (b : Bool)
    (h : M (res i (!b) w) ≠ 0) : sz (res i b w) < sz w := by
  obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  apply card_lt_card
  refine ⟨fun y hy => ?_, fun hs => ?_⟩
  · simp only [mem_filter, mem_univ, true_and, res] at hy ⊢
    intro h0; simp [h0] at hy
  · have h1 : w x ≠ 0 := by intro h0; simp [res, h0] at hx
    have h2 : x i = !b := by by_contra h0; simp [res, h0] at hx
    have := hs (mem_filter.2 ⟨mem_univ x, h1⟩)
    simp [res, h2] at this

lemma find_or {u : (Fin n → Bool) → ℝ} (hu : ∀ x, 0 ≤ u x) (f : (Fin n → Bool) → ℝ)
    (s : Finset (Fin n)) (hs : 0 ≤ ∑ i ∈ s, cov u f i) :
    (∃ i ∈ s, 0 < M (res i true u) ∧ 0 < M (res i false u) ∧ 0 ≤ cov u f i) ∨
    ∀ i ∈ s, ∃ b, M (res i b u) = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, j, hj, h2⟩ := hcon
  have pos : ∀ i b, M (res i b u) ≠ 0 → 0 < M (res i b u) := fun i b h =>
    lt_of_le_of_ne (M_nonneg (res_nonneg hu i b)) (Ne.symm h)
  have : ∑ i ∈ s, cov u f i < ∑ i ∈ s, 0 := by
    refine sum_lt_sum (fun i hi => ?_) ⟨j, hj, h1 j hj (pos _ _ (h2 _)) (pos _ _ (h2 _))⟩
    by_cases ht : M (res i true u) = 0
    · simp [cov, ht, E_zero (res_nonneg hu i true) ht]
    by_cases hf : M (res i false u) = 0
    · simp [cov, hf, E_zero (res_nonneg hu i false) hf]
    exact (h1 i hi (pos _ _ ht) (pos _ _ hf)).le
  simp at this
  linarith

lemma point_of_deg {u : (Fin n → Bool) → ℝ} (hu : ∀ x, 0 ≤ u x) {i : Fin n}
    (h : ∃ b, M (res i b u) = 0) {x y : Fin n → Bool} (hx : u x ≠ 0) (hy : u y ≠ 0) :
    x i = y i := by
  obtain ⟨b, hb⟩ := h
  have h1 := M_zero (res_nonneg hu i b) hb x
  have h2 := M_zero (res_nonneg hu i b) hb y
  simp only [res, ite_eq_right_iff] at h1 h2
  have h1 : x i ≠ b := fun h => hx (h1 h)
  have h2 : y i ≠ b := fun h => hy (h2 h)
  revert h1 h2
  cases x i <;> cases y i <;> cases b <;> simp

lemma sum_cov (u f : (Fin n → Bool) → ℝ) :
    ∑ i, cov u f i = E u (fun x => f x * (rk x : ℝ)) * M u - E u f * E u (fun x => (rk x : ℝ)) := by
  have h : ∀ i, cov u f i = E u (fun x => f x * (if x i = true then 1 else 0)) * M u
      - E u f * E u (fun x => if x i = true then 1 else 0) := by
    intro i
    have h1 : E u (fun x => f x * (if x i = true then 1 else 0)) = E (res i true u) f := by
      unfold E res; refine sum_congr rfl fun x _ => ?_; by_cases hx : x i = true <;> simp [hx]
    have h2 : E u (fun x => if x i = true then 1 else 0) = M (res i true u) := by
      unfold E M res; refine sum_congr rfl fun x _ => ?_; by_cases hx : x i = true <;> simp [hx]
    rw [h1, h2, M_split i u, E_split i u f, cov]; ring
  simp only [h, sum_sub_distrib, ← sum_mul, ← mul_sum]
  congr 2
  · unfold E; rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [rk, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sum]
  · unfold E; rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [rk, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sum]

/-- Chebyshev / Cauchy–Binet inequality -/
lemma cheb (s : Finset ℤ) (u v p q : ℤ → ℝ)
    (h1 : ∀ i j, i ≤ j → u j * v i ≤ u i * v j) (h2 : ∀ i j, i ≤ j → p j * q i ≤ p i * q j) :
    (∑ i ∈ s, u i * q i) * (∑ i ∈ s, v i * p i) ≤ (∑ i ∈ s, u i * p i) * ∑ i ∈ s, v i * q i := by
  have key : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) * (p i * q j - p j * q i) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    rcases le_total i j with h | h
    · exact mul_nonneg (sub_nonneg.2 (h1 i j h)) (sub_nonneg.2 (h2 i j h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (h1 j i h)) (sub_nonpos.2 (h2 j i h))
  have e : ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) * (p i * q j - p j * q i)
      = 2 * ((∑ i ∈ s, u i * p i) * (∑ i ∈ s, v i * q i)
        - (∑ i ∈ s, u i * q i) * ∑ i ∈ s, v i * p i) := by
    have e1 : ∀ i j, (u i * v j - u j * v i) * (p i * q j - p j * q i)
        = (u i * p i) * (v j * q j) - (u i * q i) * (v j * p j) - (v i * p i) * (u j * q j)
          + (v i * q i) * (u j * p j) := fun i j => by ring
    simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
    ring
  rw [e] at key
  linarith

lemma rk_mem (x : Fin n → Bool) : rk x ∈ Icc (0 : ℤ) n := by
  rw [mem_Icc]; unfold rk
  constructor
  · exact sum_nonneg fun i _ => by split_ifs <;> simp
  · calc _ ≤ ∑ i : Fin n, (1 : ℤ) := sum_le_sum fun i _ => by split_ifs <;> simp
      _ = n := by simp

lemma E_rank (w f : (Fin n → Bool) → ℝ) (h : ℤ → ℝ) :
    E w (fun x => f x * h (rk x)) = ∑ k ∈ Icc (0 : ℤ) n, E (lev k w) f * h k := by
  unfold E
  rw [← sum_fiberwise_of_maps_to (t := Icc (0 : ℤ) n) (g := rk) (fun x _ => rk_mem x)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_filter, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  unfold lev
  split_ifs with hk
  · simp only [hk]; ring
  · simp

/-- a family of weights satisfying the hypotheses of the inductive argument -/
structure Cl (C : ((Fin n → Bool) → ℝ) → Prop) : Prop where
  nn : ∀ w, C w → ∀ x, 0 ≤ w x
  rs : ∀ w, C w → ∀ i b, C (res i b w)
  p2 : ∀ w, C w → ∀ i k l, k ≤ l → M (lev l (res i false w)) * M (lev k (res i true w)) ≤
    M (lev k (res i false w)) * M (lev l (res i true w))
  p3 : ∀ w, C w → ∀ i j, i ≠ j → M (res i true (res j true w)) * M (res i false (res j false w)) ≤
    M (res i false (res j true w)) * M (res i true (res j false w))

variable {C : ((Fin n → Bool) → ℝ) → Prop}

lemma E_point {u f : (Fin n → Bool) → ℝ} {c : ℝ} (h : ∀ x, u x ≠ 0 → f x = c) :
    E u f = c * M u := by
  unfold E M; rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : u x = 0
  · simp [hx]
  · rw [h x hx, mul_comm]

lemma E_mono_c {u f : (Fin n → Bool) → ℝ} (hu : ∀ x, 0 ≤ u x) {c : ℝ}
    (h : ∀ x, u x ≠ 0 → c ≤ f x) : c * M u ≤ E u f := by
  unfold E M; rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : u x = 0
  · simp [hx]
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h x hx) (hu x)

lemma E_mono_c' {u f : (Fin n → Bool) → ℝ} (hu : ∀ x, 0 ≤ u x) {c : ℝ}
    (h : ∀ x, u x ≠ 0 → f x ≤ c) : E u f ≤ c * M u := by
  unfold E M; rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : u x = 0
  · simp [hx]
  · rw [mul_comm c]; exact mul_le_mul_of_nonneg_left (h x hx) (hu x)

/-- conditional expectations given the rank increase with the rank -/
lemma level_mono (hC : Cl C) (f : (Fin n → Bool) → ℝ) (hf : Monotone f) (k l : ℤ) (hkl : k ≤ l) :
    ∀ (N : ℕ) (w), C w → sz w = N → E (lev k w) f * M (lev l w) ≤ E (lev l w) f * M (lev k w) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro w hw hN
  have hu := lev_nonneg (hC.nn w hw) k
  have hv := lev_nonneg (hC.nn w hw) l
  have hsum : 0 ≤ ∑ i, cov (lev k w) f i := by
    rw [sum_cov]
    have e1 : E (lev k w) (fun x => f x * (rk x : ℝ)) = k * E (lev k w) f := by
      unfold E; rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      unfold lev; split_ifs with h
      · simp only [h]; ring
      · simp
    have e2 : E (lev k w) (fun x => (rk x : ℝ)) = k * M (lev k w) := by
      apply E_point
      intro x hx
      by_contra h
      exact hx (by unfold lev; rw [if_neg]; intro h'; exact h (by rw [h']))
    rw [e1, e2]; apply le_of_eq; ring
  rcases find_or hu f univ hsum with ⟨i, _, h1, h0, hc⟩ | hdeg
  · have key : ∀ b, M (res i b (lev k w)) ≠ 0 → M (res i b w) ≠ 0 := fun b h h' => by
      apply h
      refine sum_eq_zero fun x _ => ?_
      have := M_zero (res_nonneg (hC.nn w hw) i b) h' x
      rw [← lev_res]; unfold lev; rw [this]; simp
    have a1 := ih _ (hN ▸ sz_lt i true (key _ h0.ne')) _ (hC.rs w hw i true) rfl
    have a0 := ih _ (hN ▸ sz_lt i false (key _ h1.ne')) _ (hC.rs w hw i false) rfl
    have a2 := hC.p2 w hw i k l hkl
    simp only [lev_res] at a1 a0 a2
    rw [E_split i (lev k w), E_split i (lev l w), M_split i (lev k w), M_split i (lev l w)]
    unfold cov at hc
    exact alg1 h1 h0 (by linarith) a1 a0 a2
  · by_cases hz : ∀ x, lev k w x = 0
    · have : M (lev k w) = 0 := sum_eq_zero fun x _ => hz x
      rw [this, E_zero hu this]; simp
    push Not at hz
    obtain ⟨x0, hx0⟩ := hz
    have e : E (lev k w) f = f x0 * M (lev k w) := E_point fun x hx => by
      congr 1; funext i; exact point_of_deg hu (hdeg i (mem_univ i)) hx hx0
    have e' : f x0 * M (lev l w) ≤ E (lev l w) f := by
      apply E_mono_c hv
      intro y hy
      apply hf
      intro i
      by_contra hlt
      have hxi : x0 i = true := by revert hlt; cases x0 i <;> cases y i <;> simp
      have hyi : y i = false := by revert hlt; cases x0 i <;> cases y i <;> simp
      have a2 := hC.p2 w hw i k l hkl
      simp only [lev_res] at a2
      have b1 : 0 < M (res i true (lev k w)) := M_pos (res_nonneg hu i true) (x := x0) (by
        rw [res, if_pos hxi]; exact lt_of_le_of_ne (hu x0) (Ne.symm hx0))
      have b2 : 0 < M (res i false (lev l w)) := M_pos (res_nonneg hv i false) (x := y) (by
        rw [res, if_pos hyi]; exact lt_of_le_of_ne (hv y) (Ne.symm hy))
      have b3 : M (res i false (lev k w)) = 0 := by
        obtain ⟨b, hb⟩ := hdeg i (mem_univ i)
        cases b
        · exact hb
        · exact absurd hb b1.ne'
      rw [b3, zero_mul] at a2
      exact absurd (mul_pos b2 b1) (not_lt.2 a2)
    rw [e]
    nlinarith [M_nonneg hu, mul_le_mul_of_nonneg_right e' (M_nonneg hu)]

lemma sum_cov_nonneg (hC : Cl C) (f : (Fin n → Bool) → ℝ) (hf : Monotone f) (w) (hw : C w) :
    0 ≤ ∑ i, cov w f i := by
  rw [sum_cov, sub_nonneg]
  have h := cheb (Icc (0 : ℤ) n) (fun k => M (lev k w)) (fun k => E (lev k w) f) (fun _ => 1)
    (fun k => (k : ℝ)) (fun i j hij => by
      have := level_mono hC f hf i j hij _ w hw rfl
      linarith) (fun i j hij => by simpa using hij)
  have e1 := E_rank w f (fun k => (k : ℝ))
  have e2 := E_rank w f (fun _ => 1)
  have e3 := E_rank w (fun _ => 1) (fun k => (k : ℝ))
  have e4 := E_rank w (fun _ => 1) (fun _ => 1)
  simp only [one_mul, mul_one, ← M_eq] at e1 e2 e3 e4 h
  rw [e1, e2, e3, e4]
  linarith

/-- an increasing function is negatively correlated with an unused coordinate -/
lemma neg_single (hC : Cl C) (f : (Fin n → Bool) → ℝ) (hf : Monotone f) (e : Fin n)
    (hfe : ∀ x y : Fin n → Bool, (∀ i, i ≠ e → x i = y i) → f x = f y) :
    ∀ (N : ℕ) (w), C w → sz w = N → cov w f e ≤ 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro w hw hN
  have hw0 := hC.nn w hw
  have hCu := hC.rs w hw e false
  have hu := res_nonneg hw0 e false
  have hv := res_nonneg hw0 e true
  have goal' : E (res e true w) f * M (res e false w) ≤ E (res e false w) f * M (res e true w) := by
    rcases find_or hu f univ (sum_cov_nonneg hC f hf _ hCu) with ⟨i, _, h1, h0, hc⟩ | hdeg
    · have hie : i ≠ e := by
        rintro rfl
        apply h1.ne'
        refine sum_eq_zero fun x _ => ?_
        unfold res; cases x i <;> simp
      have key : ∀ b, M (res i b (res e false w)) ≠ 0 → M (res i b w) ≠ 0 := fun b h h' => by
        apply h
        refine sum_eq_zero fun x _ => ?_
        have := M_zero (res_nonneg hw0 i b) h' x
        rw [res_comm, res, this, ite_self]
      have a1 := ih _ (hN ▸ sz_lt i true (key _ h0.ne')) _ (hC.rs w hw i true) rfl
      have a0 := ih _ (hN ▸ sz_lt i false (key _ h1.ne')) _ (hC.rs w hw i false) rfl
      have a2 := hC.p3 w hw i e hie
      unfold cov at a1 a0 hc
      simp only [res_comm e i] at a1 a0
      rw [E_split i (res e true w), E_split i (res e false w), M_split i (res e true w),
        M_split i (res e false w)]
      have := alg1 (F1 := - E (res i false (res e false w)) f)
        (F0 := - E (res i true (res e false w)) f) (G1 := - E (res i false (res e true w)) f)
        (G0 := - E (res i true (res e true w)) f) (V1 := M (res i false (res e true w)))
        (V0 := M (res i true (res e true w))) h0 h1 (by linarith) (by linarith) (by linarith)
        (by linarith)
      linarith
    · by_cases hz : ∀ x, res e false w x = 0
      · have : M (res e false w) = 0 := sum_eq_zero fun x _ => hz x
        rw [this, E_zero hu this]; simp
      push Not at hz
      obtain ⟨x0, hx0⟩ := hz
      have e1 : E (res e false w) f = f x0 * M (res e false w) := E_point fun x hx => by
        congr 1; funext i; exact point_of_deg hu (hdeg i (mem_univ i)) hx hx0
      have e' : E (res e true w) f ≤ f x0 * M (res e true w) := by
        apply E_mono_c' hv
        intro y hy
        rw [hfe y (Function.update y e false) (fun i hi => by simp [hi])]
        apply hf
        intro i
        by_cases hie : i = e
        · subst hie; simp
        rw [Function.update_of_ne hie]
        by_contra hlt
        have hyi : y i = true := by revert hlt; cases x0 i <;> cases y i <;> simp
        have hxi : x0 i = false := by revert hlt; cases x0 i <;> cases y i <;> simp
        have a2 := hC.p3 w hw i e hie
        have b1 : 0 < M (res i false (res e false w)) := M_pos (res_nonneg hu i false) (x := x0) (by
          rw [res, if_pos hxi]; exact lt_of_le_of_ne (hu x0) (Ne.symm hx0))
        have b2 : 0 < M (res i true (res e true w)) := M_pos (res_nonneg hv i true) (x := y) (by
          rw [res, if_pos hyi]; exact lt_of_le_of_ne (hv y) (Ne.symm hy))
        have b3 : M (res i true (res e false w)) = 0 := by
          obtain ⟨b, hb⟩ := hdeg i (mem_univ i)
          cases b
          · exact absurd hb b1.ne'
          · exact hb
        rw [b3, mul_zero] at a2
        exact absurd (mul_pos b2 b1) (not_lt.2 a2)
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_right e' (M_nonneg hu)]
  unfold cov; linarith

/-- negative association for all members of the family -/
lemma neg_assoc (hC : Cl C) (S : Set (Fin n)) (f g : (Fin n → Bool) → ℝ) (hf : Monotone f)
    (hg : Monotone g) (hfS : DependsOn f Sᶜ) (hgS : DependsOn g S) :
    ∀ (N : ℕ) (w), C w → sz w = N → E w (fun x => f x * g x) * M w ≤ E w f * E w g := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro w hw hN
  have hw0 := hC.nn w hw
  have hsum : 0 ≤ ∑ i ∈ univ.filter (· ∈ S), cov w g i := by
    have h1 := sum_cov_nonneg hC g hg w hw
    rw [← sum_filter_add_sum_filter_not univ (· ∈ S)] at h1
    have h2 : ∑ i ∈ univ.filter (· ∉ S), cov w g i ≤ 0 := by
      refine sum_nonpos fun i hi => neg_single hC g hg i (fun x y h => ?_) _ w hw rfl
      apply hgS
      intro j hj
      apply h
      rintro rfl
      exact (mem_filter.1 hi).2 hj
    linarith
  rcases find_or hw0 g _ hsum with ⟨i, hi, h1, h0, hc⟩ | hdeg
  · have a1 := ih _ (hN ▸ sz_lt i true h0.ne') _ (hC.rs w hw i true) rfl
    have a0 := ih _ (hN ▸ sz_lt i false h1.ne') _ (hC.rs w hw i false) rfl
    have a2 := neg_single hC f hf i (fun x y h => by
      apply hfS
      intro j hj
      apply h
      rintro rfl
      exact hj (mem_filter.1 hi).2) _ w hw rfl
    unfold cov at a2 hc
    rw [E_split i w, E_split i w f, E_split i w g, M_split i w]
    exact alg2 h1 h0 a1 a0 (by linarith) (by linarith)
  · by_cases hz : ∀ x, w x = 0
    · have : M w = 0 := sum_eq_zero fun x _ => hz x
      rw [this, E_zero hw0 this, E_zero hw0 this]; simp
    push Not at hz
    obtain ⟨x0, hx0⟩ := hz
    have hgc : ∀ x, w x ≠ 0 → g x = g x0 := fun x hx => hgS fun i hi =>
      point_of_deg hw0 (hdeg i (mem_filter.2 ⟨mem_univ i, hi⟩)) hx hx0
    have e1 : E w g = g x0 * M w := E_point hgc
    have e2 : E w (fun x => f x * g x) = g x0 * E w f := by
      unfold E; rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : w x = 0
      · simp [hx]
      · simp only [hgc x hx]; ring
    rw [e1, e2]; apply le_of_eq; ring

/-! ### Log-concave sequences and rank laws -/

/-- nonnegative log-concave sequence on `ℤ` without internal zeros -/
def LC (u : ℤ → ℝ) : Prop :=
  (∀ k, 0 ≤ u k) ∧ ∀ a b c d, a ≤ b → a ≤ c → a + d = b + c → u a * u d ≤ u b * u c

/-- rank law -/
def R (w : (Fin n → Bool) → ℝ) (k : ℤ) : ℝ := M (lev k w)

/-- weighted sum of a function of the rank -/
def S (r : ℤ → ℝ) (w : (Fin n → Bool) → ℝ) : ℝ := ∑ x, w x * r (rk x)

/-- external field -/
def fld (a : Fin n → Bool → ℝ) (w : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => w x * ∏ i, a i (x i)

/-- rank rescaling -/
def scl (q : ℤ → ℝ) (w : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => q (rk x) * w x

lemma LC.neg {u : ℤ → ℝ} (h : LC u) : LC (fun k => u (-k)) := by
  refine ⟨fun k => h.1 _, fun a b c d h1 h2 h3 => ?_⟩
  have := h.2 (-d) (-b) (-c) (-a) (by omega) (by omega) (by omega)
  simp only; linarith

lemma LC.mul {u v : ℤ → ℝ} (h : LC u) (h' : LC v) : LC (fun k => u k * v k) := by
  refine ⟨fun k => mul_nonneg (h.1 _) (h'.1 _), fun a b c d h1 h2 h3 => ?_⟩
  have := mul_le_mul (h.2 a b c d h1 h2 h3) (h'.2 a b c d h1 h2 h3)
    (mul_nonneg (h'.1 _) (h'.1 _)) (mul_nonneg (h.1 _) (h.1 _))
  simp only; linarith

lemma LC.const {c : ℝ} (h : 0 ≤ c) : LC (fun _ => c) :=
  ⟨fun _ => h, fun _ _ _ _ _ _ _ => le_rfl⟩

lemma R_zero (w : (Fin n → Bool) → ℝ) {k : ℤ} (h : k ∉ Icc (0 : ℤ) n) : R w k = 0 := by
  refine sum_eq_zero fun x _ => ?_
  unfold lev
  rw [if_neg]
  rintro rfl
  exact h (rk_mem x)

lemma S_eq (r : ℤ → ℝ) (w : (Fin n → Bool) → ℝ) :
    S r w = ∑ k ∈ Icc (0 : ℤ) n, R w k * r k := by
  have := E_rank w (fun _ => 1) r
  simp only [one_mul, ← M_eq] at this
  exact this

lemma S_shift (r : ℤ → ℝ) (w : (Fin n → Bool) → ℝ) {e N : ℤ} (he : 0 ≤ e) (hN : (n : ℤ) + e ≤ N) :
    S (fun s => r (e + s)) w = ∑ k ∈ Icc (0 : ℤ) N, R w (k - e) * r k := by
  rw [S_eq]
  symm
  have h1 : ∑ k ∈ (Icc (0 : ℤ) n).map (Equiv.addLeft e).toEmbedding, R w (k - e) * r k
      = ∑ k ∈ Icc (0 : ℤ) N, R w (k - e) * r k := by
    apply sum_subset
    · intro k hk
      simp only [mem_map, mem_Icc, Equiv.coe_toEmbedding, Equiv.coe_addLeft] at hk ⊢
      obtain ⟨s, hs, rfl⟩ := hk
      omega
    · intro k _ hk
      rw [R_zero, zero_mul]
      intro h
      apply hk
      simp only [mem_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft]
      exact ⟨k - e, h, by ring⟩
  rw [← h1, sum_map]
  refine sum_congr rfl fun k _ => ?_
  simp

lemma LC_T {r : ℤ → ℝ} (hr : LC r) {w : (Fin n → Bool) → ℝ} (hw : ∀ x, 0 ≤ w x) (hR : LC (R w)) :
    LC (fun t => S (fun s => r (t + s)) w) := by
  refine ⟨fun t => sum_nonneg fun x _ => mul_nonneg (hw x) (hr.1 _), fun a b c d h1 h2 h3 => ?_⟩
  obtain ⟨e, rfl⟩ : ∃ e, b = a + e := ⟨b - a, by ring⟩
  obtain rfl : d = c + e := by omega
  have he : 0 ≤ e := by omega
  have E0 : ∀ t, S (fun s => r (t + s)) w = ∑ k ∈ Icc (0 : ℤ) (n + e), R w k * r (t + k) := by
    intro t
    have := S_shift (fun s => r (t + s)) w (e := 0) (N := n + e) le_rfl (by omega)
    simpa using this
  have E1 : ∀ t, S (fun s => r (t + e + s)) w
      = ∑ k ∈ Icc (0 : ℤ) (n + e), R w (k - e) * r (t + k) := by
    intro t
    have := S_shift (fun s => r (t + s)) w (e := e) (N := n + e) he le_rfl
    simpa only [add_assoc] using this
  simp only [E1]
  rw [E0 a, E0 c]
  have := cheb (Icc (0 : ℤ) (n + e)) (fun k => R w k) (fun k => R w (k - e)) (fun k => r (c + k))
    (fun k => r (a + k)) (fun i j hij => by
      have := hR.2 (i - e) i (j - e) j (by omega) (by omega) (by omega)
      linarith) (fun i j hij => by
      have := hr.2 (a + i) (c + i) (a + j) (c + j) (by omega) (by omega) (by omega)
      linarith)
  linarith

/-- likelihood ratio order of sequences -/
def LR (u v : ℤ → ℝ) : Prop := ∀ k l, k ≤ l → u l * v k ≤ u k * v l

lemma conv_LR {w0 w1 : (Fin n → Bool) → ℝ} (h : LR (R w0) (R w1)) {B : ℤ → ℝ} (hB : LC B) :
    LR (fun k => S (fun r => B (k - r)) w0) (fun k => S (fun r => B (k - r)) w1) := by
  intro k l hkl
  simp only [S_eq]
  exact cheb _ _ _ (fun r => B (k - r)) (fun r => B (l - r)) h (fun i j hij => by
    have := hB.2 (k - j) (k - i) (l - j) (l - i) (by omega) (by omega) (by omega)
    linarith)

lemma T_LR {w0 w1 : (Fin n → Bool) → ℝ} (h : LR (R w0) (R w1)) {r : ℤ → ℝ} (hr : LC r) :
    LR (fun t => S (fun s => r (t + s)) w1) (fun t => S (fun s => r (t + s)) w0) := by
  intro i j hij
  simp only [S_eq]
  have := cheb (Icc (0 : ℤ) n) _ _ (fun s => r (j + s)) (fun s => r (i + s)) h (fun a b hab => by
    have := hr.2 (i + a) (j + a) (i + b) (j + b) (by omega) (by omega) (by omega)
    linarith)
  linarith

lemma pair_LR {w0 w1 : (Fin n → Bool) → ℝ} (h : LR (R w0) (R w1)) {t0 t1 : ℤ → ℝ}
    (ht : LR t1 t0) : S t1 w1 * S t0 w0 ≤ S t1 w0 * S t0 w1 := by
  simp only [S_eq]
  have := cheb (Icc (0 : ℤ) n) _ _ t1 t0 h ht
  linarith

/-! ### The property preserved by all operations -/

structure Good (w : (Fin n → Bool) → ℝ) : Prop where
  nn : ∀ x, 0 ≤ w x
  g1 : ∀ a : Fin n → Bool → ℝ, (∀ i b, 0 ≤ a i b) → LC (R (fld a w))
  g2 : ∀ a : Fin n → Bool → ℝ, (∀ i b, 0 ≤ a i b) → ∀ i,
    LR (R (res i false (fld a w))) (R (res i true (fld a w)))
  g3 : ∀ a : Fin n → Bool → ℝ, (∀ i b, 0 ≤ a i b) → ∀ r, LC r → ∀ i j, i ≠ j →
    S r (res i true (res j true (fld a w))) * S r (res i false (res j false (fld a w))) ≤
    S r (res i false (res j true (fld a w))) * S r (res i true (res j false (fld a w)))

lemma fld_nonneg {a : Fin n → Bool → ℝ} (ha : ∀ i b, 0 ≤ a i b) {w : (Fin n → Bool) → ℝ}
    (hw : ∀ x, 0 ≤ w x) (x) : 0 ≤ fld a w x :=
  mul_nonneg (hw x) (prod_nonneg fun i _ => ha i _)

lemma res_fld (a : Fin n → Bool → ℝ) (i : Fin n) (b : Bool) (w : (Fin n → Bool) → ℝ) :
    res i b (fld a w) = fld (fun j c => if j = i ∧ c ≠ b then 0 else a j c) w := by
  funext x
  simp only [res, fld]
  split_ifs with h
  · congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [if_neg]
    rintro ⟨rfl, h'⟩
    exact h' h
  · symm
    rw [prod_eq_zero (mem_univ i), mul_zero]
    rw [if_pos ⟨rfl, h⟩]

lemma S_one (w : (Fin n → Bool) → ℝ) : S (fun _ => 1) w = M w := by simp [S, M]

lemma Good.cl {w : (Fin n → Bool) → ℝ} (h : Good w) :
    Cl (fun w' => ∃ a : Fin n → Bool → ℝ, (∀ i b, 0 ≤ a i b) ∧ w' = fld a w) where
  nn := by
    rintro _ ⟨a, ha, rfl⟩; exact fld_nonneg ha h.nn
  rs := by
    rintro _ ⟨a, ha, rfl⟩ i b
    refine ⟨_, fun j c => ?_, res_fld a i b w⟩
    split_ifs
    exacts [le_rfl, ha _ _]
  p2 := by
    rintro _ ⟨a, ha, rfl⟩ i k l hkl; exact h.g2 a ha i k l hkl
  p3 := by
    rintro _ ⟨a, ha, rfl⟩ i j hij
    have := h.g3 a ha (fun _ => 1) (LC.const zero_le_one) i j hij
    simpa only [S_one] using this

/-! rescaling -/

lemma fld_scl (a : Fin n → Bool → ℝ) (q : ℤ → ℝ) (w : (Fin n → Bool) → ℝ) :
    fld a (scl q w) = scl q (fld a w) := by
  funext x; simp only [fld, scl]; ring

lemma res_scl (i : Fin n) (b : Bool) (q : ℤ → ℝ) (w : (Fin n → Bool) → ℝ) :
    res i b (scl q w) = scl q (res i b w) := by
  funext x; simp only [res, scl]; split_ifs <;> simp

lemma R_scl (q : ℤ → ℝ) (w : (Fin n → Bool) → ℝ) : R (scl q w) = fun k => q k * R w k := by
  funext k
  unfold R M
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [lev, scl]
  split_ifs with h
  · rw [h]
  · simp

lemma S_scl (r q : ℤ → ℝ) (w : (Fin n → Bool) → ℝ) :
    S r (scl q w) = S (fun k => r k * q k) w := by
  refine sum_congr rfl fun x _ => ?_
  simp only [scl]; ring

lemma Good.scl {w : (Fin n → Bool) → ℝ} (h : Good w) {q : ℤ → ℝ} (hq : LC q) :
    Good (scl q w) where
  nn := fun x => mul_nonneg (hq.1 _) (h.nn x)
  g1 := fun a ha => by
    rw [fld_scl, R_scl]; exact hq.mul (h.g1 a ha)
  g2 := fun a ha i => by
    rw [fld_scl, res_scl, res_scl, R_scl, R_scl]
    intro k l hkl
    have := mul_le_mul_of_nonneg_left (h.g2 a ha i k l hkl) (mul_nonneg (hq.1 k) (hq.1 l))
    simp only; linarith
  g3 := fun a ha r hr i j hij => by
    simp only [fld_scl, res_scl, S_scl]
    exact h.g3 a ha _ (hr.mul hq) i j hij

lemma Good.fld {w : (Fin n → Bool) → ℝ} (h : Good w) {W : Fin n → Bool → ℝ}
    (hW : ∀ i b, 0 ≤ W i b) : Good (fld W w) := by
  have e : ∀ a, PemantleAux.fld a (PemantleAux.fld W w)
      = PemantleAux.fld (fun i b => W i b * a i b) w := by
    intro a; funext x; simp only [PemantleAux.fld, prod_mul_distrib]; ring
  have p : ∀ a : Fin n → Bool → ℝ, (∀ i b, 0 ≤ a i b) → ∀ i b, 0 ≤ W i b * a i b :=
    fun a ha i b => mul_nonneg (hW i b) (ha i b)
  exact
  { nn := fld_nonneg hW h.nn
    g1 := fun a ha => by rw [e]; exact h.g1 _ (p a ha)
    g2 := fun a ha => by rw [e]; exact h.g2 _ (p a ha)
    g3 := fun a ha => by rw [e]; exact h.g3 _ (p a ha) }

/-! relabelling -/

/-- relabelled weight -/
def per (σ : Equiv.Perm (Fin n)) (w : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => w (x ∘ σ)

lemma rk_per (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) : rk (x ∘ σ) = rk x :=
  Equiv.sum_comp σ (fun i => if x i = true then (1 : ℤ) else 0)

lemma fld_per (σ : Equiv.Perm (Fin n)) (a : Fin n → Bool → ℝ) (w : (Fin n → Bool) → ℝ) :
    fld a (per σ w) = per σ (fld (fun i => a (σ i)) w) := by
  funext x
  simp only [fld, per, Function.comp]
  rw [Equiv.prod_comp σ (fun i => a i (x i))]

lemma res_per (σ : Equiv.Perm (Fin n)) (i : Fin n) (b : Bool) (w : (Fin n → Bool) → ℝ) :
    res i b (per σ w) = per σ (res (σ.symm i) b w) := by
  funext x; simp [res, per]

lemma S_per (σ : Equiv.Perm (Fin n)) (r : ℤ → ℝ) (w : (Fin n → Bool) → ℝ) :
    S r (per σ w) = S r w := by
  unfold S per
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) (fun x => w x * r (rk x))]
  refine sum_congr rfl fun x _ => ?_
  have : (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) x = x ∘ σ := by
    funext i; simp [Equiv.arrowCongr]
  rw [this, rk_per]

lemma R_eq_S (w : (Fin n → Bool) → ℝ) (k : ℤ) : R w k = S (fun t => if t = k then 1 else 0) w := by
  refine sum_congr rfl fun x _ => ?_
  simp only [lev]; split_ifs <;> simp

lemma R_per (σ : Equiv.Perm (Fin n)) (w : (Fin n → Bool) → ℝ) : R (per σ w) = R w := by
  funext k; rw [R_eq_S, R_eq_S, S_per]

lemma Good.per {w : (Fin n → Bool) → ℝ} (h : Good w) (σ : Equiv.Perm (Fin n)) :
    Good (per σ w) where
  nn := fun x => h.nn _
  g1 := fun a ha => by rw [fld_per, R_per]; exact h.g1 _ fun i b => ha _ b
  g2 := fun a ha i => by
    rw [fld_per, res_per, res_per, R_per, R_per]; exact h.g2 _ (fun i b => ha _ b) _
  g3 := fun a ha r hr i j hij => by
    simp only [fld_per, res_per, S_per]
    exact h.g3 _ (fun i b => ha _ b) r hr _ _ (fun e => hij (σ.symm.injective e))

/-! single variables -/

lemma R_one (v : (Fin 1 → Bool) → ℝ) (k : ℤ) :
    R v k = (if 1 = k then v (fun _ => true) else 0) + if 0 = k then v (fun _ => false) else 0 := by
  unfold R M
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool]
  have h : ∀ b, (Equiv.funUnique (Fin 1) Bool).symm b = fun _ => b := fun b => rfl
  simp only [h, lev, rk]
  simp

lemma Good.one {w : (Fin 1 → Bool) → ℝ} (hw : ∀ x, 0 ≤ w x) : Good w where
  nn := hw
  g1 := fun a ha => by
    have hv := fld_nonneg ha hw
    generalize PemantleAux.fld a w = v at hv ⊢
    have h0 : ∀ k, 0 ≤ R v k := fun k => M_nonneg (lev_nonneg hv k)
    refine ⟨h0, fun a b c d h1 h2 h3 => ?_⟩
    by_cases hab : a = b
    · subst hab; obtain rfl : d = c := by omega
      exact le_rfl
    by_cases hac : a = c
    · subst hac; obtain rfl : d = b := by omega
      rw [mul_comm]
    have : R v a * R v d = 0 := by
      by_cases ha' : a ∈ Icc (0 : ℤ) (1 : ℕ)
      · rw [R_zero v (k := d), mul_zero]
        rw [mem_Icc] at ha' ⊢; push_cast at ha' ⊢; omega
      · rw [R_zero v ha', zero_mul]
    rw [this]; exact mul_nonneg (h0 b) (h0 c)
  g2 := fun a ha i => by
    have hv := fld_nonneg ha hw
    generalize PemantleAux.fld a w = v at hv ⊢
    intro k l hkl
    have h0 : ∀ b k, 0 ≤ R (res i b v) k := fun b k => M_nonneg (lev_nonneg (res_nonneg hv i b) k)
    refine le_trans (le_of_eq ?_) (mul_nonneg (h0 _ _) (h0 _ _))
    rw [R_one, R_one]
    simp only [res]
    by_cases h1 : 1 = k
    · have h2 : ¬ 0 = l := by omega
      simp [h2]
    · simp [h1]
  g3 := fun a ha r hr i j hij => absurd (Subsingleton.elim i j) hij

/-! products -/

variable {m : ℕ}

/-- juxtaposition of weights -/
def tens (w : (Fin m → Bool) → ℝ) (v : (Fin n → Bool) → ℝ) : (Fin (m + n) → Bool) → ℝ :=
  fun x => w (fun i => x (Fin.castAdd n i)) * v (fun j => x (Fin.natAdd m j))

lemma sum_append (F : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    ∑ x : Fin (m + n) → Bool, F (fun i => x (Fin.castAdd n i)) (fun j => x (Fin.natAdd m j))
      = ∑ y, ∑ z, F y z := by
  rw [← Fintype.sum_prod_type']
  let e : (Fin (m + n) → Bool) ≃ (Fin m → Bool) × (Fin n → Bool) :=
    { toFun := fun x => (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun x => Fin.append_castAdd_natAdd
      right_inv := fun p => by simp }
  exact Equiv.sum_comp e (fun p => F p.1 p.2)

lemma rk_append (x : Fin (m + n) → Bool) :
    rk x = rk (fun i => x (Fin.castAdd n i)) + rk (fun j => x (Fin.natAdd m j)) := by
  unfold rk; rw [Fin.sum_univ_add]

lemma S_tens (r : ℤ → ℝ) (w : (Fin m → Bool) → ℝ) (v : (Fin n → Bool) → ℝ) :
    S r (tens w v) = S (fun t => S (fun s => r (t + s)) v) w := by
  unfold S tens
  simp only [rk_append]
  rw [sum_append (fun y z => w y * v z * r (rk y + rk z))]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by ring

lemma S_tens' (r : ℤ → ℝ) (w : (Fin m → Bool) → ℝ) (v : (Fin n → Bool) → ℝ) :
    S r (tens w v) = S (fun t => S (fun s => r (t + s)) w) v := by
  unfold S tens
  simp only [rk_append]
  rw [sum_append (fun y z => w y * v z * r (rk y + rk z)), sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by rw [add_comm]; ring

lemma R_tens (w : (Fin m → Bool) → ℝ) (v : (Fin n → Bool) → ℝ) :
    R (tens w v) = fun k => S (fun t => R v (k - t)) w := by
  funext k
  rw [R_eq_S, S_tens]
  congr 1; funext t
  rw [R_eq_S]; congr 1; funext s
  exact if_congr (by constructor <;> intro h <;> omega) rfl rfl

lemma R_tens' (w : (Fin m → Bool) → ℝ) (v : (Fin n → Bool) → ℝ) :
    R (tens w v) = fun k => S (fun t => R w (k - t)) v := by
  funext k
  rw [R_eq_S, S_tens']
  congr 1; funext t
  rw [R_eq_S]; congr 1; funext s
  exact if_congr (by constructor <;> intro h <;> omega) rfl rfl

lemma fld_tens (a : Fin (m + n) → Bool → ℝ) (w : (Fin m → Bool) → ℝ) (v : (Fin n → Bool) → ℝ) :
    fld a (tens w v) = tens (fld (fun i => a (Fin.castAdd n i)) w)
      (fld (fun j => a (Fin.natAdd m j)) v) := by
  funext x; simp only [fld, tens, Fin.prod_univ_add]; ring

lemma res_tens_l (i : Fin m) (b : Bool) (w : (Fin m → Bool) → ℝ) (v : (Fin n → Bool) → ℝ) :
    res (Fin.castAdd n i) b (tens w v) = tens (res i b w) v := by
  funext x; simp only [res, tens]; split_ifs <;> simp

lemma res_tens_r (i : Fin n) (b : Bool) (w : (Fin m → Bool) → ℝ) (v : (Fin n → Bool) → ℝ) :
    res (Fin.natAdd m i) b (tens w v) = tens w (res i b v) := by
  funext x; simp only [res, tens]; split_ifs <;> simp

lemma LC_conv {w : (Fin m → Bool) → ℝ} {v : (Fin n → Bool) → ℝ} (hw : ∀ x, 0 ≤ w x)
    (h1 : LC (R w)) (h2 : LC (R v)) : LC (R (tens w v)) := by
  have := (LC_T h2.neg hw h1).neg
  rw [R_tens]
  convert this using 5
  ring

lemma Good.tens {w : (Fin m → Bool) → ℝ} {v : (Fin n → Bool) → ℝ} (hw : Good w) (hv : Good v) :
    Good (tens w v) where
  nn := fun x => mul_nonneg (hw.nn _) (hv.nn _)
  g1 := fun a ha => by
    rw [fld_tens]
    exact LC_conv (fld_nonneg (fun i b => ha _ b) hw.nn) (hw.g1 _ fun i b => ha _ b)
      (hv.g1 _ fun i b => ha _ b)
  g2 := fun a ha i => by
    rw [fld_tens]
    have w1 := hw.g1 (fun i => a (Fin.castAdd n i)) fun i b => ha _ b
    have v1 := hv.g1 (fun i => a (Fin.natAdd m i)) fun i b => ha _ b
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [res_tens_l, res_tens_l, R_tens, R_tens]
      exact conv_LR (hw.g2 _ (fun i b => ha _ b) i) v1
    · rw [res_tens_r, res_tens_r, R_tens', R_tens']
      exact conv_LR (hv.g2 _ (fun i b => ha _ b) i) w1
  g3 := fun a ha r hr i j => by
    rw [fld_tens]
    have hwa : ∀ i b, 0 ≤ a (Fin.castAdd n i) b := fun i b => ha _ b
    have hva : ∀ i b, 0 ≤ a (Fin.natAdd m i) b := fun i b => ha _ b
    have w1 := hw.g1 (fun i => a (Fin.castAdd n i)) hwa
    have v1 := hv.g1 (fun i => a (Fin.natAdd m i)) hva
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij
    · simp only [res_tens_l, S_tens]
      exact hw.g3 _ hwa _ (LC_T hr (fld_nonneg hva hv.nn) v1) i j (fun e => hij (by rw [e]))
    · simp only [res_tens_l, res_tens_r, S_tens]
      exact pair_LR (hw.g2 _ hwa i) (T_LR (hv.g2 _ hva j) hr)
    · simp only [res_tens_l, res_tens_r, S_tens]
      have := pair_LR (hw.g2 _ hwa j) (T_LR (hv.g2 _ hva i) hr)
      linarith
    · simp only [res_tens_r, S_tens']
      exact hv.g3 _ hva _ (LC_T hr (fld_nonneg hwa hw.nn) w1) i j (fun e => hij (by rw [e]))

/-! ### Translation of the hypotheses of the statement -/

lemma rk_eq (x : Fin n → Bool) : rk x = (rank x : ℤ) := by
  simp [rk, rank]

lemma rank_le (x : Fin n → Bool) : rank x ≤ n := by
  have := rk_mem x
  rw [rk_eq, mem_Icc] at this
  omega

lemma seq_adj {q : ℕ → ℝ} (hq : IsLogConcaveSeq n q) (i : ℕ) :
    ∀ t, i + t + 1 ≤ n → q i * q (i + t + 1) ≤ q (i + 1) * q (i + t) := by
  intro t
  induction t with
  | zero => intro _; simp [mul_comm]
  | succ t ih =>
    intro h
    have ih := ih (by omega)
    have nn := hq.nonneg
    by_cases h0 : q i = 0
    · rw [h0, zero_mul]; exact mul_nonneg (nn _ (by omega)) (nn _ (by omega))
    by_cases h1 : q (i + (t + 1) + 1) = 0
    · rw [h1, mul_zero]; exact mul_nonneg (nn _ (by omega)) (nn _ (by omega))
    have h2 : q (i + t) ≠ 0 := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact h0
      · exact hq.noInternalZeros i (i + t) (i + (t + 1) + 1) (by omega) (by omega) h h0 h1
    have h3 : 0 < q (i + t) := lt_of_le_of_ne (nn _ (by omega)) (Ne.symm h2)
    have h4 := hq.logConcave (i + t) (by omega)
    have e1 : i + (t + 1) + 1 = i + t + 2 := by ring
    have e2 : i + (t + 1) = i + t + 1 := by ring
    rw [e1, e2]
    refine le_of_mul_le_mul_right ?_ h3
    have a1 := mul_le_mul_of_nonneg_left h4 (nn i (by omega))
    have a2 := mul_le_mul_of_nonneg_right ih (nn (i + t + 1) (by omega))
    nlinarith

lemma seq_gen {q : ℕ → ℝ} (hq : IsLogConcaveSeq n q) (c : ℕ) :
    ∀ e a, a ≤ c → c + e ≤ n → q a * q (c + e) ≤ q (a + e) * q c := by
  intro e
  induction e with
  | zero => intro a _ _; simp
  | succ e ih =>
    intro a hac hn
    rcases Nat.eq_or_lt_of_le hac with rfl | hlt
    · rw [mul_comm]
    have h1 := seq_adj hq a (c + e - a) (by omega)
    have h2 := ih (a + 1) (by omega) (by omega)
    rw [show a + (c + e - a) + 1 = c + (e + 1) by omega, show a + (c + e - a) = c + e by omega] at h1
    rw [show a + 1 + e = a + (e + 1) by omega] at h2
    exact h1.trans h2

/-- extension by zero -/
def ext (n : ℕ) (q : ℕ → ℝ) : ℤ → ℝ := fun k => if 0 ≤ k ∧ k ≤ n then q k.toNat else 0

lemma ext_LC {q : ℕ → ℝ} (hq : IsLogConcaveSeq n q) : LC (ext n q) := by
  have h0 : ∀ k, 0 ≤ ext n q k := by
    intro k; unfold ext; split_ifs with h
    · exact hq.nonneg _ (by omega)
    · exact le_rfl
  refine ⟨h0, fun a b c d h1 h2 h3 => ?_⟩
  by_cases ha : 0 ≤ a ∧ a ≤ n
  · by_cases hd : 0 ≤ d ∧ d ≤ n
    · have := seq_gen hq c.toNat (b - a).toNat a.toNat (by omega) (by omega)
      rw [show c.toNat + (b - a).toNat = d.toNat by omega,
        show a.toNat + (b - a).toNat = b.toNat by omega] at this
      unfold ext
      rw [if_pos ha, if_pos hd, if_pos (by omega), if_pos (by omega)]
      exact this
    · have : ext n q d = 0 := by unfold ext; rw [if_neg hd]
      rw [this, mul_zero]; exact mul_nonneg (h0 _) (h0 _)
  · have : ext n q a = 0 := by unfold ext; rw [if_neg ha]
    rw [this, zero_mul]; exact mul_nonneg (h0 _) (h0 _)

/-- real valued density of a law -/
noncomputable def den (μ : PMF (Fin n → Bool)) : (Fin n → Bool) → ℝ := fun x => (μ x).toReal

lemma den_juxtapose (μ : PMF (Fin m → Bool)) (ν : PMF (Fin n → Bool)) :
    den (juxtapose μ ν) = tens (den μ) (den ν) := by
  classical
  funext z
  simp only [den, tens]
  rw [← ENNReal.toReal_mul]
  congr 1
  unfold juxtapose
  rw [PMF.bind_apply, tsum_eq_single (fun i => z (Fin.castAdd n i))]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single (fun j => z (Fin.natAdd m j))]
    · rw [if_pos]; exact Fin.append_castAdd_natAdd.symm
    · intro y hy
      rw [if_neg]
      intro h
      apply hy
      funext j
      have := congrFun h (Fin.natAdd m j)
      simpa using this.symm
  · intro x hx
    rw [mul_eq_zero]; right
    rw [PMF.map_apply]
    refine ENNReal.tsum_eq_zero.2 fun y => ?_
    rw [if_neg]
    rintro rfl
    exact hx (by simp)

lemma den_map (μ : PMF (Fin n → Bool)) (σ : Equiv.Perm (Fin n)) :
    den (μ.map fun x => x ∘ σ) = per σ.symm (den μ) := by
  classical
  funext z
  simp only [den, per]
  congr 1
  rw [PMF.map_apply, tsum_eq_single (z ∘ σ.symm)]
  · rw [if_pos]; funext i; simp
  · intro y hy
    rw [if_neg]
    rintro rfl
    exact hy (by funext i; simp)

lemma good_of_class {μ : PMF (Fin n → Bool)} (h : PemantleClass μ) : Good (den μ) := by
  induction h with
  | bernoulli μ => exact Good.one fun x => ENNReal.toReal_nonneg
  | product _ _ h1 h2 => rw [den_juxtapose]; exact h1.tens h2
  | relabel σ _ h => rw [den_map]; exact h.per _
  | @externalField n μ μ' W hW hp _ h =>
    obtain ⟨c, hc, hp⟩ := hp
    have : den μ' = scl (fun _ => c) (fld (fun i b => if b = true then W i else 1) (den μ)) := by
      funext x
      simp only [den, scl, fld, hp]
      ring
    rw [this]
    refine (h.fld fun i b => ?_).scl (LC.const hc.le)
    split_ifs
    exacts [(hW i).le, zero_le_one]
  | @rankRescaling n μ μ' q hq hp _ h =>
    obtain ⟨c, hc, hp⟩ := hp
    have : den μ' = scl (fun _ => c) (scl (ext n q) (den μ)) := by
      funext x
      have h1 : ext n q (rk x) = q (rank x) := by
        have := rank_le x
        unfold ext
        rw [rk_eq, if_pos (by omega), Int.toNat_natCast]
      simp only [den, scl, hp, h1]
    rw [this]
    exact (h.scl (ext_LC hq)).scl (LC.const hc.le)

lemma den_mass (μ : PMF (Fin n → Bool)) : M (den μ) = 1 := by
  unfold M den
  rw [← ENNReal.toReal_sum (fun x _ => μ.apply_ne_top x), ← tsum_fintype (L := .unconditional _),
    μ.tsum_coe, ENNReal.toReal_one]

end OMA.PemantleAux

open OMA.PemantleAux in
theorem OMA.solution : type_of% @OMA.S_pemantle_rank_rescaling_class_negative_association.main := by
  intro n μ hμ T f g hf hg hfT hgT
  have hG := good_of_class hμ
  have key := neg_assoc hG.cl T g f hg hf hgT hfT _ (den μ)
    ⟨fun _ _ => 1, fun _ _ => zero_le_one, by funext x; simp [fld]⟩ rfl
  rw [den_mass, mul_one] at key
  have e : E (den μ) (fun x => g x * f x) = expect μ (fun x => f x * g x) :=
    Finset.sum_congr rfl fun x _ => by simp only [den]; ring
  rw [e] at key
  calc _ ≤ _ := key
    _ = _ := mul_comm _ _
