import OMAStatements.S_mo_499572
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

open OMA.S_mo_499572

namespace OMA.P_mo_499572

abbrev M := Matrix (Fin 2) (Fin 2) ℤ

lemma gl (A : M) : IsGL2Z A ↔ A.det = 1 ∨ A.det = -1 := by
  rw [IsGL2Z, ← isUnit_iff_exists, Matrix.isUnit_iff_isUnit_det, Int.isUnit_iff]

lemma small {a : ℤ} (h : 3 * a^2 ≤ 4) : -1 ≤ a ∧ a ≤ 1 := by
  by_contra hn
  have hab : 2 ≤ |a| := by
    rw [le_abs]
    omega
  have hs := (sq_le_sq (a := (2 : ℤ)) (b := a)).2 (by simpa using hab)
  nlinarith

lemma bounds {a b k : ℤ} (hk : k = 0 ∨ k = 1)
    (h : a^2 + k*a*b + b^2 ≤ 1) : (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) := by
  rcases hk with rfl | rfl <;>
    exact ⟨small (by nlinarith [sq_nonneg (2*b+a), sq_nonneg b]),
      small (by nlinarith [sq_nonneg (2*a+b), sq_nonneg a])⟩

lemma rot6_add : rot6 = rot3 + 1 := by decide +kernel

lemma comm6 (A : M) : A * rot6 = rot6 * A ↔ A * rot3 = rot3 * A := by
  simp [rot6_add, mul_add, add_mul]

lemma rot4_class (A : M) (h : IsGL2Z A) (comm : A * rot4 = rot4 * A) :
    A = 1 ∨ A = -1 ∨ A = rot4 ∨ A = -rot4 := by
  have hc := congrFun (congrFun comm 0) 0
  have hd := congrFun (congrFun comm 0) 1
  norm_num [rot4, Matrix.mul_apply, Fin.sum_univ_two] at hc hd
  have hc' : A 1 0 = -A 0 1 := by omega
  have hd' : A 1 1 = A 0 0 := by omega
  rw [gl, Matrix.det_fin_two, hc', hd'] at h
  obtain ⟨⟨hal, hau⟩, ⟨hbl, hbu⟩⟩ := bounds (a := A 0 0) (b := A 0 1) (k := 0) (Or.inl rfl)
    (by rcases h with h | h <;> nlinarith)
  interval_cases ha' : A 0 0 <;> interval_cases hb' : A 0 1 <;>
    norm_num [ha', hb'] at h <;>
    norm_num [← Matrix.ext_iff, Fin.forall_fin_two, Matrix.one_apply, rot4, hc', hd', ha', hb']

lemma rot3_class (A : M) (h : IsGL2Z A) (comm : A * rot3 = rot3 * A) :
    A = 1 ∨ A = -1 ∨ A = rot3 ∨ A = -rot3 ∨ A = rot3 * rot3 ∨ A = -(rot3 * rot3) := by
  have hc := congrFun (congrFun comm 0) 0
  have hd := congrFun (congrFun comm 0) 1
  norm_num [rot3, Matrix.mul_apply, Fin.sum_univ_two] at hc hd
  have hc' : A 1 0 = -A 0 1 := by omega
  have hd' : A 1 1 = A 0 0 + A 0 1 := by omega
  rw [gl, Matrix.det_fin_two, hc', hd'] at h
  obtain ⟨⟨hal, hau⟩, ⟨hbl, hbu⟩⟩ := bounds (a := A 0 0) (b := A 0 1) (k := 1) (Or.inr rfl)
    (by rcases h with h | h <;> nlinarith)
  interval_cases ha' : A 0 0 <;> interval_cases hb' : A 0 1 <;>
    norm_num [ha', hb'] at h <;>
    norm_num [← Matrix.ext_iff, Fin.forall_fin_two, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_two, rot3, hc', hd', ha', hb']

lemma rect_class (A : M) (h : IsGL2Z A) (comm : A * reflRect = reflRect * A) :
    A = 1 ∨ A = -1 ∨ A = reflRect ∨ A = -reflRect := by
  have hb := congrFun (congrFun comm 0) 1
  have hc := congrFun (congrFun comm 1) 0
  norm_num [reflRect, Matrix.mul_apply, Fin.sum_univ_two] at hb hc
  have hb' : A 0 1 = 0 := by omega
  have hc' : A 1 0 = 0 := by omega
  have hd := (gl A).1 h
  rw [Matrix.det_fin_two, hb', hc', zero_mul, sub_zero] at hd
  rw [Int.mul_eq_one_iff_eq_one_or_neg_one, Int.mul_eq_neg_one_iff_eq_one_or_neg_one] at hd
  rcases hd with (⟨ha, hd⟩ | ⟨ha, hd⟩) | (⟨ha, hd⟩ | ⟨ha, hd⟩) <;>
    norm_num [← Matrix.ext_iff, Fin.forall_fin_two, Matrix.one_apply, reflRect, ha, hb', hc', hd]

lemma rhomb_class (A : M) (h : IsGL2Z A) (comm : A * reflRhomb = reflRhomb * A) :
    A = 1 ∨ A = -1 ∨ A = reflRhomb ∨ A = -reflRhomb := by
  have hc := congrFun (congrFun comm 0) 0
  have hd := congrFun (congrFun comm 0) 1
  norm_num [reflRhomb, Matrix.mul_apply, Fin.sum_univ_two] at hc hd
  have hc' : A 1 0 = A 0 1 := by omega
  have hd' : A 1 1 = A 0 0 := by omega
  have hd := (gl A).1 h
  rw [Matrix.det_fin_two, hc', hd'] at hd
  have hf : (A 0 0 - A 0 1) * (A 0 0 + A 0 1) = 1 ∨
      (A 0 0 - A 0 1) * (A 0 0 + A 0 1) = -1 := by
    rwa [show (A 0 0 - A 0 1) * (A 0 0 + A 0 1) =
      A 0 0 * A 0 0 - A 0 1 * A 0 1 by ring]
  rw [Int.mul_eq_one_iff_eq_one_or_neg_one, Int.mul_eq_neg_one_iff_eq_one_or_neg_one] at hf
  norm_num [← Matrix.ext_iff, Fin.forall_fin_two, Matrix.one_apply, reflRhomb, hc', hd']
  omega

lemma flip (A S X Y : M) (hs : S * S = 1) (hy : S * Y = X * S)
    (h : IsGL2Z A) (hc : A * X = Y * A) :
    ∃ B, A = S * B ∧ IsGL2Z B ∧ B * X = X * B := by
  have hu (T : M) : IsGL2Z T ↔ IsUnit T := by rw [IsGL2Z, isUnit_iff_exists]
  refine ⟨S * A, by rw [← mul_assoc, hs, one_mul],
    (hu _).2 (((hu _).1 ⟨S, hs, hs⟩).mul ((hu _).1 h)), ?_⟩
  rw [mul_assoc, hc, ← mul_assoc, hy, mul_assoc]

lemma rat_window {z l u : ℤ} (hl : (l : ℚ) < z) (hu : (z : ℚ) < u) : l < z ∧ z < u :=
  ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

lemma half (t : ℚ) (h₀ : 0 ≤ t) (h₁ : t < 1) :
    (∃ z : ℤ, -2 * t = z) ↔ t = 0 ∨ t = 1 / 2 := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hl, hu⟩ := rat_window (l := -2) (u := 1) (z := z)
      (by norm_num; linarith) (by norm_num; linarith)
    interval_cases z <;> norm_num at hz <;> first | left; linarith | right; linarith
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩

end OMA.P_mo_499572

open OMA.P_mo_499572

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_499572.main := by
  refine ⟨by decide +kernel, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro A _
    simp [rot2]
  · intro A
    refine ⟨fun h ↦ rot4_class A h.1 h.2, ?_⟩
    rintro (rfl | rfl | rfl | rfl) <;> rw [gl] <;> decide +kernel
  · intro A
    refine ⟨fun h ↦ rot3_class A h.1 h.2, ?_⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [gl] <;> decide +kernel
  · intro A
    rw [comm6]
    refine ⟨fun h ↦ rot3_class A h.1 h.2, ?_⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [gl] <;> decide +kernel
  · intro A
    refine ⟨fun h ↦ rect_class A h.1 h.2, ?_⟩
    rintro (rfl | rfl | rfl | rfl) <;> rw [gl] <;> decide +kernel
  · intro A
    refine ⟨fun h ↦ rhomb_class A h.1 h.2, ?_⟩
    rintro (rfl | rfl | rfl | rfl) <;> rw [gl] <;> decide +kernel
  · intro A
    constructor
    · rintro ⟨h, h4, hs⟩
      rcases rot4_class A h h4 with rfl | rfl | rfl | rfl
      all_goals first | (left; rfl) | (right; rfl) | (exfalso; revert hs; decide +kernel)
    · rintro (rfl | rfl) <;> rw [gl] <;> decide +kernel
  · intro A
    constructor
    · rintro ⟨h, h3, hs⟩
      rcases rot3_class A h h3 with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (left; rfl) | (right; rfl) | (exfalso; revert hs; decide +kernel)
    · rintro (rfl | rfl) <;> rw [gl] <;> decide +kernel
  · intro A
    rw [comm6]
    constructor
    · rintro ⟨h, h3, hs⟩
      rcases rot3_class A h h3 with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (left; rfl) | (right; rfl) | (exfalso; revert hs; decide +kernel)
    · rintro (rfl | rfl) <;> rw [gl] <;> decide +kernel
  · intro A
    constructor
    · rintro ⟨h, hc | hc⟩
      · rcases rot4_class A h hc with rfl | rfl | rfl | rfl <;> decide +kernel
      · obtain ⟨B, rfl, hb, hc'⟩ :=
          flip A reflRect rot4 (-rot4) (by decide +kernel) (by decide +kernel) h hc
        rcases rot4_class B hb hc' with rfl | rfl | rfl | rfl <;> decide +kernel
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [gl] <;> decide +kernel
  · intro A
    constructor
    · rintro ⟨h, hc | hc⟩
      · rcases rot3_class A h hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      · obtain ⟨B, rfl, hb, hc'⟩ :=
          flip A reflRhomb rot3 (rot3 * rot3) (by decide +kernel) (by decide +kernel) h hc
        rcases rot3_class B hb hc' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        rw [gl] <;> decide +kernel
  · intro t1 t2 h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_, half t2 h3 h4, ?_⟩
    · constructor
      · rintro ⟨z1, z2, hz1, hz2⟩
        rcases (half t1 h1 h2).1 ⟨z1, hz1⟩ with rfl | rfl <;>
          rcases (half t2 h3 h4).1 ⟨z2, hz2⟩ with rfl | rfl <;> decide +kernel
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨0, 0, by norm_num, by norm_num⟩
        · exact ⟨-1, 0, by norm_num, by norm_num⟩
        · exact ⟨0, -1, by norm_num, by norm_num⟩
        · exact ⟨-1, -1, by norm_num, by norm_num⟩
    · constructor
      · rintro ⟨z1, z2, hz1, hz2⟩
        obtain ⟨hl, hu⟩ := rat_window (l := -2) (u := 1) (z := z1)
          (by norm_num; linarith) (by norm_num; linarith)
        obtain ⟨hl', hu'⟩ := rat_window (l := -1) (u := 1) (z := z2)
          (by norm_num; linarith) (by norm_num; linarith)
        interval_cases z1 <;> interval_cases z2 <;> norm_num at hz1 hz2 <;>
          first | (left; constructor <;> linarith) | (right; constructor <;> linarith)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨0, 0, by norm_num, by norm_num⟩
        · exact ⟨-1, 0, by norm_num, by norm_num⟩
    · constructor
      · rintro ⟨z1, z2, hz1, hz2⟩
        obtain ⟨hl, hu⟩ := rat_window (l := -2) (u := 1) (z := z1)
          (by norm_num; linarith) (by norm_num; linarith)
        obtain ⟨hl', hu'⟩ := rat_window (l := -2) (u := 1) (z := z2)
          (by norm_num; linarith) (by norm_num; linarith)
        interval_cases z1 <;> interval_cases z2 <;> norm_num at hz1 hz2 <;>
          first | (exfalso; linarith) | (left; constructor <;> linarith) |
            (right; left; constructor <;> linarith) | (right; right; constructor <;> linarith)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨0, 0, by norm_num, by norm_num⟩
        · exact ⟨-1, -1, by norm_num, by norm_num⟩
        · exact ⟨-1, 0, by norm_num, by norm_num⟩
    · constructor
      · rintro ⟨z1, z2, hz1, hz2⟩
        obtain ⟨hl, hu⟩ := rat_window (l := -1) (u := 1) (z := z1)
          (by norm_num; linarith) (by norm_num; linarith)
        obtain ⟨hl', hu'⟩ := rat_window (l := -1) (u := 1) (z := z2)
          (by norm_num; linarith) (by norm_num; linarith)
        interval_cases z1 <;> interval_cases z2 <;> norm_num at hz1 hz2 <;>
          constructor <;> linarith
      · rintro ⟨rfl, rfl⟩
        exact ⟨0, 0, by norm_num, by norm_num⟩
    · constructor
      · rintro ⟨z1, _, hz1, _⟩
        obtain ⟨hl, hu⟩ := rat_window (l := -1) (u := 1) (z := z1)
          (by norm_num; linarith) (by norm_num; linarith)
        interval_cases z1
        norm_num at hz1
        linarith
      · rintro rfl
        exact ⟨0, 0, by simp, by simp⟩
