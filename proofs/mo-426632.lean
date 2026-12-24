import OMAStatements.S_mo_426632
import Mathlib
namespace OMA_H_O
open OMA.S_mo_426632
theorem half {α : Type} (S : Finset α) (f : α → α) (P : α → Prop) [DecidablePred P]
    (hS : ∀ t ∈ S, f t ∈ S) (hf : ∀ t ∈ S, f (f t) = t) (hP : ∀ t ∈ S, (P (f t) ↔ ¬ P t)) :
    S.card = 2 * (S.filter P).card := by
  have h : (S.filter P).card = (S.filter fun t => ¬ P t).card := by
    refine Finset.card_bij' (fun t _ => f t) (fun t _ => f t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨hS t ht.1, by rw [hP t ht.1]; exact not_not.mpr ht.2⟩
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨hS t ht.1, (hP t ht.1).2 ht.2⟩
    · intro t ht
      exact hf t (Finset.mem_filter.1 ht).1
    · intro t ht
      exact hf t (Finset.mem_filter.1 ht).1
  have := Finset.card_filter_add_card_filter_not (s := S) P
  omega
theorem quarter {α : Type} (S : Finset α) (f g : α → α) (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q]
    (hS : ∀ t ∈ S, f t ∈ S) (hf : ∀ t ∈ S, f (f t) = t) (hP : ∀ t ∈ S, (P (f t) ↔ ¬ P t))
    (gS : ∀ t ∈ S, g t ∈ S) (hg : ∀ t ∈ S, g (g t) = t) (hQ : ∀ t ∈ S, (Q (g t) ↔ ¬ Q t))
    (hPg : ∀ t ∈ S, P t → P (g t)) : 4 ∣ S.card := by
  have h1 := half S f P hS hf hP
  have h2 := half (S.filter P) g Q
    (fun t ht => by
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨gS t ht.1, hPg t ht.1 ht.2⟩)
    (fun t ht => hg t (Finset.mem_filter.1 ht).1)
    (fun t ht => hQ t (Finset.mem_filter.1 ht).1)
  omega
theorem key (S : Finset (ℤ × ℤ × ℤ)) (h1 : ∀ x y z, (x,y,z) ∈ S → (-x,y,z) ∈ S)
    (h2 : ∀ x y z, (x,y,z) ∈ S → (x,-y,z) ∈ S) (h3 : ∀ x y z, (x,y,z) ∈ S → (x,y,-z) ∈ S)
    (hc : (S.filter fun t => t.1 ≠ 0 ∧ t.2.1 = 0 ∧ t.2.2 = 0).card =
      (S.filter fun t => t.1 = 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 = 0).card) :
    ∃ k : ℕ, S.card = 4 * k + (S.filter fun t => t.1 = 0 ∧ t.2.1 = 0).card := by
  have m1 : 4 ∣ (S.filter fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0).card := by
    apply quarter _ (fun t => (-t.1, t.2.1, t.2.2)) (fun t => (t.1, -t.2.1, t.2.2))
      (fun t => 0 < t.1) (fun t => 0 < t.2.1) <;> rintro ⟨x,y,z⟩ ht <;>
      simp only [Finset.mem_filter, neg_neg] at ht ⊢
    · exact ⟨h1 _ _ _ ht.1, by omega⟩
    · omega
    · exact ⟨h2 _ _ _ ht.1, by omega⟩
    · omega
    · exact id
  have m2 : 4 ∣ (S.filter fun t => t.1 ≠ 0 ∧ t.2.1 = 0 ∧ t.2.2 ≠ 0).card := by
    apply quarter _ (fun t => (-t.1, t.2.1, t.2.2)) (fun t => (t.1, t.2.1, -t.2.2))
      (fun t => 0 < t.1) (fun t => 0 < t.2.2) <;> rintro ⟨x,y,z⟩ ht <;>
      simp only [Finset.mem_filter, neg_neg] at ht ⊢
    · exact ⟨h1 _ _ _ ht.1, by omega⟩
    · omega
    · exact ⟨h3 _ _ _ ht.1, by omega⟩
    · omega
    · exact id
  have m3 : 4 ∣ (S.filter fun t => t.1 = 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0).card := by
    apply quarter _ (fun t => (t.1, -t.2.1, t.2.2)) (fun t => (t.1, t.2.1, -t.2.2))
      (fun t => 0 < t.2.1) (fun t => 0 < t.2.2) <;> rintro ⟨x,y,z⟩ ht <;>
      simp only [Finset.mem_filter, neg_neg] at ht ⊢
    · exact ⟨h2 _ _ _ ht.1, by omega⟩
    · omega
    · exact ⟨h3 _ _ _ ht.1, by omega⟩
    · omega
    · exact id
  have m4 := half (S.filter fun t => t.1 ≠ 0 ∧ t.2.1 = 0 ∧ t.2.2 = 0)
    (fun t => (-t.1, t.2.1, t.2.2)) (fun t => 0 < t.1)
    (by
      rintro ⟨x,y,z⟩ ht
      simp only [Finset.mem_filter] at ht ⊢
      exact ⟨h1 _ _ _ ht.1, by omega⟩)
    (by rintro ⟨x,y,z⟩ ht; simp)
    (by
      rintro ⟨x,y,z⟩ ht
      simp only [Finset.mem_filter] at ht ⊢
      omega)
  have e : S.card = (S.filter fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0).card
      + (S.filter fun t => t.1 ≠ 0 ∧ t.2.1 = 0 ∧ t.2.2 ≠ 0).card
      + (S.filter fun t => t.1 = 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0).card
      + (S.filter fun t => t.1 ≠ 0 ∧ t.2.1 = 0 ∧ t.2.2 = 0).card
      + (S.filter fun t => t.1 = 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 = 0).card
      + (S.filter fun t => t.1 = 0 ∧ t.2.1 = 0).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    rintro ⟨x,y,z⟩ _
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;> simp [hx, hy, hz]
  obtain ⟨a1, m1⟩ := m1
  obtain ⟨a2, m2⟩ := m2
  obtain ⟨a3, m3⟩ := m3
  refine ⟨a1 + a2 + a3 + ((S.filter fun t => t.1 ≠ 0 ∧ t.2.1 = 0 ∧ t.2.2 = 0).filter fun t => 0 < t.1).card, ?_⟩
  omega
theorem sqb (t : ℤ) : t ≤ t^2 ∧ -t ≤ t^2 := by
  refine ⟨Int.le_self_sq t, ?_⟩
  have := Int.le_self_sq (-t)
  rwa [neg_sq] at this
theorem box1 (N : ℕ) (x y z : ℤ) (h : phi1 x y z = (N : ℤ)) : (x, y, z) ∈ box N := by
  unfold phi1 at h
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  have := sqb x; have := sqb y; have := sqb z
  have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem box2 (N : ℕ) (x y z : ℤ) (h : phi2 x y z = (N : ℤ)) : (x, y, z) ∈ box N := by
  unfold phi2 at h
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  have := sqb x; have := sqb y; have := sqb z
  have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
  have e1 : 3 * (N:ℤ) = (3*z-x)^2 + 5*x^2 + 6*y^2 := by rw [← h]; ring
  have e2 : 2 * (N:ℤ) = (2*x-z)^2 + 5*z^2 + 4*y^2 := by rw [← h]; ring
  have := sq_nonneg (3*z-x); have := sq_nonneg (2*x-z)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem four (N : ℕ) : ∃ m : ℤ, a N = (m : ℚ) := by
  let S := (box N).filter fun t ↦ phi1 t.1 t.2.1 t.2.2 = (N : ℤ)
  have mS : ∀ x y z, (x,y,z) ∈ S ↔ x^2+y^2+10*z^2 = (N:ℤ) := by
    intro x y z
    simp only [S, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨box1 N x y z h, h⟩⟩
  let T := ((box N).filter fun t ↦ phi2 t.1 t.2.1 t.2.2 = (N : ℤ)).image
    (fun t => (2*t.1-t.2.2, t.2.1, t.2.2))
  have cT : T.card = R2 N := by
    apply Finset.card_image_of_injective
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  have mT : ∀ u y z, (u,y,z) ∈ T ↔ ∃ x, u = 2*x - z ∧ 2*x^2+2*y^2+3*z^2-2*x*z = (N:ℤ) := by
    intro u y z
    simp only [T, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨x,y',z'⟩, ⟨_, h⟩, h1, h2, h3⟩
      simp only at h h1 h2 h3
      subst h2 h3
      exact ⟨x, h1.symm, h⟩
    · rintro ⟨x, h1, h⟩
      exact ⟨(x,y,z), ⟨box2 N x y z h, h⟩, h1.symm, rfl, rfl⟩
  obtain ⟨k1, e1⟩ := key S
    (by intro x y z h; rw [mS] at h ⊢; linear_combination h)
    (by intro x y z h; rw [mS] at h ⊢; linear_combination h)
    (by intro x y z h; rw [mS] at h ⊢; linear_combination h)
    (by
      refine Finset.card_bij' (fun t _ => (t.2.1, t.1, t.2.2)) (fun t _ => (t.2.1, t.1, t.2.2)) ?_ ?_ ?_ ?_
      · rintro ⟨x,y,z⟩ h
        simp only [Finset.mem_filter, mS] at h ⊢
        exact ⟨by linarith [h.1], h.2.2.1, h.2.1, h.2.2.2⟩
      · rintro ⟨x,y,z⟩ h
        simp only [Finset.mem_filter, mS] at h ⊢
        exact ⟨by linarith [h.1], h.2.2.1, h.2.1, h.2.2.2⟩
      · intros; rfl
      · intros; rfl)
  obtain ⟨k2, e2⟩ := key T
    (by
      intro u y z h; rw [mT] at h ⊢
      obtain ⟨x, h1, h⟩ := h
      exact ⟨z - x, by linarith, by linear_combination h⟩)
    (by
      intro u y z h; rw [mT] at h ⊢
      obtain ⟨x, h1, h⟩ := h
      exact ⟨x, h1, by linear_combination h⟩)
    (by
      intro u y z h; rw [mT] at h ⊢
      obtain ⟨x, h1, h⟩ := h
      exact ⟨x - z, by linarith, by linear_combination h⟩)
    (by
      refine Finset.card_bij' (fun t _ => (0, t.1/2, 0)) (fun t _ => (2*t.2.1, 0, 0)) ?_ ?_ ?_ ?_
      · rintro ⟨u,y,z⟩ h
        simp only [Finset.mem_filter, mT] at h ⊢
        obtain ⟨⟨x, h1, h⟩, h2, rfl, rfl⟩ := h
        have : u / 2 = x := by omega
        rw [this]
        exact ⟨⟨0, by ring, by linear_combination h⟩, by simp <;> omega⟩
      · rintro ⟨u,y,z⟩ h
        simp only [Finset.mem_filter, mT] at h ⊢
        obtain ⟨⟨x, h1, h⟩, rfl, h2, rfl⟩ := h
        have : x = 0 := by omega
        subst this
        exact ⟨⟨y, by ring, by linear_combination h⟩, by simp <;> omega⟩
      · rintro ⟨u,y,z⟩ h
        simp only [Finset.mem_filter, mT] at h
        obtain ⟨⟨x, h1, h⟩, h2, rfl, rfl⟩ := h
        simp only [Prod.mk.injEq, and_true]
        omega
      · rintro ⟨u,y,z⟩ h
        simp only [Finset.mem_filter, mT] at h
        obtain ⟨⟨x, h1, h⟩, rfl, h2, rfl⟩ := h
        simp only [Prod.mk.injEq, and_true, true_and]
        omega)
  have e3 : (S.filter fun t => t.1 = 0 ∧ t.2.1 = 0).card = (T.filter fun t => t.1 = 0 ∧ t.2.1 = 0).card := by
    refine Finset.card_bij' (fun t _ => (0, 0, 2*t.2.2)) (fun t _ => (0, 0, t.2.2/2)) ?_ ?_ ?_ ?_
    · rintro ⟨x,y,z⟩ h
      simp only [Finset.mem_filter, mS, mT] at h ⊢
      obtain ⟨h, rfl, rfl⟩ := h
      exact ⟨⟨z, by ring, by linear_combination h⟩, by simp⟩
    · rintro ⟨u,y,z⟩ h
      simp only [Finset.mem_filter, mS, mT] at h ⊢
      obtain ⟨⟨x, h1, h⟩, rfl, rfl⟩ := h
      have hz : z = 2*x := by omega
      have : z / 2 = x := by omega
      rw [this]
      subst hz
      exact ⟨by linear_combination h, by simp⟩
    · rintro ⟨x,y,z⟩ h
      simp only [Finset.mem_filter] at h
      obtain ⟨h, rfl, rfl⟩ := h
      simp
    · rintro ⟨u,y,z⟩ h
      simp only [Finset.mem_filter, mT] at h
      obtain ⟨⟨x, h1, h⟩, rfl, rfl⟩ := h
      simp only [Prod.mk.injEq, true_and]
      omega
  have e0 : S.card = R1 N := rfl
  refine ⟨(k1:ℤ) - k2, ?_⟩
  unfold a
  rw [← e0, ← cT, e1, e2, e3]
  push_cast
  ring
theorem z1 : ∀ x y z : ZMod 16, x^2+y^2+10*z^2 ≠ 6 := by decide +kernel
theorem z2 : ∀ x y z : ZMod 16, 2*x^2+2*y^2+3*z^2-2*x*z ≠ 6 := by decide +kernel
theorem z3 : ∀ x y z : ZMod 8, x^2+y^2+10*z^2 = 0 → 4*x=0 ∧ 4*y=0 ∧ 4*z=0 := by decide +kernel
theorem z4 : ∀ x y z : ZMod 8, 2*x^2+2*y^2+3*z^2-2*x*z = 0 → 4*x=0 ∧ 4*y=0 ∧ 4*z=0 := by
  decide +kernel
theorem ev (x : ℤ) (h : 4 * (x : ZMod 8) = 0) : ∃ w, x = 2 * w := by
  have h' : ((4 * x : ℤ) : ZMod 8) = 0 := by push_cast; exact h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*x) 8).1 h'
  exact ⟨x/2, by push_cast at this; omega⟩
theorem c16 (m : ℕ) : (((16 * m + 6 : ℤ)) : ZMod 16) = 6 := by
  push_cast
  have : (16 : ZMod 16) = 0 := by decide
  rw [this]; ring
theorem c8 (k m : ℕ) : (((4^(k+1) * (16 * m + 6) : ℤ)) : ZMod 8) = 0 := by
  have : (4^(k+1) * (16 * m + 6) : ℤ) = 8 * (4^k * (8*m+3)) := by ring
  rw [this, Int.cast_mul]
  have : ((8 : ℤ) : ZMod 8) = 0 := by decide
  rw [this, zero_mul]
theorem n1 (m k : ℕ) : ∀ x y z : ℤ, phi1 x y z ≠ (4 ^ k * (16 * m + 6) : ℤ) := by
  unfold phi1
  induction k with
  | zero =>
    intro x y z h
    rw [pow_zero, one_mul] at h
    have := congrArg (Int.cast : ℤ → ZMod 16) h
    rw [c16] at this
    push_cast at this
    exact z1 _ _ _ this
  | succ k ih =>
    intro x y z h
    have := congrArg (Int.cast : ℤ → ZMod 8) h
    rw [c8] at this
    push_cast at this
    obtain ⟨hx, hy, hz⟩ := z3 _ _ _ this
    obtain ⟨x, rfl⟩ := ev _ hx
    obtain ⟨y, rfl⟩ := ev _ hy
    obtain ⟨z, rfl⟩ := ev _ hz
    apply ih x y z
    rw [pow_succ (4:ℤ) k] at h
    linarith
theorem n2 (m k : ℕ) : ∀ x y z : ℤ, phi2 x y z ≠ (4 ^ k * (16 * m + 6) : ℤ) := by
  unfold phi2
  induction k with
  | zero =>
    intro x y z h
    rw [pow_zero, one_mul] at h
    have := congrArg (Int.cast : ℤ → ZMod 16) h
    rw [c16] at this
    push_cast at this
    exact z2 _ _ _ this
  | succ k ih =>
    intro x y z h
    have := congrArg (Int.cast : ℤ → ZMod 8) h
    rw [c8] at this
    push_cast at this
    obtain ⟨hx, hy, hz⟩ := z4 _ _ _ this
    obtain ⟨x, rfl⟩ := ev _ hx
    obtain ⟨y, rfl⟩ := ev _ hy
    obtain ⟨z, rfl⟩ := ev _ hz
    apply ih x y z
    rw [pow_succ (4:ℤ) k] at h
    linarith
theorem r1 (m k : ℕ) : R1 (4 ^ k * (16 * m + 6)) = 0 := by
  unfold R1
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ h
  push_cast at h
  exact n1 m k _ _ _ h
theorem r2 (m k : ℕ) : R2 (4 ^ k * (16 * m + 6)) = 0 := by
  unfold R2
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ h
  push_cast at h
  exact n2 m k _ _ _ h
theorem cb (N : ℕ) : (box N).card = (2*N+1)^3 := by
  unfold box
  simp only [Finset.card_product, Int.card_Icc]
  have : ((N:ℤ) + 1 - -(N:ℤ)).toNat = 2*N+1 := by omega
  rw [this]; ring
theorem ab (n : ℕ) : |((a n : ℚ) : ℝ)| ≤ 27 * (n:ℝ)^3 + 1 := by
  have h1 : R1 n ≤ (2*n+1)^3 := by rw [← cb]; exact Finset.card_filter_le _ _
  have h2 : R2 n ≤ (2*n+1)^3 := by rw [← cb]; exact Finset.card_filter_le _ _
  have h3 : (2*n+1)^3 ≤ 27*n^3+1 := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · norm_num
    · calc (2*n+1)^3 ≤ (3*n)^3 := Nat.pow_le_pow_left (by omega) 3
        _ = 27*n^3 := by ring
        _ ≤ _ := by omega
  have h1' : (R1 n : ℝ) ≤ 27 * (n:ℝ)^3 + 1 := by exact_mod_cast h1.trans h3
  have h2' : (R2 n : ℝ) ≤ 27 * (n:ℝ)^3 + 1 := by exact_mod_cast h2.trans h3
  have p1 : (0:ℝ) ≤ R1 n := Nat.cast_nonneg _
  have p2 : (0:ℝ) ≤ R2 n := Nat.cast_nonneg _
  unfold a
  push_cast
  rw [abs_le]
  constructor <;> linarith
theorem sm (q : ℂ) (hq : ‖q‖ < 1) : Summable fun n : ℕ ↦ ‖((a n : ℚ) : ℂ) * q ^ n‖ := by
  have hr : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [norm_norm]
  have s1 := (summable_pow_mul_geometric_of_norm_lt_one 3 hr).mul_left 27
  have s2 := summable_geometric_of_lt_one (norm_nonneg q) hq
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (s1.add s2)
  rw [norm_mul, norm_pow]
  have e : ‖((a n : ℚ) : ℂ)‖ = |((a n : ℚ) : ℝ)| := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [e]
  have := mul_le_mul_of_nonneg_right (ab n) (pow_nonneg (norm_nonneg q) n)
  linarith
end OMA_H_O
open OMA.S_mo_426632 in
theorem OMA.solution : type_of% @OMA.S_mo_426632.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, OMA_H_O.box1, OMA_H_O.box2, OMA_H_O.four, ?_, ?_, OMA_H_O.sm⟩
  · intro x y z
    unfold phi1
    refine ⟨by positivity, fun h => ?_, by rintro ⟨rfl, rfl, rfl⟩; norm_num⟩
    have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), pow_eq_zero_iff two_ne_zero |>.1 (by linarith), pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩
  · intro x y z
    unfold phi2
    have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
    have := sq_nonneg (x - z)
    have e : 2 * x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 - 2 * x * z = x^2 + 2*y^2 + 2*z^2 + (x-z)^2 := by ring
    rw [e]
    refine ⟨by positivity, fun h => ?_, by rintro ⟨rfl, rfl, rfl⟩; norm_num⟩
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), pow_eq_zero_iff two_ne_zero |>.1 (by linarith), pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩
  · rw [Matrix.det_fin_three]; rfl
  · rw [Matrix.det_fin_three]; rfl
  · have h : box 0 = {(0,0,0)} := by rfl
    simp [a, R1, R2, h, Finset.filter_singleton, phi1, phi2]
  · intro k m
    refine ⟨OMA_H_O.n1 m k, OMA_H_O.n2 m k, OMA_H_O.r1 m k, OMA_H_O.r2 m k, ?_⟩
    unfold a
    rw [OMA_H_O.r1, OMA_H_O.r2]; norm_num
