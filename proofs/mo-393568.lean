import OMAStatements.S_mo_393568
import Mathlib

namespace OMA

open OMA.S_mo_393568 in
theorem angle_scale (M a b c : ℝ) (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    angle (M * a) (M * b) (M * c) = angle a b c := by
  unfold angle
  congr 1
  have h1 : M * b / (M * a + M * b) = b / (a + b) := by
    rw [← mul_add, mul_div_mul_left _ _ hM.ne']
  have h2 : M * c / (M * a + M * c) = c / (a + c) := by
    rw [← mul_add, mul_div_mul_left _ _ hM.ne']
  rw [h1, h2]

theorem frac_props (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < b / (a + b) ∧ b / (a + b) < 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]; linarith

theorem frac_le (a b b' : ℝ) (ha : 0 < a) (hb : 0 < b) (h : b ≤ b') :
    b / (a + b) ≤ b' / (a + b') := by
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

theorem frac_lt (a b b' : ℝ) (ha : 0 < a) (hb : 0 < b) (h : b < b') :
    b / (a + b) < b' / (a + b') := by
  rw [div_lt_div_iff₀ (by positivity) (by linarith)]
  nlinarith

open OMA.S_mo_393568 in
theorem angle_mono (a b c b' c' : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : b ≤ b') (h2 : c ≤ c') : angle a b c ≤ angle a b' c' := by
  unfold angle
  apply Real.arccos_le_arccos
  have e1 := frac_le a b b' ha hb h1
  have e2 := frac_le a c c' ha hc h2
  obtain ⟨p1, _⟩ := frac_props a b ha hb
  obtain ⟨p2, _⟩ := frac_props a c ha hc
  nlinarith [mul_le_mul e1 e2 p2.le (by linarith)]

open OMA.S_mo_393568 in
theorem angle_strict (a b c b' c' : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : b < b') (h2 : c ≤ c') : angle a b c < angle a b' c' := by
  unfold angle
  have e1 := frac_lt a b b' ha hb h1
  have e2 := frac_le a c c' ha hc h2
  obtain ⟨p1, _⟩ := frac_props a b ha hb
  obtain ⟨p2, _⟩ := frac_props a c ha hc
  obtain ⟨q1, q1'⟩ := frac_props a b' ha (by linarith)
  obtain ⟨q2, q2'⟩ := frac_props a c' ha (by linarith)
  have hm := mul_lt_mul e1 e2 p2 (by linarith)
  have hq : b' / (a + b') * (c' / (a + c')) < 1 := by nlinarith
  apply Real.arccos_lt_arccos
  · nlinarith
  · nlinarith
  · nlinarith [mul_pos p1 p2]

end OMA

open OMA.S_mo_393568 in
theorem OMA.solution : type_of% @OMA.S_mo_393568.main := by
  intro V _ _ corners B hpath P Q
  set r : V → ℝ := fun v => Q.radius v / P.radius v with hr
  obtain ⟨v0, hv0⟩ := Finite.exists_max r
  set M := r v0 with hMdef
  have hM : 0 < M := div_pos (Q.pos v0) (P.pos v0)
  have hle : ∀ y, Q.radius y ≤ M * P.radius y := by
    intro y
    have := hv0 y
    simp only [hr] at this
    rwa [div_le_iff₀ (P.pos y)] at this
  have key : ∀ x, x ∉ B → r x = M → ∀ t ∈ corners x, r t.1 = M := by
    intro x hxB hx t ht
    have hQx : Q.radius x = M * P.radius x := by
      simp only [hr] at hx
      rw [div_eq_iff (P.pos x).ne'] at hx
      exact hx
    have hterm : ∀ s ∈ corners x, angle (Q.radius x) (Q.radius s.1) (Q.radius s.2)
        ≤ angle (P.radius x) (P.radius s.1) (P.radius s.2) := by
      intro s _
      rw [hQx, ← OMA.angle_scale M (P.radius x) (P.radius s.1) (P.radius s.2) hM
        (P.pos _) (P.pos _) (P.pos _)]
      exact OMA.angle_mono _ _ _ _ _ (by have := P.pos x; positivity) (Q.pos _) (Q.pos _)
        (hle _) (hle _)
    have hsum := (Finset.sum_eq_sum_iff_of_le hterm).1 (by rw [Q.flat x hxB, P.flat x hxB])
    have heq := hsum t ht
    by_contra hne
    have hlt : Q.radius t.1 < M * P.radius t.1 := by
      rcases (hle t.1).lt_or_eq with h | h
      · exact h
      · exfalso; apply hne
        simp only [hr]
        rw [div_eq_iff (P.pos _).ne']; exact h
    have := OMA.angle_strict (M * P.radius x) (Q.radius t.1) (Q.radius t.2)
      (M * P.radius t.1) (M * P.radius t.2) (by have := P.pos x; positivity) (Q.pos _) (Q.pos _)
      hlt (hle _)
    rw [OMA.angle_scale M _ _ _ hM (P.pos _) (P.pos _) (P.pos _), ← hQx] at this
    linarith
  obtain ⟨w0, hw0B, hrel⟩ := hpath v0
  have claim : r w0 = M ∨ ∃ w ∈ B, r w = M := by
    clear hw0B
    induction hrel with
    | refl => exact Or.inl rfl
    | tail _ hxy ih =>
      rcases ih with h | h
      · rename_i x y _
        by_cases hxB : x ∈ B
        · exact Or.inr ⟨x, hxB, h⟩
        · obtain ⟨z, hz⟩ := hxy
          exact Or.inl (key x hxB h (y, z) hz)
      · exact Or.inr h
  have claim' : ∃ w ∈ B, r w = M := by
    rcases claim with h | h
    · exact ⟨w0, hw0B, h⟩
    · exact h
  obtain ⟨w, hwB, hw⟩ := claim'
  refine ⟨w, hwB, fun v => ?_⟩
  have h1 := hv0 v
  have h2 : r w = M := hw
  show r v ≤ r w
  rw [h2]; exact h1
