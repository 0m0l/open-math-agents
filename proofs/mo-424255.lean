import OMAStatements.S_mo_424255
import Mathlib
-- Credit: @pankajarm
namespace OMA.X210w8E

open OMA.S_mo_424255

variable {k : Type} [Field k]

lemma quart_red (F : Fin 15 → k) (h0 : F 0 = 0) (h1 : F 1 = 0) (h2 : F 2 = 0) (x y z : k) :
    evalQuartic F x y z = evalQ2 F x y * z ^ 2 + evalC3 F x y * z + evalF4 F x y := by
  unfold evalQuartic; rw [h0, h1, h2]; ring

lemma q2_00 (F : Fin 15 → k) : evalQ2 F 0 0 = 0 := by unfold evalQ2; ring
lemma c3_00 (F : Fin 15 → k) : evalC3 F 0 0 = 0 := by unfold evalC3; ring
lemma f4_00 (F : Fin 15 → k) : evalF4 F 0 0 = 0 := by unfold evalF4; ring

lemma c3_hom (F : Fin 15 → k) (c x y : k) : evalC3 F (c * x) (c * y) = c ^ 3 * evalC3 F x y := by
  unfold evalC3; ring
lemma f4_hom (F : Fin 15 → k) (c x y : k) : evalF4 F (c * x) (c * y) = c ^ 4 * evalF4 F x y := by
  unfold evalF4; ring

lemma xy_of_ne (F : Fin 15 → k) (x y : k) (h : evalC3 F x y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨rfl, rfl⟩ := hc
  exact h (c3_00 F)

lemma xy_of_ne_q (F : Fin 15 → k) (x y : k) (h : evalQ2 F x y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨rfl, rfl⟩ := hc
  exact h (q2_00 F)

lemma sing_iff (F : Fin 15 → k) (h2 : (2 : k) ≠ 0) :
    isSingularDP2 F 0 0 1 0 ↔ F 0 = 0 ∧ F 1 = 0 ∧ F 2 = 0 := by
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  unfold isSingularDP2 onDelPezzo2 dQuarticDx dQuarticDy dQuarticDz evalQuartic
  simp only [q2_00, c3_00, f4_00]
  constructor
  · rintro ⟨⟨_, he⟩, _, hx, hy, hz⟩
    refine ⟨?_, ?_, ?_⟩
    · have : F 0 = 0 := by linear_combination -he
      exact this
    · linear_combination hx
    · linear_combination hy
  · rintro ⟨a, b, c⟩
    refine ⟨⟨Or.inr (Or.inr (Or.inl one_ne_zero)), ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [a, b, c]; ring
    · ring
    · rw [b]; ring
    · rw [c]; ring
    · rw [a, b, c]; ring

lemma not_cone_pt (F : Fin 15 → k) (h0 : F 0 = 0) (h1 : F 1 = 0) (h2' : F 2 = 0)
    (x y z w : k) (hon : onDelPezzo2 F x y z w) (hne : ¬ equivP1112 (0, 0, 1, 0) (x, y, z, w)) :
    x ≠ 0 ∨ y ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨rfl, rfl⟩ := hc
  obtain ⟨hnz, hw⟩ := hon
  rw [quart_red F h0 h1 h2', q2_00, c3_00, f4_00] at hw
  have hw0 : w = 0 := by
    have : w ^ 2 = 0 := by rw [hw]; ring
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  subst hw0
  have hz : z ≠ 0 := by
    rcases hnz with h | h | h | h
    · exact absurd rfl h
    · exact absurd rfl h
    · exact h
    · exact absurd rfl h
  exact hne ⟨z, hz, by simp, by simp, by simp, by simp⟩

lemma cone_of_xy (x y w : k) (h : x ≠ 0 ∨ y ≠ 0) :
    onQuadricCone (x ^ 2) (x * y) (y ^ 2) w := by
  refine ⟨?_, by ring⟩
  rcases h with h | h
  · exact Or.inl (pow_ne_zero 2 h)
  · exact Or.inr (Or.inr (Or.inl (pow_ne_zero 2 h)))

lemma lift_cone (u₀ u₁ u₂ u₃ : k) (hc : u₀ * u₂ = u₁ ^ 2) (h : u₀ ≠ 0 ∨ u₁ ≠ 0 ∨ u₂ ≠ 0) :
    (u₀ ≠ 0 ∧ equivP3 (veronese u₀ u₁ (u₀ * u₃)) (u₀, u₁, u₂, u₃)) ∨
    (u₀ = 0 ∧ u₁ = 0 ∧ u₂ ≠ 0 ∧ equivP3 (veronese 0 u₂ (u₂ * u₃)) (u₀, u₁, u₂, u₃)) := by
  by_cases h0 : u₀ = 0
  · right
    have h1 : u₁ = 0 := by
      have : u₁ ^ 2 = 0 := by rw [← hc, h0]; ring
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have h2 : u₂ ≠ 0 := by
      rcases h with h | h | h
      · exact absurd h0 h
      · exact absurd h1 h
      · exact h
    refine ⟨h0, h1, h2, u₂⁻¹, inv_ne_zero h2, ?_, ?_, ?_, ?_⟩ <;>
      simp only [veronese, h0, h1] <;> field_simp <;> ring
  · left
    refine ⟨h0, u₀⁻¹, inv_ne_zero h0, ?_, ?_, ?_, ?_⟩ <;> simp only [veronese] <;> field_simp
    linear_combination hc

theorem solution' : type_of% @OMA.S_mo_424255.main := by
  intro k _ h2 F
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  refine ⟨?_, ?_, sing_iff F h2, ?_⟩
  · rintro ⟨_, h⟩
    unfold evalQuartic at h
    simp only [q2_00, c3_00, f4_00] at h
    have : (1 : k) = 0 := by linear_combination h
    exact one_ne_zero this
  · rintro x y z w ⟨⟨_, hw⟩, h2w, hx, hy, hz⟩
    have w0 : w = 0 := by
      rcases mul_eq_zero.1 h2w with h | h
      · exact absurd h h2
      · exact h
    subst w0
    exact ⟨rfl, by rw [← hw]; ring, hx, hy, hz⟩
  intro hsing
  obtain ⟨f0, f1, f2⟩ := (sing_iff F h2).1 hsing
  have hred := quart_red F f0 f1 f2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z w hon hne
    have hxy := not_cone_pt F f0 f1 f2 x y z w hon hne
    exact ⟨hxy, cone_of_xy x y w hxy⟩
  · rintro ⟨p1, p2, p3, p4⟩ ⟨q1, q2, q3, q4⟩ ⟨t, ht, e1, e2, e3, e4⟩
    simp only at e1 e2 e3 e4
    refine ⟨t ^ 2, pow_ne_zero 2 ht, ?_, ?_, ?_, ?_⟩ <;> simp only [veronese] <;>
      simp only [e1, e2, e4] <;> ring
  · intro u₀ u₁ u₂ u₃ ⟨_, hc⟩ h
    rcases lift_cone u₀ u₁ u₂ u₃ hc h with ⟨h0, he⟩ | ⟨_, _, h2', he⟩
    · exact ⟨_, _, _, Or.inl h0, he⟩
    · exact ⟨_, _, _, Or.inr h2', he⟩
  · intro x₁ y₁ w₁ x₂ y₂ w₂ hxy
    constructor
    · rintro ⟨t, ht, e1, e2, e3, e4⟩
      simp only [veronese] at e1 e2 e3 e4
      rcases hxy with hx | hy
      · have hx2 : x₂ ≠ 0 := by
          intro h; rw [h] at e1
          have : t * x₁ ^ 2 = 0 := by rw [← e1]; ring
          exact mul_ne_zero ht (pow_ne_zero 2 hx) this
        obtain ⟨s, hsdef⟩ : ∃ s, s = x₂ / x₁ := ⟨_, rfl⟩
        have hs : s * x₁ = x₂ := by rw [hsdef]; field_simp
        have hts : t = s ^ 2 := by
          apply mul_right_cancel₀ (pow_ne_zero 2 hx)
          rw [← e1, ← hs]; ring
        have hsne : s ≠ 0 := by rintro h; rw [h] at hs; exact hx2 (by rw [← hs]; ring)
        refine ⟨s, hsne, hs.symm, ?_, ?_⟩
        · show y₂ = s * y₁
          apply mul_left_cancel₀ (mul_ne_zero hsne hx)
          linear_combination e2 + y₂ * hs + x₁ * y₁ * hts
        · show w₂ = s ^ 2 * w₁
          rw [e4, hts]
      · have hy2 : y₂ ≠ 0 := by
          intro h; rw [h] at e3
          have : t * y₁ ^ 2 = 0 := by rw [← e3]; ring
          exact mul_ne_zero ht (pow_ne_zero 2 hy) this
        obtain ⟨s, hsdef⟩ : ∃ s, s = y₂ / y₁ := ⟨_, rfl⟩
        have hs : s * y₁ = y₂ := by rw [hsdef]; field_simp
        have hts : t = s ^ 2 := by
          apply mul_right_cancel₀ (pow_ne_zero 2 hy)
          rw [← e3, ← hs]; ring
        have hsne : s ≠ 0 := by rintro h; rw [h] at hs; exact hy2 (by rw [← hs]; ring)
        refine ⟨s, hsne, ?_, hs.symm, ?_⟩
        · show x₂ = s * x₁
          apply mul_left_cancel₀ (mul_ne_zero hsne hy)
          linear_combination e2 + x₂ * hs + x₁ * y₁ * hts
        · show w₂ = s ^ 2 * w₁
          rw [e4, hts]
    · rintro ⟨s, hs, e1, e2, e3⟩
      simp only at e1 e2 e3
      refine ⟨s ^ 2, pow_ne_zero 2 hs, ?_, ?_, ?_, ?_⟩ <;> simp only [veronese] <;>
        simp only [e1, e2, e3] <;> ring
  · intro x y w hq
    set q := evalQ2 F x y with hqdef
    set c := evalC3 F x y with hcdef
    set f := evalF4 F x y with hfdef
    have hxy := xy_of_ne_q F x y hq
    have hnz : x ≠ 0 ∨ y ≠ 0 ∨ ∀ z : k, z ≠ 0 ∨ w ≠ 0 := by
      rcases hxy with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have nd : ∀ z : k, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) := by
      intro z
      rcases hxy with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have on_iff : ∀ z : k, onDelPezzo2 F x y z w ↔ w ^ 2 = q * z ^ 2 + c * z + f := by
      intro z
      unfold onDelPezzo2
      rw [hred]
      exact ⟨fun h => h.2, fun h => ⟨nd z, h⟩⟩
    have h4q : (4 : k) * q ≠ 0 := mul_ne_zero h4 hq
    have iff1 : ∀ z : k, onDelPezzo2 F x y z w ↔
        (2 * q * z + c) ^ 2 = discrimDP2 F x y w := by
      intro z
      rw [on_iff]
      unfold discrimDP2
      rw [← hqdef, ← hcdef, ← hfdef]
      constructor
      · intro hw
        linear_combination (-4 * q) * hw
      · intro hd
        apply mul_left_cancel₀ h4q
        linear_combination (-1 : k) * hd
    set r := c / q with hrdef
    have hr : q * r = c := by rw [hrdef]; field_simp
    refine ⟨iff1, ?_, ?_, ?_⟩
    · intro z hz
      rw [on_iff] at hz ⊢
      linear_combination hz - (2 * z + r) * hr
    · intro z₁ z₂ h1 h2'
      rw [on_iff] at h1 h2'
      have : (z₂ - z₁) * (q * (z₁ + z₂ + r)) = 0 := by
        linear_combination h1 - h2' + (z₂ - z₁) * hr
      rcases mul_eq_zero.1 this with h | h
      · left; linear_combination h
      · right
        rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hq
        · linear_combination h'
    · intro d hd
      refine ⟨(d - c) / (2 * q), ?_, ?_⟩
      · rw [iff1, ← hd]
        congr 1
        field_simp
        ring
      · field_simp
        ring
  · rintro ⟨g3, g4, g5⟩ x y w hc
    have hq0 : ∀ a b : k, evalQ2 F a b = 0 := by
      intro a b; unfold evalQ2; rw [g3, g4, g5]; ring
    set c := evalC3 F x y with hcdef
    set f := evalF4 F x y with hfdef
    have hxy := xy_of_ne F x y hc
    show onDelPezzo2 F (x * c) (y * c) (w ^ 2 - f) (w * c ^ 2) ∧
      ¬ equivP1112 (0, 0, 1, 0) (x * c, y * c, w ^ 2 - f, w * c ^ 2) ∧
      equivP3 (veronese (x * c) (y * c) (w * c ^ 2)) (veronese x y w) ∧
      (∀ z : k, onDelPezzo2 F x y z w → equivP1112 (x, y, z, w) (x * c, y * c, w ^ 2 - f, w * c ^ 2))
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rcases hxy with h | h
      · exact Or.inl (mul_ne_zero h hc)
      · exact Or.inr (Or.inl (mul_ne_zero h hc))
    · rw [hred, hq0, mul_comm x c, mul_comm y c, c3_hom, f4_hom]
      ring
    · rintro ⟨t, _, e1, e2, _, _⟩
      simp only [mul_zero] at e1 e2
      rcases hxy with h | h
      · exact mul_ne_zero h hc e1
      · exact mul_ne_zero h hc e2
    · refine ⟨(c ^ 2)⁻¹, inv_ne_zero (pow_ne_zero 2 hc), ?_, ?_, ?_, ?_⟩ <;>
        simp only [veronese] <;> field_simp
    · intro z ⟨_, hz⟩
      rw [hred, hq0] at hz
      refine ⟨c, hc, by simp only; ring, by simp only; ring, ?_, by simp only; ring⟩
      simp only
      linear_combination hz
  · rintro ⟨g3, g4, g5, g6, g7, g8, g9⟩
    have hq0 : ∀ a b : k, evalQ2 F a b = 0 := by
      intro a b; unfold evalQ2; rw [g3, g4, g5]; ring
    have hc0 : ∀ a b : k, evalC3 F a b = 0 := by
      intro a b; unfold evalC3; rw [g6, g7, g8, g9]; ring
    have hred' : ∀ a b z : k, evalQuartic F a b z = evalF4 F a b := by
      intro a b z; rw [hred, hq0, hc0]; ring
    refine ⟨?_, ?_⟩
    · intro u₀ u₁ u₂ u₃
      constructor
      · rintro ⟨x, y, z, w, hon, hne, t, ht, e1, e2, e3, e4⟩
        have hxy := not_cone_pt F f0 f1 f2 x y z w hon hne
        obtain ⟨_, hw⟩ := hon
        rw [hred'] at hw
        simp only [veronese] at e1 e2 e3 e4
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rcases hxy with h | h
          · exact Or.inl (by rw [e1]; exact mul_ne_zero ht (pow_ne_zero 2 h))
          · exact Or.inr (Or.inr (Or.inl (by rw [e3]; exact mul_ne_zero ht (pow_ne_zero 2 h))))
        · rw [e1, e2, e3]; ring
        · rw [e1, e2, e3, e4]
          unfold quadricF4
          unfold evalF4 at hw
          linear_combination t ^ 2 * hw
      · rintro ⟨⟨hnz, hc⟩, hq⟩
        have h012 : u₀ ≠ 0 ∨ u₁ ≠ 0 ∨ u₂ ≠ 0 := by
          by_contra hcon
          push Not at hcon
          obtain ⟨a, b, c⟩ := hcon
          rw [a, b, c] at hq
          unfold quadricF4 at hq
          have : u₃ ^ 2 = 0 := by rw [hq]; ring
          have h3 : u₃ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
          rcases hnz with h | h | h | h <;> contradiction
        rcases lift_cone u₀ u₁ u₂ u₃ hc h012 with ⟨h0, he⟩ | ⟨a0, a1, h2', he⟩
        · refine ⟨u₀, u₁, 0, u₀ * u₃, ⟨Or.inl h0, ?_⟩, ?_, he⟩
          · rw [hred']
            unfold evalF4
            unfold quadricF4 at hq
            linear_combination u₀ ^ 2 * hq + (F 12 * u₀ ^ 2 + F 13 * u₀ * u₁ + F 14 * (u₀ * u₂ + u₁ ^ 2)) * hc
          · rintro ⟨t, _, e1, _⟩
            simp only [mul_zero] at e1
            exact h0 e1
        · refine ⟨0, u₂, 0, u₂ * u₃, ⟨Or.inr (Or.inl h2'), ?_⟩, ?_, he⟩
          · rw [hred']
            unfold evalF4
            unfold quadricF4 at hq
            rw [a0, a1] at hq
            linear_combination u₂ ^ 2 * hq
          · rintro ⟨t, _, _, e2, _⟩
            simp only [mul_zero] at e2
            exact h2' e2
    · intro x y w hxy hw z
      refine ⟨⟨?_, by rw [hred']; exact hw⟩, ?_⟩
      · rcases hxy with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro ⟨t, _, e1, e2, _⟩
        simp only [mul_zero] at e1 e2
        rcases hxy with h | h
        · exact h e1
        · exact h e2

end OMA.X210w8E

theorem OMA.solution : type_of% @OMA.S_mo_424255.main := OMA.X210w8E.solution'
