import OMAStatements.S_mo_298732

open OMA.S_mo_298732

namespace OMA.P_mo_298732

lemma simplex_convex (N : ℕ) : Convex ℝ (probSimplex N) := by
  intro x hx y hy a b ha hb hab
  change (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1 at hx
  change (∀ i, 0 ≤ y i) ∧ (∑ i, y i) ≤ 1 at hy
  constructor
  · intro i
    change 0 ≤ a * x i + b * y i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · change (∑ i, (a * x i + b * y i)) ≤ 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hx.2 ha
    have h2 := mul_le_mul_of_nonneg_left hy.2 hb
    linarith

lemma between {N : ℕ} {f : (Fin N → ℝ) → ℝ} (hf : InClassF f)
    {x y : Fin N → ℝ} (hx : x ∈ probSimplex N) (hy : y ∈ probSimplex N)
    {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    (f x = f y ∧ f (a • x + (1-a) • y) = f x) ∨
    (f x < f (a • x + (1-a) • y) ∧ f (a • x + (1-a) • y) < f y) ∨
    (f y < f (a • x + (1-a) • y) ∧ f (a • x + (1-a) • y) < f x) := by
  rcases lt_trichotomy (f x) (f y) with h | h | h
  · right
    left
    have hh := hf.2.2.1 y hy x hx h (1-a) (by linarith) (by linarith)
    rw [show 1 - (1-a) = a by ring, add_comm] at hh
    exact hh
  · exact Or.inl ⟨h, hf.2.1 x hx y hy h a ha hb⟩
  · exact Or.inr (Or.inr (hf.2.2.1 x hx y hy h a ha hb))

lemma levels {N : ℕ} {f : (Fin N → ℝ) → ℝ} (hf : InClassF f) (t : ℝ) :
    Convex ℝ {x ∈ probSimplex N | t ≤ f x} ∧
    Convex ℝ {x ∈ probSimplex N | f x ≤ t} := by
  constructor <;> rw [convex_iff_forall_pos] <;> intro x hx y hy a b ha hb hab
  all_goals
    have hmem := simplex_convex N hx.1 hy.1 (le_of_lt ha) (le_of_lt hb) hab
    have e : b = 1-a := by linarith
    refine ⟨hmem, ?_⟩
    rw [e]
    have h := between hf hx.1 hy.1 ha (by linarith : a < 1)
    have h1 := hx.2
    have h2 := hy.2
    rcases h with ⟨_, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith

def aff {N : ℕ} (c : Fin N → ℝ) (d : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∑ i, c i * x i) + d

lemma aff_combo {N : ℕ} (c : Fin N → ℝ) (d : ℝ) (x y : Fin N → ℝ)
    (a b : ℝ) (hab : a+b=1) :
    aff c d (a • x + b • y) = a * aff c d x + b * aff c d y := by
  unfold aff
  change (∑ i, c i * (a * x i + b * y i)) + d =
    a * ((∑ i, c i * x i) + d) + b * ((∑ i, c i * y i) + d)
  have hs : (∑ i, c i * (a * x i + b * y i)) =
      ∑ i, (a * (c i * x i) + b * (c i * y i)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linear_combination -d * hab

lemma aff_class {N : ℕ} (c : Fin N → ℝ) (d : ℝ) (hc : ∃ i, c i ≠ 0) :
    InClassF (aff c d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold aff
    fun_prop
  · intro x hx y hy h a ha hb
    rw [aff_combo c d x y a (1-a) (by ring), h]
    ring
  · intro x hx y hy h a ha hb
    rw [aff_combo c d x y a (1-a) (by ring)]
    have h1 := mul_pos ha (sub_pos.mpr h)
    have h2 := mul_pos (sub_pos.mpr hb) (sub_pos.mpr h)
    constructor <;> nlinarith
  · obtain ⟨i, hi⟩ := hc
    let e : Fin N → ℝ := fun j => if j = i then 1 else 0
    have he : e ∈ probSimplex N := by
      constructor
      · intro j
        dsimp [e]
        split <;> norm_num
      · change (∑ j, e j) ≤ 1
        rw [Finset.sum_eq_single i]
        · simp [e]
        · intro j _ hj
          simp [e, hj]
        · simp
    refine ⟨e, he, 0, ?_, ?_⟩
    · constructor <;> simp
    · unfold aff
      have hs : (∑ j, c j * e j) = c i := by
        rw [Finset.sum_eq_single i]
        · simp [e]
        · intro j _ hj
          simp [e, hj]
        · simp
      simp [hs, hi]

lemma choose_aff {N : ℕ} {x y : Fin N → ℝ} (hxy : x ≠ y) :
    ∃ c : Fin N → ℝ, (∃ i, c i ≠ 0) ∧ aff c 0 y < aff c 0 x := by
  classical
  have h : ∃ i, x i ≠ y i := by
    by_contra hn
    push_neg at hn
    exact hxy (funext hn)
  obtain ⟨i, hi⟩ := h
  let c : Fin N → ℝ := fun j => if j = i then x i - y i else 0
  have hval (z : Fin N → ℝ) : aff c 0 z = (x i - y i) * z i := by
    unfold aff
    rw [add_zero, Finset.sum_eq_single i]
    · simp [c]
    · intro j _ hj
      simp [c, hj]
    · simp
  refine ⟨c, ⟨i, ?_⟩, ?_⟩
  · simpa [c] using sub_ne_zero.mpr hi
  · rw [hval, hval]
    have := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
    nlinarith

end OMA.P_mo_298732

open OMA.P_mo_298732

theorem OMA.solution : type_of% @OMA.S_mo_298732.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N f hf t
    exact levels hf t
  · intro N c d hc
    exact aff_class c d hc
  · intro N f hf A hA x u v hu hv a ha hb hx hm
    have h1 := hm u hu
    have h2 := hm v hv
    have h := between hf (hA hu) (hA hv) ha hb
    rw [← hx] at h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> constructor <;> linarith
  · intro N x y hx hy hxy
    constructor
    · rintro ⟨f, hf, h1, h2⟩
      exact (not_lt_of_ge (le_of_lt (h2.2 x h1.1 hxy))) (h1.2 y h2.1 hxy.symm)
    · obtain ⟨c, hc, hlt⟩ := choose_aff hxy
      refine ⟨aff c 0, aff_class c 0 hc, left_mem_segment ℝ x y, ?_⟩
      intro z hz hne
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have hb' : 0 < b := by
        by_contra h
        have e : b = 0 := by linarith
        have e' : a = 1 := by linarith
        exact hne (by simp [e, e'])
      rw [aff_combo c 0 x y a b hab]
      have hpos := mul_pos hb' (sub_pos.mpr hlt)
      have he : a = 1-b := by linarith
      rw [he]
      nlinarith
