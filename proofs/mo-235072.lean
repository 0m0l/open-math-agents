import OMAStatements.S_mo_235072
import Mathlib

open OMA.S_mo_235072 in
theorem OMA.lin (f : Frac → Frac) (hf : ∀ u v, f (mediant u v) = mediant (f u) (f v)) :
    ∀ w u v, descend w (f u) (f v) = f (descend w u v) := by
  intro w
  induction w with
  | nil => intro u v; simp [descend, hf]
  | cons b w ih =>
    intro u v
    cases b <;> simp [descend, ← hf, ih]

open OMA.S_mo_235072 in
theorem OMA.inv : ∀ w (u v : Frac), (0 ≤ u.1 ∧ u.1 ≤ u.2 ∧ 0 < u.2) → (0 ≤ v.1 ∧ v.1 ≤ v.2 ∧ 0 < v.2) →
    (0 ≤ (descend w u v).1 ∧ (descend w u v).1 ≤ (descend w u v).2 ∧ 0 < (descend w u v).2) := by
  intro w
  induction w with
  | nil =>
    intro u v hu hv
    simp only [descend, mediant]
    refine ⟨by omega, by omega, by omega⟩
  | cons b w ih =>
    intro u v hu hv
    have hm : 0 ≤ (mediant u v).1 ∧ (mediant u v).1 ≤ (mediant u v).2 ∧ 0 < (mediant u v).2 := by
      simp only [mediant]; refine ⟨by omega, by omega, by omega⟩
    cases b
    · exact ih _ _ hu hm
    · exact ih _ _ hm hv

open OMA.S_mo_235072 in
theorem OMA.dyb : ∀ w, 0 < dyadic w ∧ dyadic w < 1 := by
  intro w
  induction w with
  | nil => simp [dyadic]; norm_num
  | cons b w ih =>
    cases b
    · simp only [dyadic]; constructor <;> linarith [ih.1, ih.2]
    · simp only [dyadic]; constructor <;> linarith [ih.1, ih.2]

open OMA.S_mo_235072 in
theorem OMA.dinj : Function.Injective dyadic := by
  intro w
  induction w with
  | nil =>
    intro w' h
    cases w' with
    | nil => rfl
    | cons b w' =>
      have := OMA.dyb w'
      cases b <;> simp only [dyadic] at h <;> linarith [this.1, this.2]
  | cons b w ih =>
    intro w' h
    have hw := OMA.dyb w
    cases w' with
    | nil => cases b <;> simp only [dyadic] at h <;> linarith [hw.1, hw.2]
    | cons b' w' =>
      have hw' := OMA.dyb w'
      cases b <;> cases b' <;> simp only [dyadic] at h
      · rw [ih (by linarith)]
      · linarith [hw.1, hw.2, hw'.1, hw'.2]
      · linarith [hw.1, hw.2, hw'.1, hw'.2]
      · rw [ih (by linarith)]

open OMA.S_mo_235072 in
theorem OMA.surj : ∀ n k : ℕ, k < 2^n → ∃ w, dyadic w = ((2*k+1 : ℕ) : ℚ) / 2^(n+1) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    refine ⟨[], ?_⟩
    have : k = 0 := by simpa using hk
    subst this; simp [dyadic]
  | succ n ih =>
    intro k hk
    by_cases h : k < 2^n
    · obtain ⟨w, hw⟩ := ih k h
      refine ⟨false :: w, ?_⟩
      simp only [dyadic, hw]
      rw [pow_succ _ (n+1)]; field_simp
    · obtain ⟨w, hw⟩ := ih (k - 2^n) (by rw [pow_succ] at hk; omega)
      refine ⟨true :: w, ?_⟩
      simp only [dyadic, hw]
      have hk2 : 2^n ≤ k := by omega
      have e : ((2*(k-2^n)+1 : ℕ) : ℚ) = ((2*k+1 : ℕ) : ℚ) - 2^(n+1) := by
        have hn : 2*(k-2^n)+1 + 2^(n+1) = 2*k+1 := by rw [pow_succ]; omega
        rw [eq_sub_iff_add_eq, ← hn]
        push_cast <;> ring
      rw [e]
      rw [pow_succ _ (n+1)]; field_simp; ring

open OMA.S_mo_235072 in
theorem OMA.solution : type_of% @OMA.S_mo_235072.main := by
  have hd0 : descend [] (0,1) (1,1) = (1,2) := rfl
  have f0 := OMA.lin (fun u => (u.1, u.1 + u.2)) (by intro u v; simp [mediant]; ring)
  have f1 := OMA.lin (fun u => (u.2, 2*u.2 - u.1)) (by intro u v; simp [mediant]; ring)
  have h0 : ∀ w, descend (false :: w) (0,1) (1,1) =
      ((descend w (0,1) (1,1)).1, (descend w (0,1) (1,1)).1 + (descend w (0,1) (1,1)).2) := by
    intro w
    have := f0 w (0,1) (1,1)
    simpa [descend, mediant] using this
  have h1 : ∀ w, descend (true :: w) (0,1) (1,1) =
      ((descend w (0,1) (1,1)).2, 2*(descend w (0,1) (1,1)).2 - (descend w (0,1) (1,1)).1) := by
    intro w
    have := f1 w (0,1) (1,1)
    simpa [descend, mediant] using this
  have hi : ∀ w, 0 ≤ (descend w (0,1) (1,1)).1 ∧ (descend w (0,1) (1,1)).1 ≤ (descend w (0,1) (1,1)).2
      ∧ 0 < (descend w (0,1) (1,1)).2 :=
    fun w => OMA.inv w _ _ (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, OMA.dinj, OMA.surj⟩
  · simp [box, hd0, value]
  · intro w
    obtain ⟨a1, a2, a3⟩ := hi w
    unfold box value
    rw [h0]
    generalize (descend w (0,1) (1,1)) = d at *
    obtain ⟨a, b⟩ := d
    simp only at *
    have hb : (0:ℚ) < b := by exact_mod_cast a3
    have ha : (0:ℚ) ≤ a := by exact_mod_cast a1
    push_cast
    field_simp
    ring
  · intro w
    obtain ⟨a1, a2, a3⟩ := hi w
    unfold box value
    rw [h1]
    generalize (descend w (0,1) (1,1)) = d at *
    obtain ⟨a, b⟩ := d
    simp only at *
    have hb : (0:ℚ) < b := by exact_mod_cast a3
    have hab : (a:ℚ) ≤ b := by exact_mod_cast a2
    have h2 : (2:ℚ) * b - a ≠ 0 := by linarith
    have h3 : (2:ℚ) - a / b ≠ 0 := by
      rw [sub_ne_zero]; intro h; rw [eq_div_iff hb.ne'] at h; linarith
    push_cast
    field_simp
