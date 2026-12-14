import OMAStatements.S_mo_495855
import Mathlib

theorem OMA.S_mo_495855.gron_aux (C : ℝ) (g g' : ℝ → ℝ) (hd : ∀ t, HasDerivAt g (g' t) t)
    (hb : ∀ t, ‖g' t‖ ≤ C * ‖g t‖) (h0 : g 0 = 0) : ∀ t, 0 ≤ t → g t = 0 := by
  intro t ht
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (f' := g') (δ := 0)
    (K := C) (ε := 0) (a := 0) (b := t)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) (by simp [h0]) (fun s _ => by simpa using hb s)
    t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at key
  exact norm_le_zero_iff.mp key

theorem OMA.solution : type_of% @OMA.S_mo_495855.main := by
  intro n F G x₀ hG hG0
  constructor
  · rintro ⟨x, hx0, hx⟩ ⟨C, -, hC⟩
    refine ⟨x, ⟨hx0, hx⟩, ?_⟩
    have hd : ∀ t, HasDerivAt (fun s => G (x s)) (fderiv ℝ G (x t) (F (x t))) t :=
      fun t => (hG (x t)).hasFDerivAt.comp_hasDerivAt t (hx t)
    have hb : ∀ t, ‖fderiv ℝ G (x t) (F (x t))‖ ≤ C * ‖G (x t)‖ := fun t => hC (x t)
    have h0 : G (x 0) = 0 := by rw [hx0]; exact hG0
    have pos := OMA.S_mo_495855.gron_aux C (fun s => G (x s)) _ hd hb h0
    have neg := OMA.S_mo_495855.gron_aux C (fun s => G (x (-s)))
      (fun s => -(fderiv ℝ G (x (-s)) (F (x (-s)))))
      (fun t => by
        have := (hd (-t)).comp t (hasDerivAt_neg t)
        simpa [Function.comp_def] using this)
      (fun t => by simpa using hb (-t)) (by simpa using h0)
    intro t
    rcases le_total 0 t with h | h
    · exact pos t h
    · have := neg (-t) (by linarith)
      simpa using this
  · intro hne ⟨x, ⟨hx0, hx⟩, hz⟩
    apply hne
    have hd : HasDerivAt (fun s => G (x s)) (fderiv ℝ G (x 0) (F (x 0))) 0 :=
      (hG (x 0)).hasFDerivAt.comp_hasDerivAt 0 (hx 0)
    have hc : (fun s => G (x s)) = fun _ => (0 : ℝ) := funext hz
    rw [hc] at hd
    have := hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    rw [hx0] at this
    exact this
