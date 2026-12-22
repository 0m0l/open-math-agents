import OMAStatements.S_mo_298494

namespace OMA.S_mo_298494


theorem main_proof :
    ∀ i j : Fin 5, i ≠ j →
      ¬ ∃ f : AffineOrbits → ℂ, ∀ z : Configuration, f (orbit z) = z.val i - z.val j := by
  intro i j hij ⟨f, hf⟩
  let z : Configuration := ⟨fun k => (k.val : ℂ), fun a b h => by
    apply Fin.ext
    have : (a.val : ℂ) = b.val := h
    exact_mod_cast this⟩
  let w : Configuration := ⟨fun k => 2 * (k.val : ℂ), fun a b h => by
    apply Fin.ext
    have : (a.val : ℂ) = b.val := by simpa using h
    exact_mod_cast this⟩
  have horb : orbit z = orbit w := Quot.sound ⟨2, 0, two_ne_zero, fun k => by simp [z, w]⟩
  have h1 := hf z
  have h2 := hf w
  rw [horb, h2] at h1
  simp only [z, w] at h1
  have hne : ((i.val : ℂ) - j.val) ≠ 0 := by
    rw [sub_ne_zero]; intro h; apply hij; apply Fin.ext; exact_mod_cast h
  apply hne
  linear_combination h1

end OMA.S_mo_298494

theorem OMA.solution : type_of% @OMA.S_mo_298494.main := OMA.S_mo_298494.main_proof
