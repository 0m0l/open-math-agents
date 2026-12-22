import OMAStatements.S_mo_384758
import Mathlib
open MvPolynomial OMA.S_mo_384758

private lemma line (a : Fin 2 → ℂ) (S : Set (Fin 2 → ℂ)) (hs : ∀ t : ℂ, t ≠ 0 → (fun i => a i * t) ∈ S) : (fun _ => 0) ∈ zcl S := by
  intro f hf
  have hc : Continuous (fun t : ℂ => eval (fun i => a i * t) f) := by
    clear hf
    induction f using MvPolynomial.induction_on with
    | C c => simpa using (continuous_const : Continuous (fun _ : ℂ => c))
    | add p q hp hq => convert hp.add hq using 1 <;> ext t <;> simp
    | mul_X p i hp => convert hp.mul (continuous_const.mul continuous_id : Continuous (fun t : ℂ => a i * t)) using 1 <;> ext t <;> simp
  have hd : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton 0
  have he : ({0}ᶜ : Set ℂ) ⊆ {t : ℂ | eval (fun i => a i * t) f = 0} := fun t ht => hf _ (hs t ht)
  have hz := (closure_minimal he (isClosed_eq hc continuous_const)) (hd 0)
  change eval (fun i => a i * 0) f = 0 at hz
  simpa using hz

theorem OMA.solution : type_of% @OMA.S_mo_384758.main := by
  intro h
  have hl : (fun _ => 0) ∈ zcl (Z₁ \ Y) ∩ zcl (Z₂ \ Y) := by
    constructor
    · apply line ![0,1]
      intro t ht
      simpa [Z₁,Y] using ht
    · apply line (fun _ => 1)
      intro t ht
      simpa [Z₂,Y] using ht
  rw [h] at hl
  have hh := hl (1 : MvPolynomial (Fin 2) ℂ) (by
    intro s hs
    obtain ⟨⟨h1,h2⟩,hn⟩ := hs
    exact False.elim (hn ((show s 0 = s 1 from h2).symm.trans h1)))
  simpa using hh
