import OMAStatements.S_mo_414559
import Mathlib

namespace OMA.S_mo_414559
open Complex

lemma uniq (H1 H2 : C(ℂ × ℂ, ℂ)) (hexp : ∀ z, Complex.exp (H1 z) = Complex.exp (H2 z))
    (h0 : H1 0 = H2 0) : H1 = H2 := by
  let g : C(ℂ × ℂ, ℂ) := ⟨fun z => Complex.exp (H1 z), by fun_prop⟩
  have hs : ∀ a, g a ∈ ({0}ᶜ : Set ℂ) := fun a => Complex.exp_ne_zero _
  obtain ⟨F, _, huniq⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts g
    (a₀ := 0) (e₀ := H1 0) rfl hs
  have e1 := huniq H1 ⟨rfl, rfl⟩
  have e2 := huniq H2 ⟨h0.symm, by funext z; exact (hexp z).symm⟩
  rw [e1, e2]

lemma P_ne : P ≠ 0 := by
  unfold P
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

end OMA.S_mo_414559

open Complex OMA.S_mo_414559 in
theorem OMA.solution : type_of% @OMA.S_mo_414559.main := by
  refine ⟨fun a => ⟨?_, fun z => Complex.exp_ne_zero _⟩, ?_, ?_⟩
  · unfold factor
    fun_prop
  · intro a b z
    unfold factor shift
    simp only
    have : (↑(a + b).1 : ℂ) * z.2 =
        ↑a.1 * (z.2 + ↑b.2 * P) + ↑b.1 * z.2 + -(↑(a.1 * b.2) * (2 * Real.pi * Complex.I)) := by
      unfold P; rw [Prod.fst_add]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_neg,
      Complex.exp_int_mul_two_pi_mul_I, inv_one, mul_one]
  · rintro ⟨f, hfc, hf0, hfeq⟩
    let fC : C(ℂ × ℂ, ℂ) := ⟨f, hfc⟩
    obtain ⟨h, ⟨-, hlift⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts fC
      (a₀ := 0) (e₀ := Complex.log (f 0)) (Complex.exp_log (hf0 0)) (fun a => hf0 a)
    have hexp : ∀ z, Complex.exp (h z) = f z := fun z => congrFun hlift z
    have hs1 : ∀ z : ℂ × ℂ, shift (1, 0) z = (z.1 + P, z.2) := by
      intro z; unfold shift; simp
    have hs2 : ∀ z : ℂ × ℂ, shift (0, 1) z = (z.1, z.2 + P) := by
      intro z; unfold shift; simp
    have hf1 : ∀ z : ℂ × ℂ, f (z.1 + P, z.2) = Complex.exp z.2 * f z := by
      intro z; rw [← hs1, hfeq]; unfold factor; simp
    have hf2 : ∀ z : ℂ × ℂ, f (z.1, z.2 + P) = f z := by
      intro z; rw [← hs2, hfeq]; unfold factor; simp
    set c1 := h (P, 0) - h 0 with hc1
    set c2 := h (0, P) - h 0 with hc2
    have hc1e : Complex.exp c1 = 1 := by
      rw [hc1, Complex.exp_sub, hexp, hexp]
      have := hf1 0
      simp only [Prod.fst_zero, Prod.snd_zero, zero_add, Complex.exp_zero, one_mul] at this
      rw [show ((P, 0) : ℂ × ℂ) = (P, (0:ℂ)) from rfl, this, div_self (hf0 0)]
    have hc2e : Complex.exp c2 = 1 := by
      rw [hc2, Complex.exp_sub, hexp, hexp]
      have := hf2 0
      simp only [Prod.fst_zero, Prod.snd_zero, zero_add] at this
      rw [this, div_self (hf0 0)]
    let F1 : C(ℂ × ℂ, ℂ) := ⟨fun z => h (z.1 + P, z.2), by fun_prop⟩
    let G1 : C(ℂ × ℂ, ℂ) := ⟨fun z => z.2 + h z + c1, by fun_prop⟩
    let F2 : C(ℂ × ℂ, ℂ) := ⟨fun z => h (z.1, z.2 + P), by fun_prop⟩
    let G2 : C(ℂ × ℂ, ℂ) := ⟨fun z => h z + c2, by fun_prop⟩
    have E1 : F1 = G1 := by
      apply uniq
      · intro z
        show Complex.exp (h (z.1 + P, z.2)) = Complex.exp (z.2 + h z + c1)
        rw [hexp, hf1, Complex.exp_add, Complex.exp_add, hc1e, mul_one, hexp]
      · show h (0 + P, 0) = 0 + h 0 + c1
        rw [hc1]; simp
    have E2 : F2 = G2 := by
      apply uniq
      · intro z
        show Complex.exp (h (z.1, z.2 + P)) = Complex.exp (h z + c2)
        rw [hexp, hf2, Complex.exp_add, hc2e, mul_one, hexp]
      · show h (0, 0 + P) = h 0 + c2
        rw [hc2]; simp
    have a1 := congrArg (fun F : C(ℂ × ℂ, ℂ) => F (0, P)) E1
    have a2 := congrArg (fun F : C(ℂ × ℂ, ℂ) => F (P, 0)) E2
    simp only [F1, G1, F2, G2, ContinuousMap.coe_mk, zero_add] at a1 a2
    have : P = 0 := by
      rw [hc1] at a1; rw [hc2] at a2
      linear_combination a2 - a1
    exact P_ne this
