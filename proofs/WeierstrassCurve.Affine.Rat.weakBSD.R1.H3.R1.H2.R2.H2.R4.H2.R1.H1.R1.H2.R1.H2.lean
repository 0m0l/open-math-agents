import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1.R1.H2.R1.H2`

For any `n : ℕ`, any Gaussian integer `z` with `z.norm = n` satisfies `z.re ^ 2 + z.im ^ 2 = n`,
so both `z.re` and `z.im` lie in `[-n, n]`. Injecting into `Icc (-n) n × Icc (-n) n` yields
finiteness of the norm fiber.
-/

private lemma int_mem_Icc_of_sq_le {n : ℕ} {x : ℤ} (hx : x * x ≤ (n : ℤ)) :
    x ∈ Set.Icc (-(n : ℤ)) (n : ℤ) := by
  refine ⟨?_, ?_⟩ <;> nlinarith

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1.H2 := by
  intro n
  let I : Set ℤ := Set.Icc (-(n : ℤ)) (n : ℤ)
  have hI : Finite I := (Set.finite_Icc (-(n : ℤ)) (n : ℤ)).to_subtype
  let f : {z : GaussianInt // z.norm = (n : ℤ)} → I × I := fun z =>
    have hnorm : z.1.re * z.1.re + z.1.im * z.1.im = (n : ℤ) := by
      have h := z.2
      rw [Zsqrtd.norm_def] at h
      linarith
    (⟨z.1.re, int_mem_Icc_of_sq_le (by nlinarith)⟩,
     ⟨z.1.im, int_mem_Icc_of_sq_le (by nlinarith)⟩)
  have hf : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    apply Subtype.ext
    have h1 : a.re = b.re := congrArg (fun p => p.1.1) hab
    have h2 : a.im = b.im := congrArg (fun p => p.2.1) hab
    exact Zsqrtd.ext h1 h2
  exact Finite.of_injective f hf
