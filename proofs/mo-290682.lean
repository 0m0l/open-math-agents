import OMAStatements.S_mo_290682
import Mathlib

/-!
Two one-parameter families of lines, with polynomial Chow coordinates in the parameter t.
The span of (0, t, 1, 0) and e₃ meets Y in infinitely many points for t ≠ 0 and in none for
t = 0; the span of (t, 1, 0, 0) and e₂ meets Y in no point for t ≠ 0 and in infinitely many
for t = 0. A polynomial vanishing on the coordinates for all t ≠ 0 vanishes at t = 0 by
continuity, so neither the locus nor its complement is cut out by polynomial equations.
-/

open OMA.S_mo_290682 in
theorem OMA.solution : type_of% @OMA.S_mo_290682.main := by
  have lim : ∀ g : ℂ → ℂ, Continuous g → (∀ t : ℂ, t ≠ 0 → g t = 0) → g 0 = 0 := by
    intro g hg h
    have hz : g =ᶠ[nhdsWithin (0 : ℂ) {0}ᶜ] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact h t ht
    exact tendsto_nhds_unique ((hg.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' hz)
      tendsto_const_nhds
  constructor
  · rintro ⟨F, -, hF⟩
    let u : ℂ → Vector := fun t j => t * (![0, 1, 0, 0] : Vector) j + (![0, 0, 1, 0] : Vector) j
    let v : Vector := ![0, 0, 0, 1]
    have hu : ∀ t, ∃ j, minors (u t) v j ≠ 0 := fun t => ⟨(2, 3), by simp [minors, u, v]⟩
    have hin : ∀ t : ℂ, t ≠ 0 → lineOf (u t) v (hu t) ∈ intersectionLocusᶜ := by
      intro t ht hfin
      refine (Set.infinite_of_injective_forall_mem
        (f := fun b : ℂ => (![0, 1, t⁻¹, b] : Vector)) ?_ ?_) hfin
      · intro b c hbc
        simpa using congrFun hbc 3
      · intro b
        refine ⟨⟨t⁻¹, b, ?_⟩, by simp, by simp⟩
        funext j
        fin_cases j <;> simp [u, v, ht]
    have hzero : ∀ f ∈ F, MvPolynomial.eval (minors (u 0) v) f = 0 := by
      intro f hf
      exact lim (fun t => MvPolynomial.eval (minors (u t) v) f)
        ((MvPolynomial.continuous_eval f).comp
          (continuous_pi fun j => by simp only [minors, u]; fun_prop))
        (fun t ht => (hF _ _ (hu t)).1 (hin t ht) f hf)
    apply (hF _ _ (hu 0)).2 hzero
    refine Set.Finite.subset (s := ∅) Set.finite_empty ?_
    rintro x ⟨⟨a, b, rfl⟩, -, h1⟩
    simp [u, v] at h1
  · rintro ⟨F, -, hF⟩
    let u : ℂ → Vector := fun t j => t * (![1, 0, 0, 0] : Vector) j + (![0, 1, 0, 0] : Vector) j
    let v : Vector := ![0, 0, 1, 0]
    have hu : ∀ t, ∃ j, minors (u t) v j ≠ 0 := fun t => ⟨(1, 2), by simp [minors, u, v]⟩
    have hin : ∀ t : ℂ, t ≠ 0 → lineOf (u t) v (hu t) ∈ intersectionLocus := by
      intro t ht
      refine Set.Finite.subset (s := ∅) Set.finite_empty ?_
      rintro x ⟨⟨a, b, rfl⟩, h0, h1⟩
      simp [u, v, ht] at h0
      simp [u, v, h0] at h1
    have hzero : ∀ f ∈ F, MvPolynomial.eval (minors (u 0) v) f = 0 := by
      intro f hf
      exact lim (fun t => MvPolynomial.eval (minors (u t) v) f)
        ((MvPolynomial.continuous_eval f).comp
          (continuous_pi fun j => by simp only [minors, u]; fun_prop))
        (fun t ht => (hF _ _ (hu t)).1 (hin t ht) f hf)
    have hfin := (hF _ _ (hu 0)).2 hzero
    refine (Set.infinite_of_injective_forall_mem
      (f := fun b : ℂ => (![0, 1, b, 0] : Vector)) ?_ ?_) hfin
    · intro b c hbc
      simpa using congrFun hbc 2
    · intro b
      refine ⟨⟨1, b, ?_⟩, by simp, by simp⟩
      funext j
      fin_cases j <;> simp [u, v]
