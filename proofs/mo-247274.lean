import OMAStatements.S_mo_247274
import Mathlib

open MeasureTheory
open OMA.S_mo_247274

theorem OMA.solution : type_of% @OMA.S_mo_247274.main := by
  intro G L S H _ _ _ _ A
  have htr : ∀ (f : G → ℂ) (h g : G), transform A (fun x => f (h⁻¹ * x)) g =
      transform A f (h⁻¹ * g) := by
    intro f h g
    unfold transform
    congr 1
    funext l
    simp [slice, mul_assoc]
  have hsplit : ∀ p : A.P, ∃ n : A.P, A.q n = 1 ∧ p = A.s (A.q p) * n := by
    intro p
    refine ⟨(A.s (A.q p))⁻¹ * p, ?_, ?_⟩
    · simp [A.split]
    · simp
  have hinv : ∀ f, Source A f → ∀ g (p : A.P), f (g * p.val) = f (g * (A.s (A.q p)).val) := by
    intro f hf g p
    obtain ⟨n, hn, hp⟩ := hsplit p
    have h2 : p.val = (A.s (A.q p)).val * n.val := by
      conv_lhs => rw [hp]
      rfl
    rw [h2, ← mul_assoc, hf.1 _ n hn]
  have hdne : ∀ l, A.d l ≠ 0 := by
    intro l h
    have : A.d l * A.d l⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [h, zero_mul] at this
    exact zero_ne_one this
  refine ⟨⟨?_, ?_, ?_⟩, htr, ?_⟩
  · intro f hf
    refine ⟨fun g => ⟨_, hf.2 g, rfl⟩, ?_⟩
    intro g p z
    unfold transform
    have key : (A.d (A.q p)) • slice A f (g * p.val) = fun t => slice A f g (A.q p * t) := by
      funext t
      simp only [slice, Pi.smul_apply, smul_eq_mul, map_mul]
      have h3 := hinv f hf g (p * A.s t)
      simp only [map_mul, A.split, Subgroup.coe_mul] at h3
      rw [mul_assoc g, h3]
      simp only [Subgroup.coe_mul, mul_assoc]
    have := A.intertwine (A.q p) (slice A f g) (hf.2 g) z
    rw [← key, map_smul] at this
    exact this
  · intro f hf f' hf' h
    funext g
    have := A.faithful (hf.2 g) (hf'.2 g) (congrFun h g)
    have := congrFun this 1
    simp only [slice, map_one, OneMemClass.coe_one, mul_one, one_mul] at this
    exact this
  · intro U hU
    choose u hu hW using hU.1
    have hcov : ∀ g (p : A.P), A.d (A.q p) • u (g * p.val) = fun t => u g (A.q p * t) := by
      intro g p
      apply A.faithful (A.D.smul_mem _ (hu _)) (A.stable _ _ (hu g))
      funext z
      rw [map_smul, A.intertwine _ _ (hu g), Pi.smul_apply, hW, hW]
      exact hU.2 g p z
    let f : G → ℂ := fun g => u g 1
    have hs : ∀ g, slice A f g = u g := by
      intro g
      funext l
      have := congrFun (hcov g (A.s l)) 1
      simpa [slice, f, A.split] using this
    refine ⟨f, ⟨?_, fun g => hs g ▸ hu g⟩, ?_⟩
    · intro g p hp
      have := congrFun (hcov g p) 1
      simpa [f, hp] using this
    · funext g
      unfold transform
      rw [hs, hW]
  · intro K _ _ _ κ μ ν _ _ k hP f hf hm
    have : (∫⁻ t, ∫⁻ l, ‖slice A f (k t) l‖ₑ ^ 2 ∂μ ∂κ) =
        ∫⁻ t, ∫⁻ z, ‖transform A f (k t) z‖ₑ ^ 2 ∂ν ∂κ :=
      lintegral_congr fun t => hP _ (hf.2 _)
    rw [this]
    exact lintegral_lintegral_swap hm
