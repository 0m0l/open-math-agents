import OMAReductions.R_arxiv_2312_15956_R3
import Mathlib
open Finset

open Polynomial TrivSqZeroExt
open scoped nonZeroDivisors

private theorem liftField {K : Type} [Field K] [CharZero K]
    (f : K →+* TrivSqZeroExt ℝ ℝ) :
    ∃ g : ℝ →+* TrivSqZeroExt ℝ ℝ, (∀ x, (g x).fst = x) ∧
      ∀ k, g (f k).fst = f k := by
  let π := (fstHom ℝ ℝ ℝ).toRingHom
  let : Algebra K ℝ := (π.comp f).toAlgebra
  let : Algebra K (TrivSqZeroExt ℝ ℝ) := f.toAlgebra
  let h : TrivSqZeroExt ℝ ℝ →ₐ[K] ℝ := { π with commutes' := fun _ => rfl }
  have sur : Function.Surjective h := fun x => ⟨inl x,rfl⟩
  have nil : IsNilpotent (RingHom.ker h) := ⟨2,kerIdeal_sq ℝ ℝ⟩
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K ℝ
  have := hs.isAlgebraic_field
  have : Algebra.FormallySmooth K ℝ :=
    Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K ℝ) h sur nil
  exact ⟨g.toRingHom,Algebra.FormallySmooth.liftOfSurjective_apply _ h sur nil,g.commutes⟩

private theorem liftReal (d : ℝ) (hd : Transcendental ℚ d) :
    ∃ g : ℝ →+* TrivSqZeroExt ℝ ℝ, (∀ x, (g x).fst = x) ∧ (g d).snd = 1 := by
  let u := (inl d + inr 1 : TrivSqZeroExt ℝ ℝ)
  let e := (aeval (R := ℚ) u).toRingHom
  have he (p : ℚ[X]) : (e p).fst = aeval d p := by
    let π := fstHom ℚ ℝ ℝ
    change π (aeval u p) = _
    have hu : π u = d := by change u.fst = d; simp [u]
    rw [← aeval_algHom_apply,hu]
  have unit : ∀ p : (ℚ[X])⁰, IsUnit (e p) := by
    intro p
    rw [isUnit_iff_isUnit_fst,he,isUnit_iff_ne_zero]
    exact (map_ne_zero_of_mem_nonZeroDivisors (aeval d) (transcendental_iff_injective.mp hd) p.property)
  let f : FractionRing ℚ[X] →+* TrivSqZeroExt ℝ ℝ := IsLocalization.lift unit
  obtain ⟨g,hg,hf⟩ := liftField f
  have hx : f (algebraMap ℚ[X] (FractionRing ℚ[X]) X) = u := by
    rw [show f = IsLocalization.lift unit from rfl,IsLocalization.lift_eq]
    exact aeval_X u
  have t := hf (algebraMap ℚ[X] (FractionRing ℚ[X]) X)
  rw [hx] at t
  refine ⟨g,hg,?_⟩
  have eq : g d = u := by simpa [u] using t
  rw [eq]
  simp [u]

theorem OMA.solution : OMA.R_arxiv_2312_15956_R3.H3 := by
  intro d hd
  obtain ⟨g,fstG,sndG⟩ := liftReal d hd
  let D := (sndHom ℝ ℝ).toAddMonoidHom.comp g.toAddMonoidHom
  refine ⟨D,?_,?_,sndG⟩
  · intro r
    have h : D 1 = 0 := by
      change (g 1).snd = 0
      rw [map_one,snd_one]
    simpa [Rat.smul_def,h] using map_rat_smul D r (1 : ℝ)
  · intro x y
    change (g (x*y)).snd = x * (g y).snd + (g x).snd * y
    rw [map_mul,snd_mul,fstG,fstG]
    rfl
