import OMAStatements.S_mo_428174
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_428174.Pf
open scoped NumberField

theorem key {K : Type} [Field K] {m n d : ℕ} (a : Fin n → Fin d → K) (v : Fin n → (Fin m → K))
    (c : Fin n × Fin d → ℤ) :
    ∑ p, c p • (a p.1 p.2 • v p.1) = ∑ i, (∑ j, c (i, j) • a i j) • v i := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_assoc]

theorem memI {K : Type} [Field K] [NumberField K] {d : ℕ}
    (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (a : Fin d → K)
    (h : (Submodule.span ℤ (Set.range a) : Set K) = ((I : Submodule (𝓞 K) K) : Set K)) (y : K) :
    y ∈ I ↔ ∃ c : Fin d → ℤ, ∑ j, c j • a j = y := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  change y ∈ ((I : Submodule (𝓞 K) K) : Set K) ↔ _
  rw [← h]
  rfl

end OMA.S_mo_428174.Pf

open scoped NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_428174.main := by
  intro K _ _ m n I v hv a ha
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc p
    rw [OMA.S_mo_428174.Pf.key] at hc
    have h1 := (Fintype.linearIndependent_iff.mp hv) _ hc p.1
    have h2 := (Fintype.linearIndependent_iff.mp (ha p.1).1) _ h1 p.2
    simpa using h2
  · ext w
    simp only [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨fun i => ∑ j, c (i, j) • a i j, fun i => ?_, OMA.S_mo_428174.Pf.key a v c⟩
      exact (OMA.S_mo_428174.Pf.memI (I i) (a i) (ha i).2 _).mpr ⟨fun j => c (i, j), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      choose c hc using fun i => (OMA.S_mo_428174.Pf.memI (I i) (a i) (ha i).2 _).mp (hx i)
      refine ⟨fun p => c p.1 p.2, ?_⟩
      rw [OMA.S_mo_428174.Pf.key]
      exact Finset.sum_congr rfl (fun i _ => by rw [← hc i])
