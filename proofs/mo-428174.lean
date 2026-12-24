import OMAStatements.S_mo_428174
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_428174.Pf
open scoped NumberField

theorem regroup {K : Type} [Field K] {m n d : ℕ} (β : Fin n → Fin d → K) (v : Fin n → (Fin m → K))
    (c : Fin n × Fin d → ℤ) :
    ∑ p, c p • blockFamily β v p = ∑ i, (∑ j, c (i, j) • β i j) • v i := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [blockFamily]
  rw [smul_assoc]

theorem mem_ideal {K : Type} [Field K] [NumberField K] {d : ℕ}
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (β : Fin d → K)
    (h : ((Submodule.span ℤ (Set.range β) : Submodule ℤ K) : Set K) =
      ((𝔞 : Submodule (𝓞 K) K) : Set K)) (y : K) :
    y ∈ 𝔞 ↔ ∃ c : Fin d → ℤ, ∑ j, c j • β j = y := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  change y ∈ ((𝔞 : Submodule (𝓞 K) K) : Set K) ↔ _
  rw [← h]
  rfl

end OMA.S_mo_428174.Pf

open scoped NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_428174.main := by
  intro K _ _ d m n _ 𝔞 v β hv hβ
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc p
    rw [OMA.S_mo_428174.Pf.regroup] at hc
    have h1 := (Fintype.linearIndependent_iff.mp hv) _ hc p.1
    have h2 := (Fintype.linearIndependent_iff.mp (hβ p.1).1) _ h1 p.2
    simpa using h2
  · ext w
    simp only [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨fun i => ∑ j, c (i, j) • β i j, fun i => ?_,
        (OMA.S_mo_428174.Pf.regroup β v c).symm⟩
      exact (OMA.S_mo_428174.Pf.mem_ideal (𝔞 i) (β i) (hβ i).2 _).mpr ⟨fun j => c (i, j), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      choose c hc using fun i => (OMA.S_mo_428174.Pf.mem_ideal (𝔞 i) (β i) (hβ i).2 _).mp (hx i)
      refine ⟨fun p => c p.1 p.2, ?_⟩
      rw [OMA.S_mo_428174.Pf.regroup]
      exact Finset.sum_congr rfl (fun i _ => by rw [← hc i])
