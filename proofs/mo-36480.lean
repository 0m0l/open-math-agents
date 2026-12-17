import OMAStatements.S_mo_36480
import Mathlib

open scoped BigOperators

namespace OMA.Aux36480

theorem lemA {k E : Type*} [Field k] [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    (S : Set E) (v : E) :
    Module.finrank k (Submodule.span k S) < Module.finrank k (Submodule.span k (insert v S))
      ↔ v ∉ Submodule.span k S := by
  constructor
  · intro h hv
    rw [Submodule.span_insert_eq_span hv] at h
    exact lt_irrefl _ h
  · intro hv
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) ?_
    intro h
    apply hv
    rw [h]
    exact Submodule.subset_span (Set.mem_insert _ _)

theorem lemB {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] (W : Submodule k (ι → k)) :
    ∃ (m : ℕ) (a : Fin m → ι → k), ∀ v : ι → k, v ∈ W ↔ ∀ i, ∑ p, a i p * v p = 0 := by
  let b := Module.finBasis k ((ι → k) ⧸ W)
  refine ⟨_, fun i p => (b.coord i ∘ₗ W.mkQ) (Pi.single p 1), ?_⟩
  intro v
  have key : ∀ i, ∑ p, (b.coord i ∘ₗ W.mkQ) (Pi.single p 1) * v p = b.repr (W.mkQ v) i := by
    intro i
    have h := LinearMap.pi_apply_eq_sum_univ (b.coord i ∘ₗ W.mkQ) v
    have h2 : (b.coord i ∘ₗ W.mkQ) v = b.repr (W.mkQ v) i := rfl
    rw [← h2, h]
    apply Finset.sum_congr rfl
    intro p _
    rw [smul_eq_mul, mul_comm]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  constructor
  · intro hv i
    rw [key]
    have h0 : W.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hv
    rw [h0]
    simp
  · intro h
    have h1 : b.repr (W.mkQ v) = 0 := by
      ext i
      rw [← key i, h i]
      rfl
    have h2 : W.mkQ v = 0 := by
      have := congrArg b.repr.symm h1
      simpa using this
    exact (Submodule.Quotient.mk_eq_zero W).mp h2

end OMA.Aux36480

open OMA.S_mo_36480 OMA.Aux36480 in
theorem OMA.solution : type_of% @OMA.S_mo_36480.main := by
  classical
  intro n V
  constructor
  · rintro ⟨m, d, a, ha⟩
    refine ⟨d, fun f hf => ?_⟩
    unfold jetRank
    rw [Set.image_insert_eq, lemA]
    intro hmem
    have hall : ∀ v ∈ Submodule.span K (jet d '' (V : Set (Fin n → K))),
        ∀ i, ∑ p, a i p * v p = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, hg, rfl⟩ := hx
        exact (ha g).mp hg
      | zero => intro i; simp
      | add x y _ _ hx hy =>
        intro i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx i, hy i, add_zero]
      | smul c x _ hx =>
        intro i
        have e : ∀ p, a i p * (c • x) p = c * (a i p * x p) := by
          intro p
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        simp only [e, ← Finset.mul_sum, hx i, mul_zero]
    exact hf ((ha f).mpr (hall _ hmem))
  · rintro ⟨d, hd⟩
    obtain ⟨m, a, ha⟩ := lemB (Submodule.span K (jet d '' (V : Set (Fin n → K))))
    refine ⟨m, d, a, fun f => ?_⟩
    rw [← ha (jet d f)]
    constructor
    · intro hf
      exact Submodule.subset_span ⟨f, hf, rfl⟩
    · intro hmem
      by_contra hf
      have h1 := hd f hf
      unfold jetRank at h1
      rw [Set.image_insert_eq, lemA] at h1
      exact h1 hmem
