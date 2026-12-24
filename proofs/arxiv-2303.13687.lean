import OMAStatements.S_arxiv_2303_13687
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2303_13687

variable {k : Type} [Field k]

lemma valid {m n : ℕ}
    {μ : (Fin m → k) →ₗ[k] _ →ₗ[k] (Fin (m + n - 1) → k)}
    {ν : _ →ₗ[k] _ →ₗ[k] (Fin n → k)}
    (h : (∀ x, μ x x = 0) ∧ (∀ x y, μ x y = -μ y x) ∧ ∀ x y z, ν z (μ x y) = ν x (μ y z) := by
      and_intros <;> intros <;> ext <;>
        simp [mu11CT, mu12C, mu11B, mu12B, mu11H, mu12H, mul_comm] <;> (try split_ifs) <;> ring) :
    IsValidTorAlg μ ν := by
  refine ⟨h.1, h.2.1, fun a => by simp [torMul], fun a b c => ?_⟩
  simp only [torMul, Prod.mk.injEq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h.2.2]
  refine ⟨by ring, ?_, ?_, ?_⟩ <;> module

lemma fr {d N : ℕ} {S : Set (Fin N → k)} (e : Fin d → Fin N)
    (h1 : ∀ w ∈ S, ∀ t, (∀ i, e i ≠ t) → w t = 0)
    (h2 : ∀ i, Pi.single (e i) 1 ∈ S) (he : e.Injective := by intro a b; simp [Fin.ext_iff] <;> omega) :
    Module.finrank k (Submodule.span k S) = d := by
  rw [Submodule.span_eq_span (t := Pi.basisFun k _ '' Set.range e) ?_ ?_, ← Set.range_comp,
    finrank_span_eq_card ((Pi.basisFun k _).linearIndependent.comp e he), Fintype.card_fin]
  · intro w hw
    refine (Pi.basisFun k _).mem_span_image.2 fun t ht => ?_
    by_contra h
    simp [h1 w hw t fun i hi => h ⟨i, hi⟩] at ht
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Submodule.subset_span (by simpa using h2 i)

lemma rk {m n d : ℕ} {ν : (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) →ₗ[k] (Fin n → k)}
    (e : Fin d → Fin (m + n - 1)) (h : ∀ f, (∀ x, ν x f = 0) ↔ ∀ i, f (e i) = 0)
    (he : e.Injective := by intro a b; simp [Fin.ext_iff] <;> omega) : rInv ν = d := by
  have h' : ∀ f, deltaMap ν f = 0 ↔ ∀ i, f (e i) = 0 := fun f => LinearMap.ext_iff.trans (h f)
  have hk : LinearMap.ker (deltaMap ν) = LinearMap.ker (LinearMap.funLeft k k e) := by
    ext
    simp [h', funext_iff]
  have := (deltaMap ν).finrank_range_add_finrank_ker
  have := (LinearMap.funLeft k k e).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective k k e he), finrank_top,
    Module.finrank_fin_fun, ← hk] at this
  unfold rInv
  omega

lemma pCT {m n hm hn} : pInv (mu11CT k m n hm hn) = 3 := by
  refine fr (Fin.castLE (by omega)) ?_ fun i =>
    ⟨Pi.single (Fin.castLE hm (i + 1)) 1, Pi.single (Fin.castLE hm (i + 2)) 1, ?_⟩
  · rintro w ⟨x, y, rfl⟩ t ht
    have : ¬ t.val < 3 := fun h => ht ⟨t, h⟩ rfl
    simp only [mu11CT, LinearMap.mk₂_apply]
    split_ifs <;> first | rfl | omega
  · ext t
    fin_cases i <;> simp [mu11CT, Pi.single_apply, Fin.ext_iff] <;> (try split_ifs) <;> (try intros) <;>
      first | omega | simp_all

end OMA_H_S

open OMA.S_arxiv_2303_13687 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13687.main := by
  intro k _
  refine ⟨⟨valid, pCT, ?_, ?_⟩,
    fun _ _ _ _ => ⟨valid, pCT, by simp [qInv], rk Fin.elim0 fun f => ⟨fun _ i => i.elim0, fun _ _ => rfl⟩⟩,
    fun _ _ _ _ _ => ⟨valid, ?_, ?_, ?_⟩, fun _ _ r _ _ _ => ⟨valid, by simp [pInv], ?_, ?_⟩,
    fun _ _ p q _ _ hqn _ => ⟨valid, ?_, ?_, ?_⟩⟩
  · refine fr id (fun w _ t ht => (ht t rfl).elim) fun i => ⟨Pi.single 0 1, Pi.single 0 1, ?_⟩
    ext t
    simp [mu12C, Subsingleton.elim t i]
  · refine rk id fun f => ⟨fun h i => ?_, fun h x => by simp [show f = 0 from funext h]⟩
    have := congrFun (h (Pi.single i 1)) 0
    fin_cases i <;> simpa [mu12C, Pi.single_apply] using this
  · refine fr (fun _ => ⟨2, by omega⟩) ?_ fun i => ⟨Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨1, by omega⟩ 1, ?_⟩
    · rintro w ⟨x, y, rfl⟩ t ht
      simp [mu11B, show t.val ≠ 2 from fun h => ht 0 (Fin.ext h.symm)]
    · ext t
      simp [mu11B, Pi.single_apply, Fin.ext_iff]
  · refine fr (fun _ => ⟨0, by omega⟩) ?_ fun i => ⟨Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨0, by omega⟩ 1, ?_⟩
    · rintro w ⟨x, y, rfl⟩ t ht
      simp [mu12B, show t.val ≠ 0 from fun h => ht 0 (Fin.ext h.symm)]
    · ext t
      simp [mu12B, Pi.single_apply, Fin.ext_iff]
  · refine rk (Fin.castLE (by omega)) fun f => ⟨fun h i => ?_, fun h x => ?_⟩
    · have := congrFun (h (Pi.single ⟨i, by omega⟩ 1)) ⟨0, by omega⟩
      fin_cases i <;> simpa [mu12B, Pi.single_apply, Fin.ext_iff, Fin.castLE] using this
    · have a : f ⟨0, by omega⟩ = 0 := h 0
      have b : f ⟨1, by omega⟩ = 0 := h 1
      ext j
      simp [mu12B, a, b]
  · refine fr (fun _ => ⟨0, by omega⟩) ?_ fun i => ⟨Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨0, by omega⟩ 1, ?_⟩
    · rintro w ⟨x, y, rfl⟩ t ht
      simp [mu12G, show t.val ≠ 0 from fun h => ht 0 (Fin.ext h.symm)]
    · ext t
      simp only [mu12G, LinearMap.mk₂_apply]
      rw [Fintype.sum_eq_single ⟨0, by omega⟩ fun b hb => by simp [hb]]
      simp [Pi.single_apply, Fin.ext_iff, show 0 < r by omega]
  · refine rk (Fin.castLE (by omega)) fun f => ⟨fun h i => ?_, fun h x => ?_⟩
    · have := congrFun (h (Pi.single ⟨i, by omega⟩ 1)) ⟨0, by omega⟩
      simp [mu12G] at this
      rw [Fintype.sum_eq_single ⟨i, by omega⟩ fun b hb => by simp [hb]] at this
      simpa [i.isLt, Fin.castLE] using this
    · have : ∀ i (hi : i < r), f ⟨i, by omega⟩ = 0 := fun i hi => h ⟨i, hi⟩
      ext j
      simp +contextual [mu12G, this]
  · refine fr (Fin.castLE (by omega)) ?_ fun i => ⟨Pi.single ⟨i, by omega⟩ 1, Pi.single ⟨p, by omega⟩ 1, ?_⟩
    · rintro w ⟨x, y, rfl⟩ t ht
      simp [mu11H, show ¬ t.val < p from fun h => ht ⟨t, h⟩ rfl]
    · ext t
      simp [mu11H, Pi.single_apply, Fin.ext_iff, show p ≠ i.val by omega]
      omega
  · refine fr (Fin.castLE hqn) ?_ fun i => ⟨Pi.single ⟨p, by omega⟩ 1, Pi.single ⟨p + i, by omega⟩ 1, ?_⟩
    · rintro w ⟨x, y, rfl⟩ t ht
      simp [mu12H, show ¬ t.val < q from fun h => ht ⟨t, h⟩ rfl]
    · ext t
      simp [mu12H, Pi.single_apply, Fin.ext_iff]
      omega
  · refine rk (fun i => ⟨p + i, by omega⟩) fun f => ⟨fun h i => ?_, fun h x => ?_⟩
    · simpa [mu12H] using congrFun (h (Pi.single ⟨p, by omega⟩ 1)) ⟨i, by omega⟩
    · ext j
      simp [mu12H]
      exact fun a => Or.inr (h ⟨j, a⟩)
