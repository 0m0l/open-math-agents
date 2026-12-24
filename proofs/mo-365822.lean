import OMAStatements.S_mo_365822
import Mathlib

private lemma separate {k B : Type} [Field k] [CommRing B] [Algebra k B] {m : ℕ}
    (q : Fin m → B →ₐ[k] k) (hq : Function.Injective q) (v : Fin m → k) :
    ∃ b : B, ∀ i, q i b = v i := by
  classical
  have h (i j : Fin m) (hij : i ≠ j) : ∃ b : B, q i b = 1 ∧ q j b = 0 := by
    have hn : ∃ x, q i x ≠ q j x := by
      by_contra! hh
      exact hij (hq (AlgHom.ext hh))
    obtain ⟨x,hx⟩ := hn
    refine ⟨algebraMap k B (q i x - q j x)⁻¹ * (x - algebraMap k B (q j x)), ?_, ?_⟩ <;> simp [sub_ne_zero.mpr hx]
  let f (i j : Fin m) := if hh : i = j then (1 : B) else (h i j hh).choose
  have hf (i j) : q i (f i j) = 1 := by
    by_cases hh : i = j
    · simp [f,hh]
    · simp [f,hh,(h i j hh).choose_spec.1]
  have hz (i j) (hh : i ≠ j) : q j (f i j) = 0 := by simp [f,hh,(h i j hh).choose_spec.2]
  refine ⟨∑ i, algebraMap k B (v i) * ∏ j, f i j, fun j => ?_⟩
  rw [map_sum, Finset.sum_eq_single j]
  · simp [hf]
  · intro i _ hij
    simp only [map_mul,map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (hz i j hij),mul_zero]
  · simp

open Polynomial in

theorem OMA.solution : type_of% @OMA.S_mo_365822.main := by
  intro k A B K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p m q
  classical
  let v : Fin m ↪ k := Fin.valEmbedding.trans (Infinite.natEmbedding k)
  obtain ⟨b,hb⟩ := separate (fun i => (q i).1) (Subtype.val_injective.comp q.injective) v
  have hi : IsIntegral A b := Algebra.IsIntegral.isIntegral b
  let P := minpoly A b
  have hmon : P.Monic := minpoly.monic hi
  have hr (i) : IsRoot (P.map p.toRingHom) (v i) := by
    have hc : (q i).1.toRingHom.comp (algebraMap A B) = p.toRingHom := RingHom.ext (q i).2
    have hh := congrArg (q i).1 (minpoly.aeval A b)
    change (q i).1.toRingHom (eval₂ (algebraMap A B) b P) = _ at hh
    rw [hom_eval₂,hc] at hh
    simpa [IsRoot,eval_map,← hb i] using hh
  have hd : (Finset.univ.map v).card ≤ (P.map p.toRingHom).natDegree := by
    apply card_le_degree_of_subset_roots
    intro a ha
    change a ∈ Finset.univ.map v at ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    exact (mem_roots (hmon.map _).ne_zero).2 (hr i)
  have hdeg := minpoly.isIntegrallyClosed_eq_field_fractions K L hi
  have hh := minpoly.natDegree_le (A := K) (algebraMap B L b)
  rw [hdeg,hmon.natDegree_map] at hh
  simpa [hmon.natDegree_map] using hd.trans (by rwa [hmon.natDegree_map])
