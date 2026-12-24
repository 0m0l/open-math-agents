import OMAStatements.S_mo_211075
import Mathlib

namespace OMA_H_S
open OMA.S_mo_211075

lemma mem0 (k : Type) [Field k] (f : ℤ →₀ k) : f ∈ cechU0 k ↔ ∀ i ∈ f.support, 0 ≤ i := Iff.rfl
lemma mem1 (k : Type) [Field k] (e : ℤ) (f : ℤ →₀ k) : f ∈ cechU1 k e ↔ ∀ i ∈ f.support, i ≤ e := Iff.rfl

lemma h0 (k : Type) [Field k] (e : ℤ) : Nontrivial ↥(cechU0 k ⊓ cechU1 k e) ↔ 0 ≤ e := by
  rw [Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨f, ⟨a, b⟩, hf⟩
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hf
    exact le_trans (a i hi) (b i hi)
  · intro he
    refine ⟨Finsupp.single 0 1, ⟨?_, ?_⟩, by simp⟩
    · intro i hi
      have := Finsupp.support_single_subset hi
      simp at this; omega
    · intro i hi
      have := Finsupp.support_single_subset hi
      simp at this; omega

lemma h1 (k : Type) [Field k] (e : ℤ) : Subsingleton ((ℤ →₀ k) ⧸ (cechU0 k ⊔ cechU1 k e)) ↔ -1 ≤ e := by
  rw [Submodule.Quotient.subsingleton_iff]
  constructor
  · intro h
    by_contra hc
    have : Finsupp.single (-1 : ℤ) (1:k) ∈ cechU0 k ⊔ cechU1 k e := by rw [h]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp this
    have h2 := congrArg (fun f : ℤ →₀ k => f (-1)) hab
    have a0 : a (-1) = 0 := by
      by_contra x
      have := ha (-1) (Finsupp.mem_support_iff.mpr x)
      omega
    have b0 : b (-1) = 0 := by
      by_contra x
      have := hb (-1) (Finsupp.mem_support_iff.mpr x)
      omega
    simp [a0, b0] at h2
  · intro he
    rw [eq_top_iff]
    intro f _
    induction f using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
    | single i c =>
      by_cases hi : 0 ≤ i
      · apply Submodule.mem_sup_left
        intro j hj
        have := Finsupp.support_single_subset hj
        simp at this; omega
      · apply Submodule.mem_sup_right
        intro j hj
        have := Finsupp.support_single_subset hj
        simp at this; omega

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_211075.main := by
  refine ⟨fun k _ e => ⟨OMA_H_S.h0 k e, OMA_H_S.h1 k e⟩, ?_, ?_, ?_⟩
  · intro k _ r a d ha hd j
    exact (OMA_H_S.h1 k _).mpr (by have := ha j; omega)
  · intro k _ m n v hv
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have : ∑ j : Fin m, g j • v j.succ ∈ Submodule.span k {v 0} := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa using hg
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    have := Fintype.linearIndependent_iff.mp hv (Fin.cons (-c) g) (by
      rw [Fin.sum_univ_succ]
      simp [← hc])
    simpa using this j.succ
  · intro k _ m hm ν
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c s t
      funext i
      simp only [ν, Pi.smul_apply, smul_eq_mul, mul_pow]
      have : c ^ (m-1) = c ^ i.val * c ^ (m-1-i.val) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring
    · intro s1 t1 s2 t2 μ h1 h2 hμ h
      have e0 := congrFun h ⟨0, by omega⟩
      have e1 := congrFun h ⟨m-1, by omega⟩
      simp [ν] at e0 e1
      have hm1 : m - 1 ≠ 0 := by omega
      by_cases ht : t2 = 0
      · subst ht
        have hs2 : s2 ≠ 0 := by simpa using h2
        rw [zero_pow hm1, mul_zero] at e0
        have ht1 : t1 = 0 := pow_eq_zero_iff hm1 |>.mp e0
        have hs1 : s1 ≠ 0 := by simpa [ht1] using h1
        exact ⟨s1/s2, div_ne_zero hs1 hs2, by field_simp, by simp [ht1]⟩
      · have ht1 : t1 ≠ 0 := by
          intro x
          rw [x, zero_pow hm1] at e0
          exact mul_ne_zero hμ (pow_ne_zero _ ht) e0.symm
        refine ⟨t1/t2, div_ne_zero ht1 ht, ?_, by field_simp⟩
        have e2 := congrFun h ⟨1, by omega⟩
        simp [ν] at e2
        have p : ∀ t : k, t ^ (m-1) = t ^ (m-1-1) * t := by
          intro t; rw [← pow_succ]; congr 1; omega
        rw [p, p] at e0
        have key : s1 * t2 = s2 * t1 := by
          have : (μ * t2 ^ (m-1-1)) * (s1 * t2) = (μ * t2 ^ (m-1-1)) * (s2 * t1) := by
            have a : s1 * t1 ^ (m-1-1) * t1 = s1 * (μ * (t2 ^ (m-1-1) * t2)) := by
              rw [← e0]; ring
            have b : s1 * t1 ^ (m-1-1) * t1 = μ * (s2 * t2 ^ (m-1-1)) * t1 := by rw [e2]
            linear_combination b - a
          exact mul_left_cancel₀ (mul_ne_zero hμ (pow_ne_zero _ ht)) this
        field_simp
        linear_combination key
    · intro t ht
      have h := Matrix.det_vandermonde_ne_zero_iff.mpr ht
      have := Matrix.linearIndependent_rows_of_det_ne_zero h
      have e : (fun j : Fin m => ν (t j, 1)) = (Matrix.vandermonde t).row := by
        funext j i
        simp [ν, Matrix.vandermonde, Matrix.row]
      rw [e]; exact this
    · intro l hl S hS
      by_contra hc
      apply hl
      have hle : m ≤ S.card := by omega
      obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hle
      let f : Fin m → k := fun j => ((T.equivFinOfCardEq hTc).symm j).1
      have hf : Function.Injective f := fun a b hab =>
        (T.equivFinOfCardEq hTc).symm.injective (Subtype.ext hab)
      exact Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hf
        (fun j => hS _ (hT ((T.equivFinOfCardEq hTc).symm j).2))
