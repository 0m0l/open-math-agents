import OMAStatements.S_mo_259536
import Mathlib

namespace OMA.P266

open Pointwise

theorem freeSpan {k : Type*} [Field k] {m : ℕ} (p : FreeAlgebra k (Fin m)) :
    p ∈ Submodule.span k (Set.range fun w : List (Fin m) => (w.map (FreeAlgebra.ι k)).prod) := by
  set S := Set.range fun w : List (Fin m) => (w.map (FreeAlgebra.ι k)).prod
  have hmul : S * S ⊆ S := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨a ++ b, by simp⟩
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    have : (1 : FreeAlgebra k (Fin m)) ∈ S := ⟨[], by simp⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span this)
  | grade1 i => exact Submodule.subset_span ⟨[i], by simp⟩
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | mul a b ha hb =>
    have := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at this
    exact Submodule.span_mono hmul this

end OMA.P266

open OMA.P266 in
theorem OMA.solution : type_of% @OMA.S_mo_259536.main := by
  intro k A _ _ _ _ grade _ _ P gc d _ _ _ _
  set g := P.generator
  -- square zero for odd generators
  have hsq : ∀ i, P.weight i = 1 → g i * g i = 0 := by
    intro i hi
    have h := gc 1 1 (g i) (g i) (by simpa [hi] using P.homogeneous i)
      (by simpa [hi] using P.homogeneous i)
    have h2 : (2 : k) • (g i * g i) = 0 := by
      rw [two_smul]; nth_rewrite 1 [h]; simp
    have : (2 : k) ≠ 0 := two_ne_zero
    simpa [this] using h2
  have hswap : ∀ i (w : List (Fin P.size)), P.weight i = 1 → i ∈ w →
      g i * (w.map g).prod = 0 := by
    intro i w hi
    induction w with
    | nil => simp
    | cons j w ih =>
      intro hm
      simp only [List.map_cons, List.prod_cons]
      rcases List.mem_cons.1 hm with rfl | hm
      · rw [← mul_assoc, hsq i hi, zero_mul]
      · rw [← mul_assoc, gc _ _ (g i) (g j) (P.homogeneous i) (P.homogeneous j), smul_mul_assoc,
          mul_assoc, ih hm, mul_zero, smul_zero]
  have hzero : ∀ w : List (Fin P.size), ¬ (w.filter fun i => P.weight i == 1).Nodup →
      (w.map g).prod = 0 := by
    intro w
    induction w with
    | nil => simp
    | cons j w ih =>
      intro hn
      simp only [List.map_cons, List.prod_cons]
      by_cases hj : P.weight j = 1
      · rw [List.filter_cons_of_pos (by simpa using hj), List.nodup_cons] at hn
        by_cases hm : j ∈ w.filter fun i => P.weight i == 1
        · exact hswap j w hj (List.mem_of_mem_filter hm)
        · rw [ih (fun h => hn ⟨hm, h⟩), mul_zero]
      · rw [List.filter_cons_of_neg (by simpa using hj)] at hn
        rw [ih hn, mul_zero]
  have hgrade : ∀ w : List (Fin P.size), (w.map g).prod ∈ grade (OMA.S_mo_259536.wordDegree P.weight w) := by
    intro w
    induction w with
    | nil => simpa [OMA.S_mo_259536.wordDegree] using SetLike.GradedOne.one_mem
    | cons j w ih =>
      simp only [List.map_cons, List.prod_cons]
      have hw : OMA.S_mo_259536.wordDegree P.weight (j :: w) = (P.weight j : ℕ) + OMA.S_mo_259536.wordDegree P.weight w := by
        unfold OMA.S_mo_259536.wordDegree
        by_cases hj : P.weight j = 1
        · rw [List.filter_cons_of_pos (by simpa using hj)]; simp [hj]; omega
        · rw [List.filter_cons_of_neg (by simpa using hj)]
          have : P.weight j = 0 := by omega
          simp [this]
      rw [hw]
      exact SetLike.GradedMul.mul_mem (P.homogeneous j) ih
  have hbig : ∀ n, P.size < n → ∀ x ∈ grade n, x = 0 := by
    intro n hn x hx
    obtain ⟨p, rfl⟩ := P.surjective x
    have key : GradedAlgebra.proj grade n (FreeAlgebra.lift k g p) = 0 := by
      clear hx
      have hp := freeSpan p
      induction hp using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w, rfl⟩ := hy
        rw [map_list_prod, List.map_map]
        have hc : FreeAlgebra.lift k g ∘ FreeAlgebra.ι k = g := by
          funext i; simp
        rw [hc]
        by_cases hd : OMA.S_mo_259536.wordDegree P.weight w = n
        · have : ¬ (w.filter fun i => P.weight i == 1).Nodup := by
            intro hnd
            have := hnd.length_le_card
            simp only [Fintype.card_fin] at this
            unfold OMA.S_mo_259536.wordDegree at hd
            omega
          rw [hzero w this, map_zero]
        · rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne grade (hgrade w) hd]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
      | smul r a _ ha => rw [map_smul, map_smul, ha, smul_zero]
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same grade hx] at key
    exact key
  refine ⟨PowerSeries.trunc (P.size + 1) (OMA.S_mo_259536.hilbertSeries grade d), 1, by simp, ?_⟩
  rw [Polynomial.coe_one, mul_one]
  ext n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with h
  · rfl
  · rw [OMA.S_mo_259536.hilbertSeries, PowerSeries.coeff_mk]
    have hsub : Subsingleton (OMA.S_mo_259536.homology grade d n) := by
      constructor
      intro a b
      induction a using Submodule.Quotient.induction_on with
      | H a =>
      induction b using Submodule.Quotient.induction_on with
      | H b =>
      have ha : (a : A) = 0 := hbig n (by omega) a a.2.1
      have hb : (b : A) = 0 := hbig n (by omega) b b.2.1
      congr 1
      ext; rw [ha, hb]
    rw [Module.finrank_zero_of_subsingleton]
    simp

