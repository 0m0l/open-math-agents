import OMAStatements.S_mo_372584
import Mathlib

-- Problem: mo-372584
-- Upstream: https://mathoverflow.net/questions/372584
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_372584

open OMA.S_mo_372584
open scoped BigOperators

variable {K l M : Type*} [Field K] [LieRing l] [LieAlgebra K l]
  [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]

theorem stable_span (h : LieSubalgebra K l) (gI : LieIdeal K l)
    (htop : h.toSubmodule ⊔ gI.toSubmodule = ⊤)
    (lam : h → K) (v : M) (hv : v ∈ weightSpace h M lam) :
    ∃ N : LieSubmodule K l M, v ∈ N ∧
      N.toSubmodule = (LieSubmodule.lieSpan K gI.toLieSubalgebra ({v} : Set M)).toSubmodule := by
  let S := LieSubmodule.lieSpan K gI.toLieSubalgebra ({v} : Set M)
  have hstable (x : h) (w : M) (hw : w ∈ S) : ⁅(x : l), w⁆ ∈ S := by
    induction hw using LieSubmodule.lieSpan_induction with
    | mem y hy =>
      have hy' : y = v := Set.mem_singleton_iff.mp hy
      subst y
      rw [show ⁅(x : l), v⁆ = lam x • v from hv x]
      exact S.smul_mem _ (LieSubmodule.subset_lieSpan (Set.mem_singleton v))
    | zero => simp
    | add a b ha hb ia ib => rw [lie_add]; exact S.add_mem ia ib
    | smul c a ha ia => rw [lie_smul]; exact S.smul_mem c ia
    | lie y a ha ia =>
      change ⁅(x : l), ⁅(y : l), a⁆⁆ ∈ S
      rw [leibniz_lie]
      have hz : ⁅(x : l), (y : l)⁆ ∈ gI := gI.lie_mem y.property
      have h1 : ⁅(⟨⁅(x : l), (y : l)⁆, hz⟩ : gI.toLieSubalgebra), a⁆ ∈ S :=
        S.lie_mem ha
      have h2 : ⁅y, ⁅(x : l), a⁆⁆ ∈ S := S.lie_mem ia
      exact S.add_mem h1 h2
  let N : LieSubmodule K l M := {
    S.toSubmodule with
    lie_mem := by
      intro x w hw
      have hx : x ∈ h.toSubmodule ⊔ gI.toSubmodule := by rw [htop]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      rw [add_lie]
      exact S.add_mem (hstable ⟨a, ha⟩ w hw)
        (S.lie_mem (x := (⟨b, hb⟩ : gI.toLieSubalgebra)) hw) }
  exact ⟨N, LieSubmodule.subset_lieSpan (Set.mem_singleton v), rfl⟩

theorem extract_weight (h : LieSubalgebra K l) (N : Submodule K M)
    (hn : ∀ x : h, ∀ w ∈ N, ⁅(x : l), w⁆ ∈ N)
    (s : Finset (h → K)) (f : (h → K) → M)
    (hf : ∀ i ∈ s, f i ∈ weightSpace h M i)
    (hs : (∑ i ∈ s, f i) ∈ N) :
    ∀ i ∈ s, f i ∈ N := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert j s hj ih =>
    have hft : ∀ i ∈ s, f i ∈ weightSpace h M i :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfj := hf j (Finset.mem_insert_self j s)
    have hrest : ∀ i ∈ s, f i ∈ N := by
      intro i hi
      have hij : i ≠ j := fun e => hj (e ▸ hi)
      obtain ⟨x, hx⟩ : ∃ x : h, i x ≠ j x := by
        by_contra hh
        push Not at hh
        exact hij (funext hh)
      let g : (h → K) → M := fun k => (k x - j x) • f k
      have hgs : (∑ k ∈ s, g k) ∈ N := by
        have hh := N.sub_mem (hn x _ hs) (N.smul_mem (j x) hs)
        rw [Finset.sum_insert hj, lie_add, smul_add,
          show ⁅(x : l), f j⁆ = j x • f j from hfj x] at hh
        have hsum : (∑ k ∈ s, g k) =
            ⁅(x : l), ∑ k ∈ s, f k⁆ - j x • (∑ k ∈ s, f k) := by
          rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k hk
          rw [show ⁅(x : l), f k⁆ = k x • f k from hft k hk x]
          exact sub_smul _ _ _
        rw [hsum]
        convert hh using 1 ; abel
      have hg := ih g (fun k hk => (weightSpace h M k).smul_mem _ (hft k hk)) hgs i hi
      have hz : i x - j x ≠ 0 := sub_ne_zero.mpr hx
      have hh := N.smul_mem (i x - j x)⁻¹ hg
      change (i x - j x)⁻¹ • ((i x - j x) • f i) ∈ N at hh
      simpa [smul_smul, hz] using hh
    have hsum := N.sum_mem hrest
    rw [Finset.sum_insert hj] at hs
    have hjN : f j ∈ N := by
      convert N.sub_mem hs hsum using 1 ; abel
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hjN
    · exact hrest i hi

theorem weight_indep (h : LieSubalgebra K l) : iSupIndep (weightSpace h M) := by
  classical
  rw [iSupIndep_iff_supIndep]
  intro s
  rw [Finset.supIndep_iff_disjoint_erase]
  intro i hi
  rw [Submodule.disjoint_def]
  intro w hwi hwr
  rw [Finset.sup_eq_iSup] at hwr
  obtain ⟨f, hf⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (weightSpace h M) w).mp hwr
  let g : (h → K) → M := fun k => if k = i then -w else (f k : M)
  have hg : ∀ k ∈ s, g k ∈ weightSpace h M k := by
    intro k hk
    by_cases e : k = i
    · subst k; simpa only [g, if_pos rfl] using (weightSpace h M i).neg_mem hwi
    · simp [g, e]
  have he : (∑ k ∈ s.erase i, g k) = w := by
    rw [← hf]
    apply Finset.sum_congr rfl
    intro k hk
    simp [g, (Finset.mem_erase.mp hk).1]
  have hz : (∑ k ∈ s, g k) ∈ (⊥ : Submodule K M) := by
    rw [← Finset.insert_erase hi, Finset.sum_insert (Finset.notMem_erase _ _), he]
    simp [g]
  have hh := extract_weight h (⊥ : Submodule K M) (by simp) s g hg hz i hi
  simpa [g] using hh

theorem weight_decomp (h : LieSubalgebra K l)
    (ht : (⨆ μ : h → K, weightSpace h M μ) = ⊤)
    (N : Submodule K M) (hn : ∀ x : h, ∀ w ∈ N, ⁅(x : l), w⁆ ∈ N) :
    N = ⨆ μ : h → K, N ⊓ weightSpace h M μ := by
  classical
  apply le_antisymm _ (iSup_le fun _ => inf_le_left)
  intro w hw
  have hw' : w ∈ ⨆ μ : h → K, weightSpace h M μ := by rw [ht]; trivial
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hw'
  have hsf : (∑ i ∈ f.support, f i) ∈ N := by
    change f.sum (fun _ x => x) ∈ N
    rwa [hsum]
  have hmem := extract_weight h N hn f.support f (fun i _ => hf i) hsf
  rw [← hsum]
  exact Submodule.sum_mem _ fun i hi => (le_iSup (fun μ => N ⊓ weightSpace h M μ) i)
    ⟨hmem i hi, hf i⟩

end OMA.Aux_mo_372584

namespace OMA.Aux_mo_372584

open OMA.S_mo_372584

variable {K l M : Type*} [Field K] [LieRing l] [LieAlgebra K l]
  [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]

theorem locally_finite (h : LieSubalgebra K l) (gI : LieIdeal K l)
    (htop : h.toSubmodule ⊔ gI.toSubmodule = ⊤)
    (ht : (⨆ μ : h → K, weightSpace h M μ) = ⊤)
    (hf : ∀ (μ : h → K) (v : M), v ∈ weightSpace h M μ →
      Module.Finite K (LieSubmodule.lieSpan K gI.toLieSubalgebra ({v} : Set M))) :
    ∀ u : M, ∃ N : LieSubmodule K l M, Module.Finite K N ∧ u ∈ N := by
  let P : Submodule K M := {
    carrier := {u | ∃ N : LieSubmodule K l M, Module.Finite K N ∧ u ∈ N}
    zero_mem' := by
      refine ⟨⊥, ?_, zero_mem _⟩
      change Module.Finite K ((⊥ : LieSubmodule K l M).toSubmodule)
      rw [LieSubmodule.bot_toSubmodule]
      infer_instance
    add_mem' := by
      rintro a b ⟨A, hA, ha⟩ ⟨B, hB, hb⟩
      refine ⟨A ⊔ B, ?_, add_mem (LieSubmodule.mem_sup_left ha) (LieSubmodule.mem_sup_right hb)⟩
      change Module.Finite K (A ⊔ B).toSubmodule
      rw [LieSubmodule.sup_toSubmodule]
      have : Module.Finite K A.toSubmodule := hA
      have : Module.Finite K B.toSubmodule := hB
      infer_instance
    smul_mem' := by
      rintro c a ⟨A, hA, ha⟩
      exact ⟨A, hA, A.smul_mem c ha⟩ }
  have hp : (⨆ μ : h → K, weightSpace h M μ) ≤ P := by
    apply iSup_le
    intro μ v hv
    obtain ⟨N, hvN, hN⟩ := stable_span h gI htop μ v hv
    refine ⟨N, ?_, hvN⟩
    change Module.Finite K N.toSubmodule
    rw [hN]
    exact hf μ v hv
  rw [ht] at hp
  intro u
  exact hp (Submodule.mem_top : u ∈ (⊤ : Submodule K M))

omit [LieAlgebra K l] [LieModule K l M] in
theorem finite_of_le_lie {A B : LieSubmodule K l M} (h : A ≤ B)
    (hb : Module.Finite K B) : Module.Finite K A := by
  have : Module.Finite K B.toSubmodule := hb
  exact Submodule.finiteDimensional_of_le (show A.toSubmodule ≤ B.toSubmodule from h)

omit [LieAlgebra K l] [LieModule K l M] in
theorem finrank_lt_lie {A B : LieSubmodule K l M} (h : A < B)
    (hb : Module.Finite K B) : Module.finrank K A < Module.finrank K B := by
  have : Module.Finite K B.toSubmodule := hb
  exact Submodule.finrank_lt_finrank_of_lt (show A.toSubmodule < B.toSubmodule from h)

omit [LieAlgebra K l] [LieModule K l M] in
theorem semisimple_decomp
    (hloc : ∀ u : M, ∃ N : LieSubmodule K l M, Module.Finite K N ∧ u ∈ N)
    (hsplit : ∀ N : LieSubmodule K l M, Module.Finite K N →
      ∀ U : LieSubmodule K l M, U ≤ N →
        ∃ W : LieSubmodule K l M, W ≤ N ∧ U ⊓ W = ⊥ ∧ U ⊔ W = N) :
    ∃ T : Set (LieSubmodule K l M),
      (∀ S ∈ T, IsAtom S ∧ Module.Finite K S) ∧
      iSupIndep (fun S : T => (S : LieSubmodule K l M)) ∧
      (⨆ S : T, (S : LieSubmodule K l M)) = ⊤ := by
  classical
  let P : LieSubmodule K l M := sSup {A : LieSubmodule K l M | IsAtom A}
  have hfin : ∀ N : LieSubmodule K l M, Module.Finite K N → N ≤ P := by
    intro N
    induction N using (measure (fun A : LieSubmodule K l M => Module.finrank K A)).wf.induction with
    | h N ih =>
      intro hN
      by_cases hb : N = ⊥
      · simp [hb]
      by_cases ha : IsAtom N
      · exact le_sSup ha
      have hex : ∃ U : LieSubmodule K l M, U < N ∧ U ≠ ⊥ := by
        by_contra hh
        push Not at hh
        exact ha ⟨hb, hh⟩
      obtain ⟨U, hU, hnU⟩ := hex
      obtain ⟨W, hW, hInf, hSup⟩ := hsplit N hN U hU.le
      have hW' : W < N := by
        refine lt_of_le_of_ne hW ?_
        intro e
        rw [e, inf_eq_left.mpr hU.le] at hInf
        exact hnU hInf
      rw [← hSup]
      exact sup_le (ih U (finrank_lt_lie hU hN) (finite_of_le_lie hU.le hN))
        (ih W (finrank_lt_lie hW' hN) (finite_of_le_lie hW hN))
  have hP : P = ⊤ := by
    apply top_unique
    intro u _
    obtain ⟨N, hN, hu⟩ := hloc u
    exact hfin N hN hu
  obtain ⟨T, hi, ht, ha⟩ := exists_sSupIndep_of_sSup_atoms_eq_top hP
  refine ⟨T, ?_, (sSupIndep_iff T).mp hi, ?_⟩
  · intro S hS
    have hs := ha hS
    refine ⟨hs, ?_⟩
    obtain ⟨u, hu, hne⟩ : ∃ u : M, u ∈ S ∧ u ≠ 0 := by
      by_contra hh
      push Not at hh
      apply hs.ne_bot
      exact le_antisymm (fun u hu => by simpa using hh u hu) bot_le
    obtain ⟨N, hN, huN⟩ := hloc u
    have hIn : S ⊓ N ≠ ⊥ := by
      intro e
      have hm : u ∈ S ⊓ N := ⟨hu, huN⟩
      rw [e] at hm
      exact hne (by simpa using hm)
    have hEq : S ⊓ N = S := by
      rcases hs.le_iff.mp (inf_le_left : S ⊓ N ≤ S) with h | h
      · exact False.elim (hIn h)
      · exact h
    exact finite_of_le_lie (hEq ▸ inf_le_right) hN
  · simpa only [sSup_eq_iSup'] using ht

end OMA.Aux_mo_372584

namespace OMA.Aux_mo_372584

open OMA.S_mo_372584

theorem concrete :
    cartanLevi.toSubmodule ⊔ sl2IdealLevi.toSubmodule = ⊤ ∧
      sl2IdealLevi ≠ ⊤ ∧ cartanLevi ≠ ⊤ := by
  constructor
  · apply top_unique
    intro X _
    let D : sl3Q := ⟨Matrix.diagonal (fun i => X.1.1 i i), by
      change Matrix.trace (Matrix.diagonal (fun i : Fin 3 => X.1.1 i i)) = 0
      have hX : Matrix.trace X.1.1 = 0 := X.1.property
      simpa [Matrix.trace] using hX⟩
    let E : leviSL3 := ⟨D, by
      change D.1 0 2 = 0 ∧ D.1 1 2 = 0 ∧ D.1 2 0 = 0 ∧ D.1 2 1 = 0
      simp [D]⟩
    have hE : E ∈ cartanLevi := by
      change E.1.1 0 1 = 0 ∧ E.1.1 1 0 = 0
      simp [E, D]
    have hR : X - E ∈ sl2IdealLevi := by
      change (X.1.1 - E.1.1) 2 2 = 0
      simp [E, D]
    exact Submodule.mem_sup.mpr ⟨E, hE, X - E, hR, by abel⟩
  constructor
  · intro ht
    let X : sl3Q := LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 3) 2 (1 : ℚ)
    let Y : leviSL3 := ⟨X, by
      change X.1 0 2 = 0 ∧ X.1 1 2 = 0 ∧ X.1 2 0 = 0 ∧ X.1 2 1 = 0
      simp [X, Matrix.single]⟩
    have hy : Y ∈ sl2IdealLevi := by rw [ht]; trivial
    change Y.1.1 2 2 = 0 at hy
    norm_num [Y, X, Matrix.single, show (0 : Fin 3) ≠ 2 by decide] at hy
  · intro ht
    let X : sl3Q := LieAlgebra.SpecialLinear.single (0 : Fin 3) 1 (by decide) (1 : ℚ)
    let Y : leviSL3 := ⟨X, by
      change X.1 0 2 = 0 ∧ X.1 1 2 = 0 ∧ X.1 2 0 = 0 ∧ X.1 2 1 = 0
      simp [X, Matrix.single]⟩
    have hy : Y ∈ cartanLevi := by rw [ht]; trivial
    change Y.1.1 0 1 = 0 ∧ Y.1.1 1 0 = 0 at hy
    norm_num [Y, X, Matrix.single] at hy

end OMA.Aux_mo_372584

theorem OMA.solution : type_of% @OMA.S_mo_372584.main := by
  open OMA.Aux_mo_372584 in
  refine ⟨?_, ?_, concrete⟩
  · intro K l M _ _ _ _ _ _ _ h gI htop
    refine ⟨stable_span h gI htop, ?_, locally_finite h gI htop⟩
    intro ht
    exact ⟨weight_indep h, weight_decomp h ht⟩
  · intro K l M _ _ _ _ _ _ _
    exact OMA.Aux_mo_372584.semisimple_decomp
