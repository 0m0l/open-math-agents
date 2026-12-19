import OMAStatements.S_mo_280674
import Mathlib

-- Problem: mo-280674
-- Upstream: https://mathoverflow.net/questions/280674
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_280674

namespace OMA.Aux_mo_280674

variable {M I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {U : I → Set M} {ρ : M → (I →₀ R)}

lemma weighted (h : IsPartitionOfUnity U ρ) (x : M) (f : I → V) (v : V)
    (hf : ∀ i, x ∈ U i → f i = v) :
    (∑ i ∈ (ρ x).support, ρ x i • f i) = v := by
  calc
    _ = ∑ i ∈ (ρ x).support, ρ x i • v := by
      exact Finset.sum_congr rfl fun i hi => by rw [hf i (h.1 x i (Finsupp.mem_support_iff.mp hi))]
    _ = v := by
      rw [← Finset.sum_smul]
      change (ρ x).sum (fun _ r => r) • v = v
      rw [h.2 x, one_smul]

lemma glue (h : IsPartitionOfUnity U ρ) (c : (Fin 1 → I) → M → V)
    (hc : ∀ σ x, x ∈ CechOverlap U σ → cechDiff c σ x = 0)
    (i : I) (x : M) (hi : x ∈ U i) : cechGlue ρ c x = c (fun _ => i) x := by
  apply weighted h x (fun j => c (fun _ => j) x)
  intro j hj
  have H := hc ![i,j] x (Set.mem_iInter.mpr fun k => by fin_cases k <;> assumption)
  have e₀ : ![i,j] ∘ Fin.succ (n := 1) = fun _ => j := by funext k; fin_cases k; rfl
  have e₁ : ![i,j] ∘ (1 : Fin 2).succAbove = fun _ => i := by funext k; fin_cases k; rfl
  simpa [cechDiff, Fin.sum_univ_two, e₀, e₁, ← sub_eq_add_neg, sub_eq_zero] using H

lemma square (p : ℕ) (c : (Fin (p + 1) → I) → M → V) (σ : Fin (p + 3) → I) (x : M) :
    cechDiff (cechDiff c) σ x = 0 := by
  simp only [cechDiff, Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun a _ => (a.1.succAbove a.2, a.2.predAbove a.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    dsimp
    have e : (σ ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
        (σ ∘ i.succAbove) ∘ j.succAbove := by
      funext k
      simp only [Function.comp_apply, Fin.succAbove_succAbove_succAbove_predAbove]
    rw [e, Fin.neg_one_pow_succAbove_add_predAbove, neg_smul, add_neg_cancel]
  · exact fun a _ _ he => Fin.succAbove_ne _ _ (congrArg Prod.fst he)
  · simp
  · rintro ⟨i,j⟩ _
    simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]

lemma contract {p : ℕ} (c : (Fin (p + 2) → I) → M → V)
    (σ : Fin (p + 2) → I) (x : M) (a : I)
    (hc : cechDiff c (Fin.cons a σ) x = 0) :
    (∑ j : Fin (p + 2), ((-1 : ℤ) ^ j.val) • c (Fin.cons a (σ ∘ j.succAbove)) x) =
      c σ x := by
  have e (j : Fin (p + 2)) : (Fin.cons a σ : Fin (p + 3) → I) ∘ j.succ.succAbove =
      Fin.cons a (σ ∘ j.succAbove) := by
    funext k
    cases k using Fin.cases <;> simp [Fin.succ_succAbove_succ]
  have e₀ : (Fin.cons a σ : Fin (p + 3) → I) ∘ Fin.succ = σ := by
    funext k; simp
  rw [cechDiff, Fin.sum_univ_succ] at hc
  symm
  simpa [e, e₀, pow_succ, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] using hc

lemma shifted {p : ℕ} (σ : Fin (p + 1) → I) (a : I) (i : Fin p) :
    (Fin.cons a (σ ∘ Equiv.swap i.castSucc i.succ) : Fin (p + 2) → I) =
    (Fin.cons a σ : Fin (p + 2) → I) ∘ Equiv.swap i.succ.castSucc i.succ.succ := by
  funext k
  cases k using Fin.cases with
  | zero => simp [Equiv.swap_apply_def, Ne.symm (Fin.succ_ne_zero _)]
  | succ k =>
    by_cases h : k = i.castSucc
    · subst k; simp
    by_cases g : k = i.succ
    · subst k; simp
    simp [Equiv.swap_apply_def, h, g]

end OMA.Aux_mo_280674

open OMA.Aux_mo_280674

theorem OMA.solution : type_of% @OMA.S_mo_280674.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M I V _ p c σ x
    exact square p c σ x
  · intro M I R V _ _ _ U ρ h
    refine ⟨?_, ?_, ?_⟩
    · intro f σ x
      simp [cechDiff, cechAug, Fin.sum_univ_two]
    · intro c hc
      refine ⟨glue h c hc, ?_⟩
      intro g hg
      funext x
      symm
      exact weighted h x (fun j => c (fun _ => j) x) (g x) fun i hi => (hg i x hi).symm
    · intro p c
      constructor
      · intro ha
        constructor
        · intro σ i j hij he x
          unfold cechHomotopy Finsupp.sum
          apply Finset.sum_eq_zero
          intro a _
          dsimp only
          rw [ha.1 (Fin.cons a σ) i.succ j.succ (by simpa using hij) (by simpa using he), smul_zero]
        · intro σ i x
          unfold cechHomotopy Finsupp.sum
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro a _
          dsimp only
          rw [shifted, ha.2, smul_neg]
      · intro hc σ x hx
        unfold cechDiff cechHomotopy Finsupp.sum
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Eq.trans ?_ (weighted h x (fun a => ∑ j : Fin (p + 2),
          ((-1 : ℤ) ^ j.val) • c (Fin.cons a (σ ∘ j.succAbove)) x)
          (c σ x) ?_)
        · simp only [Finset.smul_sum, smul_comm (ρ x _)]
        intro a ha
        apply contract c σ x a
        apply hc
        apply Set.mem_iInter.mpr
        intro k
        cases k using Fin.cases with
        | zero => simpa using ha
        | succ k => simpa using Set.mem_iInter.mp hx k
  · intro M I _ _ U P H
    obtain ⟨J,hJ,e⟩ := TopologicalSpace.isOpen_iUnion_countable U H.1.1
    refine ⟨J,hJ,⟨fun j => H.1.1 j.val, ?_⟩, ?_⟩
    · rw [Set.iUnion_subtype, e, H.1.2]
    · intro s hs hn
      have E : (⋂ i ∈ s.image Subtype.val, U i) = ⋂ j ∈ s, U j.val := by
        ext x
        simp
      rw [← E] at hn ⊢
      exact H.2 _ (hs.image _) hn
  · intro M I R V _ _ _ U J ρ ρJ h hJ c hc
    funext x
    exact weighted hJ x (fun j => c (fun _ => j.val) x) (cechGlue ρ c x)
      fun j hj => (glue h c hc j.val x hj).symm
