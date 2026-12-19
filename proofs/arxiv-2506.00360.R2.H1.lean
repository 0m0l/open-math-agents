import OMAReductions.R_arxiv_2506_00360_R2
import Mathlib

/-!
Step H1 of reduction arxiv-2506.00360.R2. Every permutation `g` factors uniquely as `t * y` with
`t ∈ T`, `y ∈ Y`; grouping the solutions `g` by their `T`-factor `t` and sending `y ↦ t * y`
gives a bijection on each fibre, since `f ∘ (t * y) = (f ∘ t) ∘ y` and the sign is multiplicative.
-/

open Equiv

theorem OMA.solution : OMA.R_arxiv_2506_00360_R2.H1 := by
  classical
  intro n m T Y huniq f0 f s
  choose d hd using huniq
  have e : ∀ p : Perm (Fin n) → Prop, {y | p y}.ncard = (Finset.univ.filter p).card := by
    intro p
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp
  rw [finsum_mem_eq_toFinset_sum]
  simp only [e]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => (d g).1) (t := T.toFinset)
    (fun g _ => Set.mem_toFinset.mpr (hd g).1.1)]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have htT : t ∈ T := Set.mem_toFinset.mp ht
  refine Finset.card_bij (fun y _ => t * y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨hyY, hf, hs⟩ := hy
    have hsg : Perm.sign (t * y) = s := by
      rw [Perm.sign_mul, hs, mul_inv_cancel_left]
    have hfg : f ∘ ⇑(t * y) = f0 := by
      rw [Perm.coe_mul]
      exact hf
    refine ⟨⟨hfg, hsg⟩, ?_⟩
    have := (hd (t * y)).2 (t, y) ⟨htT, hyY, rfl⟩
    rw [← this]
  · intro y₁ _ y₂ _ h
    exact mul_left_cancel h
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨⟨hfg, hsg⟩, hdt⟩ := hg
    obtain ⟨⟨_, hY, hmul⟩, _⟩ := hd g
    rw [hdt] at hmul
    refine ⟨(d g).2, ?_, hmul⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hY, ?_, ?_⟩
    · have : f ∘ ⇑(t * (d g).2) = f0 := by rw [hmul]; exact hfg
      rw [Perm.coe_mul] at this
      exact this
    · have : Perm.sign (t * (d g).2) = s := by rw [hmul]; exact hsg
      rw [Perm.sign_mul] at this
      rw [← this, inv_mul_cancel_left]
