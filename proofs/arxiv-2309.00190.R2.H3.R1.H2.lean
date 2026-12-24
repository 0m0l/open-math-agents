import OMAReductions.R_arxiv_2309_00190_R2_H3_R1
import Mathlib
open Finset

private noncomputable def regularGraphs (n d : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun G => ∀ v, (G.neighborSet v).ncard = d

private noncomputable def orderedPairs (n k l : ℕ) := by
  classical
  exact ((regularGraphs n k).product (regularGraphs n l)).filter
    fun pair => Disjoint pair.1 pair.2

private noncomputable def fibre {n : ℕ} (a b : ℕ) (g : SimpleGraph (Fin n)) := by
  classical
  exact (orderedPairs n a b).filter fun p => p.1 ⊔ p.2 = g

private noncomputable def factors {n : ℕ} (a : ℕ) (g : SimpleGraph (Fin n)) := by
  classical
  exact (regularGraphs n a).filter fun f => f ≤ g


private theorem parts {n a b : ℕ} (g : SimpleGraph (Fin n)) (p : SimpleGraph (Fin n) × SimpleGraph (Fin n)) :
    p ∈ fibre a b g ↔ p.1 ∈ regularGraphs n a ∧ p.2 ∈ regularGraphs n b ∧
      Disjoint p.1 p.2 ∧ p.1 ⊔ p.2 = g := by
  classical
  constructor
  · intro h
    obtain ⟨h0,he⟩ := mem_filter.mp h
    obtain ⟨h1,hd⟩ := mem_filter.mp h0
    exact ⟨(mem_product.mp h1).1,(mem_product.mp h1).2,hd,he⟩
  · rintro ⟨h1,h2,hd,he⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h1,h2⟩,hd⟩,he⟩

theorem OMA.solution : OMA.R_arxiv_2309_00190_R2_H3_R1.H2 := by
  classical
  intro n a b g hg
  change g ∈ regularGraphs n (a+b) at hg
  change (fibre a b g).card = (factors a g).card
  refine card_bij' (fun p _ => p.1) (fun f _ => (f,g \ f)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨ha,_,_,eq⟩ := (parts _ _).mp hp
    exact mem_filter.mpr ⟨ha,le_sup_left.trans_eq eq⟩
  · intro f hf
    obtain ⟨ha,le⟩ := mem_filter.mp hf
    refine (parts _ _).mpr ⟨ha,?_,disjoint_sdiff_self_right,sup_sdiff_cancel_right le⟩
    simp only [regularGraphs,mem_filter,mem_univ,true_and] at ha hg ⊢
    intro v
    rw [SimpleGraph.neighborSet_sdiff,Set.ncard_sdiff (SimpleGraph.neighborSet_mono le v),
      hg v,ha v,Nat.add_sub_cancel_left]
  · rintro ⟨f,h⟩ hp
    obtain ⟨_,_,hd,eq⟩ := (parts _ _).mp hp
    change f ⊔ h = g at eq
    change Disjoint f h at hd
    change (f,g \ f) = (f,h)
    rw [← eq,hd.sup_sdiff_cancel_left]
