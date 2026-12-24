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

private theorem merge {n a b : ℕ} {u v : SimpleGraph (Fin n)}
    (hu : u ∈ regularGraphs n a) (hv : v ∈ regularGraphs n b) (h : Disjoint u v) :
    u ⊔ v ∈ regularGraphs n (a+b) := by
  classical
  simp only [regularGraphs,mem_filter,mem_univ,true_and] at hu hv ⊢
  intro i
  rw [SimpleGraph.neighborSet_sup,
    Set.ncard_union_eq (SimpleGraph.disjoint_neighborSet.mpr h i),hu i,hv i]

theorem OMA.solution : OMA.R_arxiv_2309_00190_R2_H3_R1.H1 := by
  classical
  intro n a b c g
  let T := SimpleGraph (Fin n) × SimpleGraph (Fin n)
  let A := (fibre a (b+c) g).sigma (α := fun _ => T) fun p => fibre b c p.2
  let B := (fibre (a+b) c g).sigma (α := fun _ => T) fun p => fibre a b p.1
  suffices A.card = B.card by
    simp only [A,B,card_sigma] at this
    exact this
  refine card_bij'
    (fun p _ => ⟨(p.1.1 ⊔ p.2.1,p.2.2),(p.1.1,p.2.1)⟩)
    (fun q _ => ⟨(q.2.1,q.2.2 ⊔ q.1.2),(q.2.2,q.1.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨u,h⟩,v,w⟩ hp
    obtain ⟨ha,hb⟩ := mem_sigma.mp hp
    have hp := And.intro ((parts _ _).mp ha) ((parts _ _).mp hb)
    change (_ ∧ _ ∧ Disjoint u h ∧ u ⊔ h = g) ∧ _ ∧ _ ∧ Disjoint v w ∧ v ⊔ w = h at hp
    obtain ⟨⟨hu,_,hd,eq⟩,hv,hw,hvw,rfl⟩ := hp
    obtain ⟨huv,huw⟩ := disjoint_sup_right.mp hd
    exact mem_sigma.mpr ⟨(parts _ _).mpr ⟨merge hu hv huv,hw,
      disjoint_sup_left.mpr ⟨huw,hvw⟩,(sup_assoc u v w).trans eq⟩,
      (parts _ _).mpr ⟨hu,hv,huv,rfl⟩⟩
  · rintro ⟨⟨h,w⟩,u,v⟩ hq
    obtain ⟨ha,hb⟩ := mem_sigma.mp hq
    have hq := And.intro ((parts _ _).mp ha) ((parts _ _).mp hb)
    change (_ ∧ _ ∧ Disjoint h w ∧ h ⊔ w = g) ∧ _ ∧ _ ∧ Disjoint u v ∧ u ⊔ v = h at hq
    obtain ⟨⟨_,hw,hd,eq⟩,hu,hv,huv,rfl⟩ := hq
    obtain ⟨huw,hvw⟩ := disjoint_sup_left.mp hd
    exact mem_sigma.mpr ⟨(parts _ _).mpr ⟨hu,merge hv hw hvw,
      disjoint_sup_right.mpr ⟨huv,huw⟩,(sup_assoc u v w).symm.trans eq⟩,
      (parts _ _).mpr ⟨hv,hw,hvw,rfl⟩⟩
  · rintro ⟨⟨u,h⟩,v,w⟩ hp
    obtain ⟨ha,hb⟩ := mem_sigma.mp hp
    have hp := And.intro ((parts _ _).mp ha) ((parts _ _).mp hb)
    change (_ ∧ _ ∧ Disjoint u h ∧ u ⊔ h = g) ∧ _ ∧ _ ∧ Disjoint v w ∧ v ⊔ w = h at hp
    obtain ⟨_,_,_,_,rfl⟩ := hp
    rfl
  · rintro ⟨⟨h,w⟩,u,v⟩ hq
    obtain ⟨ha,hb⟩ := mem_sigma.mp hq
    have hq := And.intro ((parts _ _).mp ha) ((parts _ _).mp hb)
    change (_ ∧ _ ∧ Disjoint h w ∧ h ⊔ w = g) ∧ _ ∧ _ ∧ Disjoint u v ∧ u ⊔ v = h at hq
    obtain ⟨_,_,_,_,rfl⟩ := hq
    rfl
