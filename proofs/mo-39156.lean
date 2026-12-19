import OMAStatements.S_mo_39156

open OMA.S_mo_39156

namespace OMA.P_mo_39156

open Polynomial Finset
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {l : ℕ}

noncomputable def poly (a : Fin l → F) : F[X] :=
  ∑ i : Fin l, monomial i.val (a i)

lemma poly_coeff (a : Fin l → F) (i : Fin l) :
    (poly a).coeff i.val = a i := by
  classical
  rw [poly, finsetSum_coeff, Finset.sum_eq_single i]
  · exact coeff_monomial_same _ _
  · intro j hj hji
    exact coeff_monomial_of_ne _ (fun h => hji (Fin.val_injective h.symm))
  · simp

lemma poly_inj : Function.Injective (poly (F := F) (l := l)) := by
  intro a b h
  funext i
  simpa only [poly_coeff] using congrArg (fun p : F[X] => p.coeff i.val) h

lemma poly_deg (a : Fin l → F) (hl : 1 ≤ l) : (poly a).natDegree < l := by
  have h : (poly a).natDegree ≤ l - 1 := by
    unfold poly
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_monomial_le (a i)).trans (by have := i.isLt; omega)
  omega

def graph (p : F[X]) : Finset (F × F) :=
  Finset.univ.image (fun x : F => (x, p.eval x))

lemma graph_card (p : F[X]) : (graph p).card = Fintype.card F := by
  unfold graph
  rw [Finset.card_image_of_injective]
  · simp
  · intro x y h
    exact congrArg Prod.fst h

lemma graph_eval {p : F[X]} {z : F × F} (hz : z ∈ graph p) :
    p.eval z.1 = z.2 := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
  rfl

lemma poly_eq_of_inter (p q : F[X]) (hp : p.natDegree < l) (hq : q.natDegree < l)
    (h : l ≤ (graph p ∩ graph q).card) : p = q := by
  apply eq_of_natDegree_lt_card_of_eval_eq p q
    (ι := ↥(graph p ∩ graph q)) (f := fun z => z.val.1)
  · intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · exact hab
    · have ha := graph_eval (Finset.mem_inter.mp a.prop).1
      have hb := graph_eval (Finset.mem_inter.mp b.prop).1
      exact ha.symm.trans ((congrArg (fun x => p.eval x) hab).trans hb)
  · intro z
    exact (graph_eval (Finset.mem_inter.mp z.prop).1).trans
      (graph_eval (Finset.mem_inter.mp z.prop).2).symm
  · rw [Fintype.card_coe]
    exact (max_lt hp hq).trans_le h

lemma graph_poly_inj (hl : 1 ≤ l) (hc : l ≤ Fintype.card F) :
    Function.Injective (fun a : Fin l → F => graph (poly a)) := by
  intro a b hab
  change graph (poly a) = graph (poly b) at hab
  apply poly_inj
  apply poly_eq_of_inter _ _ (poly_deg a hl) (poly_deg b hl)
  rw [← hab, Finset.inter_self, graph_card]
  exact hc

end OMA.P_mo_39156

open OMA.P_mo_39156

theorem OMA.solution : type_of% @OMA.S_mo_39156.main := by
  intro F _ _ _ l hl hc
  classical
  constructor
  · refine ⟨Finset.univ.image (fun a : Fin l → F => graph (poly a)), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (graph_poly_inj hl hc)]
      simpa using Fintype.card_pi_const F l
    · intro A hA
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
      exact graph_card _
    · intro A hA B hB hne
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
      by_contra! h
      exact hne (congrArg graph (poly_eq_of_inter _ _ (poly_deg a hl) (poly_deg b hl) h))
  · intro 𝓕 hsize hinter
    have hd : (𝓕 : Set (Finset (F × F))).PairwiseDisjoint
        (fun A => A.powersetCard l) := by
      intro A hA B hB hne
      apply Finset.disjoint_left.mpr
      intro C hCA hCB
      have hC : C ⊆ A ∩ B := by
        intro x hx
        exact Finset.mem_inter.mpr
          ⟨(Finset.mem_powersetCard.mp hCA).1 hx, (Finset.mem_powersetCard.mp hCB).1 hx⟩
      have hcard := Finset.card_le_card hC
      rw [(Finset.mem_powersetCard.mp hCA).2] at hcard
      exact (Nat.not_le_of_lt (hinter A hA B hB hne)) hcard
    have hcount : (𝓕.biUnion (fun A => A.powersetCard l)).card =
        𝓕.card * (Fintype.card F).choose l := by
      rw [Finset.card_biUnion hd]
      apply Finset.sum_const_nat
      intro A hA
      rw [Finset.card_powersetCard, hsize A hA]
    rw [← hcount]
    calc
      _ ≤ ((Finset.univ : Finset (F × F)).powersetCard l).card := by
        apply Finset.card_le_card
        intro C hC
        obtain ⟨A, _, hA⟩ := Finset.mem_biUnion.mp hC
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hA).2⟩
      _ = _ := by simp [Finset.card_powersetCard, Fintype.card_prod, pow_two]
