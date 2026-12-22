import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1

/- Credit: Astra 6.3 Medium.
Call a tuple spoiled at (e,i) if i is outside e and the i-th vertex
equals or sees a common neighbour of e. Forgetting coordinate i
leaves at most L closed neighbourhoods for its value. A union bound
therefore gives an unspoiled tuple. Its common-neighbour sets are
disjoint from the tuple and from one another, since two distinct
triples differ on some coordinate. -/

open Finset SimpleGraph
open scoped Classical

namespace TripleChoice

lemma bound {α β : Type} [Fintype β] (U : Finset α) (F : β → Finset α)
    (m : ℕ) (cover : ∀ a ∈ U, ∃ b, a ∈ F b) (limit : ∀ b, (F b).card ≤ m) :
    U.card ≤ Fintype.card β * m := by
  have s : U ⊆ univ.biUnion F := by
    intro a h
    obtain ⟨b,x⟩ := cover a h
    exact mem_biUnion.mpr ⟨b,mem_univ _,x⟩
  have t := sum_le_sum (s:=univ) (fun b _ => limit b)
  exact (card_le_card s).trans (card_biUnion_le.trans (by simpa using t))

variable {s n : ℕ} (G : SimpleGraph (Fin n))

noncomputable def W (f : Fin s → Fin n) (e : Finset (Fin s)) :=
  univ.filter (fun w => ∀ i ∈ e, G.Adj (f i) w)

def spoiled (e : Finset (Fin s)) (i : Fin s) (f : Fin s → Fin n) :=
  i ∉ e ∧ ∃ w ∈ W G f e, f i = w ∨ G.Adj (f i) w

lemma count {D L : ℕ} (d : ∀ v, G.degree v ≤ D)
    (e : Finset (Fin s)) (i : Fin s) (U : Finset (Fin s → Fin n))
    (bad : ∀ f ∈ U, spoiled G e i f ∧ (W G f e).card ≤ L) :
    U.card ≤ n^(s-1) * (L*(D+1)) := by
  let I := {j : Fin s // j ≠ i}
  let rest (f : Fin s → Fin n) (j : I) := f j.val
  let F (b : I → Fin n) := U.filter fun f => rest f = b
  have sz : Fintype.card (I → Fin n) = n^(s-1) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    simp [I]
  rw [←sz]
  refine bound U F _ (fun f m => ⟨rest f,mem_filter.mpr ⟨m,rfl⟩⟩) ?_
  intro b
  by_cases h : (F b).Nonempty
  · obtain ⟨g,hg⟩ := h
    obtain ⟨gu,gb⟩ := mem_filter.mp hg
    let A (w) := insert w (G.neighborFinset w)
    have cap : ((W G g e).biUnion A).card ≤ L * (D+1) := by
      have le (w) (_ : w ∈ W G g e) : (A w).card ≤ D+1 := by
        exact (card_insert_le _ _).trans (Nat.add_le_add_right
          ((G.card_neighborFinset_eq_degree w).le.trans (d w)) _)
      apply card_biUnion_le.trans
      apply (sum_le_sum le).trans
      simpa using Nat.mul_le_mul_right (D+1) (bad g gu).2
    apply le_trans _ cap
    apply card_le_card_of_injOn (fun f : Fin s → Fin n => f i)
    · intro f hf
      obtain ⟨fu,fb⟩ := mem_filter.mp hf
      obtain ⟨ie,w,hw,a⟩ := (bad f fu).1
      have gw : w ∈ W G g e := by
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        intro j m
        have ne : j ≠ i := fun q => ie (q ▸ m)
        have same : g j = f j := congrFun (gb.trans fb.symm) ⟨j,ne⟩
        rw [same]
        exact (mem_filter.mp hw).2 j m
      exact mem_biUnion.mpr ⟨w,gw,mem_insert.mpr (a.imp_right fun x =>
        (G.mem_neighborFinset _ _).mpr x.symm)⟩
    · intro f hf g' hg' eq
      funext j
      by_cases q : j = i
      · subst j; exact eq
      exact congrFun ((mem_filter.mp hf).2.trans (mem_filter.mp hg').2.symm) ⟨j,q⟩
  · simp [not_nonempty_iff_eq_empty.mp h]

end TripleChoice

open TripleChoice

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro s n G P triple D L deg U good large
  have clean : ∃ f ∈ U, ∀ e, P e → ∀ i, ¬ spoiled G e i f := by
    by_contra! all
    let F (p : Finset (Fin s) × Fin s) := U.filter fun f => P p.1 ∧ spoiled G p.1 p.2 f
    have cap (p) : (F p).card ≤ n^(s-1)*(L*(D+1)) := by
      refine count G deg p.1 p.2 _ ?_
      intro f m
      obtain ⟨a,b,c⟩ := mem_filter.mp m
      exact ⟨c,((good f a).2 _ b).2⟩
    have u := bound U F _ (by
      intro f m
      obtain ⟨e,p,i,q⟩ := all f m
      exact ⟨(e,i),mem_filter.mpr ⟨m,p,q⟩⟩) cap
    apply (not_le_of_gt large)
    simpa [mul_assoc] using u
  obtain ⟨f,m,ok⟩ := clean
  obtain ⟨inj,options⟩ := good f m
  let T := {e : Finset (Fin s) // P e}
  have many (e : T) : Fintype.card (Fin 3) ≤ Fintype.card (W G f e.val) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact (options _ e.property).1
  let pick (e : T) := (Function.Embedding.nonempty_of_card_le (many e)).some
  let a (e : T) (k : Fin 3) := (pick e k).val
  have hit (e : T) (k : Fin 3) (i) (h : i ∈ e.val) : G.Adj (f i) (a e k) :=
    (mem_filter.mp (pick e k).property).2 i h
  have apart (i) (e : T) (k) : f i ≠ a e k := by
    intro eq
    by_cases ie : i ∈ e.val
    · exact (hit e k i ie).ne eq
    exact ok _ e.property i ⟨ie,_,(pick e k).property,.inl eq⟩
  let p : Fin s ⊕ (T × Fin 3) → Fin n := Sum.elim f (fun x => a x.1 x.2)
  refine ⟨⟨⟨p,?_⟩,?_⟩⟩
  · intro x y h
    rw [fromRel_adj] at h
    rcases h.2 with ⟨i,e,k,rfl,rfl,t⟩|⟨i,e,k,rfl,rfl,t⟩
    · exact hit e k i t
    · exact (hit e k i t).symm
  · rintro (i|⟨e,k⟩) (j|⟨b,l⟩) h
    · exact congrArg Sum.inl (inj h)
    · exact False.elim (apart i b l h)
    · exact False.elim (apart j e k h.symm)
    · change a e k = a b l at h
      have sub : e.val ⊆ b.val := by
        intro i hi
        by_contra n
        exact ok _ b.property i ⟨n,_,(pick b l).property,.inr (show G.Adj (f i) (a b l) by rw [←h]; exact hit e k i hi)⟩
      have eq : e = b := Subtype.ext (eq_of_subset_of_card_le sub
        (by rw [triple _ b.property,triple _ e.property]))
      subst b
      have kl := (pick e).injective (Subtype.ext (show (pick e k).val = (pick e l).val from h))
      rw [kl]
