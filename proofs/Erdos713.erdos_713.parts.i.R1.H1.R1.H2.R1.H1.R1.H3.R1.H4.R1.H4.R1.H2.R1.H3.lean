import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1

/-! A finite counting proof of separation for three private witnesses per triple. -/

open SimpleGraph Finset Filter
open scoped Classical Topology

namespace E713Triple

/-- Fixing every branch coordinate except i leaves at most b choices for i. -/
private lemma fiber_count {s : ℕ} {V : Type} [Fintype V] (i : Fin s)
    (U : Finset (Fin s → V)) (B : ({j : Fin s // j ≠ i} → V) → Finset V) (b : ℕ)
    (size : ∀ z, (B z).card ≤ b)
    (cover : ∀ f ∈ U, f i ∈ B (fun j => f j.val)) :
    U.card ≤ (Fintype.card V)^(s-1)*b := by
  let φ := Equiv.funSplitAt i V
  let C (z : {j : Fin s // j ≠ i} → V) := (B z).image (fun v => φ.symm (v,z))
  have hs : U ⊆ univ.biUnion C := by
    intro f hf
    refine mem_biUnion.mpr ⟨fun j => f j.val, mem_univ _, mem_image.mpr ⟨f i,cover f hf,?_⟩⟩
    exact φ.symm_apply_apply f
  have bd (z) : (C z).card ≤ b := card_image_le.trans (size z)
  have hn : Fintype.card {j : Fin s // j ≠ i} = s-1 := by simp
  calc U.card ≤ (univ.biUnion C).card := card_le_card hs
       _ ≤ ∑ z, (C z).card := card_biUnion_le
       _ ≤ ∑ _z : {j : Fin s // j ≠ i} → V, b := sum_le_sum (fun z _ => bd z)
       _ = _ := by simp [hn]

/-- An unintended incidence with a witness restricts an extra coordinate to
the common neighborhood itself or to a neighbor of one of its vertices. -/
private lemma one_bad {s : ℕ} {V : Type} [Fintype V] (G : SimpleGraph V)
    (e : Finset (Fin s)) (i : Fin s) (hi : i ∉ e) (L D : ℕ)
    (maxdeg : ∀ v, G.degree v ≤ D) :
    let W := fun (f : Fin s → V) => univ.filter (fun w => ∀ j ∈ e, G.Adj (f j) w)
    (univ.filter (fun f : Fin s → V => (W f).card ≤ L ∧
      (f i ∈ W f ∨ ∃ w ∈ W f, G.Adj w (f i)))).card ≤
      (Fintype.card V)^(s-1)*(L*(D+1)) := by
  intro W
  let T (z : {j : Fin s // j ≠ i} → V) := univ.filter (fun w =>
    ∀ (j : Fin s) (hj : j ∈ e), G.Adj (z ⟨j,fun eq => hi (eq ▸ hj)⟩) w)
  let B (z : {j : Fin s // j ≠ i} → V) := if (T z).card ≤ L
    then T z ∪ (T z).biUnion (fun v => G.neighborFinset v) else ∅
  apply fiber_count i _ B
  · intro z
    dsimp only [B]
    split_ifs with hz
    · calc _ ≤ (T z).card + ((T z).biUnion (fun v => G.neighborFinset v)).card := card_union_le _ _
           _ ≤ (T z).card + ∑ v ∈ T z, (G.neighborFinset v).card :=
             Nat.add_le_add_left card_biUnion_le _
           _ ≤ (T z).card + ∑ _v ∈ T z, D :=
             Nat.add_le_add_left (sum_le_sum (fun v _ => by simpa using maxdeg v)) _
           _ = (T z).card * (D+1) := by simp [Nat.mul_add,add_comm]
           _ ≤ _ := Nat.mul_le_mul_right _ hz
    · simp
  · intro f hf
    obtain ⟨hl,h⟩ := (mem_filter.mp hf).2
    have eq : T (fun j => f j.val) = W f := rfl
    dsimp only [B]
    rw [eq,if_pos hl]
    rcases h with h | ⟨v,hv,adj⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,(G.mem_neighborFinset _ _).mpr adj⟩)

/-- Separate three private witnesses on each triple. The proof applies to
any family of three-element sets, including those which overlap in a pair. -/
lemma private_witnesses {s : ℕ} {V : Type} [Fintype V] (G : SimpleGraph V)
    (P : Finset (Fin s) → Prop) (triple : ∀ e, P e → e.card = 3)
    (D L : ℕ) (maxdeg : ∀ v, G.degree v ≤ D) (U : Finset (Fin s → V)) :
    let W := fun (f : Fin s → V) (e : Finset (Fin s)) =>
      univ.filter (fun w => ∀ i ∈ e, G.Adj (f i) w)
    (∀ f ∈ U, Function.Injective f ∧ ∀ e, P e → 3 ≤ (W f e).card ∧ (W f e).card ≤ L) →
    (2^s*s)*(Fintype.card V)^(s-1)*(L*(D+1)) < U.card →
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // P e} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)) ⊑ G := by
  intro W good many
  let bad (e : Finset (Fin s)) (i : Fin s) := if i ∈ e then ∅ else
    univ.filter (fun f : Fin s → V => (W f e).card ≤ L ∧
      (f i ∈ W f e ∨ ∃ w ∈ W f e, G.Adj w (f i)))
  let E := (univ : Finset (Finset (Fin s))).filter P
  let allBad := E.biUnion (fun e => univ.biUnion (bad e))
  have bound (e i) : (bad e i).card ≤ (Fintype.card V)^(s-1)*(L*(D+1)) := by
    dsimp only [bad]
    split_ifs with hi
    · simp
    · exact one_bad G e i hi L D maxdeg
  have hE : E.card ≤ 2^s := by simpa using (card_le_univ E)
  have total : allBad.card ≤ (2^s*s)*(Fintype.card V)^(s-1)*(L*(D+1)) := by
    calc _ ≤ ∑ e ∈ E, (univ.biUnion (bad e)).card := card_biUnion_le
         _ ≤ ∑ e ∈ E, ∑ i, (bad e i).card := sum_le_sum (fun _ _ => card_biUnion_le)
         _ ≤ ∑ _e ∈ E, ∑ _i : Fin s, (Fintype.card V)^(s-1)*(L*(D+1)) :=
           sum_le_sum (fun e _ => sum_le_sum (fun i _ => bound e i))
         _ = E.card*(s*((Fintype.card V)^(s-1)*(L*(D+1)))) := by simp
         _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_right (s*((Fintype.card V)^(s-1)*(L*(D+1)))) hE
  obtain ⟨f,hf,nobad⟩ : ∃ f ∈ U, f ∉ allBad := by
    by_contra! h
    exact (not_lt_of_ge (card_le_card h)) (total.trans_lt many)
  obtain ⟨inj,counts⟩ := good f hf
  have clean (e : {e : Finset (Fin s) // P e}) (i) (out : i ∉ e.val) (w) (hw : w ∈ W f e.val) :
      f i ≠ w ∧ ¬ G.Adj w (f i) := by
    have no : f ∉ bad e.val i := fun h => nobad (mem_biUnion.mpr
      ⟨e.val,mem_filter.mpr ⟨mem_univ _,e.property⟩,mem_biUnion.mpr ⟨i,mem_univ _,h⟩⟩)
    dsimp only [bad] at no
    rw [if_neg out] at no
    have ban : ¬(f i ∈ W f e.val ∨ ∃ v ∈ W f e.val, G.Adj v (f i)) :=
      fun h => no (mem_filter.mpr ⟨mem_univ _,(counts e.val e.property).2,h⟩)
    exact ⟨fun eq => ban (Or.inl (eq ▸ hw)),fun adj => ban (Or.inr ⟨w,hw,adj⟩)⟩
  have choose (e : {e : Finset (Fin s) // P e}) : Nonempty (Fin 3 ↪ ↥(W f e.val)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using (counts e.val e.property).1
  let g (e : {e : Finset (Fin s) // P e}) := (choose e).some
  have incid (e : {e : Finset (Fin s) // P e}) (k : Fin 3) (i) (hi : i ∈ e.val) :
      G.Adj (f i) (g e k).val := (mem_filter.mp (g e k).property).2 i hi
  have apart (e : {e : Finset (Fin s) // P e}) (k : Fin 3) (i) : f i ≠ (g e k).val := by
    by_cases hi : i ∈ e.val
    · exact (incid e k i hi).ne
    · exact (clean e i hi _ (g e k).property).1
  have sep (e e' : {e : Finset (Fin s) // P e}) (k k' : Fin 3)
      (eq : (g e k).val = (g e' k').val) : e = e' := by
    apply Subtype.ext
    apply eq_of_subset_of_card_le _ (le_of_eq ((triple _ e'.property).trans (triple _ e.property).symm))
    intro i hi
    by_contra out
    have adj := (incid e k i hi).symm
    rw [eq] at adj
    exact (clean e' i out _ (g e' k').property).2 adj
  let map := Sum.elim f (fun (p : {e : Finset (Fin s) // P e} × Fin 3) => (g p.1 p.2).val)
  have one : Function.Injective map := by
    rintro (i|⟨e,k⟩) (j|⟨e',k'⟩) h
    · exact congrArg Sum.inl (inj h)
    · exact (apart e' k' i h).elim
    · exact (apart e k j h.symm).elim
    · obtain rfl := sep e e' k k' h
      exact congrArg (fun l => Sum.inr (e,l)) ((g e).injective (Subtype.ext h))
  refine ⟨⟨⟨map,?_⟩,one⟩⟩
  intro u v adj
  rcases adj.2 with ⟨i,e,k,rfl,rfl,hi⟩ | ⟨i,e,k,rfl,rfl,hi⟩
  · exact incid e k i hi
  · exact (incid e k i hi).symm

end E713Triple

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro s n G P triples D L hd U good many
  apply E713Triple.private_witnesses G P triples D L hd U good
  simpa only [Fintype.card_fin] using many
