import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib
open Finset
open scoped Classical

private def smallLift (a : Fin 8) : Fin 19 := ⟨a.val, by omega⟩

private def pairPerm (a b : Fin 8) : Equiv.Perm (Fin 8) :=
  let p := Equiv.swap 0 a
  p.trans (Equiv.swap (p 1) b)

private lemma pairPerm_zero (a b : Fin 8) (hab : a ≠ b) : pairPerm a b 0 = a := by
  let p := Equiv.swap 0 a
  have hp0 : p 0 = a := Equiv.swap_apply_left _ _
  have hp1 : p 1 ≠ a := by
    intro h
    have := p.injective (h.trans hp0.symm)
    exact (by decide : (1 : Fin 8) ≠ 0) this
  change Equiv.swap (p 1) b (p 0) = a
  rw [hp0, Equiv.swap_apply_of_ne_of_ne hp1.symm hab]

private lemma pairPerm_one (a b : Fin 8) : pairPerm a b 1 = b := by
  exact Equiv.swap_apply_left _ _

private noncomputable def abstractPlace (p : Equiv.Perm (Fin 8)) (x y : Fin 19)
    (hx : 8 ≤ x.val) (hy : 8 ≤ y.val) (hxy : x ≠ y) : Fin 10 ↪ Fin 19 where
  toFun i := if h : i.val < 8 then smallLift (p ⟨i.val,h⟩) else if i.val = 8 then x else y
  inj' := by
    intro i j h
    by_cases hi : i.val < 8 <;> by_cases hj : j.val < 8
    · simp only [dif_pos hi, dif_pos hj] at h
      have he : p ⟨i.val,hi⟩ = p ⟨j.val,hj⟩ := Fin.ext (congrArg (fun z : Fin 19 => z.val) h)
      have he' : (⟨i.val,hi⟩ : Fin 8) = ⟨j.val,hj⟩ := p.injective he
      exact Fin.ext (congrArg (fun z : Fin 8 => z.val) he')
    · simp only [dif_pos hi, dif_neg hj] at h
      split at h
      · have hv := congrArg Fin.val h
        change (p ⟨i.val,hi⟩).val = x.val at hv
        have := (p ⟨i.val,hi⟩).isLt
        omega
      · have hv := congrArg Fin.val h
        change (p ⟨i.val,hi⟩).val = y.val at hv
        have := (p ⟨i.val,hi⟩).isLt
        omega
    · simp only [dif_neg hi, dif_pos hj] at h
      split at h
      · have hv := congrArg Fin.val h
        change x.val = (p ⟨j.val,hj⟩).val at hv
        have := (p ⟨j.val,hj⟩).isLt
        omega
      · have hv := congrArg Fin.val h
        change y.val = (p ⟨j.val,hj⟩).val at hv
        have := (p ⟨j.val,hj⟩).isLt
        omega
    · simp only [dif_neg hi,dif_neg hj] at h
      split at h <;> split at h
      · apply Fin.ext; omega
      · exact (hxy h).elim
      · exact (hxy h.symm).elim
      · apply Fin.ext; have := i.isLt; have := j.isLt; omega
 
private def patFun (b : Bool) : Fin 10 → Fin 10 :=
 if b then ![2,3,4,9,1,8,0,5,6,7] else ![8,2,3,9,0,1,4,5,6,7]

private noncomputable def patEquiv (b : Bool) : Equiv.Perm (Fin 10) :=
 Equiv.ofBijective (patFun b) (by cases b <;> decide)

private def unordered (i j : Fin 10) (a b : Nat) : Prop :=
  (i.val = a ∧ j.val = b) ∨ (i.val = b ∧ j.val = a)
private instance (i j : Fin 10) (a b : Nat) : Decidable (unordered i j a b) := by
  unfold unordered; infer_instance

private def Allowed (b : Bool) (i j : Fin 10) : Prop :=
 unordered i j 8 0 ∨ unordered i j 9 1 ∨
 (if b then unordered i j 8 9 else unordered i j 8 1 ∨ unordered i j 9 0)
private instance (b : Bool) (i j : Fin 10) : Decidable (Allowed b i j) := by
 unfold Allowed
 cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private lemma host_valid (b : Bool) (i j : Fin 10) (hij : i < j)
 (hmask : (618970019714747783169716278 : Nat).testBit (i.val * 10 + j.val) = false) :
 ¬ Allowed b (patEquiv b i) (patEquiv b j) := by
 have hall : ∀ (i j : Fin 10), i < j →
     (618970019714747783169716278 : Nat).testBit (i.val * 10 + j.val) = false →
     ¬ Allowed b (patFun b i) (patFun b j) := by cases b <;> decide
 exact hall i j hij hmask

private lemma allowed_symm (b : Bool) (i j : Fin 10) : Allowed b i j → Allowed b j i := by
  unfold Allowed unordered
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> tauto

private lemma rawLow (p : Equiv.Perm (Fin 8)) (x y : Fin 19)
 (hx : 8 ≤ x.val) (hy : 8 ≤ y.val) (hxy : x ≠ y) (i : Fin 10) (hi : i.val < 8) :
 abstractPlace p x y hx hy hxy i = smallLift (p ⟨i.val,hi⟩) := by
 change (dite (i.val < 8) _ _) = _
 rw [dif_pos hi]

private lemma rawEight (p : Equiv.Perm (Fin 8)) (x y : Fin 19)
 (hx : 8 ≤ x.val) (hy : 8 ≤ y.val) (hxy : x ≠ y) (i : Fin 10) (hi : i.val = 8) :
 abstractPlace p x y hx hy hxy i = x := by
 have hit : ¬ i.val < 8 := by omega
 change (dite (i.val < 8) _ _) = _
 rw [dif_neg hit, if_pos hi]

private lemma rawNine (p : Equiv.Perm (Fin 8)) (x y : Fin 19)
 (hx : 8 ≤ x.val) (hy : 8 ≤ y.val) (hxy : x ≠ y) (i : Fin 10) (hi : i.val = 9) :
 abstractPlace p x y hx hy hxy i = y := by
 have hit : ¬ i.val < 8 := by omega
 have hie : i.val ≠ 8 := by omega
 change (dite (i.val < 8) _ _) = _
 rw [dif_neg hit, if_neg hie]

private lemma graph_in_pattern (C : SimpleGraph (Fin 19)) (b : Bool)
 (p : Equiv.Perm (Fin 8)) (x y : Fin 19)
 (hx : 8 ≤ x.val) (hy : 8 ≤ y.val) (hxy : x ≠ y)
 (hS : ∀ i j : Fin 19, i.val < 8 → j.val < 8 → ¬ C.Adj i j)
 (hX : ∀ i : Fin 8, C.Adj x (smallLift (p i)) → i.val = 0 ∨ (b = false ∧ i.val = 1))
 (hY : ∀ i : Fin 8, C.Adj y (smallLift (p i)) → i.val = 1 ∨ (b = false ∧ i.val = 0))
 (hedge : C.Adj x y → b = true) :
 ∀ i j, C.Adj (abstractPlace p x y hx hy hxy i) (abstractPlace p x y hx hy hxy j) →
 Allowed b i j := by
 have hs : ∀ (i j : Fin 10), i ≤ j →
     C.Adj (abstractPlace p x y hx hy hxy i) (abstractPlace p x y hx hy hxy j) → Allowed b i j := by
   intro i j hij hadj
   have hval : i.val ≤ j.val := hij
   have hi10 := i.isLt
   have hj10 := j.isLt
   by_cases hj : j.val < 8
   · have hi : i.val < 8 := by omega
     rw [rawLow p x y hx hy hxy i hi, rawLow p x y hx hy hxy j hj] at hadj
     exact (hS _ _ (p ⟨i.val,hi⟩).isLt (p ⟨j.val,hj⟩).isLt hadj).elim
   · by_cases hi : i.val < 8
     · rw [rawLow p x y hx hy hxy i hi] at hadj
       by_cases hje : j.val = 8
       · rw [rawEight p x y hx hy hxy j hje] at hadj
         rcases hX ⟨i.val,hi⟩ hadj.symm with h0 | ⟨hb,h1⟩
         · exact Or.inl (Or.inr ⟨h0,hje⟩)
         · subst b
           exact Or.inr (Or.inr (Or.inl (Or.inr ⟨h1,hje⟩)))
       · have hjn : j.val = 9 := by omega
         rw [rawNine p x y hx hy hxy j hjn] at hadj
         rcases hY ⟨i.val,hi⟩ hadj.symm with h1 | ⟨hb,h0⟩
         · exact Or.inr (Or.inl (Or.inr ⟨h1,hjn⟩))
         · subst b
           exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0,hjn⟩)))
     · by_cases he : i = j
       · subst j
         exact (C.irrefl hadj).elim
       · have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
         have hie : i.val = 8 := by omega
         have hjn : j.val = 9 := by omega
         rw [rawEight p x y hx hy hxy i hie, rawNine p x y hx hy hxy j hjn] at hadj
         have hb := hedge hadj
         subst b
         exact Or.inr (Or.inr (Or.inl ⟨hie,hjn⟩))
 intro i j hadj
 by_cases h : i ≤ j
 · exact hs i j h hadj
 · exact allowed_symm b j i (hs j i (le_of_not_ge h) hadj.symm)

private theorem positional (C : SimpleGraph (Fin 19)) (b : Bool)
 (p : Equiv.Perm (Fin 8)) (x y : Fin 19)
 (hx : 8 ≤ x.val) (hy : 8 ≤ y.val) (hxy : x ≠ y)
 (hS : ∀ i j : Fin 19, i.val < 8 → j.val < 8 → ¬ C.Adj i j)
 (hX : ∀ i : Fin 8, C.Adj x (smallLift (p i)) → i.val = 0 ∨ (b = false ∧ i.val = 1))
 (hY : ∀ i : Fin 8, C.Adj y (smallLift (p i)) → i.val = 1 ∨ (b = false ∧ i.val = 0))
 (hedge : C.Adj x y → b = true) :
 ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
   (618970019714747783169716278 : Nat).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j) := by
 refine ⟨(patEquiv b).toEmbedding.trans (abstractPlace p x y hx hy hxy), ?_⟩
 intro i j hij hmask hadj
 exact host_valid b i j hij hmask (graph_in_pattern C b p x y hx hy hxy hS hX hY hedge _ _ hadj)

private lemma memS (z : Fin 19) : z ∈ Icc (0 : Fin 19) 7 ↔ z.val < 8 := by
 rw [Finset.mem_Icc]
 change (0 ≤ z.val ∧ z.val ≤ 7) ↔ _
 omega

private lemma some_neighbor (C : SimpleGraph (Fin 19)) (x : Fin 19) (hx : 8 ≤ x.val)
 (hn : ∀ I : Finset (Fin 19), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 19)))
 (hs : ∀ i j : Fin 19, i.val < 8 → j.val < 8 → ¬ C.Adj i j) :
 ∃ a : Fin 19, a ∈ Icc (0 : Fin 19) 7 ∧ C.Adj x a := by
 by_contra hnbr
 let S := Icc (0 : Fin 19) 7
 have hxS : x ∉ S := fun h => (by omega : ¬ x.val < 8) ((memS x).mp h)
 have hs8 : S.card = 8 := by decide
 have h9 : (insert x S).card = 9 := by rw [Finset.card_insert_of_notMem hxS, hs8]
 apply hn _ h9
 intro i hi j hj hij
 have hi' : i ∈ insert x S := hi
 have hj' : j ∈ insert x S := hj
 rcases Finset.mem_insert.mp hi' with rfl | his
 · rcases Finset.mem_insert.mp hj' with rfl | hjs
   · exact (hij rfl).elim
   · exact fun h => hnbr ⟨j,hjs,h⟩
 · rcases Finset.mem_insert.mp hj' with rfl | hjs
   · exact fun h => hnbr ⟨i,his,h.symm⟩
   · exact hs i j ((memS i).mp his) ((memS j).mp hjs)

private lemma position_zero (a b : Fin 19) (ha : a.val < 8) (hb : b.val < 8) (hab : a ≠ b)
 (i : Fin 8) (h : smallLift (pairPerm ⟨a.val,ha⟩ ⟨b.val,hb⟩ i) = a) : i.val = 0 := by
 have hne : (⟨a.val,ha⟩ : Fin 8) ≠ ⟨b.val,hb⟩ := by
   intro he
   exact hab (Fin.ext (congrArg (fun z : Fin 8 => z.val) he))
 let p := pairPerm ⟨a.val,ha⟩ ⟨b.val,hb⟩
 have hip : p i = ⟨a.val,ha⟩ := Fin.ext (congrArg (fun z : Fin 19 => z.val) h)
 have h0 := pairPerm_zero ⟨a.val,ha⟩ ⟨b.val,hb⟩ hne
 exact congrArg (fun z : Fin 8 => z.val) (p.injective (hip.trans h0.symm))

private lemma position_one (a b : Fin 19) (ha : a.val < 8) (hb : b.val < 8)
 (i : Fin 8) (h : smallLift (pairPerm ⟨a.val,ha⟩ ⟨b.val,hb⟩ i) = b) : i.val = 1 := by
 let p := pairPerm ⟨a.val,ha⟩ ⟨b.val,hb⟩
 have hip : p i = ⟨b.val,hb⟩ := Fin.ext (congrArg (fun z : Fin 19 => z.val) h)
 have h1 := pairPerm_one ⟨a.val,ha⟩ ⟨b.val,hb⟩
 exact congrArg (fun z : Fin 8 => z.val) (p.injective (hip.trans h1.symm))

private theorem pilot :
  ∀ (C : SimpleGraph (Fin 19)),
    C.CliqueFree 3 →
    (∀ x, C.degree x ≤ 8) →
    (∃ v : Fin 19, C.degree v = 8 ∧ (∀ i : Fin 19, i.val < 8 → C.Adj v i) ∧
      ∃ x : Fin 19, 8 ≤ x.val ∧ x ≠ v ∧
      ∃ y : Fin 19, 8 ≤ y.val ∧ y ≠ v ∧ x ≠ y ∧
        (((C.neighborFinset x) ∩ Finset.Icc 0 7) ∪
          ((C.neighborFinset y) ∩ Finset.Icc 0 7)).card ≤ 2) →
    (∀ I : Finset (Fin 19), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 8 → j.val < 8 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 8 ≤ i.val → i.val < 12 → 8 ≤ j.val → j.val < 12 → ¬ C.Adj i j) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j) := by
 intro C htri _ hmain hno9 hS _
 obtain ⟨v, _, _, x, hx, _, y, hy, _, hxy, hcard⟩ := hmain
 let S := Icc (0 : Fin 19) 7
 let U := (C.neighborFinset x ∩ S) ∪ (C.neighborFinset y ∩ S)
 have hu : U ⊆ S := by
   intro z hz
   rcases Finset.mem_union.mp hz with hl | hr
   · exact (Finset.mem_inter.mp hl).2
   · exact (Finset.mem_inter.mp hr).2
 have hmx : ∀ z, z ∈ S → C.Adj x z → z ∈ U := by
   intro z hzs hzx
   exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(C.mem_neighborFinset x z).mpr hzx,hzs⟩)
 have hmy : ∀ z, z ∈ S → C.Adj y z → z ∈ U := by
   intro z hzs hzy
   exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(C.mem_neighborFinset y z).mpr hzy,hzs⟩)
 by_cases hxyE : C.Adj x y
 · obtain ⟨a, haS, hxa⟩ := some_neighbor C x hx hno9 hS
   obtain ⟨b, hbS, hyb⟩ := some_neighbor C y hy hno9 hS
   have hnotXb : ¬C.Adj x b := fun h => htri {x,y,b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxyE,h,hyb⟩)
   have hnotYa : ¬C.Adj y a := fun h => htri {x,y,a} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxyE,hxa,h⟩)
   have hab : a ≠ b := fun h => hnotXb (h ▸ hxa)
   have hcover : U = {a,b} := by
     apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
     swap
     · rw [Finset.card_eq_two.mpr ⟨a,b,hab,rfl⟩]
       exact hcard
     intro z hz
     simp only [Finset.mem_insert, Finset.mem_singleton] at hz
     rcases hz with rfl | rfl
     · exact hmx z haS hxa
     · exact hmy z hbS hyb
   have ha := (memS a).mp haS
   have hb := (memS b).mp hbS
   let p := pairPerm ⟨a.val,ha⟩ ⟨b.val,hb⟩
   refine positional C true p x y hx hy hxy hS ?_ ?_ (fun _ => rfl)
   · intro i hi
     have hz := hmx _ ((memS _).mpr (p i).isLt) hi
     rw [hcover] at hz
     simp only [Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz with h | h
     · exact Or.inl (position_zero a b ha hb hab i h)
     · exact (hnotXb (h ▸ hi)).elim
   · intro i hi
     have hz := hmy _ ((memS _).mpr (p i).isLt) hi
     rw [hcover] at hz
     simp only [Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz with h | h
     · exact (hnotYa (h ▸ hi)).elim
     · exact Or.inl (position_one a b ha hb i h)
 · have hsize : 2 ≤ S.card := by decide
   obtain ⟨W, hUW, hWS, hW2⟩ := Finset.exists_subsuperset_card_eq hu hcard hsize
   obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hW2
   have ha := (memS a).mp (hWS (by simp))
   have hb := (memS b).mp (hWS (by simp))
   let p := pairPerm ⟨a.val,ha⟩ ⟨b.val,hb⟩
   refine positional C false p x y hx hy hxy hS ?_ ?_ (fun h => (hxyE h).elim)
   · intro i hi
     have hz := hUW (hmx _ ((memS _).mpr (p i).isLt) hi)
     simp only [Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz with h | h
     · exact Or.inl (position_zero a b ha hb hab i h)
     · exact Or.inr ⟨rfl, position_one a b ha hb i h⟩
   · intro i hi
     have hz := hUW (hmy _ ((memS _).mpr (p i).isLt) hi)
     simp only [Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz with h | h
     · exact Or.inr ⟨rfl, position_zero a b ha hb hab i h⟩
     · exact Or.inl (position_one a b ha hb i h)
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := pilot
