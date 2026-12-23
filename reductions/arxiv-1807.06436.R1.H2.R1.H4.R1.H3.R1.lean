import OMAReductions.R_arxiv_1807_06436_R1_H2_R1_H4_R1

namespace OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1_H3_R1

open SimpleGraph OMA.R_arxiv_1807_06436_R1_H2_R1 OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 8 ≤ n → n ≤ 172894232 →
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum
    HasSaving G 2 → HasSaving Gᶜ 2 →
    (n < 20 ∨ ¬ HasSaving G 10 ∨ ¬ HasSaving Gᶜ 10) →
    ∃ s t : ℕ, HasSaving G s ∧ HasSaving Gᶜ t ∧ n ≤ s + t + 2

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 20 ≤ n → n ≤ 384892800000 →
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum
    HasSaving G 10 → HasSaving Gᶜ 10 →
    ∃ s t : ℕ, HasSaving G s ∧ HasSaving Gᶜ t ∧ n ≤ s + t + 2

section CompGeneral
open SimpleGraph OMA.R_arxiv_1807_06436_R1_H2_R1 OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1
open scoped Classical

private lemma comp_support {n s : ℕ} (G : SimpleGraph (Fin n)) :
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    (¬ HasSaving G (s+1)) →
    ∀ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) →
    (∀ p ∈ L, IsElem G p.1 p.2) → s ≤ (L.map Prod.snd).sum →
    ∃ B : Finset (Fin n), B.card ≤ 3*s ∧ (∀ x ∈ B, ∃ p ∈ L, x ∈ p.1) ∧
      ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), (∀ i, f i ∉ B) →
        ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) := by
  intro IsElem HasSaving hmax L hp elems weight
  have he : (L.map Prod.snd).sum ≤ s := by
    by_contra! h
    exact hmax ⟨L, hp, elems, h⟩
  let B := L.toFinset.biUnion Prod.fst
  have hB : B.card ≤ 3 * (L.map Prod.snd).sum := by
    change (L.toFinset.biUnion Prod.fst).card ≤ _
    clear hmax he hp weight B
    induction L with
    | nil => simp
    | cons p l ih =>
      have il := ih (fun q hq => elems q (List.mem_cons_of_mem _ hq))
      have hpc : p.1.card ≤ 3 * p.2 := by
        have h := elems p (by simp)
        rcases h with ⟨hc, hw, _⟩ | ⟨k, f, hf, hw, _⟩
        · omega
        · rw [← hf, Finset.card_map, Finset.card_fin]
          omega
      rw [List.toFinset_cons, Finset.biUnion_insert, List.map_cons, List.sum_cons]
      have hu := Finset.card_union_le p.1 (l.toFinset.biUnion Prod.fst)
      omega
  refine ⟨B, by omega, ?_, ?_⟩
  · intro x hx
    obtain ⟨p,hp',hx'⟩ := Finset.mem_biUnion.mp hx
    exact ⟨p, List.mem_toFinset.mp hp', hx'⟩
  · intro k f hf ha
    let C := Finset.univ.map f
    have hd : ∀ q ∈ L, Disjoint C q.1 := by
      intro q hq
      refine Finset.disjoint_left.mpr ?_
      intro x hx hx'
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact hf i (Finset.mem_biUnion.mpr ⟨q,List.mem_toFinset.mpr hq,hx'⟩)
    apply hmax
    refine ⟨(C,(k+3)/2) :: L, List.pairwise_cons.mpr ⟨hd,hp⟩, ?_, ?_⟩
    · intro p h
      rcases List.mem_cons.mp h with rfl | hh
      · exact Or.inr ⟨k,f,rfl,rfl,ha⟩
      · exact elems p hh
    · simp only [List.map_cons, List.sum_cons]
      omega

private lemma comp_bipartition {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), (∀ i, f i ∈ S) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) :
    ∃ X Y : Finset (Fin n), X ∪ Y = S ∧ Disjoint X Y ∧
      (∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) ∧ (∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨v,hv,hd⟩ := exists_deg_le_one_of_no_cycle G S h hacyc
      obtain ⟨X,Y,hxy,hdis,hx,hy⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
        (fun k f hf => hacyc k f (fun i => (Finset.mem_erase.mp (hf i)).2))
      have xx (a) (ha : a ∈ X) : a ∈ S.erase v := hxy ▸ Finset.mem_union.mpr (Or.inl ha : a ∈ X ∨ a ∈ Y)
      have yy (a) (ha : a ∈ Y) : a ∈ S.erase v := hxy ▸ Finset.mem_union.mpr (Or.inr ha : a ∈ X ∨ a ∈ Y)
      have extend (Z : Finset (Fin n)) (hz : ∀ a ∈ Z, ∀ b ∈ Z, ¬ G.Adj a b)
          (hzv : ∀ a ∈ Z, ¬ G.Adj v a) : ∀ a ∈ insert v Z, ∀ b ∈ insert v Z, ¬ G.Adj a b := by
        intro a ha b hb
        rcases Finset.mem_insert.mp ha with ea | haZ
        · subst a
          rcases Finset.mem_insert.mp hb with eb | hbZ
          · subst b
            exact G.loopless.irrefl _
          · exact hzv _ hbZ
        · rcases Finset.mem_insert.mp hb with eb | hbZ
          · subst b
            exact fun h => hzv _ haZ h.symm
          · exact hz _ haZ _ hbZ
      by_cases hX : ∀ a ∈ X, ¬ G.Adj v a
      · refine ⟨insert v X,Y,?_,?_,extend X hx hX,hy⟩
        · rw [Finset.insert_union,hxy,Finset.insert_erase hv]
        · refine Finset.disjoint_left.mpr ?_
          intro a ha hb
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact (Finset.mem_erase.mp (yy _ hb)).1 rfl
          · exact Finset.disjoint_left.mp hdis ha hb
      · push Not at hX
        obtain ⟨a,ha,ha'⟩ := hX
        have hY : ∀ b ∈ Y, ¬ G.Adj v b := by
          intro b hb hb'
          have heq : a = b := Finset.card_le_one.mp hd a
            (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (xx _ ha)).2,ha'⟩) b
            (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (yy _ hb)).2,hb'⟩)
          exact Finset.disjoint_left.mp hdis ha (heq.symm ▸ hb)
        refine ⟨X,insert v Y,?_,?_,hx,extend Y hy hY⟩
        · rw [Finset.union_insert,hxy,Finset.insert_erase hv]
        · refine Finset.disjoint_left.mpr ?_
          intro a ha hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (Finset.mem_erase.mp (xx _ ha)).1 rfl
          · exact Finset.disjoint_left.mp hdis ha hb
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,∅,by simp⟩

private lemma comp_dense {n D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hpair : ∀ x y : Fin n, x ≠ y →
      (Finset.univ.filter fun z => G.Adj x z ∧ G.Adj y z).card ≤ D)
    (B X Z : Finset (Fin n)) (hx : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b)
    (hz : Z ⊆ X) (hfree : ∀ z ∈ Z, ∀ a ∈ B, ¬ G.Adj a z)
    (hsize : B.card^2 * (D+1) + 3 ≤ Z.card) :
    ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ (B ∪ X).card ∧
      ∀ a ∈ B ∪ X, ∀ b ∈ B ∪ X, G.Adj a b → s(a,b) ∈ F := by
  classical
  let f (z : Fin n) : Fin n := if h : ∃ a ∈ B, G.Adj a z then h.choose else z
  let C (p : Fin n × Fin n) : Finset (Sym2 (Fin n)) :=
    if p.1 = p.2 then ∅ else
      (Finset.univ.filter fun z => G.Adj p.1 z ∧ G.Adj p.2 z).image (fun z => s(p.1,z))
  let P := (B ×ˢ B).image (fun p => s(p.1,p.2))
  let Q := (B ×ˢ B).biUnion C
  let W := (X \ Z).image (fun z => s(f z,z))
  have pbd : P.card ≤ B.card^2 := by
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_product, pow_two]
  have qbd : Q.card ≤ B.card^2 * D := by
    rw [pow_two, ← Finset.card_product]
    apply Finset.card_biUnion_le_card_mul
    intro p _
    unfold C
    split
    · simp
    · rename_i h
      exact le_trans Finset.card_image_le (hpair _ _ h)
  have wbd : W.card + Z.card ≤ X.card := by
    have hh : W.card ≤ (X \ Z).card := Finset.card_image_le
    have he := Finset.card_sdiff_add_card_eq_card hz
    omega
  have pqbd : (P ∪ Q).card ≤ B.card^2 * (D+1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add pbd qbd)
  have cross (a : Fin n) (ha : a ∈ B) (z : Fin n) (hzx : z ∈ X) (h : G.Adj a z) :
      s(a,z) ∈ (P ∪ Q) ∪ W := by
    have he : ∃ u ∈ B, G.Adj u z := ⟨a,ha,h⟩
    have hf : f z ∈ B ∧ G.Adj (f z) z := by
      unfold f
      rw [dif_pos he]
      exact he.choose_spec
    by_cases hfa : a = f z
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨z,Finset.mem_sdiff.mpr ⟨hzx,fun hzz => hfree _ hzz _ ha h⟩,by rw [hfa]⟩))
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
      refine Finset.mem_biUnion.mpr ⟨(a,f z),Finset.mem_product.mpr ⟨ha,hf.1⟩,?_⟩
      unfold C
      rw [if_neg hfa]
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hf.2⟩,rfl⟩
  refine ⟨(P ∪ Q) ∪ W, ?_, ?_⟩
  · have hh := Finset.card_union_le (P ∪ Q) W
    have hi : X.card ≤ (B ∪ X).card := Finset.card_le_card Finset.subset_union_right
    omega
  · intro a ha b hb h
    rcases Finset.mem_union.mp ha with haB | haX <;>
      rcases Finset.mem_union.mp hb with hbB | hbX
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨haB,hbB⟩,rfl⟩))))
    · exact cross _ haB _ hbX h
    · rw [Sym2.eq_swap]
      exact cross _ hbB _ haX h.symm
    · exact (hx a haX b hbX h).elim

private lemma comp_forbid {n t D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hpair : ∀ x y : Fin n, x ≠ y →
      (Finset.univ.filter fun z => G.Adj x z ∧ G.Adj y z).card ≤ D)
    (B X Y Z : Finset (Fin n)) (hx : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b)
    (hy : ∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b)
    (hz : Z ⊆ X) (hfree : ∀ z ∈ Z, ∀ a ∈ B, ¬ G.Adj a z)
    (hsize : B.card^2 * (D+1) + 3 ≤ Z.card)
    (hd : Disjoint (B ∪ X) Y) (he : (B ∪ X).card + Y.card = n)
    (ht : t+5 ≤ n) :
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    HasSaving Gᶜ (t+1) := by
  intro IsElem HasSaving
  obtain ⟨F,hF,hcov⟩ := comp_dense G hpair B X Z hx hz hfree hsize
  have hA : IsElem Gᶜ (B ∪ X) ((B ∪ X).card - 2) := by
    refine Or.inl ⟨by omega,by omega,F,hF,?_⟩
    intro a ha b hb hab hnadj
    apply hcov a ha b hb
    by_contra hn
    exact hnadj ((G.compl_adj a b).mpr ⟨hab,hn⟩)
  by_cases hY : 3 ≤ Y.card
  · have hy' : IsElem Gᶜ Y (Y.card - 2) := by
      refine Or.inl ⟨hY,by omega,∅,by simpa using hY,?_⟩
      intro a ha b hb hab hn
      exact (hn ((G.compl_adj a b).mpr ⟨hab,hy a ha b hb⟩)).elim
    refine ⟨[(B ∪ X,(B ∪ X).card - 2),(Y,Y.card - 2)], ?_, ?_, ?_⟩
    · simpa using hd
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · exact hA
      · exact hy'
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
  · refine ⟨[(B ∪ X,(B ∪ X).card - 2)], by simp, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      exact hA
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega

private lemma comp_empty_bound {n t D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hpair : ∀ x y : Fin n, x ≠ y →
      (Finset.univ.filter fun z => G.Adj x z ∧ G.Adj y z).card ≤ D)
    (B Z : Finset (Fin n))
    (hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), (∀ i, f i ∉ B) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)))
    (hz : Disjoint Z B) (hfree : ∀ z ∈ Z, ∀ a ∈ B, ¬ G.Adj a z)
    (ht : t+5 ≤ n) :
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    (¬ HasSaving Gᶜ (t+1)) → Z.card ≤ 2*(B.card^2 * (D+1) + 3) := by
  intro IsElem HasSaving hmax
  obtain ⟨X,Y,hxy,hdis,hx,hy⟩ := comp_bipartition G (Finset.univ \ B)
    (fun k f hf => hacyc k f (fun i => (Finset.mem_sdiff.mp (hf i)).2))
  have side (U V : Finset (Fin n)) (hu : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b)
      (hv : ∀ a ∈ V, ∀ b ∈ V, ¬ G.Adj a b)
      (huv : U ∪ V = Finset.univ \ B) (hd : Disjoint U V) :
      (Z ∩ U).card ≤ B.card^2 * (D+1) + 3 := by
    by_contra! h
    apply hmax
    have dd : Disjoint (B ∪ U) V := by
      refine Finset.disjoint_left.mpr ?_
      intro a ha hb
      rcases Finset.mem_union.mp ha with haB | haU
      · have ham : a ∈ U ∪ V := Finset.mem_union.mpr (Or.inr hb)
        rw [huv] at ham
        exact (Finset.mem_sdiff.mp ham).2 haB
      · exact Finset.disjoint_left.mp hd haU hb
    have cc : (B ∪ U).card + V.card = n := by
      rw [← Finset.card_union_of_disjoint dd, Finset.union_assoc,huv,
        Finset.union_sdiff_of_subset (Finset.subset_univ B), Finset.card_fin]
    exact comp_forbid G hpair B U V (Z ∩ U) hu hv Finset.inter_subset_right
      (fun z hz' => hfree z (Finset.mem_inter.mp hz').1) h.le dd cc ht
  have xbd := side X Y hx hy hxy hdis
  have ybd := side Y X hy hx ((Finset.union_comm _ _).trans hxy) hdis.symm
  have hsub : Z ⊆ (Z ∩ X) ∪ (Z ∩ Y) := by
    intro z h
    have hz' : z ∈ X ∪ Y := by
      rw [hxy]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp hz h⟩
    rw [← Finset.inter_union_distrib_left]
    exact Finset.mem_inter.mpr ⟨h,hz'⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

private lemma comp_order_general {n s t D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hpair : ∀ x y : Fin n, x ≠ y →
      (Finset.univ.filter fun z => G.Adj x z ∧ G.Adj y z).card ≤ D)
    (hs : 2 ≤ s) (hbad : s+t+3 ≤ n) :
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    (¬ HasSaving G (s+1)) → (¬ HasSaving Gᶜ (t+1)) →
    (∀ v : Fin n, ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, (D < (Finset.univ.filter (G.Adj v)).card → v ∉ p.1) ∧ IsElem G p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum) →
    n ≤ (3*s+1) * (4 * (3*s+1)^2 * (D+1) + 10) := by
  intro IsElem HasSaving hmax ht hred
  let W := 4 * (3*s+1)^2 * (D+1) + 10
  have bound (v : Fin n) (U : Finset (Fin n)) (E : ℕ)
      (hu : ∀ a : Fin n, (D < (Finset.univ.filter (G.Adj v)).card → v ≠ a) → (U.filter (G.Adj a)).card ≤ E) :
      U.card ≤ 2*((3*s)^2 * (D+1) + 3) + 3*s + 3*s*E := by
    obtain ⟨L,hp,ha,hw⟩ := hred v
    obtain ⟨B,hb,hcover,hacyc⟩ := comp_support G hmax L hp (fun p h => (ha p h).2) hw
    have hv : D < (Finset.univ.filter (G.Adj v)).card → v ∉ B := by
      intro hdeg h
      obtain ⟨p,hp',hv'⟩ := hcover _ h
      exact (ha _ hp').1 hdeg hv'
    let R := B.biUnion (fun a => U.filter (G.Adj a))
    have hr : R.card ≤ B.card * E :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun a h => hu a (fun hd e => hv hd (e.symm ▸ h)))
    let Z := U \ (B ∪ R)
    have hz : Disjoint Z B := by
      refine Finset.disjoint_left.mpr ?_
      intro z h h'
      exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union.mpr (Or.inl h'))
    have hf : ∀ z ∈ Z, ∀ a ∈ B, ¬ G.Adj a z := by
      intro z h a ha' hadj
      obtain ⟨hu',hn⟩ := Finset.mem_sdiff.mp h
      exact hn (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨a,ha',Finset.mem_filter.mpr ⟨hu',hadj⟩⟩)))
    have hZ := comp_empty_bound G hpair B Z hacyc hz hf (by omega : t+5 ≤ n) ht
    have hsub : U ⊆ Z ∪ (B ∪ R) := by
      intro u h
      by_cases h' : u ∈ B ∪ R
      · exact Finset.mem_union.mpr (Or.inr h')
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨h,h'⟩))
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le B R
    have h3 := Nat.mul_le_mul_right E hb
    have h4 := Nat.mul_le_mul_right (D+1) (Nat.pow_le_pow_left hb 2)
    omega
  have hnum : 2*((3*s)^2 * (D+1) + 3) + 3*s + 3*s*D ≤ W := by
    unfold W
    nlinarith [Nat.zero_le (s*s*D),Nat.zero_le (s*D),Nat.zero_le (s*s)]
  have deg (v : Fin n) : (Finset.univ.filter (G.Adj v)).card ≤ W := by
    by_cases hdeg : D < (Finset.univ.filter (G.Adj v)).card
    · refine le_trans (bound v _ D ?_) hnum
      intro a h
      rw [Finset.filter_filter]
      exact hpair v a (h hdeg)
    · unfold W
      nlinarith [Nat.zero_le (s*s*D),Nat.zero_le (s*D),Nat.zero_le (s*s)]
  have hU := bound ⟨0,by omega⟩ Finset.univ W (fun a _ => deg a)
  rw [Finset.card_fin] at hU
  change n ≤ (3*s+1) * W
  rw [Nat.add_mul, Nat.one_mul]
  omega

end CompGeneral

section CompLinear
private lemma comp_large_degrees {n s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hp : ∀ x y : Fin n, x ≠ y →
      (Finset.univ.filter fun z => G.Adj x z ∧ G.Adj y z).card ≤ 3*s+1941)
    (hs : 100 ≤ s) (hn : 20000*s < n) :
    (Finset.univ.filter fun a => n < 21 * (Finset.univ.filter (G.Adj a)).card).card ≤ 38 := by
  let N := fun a => Finset.univ.filter (G.Adj a)
  let D := 3*s+1941
  have count (B : Finset (Fin n)) (h : ∀ a ∈ B, n < 21 * (N a).card) :
      2 * B.card * n ≤ 42 * (B.biUnion N).card + 21 * B.card^2 * D := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert a B ha ih =>
      have h1 := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
      have h2 := h a (Finset.mem_insert_self _ _)
      let E := fun b => Finset.univ.filter fun z => G.Adj a z ∧ G.Adj b z
      have hh : N a ∩ B.biUnion N ⊆ B.biUnion E := by
        intro z hz
        obtain ⟨hz1,hz2⟩ := Finset.mem_inter.mp hz
        obtain ⟨b,hb,hb'⟩ := Finset.mem_biUnion.mp hz2
        exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz1).2,(Finset.mem_filter.mp hb').2⟩⟩
      have h3 := (Finset.card_le_card hh).trans (Finset.card_biUnion_le_card_mul B E D
        (fun b hb => hp a b (fun e => ha (e.symm ▸ hb))))
      have h4 := Finset.card_union_add_card_inter (N a) (B.biUnion N)
      rw [Finset.biUnion_insert,Finset.card_insert_of_notMem ha]
      nlinarith [Nat.zero_le D]
  by_contra! h
  obtain ⟨B,hsub,hc⟩ := Finset.exists_subset_card_eq (show
    39 ≤ (Finset.univ.filter fun a => n < 21 * (N a).card).card by exact h)
  have hc' := count B (fun a ha => (Finset.mem_filter.mp (hsub ha)).2)
  have hub := Finset.card_le_univ (B.biUnion N)
  rw [Fintype.card_fin] at hub
  rw [hc] at hc'
  unfold D at hc'
  omega

private lemma comp_independent_reward {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Finset (Fin n)) (hx : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) :
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSavingOn (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, p.1 ⊆ S ∧ IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    HasSavingOn Gᶜ X (X.card-2) := by
  intro IsElem HasSavingOn
  by_cases h : 3 ≤ X.card
  · apply hasSavingOn_single (B:=X) (Finset.Subset.refl _)
    refine Or.inl ⟨h,by omega,∅,by simpa using h,?_⟩
    intro a ha b hb hab hn
    exact (hn ((G.compl_adj a b).mpr ⟨hab,hx a ha b hb⟩)).elim
  · rw [show X.card-2 = 0 by omega]
    exact hasSavingOn_zero Gᶜ X

private lemma comp_batch {n : ℕ} (G : SimpleGraph (Fin n))
    (B X : Finset (Fin n)) (hb : B.card = 10) (hc : X.card = 100)
    (hd : Disjoint B X) (hx : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b)
    (hf : ∀ a ∈ B, ∀ b ∈ X, ¬ G.Adj a b) :
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSavingOn (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, p.1 ⊆ S ∧ IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    HasSavingOn Gᶜ (B ∪ X) 108 := by
  intro IsElem HasSavingOn
  have he : (B ∪ X).card = 110 := by rw [Finset.card_union_of_disjoint hd,hb,hc]
  apply hasSavingOn_single (B:=B ∪ X) (Finset.Subset.refl _)
  let F := (B ×ˢ B).image (fun p => s(p.1,p.2))
  have hF : F.card ≤ 100 := by
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_product,hb]
  refine Or.inl ⟨by omega,by omega,F,by omega,?_⟩
  intro a ha b hb' hne hn
  have e : G.Adj a b := by
    by_contra hn'
    exact hn ((G.compl_adj a b).mpr ⟨hne,hn'⟩)
  rcases Finset.mem_union.mp ha with haB | haX <;>
    rcases Finset.mem_union.mp hb' with hbB | hbX
  · exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨haB,hbB⟩,rfl⟩
  · exact (hf a haB b hbX e).elim
  · exact (hf b hbB a haX e.symm).elim
  · exact (hx a haX b hbX e).elim

private lemma comp_batches {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B X : Finset (Fin n)) (hd : Disjoint B X)
    (hx : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b)
    (hdeg : ∀ a ∈ B, 21 * (Finset.univ.filter (G.Adj a)).card ≤ n)
    (hroom : 10*B.card + 10*(n/21) ≤ X.card) :
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSavingOn (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, p.1 ⊆ S ∧ IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    ∃ r : ℕ, HasSavingOn Gᶜ (B ∪ X) r ∧ 4*B.card + 5*X.card ≤ 5*r + 46 := by
  intro IsElem HasSavingOn
  induction B using Finset.strongInductionOn generalizing X with
  | _ B ih =>
    by_cases h : 10 ≤ B.card
    · obtain ⟨A,ha,hc⟩ := Finset.exists_subset_card_eq h
      let N := fun a => Finset.univ.filter (G.Adj a)
      let E := A.biUnion N
      have he : E.card ≤ 10*(n/21) := by
        rw [← hc]
        exact Finset.card_biUnion_le_card_mul A N _ (fun a h => by
          have hh := hdeg a (ha h)
          unfold N
          omega)
      have hchoose : 100 ≤ (X \ E).card := by
        have h1 := Finset.card_sdiff_add_card_inter X E
        have h2 : (X ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨Y,hy,hcy⟩ := Finset.exists_subset_card_eq hchoose
      have hyx : Y ⊆ X := hy.trans Finset.sdiff_subset
      have hb : (B \ A).card + 10 = B.card := by
        rw [← hc]; exact Finset.card_sdiff_add_card_eq_card ha
      have hxr : (X \ Y).card + 100 = X.card := by
        rw [← hcy]; exact Finset.card_sdiff_add_card_eq_card hyx
      have hss : B \ A ⊂ B := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset,fun e => by rw [e] at hb; omega⟩
      obtain ⟨r,hr,hineq⟩ := ih _ hss (X \ Y) (Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hd)
        (fun a h b h' => hx a (Finset.sdiff_subset h) b (Finset.sdiff_subset h'))
        (fun a h => hdeg a (Finset.sdiff_subset h)) (by omega)
      have hnew := comp_batch G A Y hc hcy (Disjoint.mono ha hyx hd)
        (fun a h b h' => hx a (hyx h) b (hyx h')) (by
          intro a hav b hbv hadj
          exact (Finset.mem_sdiff.mp (hy hbv)).2 (Finset.mem_biUnion.mpr
            ⟨a,hav,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj⟩⟩))
      have hdis : Disjoint (A ∪ Y) ((B \ A) ∪ (X \ Y)) := by
        refine Finset.disjoint_left.mpr ?_
        intro a h1 h2
        rcases Finset.mem_union.mp h1 with hA|hY <;>
          rcases Finset.mem_union.mp h2 with hB|hX
        · exact (Finset.mem_sdiff.mp hB).2 hA
        · exact Finset.disjoint_left.mp hd (ha hA) (Finset.mem_sdiff.mp hX).1
        · exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mp hB).1 (hyx hY)
        · exact (Finset.mem_sdiff.mp hX).2 hY
      have hsub : (A ∪ Y) ∪ ((B \ A) ∪ (X \ Y)) ⊆ B ∪ X :=
        Finset.union_subset (Finset.union_subset_union ha hyx)
          (Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset)
      exact ⟨108+r,hasSavingOn_mono hsub (hasSavingOn_disjUnion hdis hnew hr),by omega⟩
    · exact ⟨X.card-2,hasSavingOn_mono Finset.subset_union_right
        (comp_independent_reward G X hx),by omega⟩

private lemma comp_order_linear {n s t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hp : ∀ x y : Fin n, x ≠ y →
      (Finset.univ.filter fun z => G.Adj x z ∧ G.Adj y z).card ≤ 3*s+1941)
    (hs : 100 ≤ s) (hbad : s+t+3 ≤ n) :
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    HasSaving G s → (¬ HasSaving G (s+1)) → (¬ HasSaving Gᶜ (t+1)) → n ≤ 20000*s := by
  intro IsElem HasSaving h hmax ht
  by_contra! hn
  obtain ⟨L,hpL,ha,hw⟩ := h
  obtain ⟨B,hb,_,hacyc⟩ := comp_support G hmax L hpL ha hw
  obtain ⟨X,Y,hxy,hdis,hx,hy⟩ := comp_bipartition G (Finset.univ \ B)
    (fun k f hf => hacyc k f (fun i => (Finset.mem_sdiff.mp (hf i)).2))
  let H := Finset.univ.filter fun a => n < 21 * (Finset.univ.filter (G.Adj a)).card
  have hh : H.card ≤ 38 := comp_large_degrees G hp hs hn
  let C := B \ H
  have hcb : C ⊆ B := Finset.sdiff_subset
  have cl : B.card ≤ C.card + 38 := by
    have h1 := Finset.card_sdiff_add_card_inter B H
    have h2 : (B ∩ H).card ≤ H.card := Finset.card_le_card Finset.inter_subset_right
    unfold C
    omega
  have cu := (Finset.card_le_card hcb).trans hb
  have hdeg (a) (h : a ∈ C) : 21 * (Finset.univ.filter (G.Adj a)).card ≤ n := by
    by_contra! h'
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
  have finish (U V : Finset (Fin n)) (hu : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b)
      (hv : ∀ a ∈ V, ∀ b ∈ V, ¬ G.Adj a b)
      (huv : U ∪ V = Finset.univ \ B) (hd : Disjoint U V) (hle : V.card ≤ U.card) : False := by
    have count : U.card + V.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint hd,huv,
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B), Finset.card_fin]
    have room : 10*C.card + 10*(n/21) ≤ U.card := by omega
    have dd : Disjoint C (U ∪ V) := by
      rw [huv]
      exact Finset.disjoint_left.mpr fun _ hc h => (Finset.mem_sdiff.mp h).2 (hcb hc)
    rw [Finset.disjoint_union_right] at dd
    obtain ⟨r,hr,hineq⟩ := comp_batches G C U dd.1 hu hdeg room
    have hd' : Disjoint (C ∪ U) V := Finset.disjoint_union_left.mpr ⟨dd.2,hd⟩
    have pack := hasSavingOn_disjUnion hd' hr (comp_independent_reward G V hv)
    have goal := hasSavingOn_univ_iff.mp (hasSavingOn_mono (Finset.subset_univ _) pack)
    obtain ⟨L',hL',ha',hw'⟩ := goal
    exact ht ⟨L',hL',ha',by omega⟩
  rcases le_total Y.card X.card with h|h
  · exact finish X Y hx hy hxy hdis h
  · exact finish Y X hy hx ((Finset.union_comm _ _).trans hxy) hdis.symm h

end CompLinear

section TheoryNeutral
open SimpleGraph Finset
namespace GraphTheory
variable {n : ℕ}

private lemma singleC (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    (h : 1 ≤ S.card) : (∃ C ⊆ S, C.card = 1 ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)) := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  refine ⟨{x}, singleton_subset_iff.mpr hx, card_singleton _, ?_⟩
  simp

private lemma growC {G : SimpleGraph (Fin n)} {x : Fin n} {S A : Finset (Fin n)}
    {r : ℕ} (hx : x ∈ S) (hA : A ⊆ S.erase x)
    (hy : ∀ y ∈ A, G.Adj x y) (h : (∃ C ⊆ A, C.card = r ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y))) : (∃ C ⊆ S, C.card = (r+1) ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)) := by
  obtain ⟨B,hB,he,hc⟩ := h
  have hs := hB.trans hA
  have hn : x ∉ B := fun h => (mem_erase.mp (hs h)).1 rfl
  refine ⟨insert x B, insert_subset hx (hs.trans (erase_subset _ _)),
    by rw [card_insert_of_notMem hn, he], ?_⟩
  intro u hu v hv huv
  rcases mem_insert.mp hu with rfl|hbu
  · rcases mem_insert.mp hv with rfl|hv
    · exact False.elim (huv rfl)
    exact hy _ (hB hv)
  rcases mem_insert.mp hv with rfl|hv
  · exact (hy _ (hB hbu)).symm
  exact hc u hbu v hv huv

private lemma tRam (G : SimpleGraph (Fin n)) (r k : ℕ) (S : Finset (Fin n))
    (h : 3 * Nat.choose (r+k) k ≤ S.card) : (∃ C ⊆ S, C.card = (r+1) ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)) ∨
    (∃ C ⊆ S, C.card = k+3 ∧ ∃ F : Finset (Sym2 (Fin n)), F.card ≤ 3 ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ Gᶜ.Adj x y → s(x,y) ∈ F) := by
  classical
  induction r generalizing S k with
  | zero => exact Or.inl (singleC _ (by simp at h; omega))
  | succ r ih =>
    induction k generalizing S with
    | zero =>
      obtain ⟨C,hC,hc⟩ := exists_subset_card_eq (show 3 ≤ S.card by simpa using h)
      have hdg : C.image Sym2.diag ⊆ C.sym2 := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact diag_mem_sym2_iff.mpr hx
      have hl := card_sdiff_add_card_eq_card hdg
      rw [card_image_of_injective C Sym2.diag_injective, card_sym2, hc] at hl
      have hm : (C.sym2 \ C.image Sym2.diag).card + 3 ≤ 6 := by
        norm_num [Nat.choose] at hl
        omega
      refine Or.inr ⟨C,hC,hc,_,show (C.sym2 \ C.image Sym2.diag).card ≤ 3 by omega,?_⟩
      intro x hx y hy hxy _
      refine mem_sdiff.mpr ⟨mk_mem_sym2_iff.mpr ⟨hx,hy⟩,?_⟩
      intro hx'
      obtain ⟨z,_,hz⟩ := mem_image.mp hx'
      change s(z,z) = s(x,y) at hz
      rcases Sym2.eq_iff.mp hz with ⟨h1,h2⟩|⟨h1,h2⟩ <;> exact hxy (by grind)
    | succ k hk =>
      have hp : 0 < S.card := lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.choose_pos (by omega))) h
      obtain ⟨x,hx⟩ := card_pos.mp hp
      let A := (S.erase x).filter (G.Adj x)
      let B := (S.erase x).filter fun z => ¬ G.Adj x z
      have ha : A ⊆ S.erase x := filter_subset _ _
      have hb : B ⊆ S.erase x := filter_subset _ _
      have ht : A.card + B.card = S.card - 1 :=
        (card_filter_add_card_filter_not _).trans (card_erase_of_mem hx)
      have bound : Nat.choose (r+(k+1)) (k+1) + Nat.choose (r+1+k) k =
          Nat.choose (r+1+(k+1)) (k+1) := by
        rw [show r+1+(k+1) = r+1+k+1 by omega, Nat.choose_succ_succ,
          show r+(k+1) = r+1+k by omega, Nat.add_comm]
      by_cases hA : 3 * Nat.choose (r+(k+1)) (k+1) ≤ A.card
      · rcases ih k.succ A hA with a|⟨C,hC,e,f⟩
        · exact Or.inl (growC hx ha (fun _ hz => (mem_filter.mp hz).2) a)
        · exact Or.inr ⟨C,hC.trans (ha.trans (erase_subset _ _)),e,f⟩
      · rcases hk B (by omega) with ⟨C,hC,e,f⟩|b
        · exact Or.inl ⟨C,hC.trans (hb.trans (erase_subset _ _)),e,f⟩
        · obtain ⟨C,hC,ec,F,hF,h⟩ := b
          have hs := hC.trans hb
          have hnx : x ∉ C := fun h => (mem_erase.mp (hs h)).1 rfl
          have adj (z) (hz : z ∈ C) := (compl_adj G x z).mpr
            ⟨(mem_erase.mp (hs hz)).1.symm,(mem_filter.mp (hC hz)).2⟩
          refine Or.inr ⟨insert x C,insert_subset hx (hs.trans (erase_subset _ _)),
            by rw [card_insert_of_notMem hnx]; omega,F,hF,?_⟩
          intro u hu v hv huv hn
          rcases mem_insert.mp hu with rfl|huC
          · rcases mem_insert.mp hv with rfl|hv
            · exact False.elim (huv rfl)
            exact False.elim (hn (adj v hv))
          rcases mem_insert.mp hv with rfl|hv
          · exact False.elim (hn (adj u huC).symm)
          exact h u huC v hv huv hn

private lemma oneBlock {G : SimpleGraph (Fin n)} {A S : Finset (Fin n)} {w : ℕ}
    (h : ((3 ≤ A.card ∧ w + 2 = A.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ A.card ∧
        ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = A ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) (hs : A ⊆ S) : (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, p.1 ⊆ S ∧ ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧ w ≤ (L.map Prod.snd).sum) :=
  ⟨[(A,w)], by simp, by simpa using And.intro hs h, by simp⟩

private lemma cliqueBlock {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hc : (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)) (h : 3 ≤ S.card) : ((3 ≤ S.card ∧ (S.card-2) + 2 = S.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ S.card ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = S ∧ (S.card-2) = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :=
  Or.inl ⟨h,by omega,∅,by simpa using h,
    fun x hx y hy hxy hn => False.elim (hn (hc x hx y hy hxy))⟩

private lemma merge {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)} {a b : ℕ}
    (hd : Disjoint S T) (hs : (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, p.1 ⊆ S ∧ ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧ a ≤ (L.map Prod.snd).sum)) (ht : (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, p.1 ⊆ T ∧ ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧ b ≤ (L.map Prod.snd).sum)) :
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, p.1 ⊆ (S ∪ T) ∧ ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧ (a+b) ≤ (L.map Prod.snd).sum) := by
  obtain ⟨L,hL,pL,sL⟩ := hs
  obtain ⟨M,hM,pM,sM⟩ := ht
  refine ⟨L++M, List.pairwise_append.mpr ⟨hL,hM,?_⟩, ?_, ?_⟩
  · intro p hp q hq
    exact hd.mono (pL p hp).1 (pM q hq).1
  · intro p hp
    rcases List.mem_append.mp hp with hl|hm
    · exact ⟨(pL p hl).1.trans subset_union_left,(pL p hl).2⟩
    · exact ⟨(pM p hm).1.trans subset_union_right,(pM p hm).2⟩
  · rw [List.map_append, List.sum_append]
    exact Nat.add_le_add sL sM

private lemma nine {G : SimpleGraph (Fin n)} {R B : Finset (Fin n)}
    (hr : R.card = 5) (hb : B.card = 4) (cr : (∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.Adj x y)) (cb : (∀ x ∈ B, ∀ y ∈ B, x ≠ y → Gᶜ.Adj x y))
    (hd : Disjoint R B) (h : ∀ x ∈ R, ∀ y ∈ B, G.Adj x y) : (
    let tPacks := fun (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r : ℕ) =>
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, p.1 ⊆ S ∧ ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧ r ≤ (L.map Prod.snd).sum
    ∃ S : Finset (Fin n), S.card = 9 ∧
    ((tPacks G S 7 ∧ tPacks Gᶜ S 2) ∨ (tPacks G S 2 ∧ tPacks Gᶜ S 7))) := by
  classical
  have he : (R ∪ B).card = 9 := by rw [card_union_of_disjoint hd,hr,hb]
  have hdg : B.image Sym2.diag ⊆ B.sym2 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact diag_mem_sym2_iff.mpr hx
  have hl := card_sdiff_add_card_eq_card hdg
  rw [card_image_of_injective B Sym2.diag_injective, card_sym2, hb] at hl
  have hm : (B.sym2 \ B.image Sym2.diag).card + 3 ≤ (R ∪ B).card := by
    rw [he]
    norm_num [Nat.choose] at hl
    omega
  have hc : ((3 ≤ (R ∪ B).card ∧ 7 + 2 = (R ∪ B).card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ (R ∪ B).card ∧
        ∀ u ∈ (R ∪ B), ∀ v ∈ (R ∪ B), u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = (R ∪ B) ∧ 7 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) := by
    refine Or.inl ⟨by omega,he.symm,_,hm,?_⟩
    intro x hx y hy hxy hn
    have hu : x ∈ B ∧ y ∈ B := by
      rcases mem_union.mp hx with hxR|hxB <;> rcases mem_union.mp hy with hyR|hyB
      · exact False.elim (hn (cr x hxR y hyR hxy))
      · exact False.elim (hn (h x hxR y hyB))
      · exact False.elim (hn (h y hyR x hxB).symm)
      · exact ⟨hxB,hyB⟩
    refine mem_sdiff.mpr ⟨mk_mem_sym2_iff.mpr hu,?_⟩
    intro hx'
    obtain ⟨z,_,hz⟩ := mem_image.mp hx'
    change s(z,z) = s(x,y) at hz
    rcases Sym2.eq_iff.mp hz with ⟨h1,h2⟩|⟨h1,h2⟩ <;> exact hxy (by grind)
  have hc' := cliqueBlock cb (by omega)
  have hb' : B.card-2 = 2 := by omega
  rw [hb'] at hc'
  exact ⟨_,he, Or.inl ⟨oneBlock hc (Subset.refl _),oneBlock hc' subset_union_right⟩⟩


private lemma tangent (m r : ℕ) :
    m.choose 4 + r.choose 3 * r ≥ r.choose 4 + r.choose 3 * m := by
  have pas (k : ℕ) : (k + 1).choose 4 = k.choose 3 + k.choose 4 := Nat.choose_succ_succ k 3
  rcases Nat.le_total r m with hl|hl
  · induction m, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      rw [pas i, Nat.mul_succ]
      have := Nat.choose_le_choose 3 hi
      omega
  · have aux : ∀ j, m ≤ j → j ≤ r →
        m.choose 4 + r.choose 3 * j ≥ j.choose 4 + r.choose 3 * m := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hj hq =>
        intro h
        rw [pas j, Nat.mul_succ]
        have := Nat.choose_le_choose 3 (show j ≤ r by omega)
        have := hq (by omega)
        omega
    exact aux r hl le_rfl

private lemma rich {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {R B : Finset (Fin n)} (hr : R.card = 72) (hb : B.card = 72)
    (cr : (∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.Adj x y)) (cb : (∀ x ∈ B, ∀ y ∈ B, x ≠ y → Gᶜ.Adj x y)) (hd : Disjoint R B)
    (h : 72 * 36 ≤ ∑ x ∈ R, (B.filter (G.Adj x)).card) : (
    let tPacks := fun (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r : ℕ) =>
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, p.1 ⊆ S ∧ ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧ r ≤ (L.map Prod.snd).sum
    ∃ S : Finset (Fin n), S.card = 9 ∧
    ((tPacks G S 7 ∧ tPacks Gᶜ S 2) ∨ (tPacks G S 2 ∧ tPacks Gᶜ S 7))) := by
  classical
  let N := fun x => B.filter (G.Adj x)
  let W := B.powersetCard 4
  let friends := fun D : Finset (Fin n) => R.filter fun x => D ⊆ N x
  have E : (∑ x ∈ R, (N x).card.choose 4) = ∑ D ∈ W, (friends D).card := by
    simp only [friends,card_filter (fun x => _ ⊆ N x)]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    have eq : W.filter (fun D => D ⊆ N x) = (N x).powersetCard 4 := by
      ext D
      simp only [W,mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (filter_subset _ _),h.2⟩,h.1⟩⟩
    rw [← card_filter,eq,card_powersetCard]
  have low := sum_le_sum (s:=R) (fun x _ => tangent (N x).card 36)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum, sum_const,sum_const,smul_eq_mul,smul_eq_mul,hr,E] at low
  by_cases hh : ∃ D ∈ W, 5 ≤ (friends D).card
  · obtain ⟨D,hD,he⟩ := hh
    obtain ⟨A,hA,eA⟩ := exists_subset_card_eq he
    obtain ⟨hB,eB⟩ := mem_powersetCard.mp hD
    have ha := hA.trans (filter_subset _ _)
    exact nine eA eB (fun x hx y hy => cr x (ha hx) y (ha hy))
      (fun x hx y hy => cb x (hB hx) y (hB hy)) (hd.mono ha hB)
      (fun _ hx _ hy => (mem_filter.mp ((mem_filter.mp (hA hx)).2 hy)).2)
  · push Not at hh
    have high := sum_le_sum (s:=W) (fun D hD => Nat.le_of_lt_succ (hh D hD))
    have wc : W.card = Nat.choose 72 4 := by rw [show W = B.powersetCard 4 from rfl,card_powersetCard,hb]
    rw [sum_const,smul_eq_mul,wc] at high
    change 72 * 36 ≤ ∑ x ∈ R, (N x).card at h
    norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial] at low high
    omega

private lemma oppose {G : SimpleGraph (Fin n)} (hr : (∃ C ⊆ univ, C.card = 73 ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)))
    (hb : (∃ C ⊆ univ, C.card = 73 ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → Gᶜ.Adj x y))) : (
    let tPacks := fun (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r : ℕ) =>
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, p.1 ⊆ S ∧ ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧ r ≤ (L.map Prod.snd).sum
    ∃ S : Finset (Fin n), S.card = 9 ∧
    ((tPacks G S 7 ∧ tPacks Gᶜ S 2) ∨ (tPacks G S 2 ∧ tPacks Gᶜ S 7))) := by
  classical
  obtain ⟨R,_,er,cr⟩ := hr
  obtain ⟨B,_,eb,cb⟩ := hb
  have hl : (R ∩ B).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨h1,h2⟩ := mem_inter.mp hx
    obtain ⟨h3,h4⟩ := mem_inter.mp hy
    by_contra hn
    exact (compl_adj G x y |>.mp (cb x h2 y h4 hn)).2 (cr x h1 y h3 hn)
  obtain ⟨A,hA,eA⟩ := exists_subset_card_eq (show 72 ≤ R.card by omega)
  obtain ⟨D,hD,eD⟩ := exists_subset_card_eq (show 72 ≤ (B \ R).card by rw [card_sdiff]; omega)
  have hd : Disjoint A D := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hD hy)).2 (hA hx)
  have ca : (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) := fun x hx y hy => cr x (hA hx) y (hA hy)
  have cd : (∀ x ∈ D, ∀ y ∈ D, x ≠ y → Gᶜ.Adj x y) := fun x hx y hy => cb x (mem_sdiff.mp (hD hx)).1 y (mem_sdiff.mp (hD hy)).1
  by_cases h : 72 * 36 ≤ ∑ x ∈ A, (D.filter (G.Adj x)).card
  · exact rich eA eD ca cd hd h
  have hsum : (∑ x ∈ A, (D.filter (G.Adj x)).card) +
      (∑ y ∈ D, (A.filter (Gᶜ.Adj y)).card) = 72*72 := by
    simp only [card_filter]
    rw [sum_comm (s:=D), ← sum_add_distrib]
    refine (sum_const_nat (m:=72) ?_).trans (by rw [eA])
    intro x hx
    rw [← sum_add_distrib]
    refine (sum_const_nat (m:=1) ?_).trans (by rw [eD,mul_one])
    intro y hy
    have he : x ≠ y := fun e => disjoint_left.mp hd (e ▸ hx) hy
    by_cases hxy : G.Adj x y
    · rw [if_pos hxy, if_neg (fun h => (compl_adj G y x |>.mp h).2 hxy.symm)]
    · rw [if_neg hxy, if_pos ((compl_adj G y x).mpr ⟨he.symm,fun h => hxy h.symm⟩)]
  have ca' : (∀ x ∈ A, ∀ y ∈ A, x ≠ y → (Gᶜ)ᶜ.Adj x y) := by rwa [compl_compl]
  obtain ⟨S,he,hS⟩ := rich eD eA cd ca' hd.symm (by omega)
  rw [compl_compl] at hS
  exact ⟨S,he,hS.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩

private lemma smallCliquePack {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hc : (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)) : ∃ w, (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, p.1 ⊆ S ∧ ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧ w ≤ (L.map Prod.snd).sum) ∧ S.card ≤ w+2 := by
  by_cases h : 3 ≤ S.card
  · exact ⟨_,oneBlock (cliqueBlock hc h) (Subset.refl _),by omega⟩
  exact ⟨0,⟨[], by simp⟩,by omega⟩

private lemma greedy {G : SimpleGraph (Fin n)} (hn : ¬ (∃ C ⊆ univ, C.card = 73 ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)))
    (S : Finset (Fin n)) :
    ∃ w, (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, p.1 ⊆ S ∧ ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ Gᶜ.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), Gᶜ.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧ w ≤ (L.map Prod.snd).sum) ∧ 5*S.card ≤ 7*w + 15*(Nat.choose 76 4) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : 3 * Nat.choose 76 4 ≤ S.card
    · rcases tRam G 72 4 S h with ⟨C,_,ec,hc⟩|⟨C,hC,ec,F,hF,hc⟩
      · exact False.elim (hn ⟨C,subset_univ _,ec,hc⟩)
      change C.card = 7 at ec
      have hh := card_sdiff_add_card_eq_card hC
      obtain ⟨w,hw,ew⟩ := ih (S \ C)
        ⟨sdiff_subset, fun hsub => by
          have := card_le_card hsub
          omega⟩
      have hp : ((3 ≤ C.card ∧ 5 + 2 = C.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ C.card ∧
        ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ Gᶜ.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = C ∧ 5 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), Gᶜ.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) := Or.inl ⟨by omega,ec.symm,F,by omega,hc⟩
      have hr := merge (show Disjoint (S \ C) C from disjoint_sdiff_self_left) hw
        (oneBlock hp (Subset.refl _))
      rw [sdiff_union_of_subset hC] at hr
      exact ⟨_,hr,by omega⟩
    exact ⟨0,⟨[],by simp⟩,by omega⟩

private lemma forceClique {s t : ℕ} (G : SimpleGraph (Fin n))
    (hbad : s+t+3 ≤ n) (hs : 15 * (Nat.choose 76 4) + 15 ≤ s)
    (ha : (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, p.1 ⊆ univ ∧ ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧ s ≤ (L.map Prod.snd).sum)) (hb : ¬ (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, p.1 ⊆ univ ∧ ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧ (s+1) ≤ (L.map Prod.snd).sum))
    (ht : ¬ (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, p.1 ⊆ univ ∧ ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ Gᶜ.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), Gᶜ.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧ (t+1) ≤ (L.map Prod.snd).sum)) : (∃ C ⊆ univ, C.card = 73 ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)) := by
  classical
  by_contra hn
  obtain ⟨L,hL,pL,sL⟩ := ha
  have H := comp_support (s:=s) G
  dsimp only at H
  have hn' : ¬ ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧ s+1 ≤ (L.map Prod.snd).sum := by
    rintro ⟨M,hM,pM,eM⟩
    exact hb ⟨M,hM,fun p hp => ⟨subset_univ _,pM p hp⟩,eM⟩
  obtain ⟨B,hB,_,hF⟩ := H hn' L hL (fun p hp => (pL p hp).2) sL
  obtain ⟨X,Y,he,hd,hX,hY⟩ := comp_bipartition G (univ \ B)
    (fun k f hf => hF k f fun i => (mem_sdiff.mp (hf i)).2)
  obtain ⟨u,hu,eu⟩ := smallCliquePack (G:=Gᶜ) (S:=X)
    (fun x hx y hy hxy => (compl_adj G x y).mpr ⟨hxy,hX x hx y hy⟩)
  obtain ⟨v,hv,ev⟩ := smallCliquePack (G:=Gᶜ) (S:=Y)
    (fun x hx y hy hxy => (compl_adj G x y).mpr ⟨hxy,hY x hx y hy⟩)
  have hc := merge hd hu hv
  have ex := card_union_of_disjoint hd
  rw [he] at hc ex
  obtain ⟨w,hw,ew⟩ := greedy hn B
  have hm := merge disjoint_sdiff_self_left hc hw
  rw [sdiff_union_of_subset (subset_univ B)] at hm
  have en := card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ, Fintype.card_fin] at en
  obtain ⟨M,hM,pM,eM⟩ := hm
  exact ht ⟨M,hM,pM,by omega⟩

end GraphTheory

private lemma theory_neutral {n s t : ℕ} (G : SimpleGraph (Fin n))
    (hbad : s+t+3 ≤ n) (hs : 15 * (Nat.choose 76 4) + 15 ≤ s) (ht : 15 * (Nat.choose 76 4) + 15 ≤ t) :
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    let HasSavingOn (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, p.1 ⊆ S ∧ IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    HasSaving G s → ¬ HasSaving G (s+1) → HasSaving Gᶜ t → ¬ HasSaving Gᶜ (t+1) →
    ∃ S : Finset (Fin n), S.card = 9 ∧
      ((HasSavingOn G S 7 ∧ HasSavingOn Gᶜ S 2) ∨ (HasSavingOn G S 2 ∧ HasSavingOn Gᶜ S 7)) := by
  intro IsElem HasSaving HasSavingOn hG hsG hH htH
  have eq (K : SimpleGraph (Fin n)) (w : ℕ) :
      HasSaving K w ↔ (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, p.1 ⊆ univ ∧ ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧ w ≤ (L.map Prod.snd).sum) := by
    constructor
    · rintro ⟨L,hL,pL,eL⟩
      exact ⟨L,hL,fun p hp => ⟨subset_univ _,pL p hp⟩,eL⟩
    · rintro ⟨L,hL,pL,eL⟩
      exact ⟨L,hL,fun p hp => (pL p hp).2,eL⟩
  have h1 := (eq _ _).mp hG
  have h2 := mt (eq _ _).mpr hsG
  have h3 := (eq _ _).mp hH
  have h4 := mt (eq _ _).mpr htH
  have hr := GraphTheory.forceClique G hbad hs h1 h2 h4
  have hb := GraphTheory.forceClique Gᶜ (s:=t) (t:=s) (by omega) ht h3 h4 (by rwa [compl_compl])
  exact GraphTheory.oppose hr hb

end TheoryNeutral

section TheoryFreshHit
open SimpleGraph

private lemma comp_fresh {n s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x y : Fin n} (hxy : x ≠ y)
    (hbig : 3*s+1 < (Finset.univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) :
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    let HasSavingOn (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, p.1 ⊆ S ∧ IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    (¬ HasSaving G (s+1)) → ¬ HasSavingOn G ((Finset.univ.erase x).erase y) (s-1) := by
  classical
  intro IsElem HasSaving HasSavingOn hmax
  rintro ⟨L,hp,elems,weight⟩
  have he : (L.map Prod.snd).sum ≤ s := by
    by_contra! h
    exact hmax ⟨L, hp, fun p hq => (elems p hq).2, h⟩
  let B := L.toFinset.biUnion Prod.fst
  have hB : B.card ≤ 3 * (L.map Prod.snd).sum := by
    change (L.toFinset.biUnion Prod.fst).card ≤ _
    clear hmax he hp weight B
    induction L with
    | nil => simp
    | cons p l ih =>
      have il := ih (fun q hq => elems q (List.mem_cons_of_mem _ hq))
      have hpc : p.1.card ≤ 3 * p.2 := by
        have h := (elems p (by simp)).2
        rcases h with ⟨hc, hw, _⟩ | ⟨k, f, hf, hw, _⟩
        · omega
        · rw [← hf, Finset.card_map, Finset.card_fin]
          omega
      rw [List.toFinset_cons, Finset.biUnion_insert, List.map_cons, List.sum_cons]
      have hu := Finset.card_union_le p.1 (l.toFinset.biUnion Prod.fst)
      omega
  let W := Finset.univ.filter fun z => G.Adj x z ∧ G.Adj y z
  change 3*s+1 < W.card at hbig
  have hd : 1 < (W \ B).card := by
    have hh : W.card ≤ (W \ B).card + B.card := Finset.card_le_card_sdiff_add_card
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hd
  obtain ⟨hwa,hna⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hwb,hnb⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨hxa,hya⟩ := (Finset.mem_filter.mp hwa).2
  obtain ⟨hxb,hyb⟩ := (Finset.mem_filter.mp hwb).2
  let f : Fin 4 ↪ Fin n := ⟨![x,a,y,b],by
    intro i j
    have e1 := hxa.ne
    have e2 := hya.ne
    have e3 := hxb.ne
    have e4 := hyb.ne
    fin_cases i <;> fin_cases j <;> simp <;> grind⟩
  let C := Finset.univ.map f
  have hc : IsElem G C 2 := by
    refine Or.inr ⟨1,f,rfl,rfl,?_⟩
    intro i
    fin_cases i
    · exact hxa
    · exact hya.symm
    · exact hyb
    · exact hxb.symm
  have hdis : ∀ q ∈ L, Disjoint C q.1 := by
    intro q hq
    refine Finset.disjoint_left.mpr ?_
    intro z hz hqz
    have hx := Finset.mem_erase.mp ((elems q hq).1 hqz)
    have hzy := hx.1
    have hzx := (Finset.mem_erase.mp hx.2).1
    have hzB : z ∈ B := Finset.mem_biUnion.mpr ⟨q,List.mem_toFinset.mpr hq,hqz⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    fin_cases i
    · exact hzx rfl
    · exact hna hzB
    · exact hzy rfl
    · exact hnb hzB
  apply hmax
  refine ⟨(C,2)::L,List.pairwise_cons.mpr ⟨hdis,hp⟩,?_,?_⟩
  · intro p h
    rcases List.mem_cons.mp h with rfl|h'
    · exact hc
    exact (elems p h').2
  simp only [List.map_cons,List.sum_cons]
  omega

private lemma theory_hit {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (hne : S.Nonempty) :
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSavingOn (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, p.1 ⊆ S ∧ IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    (¬ HasSavingOn G S 2) → ∃ z ∈ S, ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), (∀ i, f i ∈ S.erase z) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) := by
  classical
  intro IsElem HasSavingOn hno
  let H : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ x ∈ S ∧ y ∈ S
      symm := ⟨fun x y he => ⟨he.1.symm,he.2.2,he.2.1⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hn : ¬ ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem H p.1 p.2) ∧ 2 ≤ (L.map Prod.snd).sum := by
    rintro ⟨L,hl,hp,hw⟩
    refine hno ⟨L,hl,?_,hw⟩
    intro p h
    have e := hp p h
    rcases e with ⟨hc,he,F,hF,hcvr⟩|⟨k,f,hf,he,ha⟩
    · refine ⟨?_, Or.inl ⟨hc,he,F,hF,?_⟩⟩
      · intro x hx
        by_contra hn
        have sub : (p.1.erase x).image (fun y => s(x,y)) ⊆ F := by
          intro z hz
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hne',hy'⟩ := Finset.mem_erase.mp hy
          exact hcvr x hx y hy' hne'.symm (fun h => hn h.2.1)
        have le := Finset.card_le_card sub
        have hi : Function.Injective (fun y : Fin n => s(x,y)) := by
          intro y z h
          rcases Sym2.eq_iff.mp h with h|h <;> grind
        rw [Finset.card_image_of_injective _ hi,Finset.card_erase_of_mem hx] at le
        omega
      · intro x hx y hy hxy hn
        exact hcvr x hx y hy hxy (fun h => hn h.1)
    · refine ⟨?_, Or.inr ⟨k,f,hf,he,fun i => (ha i).1⟩⟩
      rw [← hf]
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact (ha i).2.1
  have hit : ∃ z ∈ S, ∀ (k : ℕ) (f : Fin (k+3) ↪ Fin n), (∀ i, f i ∈ S.erase z) →
      ¬ (∀ i : Fin (k + 3), H.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) := by
    by_cases tri : ∃ a b c, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a
    · obtain ⟨a,b,c,hab,hbc,hca⟩ := tri
      obtain ⟨z,_,_,hz,_,_,hh⟩ := exists_hit_vert_of_tri H hn hab hbc hca
      exact ⟨z,hz.2.1,fun k f hf => hh k f fun i =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hf i)).1,Finset.mem_univ _⟩⟩
    · obtain ⟨z,hz⟩ := hne
      refine ⟨z,hz,?_⟩
      intro k f _ ha
      cases k with
      | zero => exact tri ⟨f 0,f 1,f 2,ha 0,ha 1,ha 2⟩
      | succ k => exact no_c4_of_not_saving_two H hn _ (by omega) f ha
  obtain ⟨z,hz,hH⟩ := hit
  refine ⟨z,hz,?_⟩
  intro k f hf ha
  have hs (i) := (Finset.mem_erase.mp (hf i)).2
  exact hH k f hf (fun i => ⟨ha i,hs i,hs _⟩)

end TheoryFreshHit

section TheoryDistant
open SimpleGraph

private lemma comp_distant {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S M : Finset (Fin n)) (hm : M ⊆ S) (hc : 1940 ≤ M.card)
    (hd : ∀ a ∈ S, (S.filter (G.Adj a)).card ≤ 5) :
    ∃ T : Finset (Fin n), T ⊆ M ∧ 8 ≤ T.card ∧
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ u ∈ S, ∀ v ∈ S,
        (a = u ∨ G.Adj a u) → (u = v ∨ G.Adj u v) → (v = b ∨ G.Adj v b) → False := by
  classical
  let N := fun a => insert a (S.filter (G.Adj a))
  have sub (A : Finset (Fin n)) (h : A ⊆ S) : A.biUnion N ⊆ S := by
    intro x hx
    obtain ⟨a,ha,hh⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_insert.mp hh with rfl|hy
    · exact h ha
    exact (Finset.mem_filter.mp hy).1
  have bound (A : Finset (Fin n)) (h : A ⊆ S) : (A.biUnion N).card ≤ A.card * 6 := by
    apply Finset.card_biUnion_le_card_mul A N 6
    intro a ha
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hd a (h ha)))
  have step {x y : Fin n} {A : Finset (Fin n)} (hx : x ∈ A) (hy : y ∈ S)
      (h : x = y ∨ G.Adj x y) : y ∈ A.biUnion N :=
    Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_insert.mpr
      (h.elim (fun e => Or.inl e.symm) fun e => Or.inr (Finset.mem_filter.mpr ⟨hy,e⟩))⟩
  let far := fun a b => ∀ u ∈ S, ∀ v ∈ S, (a = u ∨ G.Adj a u) →
      (u = v ∨ G.Adj u v) → (v = b ∨ G.Adj v b) → False
  have build (k : ℕ) (hk : k ≤ 8) :
      ∃ T : Finset (Fin n), T ⊆ M ∧ T.card = k ∧
        ∀ a ∈ T, ∀ b ∈ T, a ≠ b → far a b := by
    induction k with
    | zero => exact ⟨∅,Finset.empty_subset _,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨T,ht,et,hs⟩ := ih (by omega)
      have h0 := ht.trans hm
      have h1 := sub T h0
      have h2 := sub _ h1
      have c0 := bound T h0
      have c1 := bound _ h1
      have c2 := bound _ h2
      have lt : (((T.biUnion N).biUnion N).biUnion N).card < M.card := by omega
      obtain ⟨y,hy,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
      have hf (x : Fin n) (hx : x ∈ T) : far x y :=
        fun _ hu _ hv hxu huv hvy => hn (step (step (step hx hu hxu) hv huv) (hm hy) hvy)
      have hny : y ∉ T := fun h =>
        hf y h y (hm hy) y (hm hy) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      refine ⟨insert y T,Finset.insert_subset hy ht,by rw [Finset.card_insert_of_notMem hny,et],?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl|ha'
      · rcases Finset.mem_insert.mp hb with rfl|hb'
        · exact False.elim (hab rfl)
        intro u hu v hv h1' h2' h3'
        exact hf b hb' v hv u hu (h3'.imp Eq.symm SimpleGraph.Adj.symm)
          (h2'.imp Eq.symm SimpleGraph.Adj.symm) (h1'.imp Eq.symm SimpleGraph.Adj.symm)
      rcases Finset.mem_insert.mp hb with rfl|hb'
      · exact hf a ha'
      exact hs a ha' b hb' hab
  obtain ⟨T,hT,eT,h⟩ := build 8 le_rfl
  exact ⟨T,hT,eT.ge,h⟩

end TheoryDistant

section CompSmall
private lemma comp_star {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S T : Finset (Fin n)) {x : Fin n} (hx : x ∉ S)
    (ht : T ⊆ S) (ha : ∀ a ∈ T, G.Adj x a)
    (hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), (∀ i, f i ∈ S) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)))
    (he : S.card < ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2).card + T.card) :
    ∃ (k : ℕ) (f : Fin (k+3) ↪ Fin n), f 0 = x ∧ f 1 ∈ T ∧ f (Fin.last (k+2)) ∈ T ∧
      (∀ i : Fin (k+3), i ≠ 0 → f i ∈ S) ∧
      ∀ i : Fin (k+3), G.Adj (f i) (f ⟨(i.1+1) % (k+3), Nat.mod_lt _ (by omega)⟩) := by
  classical
  let H : SimpleGraph (Fin n) :=
    { Adj := fun a b => G.Adj a b ∧ (a = x → b ∈ T) ∧ (b = x → a ∈ T)
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
      loopless := ⟨fun a h => h.1.ne rfl⟩ }
  let U := insert x S
  have huv : x ∈ U := Finset.mem_insert_self _ _
  have sub : T ⊆ U.filter (H.Adj x) := by
    intro a hat
    have e := ha a hat
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (ht hat),e,fun _ => hat,
      fun h => (e.ne h.symm).elim⟩
  have sube : ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2) ⊆
      ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ H.Adj p.1 p.2) := by
    intro p hp
    obtain ⟨hm,hlt,hg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hm
    exact Finset.mem_filter.mpr ⟨hm,hlt,hg,fun h => (hx (h ▸ hu)).elim,
      fun h => (hx (h ▸ hv)).elim⟩
  have hex : ∃ (k : ℕ) (f : Fin (k+3) ↪ Fin n), (∀ i, f i ∈ U) ∧
      (∀ i : Fin (k+3), H.Adj (f i) (f ⟨(i.1+1) % (k+3), Nat.mod_lt _ (by omega)⟩)) := by
    by_contra! h
    have ac : ∀ (k : ℕ) (f : Fin (k+3) ↪ Fin n), (∀ i, f i ∈ U) →
        ¬ (∀ i : Fin (k+3), H.Adj (f i) (f ⟨(i.1+1) % (k+3), Nat.mod_lt _ (by omega)⟩)) := by
      intro k f hf hh
      obtain ⟨i,hi⟩ := h k f hf
      exact hi (hh i)
    have hc := edges_le_pred_of_no_cycle H U ⟨x,huv⟩ ac
    have heq : U.erase x = S := Finset.erase_insert hx
    have hcard : U.card = S.card+1 := Finset.card_insert_of_notMem hx
    rw [edge_erase_eq H U huv,heq,hcard] at hc
    have h1 := Finset.card_le_card sub
    have h2 := Finset.card_le_card sube
    omega
  obtain ⟨k,f,hf,hadj⟩ := hex
  have hxhit : ∃ i, f i = x := by
    by_contra! hn
    exact hacyc k f (fun i => (Finset.mem_insert.mp (hf i)).resolve_left (hn i))
      (fun i => (hadj i).1)
  obtain ⟨i,hi⟩ := hxhit
  obtain ⟨g,_,hg,hgadj⟩ := rotate_cycle_emb (by omega) H f i.val hadj
  have hg0 : g 0 = x := by
    rw [hg]
    simpa [Nat.mod_eq_of_lt i.isLt] using hi
  have hf1 := (hgadj 0).2.1 hg0
  have hfL := (hgadj (Fin.last (k+2))).2.2
  have eL : (⟨((Fin.last (k+2)).val+1) % (k+3), Nat.mod_lt _ (by omega)⟩ : Fin (k+3)) = 0 := by
    apply Fin.ext
    simp [Nat.add_assoc]
  have e1 : (⟨((0 : Fin (k+3)).val+1) % (k+3), Nat.mod_lt _ (by omega)⟩ : Fin (k+3)) = 1 := by
    apply Fin.ext
    simp
  rw [e1] at hf1
  rw [eL] at hfL
  refine ⟨k,g,hg0,hf1,hfL hg0,?_,fun j => (hgadj j).1⟩
  intro j hj
  have hu : g j ∈ U := by rw [hg]; apply hf
  exact (Finset.mem_insert.mp hu).resolve_left (fun h => hj (g.injective (h.trans hg0.symm)))

private lemma comp_insert_two {n k : ℕ} (G : SimpleGraph (Fin n)) (f : Fin (k+3) ↪ Fin n)
    (hadj : ∀ i : Fin (k+3), G.Adj (f i) (f ⟨(i.1+1) % (k+3), Nat.mod_lt _ (by omega)⟩))
    {y w : Fin n} (hy : ∀ i, f i ≠ y) (hw : ∀ i, f i ≠ w)
    (h1 : G.Adj (f (Fin.last (k+2))) y) (h2 : G.Adj y w) (h3 : G.Adj w (f 0)) :
    ∃ g : Fin (k+2+3) ↪ Fin n, ∀ i : Fin (k+2+3),
      G.Adj (g i) (g ⟨(i.1+1) % (k+2+3), Nat.mod_lt _ (by omega)⟩) := by
  let r (i : Fin (k+2+3)) := if hi : i.val < k+3 then f ⟨i.val,hi⟩ else
    if i.val = k+3 then y else w
  have inj : Function.Injective r := by
    intro i j h
    unfold r at h
    split at h <;> split at h
    · have he := congrArg Fin.val (f.injective h)
      exact Fin.ext he
    · split at h
      · exact (hy _ h).elim
      · exact (hw _ h).elim
    · split at h
      · exact (hy _ h.symm).elim
      · split at h
        · exact Fin.ext (by omega)
        · exact (h2.ne h).elim
    · split at h
      · exact (hw _ h.symm).elim
      · split at h
        · exact (h2.ne h.symm).elim
        · exact Fin.ext (by omega)
  refine ⟨⟨r,inj⟩,?_⟩
  intro i
  let j : Fin (k+2+3) := ⟨(i.val+1) % (k+2+3),Nat.mod_lt _ (by omega)⟩
  change G.Adj (r i) (r j)
  by_cases hi : i.val < k+3
  · have hj : j.val = i.val+1 := Nat.mod_eq_of_lt (by omega)
    unfold r
    rw [dif_pos hi]
    by_cases hlt : i.val+1 < k+3
    · rw [dif_pos (by omega : j.val < k+3)]
      have ha := hadj ⟨i.val,hi⟩
      have ha' : G.Adj (f ⟨i.val,hi⟩) (f ⟨j.val, by omega⟩) :=
        (show (⟨(i.val+1) % (k+3),Nat.mod_lt _ (by omega)⟩ : Fin (k+3)) =
          ⟨j.val,by omega⟩ from Fin.ext ((Nat.mod_eq_of_lt hlt).trans hj.symm)) ▸ ha
      exact ha'
    · rw [dif_neg (by omega : ¬ j.val < k+3),if_pos (by omega : j.val = k+3)]
      have he : (⟨i.val,hi⟩ : Fin (k+3)) = Fin.last (k+2) := Fin.ext (by simp; omega)
      rwa [he]
  · unfold r
    rw [dif_neg hi]
    by_cases he : i.val = k+3
    · have hj : j.val = i.val+1 := Nat.mod_eq_of_lt (by omega)
      rw [if_pos he,dif_neg (by omega : ¬ j.val < k+3),if_neg (by omega : j.val ≠ k+3)]
      exact h2
    · have hj : j.val = 0 := by
        change (i.val+1) % (k+2+3) = 0
        rw [show i.val+1 = k+2+3 by omega,Nat.mod_self]
      rw [if_neg he,dif_pos (by omega : j.val < k+3)]
      have hzero : (⟨j.val,by omega⟩ : Fin (k+3)) = 0 := Fin.ext hj
      rwa [hzero]

private lemma comp_long {n k : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n))
    (hfar : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ u ∈ S, ∀ v ∈ S,
      (a = u ∨ G.Adj a u) → (u = v ∨ G.Adj u v) → (v = b ∨ G.Adj v b) → False)
    (f : Fin (k+3) ↪ Fin n)
    (hf1 : f 1 ∈ T) (hfL : f (Fin.last (k+2)) ∈ T)
    (hfs : ∀ i : Fin (k+3), i ≠ 0 → f i ∈ S)
    (hh : ∀ i : Fin (k+3), G.Adj (f i) (f ⟨(i.1+1) % (k+3), Nat.mod_lt _ (by omega)⟩)) :
    3 ≤ k := by
  by_contra! h
  have hn : f 1 ≠ f (Fin.last (k+2)) := fun e => by
    have hc := congrArg Fin.val (f.injective e)
    simp at hc
  have hf := hfar _ hf1 _ hfL hn
  interval_cases k
  · exact hf (f 1) (hfs _ (by decide)) (f 1) (hfs _ (by decide))
      (Or.inl rfl) (Or.inl rfl) (Or.inr (hh 1))
  · exact hf (f 1) (hfs _ (by decide)) (f 2) (hfs _ (by decide))
      (Or.inl rfl) (Or.inr (hh 1)) (Or.inr (hh 2))
  · exact hf (f 2) (hfs _ (by decide)) (f 3) (hfs _ (by decide))
      (Or.inr (hh 1)) (Or.inr (hh 2)) (Or.inr (hh 3))

private lemma comp_marked {n s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y : Fin n) (hlim : s ≤ 3) (heq : x = y → s = 2)
    (S T : Finset (Fin n)) (hx : x ∉ S) (hy : y ∉ S)
    (ht : T ⊆ S) (hm : ∀ a ∈ T, G.Adj x a ∧ G.Adj y a) (hc : 8 ≤ T.card)
    (hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), (∀ i, f i ∈ S) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)))
    (he : S.card ≤ ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2).card + 2)
    (hsep : (x ≠ y ∧ s = 2 ∧ ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b) ∨
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ u ∈ S, ∀ v ∈ S,
        (a = u ∨ G.Adj a u) → (u = v ∨ G.Adj u v) → (v = b ∨ G.Adj v b) → False)) :
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    (¬ HasSaving G (s+1)) → False := by
  intro IsElem HasSaving hmax
  obtain ⟨k,f,h0,hf1,hfL,hfs,hh⟩ := comp_star G S T hx ht (fun a h => (hm a h).1) hacyc (by omega)
  have short (r : ℕ) (p : Fin (r+3) ↪ Fin n)
      (hp : ∀ i : Fin (r+3), G.Adj (p i) (p ⟨(i.1+1) % (r+3), Nat.mod_lt _ (by omega)⟩)) :
      r+3 ≤ 2*s+1 := by
    by_contra! hl
    apply hmax
    refine ⟨[(Finset.univ.map p,(r+3)/2)],by simp,?_,?_⟩
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      exact Or.inr ⟨r,p,rfl,rfl,hp⟩
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
  have hk := short k f hh
  have hxy : x ≠ y := by
    intro eq
    rcases hsep with h | h
    · exact h.1 eq
    · have h1 := heq eq
      have h2 := comp_long G S T h f hf1 hfL hfs hh
      omega
  have hyf (i) : f i ≠ y := by
    by_cases h : i = 0
    · rw [h,h0]
      exact hxy
    · intro e
      exact hy (e ▸ hfs _ h)
  have hex : ∃ w ∈ T, w ∉ Finset.univ.map f := by
    by_contra! hn
    have hs : T ⊆ Finset.univ.map f := fun a ha => hn a ha
    have h := Finset.card_le_card hs
    rw [Finset.card_map, Finset.card_fin] at h
    omega
  obtain ⟨w,hw,hn⟩ := hex
  have hwf (i) : f i ≠ w := fun e => hn (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,e⟩)
  obtain ⟨g,hg⟩ := comp_insert_two G f hh hyf hwf (hm _ hfL).2.symm
    (hm _ hw).2 (by rw [h0]; exact (hm _ hw).1.symm)
  have hg' := short (k+2) g hg
  rcases hsep with h | h
  · have hk0 : k = 0 := by omega
    subst k
    exact h.2.2 _ hf1 _ hfL (hh 1)
  · have h2 := comp_long G S T h f hf1 hfL hfs hh
    omega

private lemma comp_half {n : ℕ} (G : SimpleGraph (Fin n)) (S M : Finset (Fin n))
    (hm : M ⊆ S)
    (hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), (∀ i, f i ∈ S) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) :
    ∃ T : Finset (Fin n), T ⊆ M ∧ M.card ≤ 2*T.card ∧ ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b := by
  obtain ⟨X,Y,hxy,hd,hx,hy⟩ := comp_bipartition G M
    (fun k f hf => hacyc k f (fun i => hm (hf i)))
  have he := Finset.card_union_of_disjoint hd
  rw [hxy] at he
  rcases le_total X.card Y.card with h|h
  · exact ⟨Y,by rw [← hxy]; exact Finset.subset_union_right,by omega,hy⟩
  · exact ⟨X,by rw [← hxy]; exact Finset.subset_union_left,by omega,hx⟩

private lemma comp_hub_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) {z : Fin n} (hz : z ∈ A)
    (hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), (∀ i, f i ∈ A.erase z) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)))
    (he : (A.erase z).card ≤ (((A.erase z) ×ˢ (A.erase z)).filter fun p =>
      p.1 < p.2 ∧ G.Adj p.1 p.2).card + 2) :
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSavingOn (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, p.1 ⊆ S ∧ IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    (¬ HasSavingOn G A 2) → (A.filter (G.Adj z)).card ≤ 4 := by
  intro IsElem HasSavingOn hn
  by_contra! h
  have hnbr : A.filter (G.Adj z) ⊆ A.erase z := by
    intro a ha
    obtain ⟨hm,hza⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_erase.mpr ⟨hza.ne.symm,hm⟩
  obtain ⟨T,ht,hc,hi⟩ := comp_half G (A.erase z) _ hnbr hacyc
  obtain ⟨k,f,h0,hf1,hfL,hfs,hh⟩ := comp_star G (A.erase z) T
    (Finset.notMem_erase _ _) (ht.trans hnbr) (fun _ ha => (Finset.mem_filter.mp (ht ha)).2)
    hacyc (by omega)
  have hk : 1 ≤ k := by
    by_contra! hl
    have hke : k = 0 := by omega
    subst k
    exact hi _ hf1 _ hfL (hh 1)
  apply hn
  refine ⟨[(Finset.univ.map f,(k+3)/2)],by simp,?_,?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    refine ⟨?_,Or.inr ⟨k,f,rfl,rfl,hh⟩⟩
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    by_cases h : i = 0
    · rwa [h,h0]
    · exact (Finset.mem_erase.mp (hfs i h)).2
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

private lemma comp_small {n s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y : Fin n) (hn : 10 ≤ n) (hs : 2 ≤ s) (hlim : s ≤ 3) (heq : x = y → s = 2) :
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    let HasSavingOn (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, p.1 ⊆ S ∧ IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    (¬ HasSaving G (s+1)) → (¬ HasSaving Gᶜ (n-s-2)) →
    (¬ HasSavingOn G ((Finset.univ.erase x).erase y) (if x = y then 2 else s-1)) →
    (Finset.univ.filter fun z => G.Adj x z ∧ G.Adj y z).card ≤ 1941 := by
  intro IsElem HasSaving HasSavingOn hmax ht hdrop
  by_contra! hbig
  let A := ((Finset.univ : Finset (Fin n)).erase x).erase y
  let M := Finset.univ.filter fun z => G.Adj x z ∧ G.Adj y z
  change 1941 < M.card at hbig
  have hm : M ⊆ A := by
    intro a ha
    obtain ⟨_,hxa,hya⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_erase.mpr ⟨hya.ne.symm,
      Finset.mem_erase.mpr ⟨hxa.ne.symm,Finset.mem_univ _⟩⟩
  have hmA : ∀ a ∈ M, G.Adj x a ∧ G.Adj y a := fun _ h => (Finset.mem_filter.mp h).2
  have hax : x ∉ A := by simp [A]
  have hay : y ∉ A := by simp [A]
  have hcard : A.card = if x=y then n-1 else n-2 := by
    unfold A
    split
    · rename_i h
      subst y
      simp
    · rename_i h
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨Ne.symm h,Finset.mem_univ _⟩),Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin]
      omega
  have dense (R : Finset (Fin n)) (hr : n-s ≤ R.card) :
      R.card ≤ ((R ×ˢ R).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2).card + 2 := by
    by_contra! h
    apply ht
    refine ⟨[(R,R.card-2)], by simp, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      exact isElem_compl_of_edgesOn_le G (B := R) (by omega) (by omega)
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
  by_cases hh : x ≠ y ∧ s = 2
  · rw [if_neg hh.1] at hdrop hcard
    have ac : ∀ (k : ℕ) (f : Fin (k+3) ↪ Fin n), (∀ i, f i ∈ A) →
        ¬ (∀ i : Fin (k+3), G.Adj (f i) (f ⟨(i.1+1) % (k+3), Nat.mod_lt _ (by omega)⟩)) := by
      intro k f hf ha
      apply hdrop
      refine ⟨[(Finset.univ.map f,(k+3)/2)],by simp,?_,?_⟩
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst p
        refine ⟨?_,Or.inr ⟨k,f,rfl,rfl,ha⟩⟩
        intro a he
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
        exact hf i
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega
    obtain ⟨T,htm,hc,hi⟩ := comp_half G A M hm ac
    exact comp_marked G x y hlim heq A T hax hay (htm.trans hm)
      (fun a h => hmA a (htm h)) (by omega) ac (dense A (by omega))
      (Or.inl ⟨hh.1,hh.2,hi⟩) hmax
  have eq2 : (if x=y then 2 else s-1) = 2 := by
    split
    · rfl
    · rename_i hxy
      have h : s ≠ 2 := fun h => hh ⟨hxy,h⟩
      omega
  rw [eq2] at hdrop
  have hsz : A.card = n-s+1 := by
    split at hcard
    · rename_i hxy
      have := heq hxy
      omega
    · rename_i hxy
      have h : s ≠ 2 := fun h => hh ⟨hxy,h⟩
      omega
  obtain ⟨z,hz,hforest⟩ := theory_hit G A (Finset.card_pos.mp (by omega)) hdrop
  let S := A.erase z
  have hsc : S.card = n-s := by
    unfold S
    rw [Finset.card_erase_of_mem hz]
    omega
  have hzne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hzdeg := comp_hub_deg G A hz hforest (dense S hsc.ge) hdrop
  have hE : ((A ×ˢ A).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2).card ≤ A.card+2 := by
    rw [edge_erase_eq G A hz]
    have hfa := edges_le_pred_of_no_cycle G S hzne hforest
    change ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2).card +
      (A.filter (G.Adj z)).card ≤ A.card+2
    omega
  have hd : ∀ a ∈ S, (S.filter (G.Adj a)).card ≤ 5 := by
    intro a ha
    have haA : a ∈ A := Finset.mem_of_mem_erase ha
    have hsub : S.filter (G.Adj a) ⊆ A.filter (G.Adj a) :=
      Finset.filter_subset_filter _ (Finset.erase_subset z A)
    have hdeg := Finset.card_le_card hsub
    have he := edge_erase_eq G A haA
    have hc := Finset.card_erase_of_mem haA
    have hd' := dense (A.erase a) (by omega)
    omega
  have hm' : M.erase z ⊆ S := Finset.erase_subset_erase _ hm
  have hc' : 1940 ≤ (M.erase z).card := by
    by_cases hzM : z ∈ M
    · rw [Finset.card_erase_of_mem hzM]
      omega
    · rw [Finset.erase_eq_of_notMem hzM]
      omega
  obtain ⟨T,htm,hc,hfar⟩ := comp_distant G S (M.erase z) hm' hc' hd
  exact comp_marked G x y hlim heq S T (fun h => hax (Finset.mem_of_mem_erase h))
    (fun h => hay (Finset.mem_of_mem_erase h)) (htm.trans hm')
    (fun a h => hmA a (Finset.mem_of_mem_erase (htm h))) hc hforest
    (dense S hsc.ge) (Or.inr hfar) hmax

end CompSmall

section GraphInd

private lemma ind_exists_emb_map_eq {n m : ℕ} (U : Finset (Fin n)) (hU : U.card = m) :
    ∃ e : Fin m ↪ Fin n, (Finset.univ : Finset (Fin m)).map e = U := by
  have hc : Fintype.card {x : Fin n // x ∈ U} = m := by
    rw [Fintype.card_coe]
    exact hU
  let eqv : Fin m ≃ {x : Fin n // x ∈ U} := (Fintype.equivFinOfCardEq hc).symm
  let e : Fin m ↪ Fin n := eqv.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨e, ?_⟩
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, e, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨i, rfl⟩
    exact (eqv i).2
  · intro hx
    exact ⟨eqv.symm ⟨x, hx⟩, by simp⟩

private lemma ind_order_mono {s S : ℕ} (hs : s ≤ S) :
    (3 * s + 1) * (4 * (3 * s + 1) ^ 2 * (3 * s + 1941 + 1) + 10) ≤
      (3 * S + 1) * (4 * (3 * S + 1) ^ 2 * (3 * S + 1942) + 10) := by
  have h1 : 3 * s + 1 ≤ 3 * S + 1 := by omega
  have h2 : (3 * s + 1) ^ 2 ≤ (3 * S + 1) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : 3 * s + 1941 + 1 ≤ 3 * S + 1942 := by omega
  have h4 : 4 * (3 * s + 1) ^ 2 ≤ 4 * (3 * S + 1) ^ 2 := Nat.mul_le_mul_left 4 h2
  have h5 : 4 * (3 * s + 1) ^ 2 * (3 * s + 1941 + 1) ≤
      4 * (3 * S + 1) ^ 2 * (3 * S + 1942) := Nat.mul_le_mul h4 h3
  exact Nat.mul_le_mul h1 (Nat.add_le_add_right h5 10)

private lemma ind_not_both_big {n s t : ℕ} (G : SimpleGraph (Fin n))
    (hn17 : 17 ≤ n) (hbad : s + t + 3 ≤ n)
    (hs_big : 19244640 ≤ s) (ht_big : 19244640 ≤ t) :
    let IsElem {m : ℕ} (K : SimpleGraph (Fin m)) (B : Finset (Fin m)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin m)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin m), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving {m : ℕ} (K : SimpleGraph (Fin m)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin m) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    HasSaving G s → ¬ HasSaving G (s + 1) →
    HasSaving Gᶜ t → ¬ HasSaving Gᶜ (t + 1) →
    (∀ m < n, 8 ≤ m → ∀ (K : SimpleGraph (Fin m)),
      HasSaving K 2 → HasSaving Kᶜ 2 →
      ∃ a b : ℕ, HasSaving K a ∧ HasSaving Kᶜ b ∧ m ≤ a + b + 2) →
    False := by
  intro IsElem HasSaving hs hns1 ht hnt1 ih
  have hch : Nat.choose 76 4 = 1282975 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    norm_num [Nat.descFactorial, Nat.factorial]
  have hs_thr : 15 * Nat.choose 76 4 + 15 ≤ s := by omega
  have ht_thr : 15 * Nat.choose 76 4 + 15 ≤ t := by omega
  obtain ⟨S, hScard, hS⟩ := theory_neutral G hbad hs_thr ht_thr hs hns1 ht hnt1
  let U : Finset (Fin n) := Finset.univ \ S
  have hUcard : U.card = n - 9 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin, hScard] at h1
    change U.card + 9 = n at h1
    omega
  obtain ⟨e, hemap⟩ := ind_exists_emb_map_eq U hUcard
  have heU : ∀ i : Fin (n - 9), e i ∈ U := fun i =>
    hemap ▸ Finset.mem_map_of_mem e (Finset.mem_univ i)
  let K' : SimpleGraph (Fin (n - 9)) := G.comap e
  have hK'c : K'ᶜ = Gᶜ.comap e := comap_compl_eq G e
  have hdisj : Disjoint U S := Finset.sdiff_disjoint
  have hS_G2 : ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S ∧ IsElem G p.1 p.2) ∧ 2 ≤ (L.map Prod.snd).sum := by
    rcases hS with ⟨h7, _⟩ | ⟨h2, _⟩
    · exact hasSavingOn_le_of_le (by omega) h7
    · exact h2
  have hS_Gc2 : ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S ∧ IsElem Gᶜ p.1 p.2) ∧ 2 ≤ (L.map Prod.snd).sum := by
    rcases hS with ⟨_, h2⟩ | ⟨_, h7⟩
    · exact h2
    · exact hasSavingOn_le_of_le (by omega) h7
  by_cases hK'2 : HasSaving K' 2
  · by_cases hK'c2 : HasSaving K'ᶜ 2
    · obtain ⟨a, b, ha, hb, hle⟩ := ih (n - 9) (by omega) (by omega) K' hK'2 hK'c2
      have haU := hasSavingOn_of_hasSaving_comap e heU ha
      rw [hK'c] at hb
      have hbU := hasSavingOn_of_hasSaving_comap e heU hb
      rcases hS with ⟨hS7, hS2⟩ | ⟨hS2, hS7⟩
      · have hGa : HasSaving G (a + 7) :=
          hasSavingOn_univ_iff.mp (hasSavingOn_mono (Finset.subset_univ _)
            (hasSavingOn_disjUnion hdisj haU hS7))
        have hGb : HasSaving Gᶜ (b + 2) :=
          hasSavingOn_univ_iff.mp (hasSavingOn_mono (Finset.subset_univ _)
            (hasSavingOn_disjUnion hdisj hbU hS2))
        have ha_le : a + 7 ≤ s := by
          by_contra hgt
          exact hns1 (hasSaving_le_of_le (by omega) hGa)
        have hb_le : b + 2 ≤ t := by
          by_contra hgt
          exact hnt1 (hasSaving_le_of_le (by omega) hGb)
        omega
      · have hGa : HasSaving G (a + 2) :=
          hasSavingOn_univ_iff.mp (hasSavingOn_mono (Finset.subset_univ _)
            (hasSavingOn_disjUnion hdisj haU hS2))
        have hGb : HasSaving Gᶜ (b + 7) :=
          hasSavingOn_univ_iff.mp (hasSavingOn_mono (Finset.subset_univ _)
            (hasSavingOn_disjUnion hdisj hbU hS7))
        have ha_le : a + 2 ≤ s := by
          by_contra hgt
          exact hns1 (hasSaving_le_of_le (by omega) hGa)
        have hb_le : b + 7 ≤ t := by
          by_contra hgt
          exact hnt1 (hasSaving_le_of_le (by omega) hGb)
        omega
    · have hc := hasSaving_compl_of_not_two K'ᶜ (by omega) hK'c2
      rw [compl_compl] at hc
      have hU_G := hasSavingOn_of_hasSaving_comap e heU hc
      have hG_big : HasSaving G ((n - 9 - 4) + 2) :=
        hasSavingOn_univ_iff.mp (hasSavingOn_mono (Finset.subset_univ _)
          (hasSavingOn_disjUnion hdisj hU_G hS_G2))
      have hle : (n - 9 - 4) + 2 ≤ s := by
        by_contra hgt
        exact hns1 (hasSaving_le_of_le (by omega) hG_big)
      omega
  · have hc := hasSaving_compl_of_not_two K' (by omega) hK'2
    rw [hK'c] at hc
    have hU_Gc := hasSavingOn_of_hasSaving_comap e heU hc
    have hGc_big : HasSaving Gᶜ ((n - 9 - 4) + 2) :=
      hasSavingOn_univ_iff.mp (hasSavingOn_mono (Finset.subset_univ _)
        (hasSavingOn_disjUnion hdisj hU_Gc hS_Gc2))
    have hle : (n - 9 - 4) + 2 ≤ t := by
      by_contra hgt
      exact hnt1 (hasSaving_le_of_le (by omega) hGc_big)
    omega

private lemma ind_bound_of_le {n s t : ℕ} (K : SimpleGraph (Fin n))
    (hn20 : 20 ≤ n) (hs2 : 2 ≤ s) (ht2 : 2 ≤ t) (hbad : s + t + 3 ≤ n)
    (hcutoff : (s ≤ 9 ∧ 172894232 < n) ∨ (s ≤ 19244640 ∧ 384892800000 < n)) :
    let IsElem {m : ℕ} (H : SimpleGraph (Fin m)) (B : Finset (Fin m)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin m)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ H.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin m), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), H.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving {m : ℕ} (H : SimpleGraph (Fin m)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin m) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem H p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    HasSaving K s → ¬ HasSaving K (s + 1) →
    ¬ HasSaving Kᶜ (t + 1) →
    (∀ m < n, 8 ≤ m → ∀ (H : SimpleGraph (Fin m)),
      HasSaving H 2 → HasSaving Hᶜ 2 →
      ∃ a b : ℕ, HasSaving H a ∧ HasSaving Hᶜ b ∧ m ≤ a + b + 2) →
    False := by
  classical
  intro IsElem HasSaving hs hns1 hnt1 ih
  let D : ℕ := 3 * s + 1941
  have hnt_need : ¬ HasSaving Kᶜ (n - s - 2) := fun hc =>
    hnt1 (hasSaving_le_of_le (by omega) hc)
  have hpair : ∀ x y : Fin n, x ≠ y →
      (Finset.univ.filter fun z => K.Adj x z ∧ K.Adj y z).card ≤ D := by
    intro x y hxy
    by_contra hlt
    push Not at hlt
    have hbig : 3 * s + 1 < (Finset.univ.filter fun z => K.Adj x z ∧ K.Adj y z).card := by
      dsimp only [D] at hlt
      omega
    have hdrop := comp_fresh K hxy hbig hns1
    by_cases hs3 : s ≤ 3
    · have hdrop' : ¬ (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
          (∀ p ∈ L, p.1 ⊆ (Finset.univ.erase x).erase y ∧ IsElem K p.1 p.2) ∧
          (if x = y then 2 else s - 1) ≤ (L.map Prod.snd).sum) := by
        rwa [if_neg hxy]
      have hsmall := comp_small K x y (by omega) hs2 hs3 (fun h => absurd h hxy)
        hns1 hnt_need hdrop'
      dsimp only [D] at hlt
      omega
    · have hs4 : 4 ≤ s := by omega
      let U : Finset (Fin n) := (Finset.univ.erase x).erase y
      have hUcard : U.card = n - 2 := by
        have hy : y ∈ (Finset.univ : Finset (Fin n)).erase x :=
          Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
        have h1 : U.card = n - 1 - 1 := by
          dsimp only [U]
          rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x),
            Finset.card_fin]
        omega
      obtain ⟨e, hemap⟩ := ind_exists_emb_map_eq U hUcard
      have heU : ∀ i : Fin (n - 2), e i ∈ U := fun i =>
        hemap ▸ Finset.mem_map_of_mem e (Finset.mem_univ i)
      let K' : SimpleGraph (Fin (n - 2)) := K.comap e
      have hK'c : K'ᶜ = Kᶜ.comap e := comap_compl_eq K e
      by_cases hK'2 : HasSaving K' 2
      · by_cases hK'c2 : HasSaving K'ᶜ 2
        · obtain ⟨a, b, ha, hb, hle⟩ := ih (n - 2) (by omega) (by omega) K' hK'2 hK'c2
          have haU := hasSavingOn_of_hasSaving_comap e heU ha
          have ha_lt : a < s - 1 := by
            by_contra hge
            exact hdrop (hasSavingOn_le_of_le (by omega) haU)
          rw [hK'c] at hb
          have hb_lift : HasSaving Kᶜ b :=
            hasSavingOn_univ_iff.mp (hasSavingOn_of_hasSaving_comap e (fun _ => Finset.mem_univ _) hb)
          have hb_le : b ≤ t := by
            by_contra hge
            exact hnt1 (hasSaving_le_of_le (by omega) hb_lift)
          omega
        · have hc := hasSaving_compl_of_not_two K'ᶜ (by omega) hK'c2
          rw [compl_compl] at hc
          have hU_K := hasSavingOn_of_hasSaving_comap e heU hc
          have hlt' : n - 2 - 4 < s - 1 := by
            by_contra hge
            exact hdrop (hasSavingOn_le_of_le (by omega) hU_K)
          omega
      · have hc := hasSaving_compl_of_not_two K' (by omega) hK'2
        rw [hK'c] at hc
        have hKc : HasSaving Kᶜ (n - 2 - 4) :=
          hasSavingOn_univ_iff.mp (hasSavingOn_of_hasSaving_comap e (fun _ => Finset.mem_univ _) hc)
        have hle' : n - 2 - 4 ≤ t := by
          by_contra hge
          exact hnt1 (hasSaving_le_of_le (by omega) hKc)
        omega
  by_cases hs100 : 100 ≤ s
  · have hlin := comp_order_linear K hpair hs100 hbad hs hns1 hnt1
    rcases hcutoff with ⟨hs9, _⟩ | ⟨hsS0, hnS0⟩
    · omega
    · omega
  · have hred : ∀ v : Fin n, ∃ L : List (Finset (Fin n) × ℕ),
        L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, (D < (Finset.univ.filter (K.Adj v)).card → v ∉ p.1) ∧ IsElem K p.1 p.2) ∧
        s ≤ (L.map Prod.snd).sum := by
      intro v
      by_cases hdeg : D < (Finset.univ.filter (K.Adj v)).card
      · have hav : ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
            (∀ p ∈ L, p.1 ⊆ Finset.univ.erase v ∧ IsElem K p.1 p.2) ∧
            s ≤ (L.map Prod.snd).sum := by
          by_contra hdrop
          by_cases hs_eq2 : s = 2
          · have herase : ((Finset.univ : Finset (Fin n)).erase v).erase v =
                (Finset.univ : Finset (Fin n)).erase v := by
              ext a
              simp
            have hdrop' : ¬ (∃ L : List (Finset (Fin n) × ℕ),
                L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
                (∀ p ∈ L, p.1 ⊆ (Finset.univ.erase v).erase v ∧ IsElem K p.1 p.2) ∧
                (if v = v then 2 else s - 1) ≤ (L.map Prod.snd).sum) := by
              rw [herase, if_pos rfl]
              exact hs_eq2 ▸ hdrop
            have hsmall := comp_small K v v (by omega) hs2 (by omega) (fun _ => hs_eq2)
              hns1 hnt_need hdrop'
            have hfilt : (Finset.univ.filter fun z => K.Adj v z ∧ K.Adj v z) =
                Finset.univ.filter (K.Adj v) := by
              ext z
              simp
            rw [hfilt] at hsmall
            dsimp only [D] at hdeg
            omega
          · have hs3 : 3 ≤ s := by omega
            let U : Finset (Fin n) := (Finset.univ : Finset (Fin n)).erase v
            have hUcard : U.card = n - 1 := by
              dsimp only [U]
              rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
            obtain ⟨e, hemap⟩ := ind_exists_emb_map_eq U hUcard
            have heU : ∀ i : Fin (n - 1), e i ∈ U := fun i =>
              hemap ▸ Finset.mem_map_of_mem e (Finset.mem_univ i)
            let K' : SimpleGraph (Fin (n - 1)) := K.comap e
            have hK'c : K'ᶜ = Kᶜ.comap e := comap_compl_eq K e
            by_cases hK'2 : HasSaving K' 2
            · by_cases hK'c2 : HasSaving K'ᶜ 2
              · obtain ⟨a, b, ha, hb, hle⟩ := ih (n - 1) (by omega) (by omega) K' hK'2 hK'c2
                have haU := hasSavingOn_of_hasSaving_comap e heU ha
                have ha_lt : a < s := by
                  by_contra hge
                  exact hdrop (hasSavingOn_le_of_le (by omega) haU)
                rw [hK'c] at hb
                have hb_lift : HasSaving Kᶜ b :=
                  hasSavingOn_univ_iff.mp
                    (hasSavingOn_of_hasSaving_comap e (fun _ => Finset.mem_univ _) hb)
                have hb_le : b ≤ t := by
                  by_contra hge
                  exact hnt1 (hasSaving_le_of_le (by omega) hb_lift)
                omega
              · have hc := hasSaving_compl_of_not_two K'ᶜ (by omega) hK'c2
                rw [compl_compl] at hc
                have hU_K := hasSavingOn_of_hasSaving_comap e heU hc
                have hlt' : n - 1 - 4 < s := by
                  by_contra hge
                  exact hdrop (hasSavingOn_le_of_le (by omega) hU_K)
                omega
            · have hc := hasSaving_compl_of_not_two K' (by omega) hK'2
              rw [hK'c] at hc
              have hKc : HasSaving Kᶜ (n - 1 - 4) :=
                hasSavingOn_univ_iff.mp
                  (hasSavingOn_of_hasSaving_comap e (fun _ => Finset.mem_univ _) hc)
              have hle' : n - 1 - 4 ≤ t := by
                by_contra hge
                exact hnt1 (hasSaving_le_of_le (by omega) hKc)
              omega
        obtain ⟨L, hpw, hall, hsum⟩ := hasSavingOn_erase_iff_avoid.mp hav
        exact ⟨L, hpw, fun p hp => ⟨fun _ => (hall p hp).1, (hall p hp).2⟩, hsum⟩
      · obtain ⟨L, hpw, hall, hsum⟩ := hs
        exact ⟨L, hpw, fun p hp => ⟨fun h => absurd h hdeg, hall p hp⟩, hsum⟩
    have hbound := comp_order_general K hpair hs2 hbad hns1 hnt1 hred
    dsimp only [D] at hbound
    rcases hcutoff with ⟨hs9, hn9⟩ | ⟨_, hnS0⟩
    · have hle9 := ind_order_mono hs9
      have hnum9 : (3 * 9 + 1) * (4 * (3 * 9 + 1) ^ 2 * (3 * 9 + 1942) + 10) = 172894232 := by
        norm_num
      omega
    · have hle99 := ind_order_mono (by omega : s ≤ 99)
      have hnum99 : (3 * 99 + 1) * (4 * (3 * 99 + 1) ^ 2 * (3 * 99 + 1942) + 10) ≤ 384892800000 := by
        norm_num
      omega

private lemma ind_h4_of_H1_H2 (h1 : H1) (h2 : H2) :
    ∀ (n : ℕ), 8 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
        (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
          ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
      let HasSaving (K : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
        ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
          (∀ p ∈ L, IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
      HasSaving G 2 → HasSaving Gᶜ 2 →
      ∃ s t : ℕ, HasSaving G s ∧ HasSaving Gᶜ t ∧ n ≤ s + t + 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn G
    dsimp only
    intro hG2 hGc2
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    by_cases hsmall_regime : n < 20 ∨ ¬ HasSaving G 10 ∨ ¬ HasSaving Gᶜ 10
    · by_cases hle9 : n ≤ 172894232
      · exact h1 n G hn hle9 hG2 hGc2 hsmall_regime
      · obtain ⟨s, _, hs, hns1⟩ := exists_max_hasSaving G
        obtain ⟨t, _, ht, hnt1⟩ := exists_max_hasSaving Gᶜ
        have hs2 : 2 ≤ s := by
          by_contra hlt2
          exact hns1 (hasSaving_le_of_le (by omega : s + 1 ≤ 2) hG2)
        have ht2 : 2 ≤ t := by
          by_contra hlt2
          exact hnt1 (hasSaving_le_of_le (by omega : t + 1 ≤ 2) hGc2)
        by_cases hdone : n ≤ s + t + 2
        · exact ⟨s, t, hs, ht, hdone⟩
        · have hbad : s + t + 3 ≤ n := by omega
          exfalso
          rcases hsmall_regime with hlt20 | hns10 | hnt10
          · omega
          · have hs_le9 : s ≤ 9 := by
              by_contra hge10
              exact hns10 (hasSaving_le_of_le (by omega) hs)
            exact ind_bound_of_le G (by omega) hs2 ht2 hbad (Or.inl ⟨hs_le9, by omega⟩)
              hs hns1 hnt1 ih
          · have ht_le9 : t ≤ 9 := by
              by_contra hge10
              exact hnt10 (hasSaving_le_of_le (by omega) ht)
            exact ind_bound_of_le Gᶜ (by omega) ht2 hs2 (by omega) (Or.inl ⟨ht_le9, by omega⟩)
              ht hnt1 (by rwa [compl_compl]) ih
    · push Not at hsmall_regime
      obtain ⟨hn20, hG10, hGc10⟩ := hsmall_regime
      by_cases hleN0 : n ≤ 384892800000
      · exact h2 n G hn20 hleN0 hG10 hGc10
      · obtain ⟨s, _, hs, hns1⟩ := exists_max_hasSaving G
        obtain ⟨t, _, ht, hnt1⟩ := exists_max_hasSaving Gᶜ
        have hs2 : 2 ≤ s := by
          by_contra hlt2
          exact hns1 (hasSaving_le_of_le (by omega : s + 1 ≤ 2) hG2)
        have ht2 : 2 ≤ t := by
          by_contra hlt2
          exact hnt1 (hasSaving_le_of_le (by omega : t + 1 ≤ 2) hGc2)
        by_cases hdone : n ≤ s + t + 2
        · exact ⟨s, t, hs, ht, hdone⟩
        · have hbad : s + t + 3 ≤ n := by omega
          exfalso
          by_cases hs_le : s ≤ 19244640
          · exact ind_bound_of_le G (by omega) hs2 ht2 hbad (Or.inr ⟨hs_le, by omega⟩)
              hs hns1 hnt1 ih
          · by_cases ht_le : t ≤ 19244640
            · exact ind_bound_of_le Gᶜ (by omega) ht2 hs2 (by omega) (Or.inr ⟨ht_le, by omega⟩)
                ht hnt1 (by rwa [compl_compl]) ih
            · exact ind_not_both_big G (by omega) hbad (by omega) (by omega) hs hns1 ht hnt1 ih

end GraphInd

theorem main : H1 → H2 → OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2
  unfold OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H3
  intro n s t G hn9 hs2 ht2 hbad
  dsimp only
  intro hs hns1 ht hnt1 _ _
  have hG2 := hasSaving_le_of_le hs2 hs
  have hGc2 := hasSaving_le_of_le ht2 ht
  obtain ⟨a, b, ha, hb, hle⟩ := ind_h4_of_H1_H2 h1 h2 n (by omega) G hG2 hGc2
  have ha_le : a ≤ s := by
    by_contra hgt
    exact hns1 (hasSaving_le_of_le (by omega) ha)
  have hb_le : b ≤ t := by
    by_contra hgt
    exact hnt1 (hasSaving_le_of_le (by omega) hb)
  omega

end OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1_H3_R1
