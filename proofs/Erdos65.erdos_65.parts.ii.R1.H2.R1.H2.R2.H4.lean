import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R2
import Mathlib

-- Step Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R2.H4
-- Credit: @Qwert-ly

namespace E65Path

open SimpleGraph Finset

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def holes (A B : Finset V) :=
  (A ×ˢ B).filter fun p => ¬ G.Adj p.1 p.2

@[simp] lemma inHoles {A B : Finset V} {a b : V} :
    (a,b) ∈ holes G A B ↔ (a ∈ A ∧ b ∈ B) ∧ ¬ G.Adj a b := by
  simp [holes]

lemma holesSwap (A B : Finset V) : (holes G B A).card = (holes G A B).card := by
  apply card_bij (fun p _ => p.swap)
  · rintro ⟨a,b⟩ h
    simp only [Prod.swap_prod_mk, inHoles] at *
    exact ⟨h.1.symm, fun e => h.2 e.symm⟩
  · exact fun _ _ _ _ h => Prod.swap_injective h
  · rintro ⟨a,b⟩ h
    rw [inHoles] at h
    exact ⟨(b,a), (inHoles G).2 ⟨h.1.symm, fun e => h.2 e.symm⟩, rfl⟩

def chain (A B S T : Finset V) (m : ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ T, ∃ p : G.Walk a b, p.IsPath ∧ p.length + 1 = 2*m ∧
    ∀ z ∈ p.support, z ∈ A ∨ z ∈ B

def ready (A B : Finset V) (a b : V) : Prop :=
  (∃ y ∈ B.erase b, G.Adj a y) ∧ (∃ z ∈ A.erase a, G.Adj b z)

lemma star {A B D : Finset V} {a : V} (ha : a ∈ A) (hs : D ⊆ B)
    (hn : ∀ y ∈ D, ¬ G.Adj a y) (hc : (holes G A B).card ≤ D.card) :
    ∀ z ∈ A, z ≠ a → ∀ y ∈ B, G.Adj z y := by
  have sub : ({a} ×ˢ D : Finset (V × V)) ⊆ holes G A B := by
    rintro ⟨z,y⟩ h
    simp only [mem_product, mem_singleton] at h
    obtain ⟨rfl, hy⟩ := h
    exact (inHoles G).2 ⟨⟨ha, hs hy⟩, hn y hy⟩
  have eq := eq_of_subset_of_card_le sub (by simpa using hc)
  intro z hz hza y hy
  by_contra h
  have hm := (inHoles G (A := A) (B := B)).2 ⟨⟨hz,hy⟩,h⟩
  rw [← eq] at hm
  exact hza (mem_singleton.mp (mem_product.mp hm).1)

lemma afterStar {A B S T : Finset V} {a b : V}
    (hA : 3 ≤ A.card) (hB : 3 ≤ B.card) (s : S ⊆ A) (t : T ⊆ B)
    (ha : a ∈ S) (hb : b ∈ T) (hs : 3 ≤ S.card + T.card)
    (hc : (holes G A B).card < B.card)
    (h : ¬ ∃ y ∈ B.erase b, G.Adj a y) :
    ∃ u ∈ S, ∃ v ∈ T, ready G A B u v := by
  push Not at h
  have all := star G (s ha) (erase_subset b B) h
    (by rw [card_erase_of_mem (t hb)]; omega)
  have right (u v : V) (hv : v ∈ T) : ∃ z ∈ A.erase u, G.Adj v z := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((A.erase u).erase a).card by
      simp only [card_erase_eq_ite]
      split_ifs <;> omega)
    obtain ⟨hne,hu⟩ := mem_erase.mp hz
    exact ⟨z,hu,(all z (mem_of_mem_erase hu) hne v (t hv)).symm⟩
  by_cases hS : 2 ≤ S.card
  · obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (S.erase a).card by
      rw [card_erase_of_mem ha]; omega)
    obtain ⟨ne,hu⟩ := mem_erase.mp hu
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (B.erase b).card by
      rw [card_erase_of_mem (t hb)]; omega)
    exact ⟨u,hu,b,hb,⟨y,hy,all u (s hu) ne y (mem_of_mem_erase hy)⟩,right u b hb⟩
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (T.erase b).card by
    rw [card_erase_of_mem hb]; omega)
  obtain ⟨ne,hv⟩ := mem_erase.mp hv
  have e : G.Adj a b := by
    by_contra bad
    have sub : ({a} ×ˢ B : Finset (V × V)) ⊆ holes G A B := by
      rintro ⟨z,y⟩ hy
      simp only [mem_product, mem_singleton] at hy
      obtain ⟨rfl,hy⟩ := hy
      exact (inHoles G).2 ⟨⟨s ha,hy⟩,by
        by_cases he : y = b
        · exact he.symm ▸ bad
        · exact h y (mem_erase.mpr ⟨he,hy⟩)⟩
    exact hc.not_ge (by simpa using card_le_card sub)
  exact ⟨a,ha,v,hv,⟨b,mem_erase.mpr ⟨ne.symm,t hb⟩,e⟩,right a v hv⟩

lemma chooseEnds {A B S T : Finset V}
    (hA : 3 ≤ A.card) (hB : 3 ≤ B.card) (s : S ⊆ A) (t : T ⊆ B)
    (sn : S.Nonempty) (tn : T.Nonempty)
    (ca : (holes G A B).card < A.card) (cb : (holes G A B).card < B.card)
    (hs : 3 ≤ S.card + T.card ∨ (holes G A B).card + 1 < min A.card B.card) :
    ∃ u ∈ S, ∃ v ∈ T, ready G A B u v := by
  obtain ⟨a,ha⟩ := sn
  obtain ⟨b,hb⟩ := tn
  have big (u v : V) (U W : Finset V) (hu : u ∈ U) (hv : v ∈ W)
      (h : ¬ ∃ y ∈ W.erase v, G.Adj u y) :
      W.card - 1 ≤ (holes G U W).card := by
    push Not at h
    have sub : ({u} ×ˢ W.erase v : Finset (V × V)) ⊆ holes G U W := by
      rintro ⟨z,y⟩ hy
      simp only [mem_product, mem_singleton] at hy
      obtain ⟨rfl,hy⟩ := hy
      exact (inHoles G).2 ⟨⟨hu,mem_of_mem_erase hy⟩,h y hy⟩
    have hcard := card_le_card sub
    rwa [card_product, card_singleton, one_mul, card_erase_of_mem hv] at hcard
  by_cases l : ∃ y ∈ B.erase b, G.Adj a y
  · by_cases r : ∃ z ∈ A.erase a, G.Adj b z
    · exact ⟨a,ha,b,hb,l,r⟩
    have hh := big b a B A (t hb) (s ha) r
    rw [holesSwap G A B] at hh
    obtain ⟨v,hv,u,hu,h⟩ := afterStar G hB hA t s hb ha (by omega)
      (by rw [holesSwap G A B]; exact ca) r
    exact ⟨u,hu,v,hv,h.2,h.1⟩
  have := big a b A B (s ha) (t hb) l
  exact afterStar G hA hB s t ha hb (by omega) cb l

def near (A : Finset V) (v : V) := A.filter (G.Adj v)

lemma budget {A B : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    let U := A.erase a
    let W := B.erase b
    (holes G U W).card + (U.card - (near G U b).card) +
      (W.card - (near G W a).card) + (if G.Adj a b then 0 else 1) ≤
        (holes G A B).card := by
  intro U W
  let L := U.filter fun z => ¬ G.Adj b z
  let R := W.filter fun z => ¬ G.Adj a z
  let D := holes G U W
  let E := L ×ˢ ({b} : Finset V)
  let F := ({a} : Finset V) ×ˢ R
  have hl : U.card - (near G U b).card = L.card := by
    have eq := card_filter_add_card_filter_not (s := U) (G.Adj b)
    unfold near
    unfold L
    omega
  have hr : W.card - (near G W a).card = R.card := by
    have eq := card_filter_add_card_filter_not (s := W) (G.Adj a)
    unfold near
    unfold R
    omega
  have de : Disjoint D E := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩
    simp only [D,E,W,inHoles,mem_product,mem_singleton,mem_erase]
    grind
  have df : Disjoint (D ∪ E) F := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩
    simp only [D,E,F,L,U,inHoles,mem_union,mem_product,mem_filter,mem_singleton,mem_erase]
    grind
  have sub : (D ∪ E) ∪ F ⊆ holes G A B := by
    rintro ⟨x,y⟩
    simp only [D,E,F,L,R,U,W,mem_union,inHoles,mem_product,mem_filter,mem_singleton,mem_erase]
    grind [SimpleGraph.Adj.symm]
  have eq : ((D ∪ E) ∪ F).card = D.card + L.card + R.card := by
    rw [card_union_of_disjoint df, card_union_of_disjoint de]
    simp [E,F]
  rw [hl,hr]
  split
  · have le := card_le_card sub
    rw [eq] at le
    exact le
  next h =>
    have hn : (a,b) ∉ (D ∪ E) ∪ F := by simp [D,E,F,L,R,U,W]
    have lt := card_lt_card (show (D ∪ E) ∪ F ⊂ holes G A B from
      ⟨sub,fun rev => hn (rev ((inHoles G).2 ⟨⟨ha,hb⟩,h⟩))⟩)
    rw [eq] at lt
    exact lt

lemma wrap {A B S T : Finset V} {a b : V} {m : ℕ}
    (dis : Disjoint A B) (ha : a ∈ A) (hb : b ∈ B) (sa : a ∈ S) (tb : b ∈ T)
    (h : chain G (A.erase a) (B.erase b)
      (near G (A.erase a) b) (near G (B.erase b) a) m) :
    chain G A B S T (m+1) := by
  obtain ⟨u,hu,v,hv,p,hp,hl,hs⟩ := h
  have e := (mem_filter.mp hu).2
  have f := (mem_filter.mp hv).2
  have ab := Finset.disjoint_left.mp dis ha
  have ba := Finset.disjoint_left.mp dis.symm hb
  have na : a ∉ p.support := by
    intro h
    simpa [ab] using hs a h
  have nb : b ∉ p.support := by
    intro h
    simpa [ba] using hs b h
  let q := (p.cons e).reverse
  have nq : a ∉ q.support := by
    dsimp only [q]
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons]
    rintro (hab | hap)
    · cases hab
      exact ab hb
    · exact na hap
  refine ⟨a,sa,b,tb,q.cons f, (hp.cons nb).reverse.cons nq, ?_, ?_⟩
  · simp only [q,Walk.length_cons,Walk.length_reverse]
    omega
  intro z hz
  simp only [q,Walk.support_cons,Walk.support_reverse,List.mem_cons,List.mem_reverse] at hz
  rcases hz with rfl | rfl | hz
  · exact .inl ha
  · exact .inr hb
  exact (hs z hz).imp mem_of_mem_erase mem_of_mem_erase

lemma onePair {A B S T : Finset V} (s : S ⊆ A) (t : T ⊆ B)
    (sn : S.Nonempty) (tn : T.Nonempty)
    (hc : (holes G A B).card < S.card*T.card) : chain G A B S T 1 := by
  have ex : ∃ a ∈ S, ∃ b ∈ T, G.Adj a b := by
    by_contra! h
    have sub : S ×ˢ T ⊆ holes G A B := by
      rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      exact (inHoles G).2 ⟨⟨s ha,t hb⟩,h a ha b hb⟩
    exact hc.not_ge (by simpa using card_le_card sub)
  obtain ⟨a,ha,b,hb,e⟩ := ex
  refine ⟨a,ha,b,hb,Walk.cons e .nil, ?_, rfl, ?_⟩
  · simp [Walk.isPath_def,e.ne]
  · intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact .inl (s ha)
    · exact .inr (t hb)

lemma trim {A B : Finset V} {a : V} (ha : a ∈ A)
    (hn : ∀ y ∈ B, ¬ G.Adj a y) (hc : (holes G A B).card ≤ B.card) :
    (holes G (A.erase a) B).card = 0 := by
  have all := star G ha (Subset.refl B) hn hc
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  rintro ⟨z,y⟩ h
  simp only [inHoles,mem_erase] at h
  exact h.2 (all z h.1.1.2 h.1.1.1 y h.1.2)

set_option maxHeartbeats 1800000 in
lemma build (fuel : ℕ) (A B S T : Finset V) (m : ℕ)
    (hf : A.card+B.card ≤ fuel) (dis : Disjoint A B)
    (s : S ⊆ A) (t : T ⊆ B) (sn : S.Nonempty) (tn : T.Nonempty)
    (hm : 1 ≤ m) (ma : m ≤ A.card) (mb : m ≤ B.card)
    (hc : (holes G A B).card + (A.card-S.card) + (B.card-T.card) ≤ min A.card B.card)
    (sp : m < min A.card B.card ∨ (holes G A B).card = 0 ∧ S = A ∧ T = B) :
    chain G A B S T m := by
  induction fuel generalizing A B S T m with
  | zero => omega
  | succ fuel ih =>
    have ps := card_pos.mpr sn
    have pt := card_pos.mpr tn
    have cs := card_le_card s
    have ct := card_le_card t
    by_cases base : m = 1
    · subst m
      apply onePair G s t sn tn
      have h : (holes G A B).card < S.card + T.card - 1 := by omega
      have h' : (holes G A B).card + 2 ≤ S.card + T.card := by omega
      obtain ⟨i,hi⟩ : ∃ i, S.card = i+1 := ⟨S.card-1,by omega⟩
      obtain ⟨l,hl⟩ : ∃ l, T.card = l+1 := ⟨T.card-1,by omega⟩
      rw [hi,hl] at h' ⊢
      nlinarith [Nat.zero_le (i*l)]
    obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
    have step (a b : V) (ha : a ∈ S) (hb : b ∈ T) (r : ready G A B a b)
        (h : (holes G A B).card < min A.card B.card ∨ ¬ G.Adj a b) :
        chain G A B S T (k+1) := by
      have ea := card_erase_add_one (s ha)
      have eb := card_erase_add_one (t hb)
      have bd := budget G (s ha) (t hb)
      try dsimp only at bd
      have cost : (holes G (A.erase a) (B.erase b)).card +
          ((A.erase a).card - (near G (A.erase a) b).card) +
          ((B.erase b).card - (near G (B.erase b) a).card) ≤
          (holes G A B).card - (if G.Adj a b then 0 else 1) := by omega
      apply wrap G dis (s ha) (t hb) ha hb
      obtain ⟨⟨y,hy,ey⟩,z,hz,ez⟩ := r
      refine ih (A.erase a) (B.erase b) (near G (A.erase a) b) (near G (B.erase b) a) k (by omega) (dis.mono (erase_subset _ _) (erase_subset _ _))
        (filter_subset _ _) (filter_subset _ _) ⟨z,mem_filter.mpr ⟨hz,ez⟩⟩
        ⟨y,mem_filter.mpr ⟨hy,ey⟩⟩ (by omega) (by omega) (by omega) ?_ ?_
      · by_cases hab : G.Adj a b
        · simp only [if_pos hab, Nat.sub_zero] at bd cost
          rcases h with hlt | hna
          · have hltA : (holes G A B).card < A.card :=
              lt_of_lt_of_le hlt (min_le_left _ _)
            have hltB : (holes G A B).card < B.card :=
              lt_of_lt_of_le hlt (min_le_right _ _)
            exact le_min (by omega) (by omega)
          · exact absurd hab hna
        · simp only [if_neg hab] at bd cost
          have hle : (holes G A B).card ≤ min A.card B.card := by omega
          have hleA : (holes G A B).card ≤ A.card := hle.trans (min_le_left _ _)
          have hleB : (holes G A B).card ≤ B.card := hle.trans (min_le_right _ _)
          exact le_min (by omega) (by omega)
      rcases sp with sp | ⟨zero,_,_⟩
      · exact .inl (by omega)
      have l := card_le_card (show near G (A.erase a) b ⊆ A.erase a from filter_subset _ _)
      have r := card_le_card (show near G (B.erase b) a ⊆ B.erase b from filter_subset _ _)
      exact .inr ⟨by omega,eq_of_subset_of_card_le (filter_subset _ _) (by omega),
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)⟩
    by_cases loose : (holes G A B).card < min A.card B.card
    · by_cases small : min A.card B.card = 2
      · have zero : (holes G A B).card = 0 := by omega
        obtain ⟨a,ha⟩ := sn
        obtain ⟨b,hb⟩ := tn
        have all (u v : V) (hu : u ∈ A) (hv : v ∈ B) : G.Adj u v := by
          by_contra bad
          have := card_pos.mpr (show (holes G A B).Nonempty from
            ⟨(u,v),(inHoles G).2 ⟨⟨hu,hv⟩,bad⟩⟩)
          omega
        obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (A.erase a).card by
          rw [card_erase_of_mem (s ha)]; omega)
        obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B.erase b).card by
          rw [card_erase_of_mem (t hb)]; omega)
        exact step a b ha hb ⟨⟨v,hv,all a v (s ha) (mem_of_mem_erase hv)⟩,
          ⟨u,hu,(all u b (mem_of_mem_erase hu) (t hb)).symm⟩⟩ (.inl loose)
      obtain ⟨a,ha,b,hb,r⟩ := chooseEnds G (by omega : 3 ≤ A.card) (by omega : 3 ≤ B.card)
        s t sn tn (by omega) (by omega) (by omega)
      exact step a b ha hb r (.inl loose)
    have eqs := eq_of_subset_of_card_le s (by omega)
    have eqt := eq_of_subset_of_card_le t (by omega)
    subst S T
    obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp (show 0 < (holes G A B).card by omega)
    obtain ⟨⟨ha,hb⟩,bad⟩ := (inHoles G).1 hab
    by_cases l : ∃ y ∈ B, G.Adj a y
    · by_cases r : ∃ z ∈ A, G.Adj b z
      · obtain ⟨y,hy,ey⟩ := l
        obtain ⟨z,hz,ez⟩ := r
        exact step a b ha hb ⟨⟨y,mem_erase.mpr ⟨by rintro rfl; contradiction,hy⟩,ey⟩,
          ⟨z,mem_erase.mpr ⟨by rintro rfl; exact bad ez.symm,hz⟩,ez⟩⟩ (.inr bad)
      push Not at r
      have zero : (holes G A (B.erase b)).card = 0 := by
        rw [← holesSwap G A (B.erase b)]
        exact trim G hb r (by rw [holesSwap G A B]; omega)
      have := card_erase_add_one hb
      obtain ⟨u,hu,v,hv,p,hp,hl,hs⟩ := ih A (B.erase b) A (B.erase b) (k+1)
        (by omega) (dis.mono_right (erase_subset _ _)) (Subset.refl _) (Subset.refl _)
        sn (card_pos.mp (by omega)) hm ma (by omega) (by omega) (.inr ⟨zero,rfl,rfl⟩)
      exact ⟨u,hu,v,mem_of_mem_erase hv,p,hp,hl,fun z hz => (hs z hz).imp_right mem_of_mem_erase⟩
    push Not at l
    have zero := trim G ha l (by omega)
    have := card_erase_add_one ha
    obtain ⟨u,hu,v,hv,p,hp,hl,hs⟩ := ih (A.erase a) B (A.erase a) B (k+1)
      (by omega) (dis.mono_left (erase_subset _ _)) (Subset.refl _) (Subset.refl _)
      (card_pos.mp (by omega)) tn hm (by omega) mb (by omega) (.inr ⟨zero,rfl,rfl⟩)
    exact ⟨u,mem_of_mem_erase hu,v,hv,p,hp,hl,fun z hz => (hs z hz).imp_left mem_of_mem_erase⟩

lemma fullRow {A B : Finset V} (h : (holes G A B).card < A.card) :
    ∃ a ∈ A, ∀ b ∈ B, G.Adj a b := by
  by_contra! bad
  have sub : A ⊆ (holes G A B).image Prod.fst := by
    intro a ha
    obtain ⟨b,hb,e⟩ := bad a ha
    exact mem_image.mpr ⟨(a,b),(inHoles G).2 ⟨⟨ha,hb⟩,e⟩,rfl⟩
  exact h.not_ge ((card_le_card sub).trans card_image_le)

lemma fixedEnds {A B : Finset V} {a b : V} {m : ℕ}
    (dis : Disjoint A B) (ha : a ∈ A) (hb : b ∈ B) (r : ready G A B a b)
    (ca : (holes G A B).card < A.card) (cb : (holes G A B).card < B.card)
    (hm : 2 ≤ m) (ma : m < A.card) (mb : m < B.card) :
    ∃ p : G.Walk a b, p.IsPath ∧ p.length + 1 = 2*m ∧
      ∀ z ∈ p.support, z ∈ A ∨ z ∈ B := by
  have bd := budget G ha hb
  try dsimp only at bd
  have := card_erase_add_one ha
  have eb := card_erase_add_one hb
  obtain ⟨⟨y,hy,ey⟩,z,hz,ez⟩ := r
  have inner := build G (A.card+B.card) (A.erase a) (B.erase b)
    (near G (A.erase a) b) (near G (B.erase b) a) (m-1) (by omega)
    (dis.mono (erase_subset _ _) (erase_subset _ _)) (filter_subset _ _) (filter_subset _ _)
    ⟨z,mem_filter.mpr ⟨hz,ez⟩⟩ ⟨y,mem_filter.mpr ⟨hy,ey⟩⟩
    (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
  obtain ⟨u,hu,v,hv,p,hp,hl,hs⟩ := wrap G dis ha hb (mem_singleton_self a)
    (mem_singleton_self b) inner
  obtain rfl := mem_singleton.mp hu
  obtain rfl := mem_singleton.mp hv
  exact ⟨p,hp,by omega,hs⟩

lemma closePath {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (e : G.Adj b a) (hl : 3 ≤ p.length + 1) : p.length + 1 ∈ G.cycleLengths := by
  refine ⟨b,p.cons e,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,?_⟩,by simp⟩
  · simpa only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_copy] using hp
  · simpa using hl

lemma alternate {W : Type} [DecidableEq W] (f : V → W) (A : Finset W)
    (cross : ∀ u v, G.Adj u v → (f u ∈ A ↔ f v ∉ A))
    {u v : V} (p : G.Walk u v) :
    2 * ((p.support.tail.map f).filter (fun z => decide (z ∈ A))).length +
      (if f u ∈ A then 1 else 0) = p.length + (if f v ∈ A then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons u w v e p ih =>
    have h := cross _ _ e
    simp only [Walk.support_cons,List.tail_cons,Walk.length_cons]
    have eq : p.support.map f = f w :: p.support.tail.map f :=
      congrArg (List.map f) p.cons_tail_support.symm
    rw [eq]
    by_cases hw : f w ∈ A
    · simp [hw,show f u ∉ A from fun hu => h.mp hu hw] at ih ⊢
      omega
    · simp [hw,h.mpr hw] at ih ⊢
      omega

lemma bound {W : Type} [DecidableEq W] (f : V → W) (inj : Function.Injective f)
    (A : Finset W) (cross : ∀ u v, G.Adj u v → (f u ∈ A ↔ f v ∉ A))
    {c : ℕ} (hc : c ∈ G.cycleLengths) : c ≤ 2*A.card ∧ ∃ k, c = 2*k := by
  obtain ⟨u,p,hp,rfl⟩ := hc
  let l := (p.support.tail.map f).filter (fun z => decide (z ∈ A))
  have eq : p.length = 2*l.length := (Nat.add_right_cancel (alternate G f A cross p)).symm
  have sub : l.toFinset ⊆ A := by
    intro z hz
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hz)).2
  have le := card_le_card sub
  have nd : l.Nodup := (hp.support_nodup.map inj).filter _
  rw [List.toFinset_card_of_nodup nd] at le
  exact ⟨by omega,l.length,eq⟩

variable [Fintype V]

lemma both (x : V) (A B : Finset V)
    (cross : ∀ u v, u ≠ x → v ≠ x → G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (dis : Disjoint A B) (xa : x ∉ A) (xb : x ∉ B)
    (tri : 3 ∈ G.cycleLengths) : (near G A x).Nonempty := by
  by_contra h
  have no (u : V) (hu : u ∈ A) (e : G.Adj x u) : False :=
    h ⟨u,mem_filter.mpr ⟨hu,e⟩⟩
  have alt : ∀ u v, G.Adj u v → (id u ∈ insert x A ↔ id v ∉ insert x A) := by
    intro u v e
    simp only [id_eq,mem_insert]
    by_cases hu : u = x
    · subst u
      exact iff_of_true (.inl rfl) (by simp [e.ne.symm,show v ∉ A from fun hv => no v hv e])
    by_cases hv : v = x
    · subst v
      simp [hu,show u ∉ A from fun ha => no u ha e.symm]
    rcases cross u v hu hv e with ⟨ua,vb⟩ | ⟨ub,va⟩
    · simp [ua,hv,Finset.disjoint_left.mp dis.symm vb]
    · simp [hu,va,Finset.disjoint_left.mp dis.symm ub]
  obtain ⟨_,k,hk⟩ := bound G id Function.injective_id (insert x A) alt tri
  omega

lemma countEdges (x : V) (A B : Finset V)
    (cross : ∀ u v, u ≠ x → v ≠ x → G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    G.edgeSet.ncard + (holes G A B).card ≤ A.card * B.card + G.degree x := by
  let E := (A ×ˢ B).filter fun p => G.Adj p.1 p.2
  let F := E.image fun p => s(p.1,p.2)
  have sub : G.edgeFinset ⊆ F ∪ G.incidenceFinset x := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have adj : G.Adj u v := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
      rw [mem_union,mem_incidenceFinset,mk'_mem_incidenceSet_iff]
      by_cases hu : u = x
      · exact .inr ⟨adj,.inl hu.symm⟩
      by_cases hv : v = x
      · exact .inr ⟨adj,.inr hv.symm⟩
      left
      rcases cross u v hu hv adj with h | ⟨ub,va⟩
      · exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr h,adj⟩,rfl⟩
      · exact mem_image.mpr ⟨(v,u),mem_filter.mpr ⟨mem_product.mpr ⟨va,ub⟩,adj.symm⟩,
          Sym2.eq_swap⟩
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_incidenceFinset_eq_degree] at h
  have le : F.card ≤ E.card := card_image_le
  have eq : E.card + (holes G A B).card = A.card * B.card := by
    unfold E holes
    rw [card_filter_add_card_filter_not,card_product]
  have ec : G.edgeSet.ncard = G.edgeFinset.card := by
    exact Set.ncard_eq_toFinset_card' G.edgeSet
  omega

lemma arithmetic (a b d e r : ℕ) (low : 2*d ≤ a+b)
    (dense : (a+b)^2+4 < 4*e) (edge : e+r ≤ a*b+d) :
    r < a ∧ r < b ∧ r+2 ≤ d := by
  zify at *
  refine ⟨?_,?_,?_⟩
  · nlinarith [sq_nonneg ((b : ℤ)-a-1)]
  · nlinarith [sq_nonneg ((a : ℤ)-b-1)]
  · nlinarith [sq_nonneg ((a : ℤ)-b)]

end E65Path

open SimpleGraph Finset E65Path

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R2.H4 := by
  classical
  intro V _ G _ x dense tri low bip c hc j hj hjc
  let X := ({x}ᶜ : Set V)
  let H := G.induce X
  obtain ⟨C⟩ := bip
  let A := univ.filter (fun u : V => ∃ h : u ∈ X, C ⟨u,h⟩ = 0)
  let B := (univ.erase x) \ A
  have xa : x ∉ A := by simp [A,X]
  have xb : x ∉ B := by simp [B]
  have dis : Disjoint A B := Finset.disjoint_sdiff
  have union : A ∪ B = univ.erase x := by
    ext u
    simp only [B,mem_union,mem_sdiff,mem_erase,mem_univ]
    grind
  have total := card_union_of_disjoint dis
  rw [union,card_erase_of_mem (mem_univ x),card_univ] at total
  have side (u : X) : u.val ∈ A ↔ C u = 0 := by
    constructor
    · intro h
      obtain ⟨_,hh⟩ := mem_filter.mp h
      obtain ⟨_,he⟩ := hh
      exact he
    · exact fun h => mem_filter.mpr ⟨mem_univ _,u.property,h⟩
  have other (u : X) : u.val ∈ B ↔ C u ≠ 0 := by
    have ne : u.val ≠ x := u.property
    simp [B,ne,side u]
  have diff (u v : X) (e : H.Adj u v) : C u ≠ C v := C.valid e
  have alt (u v : X) (e : H.Adj u v) : (u.val ∈ A ↔ v.val ∉ A) := by
    rw [side,side]
    have := diff u v e
    omega
  have alt' (u v : X) (e : H.Adj u v) : (u.val ∈ B ↔ v.val ∉ B) := by
    rw [other,other]
    have := diff u v e
    omega
  have cross (u v : V) (hu : u ≠ x) (hv : v ≠ x) (e : G.Adj u v) :
      (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
    let a : X := ⟨u,hu⟩
    let b : X := ⟨v,hv⟩
    change (a.val ∈ A ∧ b.val ∈ B) ∨ (a.val ∈ B ∧ b.val ∈ A)
    rw [side,other,other,side]
    have := diff a b e
    omega
  have ca := (bound H Subtype.val Subtype.val_injective A alt hc).1
  have cb := (bound H Subtype.val Subtype.val_injective B alt' hc).1
  rw [total] at dense
  obtain ⟨ra,rb,rd⟩ := arithmetic A.card B.card (G.degree x) G.edgeSet.ncard
    (holes G A B).card (by omega) dense (countEdges G x A B cross)
  let m := j / 2
  have hm : 2 ≤ m := by unfold m; omega
  have ma : m < A.card := by unfold m; omega
  have mb : m < B.card := by unfold m; omega
  by_cases even : j = 2*m
  · obtain ⟨a,ha,ea⟩ := fullRow G ra
    obtain ⟨b,hb,eb⟩ := fullRow G (show (holes G B A).card < B.card by
      rw [holesSwap G A B]; exact rb)
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (A.erase a).card by
      rw [card_erase_of_mem ha]; omega)
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B.erase b).card by
      rw [card_erase_of_mem hb]; omega)
    obtain ⟨p,hp,hl,_⟩ := fixedEnds G dis ha hb
      ⟨⟨v,hv,ea v (mem_of_mem_erase hv)⟩,⟨u,hu,eb u (mem_of_mem_erase hu)⟩⟩ ra rb hm ma mb
    rw [show j = p.length+1 by omega]
    exact closePath G p hp (eb a ha) (by omega)
  have sn := both G x A B cross dis xa xb tri
  have tn := both G x B A (fun u v hu hv e => (cross u v hu hv e).symm) dis.symm xb xa tri
  have cover : G.neighborFinset x ⊆ near G A x ∪ near G B x := by
    intro u hu
    have e : G.Adj x u := by simpa only [mem_neighborFinset] using hu
    have h : u ∈ A ∪ B := by rw [union]; exact mem_erase.mpr ⟨e.ne.symm,mem_univ _⟩
    exact mem_union.mpr ((mem_union.mp h).imp (fun h => mem_filter.mpr ⟨h,e⟩)
      (fun h => mem_filter.mpr ⟨h,e⟩))
  have deg := (card_le_card cover).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at deg
  obtain ⟨a,ha,b,hb,r⟩ := chooseEnds G (by omega : 3 ≤ A.card) (by omega : 3 ≤ B.card)
    (show near G A x ⊆ A from filter_subset _ _) (show near G B x ⊆ B from filter_subset _ _)
    sn tn ra rb (by omega)
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  obtain ⟨p,hp,hl,hs⟩ := fixedEnds G dis ha hb r ra rb hm ma mb
  have nx : x ∉ p.support := fun h => (hs x h).elim xa xb
  have odd : j = 2*m+1 := by unfold m at even ⊢; omega
  rw [show j = (p.cons ea).length+1 by rw [Walk.length_cons]; omega]
  exact closePath G (p.cons ea) (hp.cons nx) eb.symm (by rw [Walk.length_cons]; omega)
