-- Dedicated in honour of Brigid Hemingway - I'm sorry for not getting you the A* in maths GCSE. I hope this makes up for it.
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Reduction Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R2 of step Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3
-- Credit: @rhs1720

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R2

open SimpleGraph Finset
open scoped Classical

private def Fits (C : SimpleGraph (Fin 19)) : Prop :=
  ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
    (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
    ¬ C.Adj (f i) (f j)

private def A : Finset (Fin 19) := Finset.univ.filter (fun i : Fin 19 => i.val < 7)
private def U : Finset (Fin 19) := Aᶜ

private lemma A_card : A.card = 7 := rfl

private lemma hNA_lem (C : SimpleGraph (Fin 19))
    (hInd : ∀ I : Finset (Fin 19), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 19)))
    (hAInd : ∀ i j : Fin 19, i.val < 7 → j.val < 7 → ¬ C.Adj i j) :
    ∀ x ∈ U, 1 ≤ (A.filter (C.Adj x)).card := by
  intro x hx
  by_contra h
  have h0 : (A.filter (C.Adj x)).card = 0 := by omega
  have hEmpty : A.filter (C.Adj x) = ∅ := Finset.card_eq_zero.mp h0
  have hNoAdj : ∀ a ∈ A, ¬ C.Adj x a := by
    intro a ha
    have : a ∉ A.filter (C.Adj x) := by simp [hEmpty]
    simpa [ha] using this
  let I := insert x A
  have hIcard : I.card = 8 := by
    rw [Finset.card_insert_of_notMem, A_card]
    exact Finset.mem_compl.mp hx
  have hIIndep : C.IsIndepSet (I : Set (Fin 19)) := by
    intro u hu v hv _ hAdj
    simp only [I, Finset.mem_coe, Finset.mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact C.loopless.irrefl _ hAdj
    · exact hNoAdj v hv hAdj
    · exact hNoAdj u hu hAdj.symm
    · exact hAInd u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 hAdj
  exact hInd I hIcard hIIndep

private lemma matching_order (C : SimpleGraph (Fin 19)) (n : ℕ) (S : Finset (Fin 19))
    (hc : S.card = n)
    (uniq : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, C.Adj x y → C.Adj x z → y = z) :
    ∃ f : Fin n ↪ Fin 19, (∀ i, f i ∈ S) ∧
      ∀ i j, C.Adj (f i) (f j) → i.val / 2 = j.val / 2 := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases edge : ∃ x ∈ S, ∃ y ∈ S, C.Adj x y
    · obtain ⟨x,hx,y,hy,he⟩ := edge
      have hxy := he.ne
      let T := (S.erase x).erase y
      have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
      have c1 := Finset.card_erase_add_one hx
      have c2 := Finset.card_erase_add_one hy'
      change T.card + 1 = _ at c2
      obtain ⟨m,rfl⟩ : ∃ m, n = m + 2 := ⟨T.card,by omega⟩
      have sub : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      obtain ⟨g,hg,hpair⟩ := ih m (by omega) T (by omega)
        (fun a ha b hb c hh => uniq a (sub ha) b (sub hb) c (sub hh))
      have nx (i : Fin m) : g i ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hg i))).1
      have ny (i : Fin m) : g i ≠ y := (Finset.mem_erase.mp (hg i)).1
      have ax (i : Fin m) : ¬ C.Adj x (g i) :=
        fun h => ny i (uniq x hx _ (sub (hg i)) y hy h he)
      have ay (i : Fin m) : ¬ C.Adj y (g i) :=
        fun h => nx i (uniq y hy _ (sub (hg i)) x hx h he.symm)
      let f : Fin (m+2) → Fin 19 := Fin.cons x (Fin.cons y g)
      have hinj : Function.Injective f := by
        apply Fin.cons_injective_of_injective
        · rintro ⟨i,hi⟩
          refine Fin.cases ?_ (fun j => ?_) i hi
          · exact hxy.symm
          · exact nx j
        · exact Fin.cons_injective_of_injective (fun ⟨j,hj⟩ => ny j hj) g.injective
      refine ⟨⟨f,hinj⟩, ?_, ?_⟩
      · change ∀ i, f i ∈ S
        simpa only [f,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] using
          (show x ∈ S ∧ y ∈ S ∧ ∀ j, g j ∈ S from ⟨hx,hy,fun j => sub (hg j)⟩)
      · change ∀ i j, C.Adj (f i) (f j) → i.val / 2 = j.val / 2
        simp only [f,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ]
        refine ⟨⟨fun _ => trivial, fun _ => trivial, fun j h => (ax j h).elim⟩,
          ⟨fun _ => trivial, fun _ => trivial, fun j h => (ay j h).elim⟩, ?_⟩
        exact fun i => ⟨fun h => (ax i h.symm).elim, fun h => (ay i h.symm).elim,
          fun j h => by have := hpair i j h; omega⟩
    · let e : Fin n ≃ S := Fintype.equivOfCardEq (by simp [hc])
      exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun i => (e i).2,
        fun i j h => (edge ⟨_,(e i).2,_,(e j).2,h⟩).elim⟩

private def p_inv : Fin 10 ↪ Fin 10 :=
  ⟨![0,2,4,3,1,6,7,5,8,9], by decide⟩

private lemma matching_in_U (C : SimpleGraph (Fin 19))
    (hUniq : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, C.Adj x y → C.Adj x z → y = z) : Fits C := by
  have hUcard : U.card = 12 := by rfl
  obtain ⟨S, hS, hScard⟩ : ∃ S : Finset (Fin 19), S ⊆ U ∧ S.card = 10 := by
    exact Finset.exists_subset_card_eq (by rw [hUcard]; decide)
  obtain ⟨g, hg, hpair⟩ := matching_order C 10 S hScard
    (fun x hx y hy z hz => hUniq x (hS hx) y (hS hy) z (hS hz))
  let f : Fin 10 ↪ Fin 19 := p_inv.trans g
  refine ⟨f, ?_⟩
  intro u v huv hbit hadj
  have hdiv : (p_inv u).val / 2 = (p_inv v).val / 2 := hpair (p_inv u) (p_inv v) hadj
  clear hadj
  revert u v
  decide

private def hole (i j : Fin 10) : Bool :=
  (618970019714747783169716278 : ℕ).testBit ((min i j).val * 10 + (max i j).val)

private theorem hole_comm (i j : Fin 10) : hole i j = hole j i := by
  simp only [hole, min_comm i j, max_comm i j]

private theorem fits_of_labels (C : SimpleGraph (Fin 19)) {S : Finset (Fin 19)}
    (label : S ≃ Fin 10) (hlabel : ∀ a b : S, C.Adj a b → hole (label a) (label b) = true) :
    Fits C := by
  refine ⟨label.symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  intro i j hij hbit hadj
  have h := hlabel (label.symm i) (label.symm j) hadj
  simp only [Equiv.apply_symm_apply, hole, min_eq_left hij.le, max_eq_right hij.le, hbit] at h
  cases h

private theorem label_classes {S : Finset (Fin 19)} (hS : S.card = 10)
    {k : ℕ} (classes : Fin k → Finset (Fin 19)) (slots : Fin k → Finset (Fin 10))
    (hc : Pairwise fun i j => Disjoint (classes i) (classes j))
    (hs : Pairwise fun i j => Disjoint (slots i) (slots j))
    (hcap : ∀ i, (classes i).card ≤ (slots i).card) :
    ∃ label : S ≃ Fin 10, ∀ (i : Fin k) (v : S), v.val ∈ classes i → label v ∈ slots i := by
  classical
  have hex (i : Fin k) : Nonempty (classes i ↪ slots i) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcap i)
  let put (i : Fin k) : classes i ↪ slots i := Classical.choice (hex i)
  let touched : Set S := {v | ∃ i, v.val ∈ classes i}
  let assign (v : S) : Fin 10 :=
    if h : v ∈ touched then (put h.choose ⟨v.val, h.choose_spec⟩).val else 0
  have hpartial (i : Fin k) (v : S) (hv : v.val ∈ classes i) : assign v ∈ slots i := by
    have h : v ∈ touched := ⟨i, hv⟩
    have he : h.choose = i := by
      by_contra hn
      exact Finset.disjoint_left.mp (hc hn) h.choose_spec hv
    simp only [assign, dif_pos h]
    exact he ▸ (put h.choose ⟨v.val, h.choose_spec⟩).property
  have hput {i j : Fin k} {a : classes i} {b : classes j} (h : i = j)
      (hab : (put i a).val = (put j b).val) : a.val = b.val := by
    subst j
    exact congrArg Subtype.val ((put i).injective (Subtype.ext hab))
  have hinj : touched.InjOn assign := by
    intro a ha b hb hab
    have he : ha.choose = hb.choose := by
      by_contra hn
      exact Finset.disjoint_left.mp (hs hn)
        (hpartial ha.choose a ha.choose_spec) (hab ▸ hpartial hb.choose b hb.choose_spec)
    simp only [assign, dif_pos ha, dif_pos hb] at hab
    exact Subtype.ext (hput he hab)
  have hcard : Fintype.card S = (univ : Finset (Fin 10)).card := by
    rw [Fintype.card_coe, hS, Finset.card_univ, Fintype.card_fin]
  obtain ⟨e, he⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (f := assign) hcard
    (fun _ _ => Finset.mem_univ _) hinj
  refine ⟨e.trans ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro i v hv
  change (e v).val ∈ slots i
  rw [he v ⟨i, hv⟩]
  exact hpartial i v hv

private def cherrySlots (L R : Finset (Fin 10)) : Fin 5 → Finset (Fin 10) :=
  ![{2}, {0}, {3}, L, R]

private def validCherrySlots (L R : Finset (Fin 10)) : Prop :=
  (∀ i j, i ≠ j → Disjoint (cherrySlots L R i) (cherrySlots L R j)) ∧
  (∀ i ∈ L, hole 2 i = true) ∧
  (∀ i ∈ R, hole 0 i = true ∧ hole 3 i = true)

private lemma no_tri (C : SimpleGraph (Fin 19)) (hTri : C.CliqueFree 3)
    {u v w : Fin 19} (huv : C.Adj u v) (hvw : C.Adj v w) (hwu : C.Adj w u) : False :=
  C.isIndepSet_neighborSet_of_triangleFree hTri u huv hwu.symm hvw.ne hvw

private theorem fits_cherry (C : SimpleGraph (Fin 19))
    (hAInd : ∀ i ∈ A, ∀ j ∈ A, ¬ C.Adj i j)
    (hTri : C.CliqueFree 3)
    {x y z : Fin 19} (hx : x ∉ A) (hy : y ∉ A) (hz : z ∉ A)
    (hyz : y ≠ z) (hxy : C.Adj x y) (hxz : C.Adj x z)
    (L R : Finset (Fin 10)) (hslots : validCherrySlots L R)
    (hleft : (A.filter (C.Adj x)).card ≤ L.card)
    (hright : (A.filter (fun a => C.Adj y a ∨ C.Adj z a)).card ≤ R.card) : Fits C := by
  let NX := A.filter (C.Adj x)
  let NYZ := A.filter (fun a => C.Adj y a ∨ C.Adj z a)
  have hNX_NYZ : Disjoint NX NYZ := by
    rw [Finset.disjoint_left]
    intro a ha hya
    have ha' : a ∈ A ∧ C.Adj x a := Finset.mem_filter.mp ha
    have hya' : a ∈ A ∧ (C.Adj y a ∨ C.Adj z a) := Finset.mem_filter.mp hya
    rcases hya'.2 with hy_a | hz_a
    · exact no_tri C hTri hxy hy_a ha'.2.symm
    · exact no_tri C hTri hxz hz_a ha'.2.symm
  have hxy_ne : x ≠ y := hxy.ne
  have hxz_ne : x ≠ z := hxz.ne
  let S := insert x (insert y (insert z A))
  have hS : S.card = 10 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, A_card]
    · exact hz
    · rw [Finset.mem_insert]; push Not; exact ⟨hyz, hy⟩
    · rw [Finset.mem_insert, Finset.mem_insert]; push Not; exact ⟨hxy_ne, hxz_ne, hx⟩
  let classes : Fin 5 → Finset (Fin 19) := ![{x}, {y}, {z}, NX, NYZ]
  have subNX : NX ⊆ A := Finset.filter_subset _ _
  have subNYZ : NYZ ⊆ A := Finset.filter_subset _ _
  have hdis : Pairwise (fun i j => Disjoint (classes i) (classes j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro a ha hb
    fin_cases i <;> fin_cases j <;> simp [classes] at ha hb <;> try contradiction
    · exact hxy_ne (ha.symm.trans hb)
    · exact hxz_ne (ha.symm.trans hb)
    · exact hx (ha.symm ▸ subNX hb)
    · exact hx (ha.symm ▸ subNYZ hb)
    · exact hxy_ne.symm (ha.symm.trans hb)
    · exact hyz (ha.symm.trans hb)
    · exact hy (ha.symm ▸ subNX hb)
    · exact hy (ha.symm ▸ subNYZ hb)
    · exact hxz_ne.symm (ha.symm.trans hb)
    · exact hyz.symm (ha.symm.trans hb)
    · exact hz (ha.symm ▸ subNX hb)
    · exact hz (ha.symm ▸ subNYZ hb)
    · exact hx (hb.symm ▸ subNX ha)
    · exact hy (hb.symm ▸ subNX ha)
    · exact hz (hb.symm ▸ subNX ha)
    · exact Finset.disjoint_left.mp hNX_NYZ ha hb
    · exact hx (hb.symm ▸ subNYZ ha)
    · exact hy (hb.symm ▸ subNYZ ha)
    · exact hz (hb.symm ▸ subNYZ ha)
    · exact Finset.disjoint_left.mp hNX_NYZ.symm ha hb
  have hcap (i : Fin 5) : (classes i).card ≤ (cherrySlots L R i).card := by
    fin_cases i
    · exact (Finset.card_singleton x).le.trans (Finset.card_singleton 2).symm.le
    · exact (Finset.card_singleton y).le.trans (Finset.card_singleton 0).symm.le
    · exact (Finset.card_singleton z).le.trans (Finset.card_singleton 3).symm.le
    · exact hleft
    · exact hright
  obtain ⟨label, hl⟩ := label_classes hS classes (cherrySlots L R) hdis hslots.1 hcap
  have hxS : x ∈ S := Finset.mem_insert_self x _
  have hyS : y ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self y _)
  have hzS : z ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self z _))
  have hlx : label ⟨x, hxS⟩ = 2 := by
    have := hl 0 ⟨x, hxS⟩ (Finset.mem_singleton_self x)
    exact Finset.mem_singleton.mp this
  have hly : label ⟨y, hyS⟩ = 0 := by
    have := hl 1 ⟨y, hyS⟩ (Finset.mem_singleton_self y)
    exact Finset.mem_singleton.mp this
  have hlz : label ⟨z, hzS⟩ = 3 := by
    have := hl 2 ⟨z, hzS⟩ (Finset.mem_singleton_self z)
    exact Finset.mem_singleton.mp this
  have hlNX : ∀ v : S, v.val ∈ NX → label v ∈ L := by
    intro v hv
    exact hl 3 v hv
  have hlNYZ : ∀ v : S, v.val ∈ NYZ → label v ∈ R := by
    intro v hv
    exact hl 4 v hv
  apply fits_of_labels C label
  intro a b hab
  have h_a : a.val = x ∨ a.val = y ∨ a.val = z ∨ a.val ∈ A := by
    have : a.val ∈ S := a.2
    simp only [S, Finset.mem_insert] at this
    exact this
  have h_b : b.val = x ∨ b.val = y ∨ b.val = z ∨ b.val ∈ A := by
    have : b.val ∈ S := b.2
    simp only [S, Finset.mem_insert] at this
    exact this
  rcases h_a with ha_x | ha_y | ha_z | ha_A <;> rcases h_b with hb_x | hb_y | hb_z | hb_A
  · rw [ha_x, hb_x] at hab; exact (C.loopless.irrefl x hab).elim
  · have l_a : label a = 2 := by have : a = ⟨x, hxS⟩ := Subtype.ext ha_x; rw [this, hlx]
    have l_b : label b = 0 := by have : b = ⟨y, hyS⟩ := Subtype.ext hb_y; rw [this, hly]
    rw [l_a, l_b]; decide
  · have l_a : label a = 2 := by have : a = ⟨x, hxS⟩ := Subtype.ext ha_x; rw [this, hlx]
    have l_b : label b = 3 := by have : b = ⟨z, hzS⟩ := Subtype.ext hb_z; rw [this, hlz]
    rw [l_a, l_b]; decide
  · have l_a : label a = 2 := by have : a = ⟨x, hxS⟩ := Subtype.ext ha_x; rw [this, hlx]
    rw [l_a]
    have : b.val ∈ NX := Finset.mem_filter.mpr ⟨hb_A, ha_x.symm ▸ hab⟩
    exact hslots.2.1 _ (hlNX b this)
  · have l_a : label a = 0 := by have : a = ⟨y, hyS⟩ := Subtype.ext ha_y; rw [this, hly]
    have l_b : label b = 2 := by have : b = ⟨x, hxS⟩ := Subtype.ext hb_x; rw [this, hlx]
    rw [l_a, l_b]; decide
  · rw [ha_y, hb_y] at hab; exact (C.loopless.irrefl y hab).elim
  · exact (no_tri C hTri hxy (ha_y.symm ▸ hb_z.symm ▸ hab) hxz.symm).elim
  · have l_a : label a = 0 := by have : a = ⟨y, hyS⟩ := Subtype.ext ha_y; rw [this, hly]
    rw [l_a]
    have : b.val ∈ NYZ := Finset.mem_filter.mpr ⟨hb_A, Or.inl (ha_y.symm ▸ hab)⟩
    exact (hslots.2.2 _ (hlNYZ b this)).1
  · have l_a : label a = 3 := by have : a = ⟨z, hzS⟩ := Subtype.ext ha_z; rw [this, hlz]
    have l_b : label b = 2 := by have : b = ⟨x, hxS⟩ := Subtype.ext hb_x; rw [this, hlx]
    rw [l_a, l_b]; decide
  · exact (no_tri C hTri hxz (ha_z.symm ▸ hb_y.symm ▸ hab) hxy.symm).elim
  · rw [ha_z, hb_z] at hab; exact (C.loopless.irrefl z hab).elim
  · have l_a : label a = 3 := by have : a = ⟨z, hzS⟩ := Subtype.ext ha_z; rw [this, hlz]
    rw [l_a]
    have : b.val ∈ NYZ := Finset.mem_filter.mpr ⟨hb_A, Or.inr (ha_z.symm ▸ hab)⟩
    exact (hslots.2.2 _ (hlNYZ b this)).2
  · have l_b : label b = 2 := by have : b = ⟨x, hxS⟩ := Subtype.ext hb_x; rw [this, hlx]
    rw [l_b, hole_comm]
    have : a.val ∈ NX := Finset.mem_filter.mpr ⟨ha_A, hb_x.symm ▸ hab.symm⟩
    exact hslots.2.1 _ (hlNX a this)
  · have l_b : label b = 0 := by have : b = ⟨y, hyS⟩ := Subtype.ext hb_y; rw [this, hly]
    rw [l_b, hole_comm]
    have : a.val ∈ NYZ := Finset.mem_filter.mpr ⟨ha_A, Or.inl (hb_y.symm ▸ hab.symm)⟩
    exact (hslots.2.2 _ (hlNYZ a this)).1
  · have l_b : label b = 3 := by have : b = ⟨z, hzS⟩ := Subtype.ext hb_z; rw [this, hlz]
    rw [l_b, hole_comm]
    have : a.val ∈ NYZ := Finset.mem_filter.mpr ⟨ha_A, Or.inr (hb_z.symm ▸ hab.symm)⟩
    exact (hslots.2.2 _ (hlNYZ a this)).2
  · exact (hAInd a.val ha_A b.val hb_A hab).elim

private lemma valid_cherry_slots_1 : validCherrySlots {7} {1, 4, 5} := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij; revert hij; fin_cases i <;> fin_cases j <;> decide
  · intro i hi; simp only [Finset.mem_singleton] at hi; subst hi; decide
  · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> decide

private lemma valid_cherry_slots_2 : validCherrySlots {1, 7} {4, 5} := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij; revert hij; fin_cases i <;> fin_cases j <;> decide
  · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> decide
  · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> decide

private lemma hCherryCov_lem (C : SimpleGraph (Fin 19))
    (hTri : C.CliqueFree 3)
    (hAInd : ∀ i j : Fin 19, i.val < 7 → j.val < 7 → ¬ C.Adj i j)
    (hNoFits : ¬ Fits C) :
    ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, y ≠ z → C.Adj x y → C.Adj x z →
      (2 ≤ (A.filter (C.Adj x)).card ∨ 4 ≤ (A.filter (fun a => C.Adj y a ∨ C.Adj z a)).card) ∧
      (3 ≤ (A.filter (C.Adj x)).card ∨ 3 ≤ (A.filter (fun a => C.Adj y a ∨ C.Adj z a)).card) := by
  intro x hx y hy z hz hyz hxy hxz
  have hAInd' : ∀ i ∈ A, ∀ j ∈ A, ¬ C.Adj i j := fun i hi j hj => by
    have hi' : i.val < 7 := (Finset.mem_filter.mp (show i ∈ Finset.univ.filter _ from hi)).2
    have hj' : j.val < 7 := (Finset.mem_filter.mp (show j ∈ Finset.univ.filter _ from hj)).2
    exact hAInd i j hi' hj'
  have hx_not : x ∉ A := Finset.mem_compl.mp hx
  have hy_not : y ∉ A := Finset.mem_compl.mp hy
  have hz_not : z ∉ A := Finset.mem_compl.mp hz
  constructor
  · by_contra h
    push Not at h
    have hleft : (A.filter (C.Adj x)).card ≤ ({7} : Finset (Fin 10)).card := by
      have : ({7} : Finset (Fin 10)).card = 1 := by decide
      omega
    have hright : (A.filter (fun a => C.Adj y a ∨ C.Adj z a)).card ≤ ({1, 4, 5} : Finset (Fin 10)).card := by
      have : ({1, 4, 5} : Finset (Fin 10)).card = 3 := by decide
      omega
    exact hNoFits (fits_cherry C hAInd' hTri hx_not hy_not hz_not hyz hxy hxz {7} {1, 4, 5} valid_cherry_slots_1 hleft hright)
  · by_contra h
    push Not at h
    have hleft : (A.filter (C.Adj x)).card ≤ ({1, 7} : Finset (Fin 10)).card := by
      have : ({1, 7} : Finset (Fin 10)).card = 2 := by decide
      omega
    have hright : (A.filter (fun a => C.Adj y a ∨ C.Adj z a)).card ≤ ({4, 5} : Finset (Fin 10)).card := by
      have : ({4, 5} : Finset (Fin 10)).card = 2 := by decide
      omega
    exact hNoFits (fits_cherry C hAInd' hTri hx_not hy_not hz_not hyz hxy hxz {1, 7} {4, 5} valid_cherry_slots_2 hleft hright)

private lemma hCherry_lem (C : SimpleGraph (Fin 19))
    (hNoFits : ¬ Fits C) :
    ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧ C.Adj x y ∧ C.Adj x z := by
  by_contra h
  push Not at h
  have hUniq : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, C.Adj x y → C.Adj x z → y = z := by
    intro x hx y hy z hz hxy hxz
    by_contra hyz
    exact h x hx y hy z hz hyz hxy hxz
  exact hNoFits (matching_in_U C hUniq)

def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 19),
    C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    (∀ I : Finset (Fin 19), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 7 → j.val < 7 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 7 ≤ i.val → i.val < 11 → 7 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →
    (∀ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, 1 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (C.Adj x)).card) →
    (∃ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∃ y ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∃ z ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, y ≠ z ∧ C.Adj x y ∧ C.Adj x z) →
    (∀ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∀ y ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∀ z ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, y ≠ z → C.Adj x y → C.Adj x z → (2 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (C.Adj x)).card ∨ 4 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (fun a => C.Adj y a ∨ C.Adj z a)).card) ∧ (3 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (C.Adj x)).card ∨ 3 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (fun a => C.Adj y a ∨ C.Adj z a)).card)) →
    (∃ v, C.degree v = 7) →
    (∃ B : Finset (Fin 19), B.card = 5 ∧ (∀ b ∈ B, 7 ≤ b.val) ∧ C.IsIndepSet (B : Set (Fin 19))) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 19),
    C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    (∀ I : Finset (Fin 19), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 7 → j.val < 7 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 7 ≤ i.val → i.val < 11 → 7 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →
    (∀ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, 1 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (C.Adj x)).card) →
    (∃ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∃ y ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∃ z ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, y ≠ z ∧ C.Adj x y ∧ C.Adj x z) →
    (∀ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∀ y ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∀ z ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, y ≠ z → C.Adj x y → C.Adj x z → (2 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (C.Adj x)).card ∨ 4 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (fun a => C.Adj y a ∨ C.Adj z a)).card) ∧ (3 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (C.Adj x)).card ∨ 3 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (fun a => C.Adj y a ∨ C.Adj z a)).card)) →
    (∃ v, C.degree v = 7) →
    (¬ ∃ B : Finset (Fin 19), B.card = 5 ∧ (∀ b ∈ B, 7 ≤ b.val) ∧ C.IsIndepSet (B : Set (Fin 19))) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 19),
    C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    (∀ I : Finset (Fin 19), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 7 → j.val < 7 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 7 ≤ i.val → i.val < 11 → 7 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →
    (∀ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, 1 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (C.Adj x)).card) →
    (∃ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∃ y ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∃ z ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, y ≠ z ∧ C.Adj x y ∧ C.Adj x z) →
    (∀ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∀ y ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∀ z ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, y ≠ z → C.Adj x y → C.Adj x z → (2 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (C.Adj x)).card ∨ 4 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (fun a => C.Adj y a ∨ C.Adj z a)).card) ∧ (3 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (C.Adj x)).card ∨ 3 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (fun a => C.Adj y a ∨ C.Adj z a)).card)) →
    (∀ v, C.degree v ≤ 6) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 C hTri hDeg hInd hAInd hBInd
  by_cases hFits : Fits C
  · exact hFits
  · have hNA := hNA_lem C hInd hAInd
    have hCherry := hCherry_lem C hFits
    have hCherryCov := hCherryCov_lem C hTri hAInd hFits
    by_cases hDeg7 : ∃ v, C.degree v = 7
    · by_cases hB : ∃ B : Finset (Fin 19), B.card = 5 ∧ (∀ b ∈ B, 7 ≤ b.val) ∧ C.IsIndepSet (B : Set (Fin 19))
      · exact h1 C hTri hDeg hInd hAInd hBInd hNA hCherry hCherryCov hDeg7 hB
      · exact h2 C hTri hDeg hInd hAInd hBInd hNA hCherry hCherryCov hDeg7 hB
    · push Not at hDeg7
      have hDeg6 : ∀ v, C.degree v ≤ 6 := fun v => by
        have h1 := hDeg v
        have h2 := hDeg7 v
        omega
      exact h3 C hTri hDeg hInd hAInd hBInd hNA hCherry hCherryCov hDeg6

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R2
