import OMAReductions.R_mo_444983_R1
open scoped BigOperators

noncomputable section
open Finset
open scoped BigOperators
namespace Dec02Young

variable {Y : Type} (up down : Y → Finset Y)

private def walk (atStep : Y → Finset Y) : ℕ → Y → ℕ
  | 0, _ => 1
  | k+1, x => ∑ y ∈ atStep x, walk atStep k y

private def op (nbr : Y → Finset Y) (f : Y → ℕ) (x : Y) := ∑ y ∈ nbr x, f y

private theorem updown (hcomm : ∀ f : Y → ℕ, ∀ x,
    op up (op down f) x = f x + op down (op up f) x)
    (hdeg : ∀ x, (up x).card = (down x).card+1) (j : ℕ) (x : Y) :
    op up (walk down j) x = walk down (j+1) x + walk down j x + j*walk down (j-1) x := by
  induction j generalizing x with
  | zero => simp [op,walk,hdeg]
  | succ j ih =>
    change op up (op down (walk down j)) x = _
    rw [hcomm]
    have he : op down (op up (walk down j)) x =
        walk down (j+2) x + walk down (j+1) x + j*walk down (j-1+1) x := by
      change (∑ y ∈ down x, op up (walk down j) y) = _
      simp_rw [ih,Finset.sum_add_distrib,← Finset.mul_sum]
      rfl
    rw [he]
    cases j <;> simp only [Nat.succ_eq_add_one,Nat.zero_mul,add_zero,Nat.add_sub_cancel] <;> ring

end Dec02Young
end

noncomputable section
open Finset YoungDiagram
open scoped BigOperators
namespace Dec02Young

private def step (a b : YoungDiagram) : Prop := a ≤ b ∧ b.cells.card = a.cells.card+1

private theorem colrow_bound (a : YoungDiagram) {x y : ℕ} (h : (x,y) ∈ a) :
    x<a.cells.card ∧ y<a.cells.card := by
  have hy : (x,0) ∈ a := a.up_left_mem le_rfl (Nat.zero_le _) h
  have hx : (0,y) ∈ a := a.up_left_mem (Nat.zero_le _) le_rfl h
  have hcs : (a.col 0).card ≤ a.cells.card := Finset.card_le_card ((filter_subset _ a.cells) : a.col 0 ⊆ a.cells)
  have hrs : (a.row 0).card ≤ a.cells.card := Finset.card_le_card ((filter_subset _ a.cells) : a.row 0 ⊆ a.cells)
  rw [←colLen_eq_card] at hcs
  rw [←rowLen_eq_card] at hrs
  exact ⟨lt_of_lt_of_le (mem_iff_lt_colLen.mp hy) hcs,lt_of_lt_of_le (mem_iff_lt_rowLen.mp hx) hrs⟩

private def box (n : ℕ) := Finset.range n ×ˢ Finset.range n
private theorem cells_box (a : YoungDiagram) {n : ℕ} (hn : a.cells.card ≤ n) : a.cells ⊆ box n := by
  rintro ⟨x,y⟩ hx
  obtain ⟨h1,h2⟩ := colrow_bound a hx
  simpa [box] using And.intro (lt_of_lt_of_le h1 hn) (lt_of_lt_of_le h2 hn)

private theorem finite_le (n : ℕ) : {a : YoungDiagram | a.cells.card ≤ n}.Finite := by
  apply Set.Finite.of_injOn (f := YoungDiagram.cells)
      (t := ((box n).powerset : Set (Finset (ℕ×ℕ))))
  · intro a ha
    exact Finset.mem_powerset.mpr (cells_box a ha)
  · intro a _ b _ he
    exact YoungDiagram.ext he
  · exact Finset.finite_toSet _

private theorem step_up_finite (a : YoungDiagram) : {b | step a b}.Finite :=
  (finite_le (a.cells.card+1)).subset fun b hb => (show step a b from hb).2.le

private theorem step_down_finite (b : YoungDiagram) : {a | step a b}.Finite :=
  (finite_le b.cells.card).subset fun a ha => Finset.card_le_card (cells_subset_iff.mpr (show step a b from ha).1)

private def upper (a : YoungDiagram) := (step_up_finite a).toFinset
private def lower (a : YoungDiagram) := (step_down_finite a).toFinset

@[simp] private theorem mem_upper {a b : YoungDiagram} : b ∈ upper a ↔ step a b := by simp [upper]
@[simp] private theorem mem_lower {a b : YoungDiagram} : a ∈ lower b ↔ step a b := by simp [lower]

private theorem one_cell {a b : YoungDiagram} (h : step a b) : ∃ t, t ∉ a ∧ b.cells = insert t a.cells := by
  classical
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp (show (b.cells \ a.cells).card = 1 by
      rw [Finset.card_sdiff_of_subset (cells_subset_iff.mpr h.1),h.2,Nat.add_sub_cancel_left])
  have hm : t ∈ b.cells \ a.cells := by simp [ht]
  refine ⟨t,(Finset.mem_sdiff.mp hm).2,?_⟩
  rw [← Finset.sdiff_union_of_subset (cells_subset_iff.mpr h.1),ht]
  simp

private theorem offdiag {a b c : YoungDiagram} (hb : step a b) (hc : step c b) (hne : a ≠ c) :
    step (a⊓c) a ∧ step (a⊓c) c ∧ b = a⊔c := by
  have hr : a.cells.card = c.cells.card := by have := hb.2;have := hc.2;omega
  have hj : a ⊔ c ≤ b := sup_le hb.1 hc.1
  have hlt : a < a⊔c := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro he
    have he' : c ≤ a := by rw [he]; exact le_sup_right
    exact hne (YoungDiagram.ext ((Finset.eq_of_subset_of_card_le (cells_subset_iff.mpr he') (by omega)).symm))
  have hs := Finset.card_lt_card (cells_ssubset_iff.mpr hlt)
  have hle := Finset.card_le_card (cells_subset_iff.mpr hj)
  have hc' := hb.2
  have hsb : (a⊔c).cells.card = b.cells.card := by omega
  have eq : a⊔c=b := YoungDiagram.ext (Finset.eq_of_subset_of_card_le (cells_subset_iff.mpr hj) hsb.ge)
  have hv := Finset.card_union_add_card_inter a.cells c.cells
  rw [← cells_sup,← cells_inf,eq] at hv
  exact ⟨⟨inf_le_left,by omega⟩,⟨inf_le_right,by omega⟩,eq.symm⟩

end Dec02Young
end

noncomputable section
open Finset YoungDiagram
open scoped BigOperators
namespace Dec02Young

private def cuts (a : YoungDiagram) (i : ℕ) := a.rowLen (i+1) < a.rowLen i
private def tops (a : YoungDiagram) (i : ℕ) := ∀ j, j+1=i → cuts a j

private def addAt (a : YoungDiagram) (i : ℕ) (h : tops a i) : YoungDiagram where
  cells := insert (i,a.rowLen i) a.cells
  isLowerSet := by
    rintro ⟨r,s⟩ ⟨x,y⟩ hl hr
    simp only [Finset.mem_coe,Finset.mem_insert] at hr ⊢
    rcases hr with he | hm
    · injection he with eri ers
      subst r; subst s
      obtain ⟨hx,hy⟩ := Prod.mk_le_mk.mp hl
      by_cases he : x=i
      · subst x
        rcases hy.eq_or_lt with he | hlt
        · exact Or.inl (Prod.ext rfl he)
        · exact Or.inr (mem_iff_lt_rowLen.mpr hlt)
      · right
        have hi : i-1+1=i := by omega
        have hcut := h (i-1) hi
        unfold cuts at hcut; rw [hi] at hcut
        exact mem_iff_lt_rowLen.mpr (hy.trans_lt (hcut.trans_le (a.rowLen_anti x (i-1) (by omega))))
    · exact Or.inr (a.isLowerSet hl hm)

private def delAt (a : YoungDiagram) (i : ℕ) (h : cuts a i) : YoungDiagram where
  cells := a.cells.erase (i,a.rowLen i-1)
  isLowerSet := by
    rintro ⟨r,s⟩ ⟨x,y⟩ hl hr
    simp only [Finset.mem_coe,Finset.mem_erase,ne_eq] at hr ⊢
    refine ⟨?_,a.isLowerSet hl hr.2⟩
    intro he
    injection he with hxi hyi
    subst x; subst y
    obtain ⟨h1,h2⟩ := Prod.mk_le_mk.mp hl
    have hs := mem_iff_lt_rowLen.mp (show (r,s) ∈ a from hr.2)
    by_cases hr' : r=i
    · subst r
      have he' : s = a.rowLen i-1 := by omega
      exact hr.1 (Prod.ext rfl he')
    · have hlt : i+1 ≤ r := by omega
      have hlen := a.rowLen_anti _ _ hlt
      unfold cuts at h
      omega

private theorem addAt_step (a : YoungDiagram) (i : ℕ) (h : tops a i) : step a (addAt a i h) := by
  refine ⟨cells_subset_iff.mp (Finset.subset_insert _ _),?_⟩
  exact Finset.card_insert_of_notMem (fun hd => (lt_irrefl _) (mem_iff_lt_rowLen.mp hd))

private theorem delAt_step (a : YoungDiagram) (i : ℕ) (h : cuts a i) : step (delAt a i h) a := by
  refine ⟨cells_subset_iff.mp (Finset.erase_subset _ _),?_⟩
  symm
  apply Finset.card_erase_add_one
  apply mem_iff_lt_rowLen.mpr
  unfold cuts at h
  omega

private theorem upper_repr {a b : YoungDiagram} (hb : step a b) : ∃ i, ∃ h : tops a i, b = addAt a i h := by
  obtain ⟨⟨i,j⟩,hna,hcells⟩ := one_cell hb
  have him : (i,j) ∈ b := by change (i,j) ∈ b.cells; rw [hcells]; exact Finset.mem_insert_self _ _
  have oldCell (x y : ℕ) (h : (x,y) ∈ b) (hne : (x,y) ≠ (i,j)) : (x,y) ∈ a := by
    change (x,y) ∈ b.cells at h
    rw [hcells,Finset.mem_insert] at h
    exact h.resolve_left hne
  have jeq : j=a.rowLen i := by
    have hnlt : ¬ j < a.rowLen i := mt mem_iff_lt_rowLen.mpr hna
    by_contra he
    have hm : (i,a.rowLen i) ∈ b := b.up_left_mem le_rfl (by omega) him
    exact (lt_irrefl _) (mem_iff_lt_rowLen.mp (oldCell _ _ hm (fun h => he (congrArg Prod.snd h).symm)))
  subst j
  refine ⟨i,?_,YoungDiagram.ext hcells⟩
  intro x hx
  subst i
  have hm := b.up_left_mem (Nat.le_succ x) le_rfl him
  exact mem_iff_lt_rowLen.mp (oldCell _ _ hm (fun h => by have := congrArg Prod.fst h; simp at this))

private theorem lower_repr {a b : YoungDiagram} (hb : step b a) : ∃ i, ∃ h : cuts a i, b = delAt a i h := by
  obtain ⟨⟨i,j⟩,hnb,hcells⟩ := one_cell hb
  have him : (i,j) ∈ a := by change (i,j) ∈ a.cells; rw [hcells]; exact Finset.mem_insert_self _ _
  have oldCell (x y : ℕ) (h : (x,y) ∈ a) (hne : (x,y) ≠ (i,j)) : (x,y) ∈ b := by
    change (x,y) ∈ a.cells at h
    rw [hcells,Finset.mem_insert] at h
    exact h.resolve_left hne
  have jeq : j+1 = a.rowLen i := by
    have hj := mem_iff_lt_rowLen.mp him
    by_contra he
    have hm : (i,j+1) ∈ a := mem_iff_lt_rowLen.mpr (by omega)
    exact hnb (b.up_left_mem le_rfl (Nat.le_succ _) (oldCell _ _ hm (by simp)))
  have cut : cuts a i := by
    unfold cuts
    by_contra! h
    have hm : (i+1,j) ∈ a := mem_iff_lt_rowLen.mpr (by omega)
    exact hnb (b.up_left_mem (Nat.le_succ _) le_rfl (oldCell _ _ hm (by simp)))
  have hsub : a.rowLen i-1=j := by omega
  refine ⟨i,cut,YoungDiagram.ext ?_⟩
  change b.cells = a.cells.erase (i,a.rowLen i-1)
  rw [hsub,hcells,Finset.erase_insert (show (i,j) ∉ b.cells from hnb)]

end Dec02Young
end

noncomputable section
open Finset YoungDiagram
open scoped BigOperators
namespace Dec02Young
local instance : DecidableEq YoungDiagram := Classical.decEq _

private theorem cut_top {a : YoungDiagram} {i : ℕ} (h : cuts a i) : tops a (i+1) := by
  intro j hj
  have e : j=i := by omega
  subst j
  exact h

private theorem addAt_inj {a : YoungDiagram} {i j : ℕ} {hi : tops a i} {hj : tops a j}
    (he : addAt a i hi = addAt a j hj) : i=j := by
  have hm : (i,a.rowLen i) ∈ (addAt a i hi).cells := by simp [addAt]
  rw [he] at hm
  change (i,a.rowLen i) ∈ insert (j,a.rowLen j) a.cells at hm
  rcases Finset.mem_insert.mp hm with he | hm
  · exact congrArg Prod.fst he
  · exact ((lt_irrefl _) (mem_iff_lt_rowLen.mp hm)).elim

private theorem delAt_inj {a : YoungDiagram} {i j : ℕ} {hi : cuts a i} {hj : cuts a j}
    (he : delAt a i hi = delAt a j hj) : i=j := by
  by_contra hn
  have hm : (i,a.rowLen i-1) ∈ (delAt a j hj).cells := by
    change (i,a.rowLen i-1) ∈ a.cells.erase (j,a.rowLen j-1)
    refine Finset.mem_erase.mpr ⟨fun he => hn (congrArg Prod.fst he),?_⟩
    apply mem_iff_lt_rowLen.mpr
    unfold cuts at hi
    omega
  rw [←he] at hm
  exact (Finset.notMem_erase _ _) hm

private theorem gDeg (a : YoungDiagram) : (upper a).card = (lower a).card+1 := by
  classical
  let ht : tops a 0 := fun j e => by omega
  let t := addAt a 0 ht
  have htm : t ∈ upper a := mem_upper.mpr (addAt_step _ _ _)
  have get (b : YoungDiagram) (hb : b ∈ lower a) := lower_repr (mem_lower.mp hb)
  let row (b : YoungDiagram) (hb : b ∈ lower a) := (get b hb).choose
  have rowQ (b : YoungDiagram) (hb : b ∈ lower a) : ∃ h : cuts a (row b hb), b = delAt a (row b hb) h := (get b hb).choose_spec
  let f (b : YoungDiagram) (hb : b ∈ lower a) := addAt a (row b hb+1) (cut_top (rowQ b hb).choose)
  have eqCard : (lower a).card = ((upper a).erase t).card := by
    refine Finset.card_bij f ?_ ?_ ?_
    · intro b hb
      refine Finset.mem_erase.mpr ⟨?_,mem_upper.mpr (addAt_step _ _ _)⟩
      intro e
      have hf : row b hb+1=0 := addAt_inj e
      omega
    · intro b hb c hc e
      have he : row b hb = row c hc := Nat.succ.inj (addAt_inj e)
      obtain ⟨h1,bEq⟩ := rowQ b hb
      obtain ⟨h2,cEq⟩ := rowQ c hc
      rw [bEq,cEq]
      congr 1
    · intro c hc
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hc
      obtain ⟨j,hj,hc⟩ := upper_repr (mem_upper.mp hm)
      have hn : j ≠ 0 := by
        intro e
        subst j
        apply hne
        exact hc
      obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
      let b := delAt a i (hj _ rfl)
      have hb : b ∈ lower a := mem_lower.mpr (delAt_step _ _ _)
      refine ⟨b,hb,?_⟩
      have hi : row b hb = i := delAt_inj (rowQ b hb).choose_spec.symm
      rw [hc]
      change addAt a (row b hb+1) _ = addAt a (i+1) _
      congr 2
  rw [eqCard,Finset.card_erase_add_one htm]

private theorem hasLower (a : YoungDiagram) (h : 0 < a.cells.card) : ∃ b ∈ lower a, True := by
  obtain ⟨⟨r,s⟩,hm⟩ := Finset.card_pos.mp h
  have hr0 : 0 < a.rowLen 0 := mem_iff_lt_rowLen.mp (a.up_left_mem (Nat.zero_le r) (Nat.zero_le s) hm)
  have ex : ∃ j, a.rowLen j = 0 := by
    refine ⟨a.cells.card,Nat.eq_zero_of_not_pos fun p => ?_⟩
    have hm : (a.cells.card,0) ∈ a := mem_iff_lt_rowLen.mpr p
    have hb := colrow_bound a hm
    exact (lt_irrefl _) hb.1
  let j := Nat.find ex
  have hj : a.rowLen j = 0 := Nat.find_spec ex
  have hjp : 0 < j := by
    by_contra! hle
    have eq : j=0 := by omega
    rw [eq] at hj
    omega
  have hi : j-1+1=j := by omega
  have hc : cuts a (j-1) := by
    unfold cuts
    rw [hi,hj]
    exact Nat.pos_of_ne_zero (Nat.find_min ex (show j-1 < j by omega))
  exact ⟨delAt a (j-1) hc,mem_lower.mpr (delAt_step _ _ _),trivial⟩

end Dec02Young
end

noncomputable section
open Finset YoungDiagram
open scoped BigOperators
namespace Dec02Young
local instance : DecidableEq YoungDiagram := Classical.decEq _

private theorem offdiag_rev {a b d : YoungDiagram} (ha : step d a) (hb : step d b) (hne : a ≠ b) :
    step a (a⊔b) ∧ step b (a⊔b) ∧ d = a⊓b := by
  have hr : a.cells.card = b.cells.card := by rw [ha.2,hb.2]
  have hj : d ≤ a⊓b := le_inf ha.1 hb.1
  have hlt : a⊓b < a := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have he' : a ≤ b := by rw [←he]; exact inf_le_right
    exact hne (YoungDiagram.ext (Finset.eq_of_subset_of_card_le (cells_subset_iff.mpr he') (by omega)))
  have hs := Finset.card_lt_card (cells_ssubset_iff.mpr hlt)
  have hle := Finset.card_le_card (cells_subset_iff.mpr hj)
  have hc' := ha.2
  have eq : d=a⊓b := YoungDiagram.ext (Finset.eq_of_subset_of_card_le (cells_subset_iff.mpr hj) (by omega))
  have hv := Finset.card_union_add_card_inter a.cells b.cells
  rw [← cells_sup,← cells_inf,←eq] at hv
  exact ⟨⟨le_sup_left,by omega⟩,⟨le_sup_right,by omega⟩,eq⟩

private theorem cancel_offdiag (f : YoungDiagram → ℕ) (a : YoungDiagram) :
    (∑ b ∈ upper a, ∑ c ∈ (lower b).erase a, f c) =
      (∑ b ∈ lower a, ∑ c ∈ (upper b).erase a, f c) := by
  classical
  rw [Finset.sum_sigma' (upper a) (fun b => (lower b).erase a) (fun _ c => f c),
    Finset.sum_sigma' (lower a) (fun b => (upper b).erase a) (fun _ c => f c)]
  refine Finset.sum_bij' (fun c _ => ⟨a⊓c.2,c.2⟩) (fun c _ => ⟨a⊔c.2,c.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨b,c⟩ h
    simp only [Finset.mem_sigma,Finset.mem_erase,mem_lower,mem_upper] at h ⊢
    obtain ⟨h1,h2,h3⟩ := h
    obtain ⟨h4,h5,_⟩ := offdiag h1 h3 h2.symm
    exact ⟨h4,h2,h5⟩
  · intro ⟨b,c⟩ h
    simp only [Finset.mem_sigma,Finset.mem_erase,mem_lower,mem_upper] at h ⊢
    obtain ⟨h1,h2,h3⟩ := h
    obtain ⟨h4,h5,_⟩ := offdiag_rev h1 h3 h2.symm
    exact ⟨h4,h2,h5⟩
  · intro ⟨b,c⟩ h
    simp only [Finset.mem_sigma,Finset.mem_erase,mem_lower,mem_upper] at h
    obtain ⟨_,_,he⟩ := offdiag h.1 h.2.2 h.2.1.symm
    cases he
    rfl
  · intro ⟨b,c⟩ h
    simp only [Finset.mem_sigma,Finset.mem_erase,mem_lower,mem_upper] at h
    obtain ⟨_,_,he⟩ := offdiag_rev h.1 h.2.2 h.2.1.symm
    cases he
    rfl
  · intros; rfl

private theorem comm_of_deg (hdeg : ∀ a : YoungDiagram, (upper a).card = (lower a).card+1)
    (f : YoungDiagram → ℕ) (a : YoungDiagram) :
    op upper (op lower f) a = f a + op lower (op upper f) a := by
  classical
  have eqU : ∀ b ∈ upper a, (∑ c ∈ lower b, f c) = (∑ c ∈ (lower b).erase a, f c) + f a := by
    intro b hb
    exact (Finset.sum_erase_add _ _ (mem_lower.mpr (mem_upper.mp hb))).symm
  have eqD : ∀ b ∈ lower a, (∑ c ∈ upper b, f c) = (∑ c ∈ (upper b).erase a, f c) + f a := by
    intro b hb
    exact (Finset.sum_erase_add _ _ (mem_upper.mpr (mem_lower.mp hb))).symm
  unfold op
  rw [Finset.sum_congr rfl eqU,Finset.sum_congr rfl eqD,Finset.sum_add_distrib,Finset.sum_add_distrib]
  rw [cancel_offdiag]
  simp [hdeg]
  ring

end Dec02Young
end

noncomputable section
open Finset
open scoped BigOperators
namespace Dec02Young

variable {Y : Type} (B : Y → Finset Y)
private def chains (x : Y) (k : ℕ) : Set (Fin (k+1) → Y) :=
  {c | c 0=x ∧ ∀ i : Fin k, c i.succ ∈ B (c i.castSucc)}

private def singletonPath (x : Y) : chains B x 0 ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => ⟨fun _ => x,⟨rfl,Fin.elim0⟩⟩
  left_inv := by
    intro c
    apply Subtype.ext
    funext j
    have hj : j=0 := Fin.eq_of_val_eq (by have := j.isLt; simp at this; omega)
    rw [hj]
    exact c.2.1.symm
  right_inv := by intro u; cases u; rfl

private def pathEquiv (x : Y) (k : ℕ) :
    chains B x (k+1) ≃ Σ y : B x, chains B y k where
  toFun := by
    intro c
    have h0 := c.2.2 (0 : Fin (k+1))
    have hb : (c.1 (0 : Fin (k+1)).succ) ∈ B x := by simpa [c.2.1] using h0
    refine ⟨⟨c.1 (0 : Fin (k+1)).succ,hb⟩,⟨Fin.tail c.1,rfl,?_⟩⟩
    intro i
    have hi := c.2.2 i.succ
    exact hi
  invFun := by
    rintro ⟨y,d⟩
    refine ⟨Fin.cons x d.1,by simp,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [d.2.1] using y.2
    · simpa using d.2.2 j
  left_inv := by
    intro c
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using c.2.1.symm
    · simp [Fin.tail]
  right_inv := by
    rintro ⟨y,d⟩
    rcases y with ⟨y,hy⟩
    rcases d with ⟨d,hd⟩
    apply Sigma.subtype_ext
    · apply Subtype.ext
      change Fin.cons (α := fun _ => Y) x d (0 : Fin (k+1)).succ = y
      simpa using hd.1
    · exact Fin.tail_cons (α := fun _ => Y) x d

private theorem finPaths (k : ℕ) (x : Y) : Finite (chains B x k) := by
  induction k generalizing x with
  | zero => exact Finite.of_equiv Unit (singletonPath B x).symm
  | succ k ih =>
    letI (y : B x) := ih y
    exact Finite.of_equiv _ (pathEquiv B x k).symm

private theorem countPaths (k : ℕ) (x : Y) : (chains B x k).ncard = walk B k x := by
  induction k generalizing x with
  | zero =>
    change Nat.card (chains B x 0) = 1
    exact (Nat.card_congr (singletonPath B x)).trans (by simp)
  | succ k ih =>
    change Nat.card (chains B x (k+1)) = _
    rw [Nat.card_congr (pathEquiv B x k)]
    letI (y : B x) := finPaths B k y
    rw [Nat.card_sigma]
    simpa only [Nat.card_coe_set_eq,ih,walk,Finset.sum_coe_sort]

end Dec02Young
end

noncomputable section
open Finset Polynomial
open scoped BigOperators Polynomial
namespace Dec02Young

variable {Y : Type} (up down : Y → Finset Y)
private def raise (p : ℕ[X]) : ℕ[X] := X*p+p+p.derivative
private def coefPoly : ℕ → ℕ[X]
  | 0 => 1
  | k+1 => raise (coefPoly k)

private def evalWalk (p : ℕ[X]) (x : Y) := p.sum fun j c => c*walk down j x

private theorem evalAdd (p q : ℕ[X]) (x : Y) : evalWalk down (p+q) x = evalWalk down p x + evalWalk down q x := by
  unfold evalWalk
  apply Polynomial.sum_add_index <;> simp [add_mul]

private theorem evalMon (j c : ℕ) (x : Y) : evalWalk down (monomial j c) x = c*walk down j x := by
  unfold evalWalk
  exact Polynomial.sum_monomial_index _ _ (by simp)

private theorem evalRaise (he : ∀ j x, op up (walk down j) x =
      walk down (j+1) x + walk down j x + j*walk down (j-1) x)
    (p : ℕ[X]) (x : Y) : op up (evalWalk down p) x = evalWalk down (raise p) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : raise (p+q)=raise p+raise q := by unfold raise; rw [mul_add,map_add]; ac_rfl
    rw [heq,evalAdd,←hp,←hq]
    unfold op
    simp_rw [evalAdd,Finset.sum_add_distrib]
  | monomial j c =>
    have hs : op up (evalWalk down (monomial j c)) x = c*op up (walk down j) x := by
      unfold op
      simp_rw [evalMon,← Finset.mul_sum]
    rw [hs,he]
    simp only [raise, X_mul_monomial, derivative_monomial,Nat.cast_id,evalAdd,evalMon]
    ring

private theorem evalCoeffs (he : ∀ j x, op up (walk down j) x =
      walk down (j+1) x + walk down j x + j*walk down (j-1) x)
    (k : ℕ) (x : Y) : walk up k x = evalWalk down (coefPoly k) x := by
  induction k generalizing x with
  | zero =>
    change 1 = evalWalk down 1 x
    rw [← monomial_zero_one, evalMon,walk,mul_one]
  | succ k ih =>
    change op up (walk up k) x = evalWalk down (raise (coefPoly k)) x
    rw [show walk up k = evalWalk down (coefPoly k) from funext ih,evalRaise up down he]

private theorem topCoeffs (k : ℕ) : (coefPoly k).natDegree ≤ k ∧ (coefPoly k).coeff k = 1 := by
  induction k with
  | zero => simp [coefPoly]
  | succ k ih =>
    obtain ⟨hb,ht⟩ := ih
    let p := coefPoly k
    have hb' : p.natDegree ≤ k := hb
    have ht' : p.coeff k=1 := ht
    have hp : p ≠ 0 := by intro e; rw [e,coeff_zero] at ht'; contradiction
    have hd := p.natDegree_derivative_le
    have hp' : p.derivative.natDegree ≤ k := by omega
    change (raise p).natDegree ≤ k+1 ∧ (raise p).coeff (k+1)=1
    constructor
    · unfold raise
      apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · rw [natDegree_X_mul hp]; omega
        · omega
      · omega
    · simp only [raise,coeff_add,coeff_X_mul,ht',coeff_eq_zero_of_natDegree_lt (show p.natDegree<k+1 by omega),
        coeff_eq_zero_of_natDegree_lt (show p.derivative.natDegree<k+1 by omega), add_zero]

private theorem triangular (he : ∀ j x, op up (walk down j) x =
      walk down (j+1) x + walk down j x + j*walk down (j-1) x) :
    ∃ A : ℕ → ℕ → ℕ, ∀ x k, walk up k x = walk down k x + ∑ j ∈ range k, A k j * walk down j x := by
  refine ⟨fun k j => (coefPoly k).coeff j,?_⟩
  intro x k
  obtain ⟨hdeg,hmon⟩ := topCoeffs k
  rw [evalCoeffs up down he]
  unfold evalWalk
  rw [Polynomial.sum_over_range' _ (by simp) (k+1) (by omega),Finset.sum_range_succ,hmon,one_mul,add_comm]

end Dec02Young
end


noncomputable section
open Finset YoungDiagram
open scoped BigOperators
namespace Dec02Young

private theorem fullDepth (a : YoungDiagram) : 0 < walk lower a.cells.card a := by
  have aux (n : ℕ) (b : YoungDiagram) (hb : b.cells.card = n) : 0 < walk lower n b := by
    induction n generalizing b with
    | zero => simp [walk]
    | succ n ih =>
      obtain ⟨c,hc,_⟩ := hasLower b (by omega)
      have hn : c.cells.card=n := by have := (mem_lower.mp hc).2; omega
      have hp := ih c hn
      rw [walk]
      exact hp.trans_le (Finset.single_le_sum (fun y _ => Nat.zero_le (walk lower n y)) hc)
  exact aux _ _ rfl

private theorem noDepth (n : ℕ) (a : YoungDiagram) (ha : a.cells.card < n) : walk lower n a = 0 := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [walk]
    apply Finset.sum_eq_zero
    intro b hb
    apply ih
    have := (mem_lower.mp hb).2
    omega

private def downCount (a : YoungDiagram) (k : ℕ) : ℕ :=
    {c : Fin (k+1) → YoungDiagram | c 0=a ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard

private theorem downEq (a : YoungDiagram) (k : ℕ) : downCount a k = walk lower k a := by
  rw [← countPaths]
  unfold downCount
  congr 1
  ext c
  simp only [chains, Set.mem_setOf_eq, mem_lower, step]

private theorem upEq (a : YoungDiagram) (k : ℕ) : OMA.S_mo_444983.ext a k = walk upper k a := by
  rw [← countPaths]
  unfold OMA.S_mo_444983.ext
  congr 1
  ext c
  simp only [chains, Set.mem_setOf_eq, mem_upper, step]

end Dec02Young
end

theorem OMA.solution : OMA.R_mo_444983_R1.H1 := by
  unfold OMA.R_mo_444983_R1.H1
  dsimp only
  change (∀ a, 0 < Dec02Young.downCount a a.cells.card ∧
      ∀ k, a.cells.card < k → Dec02Young.downCount a k = 0) ∧
    ∃ A : ℕ → ℕ → ℕ, ∀ a k, OMA.S_mo_444983.ext a k = Dec02Young.downCount a k +
      ∑ j ∈ Finset.range k, A k j * Dec02Young.downCount a j
  simp only [Dec02Young.downEq, Dec02Young.upEq]
  refine ⟨fun a => ⟨Dec02Young.fullDepth a, fun k h => Dec02Young.noDepth k a h⟩, ?_⟩
  exact Dec02Young.triangular _ _ (Dec02Young.updown _ _ (Dec02Young.comm_of_deg Dec02Young.gDeg) Dec02Young.gDeg)
