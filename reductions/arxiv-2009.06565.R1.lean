import OMAStatements.S_arxiv_2009_06565
import Mathlib

/-!
The Fleming--Foisy asymptotic linkless-score conjecture reduces to two
previously published results, with the new combinatorial proof verified here.

Given an intrinsically linked 8-vertex tournament, form a regular tournament
on 17 vertices by taking two copies of it, complementary cross-edges, and
one additional vertex. Restricting a spatial embedding along the increasing
copy embedding preserves linklessness, so the regular tournament is
intrinsically linked.

Suppose 17 vertices of a tournament have equal outdegree. Keep the
orientation outside the block, and keep each outside vertex's number of
incoming edges from the block. Balance the rows of this incidence matrix by
minimizing the sum of squared row counts. The total is divisible by 17,
since the internal number of arcs equals that of the regular tournament.
All row counts therefore can be made equal. Replace the internal edges by
the regular intrinsically linked tournament. The score of every vertex is
preserved, so any linkless score multiset has each multiplicity below 17.

For such multisets of length n with entries below n, the count vectors take
values 0 through 16 and have sum n. Weight every vector by (1/2)^n. Summing
over all vectors gives the bound (4*(1-2^(-17)))^n on the count.
A lower bound c*4^n/n^3 for all score multisets then yields convergence
of the ratio to zero.

H1 is the 8-vertex intrinsic linking result, for example Proposition 3.1 of
Fleming and Foisy, arXiv:2009.06565v2 (they establish nonsplit links by
nonzero linking number, ruling out ball separation).
H2 is an immediate weakening of the lower score-sequence asymptotics of
Winston--Kleitman and Kim--Pittel, e.g. Kolesnik, Combinatorica 43 (2023),
arXiv:2209.13563. The in-degree convention has the same count because
reversing all arcs interchanges in- and out-degrees.
-/

namespace OMA.R_arxiv_2009_06565_R1
open OMA.S_arxiv_2009_06565
open Set Filter Finset
open scoped BigOperators unitInterval

private theorem balance {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (c : V → ℕ) (hc : ∀ j, c j ≤ m) (q : ℕ)
    (hsum : ∑ j,c j = m*q) :
    ∃ B : V → Finset (Fin m), (∀ j, (B j).card=c j) ∧
      ∀ i : Fin m, (Finset.univ.filter (fun j => i ∈ B j)).card=q := by
  classical
  let row (B : V → Finset (Fin m)) (i : Fin m) := (Finset.univ.filter (fun j => i ∈ B j)).card
  let cost (B : V → Finset (Fin m)) := ∑ i : Fin m, (row B i)^2
  have hex : ∃ B : V → Finset (Fin m), ∀ j, (B j).card=c j := by
    have he (j : V) : ∃ S : Finset (Fin m), S.card = c j := by
      obtain ⟨S,_,he⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin m))) (n:=c j) (by simpa using hc j)
      exact ⟨S,he⟩
    exact ⟨fun j => (he j).choose,fun j => (he j).choose_spec⟩
  have hcost : ∃ z : ℕ, ∃ B : V → Finset (Fin m), (∀ j, (B j).card=c j) ∧ cost B=z := by
    obtain ⟨B,hB⟩ := hex
    exact ⟨cost B,B,hB,rfl⟩
  obtain ⟨B,hB,hmin⟩ := Nat.find_spec hcost
  have hleast (C : V → Finset (Fin m)) (hC : ∀ j, (C j).card=c j) :
      cost B ≤ cost C := by
    rw [hmin]
    exact Nat.find_min' hcost ⟨C,hC,rfl⟩
  have hdiff (a b : Fin m) : row B a ≤ row B b+1 := by
    by_contra! hg
    have hab : a ≠ b := by intro he; subst b; omega
    have hcol : ∃ j, a∈B j ∧ b∉B j := by
      by_contra! h
      have hs : Finset.univ.filter (fun j => a∈B j) ⊆
          Finset.univ.filter (fun j => b∈B j) := by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h j (Finset.mem_filter.mp hj).2⟩
      have hh := Finset.card_le_card hs
      change row B a ≤ row B b at hh
      omega
    obtain ⟨j,haj,hbj⟩ := hcol
    let C := Function.update B j (insert b ((B j).erase a))
    have hC (v : V) : (C v).card=c v := by
      by_cases hv : v=j
      · subst v
        simp only [C,Function.update_self]
        have hn : b∉(B j).erase a := fun h => hbj (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hn,Finset.card_erase_of_mem haj,hB j]
        have hpos := Finset.card_pos.mpr ⟨a,haj⟩
        rw [hB j] at hpos
        omega
      · simp [C,Function.update_of_ne hv,hB]
    have hrowa : row C a + 1 = row B a := by
      have he : Finset.univ.filter (fun v => a∈C v) =
          (Finset.univ.filter (fun v => a∈B v)).erase j := by
        ext v
        by_cases hv : v=j
        · subst v; simp [C,hab]
        · simp [C,hv]
      dsimp [row]
      have hmem : j ∈ (Finset.univ.filter (fun v => a∈B v)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,haj⟩
      rw [he,Finset.card_erase_of_mem hmem]
      have hh := Finset.card_pos.mpr (show (Finset.univ.filter (fun v => a∈B v)).Nonempty from
        ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,haj⟩⟩)
      omega
    have hrowb : row C b = row B b + 1 := by
      have he : Finset.univ.filter (fun v => b∈C v) =
          insert j (Finset.univ.filter (fun v => b∈B v)) := by
        ext v
        by_cases hv : v=j
        · subst v; simp [C]
        · simp [C,hv]
      dsimp [row]
      rw [he,Finset.card_insert_of_notMem]
      simp [hbj]
    have hrow (i : Fin m) (hia : i≠a) (hib : i≠b) : row C i=row B i := by
      dsimp [row]
      congr 1
      ext v
      by_cases hv : v=j
      · subst v; simp [C,hia,hib]
      · simp [C,Function.update_of_ne hv]
    let U := (Finset.univ : Finset (Fin m)).erase a |>.erase b
    have hbin : b ∈ (Finset.univ : Finset (Fin m)).erase a := by simp [hab.symm]
    have hsumcost (D : V → Finset (Fin m)) :
        cost D = ∑ i∈U,(row D i)^2 + (row D a)^2 + (row D b)^2 := by
      have h1 := Finset.sum_erase_add (s:=Finset.univ) (f:=fun i : Fin m => (row D i)^2) (Finset.mem_univ a)
      have h2 := Finset.sum_erase_add (s:=(Finset.univ : Finset (Fin m)).erase a)
         (f:=fun i : Fin m => (row D i)^2) hbin
      change (∑ i ∈ U,(row D i)^2)+(row D b)^2=∑ i∈(Finset.univ.erase a),(row D i)^2 at h2
      dsimp [cost]
      omega
    have heq : (∑ i∈U,(row C i)^2) = ∑ i∈U,(row B i)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hia : i≠a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hib : i≠b := (Finset.mem_erase.mp hi).1
      rw [hrow i hia hib]
    have hm := hleast C hC
    rw [hsumcost B,hsumcost C,heq] at hm
    nlinarith [hrowa,hrowb]
  have htotal : ∑ i : Fin m, row B i = m*q := by
    calc
      ∑ i : Fin m, row B i = ∑ i : Fin m, ∑ j : V, if i∈B j then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [row]
        rw [Finset.card_eq_sum_ones,Finset.sum_filter]
      _ = ∑ j : V, ∑ i : Fin m, if i∈B j then 1 else 0 := Finset.sum_comm
      _ = ∑ j : V,c j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [←hB j]
        rw [←Finset.sum_filter,Finset.card_eq_sum_ones]
        simp
      _ = m*q := hsum
  have hle (i : Fin m) : row B i ≤ q := by
    by_contra! h
    have hall (j : Fin m) : q ≤ row B j := by have hh := hdiff i j; omega
    have hlt : (∑ j : Fin m,q) < ∑ j : Fin m,row B j := by
      apply Finset.sum_lt_sum (fun j _ => hall j)
      exact ⟨i,Finset.mem_univ _,h⟩
    simp [htotal] at hlt
  refine ⟨B,hB,?_⟩
  intro i
  by_contra! he
  have hlt : row B i < q := lt_of_le_of_ne (hle i) he
  have hs : (∑ j : Fin m,row B j) < ∑ j : Fin m,q := by
    apply Finset.sum_lt_sum (fun j _ => hle j)
    exact ⟨i,Finset.mem_univ _,hlt⟩
  simp [htotal] at hs


private theorem linkless_restrict {m n : ℕ} (H : Tournament m) (T : Tournament n)
    (f : Fin m ↪o Fin n) (ha : ∀ i j, H.arc i j ↔ T.arc (f i) (f j))
    (h : IsLinkless T) : IsLinkless H := by
  obtain ⟨g,hg⟩ := h
  let E (e : Edge m) : Edge n := ⟨(f e.val.1,f e.val.2),f.strictMono e.prop⟩
  have hE : Function.Injective E := by
    intro e d he
    apply Subtype.ext
    apply Prod.ext
    · exact f.injective (congrArg (fun z : Edge n => z.val.1) he)
    · exact f.injective (congrArg (fun z : Edge n => z.val.2) he)
  let g' : SpatialEmbedding m := {
    vertex := fun i => g.vertex (f i)
    path := fun e => g.path (E e)
    vertex_injective := g.vertex_injective.comp f.injective
    path_injective := fun e => g.path_injective (E e)
    polygonal := fun e => g.polygonal (E e)
    vertex_on_edge := by
      intro e i hi
      rcases g.vertex_on_edge (E e) (f i) hi with h | h
      · exact Or.inl (f.injective h)
      · exact Or.inr (f.injective h)
    edges_meet := by
      intro e d hed z hz
      obtain ⟨i,hi,hi',hh⟩ := g.edges_meet (E e) (E d) (fun he => hed (hE he)) z hz
      have haux : ∃ a : Fin m, (a=e.val.1 ∨ a=e.val.2) ∧ f a=i := by
        rcases hi with he | he
        · exact ⟨e.val.1,Or.inl rfl,he.symm⟩
        · exact ⟨e.val.2,Or.inr rfl,he.symm⟩
      obtain ⟨a,hae,haeq⟩ := haux
      refine ⟨a,hae,?_,?_⟩
      · rcases hi' with hd | hd
        · exact Or.inl (f.injective (haeq.trans hd))
        · exact Or.inr (f.injective (haeq.trans hd))
      · change z=g.vertex (f a)
        rw [haeq,hh]
  }
  have hedge (i j : Fin m) : edgeImage g' i j = edgeImage g (f i) (f j) := by
    unfold edgeImage
    rcases lt_trichotomy i j with hij | hij | hji
    · simp [hij,f.strictMono hij,g',E]
    · subst j
      simp [g']
    · have h : ¬i<j := not_lt_of_gt hji
      have h' : ¬f i<f j := not_lt_of_gt (f.strictMono hji)
      simp [h,hji,h',f.strictMono hji,g',E]
  have hcycle {k : ℕ} (c : Fin (k+3) ↪ Fin m) :
      cycleImage g' c=cycleImage g (c.trans f.toEmbedding) := by
    simp only [cycleImage,Function.Embedding.trans_apply,hedge,RelEmbedding.coe_toEmbedding]
  refine ⟨g',?_⟩
  intro k l c d hc hd hdis
  let c' := c.trans f.toEmbedding
  let d' := d.trans f.toEmbedding
  have hc' : IsDirectedCycle T c' := fun i => (ha _ _).mp (hc i)
  have hd' : IsDirectedCycle T d' := fun i => (ha _ _).mp (hd i)
  have hdj : Disjoint (Set.range c') (Set.range d') := by
    rw [Set.disjoint_left] at hdis ⊢
    rintro z ⟨i,hi⟩ ⟨j,hj⟩
    have he : c i = d j := f.injective (hi.trans hj.symm)
    exact hdis (Set.mem_range_self i) ⟨j,he.symm⟩
  rw [hcycle c,hcycle d]
  exact hg k l c' d' hc' hd' hdj

open Classical in
private theorem card_split {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    (e : a ⊕ b ≃ c) (p : c → Prop) :
    (Finset.univ.filter p).card =
      (Finset.univ.filter (fun i : a => p (e (.inl i)))).card +
      (Finset.univ.filter (fun j : b => p (e (.inr j)))).card := by
  classical
  simp only [Finset.card_filter]
  rw [←e.sum_comp (fun j => if p j then (1:ℕ) else 0),Fintype.sum_sum_type]

open Classical in
private theorem total_arcs_eq {m : ℕ} (T H : Tournament m) :
    (∑ i : Fin m,(Finset.univ.filter (T.arc i)).card) =
    (∑ i : Fin m,(Finset.univ.filter (H.arc i)).card) := by
  classical
  have h (R : Tournament m) :
      2*(∑ i : Fin m,(Finset.univ.filter (R.arc i)).card) =
        ∑ i : Fin m,∑ j : Fin m,if i=j then 0 else 1 := by
    rw [two_mul]
    simp only [Finset.card_filter]
    nth_rw 2 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i=j
    · subst j; simp [R.loopless]
    · by_cases ht : R.arc i j
      · have hf : ¬R.arc j i := (R.orientation i j hij).mp ht
        simp [hij,ht,hf]
      · have hf : R.arc j i := by
          by_contra he
          exact ht ((R.orientation i j hij).mpr he)
        simp [hij,ht,hf]
  have h1 := h T
  have h2 := h H
  omega


open Classical in
private theorem realize_regular_block {m n : ℕ} (hm : 0 < m) (H : Tournament m)
    (t : ℕ) (hreg : ∀ i, (Finset.univ.filter (H.arc i)).card=t)
    (T : Tournament n) (A : Finset (Fin n)) (hA : A.card=m) (d : ℕ)
    (hdegree : ∀ i ∈ A, (Finset.univ.filter (T.arc i)).card=d) :
    ∃ U : Tournament n, score U=score T ∧
      ∀ i j : Fin m, H.arc i j ↔ U.arc (A.orderEmbOfFin hA i) (A.orderEmbOfFin hA j) := by
  classical
  let k := Aᶜ.card
  let e : Fin m ⊕ Fin k ≃ Fin n := finSumEquivOfFinset (s:=A) hA rfl
  let L (i : Fin m) := e (Sum.inl i)
  let R (j : Fin k) := e (Sum.inr j)
  have hL (i : Fin m) : L i=A.orderEmbOfFin hA i := rfl
  have hLmem (i : Fin m) : L i ∈ A := by rw [hL]; exact A.orderEmbOfFin_mem hA i
  have hLR (i : Fin m) (j : Fin k) : L i ≠ R j := by
    intro he
    have h := e.injective he
    cases h
  let T0 : Tournament m := {
    arc := fun i j => T.arc (L i) (L j)
    loopless := fun i => T.loopless _
    orientation := fun i j hij => T.orientation _ _ (fun he => hij (Sum.inl.inj (e.injective he)))
  }
  let c (j : Fin k) := (Finset.univ.filter (fun i : Fin m => T.arc (L i) (R j))).card
  let old (i : Fin m) := (Finset.univ.filter (fun j : Fin k => T.arc (L i) (R j))).card
  have hsplit (i : Fin m) : d=(Finset.univ.filter (T0.arc i)).card+old i := by
    have hh := card_split e (T.arc (L i))
    rw [hdegree _ (hLmem i)] at hh
    exact hh
  have hcols : (∑ i : Fin m,old i) = ∑ j : Fin k,c j := by
    dsimp [old,c]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have htot : m*d=m*t+∑ j : Fin k,c j := by
    calc
      m*d = ∑ i : Fin m,d := by simp
      _ = ∑ i : Fin m,((Finset.univ.filter (T0.arc i)).card+old i) := Finset.sum_congr rfl (fun i _ => hsplit i)
      _ = m*t+∑ j : Fin k,c j := by
        rw [Finset.sum_add_distrib,total_arcs_eq T0 H,hcols]
        simp [hreg]
  have hdt : t≤d := by
    by_contra! h
    have hmul := Nat.mul_lt_mul_of_pos_left h hm
    omega
  have hsum : ∑ j : Fin k,c j = m*(d-t) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  obtain ⟨B,hB,hrow⟩ := balance c (fun j => (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)) (d-t) hsum
  let arc : (Fin m ⊕ Fin k) → (Fin m ⊕ Fin k) → Prop
    | .inl i,.inl j => H.arc i j
    | .inl i,.inr j => i∈B j
    | .inr i,.inl j => j∉B i
    | .inr i,.inr j => T.arc (R i) (R j)
  have hlp (i : Fin m ⊕ Fin k) : ¬arc i i := by cases i <;> simp [arc,H.loopless,T.loopless]
  have hor (i j : Fin m ⊕ Fin k) (hij : i≠j) : arc i j ↔ ¬arc j i := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact H.orientation i j (fun h => hij (congrArg Sum.inl h))
      | inr j => simp [arc]
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j => exact T.orientation _ _ (fun he => hij (e.injective he))
  let U : Tournament n := {
    arc := fun i j => arc (e.symm i) (e.symm j)
    loopless := fun i => hlp _
    orientation := fun i j hij => hor _ _ (fun he => hij (e.symm.injective he))
  }
  have hU (i j : Fin m ⊕ Fin k) : U.arc (e i) (e j) ↔ arc i j := by simp [U]
  have hUleft (i : Fin m) : (Finset.univ.filter (U.arc (L i))).card=d := by
    rw [card_split e (U.arc (L i))]
    have he1 : (Finset.univ.filter (fun j : Fin m => U.arc (L i) (e (Sum.inl j)))) =
        Finset.univ.filter (H.arc i) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact hU _ _
    have he2 : (Finset.univ.filter (fun j : Fin k => U.arc (L i) (e (Sum.inr j)))) =
        Finset.univ.filter (fun j => i∈B j) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact hU _ _
    rw [he1,he2,hreg,hrow]
    omega
  have hUright (j : Fin k) : (Finset.univ.filter (U.arc (R j))).card =
      (Finset.univ.filter (T.arc (R j))).card := by
    rw [card_split e (U.arc (R j)),card_split e (T.arc (R j))]
    have he1 : Finset.univ.filter (fun i : Fin m => T.arc (R j) (e (Sum.inl i))) =
        Finset.univ.filter (fun i : Fin m => ¬T.arc (L i) (R j)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact T.orientation _ _ (hLR i j).symm
    have he2 : Finset.univ.filter (fun i : Fin m => U.arc (R j) (e (Sum.inl i))) =
        Finset.univ.filter (fun i : Fin m => i∉B j) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact hU _ _
    have he3 : Finset.univ.filter (fun i : Fin k => U.arc (R j) (e (Sum.inr i))) =
        Finset.univ.filter (fun i : Fin k => T.arc (R j) (e (Sum.inr i))) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact hU _ _
    rw [he1,he2,he3]
    have h1 := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin m)))
        (fun i => T.arc (L i) (R j))
    have h2 := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin m)))
        (fun i => i∈B j)
    rw [Finset.card_univ,Fintype.card_fin] at h1
    change c j + (Finset.univ.filter (fun i => ¬T.arc (L i) (R j))).card=m at h1
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_univ,Fintype.card_fin] at h2
    rw [hB j] at h2
    omega
  have hpres (i : Fin n) : (Finset.univ.filter (U.arc i)).card=(Finset.univ.filter (T.arc i)).card := by
    obtain ⟨v,rfl⟩ := e.surjective i
    cases v with
    | inl j => exact (hUleft j).trans (hdegree _ (hLmem j)).symm
    | inr j => exact hUright j
  refine ⟨U,?_,?_⟩
  · unfold score
    congr 1
    funext i
    exact hpres i
  · intro i j
    rw [←hL i,←hL j]
    exact (hU (Sum.inl i) (Sum.inl j)).symm


open Classical in
private theorem regular_extension {m : ℕ} (H : Tournament m) (hH : ¬IsLinkless H) :
    ∃ R : Tournament (m+m+1), (∀ i, (Finset.univ.filter (R.arc i)).card=m) ∧ ¬IsLinkless R := by
  classical
  let e : (Fin m ⊕ Fin m) ⊕ Fin 1 ≃ Fin (m+m+1) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv
  let arc : ((Fin m ⊕ Fin m) ⊕ Fin 1) → ((Fin m ⊕ Fin m) ⊕ Fin 1) → Prop
    | .inl (.inl i),.inl (.inl j) => H.arc i j
    | .inl (.inr i),.inl (.inr j) => H.arc i j
    | .inl (.inl i),.inl (.inr j) => ¬H.arc i j
    | .inl (.inr i),.inl (.inl j) => H.arc j i
    | .inl (.inl _),.inr _ => False
    | .inl (.inr _),.inr _ => True
    | .inr _,.inl (.inl _) => True
    | .inr _,.inl (.inr _) => False
    | .inr _,.inr _ => False
  have hl (i : (Fin m ⊕ Fin m) ⊕ Fin 1) : ¬arc i i := by
    rcases i with (i|i)|i <;> simp [arc,H.loopless]
  have ho (i j : (Fin m ⊕ Fin m) ⊕ Fin 1) (hij : i≠j) :
      arc i j ↔ ¬arc j i := by
    rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> simp [arc]
    · exact H.orientation i j (fun he => hij (by rw [he]))
    · exact H.orientation i j (fun he => hij (by rw [he]))
    · exact (hij (congrArg Sum.inr (Subsingleton.elim i j))).elim
  let R : Tournament (m+m+1) := {
    arc := fun i j => arc (e.symm i) (e.symm j)
    loopless := fun _ => hl _
    orientation := fun _ _ hij => ho _ _ (fun he => hij (e.symm.injective he))
  }
  have hR (i j : (Fin m ⊕ Fin m) ⊕ Fin 1) : R.arc (e i) (e j) ↔ arc i j := by simp [R]
  have hsum (i : Fin m) :
      (Finset.univ.filter (H.arc i)).card +
        (Finset.univ.filter (fun j => ¬H.arc i j)).card = m := by
    simpa using Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin m))) (H.arc i)
  have hpair (i : Fin m) :
      (Finset.univ.filter (fun j => H.arc j i)).card+(Finset.univ.filter (H.arc i)).card+1=m := by
    have he : Finset.univ.filter (fun j => ¬H.arc i j) =
        insert i (Finset.univ.filter (fun j => H.arc j i)) := by
      ext j
      by_cases hj : j=i
      · subst j; simp [H.loopless]
      · have hh := H.orientation j i hj
        simp [hj,hh]
    have hs := hsum i
    rw [he,Finset.card_insert_of_notMem (by simp [H.loopless])] at hs
    omega
  have hdegree (v : (Fin m ⊕ Fin m) ⊕ Fin 1) :
      (Finset.univ.filter (R.arc (e v))).card =
        (Finset.univ.filter (fun i : Fin m => arc v (.inl (.inl i)))).card+
        (Finset.univ.filter (fun i : Fin m => arc v (.inl (.inr i)))).card+
        (Finset.univ.filter (fun i : Fin 1 => arc v (.inr i))).card := by
    rw [card_split e (R.arc (e v))]
    rw [card_split (Equiv.refl (Fin m ⊕ Fin m))]
    have h1 : Finset.univ.filter (fun i : Fin m => R.arc (e v) (e (.inl ((Equiv.refl (Fin m ⊕ Fin m)) (.inl i))))) =
        Finset.univ.filter (fun i : Fin m => arc v (.inl (.inl i))) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Equiv.refl_apply,hR]
    have h2 : Finset.univ.filter (fun i : Fin m => R.arc (e v) (e (.inl ((Equiv.refl (Fin m ⊕ Fin m)) (.inr i))))) =
        Finset.univ.filter (fun i : Fin m => arc v (.inl (.inr i))) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Equiv.refl_apply,hR]
    have h3 : Finset.univ.filter (fun i : Fin 1 => R.arc (e v) (e (.inr i))) =
        Finset.univ.filter (fun i : Fin 1 => arc v (.inr i)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,hR]
    rw [h1,h2,h3]
  refine ⟨R,?_,?_⟩
  · intro v
    obtain ⟨v,rfl⟩ := e.surjective v
    rw [hdegree]
    rcases v with (i|i)|i
    · simpa [arc] using hsum i
    · simpa [arc] using hpair i
    · simp [arc]
  · intro h
    let f : Fin m ↪o Fin (m+m+1) := Fin.castLEOrderEmb (by omega)
    have hf (i : Fin m) : f i=e (.inl (.inl i)) := by
      apply Fin.ext
      rfl
    apply hH
    apply linkless_restrict H R f _ h
    intro i j
    rw [hf,hf,hR]


open Classical in
private theorem count_score {n : ℕ} (T : Tournament n) (d : ℕ) :
    (score T).count d = (Finset.univ.filter (fun i => d=(Finset.univ.filter (T.arc i)).card)).card := by
  classical
  unfold score
  rw [Multiset.count_map]
  rfl

private theorem score_card {n : ℕ} (T : Tournament n) : (score T).card=n := by
  classical
  simp [score]

private theorem score_bound {n : ℕ} (T : Tournament n) (d : ℕ) (h : d∈score T) : d<n := by
  classical
  unfold score at h
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp h
  have hsub : (Finset.univ.filter (T.arc i)) ⊆ (Finset.univ : Finset (Fin n)).erase i := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro he
    subst j
    exact T.loopless i (Finset.mem_filter.mp hj).2
  have hh := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin] at hh
  have := i.isLt
  omega

open Classical in
private theorem bounded_multiplicity {m n : ℕ} (hm : 0 < m) (H : Tournament m) (t : ℕ)
    (hreg : ∀ i, (Finset.univ.filter (H.arc i)).card=t) (hH : ¬IsLinkless H)
    (s : Multiset ℕ) (hs : s∈linklessScores n) (d : ℕ) : s.count d < m := by
  classical
  obtain ⟨⟨T,hT⟩,hls⟩ := hs
  by_contra! hc
  rw [←hT,count_score] at hc
  let F := Finset.univ.filter (fun i : Fin n => d=(Finset.univ.filter (T.arc i)).card)
  obtain ⟨A,hAF,hA⟩ := Finset.exists_subset_card_eq (s:=F) hc
  have hdegree (i : Fin n) (hi : i∈A) : (Finset.univ.filter (T.arc i)).card=d :=
    (Finset.mem_filter.mp (hAF hi)).2.symm
  obtain ⟨U,hU,hpres⟩ := realize_regular_block hm H t hreg T A hA d hdegree
  exact hH (linkless_restrict H U (A.orderEmbOfFin hA) hpres (hls U (hU.trans hT)))


private theorem capped_count (n m : ℕ) (L : Set (Multiset ℕ))
    (hcard : ∀ s∈L, s.card=n)
    (hbound : ∀ s∈L, ∀ d∈s, d < n)
    (hcap : ∀ s∈L, ∀ d : ℕ, s.count d < m) :
    (L.ncard:ℝ) ≤ (4*(1-(1/2:ℝ)^m))^n := by
  classical
  let F := (Finset.univ : Finset (Fin n → Fin m)).filter
    (fun f => ∑ i : Fin n,(f i).val=n)
  let f : L → F := fun s =>
    ⟨fun i => ⟨s.val.count i.val,hcap s.val s.prop i.val⟩,by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change ∑ i : Fin n,s.val.count i.val=n
      rw [Fin.sum_univ_eq_sum_range (fun d => s.val.count d) n,Multiset.sum_count_eq_card]
      · exact hcard s.val s.prop
      · intro d hd
        exact Finset.mem_range.mpr (hbound s.val s.prop d hd)⟩
  have hinj : Function.Injective f := by
    intro s t he
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro d
    by_cases hd : d<n
    · have hh := congrArg (fun g : F => (g.val ⟨d,hd⟩).val) he
      exact hh
    · have hs : d∉s.val := fun hm => hd (hbound s.val s.prop d hm)
      have ht : d∉t.val := fun hm => hd (hbound t.val t.prop d hm)
      rw [Multiset.count_eq_zero_of_notMem hs,Multiset.count_eq_zero_of_notMem ht]
  have hN : L.ncard ≤ F.card := by
    have h := Nat.card_le_card_of_injective f hinj
    simpa [Nat.card_eq_fintype_card] using h
  let S := ∑ j : Fin m,(1/2:ℝ)^j.val
  have hweighted : (F.card:ℝ)*(1/2:ℝ)^n ≤ S^n := by
    calc
      (F.card:ℝ)*(1/2:ℝ)^n = ∑ g ∈ F,∏ i : Fin n,(1/2:ℝ)^(g i).val := by
        rw [←nsmul_eq_mul,←Finset.sum_const]
        apply Finset.sum_congr rfl
        intro g hg
        rw [Finset.prod_pow_eq_pow_sum,(Finset.mem_filter.mp hg).2]
      _ ≤ ∑ g : Fin n → Fin m,∏ i : Fin n,(1/2:ℝ)^(g i).val := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
        intro g _ _
        positivity
      _ = S^n := by
        rw [←Fintype.prod_sum (ι:=Fin n) (κ:=fun _ => Fin m) (fun _ j => (1/2:ℝ)^j.val)]
        simp [S]
  have hmul := mul_le_mul_of_nonneg_left hweighted (show 0≤(2:ℝ)^n by positivity)
  have hcancel : (2:ℝ)^n*((F.card:ℝ)*(1/2:ℝ)^n)=F.card := by
    rw [mul_left_comm,←mul_pow]
    norm_num
  rw [hcancel,←mul_pow] at hmul
  have hS : 2*S=4*(1-(1/2:ℝ)^m) := by
    dsimp [S]
    rw [Fin.sum_univ_eq_sum_range,geom_sum_eq (by norm_num : (1/2:ℝ)≠1)]
    ring
  rw [hS] at hmul
  exact (show (L.ncard:ℝ) ≤ F.card from by exact_mod_cast hN).trans hmul


private theorem numerator_cap (h : ∃ H : Tournament 8, ¬IsLinkless H) (n : ℕ) :
    ((linklessScores n).ncard:ℝ) ≤ (4*(1-(1/2:ℝ)^17))^n := by
  classical
  obtain ⟨H,hH⟩ := h
  obtain ⟨R,hreg,hR⟩ := regular_extension H hH
  apply capped_count n 17 (linklessScores n)
  · intro s hs
    obtain ⟨T,rfl⟩ := hs.1
    exact score_card T
  · intro s hs d hd
    obtain ⟨T,rfl⟩ := hs.1
    exact score_bound T d hd
  · intro s hs d
    exact bounded_multiplicity (by decide : 0 < 17) R 8 hreg hR s hs d


private theorem ratio_zero (h : ∃ H : Tournament 8, ¬IsLinkless H)
    (c : ℝ) (hc : 0 < c)
    (hlower : ∀ᶠ n : ℕ in atTop,
      c*(4:ℝ)^n ≤ ((Set.range (score (n:=n))).ncard:ℝ)*(n:ℝ)^3) :
    Tendsto (fun n : ℕ => ((linklessScores n).ncard:ℝ) /
      ((Set.range (score (n:=n))).ncard:ℝ)) atTop (nhds 0) := by
  let r := 1-(1/2:ℝ)^17
  have hr0 : 0≤r := by norm_num [r]
  have hr1 : |r|<1 := by norm_num [abs_of_nonneg hr0,r]
  have ht : Tendsto (fun n : ℕ => c⁻¹*((n:ℝ)^3*r^n)) atTop (nhds 0) := by
    have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 hr1
    simpa using (tendsto_const_nhds (x:=c⁻¹) (f:=atTop)).mul h0
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n => div_nonneg (by positivity) (by positivity))) _ ht
  filter_upwards [hlower] with n hn
  let M : ℝ := ((Set.range (score (n:=n))).ncard:ℝ)
  have hM : 0<M := by
    have hp : 0 < c*(4:ℝ)^n := by positivity
    change c*(4:ℝ)^n ≤ M*(n:ℝ)^3 at hn
    by_contra! he
    have := mul_nonpos_of_nonpos_of_nonneg he (show 0≤(n:ℝ)^3 by positivity)
    linarith
  change ((linklessScores n).ncard:ℝ) / M ≤ c⁻¹*((n:ℝ)^3*r^n)
  apply (div_le_iff₀ hM).mpr
  have hnu := numerator_cap h n
  change ((linklessScores n).ncard:ℝ) ≤ (4*r)^n at hnu
  rw [mul_pow] at hnu
  have hineq := mul_le_mul_of_nonneg_right hn (pow_nonneg hr0 n)
  have hineq' := mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hc.le)
  calc
    ((linklessScores n).ncard:ℝ) ≤ (4:ℝ)^n*r^n := hnu
    _ = c⁻¹*(c*4^n*r^n) := by field_simp
    _ ≤ c⁻¹*(M*(n:ℝ)^3*r^n) := hineq'
    _ = c⁻¹*((n:ℝ)^3*r^n)*M := by ring


def H1 : Prop := ∃ H : Tournament 8, ¬IsLinkless H

def H2 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c*(4:ℝ)^n ≤ ((Set.range (score (n:=n))).ncard:ℝ)*(n:ℝ)^3

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2009_06565.main := by
  intro h1 h2
  obtain ⟨c,hc,hc'⟩ := h2
  exact ratio_zero h1 c hc hc'

end OMA.R_arxiv_2009_06565_R1
