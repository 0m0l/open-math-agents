import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib

-- Reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H2.R1 of step Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H2
-- Credit: @para1lel

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1

/-
# Five matchings on thirteen points

Use the degree identities and Fournier theorem of @wqty123's parent reduction
(PR #262442). We only prescribe edges incident with points on a unique triple
or quadruple, and the possible uncovered point. No obligations on the other
points are necessary. Maximizing the number of scheduled pairs then makes the
residual vertices with at most two used colors an independent set. With the
prescribed loads, this leaves at most one exceptional vertex of degree eight.

This separates two small scheduling problems. Neither needs a linear space,
a critical core, or a forest check. In the sparse case remove isolated triples
before balancing the five color classes. Each class larger than another by
at least two must inject into the latter's unmarked points.
-/
open Finset E19H4Analytic
open scoped Classical

/-- At least seven marked points. Only the groups of marked points on the
same row and their five forbidden colors matter. Work entirely on these
points and the optional uncovered point. -/
def H1 : Prop := ∀ (T : Finset (Finset (Fin 13))) (W U : Finset (Fin 13)),
    7 ≤ W.card →
    (∀ v ∈ W, ∃ A ∈ T, v ∈ A ∧ 3 ≤ A.card ∧ A.card ≤ 4 ∧
      ∀ B ∈ T, v ∈ B → B = A) →
    (∀ v ∈ U, ∀ A ∈ T, v ∉ A) → U.card ≤ 1 →
    ∀ f : Finset (Fin 13) → Fin 5,
    (∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).Nonempty → f A ≠ f B) →
    ∃ (P : Finset (Finset (Fin 13))) (g : Finset (Fin 13) → Fin 5) (z : Fin 13),
      (∀ e ∈ P, e.card = 2 ∧ ¬ ∃ A ∈ T, e ⊆ A) ∧
      (∀ A ∈ T ∪ P, ∀ B ∈ T ∪ P, A ≠ B → (A ∩ B).Nonempty → g A ≠ g B) ∧
      (∀ u ∈ U, u = z ∧ 4 ≤ (P.filter fun e => u ∈ e).card) ∧
      (∀ A ∈ T, ∀ v ∈ W, v ∈ A →
        5 ≤ A.card + (P.filter fun e => v ∈ e).card ∧
        (v ≠ z → A.card = 3 → 3 ≤ (P.filter fun e => v ∈ e).card)) ∧
      (∀ e ∈ P, e ⊆ W ∪ U) ∧ (∀ A ∈ T, g A = f A)

/-- At most six marked points. Off the marked rows one may use external
partners. The charge bound limits the sizes of their forbidden classes.
Each isolated triple can be assigned to the class of largest total size. -/
def H2 : Prop := ∀ (T : Finset (Finset (Fin 13))) (W U : Finset (Fin 13)),
    W.card ≤ 6 →
    (∀ v ∈ W, ∃ A ∈ T, v ∈ A ∧ 3 ≤ A.card ∧ A.card ≤ 4 ∧
      ∀ B ∈ T, v ∈ B → B = A) →
    (∀ v ∈ U, ∀ A ∈ T, v ∉ A) → U.card ≤ 1 →
    (∀ A ∈ T, 3 ≤ A.card ∧ A.card ≤ 5) →
    (∑ A ∈ T, (3 * A.card - 7)) ≤ 23 →
    let D := T.filter fun A => ¬ (A.card = 3 ∧ A ⊆ W)
    ∀ f : Finset (Fin 13) → Fin 5,
    (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).Nonempty → f A ≠ f B) →
    (∀ i, (D.filter fun A => f A = i).Nonempty) →
    (∀ i j, (D.filter fun A => f A = j).card + 1 < (D.filter fun A => f A = i).card →
      (D.filter fun A => f A = i).card ≤
        (((D.filter fun A => f A = j).biUnion id) \ W).card) →
    ∃ (P : Finset (Finset (Fin 13))) (g : Finset (Fin 13) → Fin 5) (z : Fin 13),
      (∀ e ∈ P, e.card = 2 ∧ ¬ ∃ A ∈ T, e ⊆ A) ∧
      (∀ A ∈ T ∪ P, ∀ B ∈ T ∪ P, A ≠ B → (A ∩ B).Nonempty → g A ≠ g B) ∧
      (∀ u ∈ U, u = z ∧ 4 ≤ (P.filter fun e => u ∈ e).card) ∧
      (∀ A ∈ T, ∀ v ∈ W, v ∈ A →
        5 ≤ A.card + (P.filter fun e => v ∈ e).card ∧
        (v ≠ z → A.card = 3 → 3 ≤ (P.filter fun e => v ∈ e).card)) ∧
      (∀ e ∈ P, (e ∩ (W ∪ U)).Nonempty) ∧ (∀ A ∈ D, g A = f A)

variable {T D : Finset (Finset (Fin 13))} {W U : Finset (Fin 13)}

private lemma extend_isolated {k : ℕ} (c : Fin k) (f : Finset (Fin 13) → Fin k)
    (hD : D = T.filter fun A => ¬ (A.card = 3 ∧ A ⊆ W))
    (hw : ∀ v ∈ W, ∃ A ∈ T, v ∈ A ∧ 3 ≤ A.card ∧ A.card ≤ 4 ∧
      ∀ B ∈ T, v ∈ B → B = A)
    (hf : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).Nonempty → f A ≠ f B) :
    ∃ g : Finset (Fin 13) → Fin k,
      ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).Nonempty → g A ≠ g B := by
  refine ⟨fun A => if A ∈ D then f A else c, ?_⟩
  intro A hA B hB ne h
  obtain ⟨v,hv⟩ := h
  obtain ⟨ha,hb⟩ := mem_inter.mp hv
  have out : v ∉ W := by
    intro hvW
    obtain ⟨M,_,_,_,_,uniq⟩ := hw v hvW
    exact ne ((uniq A hA ha).trans (uniq B hB hb).symm)
  have a : A ∈ D := by rw [hD]; exact mem_filter.mpr ⟨hA,fun q => out (q.2 ha)⟩
  have b : B ∈ D := by rw [hD]; exact mem_filter.mpr ⟨hB,fun q => out (q.2 hb)⟩
  simpa only [if_pos a,if_pos b] using hf A a B b ne ⟨v,hv⟩

private lemma balanced
    (hw : ∀ v ∈ W, ∃ A ∈ T, v ∈ A ∧ 3 ≤ A.card ∧ A.card ≤ 4 ∧
      ∀ B ∈ T, v ∈ B → B = A)
    (hD : D = T.filter fun A => ¬ (A.card = 3 ∧ A ⊆ W))
    (not4 : ¬ ∃ c : T → Fin 4, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B)
    (col : ∃ c : T → Fin 5, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ f : Finset (Fin 13) → Fin 5,
    (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).Nonempty → f A ≠ f B) ∧
    (∀ i, (D.filter fun A => f A = i).Nonempty) ∧
    (∀ i j, (D.filter fun A => f A = j).card + 1 < (D.filter fun A => f A = i).card →
      (D.filter fun A => f A = i).card ≤
        (((D.filter fun A => f A = j).biUnion id) \ W).card) := by
  let proper (f : Finset (Fin 13) → Fin 5) :=
    ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).Nonempty → f A ≠ f B
  let fiber (f : Finset (Fin 13) → Fin 5) (i : Fin 5) := D.filter fun A => f A = i
  let energy (f : Finset (Fin 13) → Fin 5) := ∑ i, (fiber f i).card ^ 2
  have sub : D ⊆ T := by rw [hD];exact filter_subset ..
  have h : ∃ n, ∃ a, proper a ∧ energy a = n := by
    obtain ⟨c,hc⟩ := col
    let a (B : Finset (Fin 13)) := if h : B ∈ T then c ⟨B,h⟩ else 0
    refine ⟨_,a,?_,rfl⟩
    intro A hA B hB ne he
    simp only [a,dif_pos (sub hA),dif_pos (sub hB)]
    exact hc _ _ (fun e => ne (congrArg Subtype.val e)) he
  obtain ⟨f,hf,ef⟩ := Nat.find_spec h
  refine ⟨f,hf,?_,?_⟩
  · intro i
    by_contra hn
    have av (A : Finset (Fin 13)) (ha : A ∈ D) : f A ≠ i := fun e => hn ⟨A,mem_filter.mpr ⟨ha,e⟩⟩
    let a (A : Finset (Fin 13)) : Fin 4 :=
      ⟨if (f A).val < i.val then (f A).val else (f A).val - 1,by split <;> omega⟩
    have hp : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).Nonempty → a A ≠ a B := by
      intro A ha B hb ne he e
      apply hf A ha B hb ne he
      have eq := congrArg Fin.val e
      simp only [a] at eq
      have hA := av A ha
      have hB := av B hb
      split_ifs at eq <;> omega
    obtain ⟨g,hg⟩ := extend_isolated 0 a hD hw hp
    exact not4 ⟨fun B => g B,fun A B ne => hg _ A.2 _ B.2 (Subtype.val_injective.ne ne)⟩
  intro i j hn
  change (fiber f j).card + 1 < (fiber f i).card at hn
  let S := (fiber f j).biUnion id
  have hj : i ≠ j := by rintro rfl;omega
  have all : ∀ A : fiber f i, ∃ x : (S \ W : Finset (Fin 13)), x.val ∈ A.val := by
    intro p
    let A := p.val
    have ha : A ∈ fiber f i := p.property
    by_contra! hmissing
    obtain ⟨hA,hi⟩ := mem_filter.mp ha
    have hd : Disjoint A S := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      have hm : x ∈ W := by
        by_contra hm
        exact hmissing ⟨x,mem_sdiff.mpr ⟨hy,hm⟩⟩ hx
      obtain ⟨M,_,_,_,_,hu⟩ := hw x hm
      obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp hy
      obtain ⟨hb,hjB⟩ := mem_filter.mp hB
      have he := (hu A (sub hA) hx).trans (hu B (sub hb) hxB).symm
      exact hj (hi.symm.trans ((congrArg f he).trans hjB))
    let g (B : Finset (Fin 13)) := if B = A then j else f B
    have cg : proper g := by
      intro B hB F hF ne h
      obtain ⟨x,hxy⟩ := h
      obtain ⟨hx,hy⟩ := mem_inter.mp hxy
      by_cases e : B = A
      · subst B
        simp only [g,if_pos,if_neg ne.symm]
        exact fun e => disjoint_left.mp hd hx (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hF,e.symm⟩,hy⟩)
      by_cases e' : F = A
      · subst F
        simp only [g,if_neg ne,if_pos]
        exact fun e => disjoint_left.mp hd hy (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hB,e⟩,hx⟩)
      simpa [g,e,e'] using hf _ hB _ hF ne ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
    have he : fiber g i = (fiber f i).erase A := by
      ext B
      by_cases e : B = A
      · subst B; simp [fiber,g,hj.symm]
      simp [fiber,g,e]
    have hj' : fiber g j = insert A (fiber f j) := by
      ext B
      by_cases e : B = A
      · subst B; simp [fiber,g,hA]
      simp [fiber,g,e]
    have oth : ∑ k ∈ (univ.erase i).erase j, (fiber f k).card ^ 2 =
        ∑ k ∈ (univ.erase i).erase j, (fiber g k).card ^ 2 := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨kj,hk⟩ := mem_erase.mp hk
      have ki := (mem_erase.mp hk).1
      have e : fiber f k = fiber g k := by
        ext B
        by_cases e : B = A
        · subst B;simp [fiber,g,hi,ki.symm,kj.symm]
        simp [fiber,g,e]
      rw [e]
    have cert (a : Finset (Fin 13) → Fin 5) : energy a = (fiber a i).card ^ 2 +
        ((fiber a j).card ^ 2 + ∑ k ∈ (univ.erase i).erase j, (fiber a k).card ^ 2) := by
      unfold energy
      rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_erase.mpr ⟨hj.symm,mem_univ _⟩)]
    have hnj : A ∉ fiber f j := by simp [fiber,hi,hj]
    have h : energy f ≤ energy g := ef.le.trans (Nat.find_min' h ⟨g,cg,rfl⟩)
    rw [cert f,cert g,oth,he,hj',card_insert_of_notMem hnj,card_erase_of_mem ha] at h
    have hpos := card_pos.mpr (show (fiber f i).Nonempty from ⟨_,ha⟩)
    have heq : (fiber f i).card = ((fiber f i).card - 1) + 1 := by omega
    have bound : (fiber f i).card ≤ (fiber f j).card + 1 := by
      nlinarith only [h,congrArg (fun n : ℕ => n^2) heq,heq]
    omega
  choose t ht using all
  have inj : Function.Injective t := by
    intro a d h
    obtain ⟨ha,hca⟩ := mem_filter.mp a.2
    obtain ⟨hd,hcd⟩ := mem_filter.mp d.2
    by_contra e
    have ht' := ht a
    rw [h] at ht'
    exact hf _ ha _ hd (Subtype.val_injective.ne e)
      ⟨_,mem_inter.mpr ⟨ht',ht d⟩⟩ (hca.trans hcd.symm)
  have := Fintype.card_le_of_injective t inj
  rw [Fintype.card_coe,Fintype.card_coe] at this
  exact this

private lemma saturate {E P : Finset (Finset (Fin 13))}
    (hE : ∀ e ∈ E, e.card = 2) (sub : P ⊆ E)
    {g : Finset (Fin 13) → Fin 5}
    (hg : ∀ A ∈ T ∪ P, ∀ B ∈ T ∪ P, A ≠ B → (A ∩ B).Nonempty → g A ≠ g B) :
    ∃ (R : Finset (Finset (Fin 13))) (r : Finset (Fin 13) → Fin 5),
      P ⊆ R ∧ R ⊆ E ∧
      (∀ A ∈ T ∪ R, ∀ B ∈ T ∪ R, A ≠ B → (A ∩ B).Nonempty → r A ≠ r B) ∧
      ∀ e ∈ E \ R, ¬ e ⊆ univ.filter fun v => ((T ∪ R).filter fun b => v ∈ b).card ≤ 2 := by
  let good (R : Finset (Finset (Fin 13))) := P ⊆ R ∧
    ∃ r : Finset (Fin 13) → Fin 5,
      ∀ A ∈ T ∪ R, ∀ B ∈ T ∪ R, A ≠ B → (A ∩ B).Nonempty → r A ≠ r B
  let F := E.powerset.filter good
  have hp : P ∈ F := mem_filter.mpr ⟨mem_powerset.mpr sub,Subset.refl _,g,hg⟩
  obtain ⟨R,hR,maxR⟩ := exists_max_image F Finset.card ⟨_,hp⟩
  obtain ⟨hr,hp,r,hrp⟩ := mem_filter.mp hR
  replace hr := mem_powerset.mp hr
  refine ⟨R,r,hp,hr,hrp,?_⟩
  intro e he hin
  obtain ⟨heE,heR⟩ := mem_sdiff.mp he
  let H (v : Fin 13) := (T ∪ R).filter fun b => v ∈ b
  let bad := (e.biUnion H).image r
  have small : bad.card < 5 := by
    have b : (e.biUnion H).card ≤ ∑ v ∈ e, (H v).card := card_biUnion_le
    have h := sum_le_sum (s := e) (f := fun v => (H v).card) (g := fun _ => 2)
      fun v hv => (mem_filter.mp (hin hv)).2
    have h4 : bad.card ≤ ∑ _ ∈ e, 2 := card_image_le.trans (b.trans h)
    simpa [hE e heE] using (show bad.card < (∑ _ ∈ e, 2) + 1 from Nat.lt_succ_of_le h4)
  obtain ⟨i,_,hi⟩ := not_subset.mp (show ¬ (univ : Finset (Fin 5)) ⊆ bad by
    intro h;have := card_le_card h;simp at this;omega)
  have avoid (B) (hb : B ∈ T ∪ R) (h : (e ∩ B).Nonempty) : r B ≠ i := by
    obtain ⟨v,hv⟩ := h
    obtain ⟨hv₁,hv₂⟩ := mem_inter.mp hv
    exact fun q => hi (mem_image.mpr ⟨B,mem_biUnion.mpr ⟨_,hv₁,mem_filter.mpr ⟨hb,hv₂⟩⟩,q⟩)
  have mid (B) (hb : B ∈ T ∪ insert e R) (ne : B ≠ e) : B ∈ T ∪ R := by
    simpa only [mem_union,mem_insert,ne,false_or] using hb
  have he' : insert e R ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨heE,hr⟩),
      hp.trans (subset_insert ..),fun A => if A = e then i else r A,?_⟩
    intro A hA B hB ne hi
    by_cases a : A = e
    · subst A
      simp only [if_pos,if_neg ne.symm]
      exact (avoid B (mid B hB ne.symm) hi).symm
    by_cases b : B = e
    · subst B
      simp only [if_pos,if_neg ne]
      exact avoid A (mid A hA ne) (by rwa [inter_comm])
    simpa only [if_neg a,if_neg b] using hrp _ (mid _ hA a) _ (mid _ hB b) ne hi
  have := maxR _ he'
  rw [card_insert_of_notMem heR] at this
  omega

private lemma charge {E : Finset (Finset (Fin 13))}
    (hE : ∀ e ∈ E, e.card = 2) (hT : ∀ b ∈ T, 3 ≤ b.card ∧ b.card ≤ 5)
    (count : 55 ≤ T.card + E.card)
    (deg : ∀ v : Fin 13, (E.filter fun b => v ∈ b).card +
      ∑ b ∈ T.filter (fun b => v ∈ b), (b.card - 1) = 12) :
    (∑ b ∈ T, (3 * b.card - 7)) ≤ 23 := by
  have sd : (∑ v : Fin 13, (E.filter fun b => v ∈ b).card) = 2 * E.card := by
    calc
      _ = ∑ v : Fin 13, ∑ b ∈ E, if v ∈ b then 1 else 0 := by
        simp_rw [← sum_filter];simp
      _ = ∑ b ∈ E, 2 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro b hb
        rw [← sum_filter]
        have he : univ.filter (fun v => v ∈ b) = b := by ext;simp
        simp [he,hE b hb]
      _ = _ := by simp [Nat.mul_comm]
  have st : (∑ v : Fin 13, ∑ b ∈ T.filter (fun b => v ∈ b), (b.card - 1)) =
      ∑ b ∈ T, b.card * (b.card - 1) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro b hb
    rw [← sum_filter]
    have he : univ.filter (fun v => v ∈ b) = b := by ext;simp
    simp [he]
  have hs := sum_congr (rfl : (univ : Finset (Fin 13)) = univ) (fun v _ => deg v)
  rw [sum_add_distrib,sd,st] at hs
  norm_num at hs
  have bound : (∑ b ∈ T, (3*b.card-7)) * 2 + T.card * 2 ≤
      ∑ b ∈ T, b.card * (b.card-1) := by
    have eq : T.card * 2 = ∑ _ ∈ T, 2 := by simp
    rw [sum_mul,eq,← sum_add_distrib]
    apply sum_le_sum
    intro b hb
    obtain ⟨lo,hi⟩ := hT b hb
    interval_cases b.card <;> decide
  omega

private lemma residual_degree {E P R : Finset (Finset (Fin 13))} {z : Fin 13}
    (hT : ∀ b ∈ T, 3 ≤ b.card) (pr : P ⊆ R) (re : R ⊆ E)
    (deg : ∀ v : Fin 13, (E.filter fun b => v ∈ b).card +
      ∑ b ∈ T.filter (fun b => v ∈ b), (b.card - 1) = 12)
    (out : ∀ u : Fin 13, (∀ b ∈ T, u ∉ b) →
      u = z ∧ 4 ≤ (P.filter fun e => u ∈ e).card)
    (marked : ∀ b ∈ T, ∀ v ∈ b, b.card ≤ 4 → (∀ a ∈ T, v ∈ a → a = b) →
      5 ≤ b.card + (P.filter fun e => v ∈ e).card ∧
      (v ≠ z → b.card = 3 → 3 ≤ (P.filter fun e => v ∈ e).card))
    (v : Fin 13) :
    ((E.filter fun b => v ∈ b) \ R).card ≤ 8 ∧
      (((E.filter fun b => v ∈ b) \ R).card = 8 → v = z ∨
        ((T ∪ R).filter fun b => v ∈ b).card ≤ 2) := by
  let H := T.filter fun b => v ∈ b
  let K := R.filter fun b => v ∈ b
  let d := ((E.filter fun b => v ∈ b) \ R).card
  have heq : (E.filter fun b => v ∈ b) ∩ R = K := by
    ext b
    simp only [mem_inter,mem_filter,K]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨re h.1,h.2⟩,h.1⟩⟩
  have sum : d + K.card + ∑ b ∈ H, (b.card - 1) = 12 := by
    unfold d
    rw [← heq,card_sdiff_add_card_inter]
    exact deg v
  have hc : ((T ∪ R).filter fun b => v ∈ b).card ≤ H.card + K.card := by
    rw [filter_union]
    exact card_union_le ..
  have hits : (P.filter fun e => v ∈ e).card ≤ K.card := card_le_card (filter_subset_filter _ pr)
  change d ≤ 8 ∧ (d = 8 → v = z ∨ _)
  by_cases he : H = ∅
  · obtain ⟨e,h⟩ := out v fun b hb hv => by
      have hm : b ∈ H := mem_filter.mpr ⟨hb,hv⟩
      simp [he] at hm
    rw [he,sum_empty] at sum
    exact ⟨by omega,fun _ => Or.inl e⟩
  by_cases hs : H.card = 1
  · obtain ⟨b,hb⟩ := card_eq_one.mp hs
    have hm : b ∈ H := by simp [hb]
    obtain ⟨ht,hv⟩ := mem_filter.mp hm
    rw [hb,sum_singleton] at sum
    have lo := hT b ht
    by_cases hi : b.card ≤ 4
    · have one (a) (ha : a ∈ T) (hv : v ∈ a) : a = b := by
        have hh : a ∈ H := mem_filter.mpr ⟨ha,hv⟩
        rwa [hb,mem_singleton] at hh
      obtain ⟨h₁,h₂⟩ := marked b ht v hv hi one
      refine ⟨by omega,fun hd => or_iff_not_imp_left.mpr fun ne => ?_⟩
      specialize h₂ ne
      omega
    omega
  have h2 : 2 * H.card ≤ ∑ b ∈ H, (b.card - 1) := by
    calc
      _ = ∑ _ ∈ H, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun b hb => by have := hT b (mem_filter.mp hb).1;omega
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  omega

private lemma seed (dense : H1) (sparse : H2)
    (size : ∀ A ∈ T, 3 ≤ A.card ∧ A.card ≤ 5)
    (cost : (∑ A ∈ T, (3 * A.card - 7)) ≤ 23)
    (cover : 12 ≤ (T.biUnion id).card)
    (not4 : ¬ ∃ c : T → Fin 4, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B)
    (col : ∃ c : T → Fin 5, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ (P : Finset (Finset (Fin 13))) (g : Finset (Fin 13) → Fin 5) (z : Fin 13),
      (∀ e ∈ P, e.card = 2 ∧ ¬ ∃ A ∈ T, e ⊆ A) ∧
      (∀ A ∈ T ∪ P, ∀ B ∈ T ∪ P, A ≠ B → (A ∩ B).Nonempty → g A ≠ g B) ∧
      (∀ u : Fin 13, (∀ b ∈ T, u ∉ b) → u = z ∧ 4 ≤ (P.filter fun e => u ∈ e).card) ∧
      (∀ b ∈ T, ∀ v ∈ b, b.card ≤ 4 → (∀ a ∈ T, v ∈ a → a = b) →
        5 ≤ b.card + (P.filter fun e => v ∈ e).card ∧
        (v ≠ z → b.card = 3 → 3 ≤ (P.filter fun e => v ∈ e).card)) := by
  let U := univ \ T.biUnion id
  let W := univ.filter fun v : Fin 13 => ∃ A ∈ T, v ∈ A ∧ 3 ≤ A.card ∧ A.card ≤ 4 ∧
    ∀ B ∈ T, v ∈ B → B = A
  let D := T.filter fun A => ¬ (A.card = 3 ∧ A ⊆ W)
  have hw : ∀ v ∈ W, ∃ A ∈ T, v ∈ A ∧ 3 ≤ A.card ∧ A.card ≤ 4 ∧
      ∀ B ∈ T, v ∈ B → B = A := fun _ hv => (mem_filter.mp hv).2
  have hu : ∀ v ∈ U, ∀ A ∈ T, v ∉ A := fun _ hv A ha hm =>
    (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨A,ha,hm⟩)
  have hc : U.card ≤ 1 := by
    rw [show U = univ \ T.biUnion id from rfl,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]; omega
  obtain ⟨f,hf,hn,hb⟩ := balanced (D := D) hw rfl not4 col
  have hs :
    ∃ (P : Finset (Finset (Fin 13))) (g : Finset (Fin 13) → Fin 5) (z : Fin 13),
      (∀ e ∈ P, e.card = 2 ∧ ¬ ∃ A ∈ T, e ⊆ A) ∧
      (∀ A ∈ T ∪ P, ∀ B ∈ T ∪ P, A ≠ B → (A ∩ B).Nonempty → g A ≠ g B) ∧
      (∀ u ∈ U, u = z ∧ 4 ≤ (P.filter fun e => u ∈ e).card) ∧
      (∀ A ∈ T, ∀ v ∈ W, v ∈ A →
        5 ≤ A.card + (P.filter fun e => v ∈ e).card ∧
        (v ≠ z → A.card = 3 → 3 ≤ (P.filter fun e => v ∈ e).card)) := by
    by_cases h : 7 ≤ W.card
    · obtain ⟨a,ha⟩ := extend_isolated 0 f (T := T) (D := D) rfl hw hf
      obtain ⟨P,g,z,p,q,r,s,_⟩ := dense T W U h hw hu hc a ha
      exact ⟨P,g,z,p,q,r,s⟩
    obtain ⟨P,g,z,p,q,r,s,_⟩ := sparse T W U (by omega) hw hu hc size cost f hf hn hb
    exact ⟨P,g,z,p,q,r,s⟩
  obtain ⟨P,g,z,p,q,r,s⟩ := hs
  refine ⟨P,g,z,p,q,?_,?_⟩
  · intro u he
    apply r
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    obtain ⟨b,hb,hu⟩ := mem_biUnion.mp h
    exact he b hb hu
  intro b hb v hv hi one
  exact s b hb v (mem_filter.mpr ⟨mem_univ _,b,hb,hv,(size b hb).1,hi,one⟩) hv

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro dense sparse L hsize hlin hcov _ hcount _ _ hbound hcover not4 col
  let E := L.filter fun e => e.card = 2
  let T := L.filter fun b => 3 ≤ b.card
  have hE : ∀ b ∈ E, b.card = 2 := fun _ hb => (mem_filter.mp hb).2
  have hT : ∀ b ∈ T, 3 ≤ b.card ∧ b.card ≤ 5 :=
    fun b hb => ⟨(mem_filter.mp hb).2,hbound b (mem_filter.mp hb).1⟩
  have count : 55 ≤ T.card + E.card := by
    have ht : L ⊆ T ∪ E := by
      intro b hb
      have := hsize _ hb
      by_cases h : 3 ≤ b.card
      · exact mem_union_left _ (mem_filter.mpr ⟨hb,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hb,by omega⟩)
    exact hcount.trans ((card_le_card ht).trans (card_union_le ..))
  have deg := deg_L2_add_sum_L3 L hsize hlin hcov
  obtain ⟨P,g,z,hP,hg,ho,hw⟩ := seed dense sparse hT (charge hE hT count deg) hcover not4 col
  have sub : P ⊆ E := by
    intro e he
    obtain ⟨he2,free⟩ := hP e he
    obtain ⟨x,y,ne,xy⟩ := card_eq_two.mp he2
    obtain ⟨A,hA,hx,hy⟩ := hcov x y ne
    have sub : e ⊆ A := by
      rw [xy];exact insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
    have small : ¬ 3 ≤ A.card := fun h => free ⟨A,mem_filter.mpr ⟨hA,h⟩,sub⟩
    exact mem_filter.mpr ⟨(eq_of_subset_of_card_le sub (by omega)).symm ▸ hA,he2⟩
  obtain ⟨R,r,pr,re,hr,ind⟩ := saturate hE sub hg
  have hd := residual_degree (T := T) (fun b hb => (hT b hb).1) pr re deg ho hw
  let N (i : Fin 5) := R.filter fun e => r e = i
  have all : univ.biUnion N = R := by ext;simp [N]
  have proper := E19H4CorePort.color_of_match_absorb_fournier L L (Subset.refl _) hsize 5
    (fun b => r b) N
  apply proper
  · intro A B ne he
    exact hr _ (mem_union_left _ A.2) _ (mem_union_left _ B.2) (Subtype.val_injective.ne ne) he
  · intro i e he b hb ne
    obtain ⟨eR,ei⟩ := mem_filter.mp he
    obtain ⟨bR,bi⟩ := mem_filter.mp hb
    exact disjoint_left.mpr fun x hx hy => hr _ (mem_union_right _ eR) _ (mem_union_right _ bR)
      ne ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (ei.trans bi.symm)
  · intro A e he
    obtain ⟨eR,eq⟩ := mem_filter.mp he
    have ne : A.val ≠ e := by
      have hi := (hT A.val A.2).1
      have lo := hE _ (re eR)
      intro h;rw [h] at hi;omega
    exact disjoint_left.mpr fun x hx hy => hr _ (mem_union_left _ A.2) _ (mem_union_right _ eR)
      ne ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ eq.symm
  · intro v
    rw [all,deg_L2_eq]
    exact Nat.add_le_add_left (hd v).1 5
  intro B hB hn
  rw [all] at hB ⊢
  refine forest_of_indep_plus_center (fun e he => hE e (mem_sdiff.mp he).1) _ ind z ?_ hn
  intro v hv
  have h := (mem_filter.mp (hB hv)).2
  rw [deg_L2_eq] at h
  apply mem_insert.mpr
  exact ((hd v).2 (Nat.add_left_cancel (show 5 + _ = 5 + 8 from h))).imp_right
    fun hv => mem_filter.mpr ⟨mem_univ _,hv⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
