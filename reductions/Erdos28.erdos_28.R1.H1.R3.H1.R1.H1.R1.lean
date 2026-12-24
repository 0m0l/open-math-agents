import OMAReductions.R_Erdos28_erdos_28_R1_H1_R3_H1_R1

/-!
# Short differences and irredundant translate covers

On the first 165 sites the cap and coverage force at least 19 elements.
At size 18 the sum energy is at most 714. At most three elements can
exceed 82, so the short differences alone raise the energy to at least
716, counting the zero difference separately.

Above 164, two new elements cannot jointly supply a sum through 329.
Thus the missing sums form a translate covering problem with at most
15 shifts through 328. Keep only an irredundant cover. If no available shift reaches 329, the new element 329
must fit into the residual capacity at every translated site. Otherwise
we thin the cover through 329 using only shifts at most 328.
-/

namespace OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H1_R1

open Finset AdditiveCombinatorics

private def plus (p : ℕ × ℕ) := p.1 + p.2
private def diff (p : ℕ × ℕ) := 164 + p.1 - p.2

private def mult (A : Finset ℕ) (g : ℕ × ℕ → ℕ) (n : ℕ) :=
  ((A ×ˢ A).filter fun p => g p = n).card

private lemma rep (A : Finset ℕ) (n : ℕ) :
    mult A plus n = sumRep (A : Set ℕ) n := by
  rw [sumRep_def]
  unfold mult
  congr 1
  ext p
  simp only [mem_filter, mem_product, mem_coe, HasAntidiagonal.mem_antidiagonal]
  unfold plus
  tauto

private lemma count (A : Finset ℕ) (g : ℕ × ℕ → ℕ) (D : Finset ℕ) :
    ∑ n ∈ D, mult A g n = ((A ×ˢ A).filter fun p => g p ∈ D).card :=
  sum_card_fiberwise_eq_card_filter _ _ _

private lemma mass (A : Finset ℕ) (g : ℕ × ℕ → ℕ)
    (hg : ∀ p ∈ A ×ˢ A, g p ≤ 328) :
    ∑ n ∈ Iic 328, mult A g n = A.card * A.card := by
  rw [count, filter_true_of_mem (fun p hp => mem_Iic.mpr (hg p hp)), card_product]

private lemma energy (A : Finset ℕ) (g : ℕ × ℕ → ℕ)
    (hg : ∀ p ∈ A ×ˢ A, g p ≤ 328) :
    ∑ n ∈ Iic 328, mult A g n ^ 2 =
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun z => g z.1 = g z.2).card := by
  let P := A ×ˢ A
  let E := (P ×ˢ P).filter fun z => g z.1 = g z.2
  have incl : ∀ z ∈ E, g z.1 ∈ Iic 328 := fun z hz =>
    mem_Iic.mpr (hg _ (mem_product.mp (mem_filter.mp hz).1).1)
  have h := sum_card_fiberwise_eq_card_filter E (Iic 328) (fun z => g z.1)
  rw [filter_true_of_mem incl] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro n _
  have he : (E.filter fun z => g z.1 = n) =
      (P.filter fun p => g p = n) ×ˢ (P.filter fun p => g p = n) := by
    ext z
    simp only [E, mem_filter, mem_product]
    grind
  rw [he, card_product, sq]
  rfl

private lemma switch (A : Finset ℕ) (ha : ∀ a ∈ A, a ≤ 164) :
    ∑ n ∈ Iic 328, mult A plus n ^ 2 = ∑ n ∈ Iic 328, mult A diff n ^ 2 := by
  have hb (p : ℕ × ℕ) (hp : p ∈ A ×ˢ A) : p.1 ≤ 164 ∧ p.2 ≤ 164 :=
    ⟨ha _ (mem_product.mp hp).1, ha _ (mem_product.mp hp).2⟩
  rw [energy A plus (fun p hp => by unfold plus; have := hb p hp; omega),
      energy A diff (fun p hp => by unfold diff; have := hb p hp; omega)]
  let f := fun z : (ℕ × ℕ) × (ℕ × ℕ) => ((z.1.1, z.2.1), (z.2.2, z.1.2))
  let j := fun z : (ℕ × ℕ) × (ℕ × ℕ) => ((z.1.1, z.2.2), (z.1.2, z.2.1))
  refine card_nbij' f j ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro z hz
    simp only [mem_coe, mem_filter, mem_product, f] at hz ⊢
    simp only [plus, diff] at hz ⊢
    exact ⟨⟨⟨hz.1.1.1,hz.1.2.1⟩,hz.1.2.2,hz.1.1.2⟩, by omega⟩
  · intro z hz
    simp only [mem_coe, mem_filter, mem_product, j] at hz ⊢
    simp only [plus, diff] at hz ⊢
    have := ha _ hz.1.1.2
    have := ha _ hz.1.2.2
    exact ⟨⟨⟨hz.1.1.1,hz.1.2.2⟩,hz.1.1.2,hz.1.2.1⟩, by omega⟩

/-- On a covered site the multiplicity r is at least two unless it
comes from a double. Thus r² + 14 ≤ 9r with a correction of six
per possible double. The same exceptions cost one each in the mass
estimate, leaving at most twelve ordered pairs above 164. -/
private lemma sum_bounds (A : Finset ℕ) (ha : ∀ a ∈ A, a ≤ 164)
    (hc : A.card = 18) (cover : ∀ n ≤ 164, ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    (cap : ∀ n ≤ 328, mult A plus n ≤ 7) :
    (∑ n ∈ Iic 328, mult A plus n ^ 2) ≤ 714 ∧ 15 ≤ (A.filter (· ≤ 82)).card := by
  let D := A.image fun a => a + a
  let r := mult A plus
  have base (n : ℕ) (hn : n ≤ 164) : 2 ≤ r n + (if n ∈ D then 1 else 0) := by
    obtain ⟨a,ha',b,hb,e⟩ := cover n hn
    let F := (A ×ˢ A).filter fun p => plus p = n
    have h : (a,b) ∈ F := mem_filter.mpr ⟨mem_product.mpr ⟨ha',hb⟩,e⟩
    change 2 ≤ F.card + _
    by_cases he : a = b
    · have hd : n ∈ D := mem_image.mpr ⟨a,ha',by omega⟩
      rw [if_pos hd]
      have := card_pos.mpr (show F.Nonempty from ⟨_,h⟩)
      omega
    · have h' : (b,a) ∈ F := mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha'⟩, (add_comm b a).trans e⟩
      have := one_lt_card.mpr ⟨_,h,_,h',fun eq => he (congrArg Prod.fst eq)⟩
      omega
  have m : ∑ n ∈ Iic 328, r n = 324 := by
    rw [mass A plus (by
      intro p hp
      have := ha _ (mem_product.mp hp).1
      have := ha _ (mem_product.mp hp).2
      unfold plus
      omega), hc]
  have d : (∑ n ∈ Iic 328, if n ∈ D then 1 else 0) ≤ 18 := by
    rw [← card_filter]
    exact (card_le_card (show (Iic 328).filter (· ∈ D) ⊆ D from
      fun _ h => (mem_filter.mp h).2)).trans (card_image_le.trans hc.le)
  have cut : (Iic 328).filter (· ≤ 164) = Iic 164 := by
    ext i
    simp only [mem_filter,mem_Iic]
    omega
  have c : (∑ n ∈ Iic 328, if n ≤ 164 then 1 else 0) = 165 := by
    rw [← card_filter, cut, Nat.card_Iic]
  constructor
  · have point (n : ℕ) (hn : n ∈ Iic 328) :
        r n ^ 2 + 14 * (if n ≤ 164 then 1 else 0) ≤
          9 * r n + 6 * (if n ∈ D then 1 else 0) := by
      have hu : r n ≤ 7 := cap n (mem_Iic.mp hn)
      split_ifs with h hd
      · have := base n h
        rw [if_pos hd] at this
        nlinarith
      · have := base n h
        rw [if_neg hd] at this
        nlinarith
      · nlinarith
      · nlinarith
    have ht := sum_le_sum point
    simp only [sum_add_distrib, ← mul_sum, c, m] at ht
    change (∑ n ∈ Iic 328, r n ^ 2) ≤ 714
    omega
  · have h := sum_le_sum (s := Iic 164) (fun n hn => base n (mem_Iic.mp hn))
    have hD := sum_le_sum_of_subset (f := fun n => if n ∈ D then 1 else 0)
      (show Iic 164 ⊆ Iic 328 from Iic_subset_Iic.mpr (by decide))
    rw [sum_const, smul_eq_mul, Nat.card_Iic, sum_add_distrib, count] at h
    let B := A.filter (fun x => ¬ x ≤ 82)
    have inc : B ×ˢ B ⊆ (A ×ˢ A).filter (fun p => plus p ∉ Iic 164) := by
      intro p hp
      obtain ⟨ha',hb⟩ := mem_product.mp hp
      obtain ⟨ha1,ha2⟩ := mem_filter.mp ha'
      obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨mem_product.mpr ⟨ha1,hb1⟩, ?_⟩
      rw [mem_Iic]
      unfold plus
      omega
    have hB := card_le_card inc
    rw [card_product] at hB
    have partition := card_filter_add_card_filter_not (s := A ×ˢ A) (fun p => plus p ∈ Iic 164)
    rw [card_product,hc] at partition
    have hsmall : B.card ≤ 3 := by
      by_contra! hf
      have := Nat.mul_le_mul hf hf
      omega
    have := card_filter_add_card_filter_not (s := A) (· ≤ 82)
    unfold B at hsmall
    omega

/-- Within distance 82 use r² + 2 ≥ 3r for integral multiplicities.
At zero difference, r ≥ 18 adds a further 272. Outside this window
the diagonal contribution r suffices. -/
private lemma difference_bound (A : Finset ℕ) (ha : ∀ a ∈ A, a ≤ 164)
    (hc : A.card = 18) (hs : 15 ≤ (A.filter (· ≤ 82)).card) :
    716 ≤ ∑ n ∈ Iic 328, mult A diff n ^ 2 := by
  let r := mult A diff
  let D := Icc 82 246
  have zero : 18 ≤ r 164 := by
    have inc : (A.image fun a => (a,a)) ⊆ (A ×ˢ A).filter (fun p => diff p = 164) := by
      intro p hp
      obtain ⟨a,h,rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h,h⟩,by simp [diff]⟩
    have h := card_le_card inc
    rw [card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he),hc] at h
    exact h
  have short : 225 ≤ ∑ n ∈ D, r n := by
    let B := A.filter (· ≤ 82)
    have inc : B ×ˢ B ⊆ (A ×ˢ A).filter (fun p => diff p ∈ D) := by
      intro p hp
      obtain ⟨ha',hb⟩ := mem_product.mp hp
      obtain ⟨ha1,ha2⟩ := mem_filter.mp ha'
      obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨mem_product.mpr ⟨ha1,hb1⟩,mem_Icc.mpr ?_⟩
      unfold diff
      omega
    rw [count]
    have h := card_le_card inc
    rw [card_product] at h
    exact (Nat.mul_le_mul hs hs).trans h
  have m : ∑ n ∈ Iic 328, r n = 324 := by
    rw [mass A diff (by
      intro p hp
      have := ha _ (mem_product.mp hp).1
      unfold diff
      omega),hc]
  have point (n : ℕ) (_hn : n ∈ Iic 328) :
      r n + 2 * (if n ∈ D then r n else 0) + (if n = 164 then 272 else 0) ≤
        r n ^ 2 + 2 * (if n ∈ D then 1 else 0) := by
    by_cases he : n = 164
    · subst n
      rw [if_pos (show 164 ∈ D from by decide), if_pos rfl, if_pos (show 164 ∈ D from by decide)]
      nlinarith
    rw [if_neg he]
    split
    · by_cases h : r n ≤ 1
      · nlinarith
      · nlinarith
    · exact by simpa using Nat.le_self_pow (by decide : 2 ≠ 0) (r n)
  have h := sum_le_sum point
  have hd : (Iic 328).filter (· ∈ D) = D := by
    ext i
    simp only [mem_filter, mem_Iic, D, mem_Icc]
    omega
  have hcard : D.card = 165 := by rw [Nat.card_Icc]
  simp only [sum_add_distrib, ← mul_sum, m, sum_ite_eq', if_pos (show 164 ∈ Iic 328 by decide),
    ← sum_filter, hd, sum_const, smul_eq_mul, hcard] at h
  change 716 ≤ ∑ n ∈ Iic 328, r n ^ 2
  omega

private lemma cap_mono {S T : Finset ℕ} (h : T ⊆ S) (n : ℕ) :
    sumRep (T : Set ℕ) n ≤ sumRep (S : Set ℕ) n := by
  rw [← rep, ← rep]
  exact card_le_card (filter_subset_filter _ (product_subset_product h h))

private lemma terminal {S T : Finset ℕ} (h : T ⊆ S) (ht : ∀ x ∈ T, x ≤ 328)
    (hs : 329 ∈ S) (a : ℕ) (ha : a ∈ T) :
    sumRep (T : Set ℕ) (329+a) + 2 ≤ sumRep (S : Set ℕ) (329+a) := by
  let F (U : Finset ℕ) := (U ×ˢ U).filter (fun p => plus p = 329+a)
  have ha' := ht a ha
  have hnot : 329 ∉ T := by intro e; have := ht _ e; omega
  have h1 : (329,a) ∉ F T := fun e => hnot (mem_product.mp (mem_filter.mp e).1).1
  have h2 : (a,329) ∉ insert (329,a) (F T) := by
    intro e
    rcases mem_insert.mp e with e|e
    · have : a = 329 := congrArg Prod.fst e
      omega
    · exact hnot (mem_product.mp (mem_filter.mp e).1).2
  have inc : insert (a,329) (insert (329,a) (F T)) ⊆ F S := by
    refine insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h ha,hs⟩, add_comm _ _⟩, ?_⟩
    exact insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs,h ha⟩, rfl⟩,
      filter_subset_filter _ (product_subset_product h h)⟩
  have hc := card_le_card inc
  rw [card_insert_of_notMem h2, card_insert_of_notMem h1] at hc
  rw [← rep, ← rep]
  exact hc

open scoped Classical

/-- A cover of D by translates can be thinned until every shift owns a private site. -/
private lemma thin (A D U : Finset ℕ)
    (h : ∀ n ∈ D, ∃ x ∈ U, ∃ a ∈ A, x + a = n) :
    ∃ B ⊆ U, (∀ n ∈ D, ∃ x ∈ B, ∃ a ∈ A, x + a = n) ∧
      ∀ x ∈ B, ∃ n ∈ D, (∃ a ∈ A, x + a = n) ∧
        ∀ y ∈ B, ∀ a ∈ A, y + a = n → y = x := by
  let C (B : Finset ℕ) := ∀ n ∈ D, ∃ x ∈ B, ∃ a ∈ A, x + a = n
  let P := U.powerset.filter C
  obtain ⟨B,hB,hmin⟩ := exists_min_image P card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨hsub,hcov⟩ := mem_filter.mp hB
  refine ⟨B,mem_powerset.mp hsub,hcov,?_⟩
  intro x hx
  have hn : ¬ C (B.erase x) := by
    intro he
    exact (card_erase_lt_of_mem hx).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset x B).trans (mem_powerset.mp hsub)),he⟩))
  unfold C at hn
  push Not at hn
  obtain ⟨n,hd,hn⟩ := hn
  have hu (y : ℕ) (hy : y ∈ B) (a : ℕ) (ha : a ∈ A) (e : y + a = n) : y = x := by
    by_contra hne
    exact hn y (mem_erase.mpr ⟨hne,hy⟩) a ha e
  obtain ⟨y,hy,a,ha,e⟩ := hcov n hd
  exact ⟨n,hd,⟨a,ha,by rw [← hu y hy a ha e,e]⟩,hu⟩

/-- The last site can be reached by a translate starting at most at 328. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Iic 164 → 19 ≤ A.card →
    (∀ n ≤ 164, ∃ a ∈ A, ∃ b ∈ A, a + b = n) →
    (∀ n ≤ 328, sumRep (A : Set ℕ) n ≤ 7) →
    let D := (Icc 165 329).filter (fun n => ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    ∀ B : Finset ℕ, B ⊆ Icc 165 328 → A.card + B.card ≤ 34 →
      (∀ n ∈ D, ∃ x ∈ B, ∃ a ∈ A, x + a = n) →
      (∀ x ∈ B, ∃ n ∈ D, (∃ a ∈ A, x + a = n) ∧
        ∀ y ∈ B, ∀ a ∈ A, y + a = n → y = x) →
      ∃ n ≤ 656, 7 < sumRep (↑(A ∪ B) : Set ℕ) n

/-- If 329 is still missing, inserting it needs two places at every translated site. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Iic 164 → 19 ≤ A.card →
    (∀ n ≤ 164, ∃ a ∈ A, ∃ b ∈ A, a + b = n) →
    (∀ n ≤ 328, sumRep (A : Set ℕ) n ≤ 7) →
    let D := (Icc 165 328).filter (fun n => ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    ∀ B : Finset ℕ, B ⊆ Icc 165 328 → A.card + B.card ≤ 34 →
      (∀ n ∈ D, ∃ x ∈ B, ∃ a ∈ A, x + a = n) →
      (∀ x ∈ B, ∃ n ∈ D, (∃ a ∈ A, x + a = n) ∧
        ∀ y ∈ B, ∀ a ∈ A, y + a = n → y = x) →
      (∀ x ∈ B, ∀ a ∈ A, x + a ≠ 329) →
      (∀ n ≤ 656, sumRep (↑(A ∪ B) : Set ℕ) n ≤ 7) →
      ∃ a ∈ A ∪ B, 5 < sumRep (↑(A ∪ B) : Set ℕ) (329+a)

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1.H1 := by
  intro hi ht S _ cover _ _ _ h18 _ _ _ h34
  by_contra! cap
  let A := S.filter (· ≤ 164)
  let U := S.filter (fun x => 165 ≤ x ∧ x ≤ 328)
  have hAS : A ⊆ S := filter_subset _ _
  have hUS : U ⊆ S := filter_subset _ _
  have small (a : ℕ) (ha : a ∈ A) : a ≤ 164 := (mem_filter.mp ha).2
  have box : A ⊆ Iic 164 := fun a ha => mem_Iic.mpr (small a ha)
  have pre (n : ℕ) (hn : n ≤ 164) : ∃ a ∈ A, ∃ b ∈ A, a + b = n := by
    obtain ⟨a,ha,b,hb,e⟩ := cover n (by omega)
    exact ⟨a,mem_filter.mpr ⟨ha,by omega⟩,b,mem_filter.mpr ⟨hb,by omega⟩,e⟩
  have acap (n : ℕ) (hn : n ≤ 328) : sumRep (A : Set ℕ) n ≤ 7 :=
    (cap_mono hAS n).trans (cap n (by omega))
  have h19 : 19 ≤ A.card := by
    change 18 ≤ A.card at h18
    by_contra! hn
    have e : A.card = 18 := by omega
    obtain ⟨up,hs⟩ := sum_bounds A small e pre (fun n h => by rw [rep]; exact acap n h)
    rw [switch A small] at up
    exact (show 714 < 716 by decide).not_ge ((difference_bound A small e hs).trans up)
  have limits (B : Finset ℕ) (hB : B ⊆ U) :
      B ⊆ Icc 165 328 ∧ A.card + B.card ≤ 34 ∧
      A ∪ B ⊆ S ∧ ∀ x ∈ A ∪ B, x ≤ 328 := by
    have hb : B ⊆ Icc 165 328 := fun _ h => mem_Icc.mpr (mem_filter.mp (hB h)).2
    have hd : Disjoint A B := disjoint_left.mpr (fun a ha h => by
      have := small a ha
      have := (mem_Icc.mp (hb h)).1
      omega)
    have sub : A ∪ B ⊆ S := union_subset hAS (hB.trans hUS)
    have bound (x : ℕ) (hx : x ∈ A ∪ B) : x ≤ 328 := by
      rcases mem_union.mp hx with h|h
      · exact (small x h).trans (by decide)
      · exact (mem_Icc.mp (hb h)).2
    refine ⟨hb,?_,sub,bound⟩
    rw [← card_union_of_disjoint hd]
    exact (card_le_card (show A ∪ B ⊆ S.filter (· ≤ 328) from
      fun x hx => mem_filter.mpr ⟨sub hx,bound x hx⟩)).trans (mem_Icc.mp h34).2
  let holes (t : ℕ) := (Icc 165 t).filter (fun n => ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n)
  have liftGap (n : ℕ) (hn : n ∈ holes 329) :
      (∃ x ∈ U, ∃ a ∈ A, x + a = n) ∨ (n = 329 ∧ 329 ∈ S) := by
    obtain ⟨hbox,hm⟩ := mem_filter.mp hn
    have hle := (mem_Icc.mp hbox).2
    obtain ⟨a,ha,b,hb,e⟩ := cover n (by omega)
    have step (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (ex : x + y = n) (h : 164 < x) :
        (∃ u ∈ U, ∃ v ∈ A, u + v = n) ∨ (n = 329 ∧ 329 ∈ S) := by
      by_cases hu : x ≤ 328
      · exact Or.inl ⟨x,mem_filter.mpr ⟨hx,by omega⟩,y,mem_filter.mpr ⟨hy,by omega⟩,ex⟩
      · exact Or.inr ⟨by omega,(show x = 329 by omega) ▸ hx⟩
    by_cases h : 164 < a
    · exact step a b ha hb e h
    by_cases g : 164 < b
    · exact step b a hb ha ((add_comm _ _).trans e) g
    exact (hm ⟨a,mem_filter.mpr ⟨ha,by omega⟩,b,mem_filter.mpr ⟨hb,by omega⟩,e⟩).elim
  by_cases last : ∃ x ∈ U, ∃ a ∈ A, x + a = 329
  · obtain ⟨B,hB,cov,priv⟩ := thin A (holes 329) U (by
      intro n hn
      rcases liftGap n hn with h|⟨rfl,_⟩
      · exact h
      · exact last)
    obtain ⟨hb,sz,sub,_⟩ := limits B hB
    obtain ⟨n,hn,excess⟩ := hi A box h19 pre acap B hb sz cov priv
    exact excess.not_ge ((cap_mono sub n).trans (cap n (by omega)))
  · have h329 : 329 ∈ holes 329 := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,le_rfl⟩,?_⟩
      rintro ⟨a,ha,b,hb,e⟩
      have := small a ha
      have := small b hb
      omega
    have hs := ((liftGap 329 h329).resolve_left last).2
    obtain ⟨B,hB,cov,priv⟩ := thin A (holes 328) U (by
      intro n hn
      obtain ⟨h,hm⟩ := mem_filter.mp hn
      obtain ⟨lo,up⟩ := mem_Icc.mp h
      exact (liftGap n (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,by omega⟩,hm⟩)).resolve_right
        (fun e => by omega))
    obtain ⟨hb,sz,sub,bound⟩ := limits B hB
    obtain ⟨a,ha,excess⟩ := ht A box h19 pre acap B hb sz cov priv
      (fun x hx y hy e => last ⟨x,hB hx,y,hy,e⟩)
      (fun n hn => (cap_mono sub n).trans (cap n (by omega)))
    have lim := bound a ha
    have := (terminal sub bound hs a ha).trans (cap (329+a) (by omega))
    omega

end OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H1_R1
