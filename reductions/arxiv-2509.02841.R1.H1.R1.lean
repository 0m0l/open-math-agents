import OMAReductions.R_arxiv_2509_02841_R1

-- Reduction arxiv-2509.02841.R1.H1.R1 of step arxiv-2509.02841.R1.H1
-- Credit: @connoranderson
-- The height-two double-column observation was also noted by @AlAntonov.

/-!
Theorem heightTwo proves the full unbounded height-two part by cyclic
inclusion-exclusion, without the small census. In wordFormula the entry
A(t) counts increasing pairs and a free tail, while C(t) forbids cyclic
descents of the tail. Prescribing disjoint descents forces new pairs.
A cyclic binary word gives the inverse matrix by counting 10 transitions.
The matching condition on the singleton columns gives tableBound.

Only finite censuses on Fin n with a three-chain remain. Order vertices
by predecessor count and separate orders with an induced two plus two
from those without one. All order operations on Fin n in the hypotheses
explicitly refer to the input order o.
-/

namespace OMA.R_arxiv_2509_02841_R1_H1_R1
open OMA.S_arxiv_2509_02841
open Finset
open scoped Classical

/-- With no cyclic 10 transition, a binary word is constant. -/
lemma constantBits {m : ℕ} (s : Finset (Fin m))
    (h : ∀ i ∈ s, finRotate m i ∈ s) : s = ∅ ∨ s = univ := by
  have hs : s.image (finRotate m) = s :=
    eq_of_subset_of_card_le (image_subset_iff.mpr h)
      (card_image_of_injective _ (finRotate m).injective).ge
  have step (i : Fin m) : finRotate m i ∈ s ↔ i ∈ s := by
    exact ⟨fun hi => by
      rw [← hs] at hi
      simpa using hi, h i⟩
  cases m with
  | zero => left; exact eq_empty_iff_forall_notMem.mpr fun i => Fin.elim0 i
  | succ m =>
    have all (i : Fin (m + 1)) : i ∈ s ↔ 0 ∈ s := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have rot : finRotate _ i.castSucc = i.succ := finRotate_of_lt i.isLt
        rw [← rot, step, ih]
    by_cases hz : 0 ∈ s
    · exact Or.inr (eq_univ_of_forall fun i => (all i).mpr hz)
    · exact Or.inl (eq_empty_iff_forall_notMem.mpr fun i hi => hz ((all i).mp hi))

/-- The specified bits are one on D and zero on E. Only the remaining
bits can be chosen freely. -/
lemma countBits {α : Type} [Fintype α] [DecidableEq α] (D E : Finset α)
    (t j : ℕ) (h : Disjoint D E) :
    ((univ.filter fun s : Finset α =>
      D ⊆ s ∧ Disjoint E s ∧ t + s.card = j).card) =
      if t + D.card ≤ j then
        (Fintype.card α - (D.card + E.card)).choose (j - (t + D.card)) else 0 := by
  split_ifs with ht
  · let R := univ \ (D ∪ E)
    have hc : R.card = Fintype.card α - (D.card + E.card) := by
      unfold R
      rw [card_sdiff_of_subset (subset_univ _), card_univ,
        card_union_of_disjoint h]
    rw [← hc, ← card_powersetCard]
    apply card_bij (fun s _ => s \ D)
    · intro s hs
      obtain ⟨_,hd,he,hj⟩ := mem_filter.mp hs
      refine mem_powersetCard.mpr ⟨?_, by rw [card_sdiff_of_subset hd]; omega⟩
      intro a ha
      obtain ⟨has,had⟩ := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨mem_univ _, fun hu =>
        (mem_union.mp hu).elim had (fun hae => disjoint_left.mp he hae has)⟩
    · intro a ha b hb hab
      simpa only [sdiff_union_of_subset (mem_filter.mp ha).2.1,
        sdiff_union_of_subset (mem_filter.mp hb).2.1] using congrArg (· ∪ D) hab
    · intro a ha
      obtain ⟨hr,hj⟩ := mem_powersetCard.mp ha
      have hd : Disjoint a D := disjoint_left.mpr fun _ ha' hd' =>
        (mem_sdiff.mp (hr ha')).2 (mem_union_left _ hd')
      refine ⟨a ∪ D, mem_filter.mpr ⟨mem_univ _, subset_union_right, ?_,
        by rw [card_union_of_disjoint hd]; omega⟩, ?_⟩
      · refine disjoint_left.mpr fun x hx hu => ?_
        exact (mem_union.mp hu).elim
          (fun hxa => (mem_sdiff.mp (hr hxa)).2 (mem_union_right _ hx))
          (fun hxd => disjoint_left.mp h hxd hx)
      · ext x
        simp only [mem_sdiff, mem_union]
        exact ⟨fun z => z.1.resolve_right z.2, fun z => ⟨Or.inl z, disjoint_left.mp hd z⟩⟩
  · apply card_eq_zero.mpr
    refine filter_eq_empty_iff.mpr fun s _ hs => ?_
    have := card_le_card hs.1
    omega

/-- Inclusion-exclusion restricted to a population P. -/
lemma markedCount {α I : Type} [Fintype α] [Fintype I] (P : α → Prop) (M : α → I → Prop) :
    (((univ.filter fun a => P a ∧ ∀ i, ¬ M a i).card : ℕ) : ℤ) =
      ∑ D ∈ (univ : Finset I).powerset, (-1 : ℤ) ^ D.card *
        ((univ.filter fun a => P a ∧ ∀ i ∈ D, M a i).card : ℤ) := by
  let b : I → Finset α := fun i => univ.filter (fun a => M a i)
  have h := inclusion_exclusion_sum_inf_compl univ b (fun a => if P a then (1 : ℤ) else 0)
  simp only [sum_boole, smul_eq_mul] at h
  convert h using 1
  · congr 2
    ext a
    simp [mem_inf, b, and_comm]
  · apply sum_congr rfl
    intro D _
    congr 3
    ext a
    simp [mem_inf, b, and_comm]

/-- Inverting the binomial matrix with cyclic binary words. There are
never enough ones for the nonempty all-ones word. -/
lemma bitInverse {n t j : ℕ} (ht : 2 * t ≤ n) (hj : 2 * j ≤ n) :
    (if t = j then (1 : ℤ) else 0) =
    ∑ D ∈ (univ : Finset (Fin (n - 2*t))).powerset, (-1 : ℤ) ^ D.card *
      (if Disjoint D (D.image (finRotate _)) then
        (if t + D.card ≤ j then ((n - 2 * (t + D.card)).choose (j - (t + D.card)) : ℤ)
         else 0) else 0) := by
  let m := n - 2*t
  let P := fun s : Finset (Fin m) => t + s.card = j
  let M := fun (s : Finset (Fin m)) i => i ∈ s ∧ finRotate m i ∉ s
  have base : (univ.filter fun s => P s ∧ ∀ i, ¬ M s i) =
      ({∅} : Finset (Finset (Fin m))).filter P := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨p,h⟩
      refine ⟨?_,p⟩
      rcases constantBits s (fun i hi => Classical.byContradiction fun hn => h i ⟨hi,hn⟩) with he | he
      · exact he
      · unfold P at p
        rw [he, card_univ, Fintype.card_fin] at p
        apply card_eq_zero.mp
        rw [he, card_univ, Fintype.card_fin]
        unfold m at *
        omega
    · rintro ⟨rfl,h⟩
      exact ⟨h, by simp [M]⟩
  have inv := markedCount P M
  refine Eq.trans ?_ (inv.trans ?_)
  · refine Eq.trans (b := ((({∅} : Finset (Finset (Fin m))).filter P).card : ℤ)) ?_ ?_
    · by_cases he : t = j <;> simp [filter_singleton, P, he]
    · congr 2
      ext s
      rw [← base]
      simp
  apply sum_congr rfl
  intro D _
  congr 1
  let E := D.image (finRotate m)
  have hc : E.card = D.card := card_image_of_injective _ (finRotate m).injective
  have hf : (univ.filter fun s => P s ∧ ∀ i ∈ D, M s i) =
      univ.filter (fun s => D ⊆ s ∧ Disjoint E s ∧ t + s.card = j) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, P, M, E, disjoint_left,
      mem_image, subset_iff]
    grind
  refine Eq.trans (b := ((univ.filter fun s => D ⊆ s ∧ Disjoint E s ∧
      t + s.card = j).card : ℤ)) ?_ ?_
  · congr 2
    ext s
    rw [← hf]
    simp
  by_cases h : Disjoint D E
  · rw [if_pos h, countBits D E t j h, hc, Fintype.card_fin]
    rw [show m - (D.card + D.card) = n - 2 * (t + D.card) by unfold m; omega]
    split <;> simp
  · rw [if_neg h]
    have z : (univ.filter fun s => D ⊆ s ∧ Disjoint E s ∧ t + s.card = j) = ∅ :=
      filter_eq_empty_iff.mpr fun _ _ hs => h (hs.2.1.symm.mono_left hs.1)
    rw [z]
    simp

lemma markSize {n t : ℕ} (ht : 2 * t ≤ n)
    {D : Finset (Fin (n - 2*t))} (hd : Disjoint D (D.image (finRotate _))) :
    2 * (t + D.card) ≤ n := by
  have h := card_le_univ (D ∪ D.image (finRotate _))
  rw [card_union_of_disjoint hd, card_image_of_injective _ (finRotate _).injective,
    Fintype.card_fin] at h
  omega

/-- The empty mark set has coefficient one. All other contributing
sets refer to strictly larger numbers of pairs. -/
lemma markUnique {n : ℕ} (A B : ℕ → ℤ)
    (h : ∀ t, 2 * t ≤ n →
      ∑ D ∈ (univ : Finset (Fin (n - 2*t))).powerset, (-1 : ℤ) ^ D.card *
        (if Disjoint D (D.image (finRotate _)) then A (t + D.card) else 0) =
      ∑ D ∈ (univ : Finset (Fin (n - 2*t))).powerset, (-1 : ℤ) ^ D.card *
        (if Disjoint D (D.image (finRotate _)) then B (t + D.card) else 0)) :
    ∀ t, 2 * t ≤ n → A t = B t := by
  let bad := (range (n + 1)).filter (fun t => 2 * t ≤ n ∧ A t ≠ B t)
  intro k hk
  by_contra hn
  have bk : k ∈ bad := mem_filter.mpr ⟨mem_range.mpr (by omega), hk, hn⟩
  let t := bad.max' ⟨k,bk⟩
  obtain ⟨_,ht,ne⟩ := mem_filter.mp (show t ∈ bad from max'_mem _ _)
  apply ne
  have hh := h t ht
  let S := (univ : Finset (Fin (n - 2*t))).powerset
  have he : ∅ ∈ S := by simp [S]
  rw [← add_sum_erase S _ he, ← add_sum_erase S (fun D => (-1 : ℤ) ^ D.card *
    (if Disjoint D (D.image (finRotate _)) then B (t + D.card) else 0)) he] at hh
  have same : ∀ D ∈ S.erase ∅, Disjoint D (D.image (finRotate _)) →
      A (t + D.card) = B (t + D.card) := by
    intro D hD hd
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hD).1)
    have up := markSize ht hd
    by_contra hne
    have big : t + D.card ∈ bad :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),up,hne⟩
    have le : t + D.card ≤ t := le_max' bad _ big
    omega
  have heq : (∑ D ∈ S.erase ∅, (-1 : ℤ) ^ D.card *
      (if Disjoint D (D.image (finRotate _)) then A (t + D.card) else 0)) =
      ∑ D ∈ S.erase ∅, (-1 : ℤ) ^ D.card *
      (if Disjoint D (D.image (finRotate _)) then B (t + D.card) else 0) := by
    apply sum_congr rfl
    intro D hd
    split_ifs with hh'
    · rw [same D hd hh']
    · rfl
  rw [heq] at hh
  simpa using hh

/-- A cyclic inclusion-exclusion formula certifies every row of the
two-part expansion. -/
lemma cyclicTransform {n : ℕ} (A C : ℕ → ℤ)
    (h : ∀ t, 2 * t ≤ n → C t =
      ∑ D ∈ (univ : Finset (Fin (n - 2*t))).powerset, (-1 : ℤ) ^ D.card *
        (if Disjoint D (D.image (finRotate _)) then A (t + D.card) else 0)) :
    ∀ t, 2 * t ≤ n → A t =
      ∑ j : Fin (n / 2 + 1), C j * (if t ≤ j.val then
        ((n - 2 * t).choose (j.val - t) : ℤ) else 0) := by
  apply markUnique (n := n) A (fun t => ∑ j : Fin (n / 2 + 1), C j *
    (if t ≤ j.val then ((n - 2 * t).choose (j.val - t) : ℤ) else 0))
  intro t ht
  rw [← h t ht]
  have base : C t = ∑ j : Fin (n / 2 + 1), C j * (if t = j.val then (1 : ℤ) else 0) := by
    let k : Fin (n / 2 + 1) := ⟨t, by omega⟩
    rw [sum_eq_single k]
    · simp [k]
    · intro j _ hj
      simp [show t ≠ j.val from fun e => hj (Fin.ext e.symm)]
    · simp
  rw [base]
  conv_lhs =>
    arg 2
    ext j
    rw [bitInverse ht (show 2 * j.val ≤ n by omega), mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  by_cases hd : Disjoint D (D.image (finRotate _))
  · simp only [if_pos hd, mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  · simp [hd]

/-- Reindex a collection of disjoint oriented edges as an initial block
of pairs. All assignments are bijective, with no order on the free slots. -/
lemma labelPairs {V U I : Type} [PartialOrder V] [Fintype U] [Fintype I]
    {n k : ℕ} (hu : Fintype.card U = n) (hi : Fintype.card I = k) (hk : 2*k ≤ n)
    (e : I × Bool → U) (he : Function.Injective e) :
    Nat.card {w : U ≃ V // ∀ i, w (e (i,false)) < w (e (i,true))} =
    Nat.card {w : ((Fin k × Bool) ⊕ Fin (n - 2*k)) ≃ V //
      ∀ i, w (.inl (i,false)) < w (.inl (i,true))} := by
  let b := Fintype.equivOfCardEq (α := Fin k) (β := I) (by simp [hi])
  let r := Fintype.equivOfCardEq (α := (Fin k × Bool) ⊕ Fin (n - 2*k)) (β := U)
    (by simp [hu]; omega)
  let g : Fin k × Bool → U := fun a => e (b a.1,a.2)
  have hg : Function.Injective g := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (he h)
    exact Prod.ext (b.injective h₁) h₂
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair
    (fun a : Fin k × Bool => r (.inl a)) g (fun _ _ h => Sum.inl.inj (r.injective h)) hg
  let f := r.trans p
  have hf (i : Fin k) (x : Bool) : f (.inl (i,x)) = e (b i,x) := hp (i,x)
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.equivCongr f.symm (Equiv.refl V)) ?_
  intro w
  change (∀ i, w (e (i,false)) < w (e (i,true))) ↔
    (∀ i, w (f (.inl (i,false))) < w (f (.inl (i,true))))
  simp only [hf]
  exact b.surjective.forall

/-- A set of cyclic descents with disjoint supports contributes another
ordered pair for each descent. -/
lemma disjointDescents {V : Type} [PartialOrder V] {n t : ℕ} (ht : 2 * t ≤ n)
    (D : Finset (Fin (n - 2*t))) (hd : Disjoint D (D.image (finRotate _))) :
    Nat.card {w : ((Fin t × Bool) ⊕ Fin (n - 2*t)) ≃ V //
      (∀ i, w (.inl (i,false)) < w (.inl (i,true))) ∧
      ∀ i ∈ D, w (.inr (finRotate _ i)) < w (.inr i)} =
    Nat.card {w : ((Fin (t + D.card) × Bool) ⊕ Fin (n - 2*(t + D.card))) ≃ V //
      ∀ i, w (.inl (i,false)) < w (.inl (i,true))} := by
  let e : ((Fin t ⊕ ↥D) × Bool) → ((Fin t × Bool) ⊕ Fin (n - 2*t))
    | (.inl i,b) => .inl (i,b)
    | (.inr i,false) => .inr (finRotate _ i.val)
    | (.inr i,true) => .inr i.val
  have hn (i j : ↥D) : i.val ≠ finRotate _ j.val := by
    intro he
    exact disjoint_left.mp hd i.property (mem_image.mpr ⟨j,j.property,he.symm⟩)
  have he : Function.Injective e := by
    rintro ⟨i,b⟩ ⟨j,c⟩
    cases i with
    | inl i => cases j <;> cases c <;> simp [e]
    | inr i =>
      cases j with
      | inl j => cases b <;> simp [e]
      | inr j =>
        cases b <;> cases c <;> simp [e, -finRotate_apply, hn i j, (hn j i).symm]
  rw [← labelPairs (V := V) (by simp; omega) (by simp) (markSize ht hd) e he]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun w => by simp [Sum.forall, e])

lemma markTypes {α I : Type} [Fintype α] [Fintype I] (P : α → Prop) (M : α → I → Prop) :
    (Nat.card {a // P a ∧ ∀ i, ¬ M a i} : ℤ) =
      ∑ D ∈ (univ : Finset I).powerset, (-1 : ℤ) ^ D.card *
        (Nat.card {a // P a ∧ ∀ i ∈ D, M a i} : ℤ) := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact markedCount P M

/-- The cyclic word formula for all height-two posets. -/
lemma wordFormula (V : Type) [PartialOrder V] [Fintype V]
    (no3 : ¬ ∃ x y z : V, x < y ∧ y < z) (n : ℕ) :
    let A := fun t => Nat.card {w : ((Fin t × Bool) ⊕ Fin (n - 2*t)) ≃ V //
      ∀ i, w (.inl (i,false)) < w (.inl (i,true))}
    let C := fun t => Nat.card {w : ((Fin t × Bool) ⊕ Fin (n - 2*t)) ≃ V //
      (∀ i, w (.inl (i,false)) < w (.inl (i,true))) ∧
      ∀ i, ¬ w (.inr (finRotate _ i)) < w (.inr i)}
    ∀ t, 2*t ≤ n → (A t : ℤ) =
      ∑ j : Fin (n / 2 + 1), (C j : ℤ) * (if t ≤ j.val then
        ((n - 2 * t).choose (j.val - t) : ℤ) else 0) := by
  intro A C
  apply cyclicTransform (n := n) (fun t => A t) (fun t => C t)
  intro t ht
  let U := ((Fin t × Bool) ⊕ Fin (n - 2*t)) ≃ V
  let P := fun w : U => ∀ i, w (.inl (i,false)) < w (.inl (i,true))
  let M := fun (w : U) (i : Fin (n - 2*t)) => w (.inr (finRotate _ i)) < w (.inr i)
  refine (markTypes P M).trans ?_
  apply sum_congr rfl
  intro D _
  by_cases hd : Disjoint D (D.image (finRotate _))
  · rw [if_pos hd]
    exact congrArg (fun k : ℕ => (-1 : ℤ) ^ D.card * k) (disjointDescents (V := V) ht D hd)
  · rw [if_neg hd]
    obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    have : IsEmpty {w // P w ∧ ∀ i ∈ D, M w i} :=
      ⟨fun w => no3 ⟨_,_,_,w.property.2 _ ha,w.property.2 i hi⟩⟩
    simp

/-- If the wrap-around is a descent, keep the first singleton fixed
and reverse the rest. The first two letters now form a strict ascent,
so the changed word is recognizable. -/
lemma reflectTail {V : Type} [PartialOrder V] {m : ℕ} [NeZero m]
    (w : Fin m → V)
    (lin : ∀ i, (finRotate _ i).val ≠ 0 → Incomparable (w i) (w (finRotate _ i)))
    (bad : ¬ ∀ i, ¬ w (finRotate _ i) < w i) :
    (∀ i, ¬ w (-(finRotate _ i)) < w (-i)) ∧
    ¬ (∀ i, (finRotate _ i).val ≠ 0 → Incomparable (w (-i)) (w (-(finRotate _ i)))) := by
  obtain ⟨j, hj⟩ := not_forall.mp bad
  have desc := not_not.mp hj
  have hz : finRotate _ j = 0 := by
    by_contra hn
    exact (lin j (Fin.val_ne_zero_iff.mpr hn)).2 desc.le
  rw [hz] at desc
  have eq : j = -(1 : Fin m) := by
    rw [finRotate_apply] at hz
    exact eq_neg_of_add_eq_zero_left hz
  rw [eq] at desc
  constructor
  · intro i hi
    by_cases h : i = 0
    · subst i
      simp only [finRotate_apply, zero_add, neg_zero] at hi
      exact lt_asymm desc hi
    have rot : finRotate _ (-(finRotate _ i)) = -i := by
      simp only [finRotate_apply]
      abel
    have hn : (finRotate _ (-(finRotate _ i))).val ≠ 0 := by
      rw [rot, Fin.val_ne_zero_iff]
      exact neg_ne_zero.mpr h
    have hinc := lin _ hn
    rw [rot] at hinc
    exact hinc.1 hi.le
  · intro hl
    have hn : (1 : Fin m) ≠ 0 := fun e => by
      rw [e,neg_zero] at desc
      exact lt_irrefl _ desc
    have h := hl 0 (by rw [Fin.val_ne_zero_iff, finRotate_apply, zero_add]; exact hn)
    simp only [finRotate_apply, zero_add, neg_zero] at h
    exact h.1 desc.le

lemma injectTail {V : Type} [PartialOrder V] [Fintype V] (t m : ℕ) :
    Nat.card {w : ((Fin t × Bool) ⊕ Fin m) ≃ V //
      (∀ i, w (.inl (i,false)) < w (.inl (i,true))) ∧
      ∀ i : Fin m, (finRotate _ i).val ≠ 0 →
        Incomparable (w (.inr i)) (w (.inr (finRotate _ i)))} ≤
    Nat.card {w : ((Fin t × Bool) ⊕ Fin m) ≃ V //
      (∀ i, w (.inl (i,false)) < w (.inl (i,true))) ∧
      ∀ i, ¬ w (.inr (finRotate _ i)) < w (.inr i)} := by
  by_cases hz : m = 0
  · subst m
    simp
  have : NeZero m := ⟨hz⟩
  let U := ((Fin t × Bool) ⊕ Fin m) ≃ V
  let P := fun w : U => ∀ i, w (.inl (i,false)) < w (.inl (i,true))
  let L := fun w : U => ∀ i : Fin m, (finRotate _ i).val ≠ 0 →
    Incomparable (w (.inr i)) (w (.inr (finRotate _ i)))
  let G := fun w : U => ∀ i, ¬ w (.inr (finRotate _ i)) < w (.inr i)
  let r := Equiv.sumCongr (Equiv.refl (Fin t × Bool)) (Equiv.neg (Fin m))
  let f : U → U := fun w => if G w then w else r.trans w
  have prop (w : U) (hl : L w) (hb : ¬ G w) : G (r.trans w) ∧ ¬ L (r.trans w) :=
    reflectTail (fun i => w (.inr i)) hl hb
  have ok (w : U) (hw : P w ∧ L w) : P (f w) ∧ G (f w) := by
    unfold f
    split_ifs with hg
    · exact ⟨hw.1,hg⟩
    · exact ⟨hw.1,(prop w hw.2 hg).1⟩
  apply Nat.card_le_card_of_injective
    (fun w : {w // P w ∧ L w} => (⟨f w.val,ok w.val w.property⟩ : {w // P w ∧ G w}))
  rintro ⟨w,hw⟩ ⟨u,hu⟩ h
  have h' : f w = f u := congrArg Subtype.val h
  apply Subtype.ext
  change w = u
  unfold f at h'
  split_ifs at h' with a b b
  · exact h'
  · exact ((prop u hu.2 b).2 (h' ▸ hw.2)).elim
  · exact ((prop w hw.2 a).2 (h'.symm ▸ hu.2)).elim
  · ext x
    obtain ⟨y,rfl⟩ := r.surjective x
    exact DFunLike.congr_fun h' y

lemma twoRows {n t : ℕ} (ht : 2*t ≤ n) (μ : n.Partition)
    (hm : μ.parts = ({n-t, t} : Multiset ℕ).filter (· ≠ 0)) (r c : ℕ) :
    (r,c) ∈ (diagram μ).cells ↔ (r = 0 ∧ c < n-t) ∨ (r = 1 ∧ c < t) := by
  rw [YoungDiagram.mem_cells, diagram, YoungDiagram.mem_ofRowLens]
  have hh : n-t ≥ t := by omega
  have eq : (μ.parts.sort (· ≥ ·)) = ([n-t,t] : List ℕ).filter (· ≠ 0) := by
    rw [hm]
    by_cases z : t = 0
    · subst t
      by_cases h : n = 0
      · subst n
        simp [Multiset.filter_singleton]
      · simp [h, Multiset.filter_singleton]
    · have nt : n-t ≠ 0 := by omega
      simp [nt,z, Multiset.filter_singleton, Multiset.sort_cons (n-t) {t} (· ≥ ·) (by simpa using hh)]
  simp only [eq]
  by_cases z : t = 0
  · subst t
    by_cases h : n = 0
    · subst n
      simp
    · cases r <;> simp [h]
  · have nt : n-t ≠ 0 := by omega
    rcases r with _|⟨_|r⟩ <;> simp [nt,z]

lemma shapeInjective {n : ℕ} (f : Fin (n/2+1) → n.Partition)
    (hf : ∀ t, (f t).parts = ({n-t.val,t.val} : Multiset ℕ).filter (· ≠ 0)) :
    Function.Injective f := by
  intro i j eq
  have h (c : ℕ) : c < i.val ↔ c < j.val := by
    have a := twoRows (by omega) _ (hf i) 1 c
    have b := twoRows (by omega) _ (hf j) 1 c
    rw [eq] at a
    simpa using a.symm.trans b
  exact Fin.ext (by have := h i; have := h j; omega)

/-- A strong tableau cannot have three rows, by the first column. -/
lemma twoSupport {V : Type} [PartialOrder V] (no3 : ¬ ∃ x y z : V, x < y ∧ y < z)
    {n : ℕ} {μ : n.Partition} (T : Cells μ ≃ V) (hs : IsStrong T) :
    ∃ t : Fin (n/2+1), μ.parts = ({n-t.val,t.val} : Multiset ℕ).filter (· ≠ 0) := by
  let l := μ.parts.sort (· ≥ ·)
  have hsort : (l : Multiset ℕ) = μ.parts := Multiset.sort_eq _ _
  have hsum : l.sum = n := by rw [← Multiset.sum_coe, hsort, μ.parts_sum]
  have pos : ∀ a ∈ l, 0 < a := fun a ha => μ.parts_pos ((Multiset.mem_sort _).mp ha)
  have pw : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hl : l.length ≤ 2 := by
    by_contra! h
    have cell (i : ℕ) (hi : i < l.length) : (i,0) ∈ (diagram μ).cells :=
      (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_ofRowLens.mpr
        ⟨hi,pos _ (List.getElem_mem hi)⟩)
    let x : Cells μ := ⟨(0,0),cell 0 (by omega)⟩
    let y : Cells μ := ⟨(1,0),cell 1 (by omega)⟩
    let z : Cells μ := ⟨(2,0),cell 2 h⟩
    exact no3 ⟨_,_,_,hs.1 x y rfl rfl,hs.1 y z rfl rfl⟩
  rw [← hsort]
  clear hsort
  generalize l = L at *
  rcases L with _|⟨a,_|⟨b,_|⟨c,L⟩⟩⟩
  · refine ⟨⟨0,by omega⟩,?_⟩
    simp at hsum
    simp [← hsum, Multiset.filter_singleton]
  · refine ⟨⟨0,by omega⟩,?_⟩
    have ha := (pos a (by simp)).ne'
    simp at hsum
    simp [← hsum,ha]
  · simp at hsum pw
    have ha := (pos a (by simp)).ne'
    have hb := (pos b (by simp)).ne'
    refine ⟨⟨b,by omega⟩,?_⟩
    simp [show n-b = a by omega, ha, hb, Multiset.filter_singleton]
    rfl
  · simp at hl

lemma rotStep {m : ℕ} (i : Fin m) (hi : (finRotate _ i).val ≠ 0) :
    (finRotate _ i).val = i.val + 1 := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [coe_finRotate] at hi ⊢
    split <;> simp_all

/-- Read off the double columns, then the singletons from left to right.
The matching to the preceding singleton has a unique possible image. -/
lemma tableBound {V : Type} [PartialOrder V] [Fintype V] {n t : ℕ} (ht : 2*t ≤ n)
    (μ : n.Partition) (hm : μ.parts = ({n-t,t} : Multiset ℕ).filter (· ≠ 0)) :
    Nat.card {T : Cells μ ≃ V // IsStrong T} ≤
    Nat.card {w : ((Fin t × Bool) ⊕ Fin (n - 2*t)) ≃ V //
      (∀ i, w (.inl (i,false)) < w (.inl (i,true))) ∧
      ∀ i, ¬ w (.inr (finRotate _ i)) < w (.inr i)} := by
  let U := (Fin t × Bool) ⊕ Fin (n - 2*t)
  let f : U → Cells μ
    | .inl (i,false) => ⟨(0,i.val),(twoRows ht μ hm _ _).mpr (.inl ⟨rfl,by omega⟩)⟩
    | .inl (i,true) => ⟨(1,i.val),(twoRows ht μ hm _ _).mpr (.inr ⟨rfl,i.isLt⟩)⟩
    | .inr i => ⟨(0,t+i.val),(twoRows ht μ hm _ _).mpr (.inl ⟨rfl,by omega⟩)⟩
  have fi : Function.Injective f := by
    rintro (⟨i,_|_⟩|i) (⟨j,_|_⟩|j) h <;>
      have e := congrArg Subtype.val h <;> simp [f,U] at e ⊢ <;> omega
  have fs : Function.Surjective f := by
    rintro ⟨⟨r,c⟩,h⟩
    rcases (twoRows ht μ hm r c).mp h with ⟨rfl,hc⟩|⟨rfl,hc⟩
    · by_cases hl : c < t
      · exact ⟨.inl (⟨c,hl⟩,false),rfl⟩
      · refine ⟨.inr ⟨c-t,by omega⟩,Subtype.ext ?_⟩
        exact Prod.ext rfl (Nat.add_sub_of_le (by omega : t ≤ c))
    · exact ⟨.inl (⟨c,hc⟩,true),rfl⟩
  let b := Equiv.ofBijective f ⟨fi,fs⟩
  let P := fun w : U ≃ V =>
    (∀ i, w (.inl (i,false)) < w (.inl (i,true))) ∧
    ∀ i : Fin (n-2*t), (finRotate _ i).val ≠ 0 →
      Incomparable (w (.inr i)) (w (.inr (finRotate _ i)))
  have ok (T : Cells μ ≃ V) (hT : IsStrong T) : P (b.trans T) := by
    refine ⟨fun i => hT.1 (f (.inl (i,false))) (f (.inl (i,true))) rfl rfl,?_⟩
    intro i hi
    obtain ⟨p,hp⟩ := hT.2.2 (t + i.val)
    let x : Column μ (t + i.val + 1) :=
      ⟨f (.inr (finRotate _ i)),by change t + (finRotate _ i).val = _; rw [rotStep i hi, add_assoc]⟩
    have hcol : (p x).val.val.2 = t + i.val := (p x).property
    have hh := (twoRows ht μ hm _ _).mp (p x).val.property
    change (p x).val.val.1 = 0 ∧ (p x).val.val.2 < n-t ∨
      (p x).val.val.1 = 1 ∧ (p x).val.val.2 < t at hh
    have eq : (p x).val = f (.inr i) := by
      apply Subtype.ext
      exact Prod.ext (show (p x).val.val.1 = 0 by omega) hcol
    have a := hp x
    rw [eq] at a
    exact ⟨a.2,a.1⟩
  refine le_trans ?_ (injectTail t (n-2*t))
  apply Nat.card_le_card_of_injective
    (fun T : {T : Cells μ ≃ V // IsStrong T} =>
      (⟨b.trans T.val,ok _ T.property⟩ : {w // P w}))
  intro T S h
  have he : b.trans T.val = b.trans S.val := congrArg Subtype.val h
  apply Subtype.ext
  ext x
  obtain ⟨y,rfl⟩ := b.surjective x
  exact DFunLike.congr_fun he y

lemma colorFiber {V : Type} [Fintype V] {n : ℕ} (c : V → Fin n)
    (d : Fin n →₀ ℕ) :
    (∑ x, Finsupp.single (c x) 1) = d ↔
      ∀ i, (univ.filter fun x => c x = i).card = d i := by
  rw [Finsupp.ext_iff]
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, sum_boole, Nat.cast_id]

lemma onePair {V : Type} [PartialOrder V] {n : ℕ} {c : V → Fin n}
    (p : ∀ x y, Incomparable x y → c x ≠ c y) (x y : V) (he : c x = c y) (hne : x ≠ y) :
    x < y ∨ y < x := by
  by_cases h : x ≤ y
  · exact .inl (lt_of_le_of_ne h hne)
  · exact .inr (lt_of_le_of_ne (Classical.byContradiction fun hn => p x y ⟨h,hn⟩ he) hne.symm)

/-- Each color class has size at most two. -/
lemma colorShape {V : Type} [PartialOrder V] [Fintype V] {n : ℕ}
    (no3 : ¬ ∃ x y z : V, x < y ∧ y < z)
    (d : Fin n →₀ ℕ) (c : V → Fin n)
    (p : ∀ x y, Incomparable x y → c x ≠ c y)
    (h : (∑ x, Finsupp.single (c x) 1) = d) :
    (∑ i, d i) = Fintype.card V ∧ ∀ i, d i ≤ 2 := by
  have hv := (colorFiber c d).mp h
  constructor
  · simp_rw [← hv]
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  intro i
  rw [← hv]
  by_contra! hgt
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hgt
  have xy := onePair p x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hxy
  have xz := onePair p x z ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm) hxz
  have yz := onePair p y z ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) hyz
  rcases xy with a|a <;> rcases xz with b|b <;> rcases yz with g|g
  · exact no3 ⟨_,_,_,a,g⟩
  · exact no3 ⟨_,_,_,b,g⟩
  · exact no3 ⟨_,_,_,a,g⟩
  · exact no3 ⟨_,_,_,b,a⟩
  · exact no3 ⟨_,_,_,a,b⟩
  · exact no3 ⟨_,_,_,a,b⟩
  · exact no3 ⟨_,_,_,g,b⟩
  · exact no3 ⟨_,_,_,g,a⟩

lemma slotSum {n : ℕ} (d : Fin n →₀ ℕ)
    (h : (∑ i, d i) = n ∧ ∀ i, d i ≤ 2) :
    2 * (univ.filter fun i => d i = 2).card + (univ.filter fun i => d i = 1).card = n := by
  rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
  refine Eq.trans ?_ h.1
  apply sum_congr rfl
  intro i _
  have := h.2 i
  split_ifs <;> omega

/-- A labeling of the pair and singleton slots determines all fibers. -/
lemma slotFibers {V : Type} [Fintype V] {n : ℕ} (D S : Finset (Fin n)) (ds : Disjoint D S)
    (w : ((↥D × Bool) ⊕ ↥S) ≃ V) (c : V → Fin n)
    (cd : ∀ i b, c (w (.inl (i,b))) = i.val)
    (cs : ∀ i, c (w (.inr i)) = i.val) :
    (∀ i : ↥D, (univ.filter fun x => c x = i.val) =
      {w (.inl (i,false)), w (.inl (i,true))}) ∧
    (∀ i : ↥S, (univ.filter fun x => c x = i.val) = {w (.inr i)}) ∧
    (∀ i, i ∉ D → i ∉ S → (univ.filter fun x => c x = i) = ∅) := by
  have hn (i : ↥D) (j : ↥S) : i.val ≠ j.val := fun h =>
    disjoint_left.mp ds i.property (h.symm ▸ j.property)
  refine ⟨?_,?_,?_⟩
  · intro i
    ext x
    obtain ⟨(⟨j,_|_⟩|j),rfl⟩ := w.surjective x
    · simp [cd]
    · simp [cd]
    · simp [cs,(hn i j).symm]
  · intro i
    ext x
    obtain ⟨(⟨j,b⟩|j),rfl⟩ := w.surjective x
    · simp [cd,hn j i]
    · simp [cs]
  · intro i hd hs
    apply filter_eq_empty_iff.mpr
    intro x _
    obtain ⟨(⟨j,b⟩|j),rfl⟩ := w.surjective x
    · rw [cd]
      exact fun he => hd (he ▸ j.property)
    · rw [cs]
      exact fun he => hs (he ▸ j.property)

lemma recoverSlots {V : Type} [PartialOrder V] [Fintype V] {n : ℕ}
    (hn : Fintype.card V = n) (d : Fin n →₀ ℕ)
    (h : (∑ i, d i) = n ∧ ∀ i, d i ≤ 2)
    (c : V → Fin n) (p : ∀ x y, Incomparable x y → c x ≠ c y)
    (hc : (∑ x, Finsupp.single (c x) 1) = d) :
    let D := univ.filter fun i => d i = 2
    let S := univ.filter fun i => d i = 1
    ∃ w : ((↥D × Bool) ⊕ ↥S) ≃ V,
      (∀ i, w (.inl (i,false)) < w (.inl (i,true))) ∧
      (∀ i b, c (w (.inl (i,b))) = i.val) ∧ (∀ i, c (w (.inr i)) = i.val) := by
  intro D S
  have hv := (colorFiber c d).mp hc
  let F := fun i => univ.filter (fun x => c x = i)
  have pair (i : ↥D) : ∃ a b, a < b ∧ F i.val = {a,b} := by
    obtain ⟨a,b,ne,e⟩ := card_eq_two.mp ((hv i.val).trans (mem_filter.mp i.property).2)
    have ha : c a = i.val := (mem_filter.mp (show a ∈ F i.val by unfold F; rw [e]; simp)).2
    have hb : c b = i.val := (mem_filter.mp (show b ∈ F i.val by unfold F; rw [e]; simp)).2
    rcases onePair p a b (ha.trans hb.symm) ne with lt | lt
    · exact ⟨a,b,lt,e⟩
    · exact ⟨b,a,lt,e.trans (pair_comm _ _)⟩
  have single (i : ↥S) : ∃ a, F i.val = {a} :=
    card_eq_one.mp ((hv i.val).trans (mem_filter.mp i.property).2)
  choose a b hp using pair
  choose z hz using single
  let f : ((↥D × Bool) ⊕ ↥S) → V
    | .inl (i,false) => a i
    | .inl (i,true) => b i
    | .inr i => z i
  have fs : Function.Surjective f := by
    intro x
    have hx : x ∈ F (c x) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have pos : 0 < d (c x) := (hv (c x)) ▸ card_pos.mpr ⟨x,hx⟩
    have up := h.2 (c x)
    rcases (show d (c x) = 2 ∨ d (c x) = 1 by omega) with e|e
    · let i : ↥D := ⟨c x,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      change x ∈ F i.val at hx
      rw [(hp i).2, mem_insert, mem_singleton] at hx
      exact hx.elim (fun hh => ⟨.inl (i,false),hh.symm⟩)
        (fun hh => ⟨.inl (i,true),hh.symm⟩)
    · let i : ↥S := ⟨c x,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      change x ∈ F i.val at hx
      rw [hz i, mem_singleton] at hx
      exact ⟨.inr i,hx.symm⟩
  have ht : 2 * D.card + S.card = n := slotSum _ h
  have fb := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨fs,by simp [hn]; omega⟩
  refine ⟨Equiv.ofBijective f fb,fun i => (hp i).1,?_,?_⟩
  · intro i r
    have hh : f (.inl (i,r)) ∈ F i.val := by rw [(hp i).2]; cases r <;> simp [f]
    exact (mem_filter.mp hh).2
  · intro i
    have hh : z i ∈ F i.val := by rw [hz i]; simp
    exact (mem_filter.mp hh).2

lemma increasingPair {V : Type} [PartialOrder V] [DecidableEq V] {a b c d : V}
    (h : a < b) (k : c < d) (e : ({a,b} : Finset V) = {c,d}) :
    a = c ∧ b = d := by
  have ha : a ∈ ({c,d} : Finset V) := e ▸ mem_insert_self a _
  have hb : b ∈ ({c,d} : Finset V) := by rw [← e]; simp
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with eq|eq
  · exact (h.ne eq.symm).elim
  · exact ⟨rfl,eq⟩
  · exact (lt_asymm h (eq.symm ▸ k)).elim
  · exact (h.ne eq.symm).elim

set_option maxHeartbeats 800000 in
lemma countColors {V : Type} [PartialOrder V] [Fintype V] {n : ℕ}
    (hn : Fintype.card V = n) (d : Fin n →₀ ℕ)
    (h : (∑ i, d i) = n ∧ ∀ i, d i ≤ 2) :
    let t := (univ.filter fun i => d i = 2).card
    Nat.card {c : V → Fin n //
      (∀ x y, Incomparable x y → c x ≠ c y) ∧ (∑ x, Finsupp.single (c x) 1) = d} =
    Nat.card {w : ((Fin t × Bool) ⊕ Fin (n - 2*t)) ≃ V //
      ∀ i, w (.inl (i,false)) < w (.inl (i,true))} := by
  intro t
  let D := univ.filter fun i => d i = 2
  let S := univ.filter fun i => d i = 1
  have ds : Disjoint D S := disjoint_left.mpr fun _ hi hj => by
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  have ht : 2 * t + S.card = n := slotSum d h
  let U := (↥D × Bool) ⊕ ↥S
  let W := {w : U ≃ V // ∀ i, w (.inl (i,false)) < w (.inl (i,true))}
  let R := {c : V → Fin n //
      (∀ x y, Incomparable x y → c x ≠ c y) ∧ (∑ x, Finsupp.single (c x) 1) = d}
  have hw : Fintype.card U = n := by
    simp [U]
    exact (congrArg (· + S.card) (Nat.mul_comm _ _)).trans ht
  rw [← labelPairs (V := V) (I := ↥D) hw (Fintype.card_coe D) (by omega : 2*t ≤ n)
    (fun x => .inl x) (fun _ _ e => Sum.inl.inj e)]
  let q : U → Fin n
    | .inl (i,_) => i.val
    | .inr i => i.val
  let c := fun (w : W) (x : V) => q (w.val.symm x)
  have ev (w : W) (u : U) : c w (w.val u) = q u := by simp [c]
  have fibers (w : W) := slotFibers D S ds w.val (c w)
    (fun i b => ev w (.inl (i,b))) (fun i => ev w (.inr i))
  have ok (w : W) : (∀ x y, Incomparable x y → c w x ≠ c w y) ∧
      (∑ x, Finsupp.single (c w x) 1) = d := by
    constructor
    · intro x y inc he
      let i := c w x
      have hx : x ∈ univ.filter (fun z => c w z = i) := mem_filter.mpr ⟨mem_univ _,rfl⟩
      have hy : y ∈ univ.filter (fun z => c w z = i) := mem_filter.mpr ⟨mem_univ _,he.symm⟩
      by_cases hd : i ∈ D
      · let a : ↥D := ⟨i,hd⟩
        have eq : univ.filter (fun z => c w z = i) = _ := (fibers w).1 a
        rw [eq,mem_insert,mem_singleton] at hx hy
        have lt := w.property a
        rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy] at inc
        · exact inc.1 le_rfl
        · exact inc.1 lt.le
        · exact inc.2 lt.le
        · exact inc.1 le_rfl
      by_cases hs : i ∈ S
      · have eq : univ.filter (fun z => c w z = i) = _ := (fibers w).2.1 ⟨i,hs⟩
        rw [eq,mem_singleton] at hx hy
        exact inc.1 (le_of_eq (hx.trans hy.symm))
      rw [(fibers w).2.2 i hd hs] at hx
      exact notMem_empty _ hx
    · apply (colorFiber _ _).mpr
      intro i
      by_cases hd : i ∈ D
      · refine (congrArg Finset.card ((fibers w).1 ⟨i,hd⟩)).trans ?_
        exact (card_pair (w.property _).ne).trans (mem_filter.mp hd).2.symm
      by_cases hs : i ∈ S
      · refine (congrArg Finset.card ((fibers w).2.1 ⟨i,hs⟩)).trans ?_
        exact (card_singleton _).trans (mem_filter.mp hs).2.symm
      rw [(fibers w).2.2 i hd hs,card_empty]
      simp [D,S] at hd hs
      have := h.2 i
      omega
  let f : W → R := fun w => ⟨c w,ok w⟩
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro w u he
    have eq : c w = c u := congrArg Subtype.val he
    have hpair (i : ↥D) := increasingPair (w.property i) (u.property i)
      (((fibers w).1 i).symm.trans (by rw [eq]; exact (fibers u).1 i))
    apply Subtype.ext
    ext x
    rcases x with ⟨i,_|_⟩|i
    · exact (hpair i).1
    · exact (hpair i).2
    · exact singleton_inj.mp (((fibers w).2.1 i).symm.trans
        (by rw [eq]; exact (fibers u).2.1 i))
  · rintro ⟨g,p,hg⟩
    obtain ⟨w,hp,hd,hs⟩ := recoverSlots hn d h g p hg
    refine ⟨⟨w,hp⟩,Subtype.ext ?_⟩
    change c ⟨w,hp⟩ = g
    funext x
    obtain ⟨a,rfl⟩ := w.surjective x
    change c ⟨w,hp⟩ ((⟨w,hp⟩ : W).val a) = _
    rw [ev]
    rcases a with ⟨i,b⟩|i
    · exact (hd i b).symm
    · exact (hs i).symm

open MvPolynomial

lemma pairEntry {n j : ℕ} (hj : 2*j ≤ n) (μ : n.Partition)
    (hm : μ.parts = ({n-j,j} : Multiset ℕ).filter (· ≠ 0)) (d : Fin n →₀ ℕ) :
    (let l := μ.parts.sort (· ≥ ·)
     (Nat.card {f : (i : Fin l.length) → {s : Finset (Fin n) // s.card = l[i.val]} //
       (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) = d} : ℤ)) =
    ((((powersetCard (n-j) (univ : Finset (Fin n))) ×ˢ (powersetCard j univ)).filter
      (fun r => ∀ i, (if i ∈ r.1 then 1 else 0) + (if i ∈ r.2 then 1 else 0) = d i)).card : ℤ) := by
  refine (OMA.R_arxiv_2509_02841_R1.elementaryEntry μ d).symm.trans ?_
  have eq : esymmPart (Fin n) ℤ μ = esymm (Fin n) ℤ (n-j) * esymm (Fin n) ℤ j := by
    rw [esymmPart,hm]
    by_cases z : j = 0
    · subst j
      by_cases h : n = 0
      · subst n
        simp [Multiset.filter_singleton]
      · simp [Multiset.filter_singleton,h]
    · have h : n-j ≠ 0 := by omega
      simp [Multiset.filter_singleton,h,z]
  let g := fun s : Finset (Fin n) => ∑ a ∈ s, (Finsupp.single a 1 : Fin n →₀ ℕ)
  have ev (s : Finset (Fin n)) (i : Fin n) : g s i = if i ∈ s then 1 else 0 := by
    simp [g,Finsupp.finsetSum_apply,Finsupp.single_apply]
  have prod (s : Finset (Fin n)) :
      (∏ a ∈ s, X a : MvPolynomial (Fin n) ℤ) = monomial (g s) 1 := by
    unfold g
    rw [monomial_sum_one]
    rfl
  rw [eq,esymm,esymm,sum_mul_sum,← sum_product',coeff_sum,card_filter]
  push_cast
  apply sum_congr rfl
  intro r _
  rw [prod,prod,monomial_mul,coeff_monomial,one_mul]
  simp only [Finsupp.ext_iff, Finsupp.add_apply, ev]

lemma invalidRows {n j : ℕ} (hj : 2*j ≤ n) (d : Fin n →₀ ℕ)
    (h : ¬ ((∑ i, d i) = n ∧ ∀ i, d i ≤ 2)) :
    (((powersetCard (n-j) (univ : Finset (Fin n))) ×ˢ (powersetCard j univ)).filter
      (fun r => ∀ i, (if i ∈ r.1 then 1 else 0) + (if i ∈ r.2 then 1 else 0) = d i)) = ∅ := by
  apply filter_eq_empty_iff.mpr
  intro r hr hp
  apply h
  constructor
  · simp_rw [← hp]
    rw [sum_add_distrib,sum_boole,sum_boole]
    have a := (mem_powersetCard.mp (mem_product.mp hr).1).2
    have b := (mem_powersetCard.mp (mem_product.mp hr).2).2
    simp [a,b,Nat.sub_add_cancel (show j ≤ n by omega)]
  · intro i
    rw [← hp i]
    split_ifs <;> decide

set_option maxHeartbeats 800000 in
/-- The second row contains every double and freely chooses its
remaining entries from the singles. -/
lemma countRows {n j : ℕ} (d : Fin n →₀ ℕ)
    (h : (∑ i, d i) = n ∧ ∀ i, d i ≤ 2) :
    let t := (univ.filter fun i => d i = 2).card
    (((powersetCard (n-j) (univ : Finset (Fin n))) ×ˢ (powersetCard j univ)).filter
      (fun r => ∀ i, (if i ∈ r.1 then 1 else 0) + (if i ∈ r.2 then 1 else 0) = d i)).card =
    if t ≤ j then (n - 2*t).choose (j-t) else 0 := by
  intro t
  let D := univ.filter fun i => d i = 2
  let S := univ.filter fun i => d i = 1
  let R := ((powersetCard (n-j) (univ : Finset (Fin n))) ×ˢ (powersetCard j univ)).filter
    (fun r => ∀ i, (if i ∈ r.1 then 1 else 0) + (if i ∈ r.2 then 1 else 0) = d i)
  have hs : 2 * t + S.card = n := slotSum d h
  have hd : D.card = t := rfl
  have ds : Disjoint D S := disjoint_left.mpr fun _ hi hj => by
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  have sub (r) (hr : r ∈ R) : D ⊆ r.2 := by
    intro i hi
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hr).2 i
    split_ifs at b <;> first | assumption | omega
  have size (r) (hr : r ∈ R) : r.2.card = j :=
    (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hr).1).2).2
  change R.card = _
  split_ifs with hj
  · rw [show n - 2*t = S.card by omega, ← card_powersetCard]
    let f := fun s => (D ∪ (S \ s), D ∪ s)
    apply card_bij' (fun r _ => r.2 \ D) (fun s _ => f s)
    · intro r hr
      refine mem_powersetCard.mpr ⟨?_,by rw [card_sdiff_of_subset (sub r hr),size r hr,hd]⟩
      intro i hi
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
      have eq := (mem_filter.mp hr).2 i
      simp [S,D] at hb ⊢
      split_ifs at eq <;> first | contradiction | omega
    · intro s hmem
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hmem
      have d1 : Disjoint D (S \ s) := ds.mono_right sdiff_subset
      have d2 : Disjoint D s := ds.mono_right hsub
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
        mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩,?_⟩
      · change (D ∪ (S \ s)).card = n-j
        rw [card_union_of_disjoint d1, card_sdiff_of_subset hsub]
        have := card_le_card hsub
        omega
      · change (D ∪ s).card = j
        rw [card_union_of_disjoint d2]
        omega
      · intro i
        have hi := h.2 i
        have mem : i ∈ s → d i = 1 := fun h' => (mem_filter.mp (hsub h')).2
        simp only [f,mem_union,mem_sdiff,D,S,mem_filter,mem_univ,true_and]
        split_ifs <;> grind
    · intro r hr
      apply Prod.ext
      · ext i
        have eq := (mem_filter.mp hr).2 i
        simp only [f,mem_union,mem_sdiff,D,S,mem_filter,mem_univ,true_and]
        split_ifs at eq <;> grind
      · exact union_sdiff_of_subset (sub r hr)
    · intro s hmem
      have dis := ds.mono_right (mem_powersetCard.mp hmem).1
      ext i
      simp only [f, mem_sdiff, mem_union]
      exact ⟨fun p => p.1.resolve_left p.2, fun hi => ⟨Or.inr hi, disjoint_left.mp dis.symm hi⟩⟩
  · apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun r hr =>
      hj (by have := card_le_card (sub r hr); rw [size r hr,hd] at this; exact this)

set_option maxHeartbeats 1000000 in
/-- The entire arbitrary-size height-two branch of the parent. -/
theorem heightTwo (V : Type) [PartialOrder V] [Fintype V]
    (no3 : ¬ ∃ x y z : V, x < y ∧ y < z) :
    let n := Fintype.card V
    let table := fun μ : n.Partition => Nat.card {T : Cells μ ≃ V // IsStrong T}
    let entry := fun (μ : n.Partition) (d : Fin n →₀ ℕ) =>
      let l := μ.parts.sort (· ≥ ·)
      Nat.card {f : (i : Fin l.length) → {s : Finset (Fin n) // s.card = l[i.val]} //
        (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) = d}
    ∃ slack : n.Partition → ℕ, ∀ d : Fin n →₀ ℕ,
      (Nat.card {c : V → Fin n //
        (∀ x y, Incomparable x y → c x ≠ c y) ∧
          (∑ x, Finsupp.single (c x) 1) = d} : ℤ) =
        ∑ μ, ((table μ : ℤ) + (slack μ : ℤ)) * (entry μ d : ℤ) := by
  intro n table entry
  let f : Fin (n/2+1) → n.Partition := fun j =>
    Nat.Partition.ofSums n {n-j.val,j.val} (by simp; omega)
  have hf (j : Fin (n/2+1)) :
      (f j).parts = ({n-j.val,j.val} : Multiset ℕ).filter (· ≠ 0) := rfl
  have fi := shapeInjective f hf
  let C := fun t => Nat.card {w : ((Fin t × Bool) ⊕ Fin (n - 2*t)) ≃ V //
    (∀ i, w (.inl (i,false)) < w (.inl (i,true))) ∧
    ∀ i, ¬ w (.inr (finRotate _ i)) < w (.inr i)}
  let g := Function.extend f (fun j => C j.val) (fun _ => 0)
  have onRows (j) : g (f j) = C j.val := fi.extend_apply _ _ _
  have outside (μ) (h : μ ∉ Set.range f) : g μ = 0 :=
    Function.extend_apply' _ _ _ h
  have le (μ) : table μ ≤ g μ := by
    by_cases hh : μ ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hh
      rw [onRows]
      exact tableBound (V := V) (by omega) _ (hf j)
    have : IsEmpty {T : Cells μ ≃ V // IsStrong T} := by
      constructor
      rintro ⟨T,hT⟩
      obtain ⟨j,he⟩ := twoSupport no3 T hT
      exact hh ⟨j,Nat.Partition.ext ((hf j).trans he.symm)⟩
    simp [table]
  refine ⟨fun μ => g μ - table μ,?_⟩
  intro d
  have splitSlack (μ) : (table μ : ℤ) + ((g μ - table μ : ℕ) : ℤ) = (g μ : ℤ) := by
    rw [Int.ofNat_sub (le μ)]
    ring
  simp_rw [splitSlack]
  have restrict : (∑ j : Fin (n/2+1), (C j.val : ℤ) * (entry (f j) d : ℤ)) =
      ∑ μ, (g μ : ℤ) * (entry μ d : ℤ) := by
    apply Fintype.sum_of_injective f fi
    · intro μ h
      simp [outside μ h]
    · intro j
      rw [onRows]
  rw [← restrict]
  by_cases h : (∑ i, d i) = n ∧ ∀ i, d i ≤ 2
  · let t := (univ.filter fun i => d i = 2).card
    have ht : 2*t ≤ n := by have := slotSum d h; unfold t; omega
    rw [countColors (V := V) rfl d h]
    refine (wordFormula V no3 n t ht).trans ?_
    apply sum_congr rfl
    intro j _
    congr 1
    rw [pairEntry (by omega) _ (hf j) d, countRows d h]
    unfold t
    split_ifs <;> simp
  · have : IsEmpty {c : V → Fin n //
        (∀ x y, Incomparable x y → c x ≠ c y) ∧
          (∑ x, Finsupp.single (c x) 1) = d} :=
      ⟨fun c => h (colorShape no3 d c.val c.property.1 c.property.2)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    symm
    apply sum_eq_zero
    intro j _
    rw [pairEntry (by omega) _ (hf j) d, invalidRows (by omega) _ h]
    simp

-- Source: @AlAntonov, project note 2467983 on arxiv-2509.02841.R1.H1.
-- The tableau transport below uses the same order-isomorphism argument.
lemma tablesIso {V W : Type} [PartialOrder V] [PartialOrder W]
    {n : ℕ} (μ : n.Partition) (e : W ≃o V) :
    Nat.card {T : Cells μ ≃ W // IsStrong T} = Nat.card {T : Cells μ ≃ V // IsStrong T} := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.equivCongr (Equiv.refl (Cells μ)) e.toEquiv) ?_
  intro T
  change IsStrong T ↔ IsStrong (T.trans e.toEquiv)
  have he (x : W) : e.toEquiv x = e x := rfl
  simp only [IsStrong, Incomparable, Equiv.trans_apply, he,
    OrderIso.lt_iff_lt, OrderIso.le_iff_le]

lemma colorsIso {V W : Type} [PartialOrder V] [PartialOrder W] [Fintype V] [Fintype W]
    {n : ℕ} (d : Fin n →₀ ℕ) (e : W ≃o V) :
    Nat.card {c : V → Fin n //
      (∀ x y, Incomparable x y → c x ≠ c y) ∧ (∑ x, Finsupp.single (c x) 1) = d} =
    Nat.card {c : W → Fin n //
      (∀ x y, Incomparable x y → c x ≠ c y) ∧ (∑ x, Finsupp.single (c x) 1) = d} := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.arrowCongr e.toEquiv.symm (Equiv.refl _)) ?_
  intro c
  change _ ↔ (∀ x y, Incomparable x y → c (e x) ≠ c (e y)) ∧
    (∑ x, Finsupp.single (c (e x)) 1) = d
  have eq (x y : W) : Incomparable (e x) (e y) ↔ Incomparable x y := by
    simp [Incomparable]
  have total : (∑ x, Finsupp.single (c (e x)) 1 : Fin n →₀ ℕ) = ∑ x, Finsupp.single (c x) 1 :=
    e.toEquiv.sum_comp (fun x => (Finsupp.single (c x) 1 : Fin n →₀ ℕ))
  rw [total]
  apply and_congr_left'
  constructor
  · intro h x y hi
    exact h _ _ ((eq x y).mpr hi)
  · intro h x y hi
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    exact h x y ((eq x y).mp hi)

lemma predSorted (V : Type) [PartialOrder V] [Fintype V] :
    let n := Fintype.card V
    ∃ r : Fin n ≃ V, ∀ i j : Fin n, i.val ≤ j.val →
        (univ.filter fun x => r x < r i).card ≤ (univ.filter fun x => r x < r j).card := by
  intro n
  let b := (Fintype.equivFin V).symm
  let P := fun i => (univ.filter fun x => x < b i).card
  let r := (Tuple.sort P).trans b
  refine ⟨r,?_⟩
  have he (i : Fin n) : (univ.filter fun x => r x < r i).card = P (Tuple.sort P i) := by
    apply card_bij (fun x _ => r x)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ h => r.injective h
    · intro y hy
      obtain ⟨x,rfl⟩ := r.surjective y
      exact ⟨x,mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩,rfl⟩
  intro i j hij
  rw [he,he]
  exact Tuple.monotone_sort P hij

lemma pullbackCensus {V W : Type} [PartialOrder V] [Fintype V] [Fintype W]
    (n : ℕ) (r : W ≃ V) (h : IsThreePlusOneFree V) (chain : ∃ a b c : V, a < b ∧ b < c)
    (test : let o := r.partialOrder
            @IsThreePlusOneFree W o →
            (∃ a b c : W, o.lt a b ∧ o.lt b c) →
            let table := fun μ : n.Partition => Nat.card {T : Cells μ ≃ W // @IsStrong W o _ _ T}
            let entry := fun (μ : n.Partition) (d : Fin n →₀ ℕ) =>
              let l := μ.parts.sort (· ≥ ·)
              Nat.card {f : (i : Fin l.length) → {s : Finset (Fin n) // s.card = l[i.val]} //
                (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) = d}
            ∃ slack : n.Partition → ℕ, ∀ d : Fin n →₀ ℕ,
              (Nat.card {c : W → Fin n //
                (∀ x y, @Incomparable W o x y → c x ≠ c y) ∧
                  (∑ x, Finsupp.single (c x) 1) = d} : ℤ) =
                ∑ μ, ((table μ : ℤ) + (slack μ : ℤ)) * (entry μ d : ℤ)) :
    let table := fun μ : n.Partition => Nat.card {T : Cells μ ≃ V // IsStrong T}
    let entry := fun (μ : n.Partition) (d : Fin n →₀ ℕ) =>
      let l := μ.parts.sort (· ≥ ·)
      Nat.card {f : (i : Fin l.length) → {s : Finset (Fin n) // s.card = l[i.val]} //
        (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) = d}
    ∃ slack : n.Partition → ℕ, ∀ d : Fin n →₀ ℕ,
      (Nat.card {c : V → Fin n //
        (∀ x y, Incomparable x y → c x ≠ c y) ∧
          (∑ x, Finsupp.single (c x) 1) = d} : ℤ) =
        ∑ μ, ((table μ : ℤ) + (slack μ : ℤ)) * (entry μ d : ℤ) := by
  let o := r.partialOrder
  let e : W ≃o V := ⟨r,Iff.rfl⟩
  have hw : IsThreePlusOneFree W :=
    fun a b c d hab hbc ha hb hc => h (r a) (r b) (r c) (r d) hab hbc ha hb hc
  obtain ⟨a,b,c,hab,hbc⟩ := chain
  obtain ⟨a,rfl⟩ := r.surjective a
  obtain ⟨b,rfl⟩ := r.surjective b
  obtain ⟨c,rfl⟩ := r.surjective c
  obtain ⟨s,hs⟩ := test hw ⟨a,b,c,hab,hbc⟩
  refine ⟨s,fun d => ?_⟩
  rw [colorsIso d e]
  refine (hs d).trans ?_
  apply sum_congr rfl
  intro μ _
  simp only [tablesIso μ e]

/-- Small orders with a three-chain and no induced two plus two.
Label vertices by nondecreasing number of predecessors. -/
def H1 : Prop := ∀ (n : ℕ) (o : PartialOrder (Fin n)), n ≤ 10 →
    @IsThreePlusOneFree (Fin n) o →
    (∃ a b c : Fin n, o.lt a b ∧ o.lt b c) →
    (∀ i j : Fin n, i.val ≤ j.val →
      (univ.filter fun x => o.lt x i).card ≤ (univ.filter fun x => o.lt x j).card) →
    (let inc := @Incomparable (Fin n) o
     ¬ ∃ a b c d : Fin n, o.lt a b ∧ o.lt c d ∧
      inc a c ∧ inc a d ∧ inc b c ∧ inc b d) →
    let table := fun μ : n.Partition => Nat.card {T : Cells μ ≃ Fin n // @IsStrong (Fin n) o _ _ T}
    let entry := fun (μ : n.Partition) (d : Fin n →₀ ℕ) =>
      let l := μ.parts.sort (· ≥ ·)
      Nat.card {f : (i : Fin l.length) → {s : Finset (Fin n) // s.card = l[i.val]} //
        (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) = d}
    ∃ slack : n.Partition → ℕ, ∀ d : Fin n →₀ ℕ,
      (Nat.card {c : Fin n → Fin n //
        (∀ x y, @Incomparable (Fin n) o x y → c x ≠ c y) ∧
          (∑ x, Finsupp.single (c x) 1) = d} : ℤ) =
        ∑ μ, ((table μ : ℤ) + (slack μ : ℤ)) * (entry μ d : ℤ)

/-- Small orders with a three-chain and an induced two plus two.
Label vertices by nondecreasing number of predecessors. -/
def H2 : Prop := ∀ (n : ℕ) (o : PartialOrder (Fin n)), n ≤ 10 →
    @IsThreePlusOneFree (Fin n) o →
    (∃ a b c : Fin n, o.lt a b ∧ o.lt b c) →
    (∀ i j : Fin n, i.val ≤ j.val →
      (univ.filter fun x => o.lt x i).card ≤ (univ.filter fun x => o.lt x j).card) →
    (let inc := @Incomparable (Fin n) o
     ∃ a b c d : Fin n, o.lt a b ∧ o.lt c d ∧
      inc a c ∧ inc a d ∧ inc b c ∧ inc b d) →
    let table := fun μ : n.Partition => Nat.card {T : Cells μ ≃ Fin n // @IsStrong (Fin n) o _ _ T}
    let entry := fun (μ : n.Partition) (d : Fin n →₀ ℕ) =>
      let l := μ.parts.sort (· ≥ ·)
      Nat.card {f : (i : Fin l.length) → {s : Finset (Fin n) // s.card = l[i.val]} //
        (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) = d}
    ∃ slack : n.Partition → ℕ, ∀ d : Fin n →₀ ℕ,
      (Nat.card {c : Fin n → Fin n //
        (∀ x y, @Incomparable (Fin n) o x y → c x ≠ c y) ∧
          (∑ x, Finsupp.single (c x) 1) = d} : ℤ) =
        ∑ μ, ((table μ : ℤ) + (slack μ : ℤ)) * (entry μ d : ℤ)

theorem main : H1 → H2 → OMA.R_arxiv_2509_02841_R1.H1 := by
  intro unit other V _ _ hP h
  by_cases ht : ∃ a b c : V, a < b ∧ b < c
  · let n := Fintype.card V
    have hn : n ≤ 10 := h.resolve_right (not_not.mpr ht)
    obtain ⟨r,order⟩ := predSorted V
    refine pullbackCensus n r hP ht ?_
    intro o hp hc
    let inc := @Incomparable (Fin n) o
    by_cases h22 : ∃ a b c d : Fin n, o.lt a b ∧ o.lt c d ∧
        inc a c ∧ inc a d ∧ inc b c ∧ inc b d
    · exact other n o hn hp hc order h22
    · exact unit n o hn hp hc order h22
  · exact heightTwo V ht

end OMA.R_arxiv_2509_02841_R1_H1_R1
