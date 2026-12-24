import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Reduction `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1` of step `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4`.
Classifies the third support point on the three-secant through two specified
double points whose heavy-line labels are disjoint.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Mat := Rows → Points → Bool

private def labels (M : Mat) (e : Equiv.Perm (Fin 6)) (p : Fin 19) : Finset (Fin 6) :=
  (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true).map e.toEmbedding

private def code (X : Finset (Fin 6)) : Nat := ∑ a ∈ X, 2^a.val

private theorem code_bit (X : Finset (Fin 6)) (i : Fin 6) :
    (code X).testBit i.val = decide (i ∈ X) := by
  revert X i
  decide

private def pattern (M : Mat) (e : Equiv.Perm (Fin 6)) (pat : List Nat) : Prop :=
  (((univ.filter fun p => 2 ≤ (labels M e p).card).image (labels M e)).image code) =
    pat.toFinset

private theorem mem_labels (M : Mat) (e : Equiv.Perm (Fin 6))
    (p : Fin 19) (i : Fin 6) :
    i ∈ labels M e p ↔ M (.inl (e.symm i)) (.inl p) = true := by
  simp [labels]

private theorem code_inj : Function.Injective code := by
  intro X Y h
  ext i
  have hbit := congrArg (fun n : Nat => n.testBit i.val) h
  rw [code_bit, code_bit] at hbit
  simpa using hbit

private theorem of_pattern {M : Mat} {e : Equiv.Perm (Fin 6)} {pat : List Nat}
    (hp : pattern M e pat) {X : Finset (Fin 6)} (hX : code X ∈ pat.toFinset) :
    ∃ p, labels M e p = X := by
  rw [← hp] at hX
  obtain ⟨Y, hY, heq⟩ := mem_image.mp hX
  obtain ⟨p, _, hpY⟩ := mem_image.mp hY
  exact ⟨p, hpY.trans (code_inj heq)⟩

private theorem labels_nonempty {M : Mat} {e : Equiv.Perm (Fin 6)} {pat : List Nat}
    (hp : pattern M e pat) (hlen : pat.toFinset.card = 11)
    (five : ∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5)
    (meet : ∀ l m : Rows, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (maxPair : ∀ p : Fin 19,
      (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true).card ≤ 2) :
    ∀ p, (labels M e p).Nonempty := by
  let D := univ.filter fun p => 2 ≤ (labels M e p).card
  have inj : Set.InjOn (labels M e) (D : Set (Fin 19)) := by
    intro p hp q _ heq
    have hcard : 1 < (labels M e p).card := (mem_filter.mp hp).2
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hcard
    have hn : (Sum.inl (e.symm i) : Rows) ≠ .inl (e.symm j) :=
      fun h => hij (e.symm.injective (Sum.inl.inj h))
    obtain ⟨z, _, unique⟩ := meet _ _ hn
    have hz₁ := unique (.inl p) ⟨(mem_labels M e p i).mp hi, (mem_labels M e p j).mp hj⟩
    have hz₂ := unique (.inl q)
      ⟨(mem_labels M e q i).mp (heq ▸ hi), (mem_labels M e q j).mp (heq ▸ hj)⟩
    exact Sum.inl.inj (hz₁.trans hz₂.symm)
  have hD : D.card = 11 := by
    change ((D.image (labels M e)).image code) = pat.toFinset at hp
    have hc := congrArg Finset.card hp
    rw [card_image_of_injective _ code_inj, card_image_of_injOn inj] at hc
    exact hc.trans hlen
  have total : ∑ p : Fin 19, (labels M e p).card = 30 := by
    simp only [labels, card_map]
    have eq : ∑ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true).card =
        ∑ p : Fin 19, ∑ a : Fin 6, if M (.inl a) (.inl p) = true then 1 else 0 := by
      simp
    rw [eq, sum_comm]
    simp [five]
  let N := univ.filter fun p => (labels M e p).Nonempty
  have sum_eq : ∑ p : Fin 19, (labels M e p).card = N.card + D.card := by
    have eq (p : Fin 19) : (labels M e p).card =
        (if (labels M e p).Nonempty then 1 else 0) +
        (if 2 ≤ (labels M e p).card then 1 else 0) := by
      have h := maxPair p
      rw [← card_map e.toEmbedding] at h
      change (labels M e p).card ≤ 2 at h
      by_cases hn : (labels M e p).Nonempty
      · have := card_pos.mpr hn
        by_cases hd : 2 ≤ (labels M e p).card <;> simp [hn, hd] <;> omega
      · have : ¬ 0 < (labels M e p).card := fun pos => hn (card_pos.mp pos)
        simp [hn, show (labels M e p).card = 0 by omega]
    calc
      _ = ∑ p : Fin 19, ((if (labels M e p).Nonempty then 1 else 0) +
            (if 2 ≤ (labels M e p).card then 1 else 0)) := sum_congr rfl fun p _ => eq p
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, ← sum_filter]
        simp [N, D]
  have hN : N = univ := eq_univ_of_card N (by simp; omega)
  intro p
  exact (mem_filter.mp (hN ▸ mem_univ p : p ∈ N)).2

private def triple (M : Mat) (e : Equiv.Perm (Fin 6))
    (X Y Z : Finset (Fin 6)) : Prop :=
  ∃ (p q r : Fin 19) (b : Fin 37),
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    labels M e p = X ∧ labels M e q = Y ∧ labels M e r = Z ∧
    M (.inr (.inl b)) (.inl p) = true ∧ M (.inr (.inl b)) (.inl q) = true ∧
    M (.inr (.inl b)) (.inl r) = true

private theorem third_point {M : Mat} {e : Equiv.Perm (Fin 6)} {pat : List Nat}
    (hp : pattern M e pat) {X Y T : Finset (Fin 6)}
    (hx : code X ∈ pat.toFinset) (hy : code Y ∈ pat.toFinset)
    (hne : X ≠ Y) (hd : Disjoint X Y) (ht : X ∪ Y ∪ T = univ)
    (meet : ∀ l m : Rows, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (join : ∀ p q : Points, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (three : ∀ b : Fin 37,
      (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3)
    (one : ∀ c : Fin 68,
      (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) :
    ∃ r : Fin 19, labels M e r ⊆ T ∧ triple M e X Y (labels M e r) := by
  obtain ⟨p, hpX⟩ := of_pattern hp hx
  obtain ⟨q, hqY⟩ := of_pattern hp hy
  have hpq : p ≠ q := fun h => hne (hpX.symm.trans (h ▸ hqY))
  obtain ⟨l, ⟨hlp, hlq⟩, _⟩ := join (.inl p) (.inl q) (fun h => hpq (Sum.inl.inj h))
  have hb : ∃ b : Fin 37, l = .inr (.inl b) := by
    cases l with
    | inl a =>
      have h1 := (mem_labels M e p (e a)).mpr (by simpa using hlp)
      have h2 := (mem_labels M e q (e a)).mpr (by simpa using hlq)
      exact (disjoint_left.mp hd (hpX ▸ h1) (hqY ▸ h2)).elim
    | inr l =>
      cases l with
      | inl b => exact ⟨b, rfl⟩
      | inr c =>
        have hle : ({p,q} : Finset (Fin 19)) ⊆
            univ.filter fun s : Fin 19 => M (.inr (.inr c)) (.inl s) = true := by
          simp [insert_subset_iff, hlp, hlq]
        have hcard := card_le_card hle
        rw [card_pair hpq, one] at hcard
        omega
  obtain ⟨b, rfl⟩ := hb
  let R := univ.filter fun s : Fin 19 => M (.inr (.inl b)) (.inl s) = true
  have hlt : ({p,q} : Finset (Fin 19)).card < R.card := by
    rw [card_pair hpq, show R.card = 3 from three b]
    decide
  obtain ⟨r, hr, hnot⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hpr : p ≠ r := by
    intro h
    exact hnot (by simp [← h])
  have hqr : q ≠ r := by
    intro h
    exact hnot (by simp [← h])
  have hlr := (mem_filter.mp hr).2
  refine ⟨r, ?_, p, q, r, b, hpq, hpr, hqr, hpX, hqY, rfl, hlp, hlq, hlr⟩
  intro i hi
  have forbid (s : Fin 19) (hs : s ≠ r)
      (hls : M (.inr (.inl b)) (.inl s) = true) : i ∉ labels M e s := by
    intro his
    obtain ⟨z, _, unique⟩ := meet (.inr (.inl b)) (.inl (e.symm i)) (by simp)
    exact hs (Sum.inl.inj ((unique _ ⟨hls, (mem_labels M e s i).mp his⟩).trans
      (unique _ ⟨hlr, (mem_labels M e r i).mp hi⟩).symm))
  have hix : i ∉ X := hpX ▸ forbid p hpr hlp
  have hiy : i ∉ Y := hqY ▸ forbid q hqr hlq
  have hall : i ∈ X ∪ Y ∪ T := ht.symm ▸ mem_univ i
  simpa [hix, hiy] using hall

private theorem subset_pair {X : Finset (Fin 6)} {a b : Fin 6}
    (h : X ⊆ {a,b}) : X = ∅ ∨ X = {a} ∨ X = {b} ∨ X = {a,b} := by
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
  · right; right; right
    exact Subset.antisymm h (by simp [insert_subset_iff, ha, hb])
  · right; left
    apply Subset.antisymm _ (by simpa using ha)
    intro i hi
    simpa [show i ≠ b from fun eq => hb (eq ▸ hi)] using h hi
  · right; right; left
    apply Subset.antisymm _ (by simpa using hb)
    intro i hi
    simpa [show i ≠ a from fun eq => ha (eq ▸ hi)] using h hi
  · left
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    simpa [show i ≠ a from fun eq => ha (eq ▸ hi),
      show i ≠ b from fun eq => hb (eq ▸ hi)] using h hi

private theorem not_missing {M : Mat} {e : Equiv.Perm (Fin 6)} {pat : List Nat}
    (hp : pattern M e pat) (r : Fin 19) {X : Finset (Fin 6)}
    (heq : labels M e r = X) (hc : 2 ≤ X.card) (hmiss : code X ∉ pat.toFinset) : False := by
  apply hmiss
  rw [← hp, ← heq]
  exact mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, heq.symm ▸ hc⟩))


def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    ∃ e : Equiv.Perm (Fin 6), pattern M e [3, 5, 6, 9, 10, 12, 17, 18, 36, 40, 48] ∧
      triple M e {0,1} {2,5} {3}

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    ∃ e : Equiv.Perm (Fin 6), pattern M e [3, 5, 6, 9, 10, 12, 17, 18, 36, 40, 48] ∧
      triple M e {0,1} {2,5} {4}

def H3 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    ∃ e : Equiv.Perm (Fin 6), pattern M e [3, 5, 6, 9, 10, 17, 20, 24, 34, 36, 40] ∧
      triple M e {0,2} {1,3} {4}

def H4 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    ∃ e : Equiv.Perm (Fin 6), pattern M e [3, 5, 6, 9, 10, 17, 20, 24, 34, 36, 40] ∧
      triple M e {0,2} {1,3} {5}

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro no1 no2 no3 no4
  rintro ⟨M, rows, cols, meet, join, five, three, one, inside, outside, maxPair, e, i, hpat⟩
  fin_cases i
  · simp only [List.getElem!_cons_zero] at hpat
    have pat : pattern M e [3, 5, 6, 9, 10, 12, 17, 18, 36, 40, 48] := by
      simpa only [pattern, labels, card_map, image_image, Function.comp_def, code] using hpat
    obtain ⟨r, sub, ends⟩ := third_point (X := {0,1}) (Y := {2,5}) (T := {3,4}) pat
      (by decide) (by decide) (by decide) (by decide) (by decide) meet join three one
    rcases subset_pair sub with h | h | h | h
    · have nonempty := labels_nonempty pat (by decide) five meet maxPair r
      rw [h] at nonempty
      exact not_nonempty_empty nonempty
    · exact no1 ⟨M, rows, cols, meet, join, five, three, one, inside, outside, maxPair, e, pat, h ▸ ends⟩
    · exact no2 ⟨M, rows, cols, meet, join, five, three, one, inside, outside, maxPair, e, pat, h ▸ ends⟩
    · exact not_missing pat r h (by decide) (by decide)
  · simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hpat
    have pat : pattern M e [3, 5, 6, 9, 10, 17, 20, 24, 34, 36, 40] := by
      simpa only [pattern, labels, card_map, image_image, Function.comp_def, code] using hpat
    obtain ⟨r, sub, ends⟩ := third_point (X := {0,2}) (Y := {1,3}) (T := {4,5}) pat
      (by decide) (by decide) (by decide) (by decide) (by decide) meet join three one
    rcases subset_pair sub with h | h | h | h
    · have nonempty := labels_nonempty pat (by decide) five meet maxPair r
      rw [h] at nonempty
      exact not_nonempty_empty nonempty
    · exact no3 ⟨M, rows, cols, meet, join, five, three, one, inside, outside, maxPair, e, pat, h ▸ ends⟩
    · exact no4 ⟨M, rows, cols, meet, join, five, three, one, inside, outside, maxPair, e, pat, h ▸ ends⟩
    · exact not_missing pat r h (by decide) (by decide)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
