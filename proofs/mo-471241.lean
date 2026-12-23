import OMAStatements.S_mo_471241
import Mathlib

namespace OMA.S_mo_471241.Helper
open OMA.S_mo_471241

lemma quot_eq {A : Type} [CommRing A] (I : RingIdeal A) (x y : A)
    (h : toQuot I x = toQuot I y) : I.mem (x - y) := by
  have := Quot.eqvGen_exact h
  clear h
  induction this with
  | rel a b hab => exact hab
  | refl a => simpa using I.zero_mem
  | symm a b _ ih => have := I.neg_mem ih; simpa using this
  | trans a b c _ _ ih1 ih2 => have := I.add_mem ih1 ih2; simpa using this

lemma act_sub {G A : Type} [Group G] [CommRing A] (α : RingAction G A) (g : G) (x y : A) :
    α.act g (x - y) = α.act g x - α.act g y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, α.act_add, α.act_neg]

lemma act_act_inv {G A : Type} [Group G] [CommRing A] (α : RingAction G A) (g : G) (a : A) :
    α.act g (α.act g⁻¹ a) = a := by
  rw [← α.act_mul, mul_inv_cancel, α.act_one]

lemma act_inv_act {G A : Type} [Group G] [CommRing A] (α : RingAction G A) (g : G) (a : A) :
    α.act g⁻¹ (α.act g a) = a := by
  rw [← α.act_mul, inv_mul_cancel, α.act_one]

lemma mem_le {G A : Type} [Group G] [CommRing A] {α : RingAction G A}
    (F : InvIdealFiltration α) {n m : Nat} (h : n ≤ m) (a : A) :
    (F.ideal m).mem a → (F.ideal n).mem a := by
  induction m, h using Nat.le_induction with
  | base => exact id
  | succ m _ ih => exact fun hm => ih (F.antitone m a hm)

lemma linComb_append {k A : Type} [CommRing A] (smul : k → A → A) (l1 l2 : List (k × A)) :
    linComb smul (l1 ++ l2) = linComb smul l1 + linComb smul l2 := by
  induction l1 with
  | nil => simp [linComb]
  | cons p l ih => obtain ⟨c, v⟩ := p; simp only [List.cons_append, linComb, ih]; ring

lemma inSpan_mono {k A : Type} [CommRing A] (smul : k → A → A) {B B' : List A} {x : A}
    (h : inSpan smul B x) (hB : ∀ y ∈ B, y ∈ B') : inSpan smul B' x := by
  obtain ⟨cs, hcs, e⟩ := h
  exact ⟨cs, fun p hp => hB _ (hcs p hp), e⟩

lemma inSpan_add {k A : Type} [CommRing A] (smul : k → A → A) {B : List A} {x y : A}
    (hx : inSpan smul B x) (hy : inSpan smul B y) : inSpan smul B (x + y) := by
  obtain ⟨cs, hcs, e⟩ := hx
  obtain ⟨ds, hds, f⟩ := hy
  refine ⟨cs ++ ds, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hcs p h
    · exact hds p h
  · rw [linComb_append, e, f]

lemma len_flat {A : Type} (B : Nat → List A) (n : Nat) :
    ((List.range n).flatMap B).length = (List.range n).foldl (fun acc j => acc + (B j).length) 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.flatMap_append, List.foldl_append, ih]

lemma part3 (k A : Type) [CommRing A] (smul : k → A → A)
    (n : Nat) (V : Nat → A → Prop) (B : Nat → List A)
    (hn : ∀ a, V n a → a = 0)
    (hB : ∀ j a, V j a → ∃ b, inSpan smul (B j) b ∧ V (j + 1) (a - b)) :
    ∃ Btot : List A,
      (∀ a, V 0 a → inSpan smul Btot a) ∧
      Btot.length = (List.range n).foldl (fun acc j => acc + (B j).length) 0 := by
  refine ⟨(List.range n).flatMap B, ?_, len_flat B n⟩
  have key : ∀ i, i ≤ n → ∀ a, V (n - i) a → inSpan smul ((List.range n).flatMap B) a := by
    intro i
    induction i with
    | zero =>
      intro _ a ha
      rw [hn a (by simpa using ha)]
      exact ⟨[], by simp, rfl⟩
    | succ i ih =>
      intro hi a ha
      obtain ⟨b, hb, hab⟩ := hB _ a ha
      have h1 : n - (i+1) + 1 = n - i := by omega
      rw [h1] at hab
      have h2 := ih (by omega) _ hab
      have h3 : inSpan smul ((List.range n).flatMap B) b :=
        inSpan_mono smul hb (fun y hy => List.mem_flatMap.mpr
          ⟨n - (i+1), List.mem_range.mpr (by omega), hy⟩)
      have := inSpan_add smul h3 h2
      rwa [add_sub_cancel] at this
  intro a ha
  exact key n (Nat.le_refl n) a (by simpa using ha)

lemma part4 (k : Type) [CommRing k] (h1 : (1 : k) ≠ 0) (B : List (BoundedPoly k)) :
    ∃ D : Nat, ∀ cs : List (k × (Nat → k)),
      (∀ p ∈ cs, ∃ q ∈ B, p.2 = q.coeff) →
      polyLinComb cs D ≠ monomial D D := by
  refine ⟨(B.map BoundedPoly.deg).sum + 1, ?_⟩
  intro cs hcs
  have hz : polyLinComb cs ((B.map BoundedPoly.deg).sum + 1) = 0 := by
    induction cs with
    | nil => rfl
    | cons p rest ih =>
      obtain ⟨c, f⟩ := p
      obtain ⟨q, hq, hqf⟩ := hcs (c, f) List.mem_cons_self
      have hdeg : q.deg < (B.map BoundedPoly.deg).sum + 1 :=
        Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem hq))
      simp only [polyLinComb]
      rw [ih (fun p hp => hcs p (List.mem_cons_of_mem _ hp))]
      simp only at hqf
      rw [hqf, q.vanish _ hdeg]
      ring
  rw [hz]
  unfold monomial
  rw [if_pos rfl]
  exact h1.symm

end OMA.S_mo_471241.Helper

open OMA.S_mo_471241 OMA.S_mo_471241.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_471241.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G A _ _ α F
    have kr : ∀ (g : G), (∀ n, infKer F n g) → (∀ a : A, (∀ n, (F.ideal n).mem a) → a = 0) →
        ∀ a, α.act g a = a := by
      intro g h hK a
      exact sub_eq_zero.mp (hK _ (fun n => h n a))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n q
      induction q using Quot.ind with
      | mk a =>
        change toQuot _ (α.act 1 a) = toQuot _ a
        rw [α.act_one]
    · intro n g h q
      induction q using Quot.ind with
      | mk a =>
        change toQuot _ (α.act (g * h) a) = toQuot _ (α.act g (α.act h a))
        rw [α.act_mul]
    · intro n g h a
      exact F.antitone n _ (h a)
    · intro n a
      rw [α.act_one, sub_self]
      exact (F.ideal n).zero_mem
    · intro n g h hg hh a
      have e : α.act (g*h) a - a = α.act g (α.act h a - a) + (α.act g a - a) := by
        rw [α.act_mul, act_sub]; ring
      rw [e]
      exact (F.ideal n).add_mem (F.invariant n g _ (hh a)) (hg a)
    · intro n g hg a
      have e : α.act g⁻¹ a - a = -(α.act g (α.act g⁻¹ a) - α.act g⁻¹ a) := by
        rw [act_act_inv]; ring
      rw [e]
      exact (F.ideal n).neg_mem (hg _)
    · intro n g h hh a
      have e : α.act (g*h*g⁻¹) a - a = α.act g (α.act h (α.act g⁻¹ a) - α.act g⁻¹ a) := by
        simp only [act_sub, α.act_mul, act_act_inv]
      rw [e]
      exact F.invariant n g _ (hh _)
    · intro hK g
      constructor
      · intro h; exact kr g h hK
      · intro h n a
        rw [h a, sub_self]
        exact (F.ideal n).zero_mem
    · intro hK hfaith N hstab g₁ g₂ heq
      have hN : infKer F N (g₂⁻¹ * g₁) := by
        intro a
        have h1 : toQuot (F.ideal N) (α.act g₁ a) = toQuot (F.ideal N) (α.act g₂ a) :=
          heq (toQuot _ a)
        have e : α.act (g₂⁻¹ * g₁) a - a = α.act g₂⁻¹ (α.act g₁ a - α.act g₂ a) := by
          simp only [act_sub, α.act_mul, act_inv_act]
        rw [e]
        exact F.invariant N _ _ (quot_eq _ _ _ h1)
      have hall : ∀ n, infKer F n (g₂⁻¹ * g₁) := by
        intro n
        rcases le_total N n with h | h
        · exact hstab n h _ hN
        · intro a; exact mem_le F h _ (hN a)
      have := hfaith _ (kr _ hall hK)
      exact (inv_mul_eq_one.mp this).symm
  · intro k _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z; simp [quadConj]
    · intro z w
      show ((z.1 + w.1, -(z.2 + w.2)) : k × k) = (z.1 + w.1, -z.2 + -w.2)
      rw [neg_add]
    · intro z w; simp only [quadConj, quadMul, Prod.mk.injEq]; constructor <;> ring
    · simp [quadConj]
    · intro h2 h
      simp only [quadConj, Prod.mk.injEq] at h
      apply h2
      have := h.2
      calc (2 : k) = 1 - (-1) := by ring
        _ = 0 := by rw [this]; ring
  · intro k A _ smul n V B _ hn hB
    exact part3 k A smul n V B hn hB
  · refine ⟨?_, ?_⟩
    · intro G A _ _ α g a ha
      show α.act g a = 0
      rw [show a = 0 from ha, α.act_zero]
    · intro k _ h1 B
      exact part4 k h1 B
