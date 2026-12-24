import OMAStatements.S_mo_471241
import Mathlib

open OMA.S_mo_471241

namespace OMA.P_mo_471241

theorem quotMem {A : Type} [CommRing A] (I : RingIdeal A) (x y : A)
    (h : toQuot I x = toQuot I y) : I.mem (x - y) := by
  let P : RingQuot I → Prop := Quot.lift (fun z => I.mem (z - y)) (by
    intro u v huv
    change I.mem (u - v) at huv
    apply propext
    constructor
    · intro hu
      have ht := I.add_mem (I.neg_mem huv) hu
      rwa [show -(u - v) + (u - y) = v - y by abel] at ht
    · intro hv
      have ht := I.add_mem huv hv
      rwa [show (u - v) + (v - y) = u - y by abel] at ht)
  have hy : P (toQuot I y) := by change I.mem (y - y); simpa using I.zero_mem
  change P (toQuot I x)
  rwa [h]

theorem combAppend {k A : Type} [CommRing A] (s : k → A → A)
    (xs ys : List (k × A)) : linComb s (xs ++ ys) = linComb s xs + linComb s ys := by
  induction xs with
  | nil => simp [linComb]
  | cons p xs ih => rcases p with ⟨c, v⟩; simp [linComb, ih, add_assoc]

theorem lengthFold {A : Type} (B : Nat → List A) (l : List Nat) (a : Nat) :
    l.foldl (fun acc j => acc + (B j).length) a = a + (l.flatMap B).length := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih => simp [ih, Nat.add_assoc]

end OMA.P_mo_471241

open OMA.P_mo_471241

theorem OMA.solution : type_of% @OMA.S_mo_471241.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G A _ _ α F
    have one n (q : RingQuot (F.ideal n)) : infAction F n 1 q = q := by
      induction q using Quot.ind with
      | _ a =>
        change toQuot (F.ideal n) (α.act 1 a) = toQuot (F.ideal n) a
        rw [α.act_one]
    have mul n g h (q : RingQuot (F.ideal n)) :
        infAction F n (g * h) q = infAction F n g (infAction F n h q) := by
      induction q using Quot.ind with
      | _ a =>
        change toQuot (F.ideal n) (α.act (g * h) a) =
          toQuot (F.ideal n) (α.act g (α.act h a))
        rw [α.act_mul]
    have fix n g : infKer F n g ↔ ∀ q, infAction F n g q = q := by
      constructor
      · intro h q
        induction q using Quot.ind with
        | _ a => exact Quot.sound (h a)
      · intro h a
        exact quotMem _ _ _ (h (toQuot (F.ideal n) a))
    have intersect (hk : ∀ a, (∀ n, (F.ideal n).mem a) → a = 0) (g : G) :
        (∀ n, infKer F n g) ↔ ∀ a, α.act g a = a := by
      constructor
      · intro h a
        exact sub_eq_zero.mp (hk _ fun n => h n a)
      · intro h n a
        change (F.ideal n).mem (α.act g a - a)
        rw [h a, sub_self]
        exact (F.ideal n).zero_mem
    refine ⟨one, mul, ?_, fun n => (fix n 1).mpr (one n), ?_, ?_, ?_, intersect, ?_⟩
    · intro n g h a
      exact F.antitone n _ (h a)
    · intro n g h hg hh
      apply (fix n _).mpr
      intro q
      rw [mul, (fix n h).mp hh, (fix n g).mp hg]
    · intro n g hg
      apply (fix n _).mpr
      intro q
      have h := mul n g g⁻¹ q
      rwa [mul_inv_cancel, one, (fix n g).mp hg, eq_comm] at h
    · intro n g h hh
      apply (fix n _).mpr
      intro q
      rw [mul, mul, (fix n h).mp hh, ← mul, mul_inv_cancel, one]
    · intro hk faithful N stable g₁ g₂ h
      have hN : infKer F N (g₂⁻¹ * g₁) := (fix N _).mpr fun q => by
        rw [mul, h, ← mul, inv_mul_cancel, one]
      have ha (m : Nat) (hm : m ≤ N) : infKer F m (g₂⁻¹ * g₁) := by
        intro a
        have ht : Antitone (fun j : Nat => {b : A | (F.ideal j).mem b}) :=
          antitone_nat_of_succ_le (fun j _ hb => F.antitone j _ hb)
        exact ht hm (hN a)
      have he := faithful _ ((intersect hk _).mp fun m =>
        if hm : N ≤ m then stable m hm _ hN else ha m (by omega))
      simpa using congrArg (fun g => g₂ * g) he
  · intro k _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z; simp [quadConj]
    · intro z w; simp [quadConj, quadAdd, neg_add, add_comm]
    · intro z w; apply Prod.ext <;> simp [quadConj, quadMul] <;> ring
    · simp [quadConj]
    · intro h he
      have hv : -(1 : k) = 1 := congrArg Prod.snd he
      apply h
      linear_combination -hv
  · intro k A _ s n V B _ hzero hstep
    let T := (List.range n).flatMap B
    refine ⟨T, ?_, by simpa [T] using (lengthFold B (List.range n) 0).symm⟩
    have aux (m j : Nat) (hj : j + m = n) (a : A) (ha : V j a) : inSpan s T a := by
      induction m generalizing j a with
      | zero =>
        have e : j = n := by omega
        exact ⟨[], by simp, (hzero a (e ▸ ha)).symm⟩
      | succ m ih =>
        obtain ⟨b, ⟨xs, hx, ex⟩, hb⟩ := hstep j a ha
        obtain ⟨ys, hy, ey⟩ := ih (j + 1) (by omega) (a - b) hb
        refine ⟨xs ++ ys, ?_, by rw [combAppend, ex, ey]; abel⟩
        intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), hx p h⟩
        · exact hy p h
    exact fun a ha => aux n 0 (zero_add n) a ha
  · constructor
    · intro G A _ _ α g a ha
      change a = 0 at ha
      change α.act g a = 0
      rw [ha, α.act_zero]
    · intro k _ hk B
      let D := B.foldl (fun d p => max d (p.deg + 1)) 0
      have bound (l : List (BoundedPoly k)) (a : Nat) :
          a ≤ l.foldl (fun d p => max d (p.deg + 1)) a ∧
          ∀ q ∈ l, q.deg < l.foldl (fun d p => max d (p.deg + 1)) a := by
        induction l generalizing a with
        | nil => simp
        | cons p l ih =>
          obtain ⟨h₀, h₁⟩ := ih (max a (p.deg + 1))
          refine ⟨(le_max_left _ _).trans h₀, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with e | h
          · subst q; exact lt_of_lt_of_le (Nat.lt_succ_self p.deg)
              ((le_max_right _ _).trans h₀)
          · exact h₁ q h
      refine ⟨D, fun cs h => ?_⟩
      have hz : polyLinComb cs D = 0 := by
        induction cs with
        | nil => rfl
        | cons p cs ih =>
          obtain ⟨q, hq, e⟩ := h p (by simp)
          rcases p with ⟨c, p⟩
          change p = q.coeff at e
          subst p
          rw [polyLinComb, q.vanish D ((bound B 0).2 q hq), mul_zero, zero_add]
          exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)
      simpa [hz, monomial] using Ne.symm hk
