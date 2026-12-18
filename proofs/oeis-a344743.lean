import OMAStatements.S_oeis_a344743
import Mathlib

namespace OMA.P_a344743
open OMA.S_oeis_a344743

lemma ras_cons2 (a b : ℕ) (t : List ℕ) :
    revAltSum (a :: b :: t) = (-1 : ℤ) ^ t.length * ((b : ℤ) - a) + revAltSum t := by
  unfold revAltSum
  show ∑ i : Fin (t.length + 1 + 1), (-1 : ℤ) ^ (t.length + 1 + 1 - 1 - (i : ℕ)) * ((a :: b :: t).get i : ℤ) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
    List.getElem_cons_succ]
  have e : ∀ i : Fin t.length, t.length + 1 + 1 - 1 - (i.val + 1 + 1) = t.length - 1 - i.val := by
    intro i; omega
  simp only [e]
  rw [show t.length + 1 + 1 - 1 - 0 = t.length + 1 by omega, show t.length + 1 + 1 - 1 - (0 + 1) = t.length by omega,
    pow_succ]
  ring

def bump : List ℕ → List ℕ
  | [] => []
  | a :: t => (a+1) :: t

lemma bounds : ∀ l : List ℕ, l.Pairwise (· ≥ ·) → Even l.length →
    revAltSum l ≤ 0 ∧ (l ≠ [] → revAltSum (bump l) < 0)
  | [], _, _ => by simp [revAltSum]
  | [a], _, he => by simp at he
  | a :: b :: t, hd, he => by
    simp only [List.pairwise_cons] at hd
    have hab := hd.1 b (by simp)
    have ht : Even t.length := by
      obtain ⟨r, hr⟩ := he
      simp only [List.length_cons] at hr
      exact ⟨r-1, by omega⟩
    have ih := (bounds t hd.2.2 ht).1
    simp only [bump, ras_cons2, ht.neg_one_pow, one_mul, Nat.cast_add, Nat.cast_one]
    constructor <;> intros <;> omega

lemma bump_desc : ∀ l : List ℕ, l.Pairwise (· ≥ ·) → (bump l).Pairwise (· ≥ ·)
  | [], _ => by simp [bump]
  | a :: t, hd => by
    rw [bump, List.pairwise_cons] at *
    exact ⟨fun x hx => by have := hd.1 x hx; omega, hd.2⟩

lemma bump_pos : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → ∀ x ∈ bump l, 0 < x
  | [], _ => by simp [bump]
  | a :: t, hp => by simpa [bump] using (show ∀ x ∈ t, 0 < x from fun x hx => hp x (by simp [hx]))

lemma bump_sum : ∀ l : List ℕ, l ≠ [] → (bump l).sum = l.sum + 1
  | [], h => absurd rfl h
  | a :: t, _ => by simp [bump]; omega

lemma bump_inj : Function.Injective bump := by
  intro l m
  cases l <;> cases m <;> simp [bump]

variable (k : ℕ)
def Dom := {p : Nat.Partition (2 * k + 1) //
    Odd (p.parts.filter (fun x => x % 2 = 1)).card ∧ Odd (p.parts.filter (fun x => x % 2 = 0)).card}
def Cod := {p : Nat.Partition (2 * (k + 1)) // revAltSum (p.parts.sort (· ≥ ·)) < 0}

lemma card_even (p : Nat.Partition (2 * k + 1))
    (h : Odd (p.parts.filter (fun x => x % 2 = 1)).card ∧ Odd (p.parts.filter (fun x => x % 2 = 0)).card) :
    Even (Multiset.card p.parts) := by
  have e := congrArg Multiset.card (Multiset.filter_add_not (fun x => x % 2 = 1) p.parts)
  rw [Multiset.card_add] at e
  have hf : Multiset.filter (fun a => ¬ a % 2 = 1) p.parts = Multiset.filter (fun x => x % 2 = 0) p.parts :=
    Multiset.filter_congr (fun x _ => by omega)
  rw [hf] at e
  rw [← e]
  exact h.1.add_odd h.2

lemma sort_sum (p : Nat.Partition (2*k+1)) : (p.parts.sort (· ≥ ·)).sum = 2*k+1 := by
  simpa only [Multiset.sum_coe] using (congrArg Multiset.sum (Multiset.sort_eq p.parts (· ≥ ·))).trans p.parts_sum

lemma sort_ne (p : Nat.Partition (2*k+1)) : p.parts.sort (· ≥ ·) ≠ [] := by
  intro h
  simpa [h] using sort_sum k p

abbrev parts (x : Dom k) := bump (x.1.parts.sort (· ≥ ·))

lemma sorted (x : Dom k) : ((parts k x : Multiset ℕ).sort (· ≥ ·)) = parts k x := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (by simpa using bump_desc _ (Multiset.pairwise_sort x.1.parts (· ≥ ·)))

def F (x : Dom k) : Cod k :=
  ⟨⟨(parts k x : Multiset ℕ),
    fun {i} hi => bump_pos _ (fun y hy => x.1.parts_pos ((Multiset.mem_sort _).mp hy)) i hi,
    by rw [Multiset.sum_coe, parts, bump_sum _ (sort_ne k x.1), sort_sum]; ring⟩,
    by
      change revAltSum ((parts k x : Multiset ℕ).sort _) < 0
      rw [sorted]
      apply (bounds _ (Multiset.pairwise_sort _ _) ?_).2 (sort_ne k x.1)
      simpa using card_even k x.1 x.2⟩

lemma F_inj : Function.Injective (F k) := by
  intro x y h
  have e := congrArg (fun z : Cod k => z.1.parts.sort (· ≥ ·)) h
  change (parts k x : Multiset ℕ).sort _ = (parts k y : Multiset ℕ).sort _ at e
  rw [sorted, sorted] at e
  apply Subtype.ext
  apply Nat.Partition.ext
  simpa using congrArg (fun l : List ℕ => (l : Multiset ℕ)) (bump_inj e)

end OMA.P_a344743

theorem OMA.solution : type_of% @OMA.S_oeis_a344743.main := by
  intro k
  exact Nat.card_le_card_of_injective (OMA.P_a344743.F k) (OMA.P_a344743.F_inj k)
