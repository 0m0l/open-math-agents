import OMAReductions.R_oeis_a120123_R1_H2_R1
import Mathlib

/-! Finite digit-multiset verification through length six. -/

namespace OMA120123Short

open OMA.S_oeis_a120123

private def decimalDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | r + 1, m =>
      if m = 0 then []
      else m % 10 :: decimalDigits r (m / 10)

private theorem decimalDigits_eq :
    ∀ r m : ℕ, m < 10 ^ r →
      decimalDigits r m = Nat.digits 10 m := by
  intro r
  induction r with
  | zero =>
      intro m hm
      have hz : m = 0 := by
        simp only [pow_zero] at hm
        omega
      subst m
      simp [decimalDigits]
  | succ r ih =>
      intro m hm
      by_cases hz : m = 0
      · subst m
        simp [decimalDigits]
      · have hp : 0 < m := by omega
        have hq : m / 10 < 10 ^ r := by
          rw [pow_succ] at hm
          omega
        rw [decimalDigits, if_neg hz,
          Nat.digits_of_two_le_of_pos
            (by decide : 2 ≤ 10) hp,
          ih _ hq]

private def leafCheck (p s : ℕ) : Bool :=
  let m := p * s.totient
  if m ≤ 139968 ∨ 1000000 ≤ m then true
  else
    let ds := decimalDigits 6 m
    decide (ds.prod ≠ p ∨ ds.sum ≠ s)

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, p, s => leafCheck p s
  | r + 1, d, p, s =>
      (List.range d).all fun i =>
        scan r (i + 1) (p * (i + 1)) (s + (i + 1))

private theorem scan_sound :
    ∀ (l : List ℕ) (d p s : ℕ),
      l.Pairwise (fun a b => b ≤ a) →
      (∀ a ∈ l, 1 ≤ a ∧ a ≤ d) →
      scan l.length d p s = true →
      leafCheck (p * l.prod) (s + l.sum) = true := by
  intro l
  induction l with
  | nil =>
      intro d p s hs hb hc
      simpa [scan] using hc
  | cons a l ih =>
      intro d p s hs hb hc
      have ha := hb a List.mem_cons_self
      have hs' := List.pairwise_cons.mp hs
      have ht : ∀ b ∈ l, 1 ≤ b ∧ b ≤ a := by
        intro b hbl
        exact ⟨(hb b (List.mem_cons_of_mem a hbl)).1,
          hs'.1 b hbl⟩
      have hc' :
          (List.range d).all
            (fun i =>
              scan l.length (i + 1)
                (p * (i + 1)) (s + (i + 1))) = true := by
        simpa only [List.length_cons, scan] using hc
      have hi : a - 1 ∈ List.range d :=
        List.mem_range.mpr (by omega)
      have hn := List.all_eq_true.mp hc' (a - 1) hi
      have he : a - 1 + 1 = a := by omega
      rw [he] at hn
      have hr :=
        ih a (p * a) (s + a) hs'.2 ht hn
      simpa only [List.prod_cons, List.sum_cons,
        Nat.mul_assoc, Nat.add_assoc] using hr

private theorem sorted_perm (l : List ℕ) :
    ∃ z : List ℕ,
      z.Perm l ∧ z.Pairwise (fun a b => b ≤ a) := by
  let z := l.mergeSort (fun a b => decide (b ≤ a))
  refine ⟨z, List.mergeSort_perm _ _, ?_⟩
  have hs :
      z.Pairwise (fun a b => decide (b ≤ a) = true) := by
    dsimp only [z]
    apply List.pairwise_mergeSort
    · intro a b c hab hbc
      exact decide_eq_true
        (le_trans (of_decide_eq_true hbc)
          (of_decide_eq_true hab))
    · intro a b
      by_cases h : b ≤ a
      · simp [h]
      · have h' : a ≤ b := by omega
        simp [h, h']
  exact hs.imp (fun h => of_decide_eq_true h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checked (r : ℕ) (hr : r ≤ 6) :
    scan r 9 1 0 = true := by
  interval_cases r <;> decide +kernel

theorem short_bound
    (m : ℕ)
    (hm : 0 < m)
    (hf : IsDigitProductTotientSumFixedPoint m)
    (hl : (Nat.digits 10 m).length ≤ 6)
    (hz : 0 ∉ Nat.digits 10 m) :
    m ≤ 139968 := by
  by_contra hlarge
  let l := Nat.digits 10 m
  have he : m = l.prod * l.sum.totient := hf
  have hb : ∀ a ∈ l, 1 ≤ a ∧ a ≤ 9 := by
    intro a ha
    have hu := Nat.digits_lt_base
      (by decide : 1 < 10) ha
    have hn : a ≠ 0 := by
      intro h
      subst a
      exact hz ha
    omega
  obtain ⟨z, hp, hs⟩ := sorted_perm l
  have hzb : ∀ a ∈ z, 1 ≤ a ∧ a ≤ 9 := by
    intro a ha
    exact hb a (hp.mem_iff.mp ha)
  have hzl : z.length ≤ 6 := by
    rw [hp.length_eq]
    exact hl
  have hc := scan_sound z 9 1 0 hs hzb
    (checked z.length hzl)
  have hc' : leafCheck l.prod l.sum = true := by
    simpa only [one_mul, zero_add,
      hp.prod_eq, hp.sum_eq] using hc
  have hpow : 10 ^ l.length ≤ 10 ^ (6 : ℕ) :=
    Nat.pow_le_pow_right (by decide) hl
  have hnum : m < 10 ^ l.length :=
    Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have hup : m < 1000000 := by
    have h := lt_of_lt_of_le hnum hpow
    norm_num at h
    exact h
  have hd : decimalDigits 6 m = l :=
    decimalDigits_eq 6 m (by
      norm_num
      exact hup)
  unfold leafCheck at hc'
  dsimp only at hc'
  rw [← he] at hc'
  have hh : ¬ (m ≤ 139968 ∨ 1000000 ≤ m) := by
    omega
  rw [if_neg hh, hd] at hc'
  have hbad := of_decide_eq_true hc'
  exact hbad.elim (fun h => h rfl) (fun h => h rfl)

end OMA120123Short

theorem OMA.solution :
    OMA.R_oeis_a120123_R1_H2_R1.H1 := by
  intro m hm hf hl hz
  exact OMA120123Short.short_bound m hm hf hl hz
