import OMAStatements.S_oeis_a253241
import Mathlib.Tactic.LinearCombination

-- The mirrored-pair criterion follows the characterization described by Ando
-- in Carry Asymmetry, Palindrome Characterization, and Conditional Non-Convergence
-- in the Reverse-and-Add Process (2026). This proof uses two readings of each word.

namespace OMA.R_oeis_a253241_R2
open OMA.S_oeis_a253241

-- Evaluate normalized columns in reverse order as well as in their usual order.
-- The digits of bits are the outgoing carries, in reverse column order.
lemma carry_certificate (s t : List ℕ) (c : ℕ) (hc : c ≤ 1)
    (hlen : s.length = t.length) (hs : ∀ a ∈ s, a ≤ 22) (ht : ∀ a ∈ t, a < 12)
    (hval : Nat.ofDigits 12 s + c = Nat.ofDigits 12 t) :
    ∃ bits : List ℕ, bits.length = s.length ∧ (∀ a ∈ bits, a ≤ 1) ∧
      12 * Nat.ofDigits 12 s.reverse + 12 ^ s.length * c =
        12 * Nat.ofDigits 12 t.reverse + 143 * Nat.ofDigits 12 bits ∧
      (Nat.ofDigits 12 bits = 0 → ∀ a ∈ s, a < 12) := by
  induction s generalizing t c with
  | nil =>
    have : t = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst t
    simp at hval
    subst c
    exact ⟨[], rfl, by simp, by simp, by simp⟩
  | cons a s ih =>
    cases t with
    | nil => simp at hlen
    | cons b t =>
      have hab := hs a (by simp)
      have hbb := ht b (by simp)
      have hl : s.length = t.length := by simpa using hlen
      let q := (a + c) / 12
      have hq : q ≤ 1 := by dsimp [q]; omega
      have hd : a + c = b + 12 * q := by
        simp only [Nat.ofDigits_cons] at hval
        dsimp [q]
        omega
      have he : Nat.ofDigits 12 s + q = Nat.ofDigits 12 t := by
        simp only [Nat.ofDigits_cons] at hval
        omega
      obtain ⟨v, hvLen, hv, hvEq, hvZero⟩ := ih t q hq hl
        (fun z hz => hs z (by simp [hz])) (fun z hz => ht z (by simp [hz])) he
      refine ⟨v ++ [q], by simp [hvLen], ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with h | h
        · exact hv z h
        · simpa only [List.mem_singleton.mp h] using hq
      · rw [Nat.ofDigits_reverse_cons, Nat.ofDigits_reverse_cons, List.length_cons,
            pow_succ, Nat.ofDigits_append, Nat.ofDigits_singleton, hvLen, ← hl]
        linear_combination hvEq + (12 * 12 ^ s.length) * hd
      · rw [Nat.ofDigits_append, Nat.ofDigits_singleton, hvLen]
        intro hz z hmem
        have hv0 : Nat.ofDigits 12 v = 0 := by omega
        have hq0 : q = 0 := by
          have hprod : 12 ^ s.length * q = 0 := by omega
          exact (Nat.mul_eq_zero.mp hprod).resolve_left (by positivity)
        rcases List.mem_cons.mp hmem with rfl | h
        · omega
        · exact hvZero hv0 z h


lemma raw_bound (l : List ℕ) (h : ∀ a ∈ l, a ≤ 22) :
    Nat.ofDigits 12 l + 2 ≤ 2 * 12 ^ l.length := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun z hz => h z (by simp [hz]))
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

-- Two bounded coefficient strings are determined by their values in both orders.
lemma two_readings (s t : List ℕ) (hl : s.length = t.length)
    (hs : ∀ z ∈ s, z ≤ 22) (ht : ∀ z ∈ t, z ≤ 22)
    (hf : Nat.ofDigits 12 s = Nat.ofDigits 12 t)
    (hr : Nat.ofDigits 12 s.reverse = Nat.ofDigits 12 t.reverse) : s = t := by
  induction s generalizing t with
  | nil => symm; exact List.length_eq_zero_iff.mp (by simpa using hl.symm)
  | cons a s ih =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      have hl' : s.length = t.length := by simpa using hl
      have hs' : ∀ z ∈ s, z ≤ 22 := fun z hz => hs z (by simp [hz])
      have ht' : ∀ z ∈ t, z ≤ 22 := fun z hz => ht z (by simp [hz])
      have bs := raw_bound s.reverse (by simpa using hs')
      have bt := raw_bound t.reverse (by simpa using ht')
      simp only [List.length_reverse, ← hl'] at bs bt
      simp only [Nat.ofDigits_cons] at hf
      rw [Nat.ofDigits_reverse_cons, Nat.ofDigits_reverse_cons, ← hl'] at hr
      have sep (x y : ℕ) (hxy : x + 2 ≤ y) :
          12 ^ s.length * x + 2 * 12 ^ s.length ≤ 12 ^ s.length * y := by
        simpa [Nat.mul_add, Nat.mul_comm 2] using Nat.mul_le_mul_left (12 ^ s.length) hxy
      have hab : a = b := by
        rcases lt_trichotomy a b with h | e | h
        · have big := sep a b (by omega)
          omega
        · exact e
        · have big := sep b a (by omega)
          omega
      subst b
      have eqTail := ih t hl' hs' ht' (by omega) (by omega)
      rw [eqTail]

lemma zip_bound (l r : List ℕ) {k : ℕ} (hl : ∀ z ∈ l, z ≤ k) (hr : ∀ z ∈ r, z ≤ k) :
    ∀ z ∈ l.zipWith (· + ·) r, z ≤ k + k := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  rw [List.getElem_zipWith]
  exact Nat.add_le_add (hl _ (List.getElem_mem ..)) (hr _ (List.getElem_mem ..))

-- Multiplication by 13 adds adjacent digits. For a word of zeros and ones
-- it produces valid digits in either reading direction, with no carries.
lemma binary_product (w t : List ℕ) (hw : ∀ z ∈ w, z ≤ 1)
    (ht : ∀ z ∈ t, z < 12) (hl : w.length + 1 = t.length)
    (he : 13 * Nat.ofDigits 12 w = Nat.ofDigits 12 t) :
    13 * Nat.ofDigits 12 w.reverse = Nat.ofDigits 12 t.reverse := by
  let p := 0 :: w
  let q := w ++ [0]
  let z := p.zipWith (· + ·) q
  have hp : ∀ a ∈ p, a ≤ 1 := by simpa [p] using hw
  have hq : ∀ a ∈ q, a ≤ 1 := by
    simpa [q, or_imp, forall_and] using hw
  have hpq : p.length = q.length := by simp [p, q]
  have hz : ∀ a ∈ z, a < 12 := by
    intro a ha
    have := zip_bound p q hp hq a ha
    omega
  have hzt : z = t := by
    apply Nat.ofDigits_inj_of_len_eq (b := 12) (by decide) (by simpa [z, p, q] using hl) hz ht
    change Nat.ofDigits 12 (p.zipWith (· + ·) q) = _
    rw [← Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq hpq, ← he]
    simp [p, q, Nat.ofDigits_cons]
    omega
  rw [← hzt]
  change _ = Nat.ofDigits 12 (p.zipWith (· + ·) q).reverse
  rw [List.reverse_zipWith hpq, ← Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (by simpa using hpq)]
  simp [p, q, Nat.ofDigits_cons]
  omega

-- Necessary conditions for a palindrome after one step, expressed wholly
-- in terms of the input's mirrored digit sums.
lemma palindrome_cases (n : ℕ) (hn : 0 < n) (hpal : step n = reverseDigits (step n)) :
    let d := Nat.digits 12 n
    let s := d.zipWith (· + ·) d.reverse
    (∀ a ∈ s, a < 12) ∨ (∀ a ∈ s, a = 0 ∨ a = 13) := by
  let d := Nat.digits 12 n
  let s := d.zipWith (· + ·) d.reverse
  let t := Nat.digits 12 (step n)
  change (∀ a ∈ s, a < 12) ∨ (∀ a ∈ s, a = 0 ∨ a = 13)
  have hd : ∀ a ∈ d, a ≤ 11 := fun a ha => Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 12) ha)
  have hs : ∀ a ∈ s, a ≤ 22 := zip_bound d d.reverse hd (by simpa using hd)
  have ht : ∀ a ∈ t, a < 12 := fun _ h => Nat.digits_lt_base (by decide) h
  have hlen : s.length = d.length := by simp [s]
  have hsym : s.reverse = s := by
    change (d.zipWith (· + ·) d.reverse).reverse = _
    rw [List.reverse_zipWith (by simp), List.reverse_reverse]
    exact List.zipWith_comm_of_comm Nat.add_comm
  have hraw : Nat.ofDigits 12 s = step n := by
    change Nat.ofDigits 12 (d.zipWith (· + ·) d.reverse) = n + reverseDigits n
    rw [← Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (by simp)]
    simp [d, reverseDigits, Nat.ofDigits_digits]
  have htval : Nat.ofDigits 12 t = step n := Nat.ofDigits_digits ..
  have htr : Nat.ofDigits 12 t.reverse = step n := hpal.symm
  have lower : d.length ≤ t.length := Nat.le_length_digits_le 12 _ _ (Nat.le_add_right ..)
  have upper : t.length ≤ d.length + 1 := by
    have nlt : n < 12 ^ d.length := Nat.lt_base_pow_length_digits (by decide)
    have rlt : reverseDigits n < 12 ^ d.length := by
      simpa [reverseDigits, d] using Nat.ofDigits_lt_base_pow_length (b := 12) (l := d.reverse)
        (by decide) (fun a ha => Nat.digits_lt_base (by decide) (List.mem_reverse.mp ha))
    have hy : step n ≠ 0 := by unfold step; omega
    have cut := Nat.base_pow_length_digits_le 12 (step n) (by decide) hy
    change 12 ^ t.length ≤ 12 * (n + reverseDigits n) at cut
    by_contra! hh
    have pw := Nat.pow_le_pow_right (by decide : 0 < 12) (show d.length + 2 ≤ t.length by omega)
    rw [pow_succ, pow_succ] at pw
    omega
  by_cases heq : d.length = t.length
  · left
    obtain ⟨v, _, _, cert, clean⟩ := carry_certificate s t 0 (by decide) (hlen.trans heq) hs ht
      (by rw [hraw, htval, Nat.add_zero])
    rw [hsym, hraw, htr, Nat.mul_zero, Nat.add_zero] at cert
    exact clean (by omega)
  · right
    have hg : s.length + 1 = t.length := by omega
    let e := s ++ [0]
    have he : ∀ a ∈ e, a ≤ 22 := by simpa [e, or_imp, forall_and] using hs
    obtain ⟨v, hvlen, hv, cert, _⟩ := carry_certificate e t 0 (by decide) (by simpa [e] using hg) he ht
      (by simp [e, hraw, htval])
    have her : Nat.ofDigits 12 e.reverse = 12 * step n := by simp [e, hsym, hraw, Nat.ofDigits_cons]
    rw [her, htr, Nat.mul_zero, Nat.add_zero] at cert
    cases v with
    | nil => simp [e] at hvlen
    | cons c w =>
      have hc := hv c (by simp)
      have hw : ∀ a ∈ w, a ≤ 1 := fun a ha => hv a (by simp [ha])
      rw [Nat.ofDigits_cons] at cert
      have hc0 : c = 0 := by omega
      subst c
      have hprod : 13 * Nat.ofDigits 12 w = step n := by omega
      have hwlen : w.length = s.length := by simpa [e] using hvlen
      have hprodR := binary_product w t hw ht (by omega) (hprod.trans htval.symm)
      let u := w.map (13 * ·)
      have hu : ∀ a ∈ u, a ≤ 22 := by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        have := hw b hb
        omega
      have hs_eq : s = u := two_readings s u (by simp [u, hwlen]) hs hu
        (by change _ = Nat.ofDigits 12 (w.map (13 * ·)); rw [← Nat.mul_ofDigits, hprod, hraw])
        (by simp only [u, ← List.map_reverse, ← Nat.mul_ofDigits, hsym, hraw, hprodR, htr])
      rw [hs_eq]
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have := hw b hb
      omega

-- One mirrored column generates a carry, regardless of its incoming carry.
def H1 : Prop := ∀ k : ℕ,
  let d := Nat.digits 12 (step^[k] 237)
  ∃ a ∈ d.zipWith (· + ·) d.reverse, 12 ≤ a

-- A mirrored column rules out the exceptional overflow pattern.
def H2 : Prop := ∀ k : ℕ,
  let d := Nat.digits 12 (step^[k] 237)
  ∃ a ∈ d.zipWith (· + ·) d.reverse, a ≠ 0 ∧ a ≠ 13

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253241.main := by
  intro h₁ h₂ k
  have pos : ∀ j : ℕ, 0 < step^[j] 237 := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [Function.iterate_succ_apply']; exact Nat.add_pos_left ih _
  cases k with
  | zero => decide
  | succ k =>
    rw [Function.iterate_succ_apply']
    intro hpal
    rcases palindrome_cases _ (pos k) hpal with small | special
    · obtain ⟨a, ha, bad⟩ := h₁ k
      exact (Nat.not_lt.mpr bad) (small a ha)
    · obtain ⟨a, ha, h0, h13⟩ := h₂ k
      exact (special a ha).elim h0 h13

end OMA.R_oeis_a253241_R2
