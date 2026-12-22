import OMAStatements.S_oeis_a131012
import Mathlib

namespace OMA.A131012
open OMA.S_oeis_a131012

lemma upper (b : ℕ) (hb : 10 ≤ b) : ∀ l : List ℕ, l ≠ [] → (∀ x ∈ l, x < 10) →
    Nat.ofDigits b l < 10 * b ^ (l.length - 1) := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _ hd
    have ha : a < 10 := hd a (by simp)
    by_cases ht : t = []
    · subst ht; simp [Nat.ofDigits]; omega
    · have := ih ht (fun x hx => hd x (by simp [hx]))
      have hl : (a :: t).length - 1 = (t.length - 1) + 1 := by
        have : 0 < t.length := List.length_pos_iff.mpr ht
        simp; omega
      rw [hl, Nat.ofDigits_cons, pow_succ]
      nlinarith

lemma lower (b : ℕ) : ∀ (l : List ℕ) (h : l ≠ []), l.getLast h ≠ 0 →
    b ^ (l.length - 1) ≤ Nat.ofDigits b l := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _ hl
    by_cases ht : t = []
    · subst ht; simp [Nat.ofDigits] at hl ⊢; omega
    · have h2 : t.getLast ht ≠ 0 := by
        rw [List.getLast_cons ht] at hl; exact hl
      have := ih ht h2
      have hl' : (a :: t).length - 1 = (t.length - 1) + 1 := by
        have : 0 < t.length := List.length_pos_iff.mpr ht
        simp; omega
      rw [hl', Nat.ofDigits_cons, pow_succ]
      nlinarith [Nat.zero_le a]

lemma pow11 : ∀ c, 50 ≤ c → 10 ^ (c + 2) ≤ 11 ^ c := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ c hc ih =>
    have e1 : 10^(c+1+2) = 10*10^(c+2) := by ring
    have e2 : 11^(c+1) = 11*11^c := by ring
    omega

lemma step (n a c : ℕ) (h1 : a < c) (h2 : 50 ≤ c) (h3 : 10 ≤ descendingLeft n)
    (h4 : descendingLeft n < 10 ^ a) (h5 : 10 ^ c ≤ descendingRight n) :
    ∃ a' c', a' < c' ∧ 50 ≤ c' ∧ 10 ≤ descendingLeft (n+1) ∧
      descendingLeft (n+1) < 10 ^ a' ∧ 10 ^ c' ≤ descendingRight (n+1) := by
  set L := descendingLeft n with hL
  set R := descendingRight n with hR
  have hm0 : n + 11 ≠ 0 := by omega
  set d := (Nat.digits 10 (n+11)).length with hd
  have hm1 : (n+11) < 10 ^ d := Nat.lt_base_pow_length_digits (by norm_num)
  have hm2 : 10 ^ d ≤ 10 * (n+11) := Nat.base_pow_length_digits_le 10 (n+11) (by norm_num) hm0
  have hd2 : 2 ≤ d := by
    by_contra hh
    have : d ≤ 1 := by omega
    have : 10 ^ d ≤ 10 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
    omega
  have hRne : R ≠ 0 := by
    have : 0 < 10 ^ c := by positivity
    omega
  set k := (Nat.digits 10 R).length with hk
  have hk1 : R < 10 ^ k := Nat.lt_base_pow_length_digits (by norm_num)
  have hck : c + 1 ≤ k := by
    by_contra hh
    have : k ≤ c := by omega
    have : 10 ^ k ≤ 10 ^ c := Nat.pow_le_pow_right (by norm_num) this
    omega
  have hdne : Nat.digits 10 (n+11) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
  have hdig : ∀ x ∈ Nat.digits 10 (n+11), x < 10 := fun x hx => Nat.digits_lt_base (by norm_num) hx
  have hLs : descendingLeft (n+1) = Nat.ofDigits L (Nat.digits 10 (n+11)) := rfl
  have hRs : descendingRight (n+1) = Nat.ofDigits (n+11) (Nat.digits 10 R) := rfl
  have hup := upper L h3 _ hdne hdig
  have hlow := lower L (Nat.digits 10 (n+11)) hdne (Nat.getLast_digit_ne_zero 10 hm0)
  have hRlow := lower (n+11) (Nat.digits 10 R) (Nat.digits_ne_nil_iff_ne_zero.mpr hRne) (Nat.getLast_digit_ne_zero 10 hRne)
  rw [← hd] at hup hlow
  rw [← hk] at hRlow
  have hb : 10 ^ (d - 1) ≤ n + 11 := by
    have : 10 ^ d = 10 * 10 ^ (d-1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have hLd : L ≤ L ^ (d-1) := by
    calc L = L ^ 1 := by simp
      _ ≤ L ^ (d-1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [hLs]
  rw [hRs]
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · have hd2' : d = 2 := by omega
    refine ⟨a+1, c+2, by omega, by omega, by omega, ?_, ?_⟩
    · have : L ^ (d-1) = L := by rw [hd2']; simp
      rw [this] at hup
      rw [pow_succ]; omega
    · have h11 : 11 ^ (k-1) ≤ (n+11) ^ (k-1) := Nat.pow_le_pow_left (by omega) _
      have : 11 ^ c ≤ 11 ^ (k-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := pow11 c h2
      omega
  · refine ⟨(d-1)*a+1, (d-1)*c, ?_, ?_, ?_, ?_, ?_⟩
    · have : (d-1)*(a+1) ≤ (d-1)*c := Nat.mul_le_mul_left _ h1
      have : 2 * (a+1) ≤ (d-1)*(a+1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · have : 2 * c ≤ (d-1)*c := Nat.mul_le_mul_right _ (by omega)
      omega
    · calc 10 ≤ L := h3
        _ ≤ L ^ (d-1) := hLd
        _ ≤ _ := hlow
    · have : L ^ (d-1) < (10^a) ^ (d-1) := Nat.pow_lt_pow_left h4 (by omega)
      rw [← pow_mul] at this
      calc _ < 10 * L ^ (d-1) := hup
        _ ≤ 10 * 10 ^ (a * (d-1)) := by omega
        _ = 10 ^ ((d-1)*a+1) := by rw [pow_succ', mul_comm a]
    · calc 10 ^ ((d-1)*c) ≤ 10 ^ ((d-1)*(k-1)) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
        _ = (10 ^ (d-1)) ^ (k-1) := by rw [pow_mul]
        _ ≤ (n+11) ^ (k-1) := Nat.pow_le_pow_left hb _
        _ ≤ _ := hRlow

lemma inv : ∀ m, ∃ a c, a < c ∧ 50 ≤ c ∧ 10 ≤ descendingLeft (20+m) ∧
    descendingLeft (20+m) < 10 ^ a ∧ 10 ^ c ≤ descendingRight (20+m) := by
  intro m
  induction m with
  | zero =>
    refine ⟨6, 80, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;> decide +kernel
  | succ m ih =>
    obtain ⟨a, c, h1, h2, h3, h4, h5⟩ := ih
    exact step (20+m) a c h1 h2 h3 h4 h5

end OMA.A131012

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131012.main) := by
  intro h
  obtain ⟨N, hN⟩ := h
  obtain ⟨a, c, h1, h2, h3, h4, h5⟩ := OMA.A131012.inv N
  have := hN (20 + N) (by omega)
  have h6 : 10 ^ a ≤ 10 ^ c := Nat.pow_le_pow_right (by norm_num) h1.le
  have : (OMA.S_oeis_a131012.descendingRight (20+N) : ℤ) ≤ OMA.S_oeis_a131012.descendingLeft (20+N) := by omega
  omega
