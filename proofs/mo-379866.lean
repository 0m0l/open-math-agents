import OMAStatements.S_mo_379866
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open OMA.S_mo_379866

private def s (a : ℤ) : Equiv.Perm Lattice where
  toFun p := (a * p.2 - p.1, p.2)
  invFun p := (a * p.2 - p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

private def t (b : ℤ) : Equiv.Perm Lattice where
  toFun p := (p.1, b * p.1 - p.2)
  invFun p := (p.1, b * p.1 - p.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem compareWords {V : Type} (u v : Equiv.Perm V)
    (hu : u⁻¹ = u) (hv : v⁻¹ = v) (n : ℕ) :
    word u v n * (word v u n)⁻¹ = (u * v)^n := by
  induction n generalizing u v with
  | zero => simp [word]
  | succ n ih =>
    rw [word, word, mul_inv_rev, hv, mul_assoc, ← mul_assoc (word v u n),
      ih v u hv hu, ← mul_assoc, ← mul_pow_mul, mul_assoc, pow_succ]

private theorem orderFour (d : ℕ) (h : d ∣ 4) (h₂ : ¬d ∣ 2) : d = 4 := by
  have := Nat.le_of_dvd (by decide : 0 < 4) h
  interval_cases d <;> norm_num at *

private theorem orderSix (d : ℕ) (h : d ∣ 6) (h₂ : ¬d ∣ 2) (h₃ : ¬d ∣ 3) : d = 6 := by
  have := Nat.le_of_dvd (by decide : 0 < 6) h
  interval_cases d <;> norm_num at *

private theorem cartanOrder (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a = 0 ↔ b = 0) :
    orderOf (s a * t b) = lengthOf (a*b) := by
  let C := s a * t b
  change orderOf C = _
  have ch (p : Lattice) : C (C p) =
      ((a*b-2)*(C p).1 - p.1, (a*b-2)*(C p).2 - p.2) := by
    change (a * (b * (a * (b*p.1-p.2) - p.1) - (b*p.1-p.2)) - (a*(b*p.1-p.2) - p.1),
      b * (a * (b*p.1-p.2) - p.1) - (b*p.1-p.2)) =
      ((a*b-2)*(a*(b*p.1-p.2)-p.1) - p.1, (a*b-2)*(b*p.1-p.2)-p.2)
    apply Prod.ext <;> dsimp <;> ring
  have first : (C (1,0)).1 = a*b-1 := by
    change a*(b*1-0)-1 = _
    ring
  have nontriv : C ≠ 1 := by
    intro he
    have e := congrArg (fun f : Equiv.Perm Lattice => (f (0,1)).2) he
    change b*0-1 = (1 : ℤ) at e
    norm_num at e
  have square (hd : a*b = 2 ∨ a*b = 3) : ¬orderOf C ∣ 2 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    intro he
    have e := congrArg (fun f : Equiv.Perm Lattice => (f (0,1)).2) he
    have last : (C (0,1)).2 = -1 := by change b*0-1 = (-1 : ℤ); ring
    simp only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, ch, last] at e
    rcases hd with hd | hd <;> norm_num [hd] at e
  have pos := mul_nonneg ha hb
  rcases (show a*b = 0 ∨ a*b = 1 ∨ a*b = 2 ∨ a*b = 3 ∨ 4 ≤ a*b by omega)
    with hd | hd | hd | hd | hd
  · have za : a = 0 := (mul_eq_zero.mp hd).elim id h.mpr
    have zb := h.mp za
    rw [hd]
    change orderOf C = 2
    refine orderOf_eq_prime ?_ nontriv
    apply Equiv.ext
    intro p
    simp [pow_two, C, s, t, za, zb]
  · rw [hd]
    change orderOf C = 3
    refine orderOf_eq_prime ?_ nontriv
    apply Equiv.ext
    intro p
    rw [show 3 = 1 + 2 from rfl, pow_add, pow_one, pow_two]
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    rw [ch (C p), ch p, hd]
    apply Prod.ext <;> dsimp <;> ring
  · rw [hd]
    change orderOf C = 4
    refine orderFour _ ?_ (square (.inl hd))
    rw [orderOf_dvd_iff_pow_eq_one, show 4 = 2 + 2 from rfl, pow_add, pow_two]
    apply Equiv.ext
    intro p
    have neg (q : Lattice) : C (C q) = -q := by
      rw [ch]
      apply Prod.ext <;> simp [hd]
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, neg, neg_neg]
  · rw [hd]
    change orderOf C = 6
    have neg (q : Lattice) : (C^3) q = -q := by
      rw [show 3 = 1 + 2 from rfl, pow_add, pow_one, pow_two]
      simp only [Equiv.Perm.mul_apply]
      rw [ch (C q), ch q, hd]
      apply Prod.ext <;> dsimp <;> ring
    refine orderSix _ ?_ (square (.inr hd)) ?_
    · rw [orderOf_dvd_iff_pow_eq_one, show 6 = 3 + 3 from rfl, pow_add]
      apply Equiv.ext
      intro p
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, neg, neg_neg]
    · rw [orderOf_dvd_iff_pow_eq_one]
      intro he
      have e := neg (1,0)
      rw [he, Equiv.Perm.one_apply] at e
      norm_num at e
  · have hn : lengthOf (a*b) = 0 := by
      unfold lengthOf
      split_ifs <;> omega
    rw [hn, orderOf_eq_zero_iff']
    let f := fun n : ℕ => ((C^n) (1,0)).1
    have start : f 0 = 1 := by simp [f]
    have recu (n : ℕ) : f (n+2) = (a*b-2)*f (n+1) - f n := by
      simp only [f, pow_succ', Equiv.Perm.mul_apply, ch]
    have growth (n : ℕ) : 1 ≤ f n ∧ f n < f (n+1) := by
      induction n with
      | zero =>
        have h1 : f 1 = a*b-1 := by simpa [f] using first
        change 1 ≤ f 0 ∧ f 0 < f 1
        omega
      | succ n ih =>
        constructor
        · omega
        · rw [recu n]
          nlinarith [mul_nonneg (show 0 ≤ a*b-4 by omega) (show 0 ≤ f (n+1) by omega)]
    rintro (_ | n) hn he
    · omega
    · have hgt := growth n
      have heq : f (n+1) = 1 := by simp [f, he]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_379866.main := by
  intro a b ha hb h V K hK S T hs ht m
  have lift (U W : Equiv.Perm V) (u w : Equiv.Perm Lattice)
      (hu : ∀ p, U (K p) = K (u p)) (hw : ∀ p, W (K p) = K (w p)) (n : ℕ) (p : Lattice) :
      word U W n (K p) = K (word u w n p) := by
    induction n generalizing U W u w with
    | zero => rfl
    | succ n ih =>
      rw [word, word, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih W U w u hw hu, hu]
  simp only [lift S T (s a) (t b) hs ht, lift T S (t b) (s a) ht hs, hK.eq_iff]
  rw [← cartanOrder a b ha hb h, orderOf_dvd_iff_pow_eq_one,
    ← compareWords (s a) (t b) rfl rfl, mul_inv_eq_one]
  exact ⟨fun he => Equiv.ext he, fun he p => by rw [he]⟩
