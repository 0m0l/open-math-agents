import OMAStatements.S_mo_291175
import Mathlib

namespace OMA.P_mo_291175
open OMA.S_mo_291175

theorem natChoose_eq : ∀ n k, natChoose n k = Nat.choose n k
  | _, 0 => by simp [natChoose]
  | 0, k+1 => by simp [natChoose]
  | n+1, k+1 => by
    simp [natChoose, natChoose_eq n k, natChoose_eq n (k+1), Nat.choose_succ_succ]

theorem isPrime_iff (p : ℕ) : IsPrimeNat p ↔ Nat.Prime p := by
  rw [Nat.prime_def]; rfl

theorem key (p : ℕ) (a b : ℤ) : a % (p : ℤ) = b % (p : ℤ) ↔ (a : ZMod p) = (b : ZMod p) :=
  (ZMod.intCast_eq_intCast_iff a b p).symm

theorem dkey (p : ℕ) (a : ℤ) : (p : ℤ) ∣ a ↔ (a : ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a p).symm

theorem part1a (p : ℕ) (hp : Nat.Prime p) :
      cyclotomicShiftCoeff p (p - 1) = 1 ∧
      (∀ j : Nat, j + 1 < p → p ∣ cyclotomicShiftCoeff p j) ∧
      cyclotomicShiftCoeff p 0 = p ∧
      ¬ (p * p ∣ cyclotomicShiftCoeff p 0) := by
  have h2 := hp.two_le
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [cyclotomicShiftCoeff, natChoose_eq, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  · intro j hj
    simp only [cyclotomicShiftCoeff, natChoose_eq]
    exact hp.dvd_choose_self (by omega) hj
  · simp [cyclotomicShiftCoeff, natChoose_eq]
  · simp only [cyclotomicShiftCoeff, natChoose_eq, zero_add, Nat.choose_one_right]
    intro h
    have := Nat.le_of_dvd (by omega) h
    nlinarith

theorem part1b (p l : ℕ) (hp : Nat.Prime p) (hl : Nat.Prime l) (hpl : p ≠ l) :
    ¬ (p ∣ l) ∧ ∃ u : Int, ((l : Int) * u) % (p : Int) = (1 : Int) % (p : Int) := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases (Nat.dvd_prime hl).mp h with h | h
    · exact hp.one_lt.ne' h
    · exact hpl h
  · have hc : Nat.Coprime l p := (Nat.coprime_primes hl hp).mpr (Ne.symm hpl)
    obtain ⟨y, hy⟩ := Int.mod_coprime hc
    exact ⟨y, hy⟩

theorem part2 (p n : ℕ) (h3 : 3 ≤ p ^ n) :
      ((-1 : Int) * (-1 : Int)) % ((p ^ n : Nat) : Int) = (1 : Int) % ((p ^ n : Nat) : Int) ∧
      (-1 : Int) % ((p ^ n : Nat) : Int) ≠ (1 : Int) % ((p ^ n : Nat) : Int) ∧
      ∀ M : Mat2,
        mat2Det (p ^ n) M = (-1 : Int) % ((p ^ n : Nat) : Int) →
        mat2Mod (p ^ n) M ≠ mat2Id (p ^ n) := by
  have hne : ¬ Int.ModEq ((p ^ n : Nat) : Int) (-1) 1 := by
    intro h
    have hd := Int.ModEq.dvd h
    have := Int.le_of_dvd (by norm_num) hd
    omega
  refine ⟨by norm_num, hne, ?_⟩
  intro M hdet hmod
  obtain ⟨a, b, c, d⟩ := M
  simp only [mat2Mod, mat2Id, Prod.mk.injEq] at hmod
  obtain ⟨ha, hb, hc, hd⟩ := hmod
  apply hne
  have ha' : Int.ModEq ((p ^ n : Nat) : Int) a 1 := ha
  have hb' : Int.ModEq ((p ^ n : Nat) : Int) b 0 := hb
  have hc' : Int.ModEq ((p ^ n : Nat) : Int) c 0 := hc
  have hd' : Int.ModEq ((p ^ n : Nat) : Int) d 1 := hd
  have h1 : Int.ModEq ((p ^ n : Nat) : Int) (a * d - b * c) (1 * 1 - 0 * 0) :=
    (ha'.mul hd').sub (hb'.mul hc')
  have h2 : Int.ModEq ((p ^ n : Nat) : Int) (a * d - b * c) (-1) := hdet
  norm_num at h1
  exact h2.symm.trans h1

theorem part3a (p : ℕ) (hp : Nat.Prime p) (h3 : 3 ≤ p) (u : ℤ)
    (hu : u % (p : Int) ≠ (1 : Int) % (p : Int)) :
      mat2Det p (ordInertiaMat p u) = u % (p : Int) ∧
      (∀ x y : Int,
        mat2Act p (ordInertiaMat p u) (x, y) = (x % (p : Int), y % (p : Int)) ↔
        (p : Int) ∣ x) ∧
      mat2Act p (ordInertiaMat p u) (0, 1) = ((0 : Int) % (p : Int), (1 : Int) % (p : Int)) ∧
      mat2Act p (ordInertiaMat p u) (1, 0) ≠ ((1 : Int) % (p : Int), (0 : Int) % (p : Int)) := by
  have := Fact.mk hp
  rw [Ne, key] at hu
  simp only [ZMod.intCast_mod, Int.cast_one] at hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mat2Det, ordInertiaMat, mat2Mod]
    rw [key]; push_cast [ZMod.intCast_mod]; ring
  · intro x y
    simp only [mat2Act, ordInertiaMat, mat2Mod, Prod.mk.injEq]
    rw [key, key, dkey]; push_cast [ZMod.intCast_mod]
    simp only [zero_mul, add_zero, one_mul, zero_add, and_true]
    constructor
    · intro h
      have : ((u : ZMod p) - 1) * x = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd (sub_eq_zero.mp h') hu
      · exact h'
    · intro h; rw [h]; ring
  · simp only [mat2Act, ordInertiaMat, mat2Mod, Prod.mk.injEq]
    rw [key, key]; push_cast [ZMod.intCast_mod]; simp
  · simp only [mat2Act, ordInertiaMat, mat2Mod]
    intro h
    rw [Prod.mk.injEq] at h
    have h := h.1
    rw [key] at h; push_cast [ZMod.intCast_mod] at h
    exact absurd (by simpa using h) hu

theorem part3b (p : ℕ) (hp : Nat.Prime p) (a b : ℤ)
    (hab : ∀ t : Int, ¬ ((p : Int) ∣ t * t - a * t + b)) :
      mat2Det p (ssInertiaMat p a b) = b % (p : Int) ∧
      ∀ x y : Int,
        mat2Act p (ssInertiaMat p a b) (x, y) = (x % (p : Int), y % (p : Int)) ↔
        ((p : Int) ∣ x ∧ (p : Int) ∣ y) := by
  have := Fact.mk hp
  have h1 := hab 1
  rw [dkey] at h1; push_cast at h1
  refine ⟨?_, ?_⟩
  · simp only [mat2Det, ssInertiaMat, mat2Mod]
    rw [key]; push_cast [ZMod.intCast_mod]; ring
  · intro x y
    simp only [mat2Act, ssInertiaMat, mat2Mod, Prod.mk.injEq]
    rw [key, key, dkey, dkey]; push_cast [ZMod.intCast_mod]
    constructor
    · rintro ⟨e1, e2⟩
      have hy : (y : ZMod p) * (1 - a * 1 + b) = 0 := by linear_combination -e2 - e1
      rcases mul_eq_zero.mp hy with h | h
      · refine ⟨?_, h⟩
        rw [h] at e1; linear_combination -e1
      · exact absurd h h1
    · rintro ⟨hx, hy⟩; rw [hx, hy]; simp

theorem part4 (p : ℕ) (hp : Nat.Prime p) (a : ℤ) :
      (∀ x : Int, frobPoly p a x % (p : Int) = (x * (x - a)) % (p : Int)) ∧
      (¬ ((p : Int) ∣ a) →
        (p : Int) ∣ frobPoly p a 0 ∧ (p : Int) ∣ frobPoly p a a ∧
        a % (p : Int) ≠ (0 : Int) % (p : Int) ∧
        ∀ x : Int, (p : Int) ∣ frobPoly p a x →
          (p : Int) ∣ x ∨ (p : Int) ∣ (x - a)) ∧
      ((p : Int) ∣ a →
        ∀ x : Int, (p : Int) ∣ frobPoly p a x ↔ (p : Int) ∣ x) := by
  have := Fact.mk hp
  refine ⟨?_, ?_, ?_⟩
  · intro x; rw [key]; simp only [frobPoly]; push_cast; simp; ring
  · intro ha
    rw [dkey] at ha
    refine ⟨⟨1, by simp [frobPoly]⟩, ⟨1, by simp [frobPoly]⟩, ?_, ?_⟩
    · rw [Ne, key]; simpa using ha
    · intro x hx
      rw [dkey] at hx; rw [dkey, dkey]
      simp only [frobPoly] at hx; push_cast at hx; simp at hx
      have : (x : ZMod p) * (x - a) = 0 := by linear_combination hx
      push_cast
      exact mul_eq_zero.mp this
  · intro ha x
    rw [dkey] at ha; rw [dkey, dkey]
    simp only [frobPoly]; push_cast; simp [ha]

theorem zmod_aux (q : ℕ) (c : ℤ) (h : ∀ s : ZMod q, s * s + (c : ZMod q) ≠ 0) :
    ∀ t : Int, ¬ ((q : Int) ∣ t * t - 0 * t + c) := by
  intro t ht
  rw [dkey] at ht; push_cast at ht
  exact h t (by simpa using ht)

end OMA.P_mo_291175

open OMA.P_mo_291175 in
/-- Elementary modular arithmetic: Nat.choose / prime divisibility, ZMod p computations, and kernel decides for the concrete curves. -/
theorem OMA.solution : type_of% @OMA.S_mo_291175.main := by
  refine ⟨fun p hp => part1a p ((isPrime_iff p).mp hp),
    fun p l hp hl hpl => part1b p l ((isPrime_iff p).mp hp) ((isPrime_iff l).mp hl) hpl,
    fun p n _ _ h3 => part2 p n h3,
    fun p hp h3 u hu => part3a p ((isPrime_iff p).mp hp) h3 u hu,
    fun p hp a b hab => part3b p ((isPrime_iff p).mp hp) a b hab,
    ⟨?_, ?_, ?_⟩,
    fun p hp a => part4 p ((isPrime_iff p).mp hp) a, ?_⟩
  · exact_mod_cast zmod_aux 3 1 (by decide)
  · exact_mod_cast zmod_aux 5 2 (by decide)
  · exact_mod_cast zmod_aux 7 1 (by decide)
  · decide +kernel
