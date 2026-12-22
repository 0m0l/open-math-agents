import OMAStatements.S_arxiv_1911_09172
import Mathlib
theorem hq2aux_1911_cas {R : Type*} [CommRing R] (k : ℕ) :
    ((Nat.fib (k + 1) : ℕ) : R) ^ 2 - (Nat.fib (k + 1) : R) * (Nat.fib k : R) - (Nat.fib k : R) ^ 2
      = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 by ring, Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination (-1 : R) * ih

theorem hq2aux_1911_it {n : ℕ} (m : ZMod n) (k : ℕ) :
    (@OMA.S_arxiv_1911_09172.rotationMap n)^[k] (0, m) =
      ((-1) ^ (k + 1) * (Nat.fib k : ZMod n) * m, (-1) ^ k * (Nat.fib (k + 1) : ZMod n) * m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [OMA.S_arxiv_1911_09172.rotationMap, Prod.mk.injEq]
    rw [show k + 1 + 1 = k + 2 by ring, Nat.fib_add_two]
    push_cast
    constructor <;> ring

theorem hq2aux_1911_fib {n : ℕ} (k : ℕ) :
    (∀ j : ℕ, (Nat.fib (j + k) : ZMod n) = (Nat.fib j : ZMod n)) ↔
      ((Nat.fib k : ZMod n) = 0 ∧ (Nat.fib (k + 1) : ZMod n) = 1) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, ?_⟩
    have := h 1
    rw [show 1 + k = k + 1 by ring] at this
    simpa using this
  · rintro ⟨h0, h1⟩ j
    cases j with
    | zero => simpa using h0
    | succ j =>
      rw [show j + 1 + k = k + j + 1 by ring, Nat.fib_add]
      push_cast
      rw [h0, h1]
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_09172.main := by
  intro m n hn
  haveI : NeZero n := ⟨hn.ne'⟩
  constructor
  · let e : Equiv.Perm (ZMod n × ZMod n) :=
      { toFun := OMA.S_arxiv_1911_09172.rotationMap
        invFun := fun p => (p.1 + p.2, p.1)
        left_inv := fun p => by simp [OMA.S_arxiv_1911_09172.rotationMap]
        right_inv := fun p => by simp [OMA.S_arxiv_1911_09172.rotationMap] }
    refine ⟨orderOf e, orderOf_pos e, ?_⟩
    have hf : (@OMA.S_arxiv_1911_09172.rotationMap n) = ⇑e := rfl
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [hf, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
    rfl
  · intro hmn k
    rw [hq2aux_1911_fib]
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [hq2aux_1911_it, Prod.mk.injEq]
    have hu : IsUnit (m : ZMod n) := (ZMod.unitOfCoprime m hmn).isUnit
    have hs : ((-1 : ZMod n) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    have hcas := hq2aux_1911_cas (R := ZMod n) k
    constructor
    · rintro ⟨h1, h2⟩
      have hF0 : (Nat.fib k : ZMod n) = 0 := by
        have h1' : ((-1) ^ (k + 1) * (Nat.fib k : ZMod n)) * m = 0 * m := by rw [h1]; ring
        have := hu.mul_right_cancel h1'
        have hne : IsUnit ((-1 : ZMod n) ^ (k + 1)) := (isUnit_neg_one (α := ZMod n)).pow _
        exact (hne.mul_right_eq_zero).1 this
      have h2' : ((-1) ^ k * (Nat.fib (k + 1) : ZMod n)) * m = 1 * m := by rw [h2]; ring
      have h3 := hu.mul_right_cancel h2'
      rw [hF0] at hcas
      refine ⟨hF0, ?_⟩
      clear h1 h2 h2'
      generalize ((-1 : ZMod n) ^ k) = s at *
      generalize ((Nat.fib (k + 1) : ℕ) : ZMod n) = F at *
      have hF : F = s := by
        linear_combination s * h3 - F * hs
      have hs1 : s = 1 := by
        have : s ^ 2 = s := by
          linear_combination hcas - (F + s) * hF
        linear_combination hs - this
      rw [hF, hs1]
    · rintro ⟨h0, h1⟩
      rw [h0, h1] at hcas
      rw [h0, h1]
      have hs1 : ((-1 : ZMod n) ^ k) = 1 := by linear_combination -hcas
      constructor
      · ring
      · rw [hs1]; ring
