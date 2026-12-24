import OMAStatements.S_mo_356391
import Mathlib

-- Problem: mo-356391
-- Upstream: https://mathoverflow.net/questions/356391
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_356391

namespace OMA.Aux_mo_356391

lemma binEq (n k : ℕ) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih => cases k <;> simp [binom, ih, Nat.choose_succ_succ]

lemma nondiv {p n k : ℕ} (hp : IsPrime p) (hn : n < p) (hk : k ≤ n) :
    ¬ (p : ℤ) ∣ (binom n k : ℤ) := by
  rw [binEq, Int.natCast_dvd_natCast]
  intro h
  apply hn.not_ge
  apply (Nat.Prime.dvd_factorial (Nat.prime_def.mpr hp)).mp
  rw [← Nat.choose_mul_factorial_mul_factorial hk]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _

lemma sumEq (n : ℕ) (f : ℕ → ℤ) :
    natSumInt n f = ∑ i ∈ Finset.range n, f i := by
  induction n <;> simp_all [natSumInt, Finset.sum_range_succ]

def data : CMFrobData 2 where
  conj x := x + 2
  frob x := if x.val % 2 = 0 then x + 1 else x - 1
  conj_invol := by decide
  conj_ne := by decide
  frob_comm_conj := by decide

def first (x : Fin (2 * 2)) : Bool := decide (x.val < 2)
def second (x : Fin (2 * 2)) : Bool := decide (x.val = 0 ∨ x.val = 3)

lemma invariant {d : ℕ} {D : CMFrobData d} {Φ : Fin (2 * d) → Bool}
    (ht : IsCMType D Φ) (ho : IsOrdinary D Φ) (x) (k) :
    iterFrob D k x ≠ D.conj x := by
  have h : Φ (iterFrob D k x) = Φ x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterFrob, ho, ih]
  intro e
  rw [e, ht] at h
  cases hx : Φ x <;> simp [hx] at h

end OMA.Aux_mo_356391

open OMA.Aux_mo_356391

theorem OMA.solution : type_of% @OMA.S_mo_356391.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp _
    unfold hasseGaussian
    dsimp only
    constructor
    · intro h
      rw [sumEq, Finset.sum_eq_zero]
      · simp
      · intro i _
        exact if_neg (by omega)
    · intro h
      rw [sumEq, Finset.sum_eq_single_of_mem ((p - 1) / 4)
        (Finset.mem_range.mpr (by omega))]
      · rw [if_pos (by omega)]
        intro he
        have hd := Int.dvd_of_emod_eq_zero he
        unfold signPow at hd
        split at hd <;> simp only [one_mul, neg_mul, dvd_neg] at hd <;>
          exact (nondiv hp (by omega) (by omega)) hd
      · intro i _ hi
        exact if_neg (by omega)
  · intro p hp h5
    unfold hasseEisenstein
    dsimp only
    constructor
    · intro h
      rw [sumEq, Finset.sum_eq_zero]
      · simp
      · intro i _
        exact if_neg (by omega)
    · intro h
      rw [sumEq, Finset.sum_eq_single_of_mem ((p - 1) / 3)
        (Finset.mem_range.mpr (by omega))]
      · rw [if_pos (by omega)]
        intro he
        exact nondiv hp (by omega) (by omega) (Int.dvd_of_emod_eq_zero he)
      · intro i _ hi
        exact if_neg (by omega)
  · rintro d D Φ ht ⟨x, k, e⟩ ho
    exact invariant ht ho x k e
  · intro d D Φ h x
    rw [h]
  · have ht : IsCMType data first := by unfold IsCMType; decide
    have ho : IsOrdinary data first := by unfold IsOrdinary; decide
    refine ⟨data, invariant ht ho, by decide, ⟨first, ht, ho⟩, second, ?_, ?_⟩
    · unfold IsCMType
      decide
    · unfold IsOrdinary
      decide
