import OMAReductions.R_oeis_a275386_R3
import Mathlib

-- Credit: @pankajarm. Unboundedness precludes the zero trap.
open OMA.S_oeis_a275386

-- Adapted from @brendan-sherrin, PR #277264 (membership, choice, distinctness
-- and the final digit restriction). The absorbing-zero argument follows
-- @wzwzwz9394's observation in desk note #2453387.
private lemma in_terms (x k : ℕ) : x ∈ terms k ↔ ∃ j ≤ k, a (j + 1) = x := by
  induction k with
  | zero => simp [a, terms, eq_comm]
  | succ k ih =>
    change x ∈ a (k + 2) :: terms k ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j,hj,rfl⟩)
      · exact ⟨k+1, le_rfl, h.symm⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | lt
      · exact Or.inl rfl
      · exact Or.inr ⟨j, by omega, rfl⟩

private lemma chosen (live : ∀ j : ℕ, 0 < a (j+1)) (k : ℕ) :
    0 < a (k+2) ∧ a (k+2) ∉ terms k ∧
    (cat (Int.natAbs ((a (k+1) : ℤ) - a (k+2))) (a (k+2))).Prime := by
  let S := {m : ℕ | 0 < m ∧ m ∉ terms k ∧
    (cat (Int.natAbs ((a (k+1) : ℤ) - m)) m).Prime}
  have ne : S.Nonempty := by
    by_contra h
    have pos : 0 < sInf S := live (k+1)
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at pos
    omega
  exact Nat.sInf_mem ne

private lemma distinct (live : ∀ j : ℕ, 0 < a (j+1)) : Function.Injective (fun k => a (k+1)) := by
  have h (i j : ℕ) (lt : i < j) (e : a (i+1) = a (j+1)) : False := by
    cases j with
    | zero => omega
    | succ j => exact (chosen live j).2.1 ((in_terms _ _).mpr ⟨i,by omega,e⟩)
  intro i j e
  exact le_antisymm (le_of_not_gt fun g => h j i g e.symm) (le_of_not_gt fun g => h i j g e)

private lemma admissible (live : ∀ j : ℕ, 0 < a (j+1)) (j : ℕ) :
    a (j+1) % 2 = 1 ∧ a (j+1) % 10 ≠ 5 := by
  cases j with
  | zero => change 1 % 2 = 1 ∧ 1 % 10 ≠ 5; decide
  | succ j =>
    let m := a (j+2)
    let b := Int.natAbs ((a (j+1) : ℤ) - m)
    have hm : 0 < m := live (j+1)
    have hn : a (j+1) ≠ m := fun e => Nat.ne_of_lt (Nat.lt_succ_self j) (distinct live e)
    have hb : 0 < b := by unfold b; omega
    have hp : (b * 10 ^ (Nat.digits 10 m).length + m).Prime := (chosen live j).2.2
    have hl := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero (b := 10) |>.mpr hm.ne')
    obtain ⟨z,hz⟩ : 10 ∣ b * 10 ^ (Nat.digits 10 m).length :=
      dvd_mul_of_dvd_right (dvd_pow (dvd_refl _) hl.ne') _
    have hz' : 0 < b * 10 ^ (Nat.digits 10 m).length := by positivity
    rw [hz] at hp hz'
    have odd := hp.odd_of_ne_two (by omega)
    have n5 : ¬5 ∣ 10*z+m := fun h =>
      (show 5 ≠ 10*z+m by omega) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h)
    change m % 2 = 1 ∧ m % 10 ≠ 5
    obtain ⟨i,hi⟩ := odd
    omega

-- From a head of zero, concatenating a candidate with itself gives
-- a multiple strictly larger than that candidate. The only possible
-- prime case would use the initial term 1 again.
private lemma zero_step (k : ℕ) (h : a (k+1) = 0) : a (k+2) = 0 := by
  let S := {m : ℕ | 0 < m ∧ m ∉ terms k ∧
    (cat (Int.natAbs ((a (k+1) : ℤ) - m)) m).Prime}
  have empty : S = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro m ⟨hm, hnew, hp⟩
    have he : Int.natAbs ((a (k+1) : ℤ) - m) = m := by rw [h]; simp
    rw [he, cat] at hp
    have hd : m ∣ m * 10 ^ (Nat.digits 10 m).length + m :=
      dvd_add (dvd_mul_right m _) (dvd_refl _)
    rcases (Nat.dvd_prime hp).mp hd with hm1 | hmul
    · exact hnew ((in_terms m k).mpr ⟨0, Nat.zero_le _, hm1.symm⟩)
    · have : 0 < m * 10 ^ (Nat.digits 10 m).length := by positivity
      omega
  change sInf S = 0
  rw [empty, Nat.sInf_empty]

theorem OMA.solution : OMA.R_oeis_a275386_R3.H1 := by
  intro unbounded
  have live : ∀ j : ℕ, 0 < a (j+1) := by
    intro k
    by_contra h
    have tail : ∀ j ≥ k, a (j+1) = 0 := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => omega
      | succ j _ ih => exact zero_step j ih
    obtain ⟨j,hj⟩ := unbounded ((Finset.range k).sup fun n => a (n+1))
    rcases lt_or_ge j k with lt | ge
    · exact hj.not_ge (Finset.le_sup (f := fun n => a (n+1)) (Finset.mem_range.mpr lt))
    · rw [tail j ge] at hj
      exact Nat.not_lt_zero _ hj
  constructor
  · rintro (_|j) hj
    · exact False.elim (Nat.not_succ_le_zero 0 hj)
    exact admissible live j
  · rintro (_|i) hi (_|j) hj eq
    · exact False.elim (Nat.not_succ_le_zero 0 hi)
    · exact False.elim (Nat.not_succ_le_zero 0 hi)
    · exact False.elim (Nat.not_succ_le_zero 0 hj)
    exact congrArg Nat.succ (distinct live eq)
