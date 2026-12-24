import OMAStatements.S_mo_336462
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic.NormNum

open OMA.S_mo_336462

namespace OMA.P_mo_336462

private theorem finiteWindow (N : ℕ) : {k : ℤ | k.natAbs < N}.Finite := by
  apply (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset
  intro k hk
  change k.natAbs < N at hk
  have hu : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
  have hl : -k ≤ ((-k).natAbs : ℤ) := Int.le_natAbs
  rw [Int.natAbs_neg] at hl
  exact ⟨by omega, by omega⟩

private theorem finiteBound {s : Set ℤ} (hs : s.Finite) :
    ∃ N : ℕ, ∀ k ∈ s, k.natAbs < N := by
  obtain ⟨B, hB⟩ := (hs.image Int.natAbs).bddAbove
  exact ⟨B + 1, fun k hk => Nat.lt_succ_of_le (hB ⟨k, hk, rfl⟩)⟩

private theorem finiteDiff {A : Type} (x y : ℤ → A) :
    DoubleTail x y ↔ {k : ℤ | x k ≠ y k}.Finite := by
  classical
  constructor
  · intro h
    obtain ⟨N, hN⟩ := h 1 zero_lt_one
    apply (finiteWindow N).subset
    intro k hk
    change x k ≠ y k at hk
    change k.natAbs < N
    by_contra! hlarge
    have hzero : ∃ z : ℤ, z.natAbs = 0 ∧ shift k x z ≠ shift k y z :=
      ⟨0, rfl, by simpa [shift] using hk⟩
    have hsome : ∃ j : ℕ, ∃ z : ℤ, z.natAbs = j ∧ shift k x z ≠ shift k y z :=
      ⟨0, hzero⟩
    have hfind : Nat.find hsome = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hsome hzero)
    have hsmall := hN k hlarge
    rw [shiftDist, dif_pos hsome, hfind] at hsmall
    norm_num at hsmall
  · intro hf ε hε
    obtain ⟨B, hB⟩ := finiteBound hf
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (show (2 : ℝ)⁻¹ < 1 by norm_num)
    refine ⟨B + M, fun n hn => ?_⟩
    unfold shiftDist
    split
    next h =>
      obtain ⟨z, hz, hdiff⟩ := Nat.find_spec h
      have hb := hB (z + n) hdiff
      have hsum := Int.natAbs_add_le (z + n) (-z)
      rw [show z + n + -z = n by omega, Int.natAbs_neg] at hsum
      have hm : M ≤ Nat.find h := by omega
      rw [zpow_neg, zpow_natCast]
      rw [inv_pow] at hM
      exact (inv_pow_le_inv_pow_of_le (by norm_num) hm).trans_lt hM
    next => exact hε

end OMA.P_mo_336462

open OMA.P_mo_336462

theorem OMA.solution : type_of% @OMA.S_mo_336462.main := by
  classical
  intro A _
  refine ⟨finiteDiff, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    exact (finiteDiff x x).2 (by simp)
  · intro x y h
    apply (finiteDiff y x).2
    exact ((finiteDiff x y).1 h).subset fun k hk => Ne.symm hk
  · intro x y z hxy hyz
    apply (finiteDiff x z).2
    apply (((finiteDiff x y).1 hxy).union ((finiteDiff y z).1 hyz)).subset
    intro k hk
    change x k ≠ z k at hk
    change x k ≠ y k ∨ y k ≠ z k
    by_cases h : x k = y k
    · exact Or.inr (fun h' => hk (h.trans h'))
    · exact Or.inl h
  · intro n x y
    rw [finiteDiff x y, finiteDiff (shift n x) (shift n y)]
    change {k : ℤ | x k ≠ y k}.Finite ↔
      ((fun k : ℤ => k + n) ⁻¹' {k : ℤ | x k ≠ y k}).Finite
    exact ⟨fun h => h.preimage (fun a _ b _ hab => by omega),
      fun h => h.of_preimage (fun k => ⟨k - n, by change k - n + n = k; omega⟩)⟩
  · intro x
    let S (N : ℕ) : Set (ℤ → A) := {y | ∀ k : ℤ, N ≤ k.natAbs → x k = y k}
    have hS (N : ℕ) : (S N).Countable := by
      letI : Finite {k : ℤ | k.natAbs < N} := (finiteWindow N).to_subtype
      letI : Finite (S N) := by
        apply Finite.of_injective (fun (y : S N) (k : {k : ℤ | k.natAbs < N}) => y.val k.val)
        intro y z hyz
        apply Subtype.ext
        funext k
        by_cases hk : k.natAbs < N
        · exact congrFun hyz ⟨k, hk⟩
        · exact (y.property k (Nat.le_of_not_gt hk)).symm.trans
            (z.property k (Nat.le_of_not_gt hk))
      exact (Set.toFinite (S N)).countable
    apply (Set.countable_iUnion hS).mono
    intro y hy
    obtain ⟨N, hN⟩ := finiteBound ((finiteDiff x y).1 hy)
    apply Set.mem_iUnion.2
    exact ⟨N, fun k hk => not_not.mp (fun h => (Nat.not_lt_of_ge hk) (hN k h))⟩
