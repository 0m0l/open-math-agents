import OMAStatements.S_mo_434721
import Mathlib

namespace OMA.W282A

open OMA.S_mo_434721

theorem le_pow {n r : ℕ} {a : ℕ → ℕ} (h : IsAddChain n r a) : ∀ i, i ≤ r → a i ≤ 2 ^ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp [h.1]
    · obtain ⟨j, k, hkj, hji, hEq⟩ := h.2.2.2 i hpos hi
      have h1 := ih j hji (by omega)
      have h2 := ih k (by omega) (by omega)
      have h3 : 2 ^ j ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 2 ^ k ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h5 : 2 ^ i = 2 ^ (i - 1) + 2 ^ (i - 1) := by
        rw [← two_mul, ← pow_succ']; congr 1; omega
      omega

theorem n_le {n r : ℕ} {a : ℕ → ℕ} (h : IsAddChain n r a) : n ≤ 2 ^ r := by
  have := le_pow h r le_rfl
  rw [h.2.1] at this; exact this

theorem log_le {n r : ℕ} {a : ℕ → ℕ} (h : IsAddChain n r a) : Nat.log 2 n ≤ r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 := Nat.pow_log_le_self 2 hn.ne'
    have h2 := n_le h
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (h1.trans h2)

theorem nonempty_chain (n : ℕ) (hn : 1 ≤ n) : ∃ a, IsAddChain n (n - 1) a := by
  refine ⟨fun i => i + 1, ?_, ?_, ?_, ?_⟩
  · simp
  · simp; omega
  · intro i _; simp
  · intro i hi _
    exact ⟨i - 1, 0, Nat.zero_le _, by omega, by simp; omega⟩

theorem pow_chain (e : ℕ) : IsAddChain (2 ^ e) e (fun i => 2 ^ i) := by
  refine ⟨by simp, rfl, ?_, ?_⟩
  · intro i _; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · intro i hi _
    refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
    simp only
    rw [← two_mul, ← pow_succ']; congr 1; omega

theorem chainLength_spec (n : ℕ) (hn : 1 ≤ n) : ∃ a, IsAddChain n (chainLength n) a := by
  have hne : ({r | ∃ a, IsAddChain n r a} : Set ℕ).Nonempty := ⟨n - 1, nonempty_chain n hn⟩
  exact Nat.sInf_mem hne

theorem chainLength_le {n r : ℕ} {a : ℕ → ℕ} (h : IsAddChain n r a) : chainLength n ≤ r :=
  Nat.sInf_le ⟨a, h⟩

end OMA.W282A

theorem OMA.solution : type_of% @OMA.S_mo_434721.main := by
  refine ⟨fun n r a h => OMA.W282A.log_le h, ?_, ?_⟩
  · intro n hn
    constructor
    · intro hL
      obtain ⟨a, ha⟩ := OMA.W282A.chainLength_spec n hn
      rw [hL] at ha
      have h1 := OMA.W282A.n_le ha
      have h2 := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
      exact ⟨Nat.log 2 n, le_antisymm h1 h2⟩
    · rintro ⟨e, rfl⟩
      apply le_antisymm
      · rw [Nat.log_pow (by norm_num)]
        exact OMA.W282A.chainLength_le (OMA.W282A.pow_chain e)
      · obtain ⟨a, ha⟩ := OMA.W282A.chainLength_spec (2 ^ e) (Nat.one_le_two_pow)
        exact OMA.W282A.log_le ha
  · intro e f hfe
    have hf : 2 ^ f < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) hfe
    have hf0 : 0 < 2 ^ f := by positivity
    have hlog : Nat.log 2 (2 ^ e + 2 ^ f) = e := by
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
      constructor
      · omega
      · rw [pow_succ]; omega
    rw [hlog]
    apply le_antisymm
    · apply OMA.W282A.chainLength_le (a := fun i => if i ≤ e then 2 ^ i else 2 ^ e + 2 ^ f)
      refine ⟨by simp, by simp, ?_, ?_⟩
      · intro i hi
        by_cases h : i + 1 ≤ e
        · simp only [if_pos h, if_pos (show i ≤ e by omega)]
          exact Nat.pow_lt_pow_right (by norm_num) (by omega)
        · have : i = e := by omega
          subst this
          simp
      · intro i hi1 hi2
        by_cases h : i ≤ e
        · refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
          simp only [if_pos h, if_pos (show i - 1 ≤ e by omega)]
          rw [← two_mul, ← pow_succ']; congr 1; omega
        · refine ⟨e, f, hfe.le, by omega, ?_⟩
          simp only [if_neg h, le_refl, if_true, if_pos hfe.le]
    · obtain ⟨a, ha⟩ := OMA.W282A.chainLength_spec (2 ^ e + 2 ^ f) (by omega)
      have h1 := OMA.W282A.n_le ha
      by_contra hc
      have h2 : 2 ^ OMA.S_mo_434721.chainLength (2 ^ e + 2 ^ f) ≤ 2 ^ e :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
