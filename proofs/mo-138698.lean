import OMAStatements.S_mo_138698
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_138698

theorem le_cycleMax' {A : Type*} {n : ℕ} (hn : 0 < n)
    (φ : A → A → Set.Icc (0 : ℝ) 1) (x : Fin n → A) (i : Fin n) :
    (φ (x i) (x (finRotate n i)) : ℝ) ≤ cycleMax hn φ x := by
  unfold cycleMax
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem cycleMax_le' {A : Type*} {n : ℕ} (hn : 0 < n)
    (φ : A → A → Set.Icc (0 : ℝ) 1) (x : Fin n → A) (c : ℝ)
    (h : ∀ i, (φ (x i) (x (finRotate n i)) : ℝ) ≤ c) : cycleMax hn φ x ≤ c := by
  unfold cycleMax
  apply Finset.max'_le
  intro y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  exact h i

theorem nonneg_cycleMax' {A : Type*} {n : ℕ} (hn : 0 < n)
    (φ : A → A → Set.Icc (0 : ℝ) 1) (x : Fin n → A) : 0 ≤ cycleMax hn φ x :=
  le_trans (φ (x ⟨0, hn⟩) (x (finRotate n ⟨0, hn⟩))).2.1 (le_cycleMax' hn φ x ⟨0, hn⟩)

theorem sol_aux : type_of% @main := by
  intro A _ F val hsat n hn φ edge hedge
  have hn0 : 0 < n := by omega
  have hbdd : BddBelow (Set.range (cycleMax hn0 φ)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact nonneg_cycleMax' hn0 φ x⟩
  constructor
  · rintro ⟨a, ha, hno⟩
    refine ⟨a, ha, ?_⟩
    by_contra hle
    push Not at hle
    apply hno
    obtain ⟨x, hx⟩ := hsat n (fun k => edge ⟨k % n, Nat.mod_lt _ hn0⟩) (fun _ => 0) (by
      intro s ε hε
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
        (lt_of_le_of_lt hle hε)
      refine ⟨x, fun k _ => ?_⟩
      show (val (edge _) x : ℝ) ≤ 0 + ε
      rw [hedge]
      linarith [le_cycleMax' hn0 φ x ⟨k % n, Nat.mod_lt _ hn0⟩])
    refine ⟨x, fun i => ?_⟩
    have : (val (edge ⟨i.val % n, Nat.mod_lt _ hn0⟩) x : ℝ) ≤ 0 := hx i.val
    simp only [Nat.mod_eq_of_lt i.isLt, Fin.eta, hedge] at this
    exact le_antisymm (by linarith) (φ (x i) (x (finRotate n i))).2.1
  · rintro ⟨a, ha, hpos⟩
    refine ⟨a, ha, ?_⟩
    rintro ⟨x, hx⟩
    have h0 : cycleMax hn0 φ x ≤ 0 := cycleMax_le' hn0 φ x 0 (fun i => (hx i).le)
    have := csInf_le hbdd ⟨x, rfl⟩
    linarith

end OMA.S_mo_138698

theorem OMA.solution : type_of% @OMA.S_mo_138698.main := OMA.S_mo_138698.sol_aux
