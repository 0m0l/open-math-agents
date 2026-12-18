import OMAStatements.S_mo_377204
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Choose

-- Max Alekseyev's Dirichlet argument gives a larger prime at each step.
theorem OMA.solution : type_of% @OMA.S_mo_377204.main := by
  intro p c k hp hk
  let r (i : ℕ) := min (2 * i + 1 + c) (p - 1)
  have step (i b : ℕ) : ∃ t > b, t.Prime ∧ t ≡ r i [MOD p] := by
    apply Nat.forall_exists_prime_gt_and_modEq b hp.ne_zero
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    have := hp.two_le
    exact Nat.not_dvd_of_pos_of_lt (by dsimp [r]; omega) (by dsimp [r]; omega)
  choose next hnext using step
  let q : ℕ → ℕ := Nat.rec 0 (fun i b => next (i + 1) b)
  have hq (i : ℕ) : q i < q (i + 1) ∧ (q (i + 1)).Prime ∧ q (i + 1) ≡ r (i + 1) [MOD p] :=
    hnext (i + 1) (q i)
  refine ⟨q, fun i j _ hij _ => strictMono_nat_of_lt_succ (fun i => (hq i).1) hij, ?_⟩
  intro i hi hik
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simpa [r, min_eq_left (show 2 * (j + 1) + 1 + c ≤ p - 1 by omega)] using (hq j).2
