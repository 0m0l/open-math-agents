import OMAReductions.R_oeis_a208494_R1_H1_R1

-- Credit: @qwe75983
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b551e9617b97a24cee14be4244507e8159bf468b/reductions/oeis-a208494.R1.H1.R1.lean#L30-L44 (via LTS Wiki)
/-!
One prime separates the entire interval. Check all 1024 factorial
residues in one pass, using bit i of a natural number to record residue i.
-/

namespace OMA.P_oeis_a208494_R1_H1_R1_H1

private def residues : List ℕ :=
  (List.range' 1 1024).map (fun i => i.factorial % 91243)

private def distinct : List ℕ → ℕ → Bool
  | [], _ => true
  | i :: xs, seen => !(seen.testBit i) && distinct xs (seen ||| (1 <<< i))

private theorem sound {xs : List ℕ} {s : ℕ} (h : distinct xs s = true) :
    xs.Nodup ∧ ∀ i ∈ xs, s.testBit i = false := by
  induction xs generalizing s with
  | nil => simp
  | cons i xs ih =>
    simp [distinct] at h
    obtain ⟨nd, fresh⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨?_, nd⟩, ?_⟩
    · intro hi
      have hf := fresh i hi
      rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self] at hf
      simp at hf
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h.1
      · have hf := fresh j hj
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hf
        exact hf.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem checked : distinct residues 0 = true := by
  decide +kernel

private theorem separates :
    Set.InjOn (fun i : ℕ => i.factorial % 91243) (Set.Icc 1 1024) := by
  have h := (sound checked).1
  have hi := (List.nodup_map_iff_inj_on (f := fun i : ℕ => i.factorial % 91243)
    (l := List.range' 1 1024) (List.nodup_range' 1)).mp h
  have mem (k : ℕ) (hk : k ∈ Set.Icc 1 1024) : k ∈ List.range' 1 1024 := by
    rw [List.mem_range'_1]
    exact ⟨hk.1, Nat.lt_succ_of_le hk.2⟩
  exact fun i h₁ j h₂ => hi i (mem i h₁) j (mem j h₂)

end OMA.P_oeis_a208494_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a208494_R1_H1_R1.H1 := by
  intro n hn hu
  have hp : Nat.Prime 91243 := by norm_num
  refine ⟨91243, hp, by omega, ?_, ?_⟩
  · exact le_trans (by decide : 2 * 91243 ≤ (513 : ℕ) ^ 2)
      (Nat.pow_le_pow_left hn 2)
  · exact (OMA.R_oeis_a208494_R1.prime_separates_iff hp (by omega : n ≤ 91243)).mp
      (OMA.P_oeis_a208494_R1_H1_R1_H1.separates.mono (Set.Icc_subset_Icc_right hu))
