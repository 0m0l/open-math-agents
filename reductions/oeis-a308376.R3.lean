import OMAStatements.S_oeis_a308376

namespace OMA.R_oeis_a308376_R3

def H1 : Prop :=
  (∃ k m : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ 1 ≤ m ∧ m ≤ 2 ∧ k * m ≡ 1 [MOD 3] ∧ IsSquare (k + m)) ∧
  (∀ p : ℕ, p.Prime → 3 < p → ∀ t : ℕ,
    (∃ x : ZMod p, x ≠ 0 ∧ x.val + (x⁻¹).val = t) →
    ∃ k m : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ 1 ≤ m ∧ m ≤ p - 1 ∧ k * m ≡ 1 [MOD p] ∧ k + m = t)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → p ∉ ({5, 7, 11, 43, 79} : Finset ℕ) →
    ∃ x : ZMod p, x ≠ 0 ∧ IsSquare (x.val + (x⁻¹).val)

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 18 < p →
    ∃ x : ZMod p, x ≠ 0 ∧ ∃ t : ℕ, x.val + (x⁻¹).val = t * (t + 1) / 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a308376.main := by
  rintro ⟨h3, hbridge⟩ hsq htri
  refine ⟨?_, ?_⟩
  · intro p hp hnot
    by_cases hp3 : p = 3
    · subst hp3
      exact h3
    · have hp2 : p ≠ 2 := by
        intro h
        subst h
        exact hnot (by decide)
      have hp3gt : 3 < p := by
        have := hp.two_le
        omega
      have hnot' : p ∉ ({5, 7, 11, 43, 79} : Finset ℕ) := by
        intro hmem
        exact hnot (Finset.mem_insert_of_mem hmem)
      obtain ⟨x, hx0, hxsq⟩ := hsq p hp hp3gt hnot'
      obtain ⟨k, m, hk1, hkp, hm1, hmp, hkm, hsum⟩ :=
        hbridge p hp hp3gt (x.val + (x⁻¹).val) ⟨x, hx0, rfl⟩
      exact ⟨k, m, hk1, hkp, hm1, hmp, hkm, hsum.symm ▸ hxsq⟩
  · intro p hp hp18
    have hp3gt : 3 < p := by omega
    obtain ⟨x, hx0, t, hxt⟩ := htri p hp hp18
    obtain ⟨k, m, hk1, hkp, hm1, hmp, hkm, hsum⟩ :=
      hbridge p hp hp3gt (x.val + (x⁻¹).val) ⟨x, hx0, rfl⟩
    exact ⟨k, m, hk1, hkp, hm1, hmp, hkm, t, hsum.trans hxt⟩

end OMA.R_oeis_a308376_R3
