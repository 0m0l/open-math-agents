import OMAStatements.S_mo_354136
import Mathlib

/-!
Over `ZMod 2` the diagonal is the kernel of the sum map because `a + b = 0` means `a = b`, and the
sum is invariant under the swap. Over `ℚ` the diagonal is the kernel of the difference, which changes
sign under the swap. No sequence over `ℚ` has trivial monodromy on both sides: `i 1 = (a, a)` with
`a ≠ 0`, a swap-invariant `p` satisfies `p (1, 0) = p (0, 1) = c`, and `p (i 1) = 2 a c = 0` forces
`c = 0`, so `p = 0` is not surjective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_354136.main := by
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_354136.CoverSequence
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y h
      exact congrArg Prod.fst h
    · intro x
      exact ⟨(x, 0), add_zero x⟩
    · have hz : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      ext v
      obtain ⟨a, b⟩ := v
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨x, hx⟩
        have ha : x = a := congrArg Prod.fst hx
        have hb : x = b := congrArg Prod.snd hx
        rw [← ha, ← hb]
        exact CharTwo.add_self_eq_zero x
      · intro h
        have h' : a + b = 0 := h
        refine ⟨a, ?_⟩
        rw [← hz a b h']
        rfl
    · intro x
      rfl
    · intro v
      exact add_comm v.2 v.1
  · rintro ⟨i, p, hi, hp, hr, hs, hps⟩
    have h10 : p (1, 0) = p (0, 1) := hps (0, 1)
    have ha : (i 1).1 = (i 1).2 := congrArg Prod.snd (hs 1)
    have hne : i 1 ≠ 0 := by
      intro h0
      exact one_ne_zero (hi (h0.trans (map_zero i).symm))
    have ha0 : (i 1).1 ≠ 0 := by
      intro h0
      exact hne (Prod.ext h0 (ha.symm.trans h0))
    have hker : p (i 1) = 0 := by
      have hmem : i 1 ∈ LinearMap.ker p := by
        rw [← hr]
        exact LinearMap.mem_range_self i 1
      exact LinearMap.mem_ker.mp hmem
    have hdec : ∀ v : ℚ × ℚ, p v = v.1 * p (1, 0) + v.2 * p (0, 1) := by
      intro v
      have hv : p v = p (v.1 • ((1, 0) : ℚ × ℚ) + v.2 • ((0, 1) : ℚ × ℚ)) := by
        congr 1
        ext <;> simp
      rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hc : p (1, 0) = 0 := by
      have h3 := hdec (i 1)
      rw [hker, ← h10, ← ha] at h3
      have h4 : (i 1).1 * p (1, 0) = 0 := by linarith
      exact (mul_eq_zero.mp h4).resolve_left ha0
    obtain ⟨v, hv⟩ := hp 1
    rw [hdec v, ← h10, hc] at hv
    simp at hv
  · unfold OMA.S_mo_354136.CoverSequence
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y h
      exact congrArg Prod.fst h
    · intro x
      exact ⟨(x, 0), sub_zero x⟩
    · ext v
      obtain ⟨a, b⟩ := v
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨x, hx⟩
        have ha : x = a := congrArg Prod.fst hx
        have hb : x = b := congrArg Prod.snd hx
        rw [← ha, ← hb]
        exact sub_self x
      · intro h
        have h' : a - b = 0 := h
        refine ⟨a, ?_⟩
        rw [← sub_eq_zero.mp h']
        rfl
    · intro x
      rfl
    · intro v
      exact (neg_sub v.1 v.2).symm
