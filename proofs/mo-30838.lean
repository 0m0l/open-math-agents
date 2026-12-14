import OMAStatements.S_mo_30838

namespace OMA.P_mo_30838

theorem part1 (R : Type) [CommRing R] [Nontrivial R]
    (h : ∀ a : R, (∃ b : R, b ≠ 0 ∧ a * b = 0) → IsNilpotent a) :
    IrreducibleSpace (PrimeSpectrum R) := by
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : R) ∈ nilradical R := by rw [htop]; exact Submodule.mem_top
    rw [mem_nilradical] at h1
    exact not_isNilpotent_one h1
  · intro x y hxy
    rw [mem_nilradical] at hxy
    rw [mem_nilradical, mem_nilradical]
    obtain ⟨n, hn⟩ := hxy
    rw [mul_pow] at hn
    by_cases hy : y ^ n = 0
    · exact Or.inr ⟨n, hy⟩
    · left
      obtain ⟨m, hm⟩ := h (x ^ n) ⟨y ^ n, hy, hn⟩
      exact ⟨n * m, by rw [pow_mul]; exact hm⟩

def f : ℤ × ZMod 4 →+* ZMod 2 := (Int.castRingHom (ZMod 2)).comp (RingHom.fst ℤ (ZMod 4))

def g : ℤ × ZMod 4 →+* ZMod 2 :=
  (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).comp (RingHom.snd ℤ (ZMod 4))

def S : Subring (ℤ × ZMod 4) := RingHom.eqLocus f g

theorem key : ∀ m : ZMod 4, ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) m = 0 → m * m = 0 := by
  decide

theorem nil_of_fst (x : S) (hx : x.1.1 = 0) : IsNilpotent x := by
  have hmem : f x.1 = g x.1 := x.2
  have hf : f x.1 = 0 := by simp [f, hx]
  have h2 : ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) x.1.2 = 0 := by
    rw [hf] at hmem
    simpa [g] using hmem.symm
  have hsq : x.1.2 * x.1.2 = 0 := key x.1.2 h2
  refine ⟨2, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · simp [hx]
  · simp [pow_two, hsq]

theorem part2 : ¬ (∀ (R : Type) [CommRing R], Nontrivial R → IrreducibleSpace (PrimeSpectrum R) →
      ∀ a : R, (∃ b : R, b ≠ 0 ∧ a * b = 0) → IsNilpotent a) := by
  intro H
  have hnt : Nontrivial S := by
    refine ⟨⟨0, 1, ?_⟩⟩
    intro e
    have := congrArg (fun z : S => z.1.1) e
    simp at this
  have hirr : IrreducibleSpace (PrimeSpectrum S) := by
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : S) ∈ nilradical S := by rw [htop]; exact Submodule.mem_top
      rw [mem_nilradical] at h1
      exact not_isNilpotent_one h1
    · intro x y hxy
      rw [mem_nilradical] at hxy
      rw [mem_nilradical, mem_nilradical]
      obtain ⟨n, hn⟩ := hxy
      have h1 := congrArg (fun z : S => z.1.1) hn
      simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul, Prod.pow_fst, Prod.fst_mul,
        ZeroMemClass.coe_zero, Prod.fst_zero] at h1
      have h2 : x.1.1 * y.1.1 = 0 := eq_zero_of_pow_eq_zero h1
      rcases mul_eq_zero.mp h2 with hx | hy
      · exact Or.inl (nil_of_fst x hx)
      · exact Or.inr (nil_of_fst y hy)
  have ha : ((2, 0) : ℤ × ZMod 4) ∈ S := by
    show f (2, 0) = g (2, 0)
    decide
  have hb : ((0, 2) : ℤ × ZMod 4) ∈ S := by
    show f (0, 2) = g (0, 2)
    decide
  have hb0 : (⟨(0, 2), hb⟩ : S) ≠ 0 := by
    intro e
    have := congrArg (fun z : S => z.1.2) e
    simp at this
    exact absurd this (by decide)
  have hab : (⟨(2, 0), ha⟩ : S) * ⟨(0, 2), hb⟩ = 0 := by
    apply Subtype.ext
    apply Prod.ext
    · simp
    · simp
  obtain ⟨n, hn⟩ := H S hnt hirr ⟨(2, 0), ha⟩ ⟨⟨(0, 2), hb⟩, hb0, hab⟩
  have h1 := congrArg (fun z : S => z.1.1) hn
  simp at h1

end OMA.P_mo_30838

theorem OMA.solution : type_of% @OMA.S_mo_30838.main := by
  refine ⟨?_, OMA.P_mo_30838.part2⟩
  intro R _ hR h
  exact OMA.P_mo_30838.part1 R h
