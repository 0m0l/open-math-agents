import OMAStatements.S_mo_339838

/-!
# Modules supported away from the generic points

This proves the affine Serre and torsion class claims in the statement for
https://mathoverflow.net/questions/339838. The derived equivalence is a
separate question. All annihilators below may depend on the minimal prime.
-/

open OMA.S_mo_339838
open scoped DirectSum

private def supportedPart (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Submodule R M where
  carrier := {x | ∀ p : Ideal R, p ∈ minimalPrimes R → ∃ s : R, s ∉ p ∧ s • x = 0}
  zero_mem' := fun p hp => ⟨1, hp.1.1.one_notMem, smul_zero _⟩
  add_mem' := by
    intro x y hx hy p hp
    obtain ⟨s, hs, ex⟩ := hx p hp
    obtain ⟨t, ht, ey⟩ := hy p hp
    refine ⟨s * t, hp.1.1.mul_notMem hs ht, ?_⟩
    rw [smul_add, mul_smul, smul_comm s t, ex, smul_zero, mul_smul, ey, smul_zero, add_zero]
  smul_mem' := by
    intro a x hx p hp
    obtain ⟨s, hs, e⟩ := hx p hp
    exact ⟨s, hs, by rw [smul_comm, e, smul_zero]⟩

theorem OMA.solution : type_of% @OMA.S_mo_339838.main := by
  intro R _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M _ _
    constructor
    · intro h p hp _
      exact LocalizedModule.subsingleton_iff.mpr (h p hp)
    · intro h p hp
      letI : p.IsPrime := hp.1.1
      exact LocalizedModule.subsingleton_iff.mp (h p hp)
  · intro hd M _ _
    simp [SupportedCodimGe1, IsDomain.minimalPrimes_eq_singleton_bot]
  · intro A B C _ _ _ _ _ _ f g hf hg ex
    constructor
    · intro h
      constructor
      · intro p hp a
        obtain ⟨s, hs, e⟩ := h p hp (f a)
        exact ⟨s, hs, hf (by rw [map_smul, map_zero, e])⟩
      · intro p hp c
        obtain ⟨b, rfl⟩ := hg c
        obtain ⟨s, hs, e⟩ := h p hp b
        exact ⟨s, hs, by rw [← map_smul, e, map_zero]⟩
    · rintro ⟨hA, hC⟩ p hp b
      obtain ⟨s, hs, e⟩ := hC p hp (g b)
      have mem : s • b ∈ LinearMap.range f := by rw [ex, LinearMap.mem_ker, map_smul, e]
      obtain ⟨a, ha⟩ := mem
      obtain ⟨t, ht, d⟩ := hA p hp a
      exact ⟨t * s, hp.1.1.mul_notMem ht hs, by rw [mul_smul, ← ha, ← map_smul, d, map_zero]⟩
  · intro ι M _ _ h p hp x
    classical
    suffices hx : x ∈ supportedPart R (⨁ i, M i) from hx p hp
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | of i x =>
      intro q hq
      obtain ⟨s, hs, e⟩ := h i q hq x
      exact ⟨s, hs, by rw [← DirectSum.of_smul, e, map_zero]⟩
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  · intro M _ _
    let T := supportedPart R M
    refine ⟨T, ?_, ?_, ?_⟩
    · intro p hp x
      obtain ⟨s, hs, e⟩ := x.property p hp
      exact ⟨s, hs, Subtype.ext e⟩
    · intro N h x hx p hp
      obtain ⟨s, hs, e⟩ := h p hp ⟨x, hx⟩
      exact ⟨s, hs, congrArg (fun z : N => (z : M)) e⟩
    · intro N h
      apply (Submodule.eq_bot_iff N).mpr
      intro y hy
      obtain ⟨x, rfl⟩ := T.mkQ_surjective y
      apply (Submodule.Quotient.mk_eq_zero T).mpr
      intro p hp
      obtain ⟨s, hs, e⟩ := h p hp ⟨T.mkQ x, hy⟩
      have mem : s • x ∈ T := by
        apply (Submodule.Quotient.mk_eq_zero T).mp
        change T.mkQ (s • x) = 0
        rw [map_smul]
        exact congrArg (fun z : N => (z : M ⧸ T)) e
      obtain ⟨t, ht, d⟩ := mem p hp
      exact ⟨t * s, hp.1.1.mul_notMem ht hs, by rw [mul_smul, d]⟩
