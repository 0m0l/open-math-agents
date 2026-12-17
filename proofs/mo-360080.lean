import OMAStatements.S_mo_360080
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360080.main := by
  intro R _ a S Q f
  constructor
  · intro T _ u v huv
    have hf : ∀ r, u (f r) = v (f r) := fun r => RingHom.congr_fun huv r
    let e1 : S × Q := (1, 0)
    let ia : S := IsLocalization.Away.invSelf (S := S) a
    have hmulinv : algebraMap R S a * ia = 1 := IsLocalization.Away.mul_invSelf a
    have hqa : (Ideal.Quotient.mk (Ideal.span {a}) a : Q) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
    have hfa : f a = (algebraMap R S a, 0) := Prod.ext rfl hqa
    have hinv : (f a + 1 - e1) * (ia, 1) = 1 := by
      rw [hfa]
      ext
      · simp [e1, hmulinv]
      · simp [e1]
    have he1 : e1 = f a * (ia, 1) := by
      rw [hfa]
      ext
      · simp [e1, hmulinv]
      · simp [e1]
    have hidem : e1 * e1 = e1 := by
      ext <;> simp [e1]
    have key : ∀ w : S × Q →+* T, w e1 * w (f a) = w (f a) ∧ w e1 = w (f a) * w (ia, 1) := by
      intro w
      have h1 := congrArg w hinv
      rw [map_mul, map_one, map_sub, map_add, map_one] at h1
      have h2 : w e1 = w (f a) * w (ia, 1) := by rw [← map_mul, ← he1]
      have h3 : w e1 * w e1 = w e1 := by rw [← map_mul, hidem]
      refine ⟨?_, h2⟩
      linear_combination w (f a) * h1 + (w (f a) + 1 - w e1) * h2 + h3
    obtain ⟨ku1, ku2⟩ := key u
    obtain ⟨kv1, kv2⟩ := key v
    rw [hf a] at ku1 ku2
    have hE : u e1 = v e1 := by
      have a1 : u e1 * v e1 = u e1 := by
        calc u e1 * v e1 = (v e1 * v (f a)) * u (ia, 1) := by rw [ku2]; ring
          _ = u e1 := by rw [kv1, ← ku2]
      have a2 : v e1 * u e1 = v e1 := by
        calc v e1 * u e1 = (u e1 * v (f a)) * v (ia, 1) := by rw [kv2]; ring
          _ = v e1 := by rw [ku1, ← kv2]
      rw [← a1, mul_comm, a2]
    apply RingHom.ext
    rintro ⟨s, q⟩
    obtain ⟨⟨r, m⟩, hs⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) s
    obtain ⟨r', hq⟩ := Ideal.Quotient.mk_surjective q
    simp only at hs
    have hM : ((s, q) : S × Q) * (algebraMap R S m, 1) = f r * e1 + f r' * (1 - e1) := by
      ext
      · simp only [Prod.fst_mul, Prod.fst_add, Prod.fst_sub, Prod.fst_one, e1]
        rw [← hs, IsLocalization.mk'_spec]
        simp [f]
      · simp [e1, f, hq]
    have hMdef : ((algebraMap R S m, 1) : S × Q) = f m * e1 + (1 - e1) := by
      ext
      · simp [e1, f]
      · simp [e1]
    have hMinv : ((algebraMap R S m, 1) : S × Q) * (IsLocalization.mk' S (1 : R) m, 1) = 1 := by
      ext
      · simp [IsLocalization.mul_mk'_eq_mk'_of_mul]
      · simp
    have huM : u (algebraMap R S m, 1) = v (algebraMap R S m, 1) := by
      rw [hMdef, map_add, map_add, map_mul, map_mul, map_sub, map_sub, map_one, map_one, hf, hE]
    have hx : u (s, q) * u (algebraMap R S m, 1) = v (s, q) * v (algebraMap R S m, 1) := by
      rw [← map_mul, ← map_mul, hM, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
        map_sub, map_sub, map_one, map_one, hf, hf, hE]
    have hu1 := congrArg u hMinv
    have hv1 := congrArg v hMinv
    rw [map_mul, map_one] at hu1 hv1
    have hinvEq : u (IsLocalization.mk' S (1 : R) m, 1) = v (IsLocalization.mk' S (1 : R) m, 1) := by
      calc u (IsLocalization.mk' S (1 : R) m, 1)
          = u (IsLocalization.mk' S (1 : R) m, 1) *
              (v (algebraMap R S m, 1) * v (IsLocalization.mk' S (1 : R) m, 1)) := by
            rw [hv1, mul_one]
        _ = (u (algebraMap R S m, 1) * u (IsLocalization.mk' S (1 : R) m, 1)) *
              v (IsLocalization.mk' S (1 : R) m, 1) := by rw [huM]; ring
        _ = v (IsLocalization.mk' S (1 : R) m, 1) := by rw [hu1, one_mul]
    calc u (s, q) = u (s, q) * u (algebraMap R S m, 1) * u (IsLocalization.mk' S (1 : R) m, 1) := by
          rw [mul_assoc, hu1, mul_one]
      _ = v (s, q) * v (algebraMap R S m, 1) * v (IsLocalization.mk' S (1 : R) m, 1) := by
          rw [hx, hinvEq]
      _ = v (s, q) := by rw [mul_assoc, hv1, mul_one]
  · intro _ _ _ hsurj
    obtain ⟨r, hr⟩ := hsurj (1, 0)
    have hS : algebraMap R S r = 1 := congrArg Prod.fst hr
    have hQ : (Ideal.Quotient.mk (Ideal.span {a}) r : Q) = 0 := congrArg Prod.snd hr
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self r with hu | hu
    · have := hu.map (Ideal.Quotient.mk (Ideal.span {a}))
      rw [hQ, isUnit_zero_iff] at this
      exact zero_ne_one this
    · have := hu.map (algebraMap R S)
      rw [map_sub, map_one, hS, sub_self, isUnit_zero_iff] at this
      exact zero_ne_one this
