import OMAStatements.S_mo_41645

open OMA.S_mo_41645

lemma oma41645_units {R : Type*} [Ring R] [IsDomain R]
    {a b : R} (h : a * b = 1) : IsUnit a ∧ IsUnit b := by
  have ha : a ≠ 0 := by
    intro hz
    simp [hz] at h
  have h' : b * a = 1 := by
    apply mul_left_cancel₀ ha
    rw [← mul_assoc, h, one_mul, mul_one]
  exact ⟨⟨⟨a, b, h, h'⟩, rfl⟩, ⟨⟨b, a, h', h⟩, rfl⟩⟩

lemma oma41645_reflect {R : Type*} [Ring R] (S : Subring R)
    {y : R} (hy : LeftPrimitive S y) (s : S) (hs : IsUnit (s : R)) : IsUnit s := by
  obtain ⟨u, hu⟩ := hs
  exact hy s (↑u⁻¹ * y) (by rw [← hu, ← mul_assoc, u.mul_inv, one_mul])

lemma oma41645_primitive_one {R : Type*} [Ring R] [IsDomain R] (S : Subring R)
    (h : ∀ s : S, IsUnit (s : R) → IsUnit s) : LeftPrimitive S (1 : R) := by
  intro s y hy
  exact h s (oma41645_units hy).1

lemma oma41645_exists {R : Type*} [Ring R] [IsDomain R] [IsNoetherianRing R]
    (S : Subring R) (hreflect : ∀ s : S, IsUnit (s : R) → IsUnit s)
    (x : R) (hx : x ≠ 0) : ∃ (s : S) (y : R), (s : R) * y = x ∧ LeftPrimitive S y := by
  classical
  have hw : WellFounded (fun p q : Submodule R R => q < p) :=
    isNoetherian_iff.mp (inferInstance : IsNoetherian R R)
  have aux : ∀ p : Submodule R R, ∀ y : R, Submodule.span R {y} = p → y ≠ 0 →
      ∃ (s : S) (z : R), (s : R) * z = y ∧ LeftPrimitive S z := by
    intro p
    induction p using hw.induction with
    | h p ih =>
      intro y hpy hy
      by_cases hp : LeftPrimitive S y
      · exact ⟨1, y, one_mul y, hp⟩
      change ¬ ∀ (s : S) (z : R), (s : R) * z = y → IsUnit s at hp
      push Not at hp
      obtain ⟨s, z, hs, hsu⟩ := hp
      have hz : z ≠ 0 := by
        intro he
        apply hy
        simpa [he] using hs.symm
      have hlt : p < Submodule.span R {z} := by
        rw [← hpy]
        apply lt_of_le_not_ge
        · apply Submodule.span_le.mpr
          intro w hw'
          have he : w = y := by simpa using hw'
          subst w
          exact Submodule.mem_span_singleton.mpr ⟨(s : R), hs⟩
        · intro hle
          have hm : z ∈ Submodule.span R {y} :=
            hle (Submodule.subset_span (by simp))
          obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hm
          change b * y = z at hb
          have hba : b * (s : R) = 1 := by
            apply mul_right_cancel₀ hz
            rw [mul_assoc, hs, hb, one_mul]
          exact hsu (hreflect s (oma41645_units hba).2)
      obtain ⟨t, w, htw, hpw⟩ := ih (Submodule.span R {z}) hlt z rfl hz
      refine ⟨s * t, w, ?_, hpw⟩
      change ((s : R) * (t : R)) * w = y
      rw [mul_assoc, htw, hs]
  exact aux (Submodule.span R {x}) x rfl hx

lemma oma41645_covers {R : Type*} [Ring R] (S : Subring R)
    (h : ∀ x : R, x ≠ 0 → FactorsUniquely S x) : CoversIntersections S := by
  intro s t x hx hs ht
  obtain ⟨y, hy⟩ := hs
  obtain ⟨z, hz⟩ := ht
  have hy0 : y ≠ 0 := by
    intro he
    exact hx (by simpa [he] using hy)
  have hz0 : z ≠ 0 := by
    intro he
    exact hx (by simpa [he] using hz)
  obtain ⟨a, p, hap, hp⟩ := (h y hy0).1
  obtain ⟨b, q, hbq, hq⟩ := (h z hz0).1
  have ha : ((s * a : S) : R) * p = x := by
    change ((s : R) * (a : R)) * p = x
    rw [mul_assoc, hap, ← hy]
  have hb : ((t * b : S) : R) * q = x := by
    change ((t : R) * (b : R)) * q = x
    rw [mul_assoc, hbq, ← hz]
  obtain ⟨u, hu, _⟩ := (h x hx).2 (s * a) (t * b) p q ha hb hp hq
  exact ⟨t * b, ⟨a * (u : S), by rw [hu, mul_assoc]⟩, ⟨b, rfl⟩, ⟨q, hb.symm⟩⟩

lemma oma41645_unique {R : Type*} [Ring R] [IsDomain R] (S : Subring R)
    (hc : CoversIntersections S) {x : R} (hx : x ≠ 0) :
    ∀ (s t : S) (y z : R), (s : R) * y = x → (t : R) * z = x →
      LeftPrimitive S y → LeftPrimitive S z →
        ∃ u : Sˣ, t = s * (u : S) ∧ y = ((u : S) : R) * z := by
  intro s t y z hs ht hy hz
  have hs0 : (s : R) ≠ 0 := by
    intro he
    exact hx (by simpa [he] using hs.symm)
  have ht0 : (t : R) ≠ 0 := by
    intro he
    exact hx (by simpa [he] using ht.symm)
  obtain ⟨v, ⟨a, ha⟩, ⟨b, hb⟩, ⟨w, hw⟩⟩ := hc s t x hx ⟨y, hs.symm⟩ ⟨z, ht.symm⟩
  have hay : (a : R) * w = y := by
    apply mul_left_cancel₀ hs0
    rw [← mul_assoc, ← Subring.coe_mul, ← ha, ← hw, hs]
  have hbz : (b : R) * w = z := by
    apply mul_left_cancel₀ ht0
    rw [← mul_assoc, ← Subring.coe_mul, ← hb, ← hw, ht]
  obtain ⟨ua, hua⟩ := hy a w hay
  obtain ⟨ub, hub⟩ := hz b w hbz
  let u : Sˣ := ua * ub⁻¹
  have hu : t = s * (u : S) := by
    change t = s * ((ua : S) * (↑ub⁻¹ : S))
    rw [hua, ← mul_assoc, ← ha, hb, mul_assoc, ← hub, ub.mul_inv, mul_one]
  refine ⟨u, hu, mul_left_cancel₀ hs0 ?_⟩
  rw [← mul_assoc, ← Subring.coe_mul, ← hu, hs, ht]

lemma oma41645_top {R : Type*} [Ring R] [IsDomain R]
    (x : R) : FactorsUniquely (⊤ : Subring R) x := by
  refine ⟨⟨⟨x, by simp⟩, 1, mul_one x, ?_⟩, ?_⟩
  · intro s y h
    let a : (⊤ : Subring R) := ⟨y, by simp⟩
    have hh : s * a = 1 := Subtype.ext h
    exact (oma41645_units hh).1
  · intro s t y z hs ht hy hz
    let a : (⊤ : Subring R) := ⟨y, by simp⟩
    let b : (⊤ : Subring R) := ⟨z, by simp⟩
    obtain ⟨ua, hua⟩ := hy a 1 (mul_one y)
    obtain ⟨ub, hub⟩ := hz b 1 (mul_one z)
    let u : (⊤ : Subring R)ˣ := ua * ub⁻¹
    have hst : s * a = t * b := Subtype.ext (hs.trans ht.symm)
    have hu : (u : (⊤ : Subring R)) * b = a := by
      change ((ua : (⊤ : Subring R)) * ↑ub⁻¹) * b = a
      rw [mul_assoc, ← hub, ub.inv_mul, mul_one, hua]
    refine ⟨u, ?_, ?_⟩
    · calc
        t = t * b * (↑ub⁻¹ : (⊤ : Subring R)) := by
          rw [mul_assoc, ← hub, ub.mul_inv, mul_one]
        _ = s * a * (↑ub⁻¹ : (⊤ : Subring R)) := by rw [hst]
        _ = s * (u : (⊤ : Subring R)) := by
          change s * a * (↑ub⁻¹ : (⊤ : Subring R)) = s * ((ua : (⊤ : Subring R)) * ↑ub⁻¹)
          rw [hua, mul_assoc]
    · exact congrArg (fun v : (⊤ : Subring R) => (v : R)) hu.symm

theorem OMA.solution : type_of% @OMA.S_mo_41645.main := by
  intro R _ _ _ S _
  constructor
  · constructor
    · intro h
      obtain ⟨s, y, _, hy⟩ := (h 1 one_ne_zero).1
      exact ⟨oma41645_reflect S hy, oma41645_covers S h⟩
    · rintro ⟨hreflect, hcover⟩ x hx
      exact ⟨oma41645_exists S hreflect x hx, oma41645_unique S hcover hx⟩
  · constructor
    · intro h
      obtain ⟨s, y, _, hy⟩ := (h 1).1
      have h1 := oma41645_primitive_one S (oma41645_reflect S hy)
      apply top_unique
      intro x _
      obtain ⟨t, z, ht, hz⟩ := (h x).1
      obtain ⟨u, _, hu⟩ := (h 0).2 0 0 z 1 (zero_mul z) (zero_mul 1) hz h1
      rw [mul_one] at hu
      rw [← ht, hu]
      exact S.mul_mem t.property (u : S).property
    · rintro rfl
      exact oma41645_top
