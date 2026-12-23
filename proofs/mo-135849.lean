import OMAStatements.S_mo_135849

section

private noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma two_mul_phi : 2 * phi = 1 + Real.sqrt 5 := by
  unfold phi
  ring

private lemma irrational_sqrt5 : Irrational (Real.sqrt 5) := by
  have h : ¬ IsSquare (5 : ℕ) := by
    rintro ⟨k, hk⟩
    have hk3 : k < 3 := by nlinarith
    interval_cases k <;> omega
  simpa using irrational_sqrt_natCast_iff.mpr h

private lemma phi_rep_unique {a₁ b₁ a₂ b₂ : ℤ}
    (h : (a₁ : ℝ) + (b₁ : ℝ) * phi = (a₂ : ℝ) + (b₂ : ℝ) * phi) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    by_contra hne
    have hne' : ((b₁ - b₂ : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr hne
    have hsqrt : Real.sqrt 5 = -((2 * (a₁ - a₂) + (b₁ - b₂) : ℤ) : ℝ) / ((b₁ - b₂ : ℤ) : ℝ) := by
      unfold phi at h
      field_simp [hne']
      push_cast
      linarith
    have hrat : ∃ q : ℚ, (q : ℝ) = Real.sqrt 5 := by
      refine ⟨-(2 * (a₁ - a₂) + (b₁ - b₂) : ℚ) / (b₁ - b₂ : ℚ), ?_⟩
      push_cast at hsqrt ⊢
      exact hsqrt.symm
    exact irrational_sqrt5 hrat
  subst hb
  have ha : (a₁ : ℝ) = (a₂ : ℝ) := by linarith
  exact ⟨by exact_mod_cast ha, rfl⟩

private noncomputable def ringM : Subring ℝ where
  carrier := {x | ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * phi}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c + b * d, a * d + b * c + b * d, ?_⟩
    push_cast
    have hsq := phi_sq
    calc ((a : ℝ) + (b : ℝ) * phi) * ((c : ℝ) + (d : ℝ) * phi)
        = (a : ℝ) * c + ((a : ℝ) * d + (b : ℝ) * c) * phi + (b : ℝ) * d * phi ^ 2 := by ring
      _ = (a : ℝ) * c + ((a : ℝ) * d + (b : ℝ) * c) * phi + (b : ℝ) * d * (phi + 1) := by rw [hsq]
      _ = (a : ℝ) * c + (b : ℝ) * d + ((a : ℝ) * d + (b : ℝ) * c + (b : ℝ) * d) * phi := by ring
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a + c, b + d, ?_⟩
    push_cast
    ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    push_cast
    ring

private noncomputable def ringN : Subring ℝ where
  carrier := {x | ∃ a b : ℤ, x = (a : ℝ) + (2 * b : ℝ) * phi}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c + 4 * b * d, a * d + b * c + 2 * b * d, ?_⟩
    push_cast
    have hsq := phi_sq
    calc ((a : ℝ) + 2 * (b : ℝ) * phi) * ((c : ℝ) + 2 * (d : ℝ) * phi)
        = (a : ℝ) * c + 2 * ((a : ℝ) * d + (b : ℝ) * c) * phi + 4 * (b : ℝ) * d * phi ^ 2 := by ring
      _ = (a : ℝ) * c + 2 * ((a : ℝ) * d + (b : ℝ) * c) * phi + 4 * (b : ℝ) * d * (phi + 1) := by rw [hsq]
      _ = (a : ℝ) * c + 4 * (b : ℝ) * d + 2 * ((a : ℝ) * d + (b : ℝ) * c + 2 * (b : ℝ) * d) * phi := by ring
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a + c, b + d, ?_⟩
    push_cast
    ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    push_cast
    ring

private lemma closure_phi_eq : Subring.closure {phi} = ringM := by
  apply le_antisymm
  · rw [Subring.closure_le]
    rintro x rfl
    exact ⟨0, 1, by simp⟩
  · rintro x ⟨a, b, rfl⟩
    have hphi : phi ∈ Subring.closure {phi} := Subring.subset_closure rfl
    exact Subring.add_mem _ (intCast_mem _ a)
      (Subring.mul_mem _ (intCast_mem _ b) hphi)

private lemma closure_two_phi_eq : Subring.closure {1 + Real.sqrt 5} = ringN := by
  apply le_antisymm
  · rw [Subring.closure_le]
    rintro x rfl
    refine ⟨0, 1, ?_⟩
    have h2 := two_mul_phi
    push_cast
    linarith
  · rintro x ⟨a, b, rfl⟩
    have h2phi : 1 + Real.sqrt 5 ∈ Subring.closure {1 + Real.sqrt 5} := Subring.subset_closure rfl
    have heq : (a : ℝ) + (2 * b : ℝ) * phi = (a : ℝ) + (b : ℝ) * (1 + Real.sqrt 5) := by
      rw [← two_mul_phi]
      ring
    rw [heq]
    exact Subring.add_mem _ (intCast_mem _ a)
      (Subring.mul_mem _ (intCast_mem _ b) h2phi)

theorem OMA.solution : type_of% @OMA.S_mo_135849.main := by
  dsimp only
  change Subring.closure {1 + Real.sqrt 5} ≤ Subring.closure {phi} ∧
    AddSubgroup.relIndex (Subring.closure {1 + Real.sqrt 5}).toAddSubgroup
      (Subring.closure {phi}).toAddSubgroup = 2
  rw [closure_phi_eq, closure_two_phi_eq]
  have hle : ringN ≤ ringM := by
    rintro x ⟨a, b, rfl⟩
    exact ⟨a, 2 * b, by push_cast; ring⟩
  refine ⟨hle, ?_⟩
  let bCoeff : ringM → ℤ := fun x => (x.2.choose_spec).choose
  have hbCoeff : ∀ x : ringM, (x : ℝ) = (x.2.choose : ℝ) + (bCoeff x : ℝ) * phi :=
    fun x => (x.2.choose_spec).choose_spec
  let f : ringM.toAddSubgroup →+ ZMod 2 :=
    { toFun := fun x => (bCoeff x : ZMod 2)
      map_zero' := by
        have h0 : (0 : ℝ) = ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * phi := by simp
        have h1 := hbCoeff 0
        have hu := phi_rep_unique (h1.symm.trans h0)
        simp [hu.2]
      map_add' := by
        intro x y
        have hx := hbCoeff x
        have hy := hbCoeff y
        have hxy := hbCoeff (x + y)
        have hsum : ((x + y : ringM.toAddSubgroup) : ℝ) =
            ((x.2.choose + y.2.choose : ℤ) : ℝ) + ((bCoeff x + bCoeff y : ℤ) : ℝ) * phi := by
          push_cast
          change (x : ℝ) + (y : ℝ) = _
          linarith
        have hu := phi_rep_unique (hxy.symm.trans hsum)
        rw [hu.2]
        push_cast
        rfl }
  have hsurj : Function.Surjective f := by
    intro z
    fin_cases z
    · exact ⟨0, map_zero f⟩
    · refine ⟨⟨phi, ⟨0, 1, by simp⟩⟩, ?_⟩
      have h1 := hbCoeff ⟨phi, ⟨0, 1, by simp⟩⟩
      have h2 : phi = ((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * phi := by simp
      have hu := phi_rep_unique (h1.symm.trans h2)
      change (bCoeff ⟨phi, ⟨0, 1, by simp⟩⟩ : ZMod 2) = 1
      rw [hu.2]
      simp
  have hker : f.ker = ringN.toAddSubgroup.addSubgroupOf ringM.toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    constructor
    · intro hfx
      have hdiv : (2 : ℤ) ∣ bCoeff x := by
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (bCoeff x) 2).mp hfx
      rcases hdiv with ⟨k, hk⟩
      refine ⟨x.2.choose, k, ?_⟩
      have hx := hbCoeff x
      rw [hk] at hx
      push_cast at hx ⊢
      exact hx
    · rintro ⟨a, k, hx⟩
      have hx' := hbCoeff x
      have hu := phi_rep_unique (hx'.symm.trans (by push_cast; linarith : (x : ℝ) = (a : ℝ) + ((2 * k : ℤ) : ℝ) * phi))
      change (bCoeff x : ZMod 2) = 0
      rw [hu.2]
      simp [show (2 : ZMod 2) = 0 by rfl]
  rw [AddSubgroup.relIndex, ← hker]
  have hcard : Nat.card (ringM.toAddSubgroup ⧸ f.ker) = Nat.card (ZMod 2) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj).toEquiv
  rw [AddSubgroup.index_eq_card, hcard]
  simp

end
