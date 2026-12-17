import OMAStatements.S_mo_217681

open CategoryTheory MonoidalCategory Limits OMA.S_mo_217681

namespace OMA.P_mo_217681

section LinearTrace

variable {C : Type} [Category C] [Preadditive C] [Linear ℂ C]
variable {n : ℕ} (S : Fin n → C) (w : Fin n → ℝ)

/-- The weight of each multiplicity space contributes its weighted rank. -/
lemma weightedTrace_id (finite : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B)) (Y : C) :
    weightedTrace S w (𝟙 Y) = ∑ i, (w i : ℂ) * (Module.finrank ℂ (S i ⟶ Y) : ℂ) := by
  unfold weightedTrace
  congr 1
  funext i
  have := finite (S i) Y
  have h : Linear.rightComp ℂ (S i) (𝟙 Y) = LinearMap.id := by
    ext f
    simp
  rw [h, LinearMap.trace_id]

lemma weightedTrace_smul {Y : C} (a : ℂ) (f : Y ⟶ Y) :
    weightedTrace S w (a • f) = a * weightedTrace S w f := by
  unfold weightedTrace
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : Linear.rightComp ℂ (S i) (a • f) = a • Linear.rightComp ℂ (S i) f := by
    ext g
    simp
  rw [h, map_smul, smul_eq_mul]
  ring

lemma weightedTrace_cyclic (finite : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B))
    {Y Z : C} (f : Y ⟶ Z) (g : Z ⟶ Y) :
    weightedTrace S w (f ≫ g) = weightedTrace S w (g ≫ f) := by
  unfold weightedTrace
  apply Finset.sum_congr rfl
  intro i _
  have := finite (S i) Y
  have := finite (S i) Z
  have comp {A B E : C} (u : A ⟶ B) (v : B ⟶ E) :
      Linear.rightComp ℂ (S i) (u ≫ v) =
        (Linear.rightComp ℂ (S i) v).comp (Linear.rightComp ℂ (S i) u) := by
    ext k
    simp
  rw [comp, comp, LinearMap.trace_comp_comm']

lemma weightedTrace_conj (finite : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B))
    {Y Z : C} (e : Y ≅ Z) (f : Y ⟶ Y) :
    weightedTrace S w (e.inv ≫ f ≫ e.hom) = weightedTrace S w f := by
  rw [weightedTrace_cyclic S w finite e.inv (f ≫ e.hom)]
  simp

end LinearTrace

local instance {C : Type} [Category C] [Abelian C] : HasFiniteBiproducts C :=
  Abelian.hasFiniteBiproducts

section Semisimple

variable {C : Type} [Category C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
variable (c : SphericalFusion C)

lemma simple_trace (i : Fin c.count) :
    weightedTrace c.simple c.weight (𝟙 (c.simple i)) = (c.weight i : ℂ) := by
  rw [weightedTrace_id _ _ c.finiteHom]
  classical
  simp [c.simpleHom]

lemma unit_trace :
    weightedTrace c.simple c.weight (𝟙 (𝟙_ C)) = 1 := by
  have h := weightedTrace_conj c.simple c.weight c.finiteHom c.unitIso (𝟙 (c.simple c.unitIndex))
  simpa [simple_trace, c.unit_weight] using h

noncomputable def toBiproduct {n : ℕ} (S : Fin n → C) (Y : C) :
    (Y ⟶ ⨁ S) ≃ₗ[ℂ] (∀ k, Y ⟶ S k) where
  toFun f k := f ≫ biproduct.π S k
  invFun := biproduct.lift
  left_inv f := biproduct.hom_ext _ _ (by intro k; simp)
  right_inv f := by funext k; simp
  map_add' f g := by funext k; simp
  map_smul' a f := by funext k; simp

noncomputable def fromBiproduct {n : ℕ} (S : Fin n → C) (Y : C) :
    (⨁ S ⟶ Y) ≃ₗ[ℂ] (∀ k, S k ⟶ Y) where
  toFun f k := biproduct.ι S k ≫ f
  invFun := biproduct.desc
  left_inv f := biproduct.hom_ext' _ _ (by intro k; simp)
  right_inv f := by funext k; simp
  map_add' f g := by funext k; simp
  map_smul' a f := by funext k; simp

lemma simple_hom_symm (Y : C) (i : Fin c.count) :
    Module.finrank ℂ (c.simple i ⟶ Y) = Module.finrank ℂ (Y ⟶ c.simple i) := by
  classical
  obtain ⟨n, S, hs, ⟨e⟩⟩ := c.semisimple Y
  have : ∀ k, Module.Finite ℂ (c.simple i ⟶ S k) := fun k => c.finiteHom _ _
  have : ∀ k, Module.Finite ℂ (S k ⟶ c.simple i) := fun k => c.finiteHom _ _
  calc
    Module.finrank ℂ (c.simple i ⟶ Y) = Module.finrank ℂ (c.simple i ⟶ ⨁ S) :=
      (Linear.homCongr ℂ (Iso.refl _) e).finrank_eq
    _ = ∑ k, Module.finrank ℂ (c.simple i ⟶ S k) := by
      rw [(toBiproduct S (c.simple i)).finrank_eq, Module.finrank_pi_fintype]
    _ = ∑ k, Module.finrank ℂ (S k ⟶ c.simple i) := by
      apply Finset.sum_congr rfl
      intro k _
      obtain ⟨j, ⟨q⟩⟩ := (c.simple_complete _).mp (hs k)
      rw [(Linear.homCongr ℂ (Iso.refl _) q).finrank_eq,
        (Linear.homCongr ℂ q (Iso.refl _)).finrank_eq, c.simpleHom, c.simpleHom]
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h]
    _ = Module.finrank ℂ (⨁ S ⟶ c.simple i) := by
      rw [(fromBiproduct S (c.simple i)).finrank_eq, Module.finrank_pi_fintype]
    _ = Module.finrank ℂ (Y ⟶ c.simple i) :=
      (Linear.homCongr ℂ e.symm (Iso.refl _)).finrank_eq

lemma globalDim_ne_zero : globalDim c ≠ 0 := by
  have h : 1 ≤ ∑ i, c.weight i ^ 2 := by
    have hb := Finset.single_le_sum (f := fun i => c.weight i ^ 2)
      (s := Finset.univ) (fun i _ => sq_nonneg (c.weight i)) (Finset.mem_univ c.unitIndex)
    simpa [c.unit_weight] using hb
  have hne : (∑ i, c.weight i ^ 2) ≠ 0 := by linarith
  unfold globalDim
  exact_mod_cast hne

end Semisimple

section Transfer

variable {C D : Type} [Category C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [Category D] [Abelian D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D]
    {c : SphericalFusion C} {d : SphericalFusion D} (P : PivotalTensor c d)

/-- A pivotal tensor functor preserves dimensions by transporting the cup and cap. -/
lemma dim_map (X : C) :
    weightedTrace d.simple d.weight (𝟙 (P.F.obj X)) =
      weightedTrace c.simple c.weight (𝟙 X) := by
  let _ := P.monoidal
  let _ := P.linear
  have hC : c.cup X ≫ c.cap X =
      weightedTrace c.simple c.weight (𝟙 X) • 𝟙 (𝟙_ C) := by
    simpa using c.trace_pivotal X (𝟙 X)
  have hD : d.cup (P.F.obj X) ≫ d.cap (P.F.obj X) =
      weightedTrace d.simple d.weight (𝟙 (P.F.obj X)) • 𝟙 (𝟙_ D) := by
    simpa using d.trace_pivotal (P.F.obj X) (𝟙 (P.F.obj X))
  have h : d.cup (P.F.obj X) ≫ d.cap (P.F.obj X) =
      Functor.LaxMonoidal.ε P.F ≫ P.F.map (c.cup X ≫ c.cap X) ≫
        Functor.OplaxMonoidal.η P.F := by
    rw [← P.map_cup X]
    simp only [Category.assoc, P.map_cap X, Functor.Monoidal.δ_μ_assoc, Functor.map_comp]
  rw [hC, hD, Functor.map_smul, P.F.map_id] at h
  simp only [Category.id_comp, Linear.smul_comp, Linear.comp_smul, Functor.Monoidal.ε_η] at h
  simpa only [weightedTrace_smul, unit_trace, mul_one] using
    congrArg (weightedTrace d.simple d.weight) h

lemma map_close (X : C) (Y : D) (f : P.F.obj X ⊗ Y ⟶ P.F.obj X ⊗ Y) :
    P.R.map (closePair (d.cup (P.F.obj X)) (d.cap (P.F.obj X)) f) =
      closePair (c.cup X) (c.cap X) ((P.proj X Y).inv ≫ P.R.map f ≫ (P.proj X Y).hom) := by
  simp only [closePair, Functor.map_comp]
  rw [← P.proj_cap X Y, ← Category.assoc (P.R.map (d.dual (P.F.obj X) ◁ f)),
    P.proj_whisker X Y f]
  simp only [Category.assoc, reassoc_of% (P.proj_cup X Y)]

lemma trace_map_close (X : C) (Y : D) (f : P.F.obj X ⊗ Y ⟶ P.F.obj X ⊗ Y) :
    weightedTrace c.simple c.weight (P.R.map f) =
      weightedTrace c.simple c.weight
        (P.R.map (closePair (d.cup (P.F.obj X)) (d.cap (P.F.obj X)) f)) := by
  rw [map_close P X Y f, ← c.trace_close, weightedTrace_conj _ _ c.finiteHom]

/-- The adjoint trace and the target trace have the same normalization on free objects. -/
lemma trace_free (X : C) (f : P.F.obj X ⟶ P.F.obj X) :
    weightedTrace c.simple c.weight (P.R.map f) =
      weightedTrace c.simple c.weight (𝟙 (P.R.obj (𝟙_ D))) *
        weightedTrace d.simple d.weight f := by
  let h := (ρ_ (P.F.obj X)).hom ≫ f ≫ (ρ_ (P.F.obj X)).inv
  let q := closePair (d.cup (P.F.obj X)) (d.cap (P.F.obj X)) h
  obtain ⟨a, ha⟩ := d.unit_scalar q
  have ht : weightedTrace d.simple d.weight f = a := calc
    weightedTrace d.simple d.weight f = weightedTrace d.simple d.weight h :=
      (weightedTrace_conj d.simple d.weight d.finiteHom (ρ_ (P.F.obj X)).symm f).symm
    _ = weightedTrace d.simple d.weight q := d.trace_close _ _ h
    _ = a := by rw [ha, weightedTrace_smul, unit_trace, mul_one]
  rw [ht]
  calc
    weightedTrace c.simple c.weight (P.R.map f) =
        weightedTrace c.simple c.weight (P.R.map h) := by
      unfold h
      simp only [Functor.map_comp]
      exact (weightedTrace_conj c.simple c.weight c.finiteHom
        (P.R.mapIso (ρ_ (P.F.obj X)).symm) (P.R.map f)).symm
    _ = weightedTrace c.simple c.weight (P.R.map q) := trace_map_close P X _ h
    _ = _ := by
      let _ := P.rightLinear
      rw [ha, Functor.map_smul, P.R.map_id, weightedTrace_smul, mul_comm]

lemma trace_retract (hP : Dominant P) (Y : D) :
    weightedTrace c.simple c.weight (𝟙 (P.R.obj Y)) =
      weightedTrace c.simple c.weight (𝟙 (P.R.obj (𝟙_ D))) *
        weightedTrace d.simple d.weight (𝟙 Y) := by
  obtain ⟨X, i, p, hip⟩ := hP Y
  have hC : weightedTrace c.simple c.weight (P.R.map (p ≫ i)) =
      weightedTrace c.simple c.weight (𝟙 (P.R.obj Y)) := by
    simp only [Functor.map_comp]
    rw [weightedTrace_cyclic _ _ c.finiteHom, ← Functor.map_comp, hip, P.R.map_id]
  have hD : weightedTrace d.simple d.weight (p ≫ i) =
      weightedTrace d.simple d.weight (𝟙 Y) := by
    rw [weightedTrace_cyclic _ _ d.finiteHom, hip]
  rw [← hC, trace_free P X, hD]

noncomputable def coeff (j : Fin d.count) : ℂ :=
  ∑ i, (c.weight i : ℂ) * (Module.finrank ℂ (P.F.obj (c.simple i) ⟶ d.simple j) : ℂ)

lemma coeff_eq_trace (j : Fin d.count) :
    coeff P j = weightedTrace c.simple c.weight (𝟙 (P.R.obj (d.simple j))) := by
  rw [weightedTrace_id _ _ c.finiteHom]
  apply Finset.sum_congr rfl
  intro i _
  rw [(P.adj (c.simple i) (d.simple j)).finrank_eq]

lemma dim_image :
    globalDim c = ∑ j, (d.weight j : ℂ) * coeff P j := calc
  globalDim c =
      ∑ i, (c.weight i : ℂ) * weightedTrace d.simple d.weight (𝟙 (P.F.obj (c.simple i))) := by
    simp [globalDim, dim_map P, simple_trace, pow_two]
  _ = ∑ j, (d.weight j : ℂ) * coeff P j := by
    simp only [coeff, weightedTrace_id _ _ d.finiteHom, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [simple_hom_symm d]
    ring

lemma result (hP : Dominant P) (j : Fin d.count) :
    coeff P j = (globalDim c / globalDim d) * (d.weight j : ℂ) := by
  let a := weightedTrace c.simple c.weight (𝟙 (P.R.obj (𝟙_ D)))
  have hcoeff (k : Fin d.count) : coeff P k = a * (d.weight k : ℂ) := by
    rw [coeff_eq_trace, trace_retract P hP, simple_trace]
  have hg : globalDim c = a * globalDim d := calc
    globalDim c = ∑ k, (d.weight k : ℂ) * coeff P k := dim_image P
    _ = a * globalDim d := by
      simp only [hcoeff, globalDim, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
  rw [hcoeff, hg, mul_div_cancel_right₀ a (globalDim_ne_zero d)]

end Transfer

end OMA.P_mo_217681

theorem OMA.solution : type_of% @OMA.S_mo_217681.main := by
  intro C D _ _ _ _ _ _ _ _ _ _ _ _ _ _ c d P hP j
  exact OMA.P_mo_217681.result P hP j
