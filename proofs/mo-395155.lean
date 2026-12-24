import OMAStatements.S_mo_395155

-- The off-diagonal slice also appears in https://github.com/lefttosolve2/open-math-agents/pull/244868.
noncomputable section
namespace CommutingPairSlice

open AlgebraicGeometry CategoryTheory TopologicalSpace PrimeSpectrum MvPolynomial OMA.S_mo_395155
open scoped AlgebraicGeometry

abbrev Plane := MvPolynomial (Fin 2) ℂ
abbrev x : Plane := X 0
abbrev y : Plane := X 1
abbrev planeScheme := Spec (CommRingCat.of Plane)
abbrev slice : Matrix (Fin 2) (Fin 2) Plane := !![0, x; y, 0]

def entry : Bool × Fin 2 × Fin 2 → Plane :=
  fun ⟨b, i, j⟩ => if b then slice i j else (1 : Matrix (Fin 2) (Fin 2) Plane) i j

def specialize : Coord 2 →+* Plane :=
  let f := (MvPolynomial.aeval (entry)).toRingHom
  Ideal.Quotient.lift _ f (by
    change commutingIdeal 2 ≤ RingHom.ker f
    apply (RingHom.ker_isPrime f).isRadical.radical_le_iff.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    fin_cases i <;> fin_cases j <;>
      simp [RingHom.mem_ker, f, genericMatrix, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_two, entry, slice])

theorem specialize_product (i j : Fin 2) :
    specialize (productMatrix 2 i j) = slice i j := by
  fin_cases i <;> fin_cases j <;>
    simp [specialize, productMatrix, genericMatrix, Matrix.mul_apply, Fin.sum_univ_two, entry, slice]

theorem specialize_cyclicDet (w : Fin 2 → Coord 2) :
    specialize (cyclicDet 2 w) =
      y * specialize (w 0)^2 - x * specialize (w 1)^2 := by
  unfold cyclicDet
  rw [Matrix.det_fin_two (fun i j : Fin 2 => ((productMatrix 2 ^ (j : ℕ)).mulVec w) i)]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, specialize_product, slice]
  ring

theorem specializes_regular_iff (P : PrimeSpectrum Plane) :
    comap specialize P ∈ regularLocus 2 ↔ x ∉ P.asIdeal ∨ y ∉ P.asIdeal := by
  classical
  simp only [regularLocus, Opens.mem_iSup, mem_basicOpen,
    comap_asIdeal, Ideal.mem_comap, specialize_cyclicDet]
  constructor
  · rintro ⟨w, hw⟩
    by_contra! h
    exact hw (P.asIdeal.sub_mem (P.asIdeal.mul_mem_right _ h.2) (P.asIdeal.mul_mem_right _ h.1))
  · rintro (hx | hy)
    · exact ⟨![0,1], by simpa using hx⟩
    · exact ⟨![1,0], by simpa using hy⟩

def punctured : planeScheme.Opens := basicOpen x ⊔ basicOpen y

theorem main_of_punctured (hn : ¬ IsAffineOpen (X := planeScheme) punctured) :
    type_of% @OMA.S_mo_395155.main := by
  intro h
  let g := Spec.map (CommRingCat.ofHom specialize)
  apply hn
  have he : g ⁻¹ᵁ regularLocus 2 = punctured := by
    ext P
    exact specializes_regular_iff P
  rw [← he]
  exact (h 2 (by decide)).preimage g

abbrev globalAt (U : planeScheme.Opens) := (Spec.structureSheaf Plane).obj.obj (.op U)

local instance sectionsAlg (U : planeScheme.Opens) : Algebra Plane (globalAt U) :=
  StructureSheaf.openAlgebra Plane (.op U)

theorem basic_nonempty (x : Plane) (hx : x ≠ 0) :
    Nonempty (basicOpen x) :=
  ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa [mem_basicOpen] using hx⟩⟩

theorem clear_denominator (U : planeScheme.Opens) (x : Plane) (hx : x ≠ 0)
    (hle : basicOpen x ≤ U) (s : globalAt U) :
    ∃ n : ℕ, ∃ a : Plane, s * algebraMap Plane (globalAt U) x ^ n = algebraMap _ _ a := by
  let D : planeScheme.Opens := basicOpen x
  haveI : Nonempty D := basic_nonempty x hx
  let i : D ⟶ U := homOfLE hle
  let res : globalAt U →+* globalAt D := (planeScheme.presheaf.map i.op).hom
  obtain ⟨n,a,h⟩ := @IsLocalization.Away.surj Plane _ (globalAt D) _ (sectionsAlg D) x (StructureSheaf.IsLocalization.to_basicOpen Plane x) (res s)
  have hi : Function.Injective res := map_injective_of_isIntegral planeScheme i
  refine ⟨n, a, hi ?_⟩
  rw [map_mul, map_pow]
  exact h

local instance punctured_nonempty : Nonempty punctured := by
  let ⟨P,hP⟩ := (basic_nonempty x (X_ne_zero 0)).some
  exact ⟨⟨P, Or.inl hP⟩⟩

theorem injective_sections (U : planeScheme.Opens) [Nonempty U] :
    Function.Injective (algebraMap Plane (globalAt U)) := by
  exact (map_injective_of_isIntegral planeScheme (homOfLE (show U ≤ ⊤ from le_top))).comp
    (StructureSheaf.algebraMap_obj_top_bijective (R := Plane)).1

theorem surjective_sections :
    Function.Surjective (algebraMap Plane (globalAt punctured)) := by
  let f := algebraMap Plane (globalAt punctured)
  have hx : x ≠ 0 := X_ne_zero _
  have hy : y ≠ 0 := X_ne_zero _
  haveI : IsDomain (globalAt punctured) := IsIntegral.component_integral (X := planeScheme) punctured
  have hf := injective_sections punctured
  have hxy : IsRelPrime x y := by
    apply (X_prime (R := ℂ) (i := (0 : Fin 2))).irreducible.isRelPrime_iff_not_dvd.mpr
    simp [y, X_dvd_X]
  intro s
  obtain ⟨n,a,ha⟩ := clear_denominator punctured x hx le_sup_left s
  obtain ⟨m,b,hb⟩ := clear_denominator punctured y hy le_sup_right s
  change s * f x ^ n = f a at ha
  change s * f y ^ m = f b at hb
  have he : a * y^m = b * x^n := by
    apply hf
    change f _ = f _
    simp only [map_mul, map_pow, ← ha, ← hb]
    ring
  have hd : x^n ∣ a * y^m := he ▸ dvd_mul_left _ _
  obtain ⟨t, ht⟩ := (hxy.pow_left.pow_right : IsRelPrime (x^n) (y^m)).dvd_of_dvd_mul_right hd
  refine ⟨t, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero n (show f x ≠ 0 from (map_ne_zero_iff f hf).mpr hx))
  rw [ha, ht, map_mul, map_pow]
  exact mul_comm _ _

theorem punctured_ne_top : punctured ≠ ⊤ := by
  let ev : Plane →+* ℂ := MvPolynomial.eval fun _ => 0
  let o : PrimeSpectrum Plane := ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩
  intro h
  have ho : o ∈ punctured := h ▸ (show o ∈ (⊤ : planeScheme.Opens) from trivial)
  change x ∉ RingHom.ker ev ∨ y ∉ RingHom.ker ev at ho
  simpa [x, y, RingHom.mem_ker, ev] using ho

theorem punctured_not_affine : ¬ IsAffineOpen (X := planeScheme) punctured := by
  intro h
  let i : punctured ⟶ (⊤ : planeScheme.Opens) := homOfLE le_top
  let res := planeScheme.presheaf.map i.op
  haveI : IsIso res := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨map_injective_of_isIntegral planeScheme i, fun s => by
      obtain ⟨a, ha⟩ := surjective_sections s
      exact ⟨algebraMap Plane (globalAt ⊤) a, ha⟩⟩
  have he := (isAffineOpen_top planeScheme).map_fromSpec h i.op
  haveI : IsIso h.fromSpec := by
    change Spec.map res ≫ _ = _ at he
    rw [← he, IsAffineOpen.fromSpec_top]
    infer_instance
  exact punctured_ne_top (h.opensRange_fromSpec.symm.trans (Scheme.Hom.opensRange_of_isIso _))

end CommutingPairSlice

theorem OMA.solution : type_of% @OMA.S_mo_395155.main :=
  CommutingPairSlice.main_of_punctured CommutingPairSlice.punctured_not_affine

