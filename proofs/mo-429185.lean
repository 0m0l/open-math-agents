import OMAStatements.S_mo_429185

open OMA.S_mo_429185

lemma OMA.two_zpow_eq_one (F : Type*) [Field F] [CharZero F] (z : ℤ) :
    (2 : F) ^ z = 1 ↔ z = 0 := by
  constructor
  · intro h
    have hq : (2 : ℚ) ^ z = 1 := by
      apply (Rat.castHom F).injective
      simpa only [map_zpow₀, map_ofNat, map_one] using h
    exact (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℚ) ≤ 2)
      (by norm_num : (2 : ℚ) ≠ 1)).mp hq
  · rintro rfl
    simp

lemma OMA.integral_dual {D : Type*} [AddCommGroup D] (f : D →ₗ[ℤ] ℚ)
    (hf : ∀ x, ∃ z : ℤ, (z : ℚ) = f x) :
    ∃ g : Module.Dual ℤ D, ∀ x, (g x : ℚ) = f x := by
  choose g hg using hf
  let h : D →+ ℤ :=
    { toFun := g
      map_zero' := by
        apply Int.cast_injective (α := ℚ)
        simpa using hg 0
      map_add' := by
        intro x y
        apply Int.cast_injective (α := ℚ)
        simp only [Int.cast_add, hg, map_add] }
  exact ⟨h.toIntLinearMap, hg⟩

lemma OMA.square_of_restrict_zero (F : Type*) [Field F] [CharZero F] {L Q : Type*}
    [AddCommGroup L] [AddCommGroup Q] (r : L →+ Q) (v : L) (a : L → ℤ)
    (P : Prop) (hv : r v = 0) (hP : (∀ m, a m = 0) ↔ P) :
    leftSquare F r v a P := by
  classical
  let R := AddMonoidAlgebra F L
  let T := AddMonoidAlgebra F Q
  let b : R := 1 + AddMonoidAlgebra.single v 1
  let S := Localization.Away b
  let j : R →+* S := algebraMap R S
  let g : R →+* T := AddMonoidAlgebra.mapDomainRingHom F r
  have hg (m : L) (c : F) : g (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (r m) c := AddMonoidAlgebra.mapDomain_single
  have hg1 : g (AddMonoidAlgebra.single v 1) = 1 := by
    rw [hg, hv]
    rfl
  let w : Fˣ := Units.mk0 2 (by norm_num)
  let t : Tˣ := Units.map (algebraMap F T).toMonoidHom w
  have ht : (t : T) = 2 := by
    change (algebraMap F T) (2 : F) = 2
    exact map_ofNat _ _
  have hgb : g b = 2 := by
    change g (1 + AddMonoidAlgebra.single v 1) = 2
    rw [map_add, map_one, hg1, one_add_one_eq_two]
  have hunit : IsUnit (g b) := ⟨t, ht.trans hgb.symm⟩
  let ρ : S →+* T := IsLocalization.Away.lift b hunit
  have hρ (m : R) : ρ (j m) = g m := IsLocalization.Away.lift_eq b hunit m
  obtain ⟨u, hu⟩ : IsUnit (j b) := IsLocalization.Away.algebraMap_isUnit b
  have hut : Units.map ρ.toMonoidHom u = t := by
    apply Units.ext
    change ρ (u : S) = (t : T)
    rw [hu, hρ, hgb, ht]
  have hpower (z : ℤ) : ρ ((u ^ z : Sˣ) : S) =
      AddMonoidAlgebra.single 0 ((2 : F) ^ z) := by
    change ((Units.map ρ.toMonoidHom (u ^ z) : Tˣ) : T) = _
    rw [map_zpow, hut]
    change ((Units.map (algebraMap F T).toMonoidHom w ^ z : Tˣ) : T) = _
    rw [← map_zpow]
    change (algebraMap F T) ((w ^ z : Fˣ) : F) = _
    rw [Units.val_zpow_eq_zpow_val]
    rfl
  dsimp only [leftSquare]
  refine ⟨u, ρ, hu, fun m c => (hρ _).trans (hg m c), (hρ _).trans hg1, ?_⟩
  have hmut (m : L) : ρ (j (AddMonoidAlgebra.single m 1) * ((u ^ a m : Sˣ) : S)) =
      AddMonoidAlgebra.single (r m) ((2 : F) ^ a m) := by
    rw [map_mul, hρ, hg, hpower, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  refine ⟨hmut, ?_⟩
  change (∀ m : L, ρ (j (AddMonoidAlgebra.single m 1) * ((u ^ a m : Sˣ) : S)) =
    AddMonoidAlgebra.single (r m) 1) ↔ P
  simp only [hmut]
  refine Iff.trans ?_ hP
  constructor
  · intro h m
    apply (OMA.two_zpow_eq_one F _).mp
    simpa using congrArg (fun x : T => x.coeff (r m)) (h m)
  · intro h m
    rw [h m, zpow_zero]

theorem OMA.solution : type_of% @OMA.S_mo_429185.main := by
  classical
  intro F _ _ I _ Iuf N _ U C e eu ec d hd _ heu hec B hsk hBC hBN k
  have he : e k.1 ∈ U := by
    rw [← heu k]
    exact (eu k).property
  have hdq : (d k.1 : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hd k.1))
  have hecU : (ec k.1 : N) ∈ U := by
    rw [hec]
    exact U.nsmul_mem he _
  let y : (U ⊓ C : Submodule ℤ N) := ⟨ec k.1, hecU, (ec k.1).property⟩
  obtain ⟨v, hv⟩ := OMA.integral_dual ((B (e k.1)).comp C.subtype) (by
    intro x
    exact hBC ⟨e k.1, he⟩ x)
  obtain ⟨aX, haX⟩ := OMA.integral_dual (B (ec k.1 : N)) (by
    intro n
    obtain ⟨z, hz⟩ := hBN n y
    refine ⟨-z, ?_⟩
    rw [Int.cast_neg, hz, hsk (ec k.1 : N) n])
  have hvc (x : C) : (v x : ℚ) = B (e k.1) (x : N) := hv x
  have hax (n : N) : (aX n : ℚ) = -B n (ec k.1 : N) := (haX n).trans (hsk _ _)
  refine ⟨v, aX, hvc, hax, ?_, ?_⟩
  · apply OMA.square_of_restrict_zero
    · apply LinearMap.ext
      intro x
      change v (x : C) = 0
      apply Int.cast_injective (α := ℚ)
      rw [hvc, Int.cast_zero]
      have hx := iInf_le (fun u : (U ⊓ C : Submodule ℤ N) =>
        LinearMap.ker ((B (u : N)).comp C.subtype)) y x.property
      have hz : B (ec k.1 : N) ((x : C) : N) = 0 := LinearMap.mem_ker.mp hx
      rw [hec, map_nsmul] at hz
      change d k.1 • B (e k.1) ((x : C) : N) = 0 at hz
      rw [nsmul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left hdq
    · simp only [iff_false, not_forall]
      exact ⟨ec.coord k.1, by simp⟩
  · apply OMA.square_of_restrict_zero
    · exact (Submodule.Quotient.mk_eq_zero U).mpr he
    · have hz (n : N) : aX n = 0 ↔ B n (e k.1) = 0 := by
        rw [← Int.cast_inj (α := ℚ), Int.cast_zero, hax, neg_eq_zero, hec,
          map_nsmul, nsmul_eq_mul]
        exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hdq, fun h => by rw [h, mul_zero]⟩
      exact forall_congr' hz
