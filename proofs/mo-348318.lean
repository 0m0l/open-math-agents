import OMAStatements.S_mo_348318

open scoped NumberField nonZeroDivisors
open NumberField
open OMA.S_mo_348318

namespace OMA.X_mo_348318

theorem card_le_of_fibers {A B : Type*} [Finite A] [Finite B] (f : A → B) (n : ℕ)
    (h : ∀ b, Nat.card {a // f a = b} ≤ n) :
    Nat.card A ≤ Nat.card B * n := by
  classical
  let e (b : B) := Finite.equivFin {a // f a = b}
  let j (w : Σ b : B, {a // f a = b}) : B × Fin n :=
    (w.1, Fin.castLE (h w.1) (e w.1 w.2))
  have hji : Function.Injective j := by
    rintro ⟨b, a⟩ ⟨b', a'⟩ hh
    have hab : b = b' := congrArg Prod.fst hh
    subst b'
    have hval := congrArg (fun k : B × Fin n => k.2.val) hh
    have hsub : a = a' := (e b).injective (Fin.ext hval)
    cases hsub
    rfl
  let k (a : A) : Σ b : B, {a // f a = b} := ⟨f a, ⟨a, rfl⟩⟩
  have hki : Function.Injective k := fun _ _ hh => congrArg (fun w => w.2.1) hh
  simpa only [Nat.card_prod, Nat.card_fin] using
    Nat.card_le_card_of_injective (j ∘ k) (hji.comp hki)

def fixed {A : Type*} [Group A] (g : A →* A) : Subgroup A where
  carrier := {a | g a = a}
  one_mem' := map_one _
  mul_mem' := by
    intro a b ha hb
    change g a = a at ha
    change g b = b at hb
    change g (a * b) = a * b
    rw [map_mul, ha, hb]
  inv_mem' := by
    intro a ha
    change g a = a at ha
    change g a⁻¹ = a⁻¹
    rw [map_inv, ha]

def difference {A : Type*} [CommGroup A] (g : A →* A) : A →* A where
  toFun a := g a / a
  map_one' := by simp
  map_mul' a b := by simp [mul_div_mul_comm]

theorem difference_cubed {A : Type*} [CommGroup A] (g : A →* A)
    (hg : ∀ a, g (g (g a)) = a) (h3 : ∀ a : A, a ^ 3 = 1) (a : A) :
    difference g (difference g (difference g a)) = 1 := by
  have hrewrite :
      difference g (difference g (difference g a)) =
        g (g (g a)) * g a ^ 3 / ((g (g a)) ^ 3 * a) := by
    simp only [difference, MonoidHom.coe_mk, OneHom.coe_mk, map_div]
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, pow_succ]
  rw [hrewrite, hg, h3, h3, mul_one, one_mul, div_self']

universe u

/-- Bound the size of a group of exponent three using the three steps of the kernel filtration of the difference map. -/
theorem card_le_fixed_cubed {A : Type u} [CommGroup A] [Finite A] (g : A →* A)
    (hg : ∀ a, g (g (g a)) = a) (h3 : ∀ a : A, a ^ 3 = 1) :
    Nat.card A ≤ Nat.card (fixed g) ^ 3 := by
  classical
  let d := difference g
  have hk (a : A) : d a = 1 ↔ a ∈ fixed g := by
    change g a / a = 1 ↔ g a = a
    exact div_eq_one
  have hcard (B : Type u) [Finite B] (f : B → A) (hf : Function.Injective f) (b : A) :
      Nat.card {x // d (f x) = b} ≤ Nat.card (fixed g) := by
    by_cases hs : Nonempty {x // d (f x) = b}
    · let y := Classical.choice hs
      let j : {x // d (f x) = b} → fixed g := fun x =>
        ⟨f x.1 / f y.1, (hk _).mp (by rw [map_div, x.2, y.2, div_self'])⟩
      apply Nat.card_le_card_of_injective j
      intro x z h
      exact Subtype.ext (hf (div_left_injective (congrArg Subtype.val h)))
    · letI := not_nonempty_iff.mp hs
      simp
  let T : Subgroup A := (d.comp d).ker
  have hT (x : T) : d x.1 ∈ fixed g := by
    have hx : d (d x.1) = 1 := x.2
    exact (hk _).mp hx
  let u (x : T) : fixed g := ⟨d x.1, hT x⟩
  have hu (b : fixed g) : Nat.card {x // u x = b} ≤ Nat.card (fixed g) := by
    let j : {x // u x = b} → {x : T // d x.1 = b.1} := fun x =>
      ⟨x.1, congrArg Subtype.val x.2⟩
    exact (Nat.card_le_card_of_injective j (fun _ _ h => Subtype.ext (congrArg (fun y : {x : T // d x.1 = b.1} => y.1) h))).trans
      (hcard T Subtype.val Subtype.val_injective b.1)
  have hTc := card_le_of_fibers u (Nat.card (fixed g)) hu
  let v (a : A) : T := ⟨d a, difference_cubed g hg h3 a⟩
  have hv (b : T) : Nat.card {x // v x = b} ≤ Nat.card (fixed g) := by
    let j : {x // v x = b} → {x : A // d x = b.1} := fun x =>
      ⟨x.1, congrArg Subtype.val x.2⟩
    exact (Nat.card_le_card_of_injective j (fun _ _ h => Subtype.ext (congrArg (fun y : {x : A // d x = b.1} => y.1) h))).trans
      (hcard A id Function.injective_id b.1)
  calc
    Nat.card A ≤ Nat.card T * Nat.card (fixed g) := card_le_of_fibers v _ hv
    _ ≤ Nat.card (fixed g) ^ 3 := by
      simpa only [pow_succ, pow_zero, one_mul] using Nat.mul_le_mul_right (Nat.card (fixed g)) hTc

theorem base_isCyclotomic (l : ℕ) [NeZero (3 * l)] :
    IsCyclotomicExtension {3} ℚ (baseField 3 l) := by
  letI := CyclotomicField.isCyclotomicExtension (3 * l) ℚ
  have hl : 0 < 3 * l := NeZero.pos _
  have hz := @IsCyclotomicExtension.zeta_spec (3 * l) _ ℚ (CyclotomicField (3 * l) ℚ) _ _ _
    (CyclotomicField.isCyclotomicExtension (3 * l) ℚ)
  have hroot := hz.pow hl (Nat.mul_comm 3 l)
  exact hroot.intermediateField_adjoin_isCyclotomicExtension ℚ

set_option maxHeartbeats 600000 in
/-- Two fixed classes with the same norm residue differ by a class represented by a fixed ideal. -/
theorem card_fixed_quotient {I A C U V : Type*}
    [CommGroup I] [CommGroup A] [Group C] [CommGroup U] [CommGroup V] [Finite C]
    (q : I →* C) (principal : A →* I) (gI : I →* I) (gC : C →* C)
    (norm : A →* V) (uK : U →* V) (uL : U →* A)
    (hq : Function.Surjective q) (hp : principal.range = q.ker)
    (hqg : ∀ x, q (gI x) = gC (q x))
    (huL : ∀ z, principal (uL z) = 1)
    (hnU : ∀ z, norm (uL z) = uK (z ^ 3))
    (hunit : ∀ a i, principal a = difference gI i → ∃ z, norm a = uK z)
    (h90 : ∀ a, norm a = 1 → ∃ b : A, principal a = difference gI (principal b))
    (N : ℕ) (hN : Nat.card (Set.range (fun i : fixed gI => q i.1)) ≤ N)
    [Finite (U ⧸ (powMonoidHom (α := U) 3).range)] :
    Nat.card (fixed gC) ≤ Nat.card (U ⧸ (powMonoidHom (α := U) 3).range) * N := by
  classical
  have hqdiff (i : I) : q (difference gI i) = gC (q i) / q i := by
    change q (gI i / i) = gC (q i) / q i
    rw [map_div, hqg]
  choose lift hlift using fun c : fixed gC => hq c.1
  have hl (c : fixed gC) : difference gI (lift c) ∈ principal.range := by
    rw [hp, MonoidHom.mem_ker, hqdiff, hlift]
    change gC c.1 / c.1 = 1
    exact div_eq_one.mpr c.2
  choose gen hgen using hl
  choose val hval using fun c : fixed gC => hunit (gen c) (lift c) (hgen c)
  let Uq := U ⧸ (powMonoidHom (α := U) 3).range
  let f (c : fixed gC) : Uq := QuotientGroup.mk (val c)
  have hdiff {c c' : fixed gC} (he : f c = f c') :
      c.1 / c'.1 ∈ Set.range (fun i : fixed gI => q i.1) := by
    obtain ⟨z, hz⟩ := QuotientGroup.eq_iff_div_mem.mp he
    change z ^ 3 = val c / val c' at hz
    let a := gen c / gen c' / uL z
    have hnorm : norm a = 1 := by
      simp only [a, map_div, hval, hnU, hz, div_self']
    obtain ⟨b, hb⟩ := h90 a hnorm
    let J := lift c / lift c' / principal b
    have hJ : difference gI J = 1 := by
      have hb' : difference gI (principal b) = difference gI (lift c) / difference gI (lift c') := by
        rw [← hb, map_div, map_div, huL, div_one, hgen, hgen]
      simp only [J, map_div, hb', div_self']
    refine ⟨⟨J, div_eq_one.mp hJ⟩, ?_⟩
    have hbq : q (principal b) = 1 := by
      exact MonoidHom.mem_ker.mp (hp ▸ (show principal b ∈ principal.range from ⟨b, rfl⟩))
    simp [J, hbq, hlift]
  let S := Set.range (fun i : fixed gI => q i.1)
  have hcard (v : Uq) : Nat.card {c // f c = v} ≤ N := by
    by_cases hs : Nonempty {c // f c = v}
    · let y := Classical.choice hs
      let j : {c // f c = v} → S := fun x =>
        ⟨x.1.1 / y.1.1, hdiff (x.2.trans y.2.symm)⟩
      refine (Nat.card_le_card_of_injective j ?_).trans hN
      intro x z hj
      exact Subtype.ext (Subtype.ext (div_left_injective (congrArg (fun y : S => y.1) hj)))
    · letI := not_nonempty_iff.mp hs
      simp
  exact card_le_of_fibers f N hcard

section FieldActions

variable (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

abbrev FI := (FractionalIdeal (𝓞 L)⁰ L)ˣ

noncomputable def idealAction : (L ≃ₐ[K] L) →* MulAut (FI L) where
  toFun g :=
    Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv L L
      (RingOfIntegers.mapRingEquiv g.toRingEquiv)).toMulEquiv
  map_one' := by
    ext I : 2
    change FractionalIdeal.ringEquivOfRingEquiv _ _ _ _ = _
    rw [show RingOfIntegers.mapRingEquiv (1 : L ≃ₐ[K] L).toRingEquiv = RingEquiv.refl _ by rfl]
    rw [FractionalIdeal.ringEquivOfRingEquiv_refl]
    rfl
  map_mul' g h := by
    ext I : 2
    change FractionalIdeal.ringEquivOfRingEquiv _ _ _ _ = _
    have he : RingOfIntegers.mapRingEquiv (g * h).toRingEquiv =
        (RingOfIntegers.mapRingEquiv h.toRingEquiv).trans
          (RingOfIntegers.mapRingEquiv g.toRingEquiv) := by
      ext x
      rfl
    rw [he, FractionalIdeal.ringEquivOfRingEquiv_trans_apply L L L]
    rfl

theorem idealAction_principal (g : L ≃ₐ[K] L) (a : Lˣ) :
    idealAction K L g (toPrincipalIdeal (𝓞 L) L a) =
      toPrincipalIdeal (𝓞 L) L (Units.map g.toMonoidHom a) := by
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv _ _ _ _ = _
  rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal, FractionalIdeal.ringEquivOfRingEquiv_spanSingleton]
  congr 1
  have he : IsFractionRing.ringEquivOfRingEquiv
      (K := L) (L := L) (RingOfIntegers.mapRingEquiv g.toRingEquiv) = g.toRingEquiv := by
    apply RingEquiv.toRingHom_injective
    apply IsLocalization.ringHom_ext (𝓞 L)⁰
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply]
    change IsFractionRing.ringEquivOfRingEquiv _ (algebraMap (𝓞 L) L x) =
      g (algebraMap (𝓞 L) L x)
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl
  exact congrArg (fun e : L ≃+* L => e a) he

theorem exists_unit_of_principal_eq_one (a : Lˣ)
    (ha : toPrincipalIdeal (𝓞 L) L a = 1) :
    ∃ u : (𝓞 L)ˣ, Units.map (algebraMap (𝓞 L) L) u = a := by
  have hI := congrArg (fun i : FI L => (i : FractionalIdeal (𝓞 L)⁰ L)) ha
  rw [coe_toPrincipalIdeal, Units.val_one] at hI
  have haInt : (a : L) ∈ (1 : FractionalIdeal (𝓞 L)⁰ L) := hI ▸
      FractionalIdeal.mem_spanSingleton_self (𝓞 L)⁰ (a : L)
  have hIa : toPrincipalIdeal (𝓞 L) L a⁻¹ = 1 := by simp [ha]
  have hI' := congrArg (fun i : FI L => (i : FractionalIdeal (𝓞 L)⁰ L)) hIa
  rw [coe_toPrincipalIdeal, Units.val_one] at hI'
  have haInvInt : (↑(a⁻¹) : L) ∈ (1 : FractionalIdeal (𝓞 L)⁰ L) := hI' ▸
      FractionalIdeal.mem_spanSingleton_self (𝓞 L)⁰ (↑(a⁻¹) : L)
  rw [FractionalIdeal.mem_one_iff] at haInt haInvInt
  obtain ⟨u, hu⟩ := haInt
  obtain ⟨v, hv⟩ := haInvInt
  have huv : u * v = 1 := (IsFractionRing.injective (𝓞 L) L) (by rw [map_mul, hu, hv, Units.mul_inv, map_one])
  exact ⟨⟨u, v, huv, by rwa [mul_comm]⟩, Units.ext hu⟩

theorem principal_of_integer_unit (a : (𝓞 L)ˣ) :
    toPrincipalIdeal (𝓞 L) L (Units.map (algebraMap (𝓞 L) L) a) = 1 := by
  apply Units.ext
  rw [coe_toPrincipalIdeal, Units.val_one, Units.coe_map]
  change FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 L) L (a : 𝓞 L)) = 1
  rw [← FractionalIdeal.spanSingleton_one]
  apply FractionalIdeal.spanSingleton_eq_spanSingleton.mpr
  refine ⟨↑(a⁻¹), ?_⟩
  change algebraMap (𝓞 L) L (↑(a⁻¹) : 𝓞 L) * algebraMap (𝓞 L) L (a : 𝓞 L) = 1
  rw [← map_mul, Units.inv_mul, map_one]

variable [FiniteDimensional K L] [IsGalois K L]

noncomputable def fieldNorm : Lˣ →* Kˣ :=
  Units.map (Algebra.norm K)

noncomputable def upUnits : Kˣ →* Lˣ :=
  Units.map (algebraMap K L)

/-- The norm of a generator of an ideal quotient by its conjugate is an integral unit of the base field. -/
theorem norm_unit_of_difference (g : L ≃ₐ[K] L) (a : Lˣ) (i : FI L)
    (h : toPrincipalIdeal (𝓞 L) L a = difference (idealAction K L g).toMonoidHom i) :
    ∃ z : (𝓞 K)ˣ, fieldNorm K L a = Units.map (algebraMap (𝓞 K) K) z := by
  classical
  let e := idealAction K L
  let p := toPrincipalIdeal (𝓞 L) L
  have hnorm : upUnits K L (fieldNorm K L a) =
      ∏ g' : L ≃ₐ[K] L, Units.map g'.toMonoidHom a := by
    apply Units.ext
    simp [fieldNorm, upUnits, Algebra.norm_eq_prod_automorphisms]
  have hprod : (∏ g' : L ≃ₐ[K] L, e (g' * g) i) = ∏ g' : L ≃ₐ[K] L, e g' i :=
    Fintype.prod_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)
  have hone : p (upUnits K L (fieldNorm K L a)) = 1 := by
    rw [hnorm, map_prod]
    change (∏ g' : L ≃ₐ[K] L, toPrincipalIdeal (𝓞 L) L (Units.map g'.toMonoidHom a)) = 1
    simp_rw [← idealAction_principal K L]
    change (∏ g' : L ≃ₐ[K] L, e g' (p a)) = 1
    change p a = e g i / i at h
    simp_rw [h, map_div]
    rw [Finset.prod_div_distrib]
    simp_rw [← MulAut.mul_apply, ← map_mul]
    rw [hprod, div_self']
  obtain ⟨v, hv⟩ := exists_unit_of_principal_eq_one L _ hone
  let w := fieldNorm K L a
  have hv₁ := congrArg (fun x : Lˣ => (x : L)) hv
  have hv₂ := congrArg (fun x : Lˣ => (x⁻¹ : Lˣ).val) hv
  change algebraMap (𝓞 L) L ↑v = algebraMap K L ↑w at hv₁
  change algebraMap (𝓞 L) L (↑(v⁻¹) : 𝓞 L) = algebraMap K L (↑(w⁻¹) : K) at hv₂
  have hi₁ : IsIntegral ℤ (w : K) := (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
    (by rw [← hv₁]; exact (v : 𝓞 L).2)
  have hi₂ : IsIntegral ℤ (↑(w⁻¹) : K) := (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
    (by rw [← hv₂]; exact (↑(v⁻¹) : 𝓞 L).2)
  let x : 𝓞 K := ⟨_, hi₁⟩
  let y : 𝓞 K := ⟨_, hi₂⟩
  have hxy : x * y = 1 := Subtype.ext (Units.mul_inv w)
  exact ⟨⟨x, y, hxy, by rwa [mul_comm]⟩, rfl⟩

abbrev principalSubgroup (L : Type) [Field L] [NumberField L] :=
  (toPrincipalIdeal (𝓞 L) L).range

abbrev classes (L : Type) [Field L] [NumberField L] :=
  FI L ⧸ principalSubgroup L

noncomputable def classAction (g : L ≃ₐ[K] L) : classes L →* classes L :=
  QuotientGroup.map _ _ (idealAction K L g).toMonoidHom (by
    rintro _ ⟨a, rfl⟩
    change idealAction K L g (toPrincipalIdeal (𝓞 L) L a) ∈ principalSubgroup L
    rw [idealAction_principal]
    exact ⟨_, rfl⟩)

theorem unitLift_principal (a : (𝓞 K)ˣ) :
    toPrincipalIdeal (𝓞 L) L (upUnits K L (Units.map (algebraMap (𝓞 K) K) a)) = 1 := by
  have he : upUnits K L (Units.map (algebraMap (𝓞 K) K) a) =
      Units.map (algebraMap (𝓞 L) L) (Units.map (algebraMap (𝓞 K) (𝓞 L)).toMonoidHom a) := by
    apply Units.ext
    change algebraMap K L (algebraMap (𝓞 K) K (a : 𝓞 K)) =
      algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) (a : 𝓞 K))
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) K L, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L]
  rw [he, principal_of_integer_unit]

theorem norm_cubic_unit (hdegree : Module.finrank K L = 3) (a : (𝓞 K)ˣ) :
    fieldNorm K L (upUnits K L (Units.map (algebraMap (𝓞 K) K) a)) =
      Units.map (algebraMap (𝓞 K) K) (a ^ 3) := by
  apply Units.ext
  change Algebra.norm K (algebraMap K L (algebraMap (𝓞 K) K (a : 𝓞 K))) =
    algebraMap (𝓞 K) K (↑(a ^ 3) : 𝓞 K)
  rw [Algebra.norm_algebraMap, hdegree, Units.val_pow_eq_pow_val, map_pow]

theorem principal_diff_of_norm_one [IsCyclic (L ≃ₐ[K] L)] (g : L ≃ₐ[K] L)
    (hg : ∀ σ, σ ∈ Subgroup.zpowers g) (a : Lˣ) (ha : fieldNorm K L a = 1) :
    ∃ b : Lˣ, toPrincipalIdeal (𝓞 L) L a = difference (idealAction K L g).toMonoidHom
      (toPrincipalIdeal (𝓞 L) L b) := by
  have hna : Algebra.norm K (a : L) = 1 := congrArg Units.val ha
  obtain ⟨b, hb⟩ := groupCohomology.exists_div_of_norm_eq_one hg hna
  refine ⟨b⁻¹, ?_⟩
  change _ = idealAction K L g (toPrincipalIdeal (𝓞 L) L b⁻¹) /
    toPrincipalIdeal (𝓞 L) L b⁻¹
  rw [idealAction_principal, ← map_div]
  congr 1
  apply Units.ext
  rw [Units.val_div_eq_div_val, Units.coe_map]
  change (a : L) = g (↑(b⁻¹) : L) / (↑(b⁻¹) : L)
  rw [Units.val_inv_eq_inv_val, map_inv₀, inv_div_inv]
  exact hb.symm

set_option maxHeartbeats 500000 in
theorem fixed_class_bound [IsCyclic (L ≃ₐ[K] L)] (g : L ≃ₐ[K] L)
    (hg : ∀ σ, σ ∈ Subgroup.zpowers g) (hdegree : Module.finrank K L = 3)
    [Finite ((𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) 3).range)] (N : ℕ)
    (hN : Nat.card (Set.range fun i : fixed (idealAction K L g).toMonoidHom =>
      QuotientGroup.mk' (principalSubgroup L) i.1) ≤ N) :
    Nat.card (fixed (A := classes L) (classAction K L g)) ≤
      Nat.card ((𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) 3).range) * N := by
  letI : Finite (classes L) := Finite.of_equiv _ (ClassGroup.equiv (R := 𝓞 L) L).toEquiv
  let uK : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K)
  let q : FI L →* classes L := QuotientGroup.mk' (principalSubgroup L)
  let principal : Lˣ →* FI L := toPrincipalIdeal (𝓞 L) L
  let GI : FI L →* FI L := (idealAction K L g).toMonoidHom
  let GC : classes L →* classes L := classAction K L g
  let norm : Lˣ →* Kˣ := fieldNorm K L
  let uL : (𝓞 K)ˣ →* Lˣ := (upUnits K L).comp uK
  change Nat.card (fixed GC) ≤ _
  refine @card_fixed_quotient (FI L) Lˣ (classes L) (𝓞 K)ˣ Kˣ
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    q principal GI GC norm uK uL ?_ ?_ ?_ ?_ ?_ ?_ ?_ N ?_ inferInstance
  · exact QuotientGroup.mk'_surjective _
  · exact (QuotientGroup.ker_mk' (principalSubgroup L)).symm
  · intro i
    rfl
  · exact unitLift_principal K L
  · exact norm_cubic_unit K L hdegree
  · exact norm_unit_of_difference K L g
  · exact principal_diff_of_norm_one K L g hg
  · exact hN

set_option maxHeartbeats 350000 in
theorem card_torsion (hdegree : Module.finrank K L = 3)
    (N : ℕ)
    (hstrong : ∀ (g : L ≃ₐ[K] L), (∀ σ, σ ∈ Subgroup.zpowers g) →
      Nat.card (Set.range fun i : fixed (idealAction K L g).toMonoidHom =>
        QuotientGroup.mk' (principalSubgroup L) i.1) ≤ N) :
    torsionCard 3 L ≤
      (Nat.card ((𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) 3).range) * N) ^ 3 := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hgCard : Nat.card (L ≃ₐ[K] L) = 3 := (IsGalois.card_aut_eq_finrank K L).trans hdegree
  haveI : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card hgCard
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
  have hg3 : g ^ 3 = 1 := hgCard ▸ (pow_card_eq_one' (x := g))
  haveI : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  haveI : (powMonoidHom (α := (𝓞 K)ˣ) 3).range.FiniteIndex :=
    Subgroup.finiteIndex_range_powMonoidHom_of_fg _ (by decide)
  haveI : Finite ((𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) 3).range) :=
    Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  let E := ClassGroup.equiv (R := 𝓞 L) L
  haveI : Finite (classes L) := Finite.of_equiv _ E.toEquiv
  let q := QuotientGroup.mk' (principalSubgroup L)
  let gI := (idealAction K L g).toMonoidHom
  let gC := classAction K L g
  have hf := fixed_class_bound K L g hg hdegree N (hstrong g hg)
  let T := (powMonoidHom (α := classes L) 3).ker
  let gT : T →* T := (gC.comp T.subtype).codRestrict T (by
    rintro ⟨a, ha⟩
    change gC a ^ 3 = 1
    rw [← map_pow, show a ^ 3 = 1 from ha, map_one])
  have hgc (x : classes L) : gC (gC (gC x)) = x := by
    obtain ⟨i, rfl⟩ := QuotientGroup.mk'_surjective (principalSubgroup L) x
    change q (gI (gI (gI i))) = q i
    congr 1
    change ((idealAction K L g) ^ 3) i = i
    rw [← map_pow, hg3, map_one]
    rfl
  have hc := card_le_fixed_cubed (A := T) gT (fun ⟨x, hx⟩ => Subtype.ext (hgc x))
    (fun ⟨x, hx⟩ => Subtype.ext hx)
  have hsub : Nat.card (fixed (A := T) gT) ≤ Nat.card (fixed (A := classes L) gC) := by
    refine Nat.card_le_card_of_injective (fun t : fixed gT =>
      (⟨t.1.1, congrArg (fun x : T => x.1) t.2⟩ : fixed (A := classes L) gC)) ?_
    intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun x : fixed (A := classes L) gC => x.1) hab))
  let e : (powMonoidHom (α := ClassGroup (𝓞 L)) 3).ker ≃ T :=
    E.toEquiv.subtypeEquiv (fun x => by
      change x ^ 3 = 1 ↔ E x ^ 3 = 1
      rw [← map_pow, ← map_one E]
      exact E.injective.eq_iff.symm)
  change Nat.card (powMonoidHom (α := ClassGroup (𝓞 L)) 3).ker ≤ _
  rw [Nat.card_congr e]
  exact hc.trans (Nat.pow_le_pow_left ((hsub.trans hf)) 3)

end FieldActions

section IdealFactors

open IsDedekindDomain

variable (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

abbrev primes (K : Type) [Field K] := HeightOneSpectrum (𝓞 K)

noncomputable def primeUnit (P : primes L) : FI L :=
  FractionalIdeal.mk0 L ⟨P.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr P.ne_bot⟩

noncomputable def val (P : primes L) (I : FI L) : ℤ :=
  FractionalIdeal.count L P I.val

@[simp] theorem val_mul (P : primes L) (I J : FI L) :
    val L P (I * J) = val L P I + val L P J :=
  FractionalIdeal.count_mul L P I.ne_zero J.ne_zero

@[simp] theorem val_zpow (P : primes L) (I : FI L) (z : ℤ) :
    val L P (I ^ z) = z * val L P I := by
  rw [val, Units.val_zpow_eq_zpow_val, FractionalIdeal.count_zpow]
  rfl

theorem val_ext {I J : FI L} (h : ∀ P, val L P I = val L P J) : I = J := by
  apply Units.ext
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' L I.ne_zero,
      ← FractionalIdeal.finprod_heightOneSpectrum_factorization' L J.ne_zero]
  exact finprod_congr fun P => congrArg _ (h P)

theorem val_prod {ι : Type} (P : primes L) (s : Finset ι) (f : ι → FI L) :
    val L P (∏ i ∈ s, f i) = ∑ i ∈ s, val L P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val, FractionalIdeal.count_one]
  | insert a s ha ih => simp [ha, ih]

theorem val_prime (P Q : primes L) [Decidable (Q = P)] :
    val L P (primeUnit L Q) = if Q = P then 1 else 0 := by
  exact FractionalIdeal.count_maximal L P Q

theorem ringEquiv_primeIdeal (f : (𝓞 L) ≃+* (𝓞 L)) (I : Ideal (𝓞 L)) :
    FractionalIdeal.ringEquivOfRingEquiv L L f (I : FractionalIdeal (𝓞 L)⁰ L) =
      (I.map f : FractionalIdeal (𝓞 L)⁰ L) := by
  letI := RingHomInvPair.of_ringEquiv f
  letI := RingHomInvPair.of_ringEquiv f.symm
  ext x
  change x ∈ (I : FractionalIdeal (𝓞 L)⁰ L).val.map
    (IsFractionRing.semilinearEquivOfRingEquiv L L f).toLinearMap ↔ _
  rw [Submodule.mem_map, FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 L)⁰).mp hy
    exact ⟨f a, Ideal.mem_map_of_mem _ ha, by
      exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := L) (L := L) f a).symm⟩
  · rintro ⟨a, ha, rfl⟩
    have ha' : f.symm a ∈ I := (Ideal.symm_apply_mem_of_equiv_iff (f := f)).mpr ha
    refine ⟨algebraMap (𝓞 L) L (f.symm a), (FractionalIdeal.mem_coeIdeal _).mpr ⟨_, ha', rfl⟩, ?_⟩
    change IsFractionRing.ringEquivOfRingEquiv f (algebraMap (𝓞 L) L (f.symm a)) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, f.apply_symm_apply]

theorem val_ringEquiv (f : (𝓞 L) ≃+* (𝓞 L)) (P : primes L) (I : FI L) :
    FractionalIdeal.count L (HeightOneSpectrum.equivOfRingEquiv f P)
      (FractionalIdeal.ringEquivOfRingEquiv L L f I.val) = val L P I := by
  let e := HeightOneSpectrum.equivOfRingEquiv f
  let g := FractionalIdeal.ringEquivOfRingEquiv L L f
  let a (Q : primes L) := val L (e.symm Q) I
  have hfin : ∀ᶠ Q : primes L in Filter.cofinite, a Q = 0 :=
    e.symm.injective.tendsto_cofinite.eventually (FractionalIdeal.finite_factors I.val)
  have hI : g I.val = ∏ᶠ Q : primes L, (Q.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^ a Q := by
    calc
      g I.val = g (∏ᶠ Q : primes L, (Q.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^ val L Q I) := by
        exact congrArg g (FractionalIdeal.finprod_heightOneSpectrum_factorization' L I.ne_zero).symm
      _ = ∏ᶠ Q : primes L, (Q.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^ a Q := by
        change g.toMulEquiv (∏ᶠ Q : primes L, (Q.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^
          val L Q I) = _
        rw [g.toMulEquiv.map_finprod]
        conv_rhs => rw [← finprod_comp_equiv e]
        refine finprod_congr fun Q => ?_
        change g (_ ^ _) = _
        rw [map_zpow₀, ringEquiv_primeIdeal]
        rw [show (e Q).asIdeal = Q.asIdeal.map f by exact Ideal.comap_symm f]
        simp [a]
  change FractionalIdeal.count L (e P) (g I.val) = _
  rw [hI, FractionalIdeal.count_finprod L _ _ hfin]
  simp [a]

noncomputable def extendIdeal : FI K →* FI L :=
  Units.map (FractionalIdeal.extendedHom L (𝓞 L)).toMonoidHom

noncomputable def extendClasses : classes K →* classes L :=
  QuotientGroup.map _ _ (extendIdeal K L) (by
    rintro _ ⟨x, rfl⟩
    refine ⟨upUnits K L x, ?_⟩
    apply Units.ext
    change _ = FractionalIdeal.extendedHom L (𝓞 L) _
    rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal, FractionalIdeal.extendedHom_spanSingleton]
    congr 1
    let m := IsFractionRing.map (K := K) (L := L) (j := algebraMap (𝓞 K) (𝓞 L))
      (FaithfulSMul.algebraMap_injective _ _)
    have hm : m = algebraMap K L := by
      apply IsLocalization.ringHom_ext (𝓞 K)⁰
      ext z
      change m (algebraMap (𝓞 K) K z) = _
      dsimp only [m, IsFractionRing.map, RingHom.comp_apply]
      rw [IsLocalization.map_eq, ← IsScalarTower.algebraMap_apply (𝓞 K) K L,
        ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L]
    exact congrArg (fun m : K →+* L => m (x : K)) hm.symm)

theorem val_int_ideal (P : primes L) (I : Ideal (𝓞 L)) (hI : I ≠ ⊥) :
    FractionalIdeal.count L P I = multiplicity P.asIdeal I := by
  classical
  rw [FractionalIdeal.count_coe L P hI, Ideal.count_associates_factors_eq hI P.isPrime P.ne_bot,
    P.count_normalizedFactors_eq_multiplicity hI]

theorem val_extension_prime (P : primes L) (Q : primes K) [Decidable (Q = P.under (𝓞 K))] :
    val L P (extendIdeal K L (primeUnit K Q)) =
      if Q = P.under (𝓞 K) then (P.asIdeal.ramificationIdx (𝓞 K) : ℤ) else 0 := by
  classical
  let base := P.under (𝓞 K)
  have hbase : P.asIdeal.LiesOver base.asIdeal := ⟨rfl⟩
  change FractionalIdeal.count L P (FractionalIdeal.extendedHom L (𝓞 L)
    ((FractionalIdeal.mk0 K ⟨Q.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr Q.ne_bot⟩).val)) = _
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.extendedHom_coeIdeal_eq_map,
    val_int_ideal L P _ (Ideal.map_ne_bot_of_ne_bot Q.ne_bot)]
  split_ifs with h
  · subst Q
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity base.asIdeal _
      (Ideal.map_ne_bot_of_ne_bot base.ne_bot)]
  · have hm : emultiplicity P.asIdeal (Q.asIdeal.map (algebraMap (𝓞 K) (𝓞 L))) = 0 :=
      Ideal.IsDedekindDomain.emultiplicity_map_eq_zero_of_ne base.irreducible Q.irreducible.prime
        (fun e => h (HeightOneSpectrum.ext e.symm))
    rw [multiplicity_eq_of_emultiplicity_eq_some hm]
    rfl

end IdealFactors

section StrongClasses

open IsDedekindDomain

variable (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

noncomputable def primeAbove (P : primes K) : primes L :=
  let Q := (Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P.asIdeal).choose
  have hQ := (Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P.asIdeal).choose_spec
  ⟨Q, hQ.1.isPrime, fun hz => P.ne_bot (by
    have h : P.asIdeal = Q.under (𝓞 K) := hQ.2.over
    rw [hz, Ideal.under_def] at h
    exact h.trans (Ideal.comap_bot_of_injective (algebraMap (𝓞 K) (𝓞 L)) (FaithfulSMul.algebraMap_injective _ _)))⟩

@[simp] theorem under_primeAbove (P : primes K) :
    (primeAbove K L P).under (𝓞 K) = P := by
  apply HeightOneSpectrum.ext
  exact ((Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P.asIdeal).choose_spec.2.over).symm

variable [FiniteDimensional K L] [IsGalois K L]

theorem val_constant_over (g : L ≃ₐ[K] L) (hg : ∀ σ, σ ∈ Subgroup.zpowers g)
    (I : fixed (idealAction K L g).toMonoidHom) (P Q : primes L)
    (hPQ : P.under (𝓞 K) = Q.under (𝓞 K)) :
    val L P I.val = val L Q I.val := by
  let J := I.val
  let act := idealAction K L
  let S : Subgroup (L ≃ₐ[K] L) := {
    carrier := {σ | act σ J = J}
    one_mem' := by change act 1 J = J; rw [map_one]; rfl
    mul_mem' := by
      intro σ τ hσ hτ
      change act σ J = J at hσ
      change act τ J = J at hτ
      change act (σ * τ) J = J
      rw [map_mul, MulAut.mul_apply, hτ, hσ]
    inv_mem' := by
      intro σ hσ
      change act σ J = J at hσ
      change act σ⁻¹ J = J
      rw [map_inv]
      exact (act σ).symm_apply_eq.mpr hσ.symm
  }
  have hall (σ : L ≃ₐ[K] L) : act σ J = J :=
    Subgroup.zpowers_le.mpr (show g ∈ S from I.2) (hg σ)
  have hP : P.asIdeal ∈ (P.under (𝓞 K)).asIdeal.primesOver (𝓞 L) := ⟨P.isPrime, ⟨rfl⟩⟩
  have hQ : Q.asIdeal ∈ (P.under (𝓞 K)).asIdeal.primesOver (𝓞 L) := by
    rw [hPQ]
    exact ⟨Q.isPrime, ⟨rfl⟩⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_comap_galRestrict_eq (𝓞 K) K L (𝓞 L) hP hQ
  let f := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have he : (galRestrict (𝓞 K) K L (𝓞 L) σ).toRingEquiv = f := by
    apply RingEquiv.ext
    intro x
    apply RingOfIntegers.coe_injective
    exact algebraMap_galRestrict_apply (𝓞 K) σ x
  have hmap : (HeightOneSpectrum.equivOfRingEquiv f Q) = P := by
    apply HeightOneSpectrum.ext
    change Q.asIdeal.comap f.symm = P.asIdeal
    have hq : P.asIdeal.comap f = Q.asIdeal := he ▸ hσ
    rw [← hq]
    exact Ideal.comap_of_equiv (I := P.asIdeal) f.symm
  have ht := val_ringEquiv L f Q J
  rw [hmap] at ht
  have hh : FractionalIdeal.ringEquivOfRingEquiv L L f J.val = J.val :=
    congrArg Units.val (hall σ)
  rw [hh] at ht
  exact ht

noncomputable def ramification (P : primes K) : ℕ :=
  P.asIdeal.ramificationIdxIn (𝓞 L)

theorem ramification_eq (P : primes L) :
    ramification K L (P.under (𝓞 K)) = P.asIdeal.ramificationIdx (𝓞 K) := by
  letI : P.asIdeal.IsPrime := P.isPrime
  letI : P.asIdeal.LiesOver (P.under (𝓞 K)).asIdeal := ⟨rfl⟩
  letI : MulSemiringAction (L ≃ₐ[K] L) (𝓞 L) :=
    IsIntegralClosure.MulSemiringAction (𝓞 K) K L (𝓞 L)
  letI : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K L
  exact Ideal.ramificationIdxIn_eq_ramificationIdx _ _ (L ≃ₐ[K] L)

theorem ramification_pos_le (P : primes K) :
    0 < ramification K L P ∧ ramification K L P ≤ Module.finrank K L := by
  let Q := primeAbove K L P
  have ha : Q.under (𝓞 K) = P := under_primeAbove K L P
  have hram : ramification K L P = Q.asIdeal.ramificationIdx (𝓞 K) :=
    ha ▸ ramification_eq K L Q
  letI : P.asIdeal.IsMaximal := P.isMaximal
  letI : Q.asIdeal.IsPrime := Q.isPrime
  letI : Q.asIdeal.LiesOver P.asIdeal := ha ▸ ⟨rfl⟩
  rw [hram]
  exact ⟨Q.asIdeal.ramificationIdx_pos (𝓞 K), by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx' P.asIdeal Q.asIdeal
      (Ideal.map_ne_bot_of_ne_bot P.ne_bot)]
    letI : NoZeroSMulDivisors (𝓞 K) (𝓞 L) := ⟨fun h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun hr => (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)) (hr.trans (map_zero _).symm)) id⟩
    exact Ideal.ramificationIdx_le_finrank (𝓞 L) K L Q.asIdeal⟩

abbrev Ramified := {P : primes K // 1 < ramification K L P}

set_option maxHeartbeats 1000000 in
/-- Reduce the common exponent above each base prime modulo its ramification index.
The quotients give an extended ideal and the remainders are supported on the ramified primes. -/
theorem strong_bound (hdegree : Module.finrank K L = 3) [Finite (Ramified K L)]
    (g : L ≃ₐ[K] L) (hg : ∀ σ, σ ∈ Subgroup.zpowers g) :
    Nat.card (Set.range fun i : fixed (idealAction K L g).toMonoidHom =>
      QuotientGroup.mk' (principalSubgroup L) i.1) ≤
      Nat.card (ClassGroup (𝓞 K)) * 3 ^ Nat.card (Ramified K L) := by
  classical
  let R := Ramified K L
  letI : Fintype R := Fintype.ofFinite R
  let q := QuotientGroup.mk' (principalSubgroup L)
  let qK := QuotientGroup.mk' (principalSubgroup K)
  let C := classes K
  haveI : Finite C := Finite.of_equiv _ (ClassGroup.equiv (R := 𝓞 K) K).toEquiv
  let V := R → Fin 3
  let f (x : C × V) : classes L :=
    extendClasses K L x.1 *
      q (∏ r : R, ∏ Q : r.1.asIdeal.primesOver (𝓞 L),
        (primeUnit L ⟨Q.val, Q.property.1,
          Ideal.ne_bot_of_mem_primesOver r.1.ne_bot Q.property⟩) ^ ((x.2 r).val : ℤ))
  have hinc : Set.range (fun i : fixed (idealAction K L g).toMonoidHom => q i.1) ⊆ Set.range f := by
    rintro _ ⟨I, rfl⟩
    let a (p : primes K) := val L (primeAbove K L p) I.1
    let e (p : primes K) : ℤ := ramification K L p
    have he (p : primes K) : 0 < e p := by
      dsimp only [e]
      exact_mod_cast (ramification_pos_le K L p).1
    have ha (Q : primes L) : a (Q.under (𝓞 K)) = val L Q I.1 :=
      val_constant_over K L g hg I _ _ (under_primeAbove K L _)
    have hinj : Function.Injective (primeAbove K L) := by
      intro p p' h
      simpa using congrArg (HeightOneSpectrum.under (𝓞 K)) h
    have hfin : ∀ᶠ p : primes K in Filter.cofinite, a p = 0 :=
      hinj.tendsto_cofinite.eventually (FractionalIdeal.finite_factors I.1.val)
    let J : FI K := ∏ p ∈ hfin.toFinset, (primeUnit K p) ^ (a p / e p)
    let b (r : R) : Fin 3 :=
      ⟨(a r.1 % e r.1).toNat, by
        have hr : e r.1 ≤ 3 := by
          dsimp only [e]
          exact_mod_cast (ramification_pos_le K L r.1).2.trans hdegree.le
        have hm := Int.emod_lt_of_pos (a r.1) (he r.1)
        have hn := Int.emod_nonneg (a r.1) (he r.1).ne'
        have := Int.toNat_of_nonneg hn
        omega⟩
    let M : FI L := ∏ r : R, ∏ Q : r.1.asIdeal.primesOver (𝓞 L),
      (primeUnit L ⟨Q.val, Q.property.1,
        Ideal.ne_bot_of_mem_primesOver r.1.ne_bot Q.property⟩) ^ ((b r).val : ℤ)
    have hvJ (Q : primes L) : val L Q (extendIdeal K L J) =
        e (Q.under (𝓞 K)) * (a (Q.under (𝓞 K)) / e (Q.under (𝓞 K))) := by
      unfold J
      rw [map_prod, val_prod]
      simp only [map_zpow, val_zpow, val_extension_prime, mul_ite, mul_zero, Finset.sum_ite_eq']
      rw [← ramification_eq K L Q]
      split_ifs with h
      · ring
      · have hh := hfin.mem_toFinset.not.mp h
        change ¬a (Q.under (𝓞 K)) ≠ 0 at hh
        simp [not_not.mp hh]
    have hvM (Q : primes L) : val L Q M = a (Q.under (𝓞 K)) % e (Q.under (𝓞 K)) := by
      let p := Q.under (𝓞 K)
      let A (r : R) (P : r.1.asIdeal.primesOver (𝓞 L)) : primes L :=
        ⟨P.val, P.property.1, Ideal.ne_bot_of_mem_primesOver r.1.ne_bot P.property⟩
      have hup (r : R) (P : r.1.asIdeal.primesOver (𝓞 L)) : (A r P).under (𝓞 K) = r.1 := by
        apply HeightOneSpectrum.ext
        haveI := P.property.2
        exact (Ideal.over_def P.val r.1.asIdeal).symm
      have hinner (r : R) :
          (∑ P : r.1.asIdeal.primesOver (𝓞 L),
            if A r P = Q then ((b r).val : ℤ) else 0) =
          if r.1 = p then ((b r).val : ℤ) else 0 := by
        split_ifs with h
        · let q0 : r.1.asIdeal.primesOver (𝓞 L) :=
            ⟨Q.asIdeal, Q.isPrime, h.symm ▸ ⟨rfl⟩⟩
          have hq0 : A r q0 = Q := HeightOneSpectrum.ext rfl
          rw [Finset.sum_eq_single q0, if_pos hq0]
          · intro q _ hq
            refine if_neg fun hA => hq ?_
            exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal hA)
          · simp
        · apply Finset.sum_eq_zero
          intro P _
          exact if_neg fun hA => h ((hup r P).symm.trans (congrArg (HeightOneSpectrum.under (𝓞 K)) hA))
      change val L Q (∏ r : R, ∏ P : r.1.asIdeal.primesOver (𝓞 L),
        (primeUnit L (A r P)) ^ ((b r).val : ℤ)) = _
      simp only [val_prod, val_zpow, val_prime, mul_ite, mul_one, mul_zero, hinner]
      by_cases hp : 1 < ramification K L p
      · let r₀ : R := ⟨p, hp⟩
        rw [Finset.sum_eq_single r₀, if_pos rfl]
        · exact Int.toNat_of_nonneg (Int.emod_nonneg (a p) (he p).ne')
        · intro r _ hr
          exact if_neg (fun h => hr (Subtype.ext h))
        · simp
      · have h1 : e p = 1 := by
          have hpos := (ramification_pos_le K L p).1
          have : ramification K L p = 1 := by omega
          dsimp only [e]
          exact_mod_cast this
        rw [show e (Q.under (𝓞 K)) = 1 from h1, Int.emod_one]
        apply Finset.sum_eq_zero
        intro r _
        have hne : r.1 ≠ p := fun h => hp (h ▸ r.2)
        exact if_neg hne
    have hfac : I.1 = extendIdeal K L J * M := by
      apply val_ext L
      intro Q
      rw [val_mul, hvJ, hvM, ← ha]
      exact (Int.mul_ediv_add_emod _ _).symm
    refine ⟨(qK J, b), ?_⟩
    change q (extendIdeal K L J) * q M = q I.1
    rw [← map_mul, ← hfac]
  let S := Set.range (fun i : fixed (idealAction K L g).toMonoidHom => q i.1)
  let j (z : S) : Set.range f := ⟨z.1, hinc z.2⟩
  have hj : Function.Injective j := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Set.range f => x.1) h)
  have hv : Nat.card V = 3 ^ Nat.card (Ramified K L) := by
    change Nat.card (R → Fin 3) = 3 ^ Nat.card R
    simp [Nat.card_eq_fintype_card]
  calc
    Nat.card S ≤ Nat.card (Set.range f) := Nat.card_le_card_of_injective j hj
    _ ≤ Nat.card (C × V) := Nat.card_le_card_of_surjective
      (Set.rangeFactorization f) Set.rangeFactorization_surjective
    _ = _ := by
      rw [Nat.card_prod, ← Nat.card_congr (ClassGroup.equiv (R := 𝓞 K) K).toEquiv, hv]

end StrongClasses

section CyclotomicBound

open IsDedekindDomain

theorem card_units_mod_cube_eq {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    (e : K ≃+* L) :
    Nat.card ((𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) 3).range) =
      Nat.card ((𝓞 L)ˣ ⧸ (powMonoidHom (α := (𝓞 L)ˣ) 3).range) := by
  let f := Units.mapEquiv (RingOfIntegers.mapRingEquiv e).toMulEquiv
  have hf : Subgroup.map f.toMonoidHom (powMonoidHom (α := (𝓞 K)ˣ) 3).range =
      (powMonoidHom (α := (𝓞 L)ˣ) 3).range := by
    ext a
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨f b, (map_pow f b 3).symm⟩
    · rintro ⟨b, rfl⟩
      refine ⟨f.symm b ^ 3, ⟨_, rfl⟩, ?_⟩
      change f (f.symm b ^ 3) = b ^ 3
      rw [map_pow, f.apply_symm_apply]
  exact Nat.card_congr (QuotientGroup.congr _ _ f hf).toEquiv

theorem primes_over_int_bound (B : Type) [Field B] [NumberField B] (p : ℕ) (hp : p.Prime) :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 B)).ncard ≤ Module.finrank ℚ B := by
  classical
  let I := Ideal.span ({(p : ℤ)} : Set ℤ)
  have hI : I ≠ ⊥ := by
    dsimp only [I]
    intro h
    exact hp.ne_zero (by exact_mod_cast Ideal.span_singleton_eq_bot.mp h)
  letI : I.IsPrime := Ideal.isPrime_int_iff.mpr (Or.inr ⟨p, hp, rfl⟩)
  letI : I.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hI
  have h := Ideal.card_primesOverFinset_le_finrank (𝓞 B) ℚ B hI
  rwa [← (IsDedekindDomain.coe_primesOverFinset hI (𝓞 B)), Set.ncard_coe_finset]

set_option maxHeartbeats 800000 in
/-- A prime ramified in the relative extension lies over a rational prime dividing the cyclotomic conductor. -/
theorem ramified_over_dividing {B E F : Type} [Field B] [Field E] [Field F]
    [NumberField B] [NumberField E] [NumberField F] [Algebra B E] [Algebra B F] [Algebra E F]
    [IsScalarTower B E F] [IsGalois B E] (n : ℕ) [NeZero n]
    [IsCyclotomicExtension {n} ℚ F] (P : Ramified B E) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P.1.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 B) := by
  let I := P.1.under ℤ
  have hIp : I.asIdeal.IsPrime := I.isPrime
  obtain ⟨p, hp, hi⟩ := (Ideal.isPrime_int_iff.mp hIp).resolve_left I.ne_bot
  refine ⟨p, hp, ?_, P.1.isPrime, ?_⟩
  · by_contra hn
    letI : Fact p.Prime := ⟨hp⟩
    let Q := primeAbove B E P.1
    let R := primeAbove E F Q
    have hQ : Q.under (𝓞 B) = P.1 := under_primeAbove B E P.1
    have hR : R.under (𝓞 E) = Q := under_primeAbove E F Q
    letI : Q.asIdeal.IsPrime := Q.isPrime
    letI : R.asIdeal.IsPrime := R.isPrime
    letI : Q.asIdeal.LiesOver P.1.asIdeal := hQ ▸ ⟨rfl⟩
    letI : R.asIdeal.LiesOver Q.asIdeal := hR ▸ ⟨rfl⟩
    letI : P.1.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hi ▸ ⟨rfl⟩
    letI : Q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      Ideal.LiesOver.trans Q.asIdeal P.1.asIdeal _
    letI : R.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      Ideal.LiesOver.trans R.asIdeal Q.asIdeal _
    have hr : R.asIdeal.ramificationIdx ℤ = 1 :=
      IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p F R.asIdeal hn
    have h₁ : Q.asIdeal.ramificationIdx ℤ ≤ 1 :=
      hr ▸ Ideal.ramificationIdx_below_le Q.asIdeal R.asIdeal
    have h₂ : Q.asIdeal.ramificationIdx (𝓞 B) ≤ Q.asIdeal.ramificationIdx ℤ :=
      Ideal.ramificationIdx_above_le P.1.asIdeal Q.asIdeal
    have h₃ : ramification B E P.1 = Q.asIdeal.ramificationIdx (𝓞 B) :=
      hQ ▸ ramification_eq B E Q
    exact (not_lt_of_ge (h₃ ▸ h₂.trans h₁)) P.2
  · exact ⟨hi.symm⟩

theorem ramified_bound {B E F : Type} [Field B] [Field E] [Field F]
    [NumberField B] [NumberField E] [NumberField F] [Algebra B E] [Algebra B F] [Algebra E F]
    [IsScalarTower B E F] [IsGalois B E] (l : ℕ) (hl : l.Prime) [NeZero (3 * l)]
    [IsCyclotomicExtension {3 * l} ℚ F] (hB : Module.finrank ℚ B = 2) :
    Finite (Ramified B E) ∧ Nat.card (Ramified B E) ≤ 4 := by
  classical
  let I := Ideal.primesOver (Ideal.span ({(3 : ℤ)} : Set ℤ)) (𝓞 B)
  let J := Ideal.primesOver (Ideal.span ({(l : ℤ)} : Set ℤ)) (𝓞 B)
  haveI h₁ : (Ideal.span ({(3 : ℤ)} : Set ℤ)).IsPrime :=
    Ideal.isPrime_int_iff.mpr (Or.inr ⟨3, by decide, rfl⟩)
  haveI h₂ : (Ideal.span ({(l : ℤ)} : Set ℤ)).IsPrime :=
    Ideal.isPrime_int_iff.mpr (Or.inr ⟨l, hl, rfl⟩)
  haveI : (Ideal.span ({(3 : ℤ)} : Set ℤ)).IsMaximal :=
    h₁.isMaximal (by simp)
  haveI : (Ideal.span ({(l : ℤ)} : Set ℤ)).IsMaximal :=
    h₂.isMaximal (by simpa using hl.ne_zero)
  have hfin : (I ∪ J).Finite :=
    (IsDedekindDomain.primesOver_finite _ _).union (IsDedekindDomain.primesOver_finite _ _)
  letI : Finite (↥(I ∪ J)) := hfin
  have hmem (P : Ramified B E) : P.1.asIdeal ∈ I ∪ J := by
    obtain ⟨p, hp, hd, hP⟩ := ramified_over_dividing (F := F) (3 * l) P
    rcases hp.dvd_mul.mp hd with hd | hd
    · have hep := (by decide : Nat.Prime 3).eq_one_or_self_of_dvd p hd
      have he : p = 3 := hep.resolve_left hp.ne_one
      subst p
      exact Or.inl hP
    · have hep := hl.eq_one_or_self_of_dvd p hd
      have he : p = l := hep.resolve_left hp.ne_one
      subst p
      exact Or.inr hP
  let f (P : Ramified B E) : ↥(I ∪ J) := ⟨P.1.asIdeal, hmem P⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))
  refine ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans ?_⟩
  change (I ∪ J).ncard ≤ 4
  have hI : I.ncard ≤ 2 := hB ▸ primes_over_int_bound B 3 (by decide)
  have hJ : J.ncard ≤ 2 := hB ▸ primes_over_int_bound B l hl
  exact (Set.ncard_union_le I J).trans (by omega)

end CyclotomicBound

end OMA.X_mo_348318

open OMA.X_mo_348318

set_option maxHeartbeats 1600000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348318.main) := by
  intro h
  let B₀ := CyclotomicField 3 ℚ
  let C₀ := Nat.card (ClassGroup (𝓞 B₀))
  let U₀ := Nat.card ((𝓞 B₀)ˣ ⧸ (powMonoidHom (α := (𝓞 B₀)ˣ) 3).range)
  let bound := (U₀ * (C₀ * 3 ^ 4)) ^ 3
  obtain ⟨l, hl, -, -, E, hdeg, hlt⟩ := h 3 (by decide) (by decide) bound
  letI : NeZero (3 * l) := ⟨Nat.mul_ne_zero (by decide) hl.ne_zero⟩
  let F := CyclotomicField (3 * l) ℚ
  let B := baseField 3 l
  letI : IsCyclotomicExtension {3 * l} ℚ F := CyclotomicField.isCyclotomicExtension _ _
  letI : IsCyclotomicExtension {3} ℚ B := base_isCyclotomic l
  letI : IsAbelianGalois ℚ F := IsCyclotomicExtension.isAbelianGalois {3 * l} ℚ F
  letI : IsAbelianGalois B F := IsAbelianGalois.tower_top ℚ B F
  letI : IsAbelianGalois B E := IsAbelianGalois.of_algHom E.val
  letI : IsCyclotomicExtension {3} ℚ B₀ := CyclotomicField.isCyclotomicExtension _ _
  let e : B ≃ₐ[ℚ] B₀ := IsCyclotomicExtension.algEquiv {3} ℚ B B₀
  have hB : Module.finrank ℚ B = 2 := (IsCyclotomicExtension.Rat.finrank 3 B).trans (by decide)
  have hC : Nat.card (ClassGroup (𝓞 B)) = C₀ :=
    Nat.card_congr (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv)).toEquiv
  have hU : Nat.card ((𝓞 B)ˣ ⧸ (powMonoidHom (α := (𝓞 B)ˣ) 3).range) = U₀ :=
    card_units_mod_cube_eq e.toRingEquiv
  obtain ⟨hfin, hRam⟩ := ramified_bound (B := B) (E := E) (F := F) l hl hB
  letI := hfin
  have hbd := card_torsion B E hdeg (C₀ * 3 ^ 4) (fun g hg => by
    have hs := strong_bound B E hdeg g hg
    rw [hC] at hs
    exact hs.trans (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_right (by decide) hRam)))
  rw [hU] at hbd
  exact (not_lt_of_ge hbd) hlt
