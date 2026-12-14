import OMAStatements.S_mo_193755

namespace OMA.P_mo_193755

open OMA.S_mo_193755

private theorem conjugation_from_generators {n : ℕ} {P Q : Type} [Group P] [Group Q]
    (A : P →* MulAut (OldFree n)) (sectionMap : P →* Q) (kernel : OldFree n →* Q)
    (generators : Set P) (hgen : Subgroup.closure generators = ⊤)
    (h : ∀ b ∈ generators, ∀ i, kernel (A b (FreeGroup.of i)) =
      sectionMap b * kernel (FreeGroup.of i) * (sectionMap b)⁻¹) :
    ∀ b x, kernel (A b x) = sectionMap b * kernel x * (sectionMap b)⁻¹ := by
  intro b
  have hb : b ∈ Subgroup.closure generators := by rw [hgen]; trivial
  induction hb using Subgroup.closure_induction with
  | mem b hb =>
      have heq : kernel.comp (A b).toMonoidHom =
          (MulAut.conj (sectionMap b)).toMonoidHom.comp kernel := by
        apply FreeGroup.ext_hom
        intro i
        exact h b hb i
      intro x
      exact DFunLike.congr_fun heq x
  | one =>
      intro x
      simp
  | mul b c _ _ h_b h_c =>
      intro x
      simp only [map_mul, MulAut.mul_apply, mul_inv_rev]
      rw [h_b, h_c]
      group
  | inv b _ h_b =>
      intro x
      have hx : kernel x = sectionMap b * kernel (A b⁻¹ x) * (sectionMap b)⁻¹ := by
        simpa [map_inv] using h_b (A b⁻¹ x)
      rw [map_inv sectionMap, inv_inv]
      calc
        kernel (A b⁻¹ x) =
            (sectionMap b)⁻¹ * (sectionMap b * kernel (A b⁻¹ x) * (sectionMap b)⁻¹) *
              sectionMap b := by group
        _ = _ := by rw [← hx]

private theorem pullback_equivalence {n : ℕ} {P Q : Type} [Group P] [Group Q]
    (A : P →* MulAut (OldFree n)) (forget : Q →* P) (sectionMap : P →* Q)
    (kernel : OldFree n →* Q) (hk : Function.Injective kernel)
    (hexact : ∀ q, forget q = 1 ↔ q ∈ kernel.range)
    (hs : ∀ b, forget (sectionMap b) = b)
    (hact : ∀ b x, kernel (A b x) = sectionMap b * kernel x * (sectionMap b)⁻¹) :
    ∃ equiv : Q ≃* Pullback A,
      (∀ q, (equiv q).val.1 = forget q) ∧
      (∀ x, (equiv (kernel x)).val = (1, ⟨x, 1⟩)) ∧
      (∀ b, (equiv (sectionMap b)).val = (b, ⟨1, A b⟩)) := by
  let toExtension : (OldFree n ⋊[A] P) →* Q :=
    { toFun := fun z => kernel z.left * sectionMap z.right
      map_one' := by simp
      map_mul' := by
        intro a b
        simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, hact]
        group }
  have kernel_project (x : OldFree n) : forget (kernel x) = 1 :=
    (hexact _).mpr ⟨x, rfl⟩
  have project (z : OldFree n ⋊[A] P) : forget (toExtension z) = z.right := by
    change forget (kernel z.left * sectionMap z.right) = _
    rw [map_mul, kernel_project, hs, one_mul]
  have extension_bijective : Function.Bijective toExtension := by
    constructor
    · intro a b hab
      have hr : a.right = b.right := by simpa only [project] using congrArg forget hab
      change kernel a.left * sectionMap a.right = kernel b.left * sectionMap b.right at hab
      rw [hr] at hab
      exact SemidirectProduct.ext (hk (mul_right_cancel hab)) hr
    · intro q
      have hq : forget (q * (sectionMap (forget q))⁻¹) = 1 := by simp [hs]
      obtain ⟨x, hx⟩ := (hexact _).mp hq
      refine ⟨⟨x, forget q⟩, ?_⟩
      change kernel x * sectionMap (forget q) = q
      rw [hx]
      group
  let toPullback : (OldFree n ⋊[A] P) →* Pullback A :=
    { toFun := fun z => ⟨(z.right, ⟨z.left, A z.right⟩), rfl⟩
      map_one' := by
        apply Subtype.ext
        change ((1 : P), (⟨1, A 1⟩ : Hol n)) = (1, ⟨1, 1⟩)
        rw [map_one]
      map_mul' := by
        intro a b
        apply Subtype.ext
        change (a.right * b.right,
            (⟨a.left * A a.right b.left, A (a.right * b.right)⟩ : Hol n)) =
          (a.right * b.right, ⟨a.left * A a.right b.left, A a.right * A b.right⟩)
        rw [map_mul] }
  have pullback_bijective : Function.Bijective toPullback := by
    constructor
    · intro a b hab
      have hv := congrArg Subtype.val hab
      exact SemidirectProduct.ext (congrArg (fun z => z.2.left) hv)
        (congrArg Prod.fst hv)
    · rintro ⟨⟨b, z⟩, hz⟩
      change A b = z.right at hz
      refine ⟨⟨z.left, b⟩, Subtype.ext ?_⟩
      change (b, ⟨z.left, A b⟩) = (b, z)
      rw [hz]
  let extensionEquiv := MulEquiv.ofBijective toExtension extension_bijective
  let pullbackEquiv := MulEquiv.ofBijective toPullback pullback_bijective
  have extension_apply (z : OldFree n ⋊[A] P) : extensionEquiv z = toExtension z := rfl
  refine ⟨extensionEquiv.symm.trans pullbackEquiv, ?_, ?_, ?_⟩
  · intro q
    change (extensionEquiv.symm q).right = forget q
    rw [← project, ← extension_apply, MulEquiv.apply_symm_apply]
  · intro x
    have hx : extensionEquiv (⟨x, 1⟩ : OldFree n ⋊[A] P) = kernel x := by
      change kernel x * sectionMap 1 = kernel x
      simp
    rw [← hx]
    change (pullbackEquiv (extensionEquiv.symm (extensionEquiv ⟨x, 1⟩))).val = _
    rw [MulEquiv.symm_apply_apply]
    change ((1 : P), (⟨x, A 1⟩ : Hol n)) = (1, ⟨x, 1⟩)
    rw [map_one]
  · intro b
    have hb : extensionEquiv (⟨1, b⟩ : OldFree n ⋊[A] P) = sectionMap b := by
      change kernel 1 * sectionMap b = sectionMap b
      simp
    rw [← hb]
    change (pullbackEquiv (extensionEquiv.symm (extensionEquiv ⟨1, b⟩))).val = _
    rw [MulEquiv.symm_apply_apply]
    rfl

private theorem adjacent_square_ne_holAction {n : ℕ} (i : Fin n) (z : Hol n) :
    (lastArtinGenerator i).comp (lastArtinGenerator i) ≠ holAction z := by
  let oldSwap : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let newSwap : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let detect : NewFree n →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift (fun j => j.elim newSwap (fun _ => oldSwap))
  let fixesTwo : Subgroup (Equiv.Perm (Fin 3)) :=
    { carrier := {p | p 2 = 2}
      one_mem' := rfl
      mul_mem' := by
        intro a b ha hb
        change a 2 = 2 at ha
        change b 2 = 2 at hb
        change a (b 2) = 2
        rw [hb, ha]
      inv_mem' := by
        intro a ha
        change a 2 = 2 at ha
        change a.symm 2 = 2
        apply a.injective
        rw [Equiv.apply_symm_apply, ha] }
  have hcomp : detect.comp (oldInclusion n) = FreeGroup.lift (fun _ => oldSwap) := by
    apply FreeGroup.ext_hom
    intro j
    simp [detect, oldInclusion]
  have hrange : (detect.comp (oldInclusion n)).range ≤ fixesTwo := by
    rw [hcomp]
    apply FreeGroup.range_lift_le
    rintro _ ⟨j, rfl⟩
    change oldSwap 2 = 2
    decide
  have hfixed : detect (oldInclusion n (z.right (FreeGroup.of i))) 2 = 2 :=
    hrange ⟨z.right (FreeGroup.of i), rfl⟩
  intro heq
  have hgenerator := DFunLike.congr_fun heq (FreeGroup.of (some i))
  have hword : (FreeGroup.of (none : Option (Fin n)))⁻¹ * FreeGroup.of (some i) *
      FreeGroup.of none = oldInclusion n (z.right (FreeGroup.of i)) := by
    simpa [lastArtinGenerator, holAction] using hgenerator
  have hdetect := congrArg (fun w : NewFree n => detect w 2) hword
  rw [hfixed] at hdetect
  simp only [map_mul, map_inv, detect, FreeGroup.lift_apply_of, Option.elim] at hdetect
  have hmove : (newSwap⁻¹ * oldSwap * newSwap) 2 ≠ 2 := by decide
  exact hmove hdetect

end OMA.P_mo_193755

open OMA.S_mo_193755 OMA.P_mo_193755 in
theorem OMA.solution : type_of% @OMA.S_mo_193755.main := by
  intro r P Q _ _ A forget sectionMap kernel generators hk hexact hs hgen hact
  constructor
  · exact pullback_equivalence A forget sectionMap kernel hk hexact hs
      (conjugation_from_generators A sectionMap kernel generators hgen hact)
  · intro artin i adjacent hadj I
    refine ⟨kernel (FreeGroup.of i), ?_⟩
    rw [hadj]
    exact adjacent_square_ne_holAction i _
