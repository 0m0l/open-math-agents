import OMAStatements.S_mo_379806

namespace OMA.R_mo_379806_R1

open OMA.S_mo_379806

-- Credit: @bigdegenenergy.

/-- Reversing the rotation at every crossing inverts the meridians in the
Wirtinger presentation. No assumption on the number of face cycles is needed. -/
def H1 : Prop :=
  ∀ {n : ℕ} (D E : Diagram n),
    D.evenPartner = E.evenPartner → D.evenUnder = E.evenUnder →
    (∀ i, E.oddOutToEvenOutCCW i = !(D.oddOutToEvenOutCCW i)) →
    Nonempty (D.knotGroup ≃* E.knotGroup)

/-- The remaining case is planar and genuinely mixed: at least one crossing
has the same rotation and at least one has the opposite rotation. -/
def H2 : Prop :=
  ∀ {n : ℕ} (D E : Diagram n),
    D.IsPlanar → E.IsPlanar →
    D.evenPartner = E.evenPartner → D.evenUnder = E.evenUnder →
    (∃ i, E.oddOutToEvenOutCCW i = D.oddOutToEvenOutCCW i) →
    (∃ j, E.oddOutToEvenOutCCW j ≠ D.oddOutToEvenOutCCW j) →
    Nonempty (D.knotGroup ≃* E.knotGroup)

theorem eval_relator {n : ℕ} {G : Type*} [Group G]
    (D : Diagram n) (i : Fin n) (g : FreeGroup (Fin (max n 1)) →* G) :
    g (D.wirtingerRelator i) =
      let under := visitIndex (D.visit i (D.evenUnder i))
      let overpass := visitIndex (D.visit i (!D.evenUnder i))
      let a := g (FreeGroup.of (D.arc under))
      let b := g (FreeGroup.of (D.arc (under + 1)))
      let o := g (FreeGroup.of (D.arc overpass))
      let c := if D.oddOutToEvenOutCCW i == D.evenUnder i then o else o⁻¹
      c * a * c⁻¹ * b⁻¹ := by
  simp only [Diagram.wirtingerRelator, map_mul, map_inv]
  split <;> simp_all

private theorem inverse_relation {G : Type*} [Group G] (c a b : G)
    (h : c * a * c⁻¹ * b⁻¹ = 1) : c * a⁻¹ * c⁻¹ * (b⁻¹)⁻¹ = 1 := by
  have h' : c * a * c⁻¹ = b := mul_inv_eq_one.mp h
  rw [← h']
  group

private theorem reflect_relations {n : ℕ} (D E : Diagram n)
    (hp : D.evenPartner = E.evenPartner) (hu : D.evenUnder = E.evenUnder)
    (hr : ∀ i, E.oddOutToEvenOutCCW i = !(D.oddOutToEvenOutCCW i)) :
    ∀ r ∈ Set.range D.wirtingerRelator,
      FreeGroup.lift (fun x => (PresentedGroup.of (rels := Set.range E.wirtingerRelator) x)⁻¹)
        r = 1 := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨p, u, s⟩ := D
  obtain ⟨q, v, t⟩ := E
  dsimp at hp hu hr
  subst q
  subst v
  let D : Diagram n := ⟨p, u, s⟩
  let E : Diagram n := ⟨p, u, t⟩
  let a := D.arc (visitIndex (D.visit i (u i)))
  let b := D.arc (visitIndex (D.visit i (u i)) + 1)
  let o := D.arc (visitIndex (D.visit i (!u i)))
  let g := PresentedGroup.mk (Set.range E.wirtingerRelator)
  let f := fun x => (g (FreeGroup.of x))⁻¹
  change FreeGroup.lift f (D.wirtingerRelator i) = 1
  have ht : g (E.wirtingerRelator i) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_range_self i)
  rw [eval_relator] at ht ⊢
  simp only [FreeGroup.lift_apply_of]
  change (if s i == u i then f o else (f o)⁻¹) * f a *
    (if s i == u i then f o else (f o)⁻¹)⁻¹ * (f b)⁻¹ = 1
  change (if t i == u i then g (FreeGroup.of o) else (g (FreeGroup.of o))⁻¹) *
    g (FreeGroup.of a) *
    (if t i == u i then g (FreeGroup.of o) else (g (FreeGroup.of o))⁻¹)⁻¹ *
    (g (FreeGroup.of b))⁻¹ = 1 at ht
  rw [hr i] at ht
  have hc (z : E.knotGroup) : (if s i == u i then z⁻¹ else (z⁻¹)⁻¹) =
      (if (!(s i)) == u i then z else z⁻¹) := by
    cases s i <;> cases u i <;> simp
  simp only [f, hc]
  exact inverse_relation _ _ _ ht

/-- The global-reflection step follows purely from the presentations. -/
theorem global_reflection : H1 := by
  intro n D E hp hu hr
  have hr' : ∀ i, D.oddOutToEvenOutCCW i = !(E.oddOutToEvenOutCCW i) := by
    intro i
    simp [hr i]
  let f : D.knotGroup →* E.knotGroup := PresentedGroup.toGroup (reflect_relations D E hp hu hr)
  let g : E.knotGroup →* D.knotGroup :=
    PresentedGroup.toGroup (reflect_relations E D hp.symm hu.symm hr')
  have gf : g.comp f = MonoidHom.id D.knotGroup := by
    apply PresentedGroup.ext
    intro x
    simp [f, g, PresentedGroup.toGroup.of]
  have fg : f.comp g = MonoidHom.id E.knotGroup := by
    apply PresentedGroup.ext
    intro x
    simp [f, g, PresentedGroup.toGroup.of]
  exact ⟨{ toFun := f
           invFun := g
           left_inv := fun x => DFunLike.congr_fun gf x
           right_inv := fun x => DFunLike.congr_fun fg x
           map_mul' := f.map_mul }⟩

private theorem code_fields {n : ℕ} (D E : Diagram n) (h : D.code = E.code) :
    D.evenPartner = E.evenPartner ∧ D.evenUnder = E.evenUnder := by
  have entry (i : Fin n) :
      (if D.evenUnder i then -(2 * ((D.evenPartner i).val : ℤ) + 2)
        else 2 * ((D.evenPartner i).val : ℤ) + 2) =
      (if E.evenUnder i then -(2 * ((E.evenPartner i).val : ℤ) + 2)
        else 2 * ((E.evenPartner i).val : ℤ) + 2) := by
    have hi (F : Diagram n) : i.val < F.code.length := by
      simpa only [Diagram.code, List.length_ofFn] using i.isLt
    have he : D.code[i.val]'(hi D) = E.code[i.val]'(hi E) := by
      have hh := congrArg (fun l : List ℤ => l[i.val]?) h
      simpa only [getElem?_pos D.code i.val (hi D), getElem?_pos E.code i.val (hi E),
        Option.some.injEq] using hh
    simpa only [Diagram.code, List.getElem_ofFn] using he
  have fields (i : Fin n) : D.evenPartner i = E.evenPartner i ∧ D.evenUnder i = E.evenUnder i := by
    have h' := entry i
    cases hd : D.evenUnder i <;> cases he : E.evenUnder i <;> simp [hd, he] at h' ⊢ <;>
      first | exact Fin.ext (by omega) | omega
  exact ⟨Equiv.ext fun i => (fields i).1, funext fun i => (fields i).2⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_379806.main := by
  classical
  intro h1 h2 n m D E hD hE hc
  have hnm : n = m := by
    simpa only [Diagram.code, List.length_ofFn] using congrArg List.length hc
  subst m
  obtain ⟨hp, hu⟩ := code_fields D E hc
  by_cases hs : ∀ i, E.oddOutToEvenOutCCW i = D.oddOutToEvenOutCCW i
  · have heq : D = E := by
      have hr := funext hs
      cases D
      cases E
      cases hp
      cases hu
      cases hr
      rfl
    subst E
    exact ⟨MulEquiv.refl _⟩
  · by_cases hr : ∀ i, E.oddOutToEvenOutCCW i = !(D.oddOutToEvenOutCCW i)
    · exact h1 D E hp hu hr
    · obtain ⟨i, hi⟩ := not_forall.mp hr
      obtain ⟨j, hj⟩ := not_forall.mp hs
      have heq : E.oddOutToEvenOutCCW i = D.oddOutToEvenOutCCW i := by
        cases ha : E.oddOutToEvenOutCCW i <;> cases hb : D.oddOutToEvenOutCCW i <;>
          simp_all
      exact h2 D E hD hE hp hu ⟨i, heq⟩ ⟨j, hj⟩

end OMA.R_mo_379806_R1
