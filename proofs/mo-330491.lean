import OMAStatements.S_mo_330491
import Mathlib

namespace OMA.P_mo_330491

open CategoryTheory Function OMA.S_mo_330491

private abbrev hom {X Y : TopAddMon} (f : X ⟶ Y) : ContinuousAddMonoidHom X Y := f

private theorem hom_ext {X Y : TopAddMon} {f g : X ⟶ Y}
    (h : ∀ x, hom f x = hom g x) : f = g :=
  ContinuousAddMonoidHom.ext (f := hom f) (g := hom g) h

private theorem hom_apply {X Y : TopAddMon} {f g : X ⟶ Y} (h : f = g) (x : X) :
    hom f x = hom g x := congrArg (fun k : X ⟶ Y => hom k x) h

private abbrev naturals : TopAddMon := ⟨ℕ⟩

private def natHom (X : TopAddMon) (x : X) : naturals ⟶ X :=
  ⟨{ toFun := fun n => n • x
     map_zero' := zero_nsmul x
     map_add' := fun m n => add_nsmul x m n }, continuous_of_discreteTopology⟩

private theorem natHom_one (X : TopAddMon) (x : X) : hom (natHom X x) 1 = x :=
  one_nsmul x

private theorem natHom_ext {X : TopAddMon} {f g : naturals ⟶ X}
    (h : hom f 1 = hom g 1) :
    f = g := by
  apply hom_ext
  intro n
  change ℕ at n
  induction n with
  | zero => simp only [map_zero]
  | succ n ih => simp only [map_add, ih, h]

private theorem natPostcomp_bijective {X Y : TopAddMon} (e : X ⟶ Y) :
    Bijective (fun f : naturals ⟶ X => f ≫ e) ↔ Bijective (hom e) := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro x y hxy
      have h : natHom X x ≫ e = natHom X y ≫ e := by
        apply natHom_ext
        change hom e (hom (natHom X x) 1) = hom e (hom (natHom X y) 1)
        exact ((congrArg (hom e) (natHom_one X x)).trans hxy).trans
          (congrArg (hom e) (natHom_one X y)).symm
      exact (natHom_one X x).symm.trans ((hom_apply (hinj h) 1).trans (natHom_one X y))
    · intro y
      obtain ⟨f, hf⟩ := hsurj (natHom Y y)
      refine ⟨hom f 1, ?_⟩
      have h := hom_apply hf 1
      change hom e (hom f 1) = hom (natHom Y y) 1 at h
      exact h.trans (natHom_one Y y)
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro f g hfg
      apply natHom_ext
      exact hinj (hom_apply hfg 1)
    · intro g
      obtain ⟨x, hx⟩ := hsurj (hom g 1)
      refine ⟨natHom X x, natHom_ext ?_⟩
      change hom e (hom (natHom X x) 1) = hom g 1
      exact (congrArg (hom e) (natHom_one X x)).trans hx

private theorem epi_of_surjective {X Y : TopAddMon} (e : X ⟶ Y)
    (h : Surjective (hom e)) : Epi e := by
  constructor
  intro Z f g hfg
  apply hom_ext
  intro y
  obtain ⟨x, rfl⟩ := h y
  exact hom_apply hfg x

private theorem mono_of_injective {X Y : TopAddMon} (m : X ⟶ Y)
    (h : Injective (hom m)) : Mono m := by
  constructor
  intro Z f g hfg
  exact hom_ext (fun x => h (hom_apply hfg x))

private theorem extremal_of_strong {X Y : TopAddMon} (m : X ⟶ Y) [StrongMono m] :
    IsExtremalMono m := by
  refine ⟨inferInstance, ?_⟩
  intro Z e g fac he
  have : Epi e := he
  have sq : CommSq (𝟙 X) e m g := ⟨by simpa only [Category.id_comp] using fac.symm⟩
  have left : e ≫ sq.lift = 𝟙 X := sq.fac_left
  refine ⟨⟨sq.lift, left, (cancel_epi e).1 ?_⟩⟩
  rw [← Category.assoc, left, Category.id_comp, Category.comp_id]

private theorem usual_extremal : IsExtremalFor naturals usualInclusion := by
  refine ⟨mono_of_injective _ Subtype.val_injective, ?_⟩
  intro Z e g fac h
  let equiv : usualNonnegative ≃+ Z :=
    AddEquiv.ofBijective (hom e).toAddMonoidHom ((natPostcomp_bijective e).1 h)
  have comp_eq : (fun z : Z => ((equiv.symm z : NNReal) : ℝ)) = fun z : Z => hom g z := by
    funext z
    have hz := hom_apply fac (equiv.symm z)
    change hom g (equiv (equiv.symm z)) = ((equiv.symm z : NNReal) : ℝ) at hz
    rw [equiv.apply_symm_apply] at hz
    exact hz.symm
  have hc : Continuous (equiv.symm : Z → usualNonnegative) := by
    apply NNReal.isEmbedding_coe.continuous_iff.2
    change Continuous (fun z : Z => ((equiv.symm z : NNReal) : ℝ))
    rw [comp_eq]
    exact (hom g).continuous_toFun
  let inverse : Z ⟶ usualNonnegative := ⟨equiv.symm.toAddMonoidHom, hc⟩
  exact ⟨⟨inverse, hom_ext equiv.symm_apply_apply, hom_ext equiv.apply_symm_apply⟩⟩

private def toUsual : discreteNonnegative ⟶ usualNonnegative := by
  letI : DiscreteTopology discreteNonnegative := ⟨rfl⟩
  exact ⟨AddMonoidHom.id NNReal, continuous_of_discreteTopology⟩

private theorem discrete_not_extremal : ¬ IsExtremalFor naturals discreteInclusion := by
  intro h
  have hbij : Bijective (hom toUsual) := bijective_id
  have hiso : IsIso toUsual := h.2 usualNonnegative toUsual usualInclusion
    (hom_ext fun _ => rfl) ((natPostcomp_bijective toUsual).2 hbij)
  obtain ⟨⟨inverse, left, _⟩⟩ := hiso
  have : DiscreteTopology discreteNonnegative := ⟨rfl⟩
  have : PreconnectedSpace usualNonnegative := inferInstanceAs (PreconnectedSpace NNReal)
  have same : hom inverse (0 : NNReal) = hom inverse (1 : NNReal) :=
    TotallyDisconnectedSpace.eq_of_continuous
    (α := usualNonnegative) (β := discreteNonnegative) (hom inverse)
    (hom inverse).continuous_toFun (0 : NNReal) (1 : NNReal)
  have h0 : hom inverse (0 : NNReal) = (0 : NNReal) := hom_apply left (0 : NNReal)
  have h1 : hom inverse (1 : NNReal) = (1 : NNReal) := hom_apply left (1 : NNReal)
  exact (zero_ne_one : (0 : NNReal) ≠ 1) (h0.symm.trans (same.trans h1))

end OMA.P_mo_330491

open CategoryTheory OMA.S_mo_330491 OMA.P_mo_330491 in
theorem OMA.solution : type_of% @OMA.S_mo_330491.main := by
  refine ⟨naturals, ?_, usual_extremal, discrete_not_extremal⟩
  intro X Y m hm
  have hext : IsExtremalMono m := hm.elim (fun hs => @extremal_of_strong X Y m hs) id
  refine ⟨hext.1, ?_⟩
  intro Z e g fac h
  exact hext.2 Z e g fac (epi_of_surjective e ((natPostcomp_bijective e).1 h).2)
