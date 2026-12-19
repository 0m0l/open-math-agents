import OMAStatements.S_mo_343634

/-
Crux.
  ∀ (X : Type u) (S : ChenStructure X) (a b : PlotPoints S),
    evaluate a = evaluate b →
      Quot.mk (PlotRelation (S := S)) a = Quot.mk (PlotRelation (S := S)) b
The representative for each evaluation fiber is the zero-dimensional plot at that value.
-/

open OMA.S_mo_343634

universe u

private def pointDomain : ConvexDomain 0 :=
  ⟨Set.univ, convex_univ, by rw [interior_univ]; exact Set.univ_nonempty⟩

private def pointMark {X : Type u} (S : ChenStructure X) (x : X) : PlotPoints S :=
  ⟨⟨0, pointDomain, fun _ => x, S.constant pointDomain x⟩, ⟨0, Set.mem_univ _⟩⟩

private theorem pointMark_quot {X : Type u} {S : ChenStructure X} (a : PlotPoints S) :
    Quot.mk (PlotRelation (S := S)) (pointMark S (evaluate a)) = Quot.mk _ a := by
  apply Quot.sound
  exact ⟨fun _ => a.2, ⟨fun _ => a.2.val, contDiffOn_const, fun _ => rfl⟩, rfl, rfl⟩

private def plotHomeomorph {X : Type u} (S : ChenStructure X) :
    PlotColimit S ≃ₜ PlotTopology S where
  toFun := Quot.lift evaluate (by
    rintro a b ⟨f, _, h, hf⟩
    exact (congrFun h a.2).symm.trans (congrArg b.1.map hf))
  invFun := fun x => Quot.mk _ (pointMark S x)
  left_inv := fun q => Quot.inductionOn q pointMark_quot
  right_inv := fun _ => rfl
  continuous_toFun := continuous_quot_lift _ continuous_coinduced_rng
  continuous_invFun := by
    apply continuous_coinduced_dom.2
    have h : (fun x => Quot.mk (PlotRelation (S := S)) (pointMark S x)) ∘ evaluate =
        Quot.mk (PlotRelation (S := S)) := funext pointMark_quot
    exact Eq.mpr (congrArg (fun f : PlotPoints S → PlotColimit S => Continuous f) h)
      continuous_quot_mk

section
variable {A B D : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]

private theorem components_comp (f : C(A, B)) (g : C(B, D)) (p : ZerothHomotopy A) :
    mapComponents g (mapComponents f p) = mapComponents (g.comp f) p := by
  induction p using ZerothHomotopy.rec with
  | mk x => rfl

private theorem components_id (p : ZerothHomotopy A) :
    mapComponents (ContinuousMap.id A) p = p := by
  induction p using ZerothHomotopy.rec with
  | mk x => rfl

private theorem pi_comp (f : C(A, B)) (g : C(B, D)) (n : ℕ) (x : A)
    (p : HomotopyGroup.Pi n A x) :
    mapHomotopyGroup g n (f x) (mapHomotopyGroup f n x p) =
      mapHomotopyGroup (g.comp f) n x p := by
  induction p using Quotient.inductionOn with
  | _ p => rfl

private def basedPi (f : C(A, B)) (n : ℕ) (x : A) (y : B) (h : f x = y) :
    HomotopyGroup.Pi n A x → HomotopyGroup.Pi n B y := by
  subst y
  exact mapHomotopyGroup f n x

private theorem basedPi_comp (f : C(A, B)) (g : C(B, D)) (n : ℕ)
    (x : A) (y : B) (z : D) (hf : f x = y) (hg : g y = z)
    (p : HomotopyGroup.Pi n A x) :
    basedPi g n y z hg (basedPi f n x y hf p) =
      basedPi (g.comp f) n x z ((congrArg g hf).trans hg) p := by
  subst y
  subst z
  exact pi_comp f g n x p

private theorem basedPi_id (f : C(A, A)) (hf : ∀ x, f x = x)
    (n : ℕ) (x : A) (p : HomotopyGroup.Pi n A x) :
    basedPi f n x x (hf x) p = p := by
  have h : f = ContinuousMap.id A := ContinuousMap.ext hf
  subst f
  induction p using Quotient.inductionOn with
  | _ p => rfl

private theorem components_homeomorph (e : A ≃ₜ B) :
    Function.Bijective (mapComponents (e : C(A, B))) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨mapComponents (e.symm : C(B, A)), ?_, ?_⟩
  · intro p
    rw [components_comp, show (e.symm : C(B, A)).comp (e : C(A, B)) =
      ContinuousMap.id A from ContinuousMap.ext e.symm_apply_apply, components_id]
  · intro p
    rw [components_comp, show (e : C(A, B)).comp (e.symm : C(B, A)) =
      ContinuousMap.id B from ContinuousMap.ext e.apply_symm_apply, components_id]

private theorem pi_homeomorph (e : A ≃ₜ B) (n : ℕ) (x : A) :
    Function.Bijective (mapHomotopyGroup (e : C(A, B)) n x) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨basedPi (e.symm : C(B, A)) n (e x) x (e.symm_apply_apply x), ?_, ?_⟩
  · intro p
    change basedPi (e.symm : C(B, A)) n (e x) x _
      (basedPi (e : C(A, B)) n x (e x) rfl p) = p
    rw [basedPi_comp]
    exact basedPi_id _ e.symm_apply_apply n x p
  · intro p
    change basedPi (e : C(A, B)) n x (e x) rfl
      (basedPi (e.symm : C(B, A)) n (e x) x _ p) = p
    rw [basedPi_comp]
    exact basedPi_id _ e.apply_symm_apply n (e x) p

end

theorem OMA.solution : type_of% @OMA.S_mo_343634.main := by
  intro X _ S h hw
  let e := plotHomeomorph S
  let f : C(PlotColimit S, PlotTopology S) := e
  change IsWeakHomotopyEquivalence ((topologyComparison S h).comp f)
  constructor
  · have hc : mapComponents ((topologyComparison S h).comp f) =
        mapComponents (topologyComparison S h) ∘ mapComponents f :=
      funext fun p => (components_comp _ _ p).symm
    rw [hc]
    exact hw.1.comp (components_homeomorph e)
  · intro x n hn
    have hp : mapHomotopyGroup ((topologyComparison S h).comp f) n x =
        mapHomotopyGroup (topologyComparison S h) n (e x) ∘
          mapHomotopyGroup f n x :=
      funext fun p => (pi_comp _ _ n x p).symm
    rw [hp]
    exact (hw.2 (e x) n hn).comp (pi_homeomorph e n x)
