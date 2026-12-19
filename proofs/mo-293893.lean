import OMAStatements.S_mo_293893

open OMA.S_mo_293893
open Set Metric
open scoped ContinuousMap

namespace OMA.P_mo_293893
noncomputable section

private lemma pointCurvesEmpty : IsEmpty (Curve Unit) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨x, _, y, _, hxy⟩ := c.property.2.2
  exact hxy (CofiniteTopology.of.symm.injective (Subsingleton.elim _ _))

private def lineCurve : Curve (OnePoint ℂ) := by
  refine ⟨univ, isClosed_univ, IrreducibleSpace.isIrreducible_univ _, ?_⟩
  exact ⟨CofiniteTopology.of (OnePoint.infty : OnePoint ℂ), trivial,
    CofiniteTopology.of ((0 : ℂ) : OnePoint ℂ), trivial,
    fun h => OnePoint.coe_ne_infty 0 (CofiniteTopology.of.injective h).symm⟩

private lemma lineCurve_unique (c : Curve (OnePoint ℂ)) : c = lineCurve := by
  apply Subtype.ext
  change c.val = univ
  rcases CofiniteTopology.isClosed_iff.mp c.property.1 with h | h
  · exact h
  · exact (c.property.2.1.2.isPreconnected.infinite_of_nontrivial c.property.2.2 h).elim

private lemma lawsonPoint_zero (n : ℕ) (hn : n ≤ 2) :
    Subsingleton (lawsonOne Unit n) := by
  by_cases h : 2 ≤ n
  · have hn' : n = 2 := by omega
    subst n
    let := pointCurvesEmpty
    let : Subsingleton (Effective Unit) := by
      change Subsingleton (Curve Unit →₀ ℕ)
      infer_instance
    let : Subsingleton (Cycles Unit) :=
      inferInstanceAs (Subsingleton (Quotient (cycleSetoid Unit)))
    let : Subsingleton (ZerothHomotopy (Cycles Unit)) :=
      inferInstanceAs (Subsingleton (Quotient (pathSetoid (Cycles Unit))))
    rw [lawsonOne, if_pos h]
    exact (HomotopyGroup.pi0EquivZerothHomotopy (X := Cycles Unit)
      (x := zeroCycle Unit)).injective.subsingleton
  · rw [lawsonOne, if_neg h]
    infer_instance

private def coefficient (X : Type) (c : Curve X) : Cycles X → ℤ :=
  Quotient.lift
    (fun a : Effective X × Effective X =>
      Int.ofNat (Finsupp.toFun a.1 c) - Int.ofNat (Finsupp.toFun a.2 c))
    (by
      change ∀ a b : (Curve X →₀ ℕ) × (Curve X →₀ ℕ),
        a.1 + b.2 = b.1 + a.2 →
          Int.ofNat (a.1 c) - Int.ofNat (a.2 c) =
            Int.ofNat (b.1 c) - Int.ofNat (b.2 c)
      intro a b hab
      have h := congrArg (fun f : Curve X →₀ ℕ => f c) hab
      simp only [Finsupp.add_apply] at h
      change (↑(a.1 c) : ℤ) - ↑(a.2 c) = ↑(b.1 c) - ↑(b.2 c)
      omega)

private lemma coefficient_continuous (X : Type) (c : Curve X) :
    Continuous (coefficient X c) := by
  unfold coefficient
  exact (continuous_of_discreteTopology).quotient_lift _

private lemma lawsonLine_nonzero : ¬ Subsingleton (lawsonOne (OnePoint ℂ) 2) := by
  intro h
  let generator : Effective (OnePoint ℂ) := Finsupp.single lineCurve 1
  let cycle : Cycles (OnePoint ℂ) := Quotient.mk (cycleSetoid _) (generator, 0)
  let zero := zeroCycle (OnePoint ℂ)
  have hpi : Subsingleton (HomotopyGroup (Fin 0) (Cycles (OnePoint ℂ)) zero) := by
    simpa only [lawsonOne, if_pos (show 2 ≤ (2 : ℕ) by decide), Nat.sub_self] using h
  let := hpi
  let e := HomotopyGroup.pi0EquivZerothHomotopy (X := Cycles (OnePoint ℂ)) (x := zero)
  let : Subsingleton (ZerothHomotopy (Cycles (OnePoint ℂ))) := e.symm.injective.subsingleton
  have hj : Joined cycle zero :=
    Quotient.exact (show ZerothHomotopy.mk cycle = ZerothHomotopy.mk zero from
      Subsingleton.elim _ _)
  obtain ⟨p⟩ := hj.map (coefficient_continuous _ lineCurve)
  have hvalues : coefficient _ lineCurve cycle = coefficient _ lineCurve zero := by
    simpa only [Path.source, Path.target] using
      TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1
  change (Finsupp.single lineCurve (1 : ℕ) lineCurve : ℤ) - 0 = 0 at hvalues
  classical
  simp at hvalues

private lemma exact_middle_zero {A B C : AddCommGrpCat.{0}}
    (f : A →+ B) (g : B →+ C) (h : Function.Exact f g)
    (hA : Subsingleton A) (hC : Subsingleton C) : Subsingleton B := by
  have hz (b : B) : b = 0 := by
    obtain ⟨a, ha⟩ := (h b).mp (hC.elim (g b) 0)
    rw [← ha, hA.elim a 0, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

private lemma transfer_zero (E : HomologyData) (n : ℕ) (X Y : TopCat.{0})
    (e : X ≃ₕ Y) (h : Subsingleton (E.H n Y)) : Subsingleton (E.H n X) := by
  let := h
  obtain ⟨e'⟩ := E.homotopy n X Y e
  exact e'.injective.subsingleton

private def boundaryHomeo (k : ℕ) : diskBoundary k ≃ₜ Sphere k where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, sphere_subset_closedBall x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def spherePoint (k : ℕ) : Sphere k :=
  ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩

private lemma sphereZeroFinite : Finite (Sphere 0) := by
  let : Fintype (EuclideanSpace ℝ (Fin 0)) := Fintype.ofSubsingleton 0
  let e := onePointEquivSphereOfFinrankEq (ι := Fin 1)
    (V := EuclideanSpace ℝ (Fin 0)) (by simp)
  exact Finite.of_equiv _ e.toEquiv

private lemma sphere_step (E : HomologyData) (n k : ℕ)
    (hpt : Subsingleton (E.H (n + 1) (TopCat.of Unit)))
    (hprev : Subsingleton (E.H n (TopCat.of (Sphere k)))) :
    Subsingleton (E.H (n + 1) (TopCat.of (Sphere (k + 1)))) := by
  have : ContractibleSpace (Disk (k + 1)) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self (by norm_num)⟩
  obtain ⟨diskEquiv⟩ := ContractibleSpace.hequiv_unit (X := Disk (k + 1))
  have hDisk := transfer_zero E (n + 1) (TopCat.of (Disk (k + 1))) (TopCat.of Unit)
    diskEquiv hpt
  let D := TopCat.of (Disk (k + 1))
  let B : Set D := diskBoundary k
  have hBoundary := transfer_zero E n (TopCat.of B) (TopCat.of (Sphere k))
    (boundaryHomeo k).toHomotopyEquiv hprev
  have hRelDisk := exact_middle_zero (E.toRelative (n + 1) D B) (E.boundary n D B)
    (E.exactRelative n D B) hDisk hBoundary
  let S := TopCat.of (Sphere (k + 1))
  let P : Set S := {spherePoint (k + 1)}
  obtain ⟨collapse⟩ := E.collapseDisk (n + 1) k (spherePoint (k + 1))
  let := hRelDisk
  have hRelSphere : Subsingleton (E.R (n + 1) S P) := collapse.symm.injective.subsingleton
  have : Nonempty P := ⟨⟨spherePoint (k + 1), mem_singleton _⟩⟩
  have : Subsingleton P := Set.subsingleton_singleton.coe_sort
  obtain ⟨pointEquiv⟩ := ContractibleSpace.hequiv_unit (X := P)
  have hPoint := transfer_zero E (n + 1) (TopCat.of P) (TopCat.of Unit) pointEquiv hpt
  exact exact_middle_zero (E.incl (n + 1) S P) (E.toRelative (n + 1) S P)
    (E.exactAbsolute (n + 1) S P) hPoint hRelSphere

end

end OMA.P_mo_293893

open OMA.P_mo_293893

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293893.main) := by
  rintro ⟨E, pointAgreement, lineAgreement⟩
  have hpt (n : ℕ) (hn : n ≤ 2) : Subsingleton (E.H n (TopCat.of Unit)) := by
    let := lawsonPoint_zero n hn
    obtain ⟨e⟩ := pointAgreement n
    exact e.injective.subsingleton
  let := sphereZeroFinite
  have h0 := E.finiteDiscrete 0 (TopCat.of (Sphere 0)) sphereZeroFinite
    (inferInstanceAs (DiscreteTopology (Sphere 0))) (hpt 0 (by decide))
  have h1 := sphere_step E 0 0 (hpt 1 (by decide)) h0
  have h2 := sphere_step E 1 1 (hpt 2 (by decide)) h1
  let e := onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ)
    (by simp [Complex.finrank_real_complex])
  let := transfer_zero E 2 (TopCat.of (OnePoint ℂ)) (TopCat.of (Sphere 2))
    e.toHomotopyEquiv h2
  obtain ⟨comparison⟩ := lineAgreement 2
  exact lawsonLine_nonzero comparison.symm.injective.subsingleton
