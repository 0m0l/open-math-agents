import OMAStatements.S_mo_155161

/-!
# Proof for MO 155161: G-equivariant derived functors and exactness of G-invariants
-/

namespace OMA.P_mo_155161

open OMA.S_mo_155161

section ReynoldsAndExactness

variable {k G : Type} [Field k] [Group G] [Fintype G]

private lemma reynolds_inv (M : GModule k G) (x : M.carrier) (g : G) :
    M.act g (reynolds M x) = reynolds M x := by
  change M.act g (((Fintype.card G : k)⁻¹) • ∑ h : G, M.act h x) =
         ((Fintype.card G : k)⁻¹) • ∑ h : G, M.act h x
  rw [map_smul, map_sum]
  congr 1
  have hact : ∀ h : G, M.act g (M.act h x) = M.act (g * h) x := fun h => (M.act_mul g h x).symm
  simp_rw [hact]
  exact Fintype.sum_equiv (Equiv.mulLeft g) (fun h => M.act (g * h) x) (fun h => M.act h x)
    (fun _ => rfl)

private lemma reynolds_fix (hG : (Fintype.card G : k) ≠ 0)
    (M : GModule k G) (x : M.carrier) (hx : ∀ g : G, M.act g x = x) :
    reynolds M x = x := by
  change ((Fintype.card G : k)⁻¹) • ∑ g : G, M.act g x = x
  simp_rw [hx]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hG, one_smul]

private lemma reynolds_nat (M N : GModule k G) (f : GLinearMap M N) (x : M.carrier) :
    f.toLinearMap (reynolds M x) = reynolds N (f.toLinearMap x) := by
  change f.toLinearMap (((Fintype.card G : k)⁻¹) • ∑ g : G, M.act g x) =
         ((Fintype.card G : k)⁻¹) • ∑ g : G, N.act g (f.toLinearMap x)
  rw [map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact f.map_act g x

private lemma invMap_exact (hG : (Fintype.card G : k) ≠ 0)
    (A B C : GModule k G) (f : GLinearMap A B) (g : GLinearMap B C)
    (hex : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap) :
    LinearMap.range (invMap f) = LinearMap.ker (invMap g) := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    change invMap g (invMap f a) = 0
    apply Subtype.ext
    have hmem : f.toLinearMap a.1 ∈ LinearMap.ker g.toLinearMap := by
      rw [← hex]
      exact ⟨a.1, rfl⟩
    exact hmem
  · intro hy
    have hker : y.1 ∈ LinearMap.ker g.toLinearMap := congrArg Subtype.val hy
    rw [← hex] at hker
    rcases hker with ⟨a, ha⟩
    refine ⟨⟨reynolds A a, fun h => reynolds_inv A a h⟩, ?_⟩
    apply Subtype.ext
    change f.toLinearMap (reynolds A a) = y.1
    rw [reynolds_nat A B f a, ha, reynolds_fix hG B y.1 y.2]

private lemma invMap_surj (hG : (Fintype.card G : k) ≠ 0)
    (M N : GModule k G) (f : GLinearMap M N)
    (hf : Function.Surjective f.toLinearMap) :
    Function.Surjective (invMap f) := by
  intro y
  rcases hf y.1 with ⟨x, hx⟩
  refine ⟨⟨reynolds M x, fun g => reynolds_inv M x g⟩, ?_⟩
  apply Subtype.ext
  change f.toLinearMap (reynolds M x) = y.1
  rw [reynolds_nat M N f x, hx, reynolds_fix hG N y.1 y.2]

private lemma h1_vanish (hG : (Fintype.card G : k) ≠ 0)
    (M : GModule k G) (c : G → M.carrier) (hc : IsOneCocycle M c) :
    IsOneCoboundary M c := by
  refine ⟨-((Fintype.card G : k)⁻¹) • ∑ h : G, c h, ?_⟩
  intro g
  have hsum : ∑ h : G, M.act g (c h) = (∑ h : G, c h) - (Fintype.card G : k) • c g := by
    have hpt : ∀ h : G, M.act g (c h) = c (g * h) - c g := fun h => by
      have := hc g h
      exact eq_sub_of_add_eq' this.symm
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft g) (fun h => c (g * h)) c (fun _ => rfl)
  symm
  calc M.act g (-((Fintype.card G : k)⁻¹) • ∑ h : G, c h) -
        (-((Fintype.card G : k)⁻¹) • ∑ h : G, c h)
      = (-((Fintype.card G : k)⁻¹)) • ∑ h : G, M.act g (c h) -
        (-((Fintype.card G : k)⁻¹) • ∑ h : G, c h) := by rw [map_smul, map_sum]
    _ = (-((Fintype.card G : k)⁻¹)) • ((∑ h : G, c h) - (Fintype.card G : k) • c g) -
        (-((Fintype.card G : k)⁻¹) • ∑ h : G, c h) := by rw [hsum]
    _ = (-((Fintype.card G : k)⁻¹)) • (-((Fintype.card G : k) • c g)) := by
        rw [smul_sub, sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-_),
            ← add_assoc, add_neg_cancel, zero_add, smul_neg]
    _ = ((Fintype.card G : k)⁻¹ * (Fintype.card G : k)) • c g := by
        rw [smul_neg, neg_smul, neg_neg, smul_smul]
    _ = c g := by rw [inv_mul_cancel₀ hG, one_smul]

end ReynoldsAndExactness

section CohomologyAndQuasiIso

variable {k G : Type} [Field k] [Group G] [Fintype G]

private lemma cohomComparison_inj (hG : (Fintype.card G : k) ≠ 0)
    (C : GComplex k G) (n : ℤ) :
    Function.Injective (cohomComparison C n) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  refine Quotient.inductionOn q (fun z hz => ?_) hq
  have hz0 : Submodule.Quotient.mk (invCocyclesToCocycles C n z) = (0 : Cohom C n) :=
    congrArg Subtype.val hz
  rw [Submodule.Quotient.mk_eq_zero] at hz0
  rcases hz0 with ⟨x, hx⟩
  have hdx : (C.d n).toLinearMap x = z.1.1 := congrArg Subtype.val hx
  change Submodule.Quotient.mk z = (0 : CohomInv C n)
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨⟨reynolds (C.obj n) x, fun g => reynolds_inv (C.obj n) x g⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change (C.d n).toLinearMap (reynolds (C.obj n) x) = z.1.1
  rw [reynolds_nat (C.obj n) (C.obj (n + 1)) (C.d n) x, hdx,
      reynolds_fix hG (C.obj (n + 1)) z.1.1 z.1.2]

private lemma cohomComparison_surj (hG : (Fintype.card G : k) ≠ 0)
    (C : GComplex k G) (n : ℤ) :
    Function.Surjective (cohomComparison C n) := by
  rintro ⟨q, hq⟩
  refine Quotient.inductionOn q (fun z hz => ?_) hq
  let z' : invCocycles C n :=
    ⟨⟨reynolds (C.obj (n + 1)) z.1, fun g => reynolds_inv (C.obj (n + 1)) z.1 g⟩, by
      change invMap (C.d (n + 1)) ⟨reynolds (C.obj (n + 1)) z.1, _⟩ = 0
      apply Subtype.ext
      change (C.d (n + 1)).toLinearMap (reynolds (C.obj (n + 1)) z.1) = 0
      rw [reynolds_nat (C.obj (n + 1)) (C.obj (n + 1 + 1)) (C.d (n + 1)) z.1, z.2, map_zero]⟩
  refine ⟨Submodule.Quotient.mk z', ?_⟩
  apply Subtype.ext
  change Submodule.Quotient.mk (invCocyclesToCocycles C n z') = Submodule.Quotient.mk z
  have hz'_eq : invCocyclesToCocycles C n z' =
      ((Fintype.card G : k)⁻¹) • ∑ g : G, cocyclesAct C n g z := by
    apply Subtype.ext
    change ((Fintype.card G : k)⁻¹) • ∑ g : G, (C.obj (n + 1)).act g z.1 =
           (((Fintype.card G : k)⁻¹) • ∑ g : G, cocyclesAct C n g z).1
    rw [Submodule.coe_smul_of_tower, AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [hz'_eq]
  change (coboundaries C n).mkQ (((Fintype.card G : k)⁻¹) • ∑ g : G, cocyclesAct C n g z) =
         (coboundaries C n).mkQ z
  rw [map_smul, map_sum]
  have hterm : ∀ g : G, (coboundaries C n).mkQ (cocyclesAct C n g z) = (coboundaries C n).mkQ z :=
    fun g => hz g
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hG, one_smul]

private lemma cohomComparison_bij (hG : (Fintype.card G : k) ≠ 0)
    (C : GComplex k G) (n : ℤ) :
    Function.Bijective (cohomComparison C n) :=
  ⟨cohomComparison_inj hG C n, cohomComparison_surj hG C n⟩

private def inducedCohomGMap {C D : GComplex k G} (φ : GComplexMap C D) (n : ℤ) :
    GLinearMap (cohomGModule C n) (cohomGModule D n) where
  toLinearMap := inducedCohomMap φ n
  map_act g q := Quotient.inductionOn q fun z => by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    apply Subtype.ext
    exact (φ.f (n + 1)).map_act g z.1

omit [Fintype G] in
private lemma cohomComparison_natural {C D : GComplex k G} (φ : GComplexMap C D) (n : ℤ)
    (q : CohomInv C n) :
    cohomComparison D n (inducedCohomInvMap φ n q) =
      invMap (inducedCohomGMap φ n) (cohomComparison C n q) := by
  refine Quotient.inductionOn q fun z => ?_
  apply Subtype.ext
  rfl

private lemma quasiIso_inv (hG : (Fintype.card G : k) ≠ 0)
    {C D : GComplex k G} (φ : GComplexMap C D)
    (hφ : ∀ n : ℤ, Function.Bijective (inducedCohomMap φ n)) (n : ℤ) :
    Function.Bijective (inducedCohomInvMap φ n) := by
  have hcompC := cohomComparison_bij hG C n
  have hcompD := cohomComparison_bij hG D n
  have hinv_inj : Function.Injective (invMap (inducedCohomGMap φ n)) := by
    intro x y hxy
    apply Subtype.ext
    exact (hφ n).1 (congrArg Subtype.val hxy)
  have hinv_surj : Function.Surjective (invMap (inducedCohomGMap φ n)) :=
    invMap_surj hG (cohomGModule C n) (cohomGModule D n) (inducedCohomGMap φ n) (hφ n).2
  constructor
  · intro x y hxy
    have h1 : cohomComparison D n (inducedCohomInvMap φ n x) =
              cohomComparison D n (inducedCohomInvMap φ n y) := congrArg _ hxy
    rw [cohomComparison_natural, cohomComparison_natural] at h1
    exact hcompC.1 (hinv_inj h1)
  · intro w
    rcases hinv_surj (cohomComparison D n w) with ⟨u, hu⟩
    rcases hcompC.2 u with ⟨x, hx⟩
    refine ⟨x, hcompD.1 ?_⟩
    rw [cohomComparison_natural, hx, hu]

end CohomologyAndQuasiIso

section Sharpness

private lemma augComplex_cohom_trivial (k : Type) [Field k] (p : ℕ) (hp : 2 ≤ p)
    (x : invSubmodule (cohomGModule (augComplex k p hp) 0)) : x = 0 := by
  rcases x with ⟨q, _⟩
  apply Subtype.ext
  change q = 0
  refine Quotient.inductionOn q fun z => ?_
  change Submodule.Quotient.mk z = (0 : Cohom (augComplex k p hp) 0)
  rw [Submodule.Quotient.mk_eq_zero]
  let v : Fin p → k := fun i => if i.1 = 0 then z.1 else 0
  refine ⟨v, ?_⟩
  apply Subtype.ext
  change (∑ i : Fin p, v i) = z.1
  let i0 : Fin p := ⟨0, by omega⟩
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin p)), i ≠ i0 → v i = 0 := by
    intro i _ hne
    have hi : i.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
    simp [v, hi]
  rw [Finset.sum_eq_single i0 hzero (fun h => (h (Finset.mem_univ i0)).elim)]
  simp [v, i0]
  rfl

private lemma augComplex_cohomInv_nontrivial (k : Type) [Field k] (p : ℕ) (hp : 2 ≤ p)
    (hpk : (p : k) = 0) :
    ∃ y : CohomInv (augComplex k p hp) 0, y ≠ 0 := by
  let z1 : invCocycles (augComplex k p hp) 0 :=
    ⟨⟨(1 : k), fun _ => rfl⟩, rfl⟩
  refine ⟨Submodule.Quotient.mk z1, ?_⟩
  intro h0
  rw [Submodule.Quotient.mk_eq_zero] at h0
  rcases h0 with ⟨v, hv⟩
  have hvsum : (∑ i : Fin p, v.1 i) = (1 : k) := congrArg (fun u => u.1.1) hv
  let i0 : Fin p := ⟨0, by omega⟩
  have hconst : ∀ i : Fin p, v.1 i = v.1 i0 := fun i => by
    have hact := congrFun (v.2 ⟨i⟩) i0
    have hidx : (⟨(i0.1 + i.1) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = i := by
      apply Fin.ext
      dsimp only [i0]
      simp [Nat.mod_eq_of_lt i.2]
    change v.1 ⟨(i0.1 + i.1) % p, _⟩ = v.1 i0 at hact
    rw [hidx] at hact
    exact hact
  simp_rw [hconst] at hvsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpk, zero_mul] at hvsum
  exact zero_ne_one hvsum

private lemma augComplex_not_iso (k : Type) [Field k] (p : ℕ) (hp : 2 ≤ p)
    (hpk : (p : k) = 0) :
    IsEmpty (CohomInv (augComplex k p hp) 0 ≃ₗ[k]
      invSubmodule (cohomGModule (augComplex k p hp) 0)) := by
  refine ⟨fun e => ?_⟩
  rcases augComplex_cohomInv_nontrivial k p hp hpk with ⟨y, hy⟩
  have he : e y = 0 := augComplex_cohom_trivial k p hp (e y)
  exact hy (e.injective (he.trans (map_zero e).symm))

end Sharpness

end OMA.P_mo_155161

theorem OMA.solution : type_of% @OMA.S_mo_155161.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k G _ _ _ hG
    exact ⟨OMA.P_mo_155161.reynolds_inv,
           OMA.P_mo_155161.reynolds_fix hG,
           OMA.P_mo_155161.reynolds_nat,
           OMA.P_mo_155161.invMap_exact hG,
           OMA.P_mo_155161.invMap_surj hG,
           OMA.P_mo_155161.h1_vanish hG⟩
  · intro k G _ _ _ hG C n
    exact OMA.P_mo_155161.cohomComparison_bij hG C n
  · intro k G _ _ _ hG C D φ hφ n
    exact OMA.P_mo_155161.quasiIso_inv hG φ hφ n
  · intro k _ p hp hpk
    exact ⟨OMA.P_mo_155161.augComplex_cohom_trivial k p hp,
           OMA.P_mo_155161.augComplex_cohomInv_nontrivial k p hp hpk,
           OMA.P_mo_155161.augComplex_not_iso k p hp hpk⟩
