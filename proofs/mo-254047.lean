import OMAStatements.S_mo_254047

open scoped BigOperators

namespace MO254047

open AddMonoidAlgebra

set_option maxHeartbeats 1500000 in
/-- Flatness descends to intersections of principal translates in cancellative monoids. -/
theorem commonPredecessor {A B R : Type*} [AddCommMonoid A] [IsCancelAdd A]
    [AddCommMonoid B] [IsCancelAdd B] [CommRing R] [Nontrivial R]
    (u : A →+ B) (hu : Function.Injective u)
    (hflat : (mapDomainRingHom R u).Flat)
    {a a' : A} {b b' : B} (h : u a + b = u a' + b') :
    ∃ (c : B) (d d' : A), u d + c = b ∧ u d' + c = b' := by
  classical
  let g := mapDomainRingHom R u
  let alg : Algebra R[A] R[B] := g.toAlgebra
  have flat : @Module.Flat R[A] R[B] _ _ alg.toModule := hflat
  let f : Fin 2 → R[A] := ![single a 1, -single a' 1]
  let x : Fin 2 → R[B] := ![single b 1, single b' 1]
  have hsmul (q : R[A]) (y : R[B]) : q • y = g q * y := rfl
  have hsingle (d : A) : g (single d 1) = single (u d) 1 :=
    mapDomain_single
  have rel : ∑ i, f i • x i = 0 := by
    simp [Fin.sum_univ_two, f, x, hsmul, hsingle, single_mul_single, h]
  obtain ⟨n, m, y, hm, hy⟩ :=
    @Module.Flat.isTrivialRelation_of_sum_smul_eq_zero R[A] R[B] _ _ alg.toModule
      flat (Fin 2) _ f x rel
  obtain ⟨j, hj⟩ : ∃ j, (g (m 0 j) * y j).coeff b ≠ 0 := by
    by_contra! hz
    have row := congrArg (fun z : R[B] => z.coeff b) (hm 0)
    simp only [x, Matrix.cons_val_zero, coeff_single, Finsupp.single_eq_same,
      hsmul, coeff_sum, Finsupp.finsetSum_apply] at row
    exact one_ne_zero (row.trans (Finset.sum_eq_zero fun j _ => hz j))
  obtain ⟨e, he, c, _, hec⟩ := Finset.mem_add.mp
    (support_coeff_mul_subset (g (m 0 j)) (y j) (Finsupp.mem_support_iff.mpr hj))
  let emb : A ↪ B := ⟨u, hu⟩
  change e ∈ (Finsupp.mapDomain emb (m 0 j).coeff).support at he
  rw [Finsupp.support_mapDomain_embedding] at he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp he
  change u d + c = b at hec
  have eq := hy j
  simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_mul, ← sub_eq_add_neg, sub_eq_zero] at eq
  have hn : (single a 1 * m 0 j).coeff (a + d) ≠ 0 := by
    rw [coeff_single_mul_eq_mul_coeff d (by simp)]
    simpa using Finsupp.mem_support_iff.mp hd
  rw [eq] at hn
  obtain ⟨e', he', d', _, hed⟩ := Finset.mem_add.mp
    (support_coeff_mul_subset (single a' 1) (m 1 j) (Finsupp.mem_support_iff.mpr hn))
  have heq : e' = a' := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
  subst e'
  refine ⟨c, d, d', hec, add_left_cancel (a := u a') ?_⟩
  calc
    u a' + (u d' + c) = u (a' + d') + c := by rw [map_add, add_assoc]
    _ = u (a + d) + c := by rw [hed]
    _ = u a + b := by rw [map_add, add_assoc, hec]
    _ = u a' + b' := h

end MO254047

namespace MO254047
open OMA.S_mo_254047

private theorem latticeDual_directed {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} (basis : Module.Basis ι ℝ V)
    (τ : PointedCone ℝ V) (hs : τ.toConvexCone.Salient)
    (hp : IsRationalPolyhedral basis τ)
    (x : Module.Dual ℝ V) (hx : x ∈ dualLattice basis) :
    ∃ a : latticeDual basis τ, (a : Module.Dual ℝ V) + x ∈ latticeDual basis τ := by
  classical
  obtain ⟨normals, hlat, hτ⟩ := hp
  let W := Submodule.span ℝ (normals : Set (Module.Dual ℝ V))
  have hW : W.dualCoannihilator = ⊥ := by
    refine le_antisymm (fun v hv => ?_) bot_le
    rw [Submodule.mem_bot]
    have hn (m : Module.Dual ℝ V) (hm : m ∈ normals) : m v = 0 :=
      (Submodule.mem_dualCoannihilator v).mp hv m (Submodule.subset_span hm)
    by_contra hv0
    apply hs v (show v ∈ τ from ?_) hv0 (show -v ∈ τ from ?_)
    · rw [hτ, PointedCone.mem_dual]
      intro m hm
      simp [hn m hm]
    · rw [hτ, PointedCone.mem_dual]
      intro m hm
      simp [hn m hm]
  have htop : W = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hW]
    simp
  let v : normals → Module.Dual ℝ V := Subtype.val
  have hrange : Set.range v = (normals : Set (Module.Dual ℝ V)) := by ext; simp [v]
  have hm : x ∈ Submodule.span ℝ (Set.range v) := by
    rw [hrange]
    change x ∈ W
    simp [htop]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ i, |c i|)
  let a := ∑ i : normals, N • v i
  have ha_lat : a ∈ dualLattice basis :=
    AddSubgroup.sum_mem _ fun i _ => (dualLattice basis).nsmul_mem (hlat i i.property) N
  have hn (y : V) (hy : y ∈ τ) (i : normals) : 0 ≤ v i y := by
    rw [hτ, PointedCone.mem_dual] at hy
    exact hy i.property
  have ha_dual : a ∈ PointedCone.dual (Module.Dual.eval ℝ V) (τ : Set V) := by
    apply PointedCone.mem_dual.mpr
    intro y hy
    change 0 ≤ a y
    simpa [a] using (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg N) (hn y hy i) :
      0 ≤ ∑ i : normals, (N : ℝ) * v i y)
  refine ⟨⟨a, ha_dual, ha_lat⟩, ?_, (dualLattice basis).add_mem ha_lat hx⟩
  apply PointedCone.mem_dual.mpr
  intro y hy
  change 0 ≤ (a + x) y
  have hci (i : normals) : 0 ≤ (N : ℝ) + c i := by
    have hi : |c i| ≤ ∑ j, |c j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)
    linarith [neg_abs_le (c i)]
  rw [← hc]
  simp only [a, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    nsmul_eq_mul, smul_eq_mul, ← Finset.sum_add_distrib, ← add_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hci i) (hn y hy i)

end MO254047

open OMA.S_mo_254047 in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_254047.main := by
  intro V _ _ _ basis σ τ _ _ hs hp h hflat
  obtain ⟨R, _, _, hR⟩ := hflat
  let u := dualInclusion basis h
  have hu : Function.Injective u := fun _ _ he =>
    Subtype.ext (congrArg (fun z : latticeDual basis σ => (z : Module.Dual ℝ V)) he)
  constructor
  · intro b b'
    have hlat : (b : Module.Dual ℝ V) - b' ∈ dualLattice basis :=
      (dualLattice basis).sub_mem b.property.2 b'.property.2
    obtain ⟨a, ha'⟩ := MO254047.latticeDual_directed basis τ hs hp _ hlat
    let a' : latticeDual basis τ := ⟨_, ha'⟩
    have he : u a + b = u a' + b' := by
      apply Subtype.ext
      change (a : Module.Dual ℝ V) + b = (a + ((b : Module.Dual ℝ V) - b')) + b'
      abel
    exact MO254047.commonPredecessor (A := latticeDual basis τ) (B := latticeDual basis σ)
      (R := R) (a := a) (a' := a') (b := b) (b' := b') u hu hR he
  · intro b a a' he
    have haa' := hu (add_right_cancel he)
    subst a'
    exact ⟨b, 0, by simp, rfl⟩
