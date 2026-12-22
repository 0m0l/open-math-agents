import OMAStatements.S_mo_345308

open OMA.S_mo_345308
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate

namespace OMA.P_mo_345308

noncomputable def stage (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [CharP K p] [Algebra (ZMod p) K] [Algebra (ZMod p) (PerfectClosure K p)]
    (n : ℕ) : K →ₐ[ZMod p] PerfectClosure K p :=
  { (iterateFrobeniusEquiv (PerfectClosure K p) p n).symm.toRingHom.comp
      (PerfectClosure.of K p) with
    commutes' := by
      intro a
      exact RingHom.congr_fun (Subsingleton.elim
        (((iterateFrobeniusEquiv (PerfectClosure K p) p n).symm.toRingHom.comp
          (PerfectClosure.of K p)).comp (algebraMap (ZMod p) K))
        (algebraMap (ZMod p) (PerfectClosure K p))) a }

lemma stage_apply (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [CharP K p] [Algebra (ZMod p) K] [Algebra (ZMod p) (PerfectClosure K p)]
    (n : ℕ) (a : K) : stage p K n a = PerfectClosure.mk K p (n,a) := by
  apply (iterateFrobeniusEquiv (PerfectClosure K p) p n).injective
  change (iterateFrobeniusEquiv (PerfectClosure K p) p n)
    ((iterateFrobeniusEquiv (PerfectClosure K p) p n).symm (PerfectClosure.of K p a)) = _
  rw [RingEquiv.apply_symm_apply, coe_iterateFrobeniusEquiv, coe_iterateFrobenius,
    PerfectClosure.iterate_frobenius_mk]

lemma no_root {F : Type*} [Field F] (W : Affine F) (q : ℕ) (hq : 2 < q)
    (z : W.FunctionField) :
    z ^ q ≠ algebraMap W.CoordinateRing W.FunctionField (algebraMap F[X] W.CoordinateRing X) := by
  intro hz
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective W.CoordinateRing z
  rw [← he, div_pow, div_eq_iff (pow_ne_zero _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb))] at hz
  have h := IsFractionRing.injective W.CoordinateRing W.FunctionField
    (by simpa only [map_pow, map_mul] using hz :
      algebraMap W.CoordinateRing W.FunctionField (a ^ q) =
        algebraMap W.CoordinateRing W.FunctionField
          (algebraMap F[X] W.CoordinateRing X * b ^ q))
  have hn := congrArg (Algebra.norm F[X]) h
  simp only [map_pow, map_mul, Algebra.norm_algebraMap_of_basis (CoordinateRing.basis W),
    Fintype.card_fin] at hn
  have hb' : Algebra.norm F[X] b ≠ 0 :=
    (Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W)).2
      (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have hd := congrArg Polynomial.natDegree hn
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ hb'), Polynomial.natDegree_X_pow, Polynomial.natDegree_pow] at hd
  have hv : q ∣ 2 + q * (Algebra.norm F[X] b).natDegree := hd ▸ dvd_mul_right q _
  have hv' : q ∣ 2 := (Nat.dvd_add_iff_left (dvd_mul_right q _)).mpr hv
  exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) hv')

end OMA.P_mo_345308

open OMA.P_mo_345308

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_345308.main := by
  classical
  intro p hp E hE
  let W := E.toAffine
  let A := W.CoordinateRing
  let K := W.FunctionField
  letI : CharP K p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  let L := PerfectClosure K p
  letI : Algebra (ZMod p) L := ZMod.algebra L p
  change (⊤ : IntermediateField (ZMod p) K).FG ∧ ¬ AddGroup.FG (W⁄L).Point
  constructor
  · exact IntermediateField.fg_top _ _
  intro hfg
  let f := stage p K
  let H (n : ℕ) : AddSubgroup (W⁄L).Point :=
    (Point.map (W' := W) (f n)).range
  have hf (n m : ℕ) (hnm : n ≤ m) (a : K) :
      f n a = f m (a ^ p ^ (m-n)) := by
    simp only [f, stage_apply]
    apply (PerfectClosure.eq_iff K p _ _).2
    simp only [iterate_frobenius, ← pow_mul, ← pow_add, Nat.sub_add_cancel hnm]
  have hmono : Monotone H := by
    intro n m hnm P hP
    obtain ⟨Q,rfl⟩ := hP
    cases Q with
    | zero => exact ⟨0,rfl⟩
    | some x y h =>
      have hh : (W⁄K).Nonsingular (x ^ p ^ (m-n)) (y ^ p ^ (m-n)) :=
        (W.baseChange_nonsingular (f m).injective ..).mp (by
          rw [← hf n m hnm x, ← hf n m hnm y]
          exact (W.baseChange_nonsingular (f n).injective ..).mpr h)
      refine ⟨Point.some _ _ hh, ?_⟩
      simp only [Point.map_some, Point.some.injEq, ← hf n m hnm]
  have hu (P : (W⁄L).Point) : ∃ n, P ∈ H n := by
    cases P with
    | zero => exact ⟨0,0,rfl⟩
    | some x y h =>
      obtain ⟨⟨n,a⟩,rfl⟩ := PerfectClosure.mk_surjective K p x
      obtain ⟨⟨m,b⟩,rfl⟩ := PerfectClosure.mk_surjective K p y
      rw [← stage_apply p K, ← stage_apply p K] at h
      change (W⁄L).Nonsingular (f n a) (f m b) at h
      have hn := hf n (max n m) (le_max_left _ _) a
      have hm := hf m (max n m) (le_max_right _ _) b
      have hh := (W.baseChange_nonsingular (f (max n m)).injective ..).mp
        (hn ▸ hm ▸ h)
      refine ⟨max n m, Point.some _ _ hh, ?_⟩
      simp only [Point.map_some, Point.some.injEq, ← hn, ← hm, f, stage_apply, and_self]
  obtain ⟨s, hs, hfin⟩ := AddGroup.fg_iff.mp hfg
  choose n hn using hu
  let N := hfin.toFinset.sup n
  have ht : H N = ⊤ := by
    apply top_unique
    rw [← hs, AddSubgroup.closure_le]
    intro P hP
    exact hmono (Finset.le_sup (f := n) (hfin.mem_toFinset.mpr hP)) (hn P)
  let x : K := algebraMap A K (algebraMap (ZMod p)[X] A X)
  let y : K := algebraMap A K (CoordinateRing.mk W Y)
  have heq : (W⁄K).Equation x y := by
    rw [equation_iff']
    let φ : (ZMod p)[X][Y] →+* K := (algebraMap A K).comp (CoordinateRing.mk W)
    have h : φ W.polynomial = 0 := by
      change algebraMap A K (AdjoinRoot.mk W.polynomial W.polynomial) = 0
      rw [AdjoinRoot.mk_self, map_zero]
    have hC (g : (ZMod p)[X]) : φ (C g) = algebraMap (ZMod p)[X] K g := by
      change algebraMap A K (algebraMap (ZMod p)[X] A g) = _
      rw [← IsScalarTower.algebraMap_apply]
    have hY : φ Y = y := rfl
    have hpoly : W.polynomial =
        Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y -
          C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := rfl
    have h := (congrArg φ hpoly).symm.trans h
    simp only [map_sub, map_add, map_mul, map_pow, hC, hY] at h
    simp only [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at h
    change y ^ 2 + _ - _ = 0 at h
    change y ^ 2 + (algebraMap (ZMod p) K W.a₁) * x * y +
      (algebraMap (ZMod p) K W.a₃) * y -
      (x ^ 3 + (algebraMap (ZMod p) K W.a₂) * x ^ 2 +
        (algebraMap (ZMod p) K W.a₄) * x + algebraMap (ZMod p) K W.a₆) = 0
    simpa only [x, ← IsScalarTower.algebraMap_apply, add_mul, add_assoc] using h
  letI : W.IsElliptic := hE
  letI : (W⁄K).IsElliptic := show (W.map (algebraMap (ZMod p) K)).IsElliptic from inferInstance
  let Q : (W⁄K).Point := Point.some x y (equation_iff_nonsingular.mp heq)
  have hm : Point.map (W' := W) (f (N+2)) Q ∈ H N := by rw [ht]; trivial
  obtain ⟨P,hP⟩ := hm
  cases P with
  | zero => contradiction
  | some a b h =>
    have hx : f N a = f (N+2) x := (Point.some.inj hP).1
    simp only [f, stage_apply] at hx
    have hx' := (PerfectClosure.eq_iff K p _ _).mp hx
    rw [← coe_iterateFrobenius, ← coe_iterateFrobenius] at hx'
    have hroot : a ^ p ^ 2 = x := (iterateFrobenius_inj K p N) (by
      simpa only [iterateFrobenius_def, ← pow_mul, ← pow_add, add_comm] using hx')
    have hp2 : 2 < p ^ 2 := by
      have := hp.out.two_le
      nlinarith
    exact no_root W _ hp2 a hroot
