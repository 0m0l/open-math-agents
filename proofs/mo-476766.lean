import OMAStatements.S_mo_476766
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.AlgebraMap

open OMA.S_mo_476766

namespace OMA.P_mo_476766

open scoped BigOperators
open MvPolynomial

section General
variable {K G R : Type*} [Field K] [Group G] [CommRing R] [Algebra K R]

lemma zero_iff (I : Ideal R) (y : R →ₐ[K] K) :
    y ∈ zeroLocus I ↔ I ≤ RingHom.ker y.toRingHom := by
  simp [zeroLocus, Set.mem_setOf_eq, SetLike.le_def, RingHom.mem_ker]

lemma zero_sup (I J : Ideal R) (y : R →ₐ[K] K) :
    y ∈ zeroLocus (I ⊔ J) ↔ y ∈ zeroLocus I ∧ y ∈ zeroLocus J := by
  simp only [zero_iff, sup_le_iff]

lemma zero_span (s : Set R) (y : R →ₐ[K] K) :
    y ∈ zeroLocus (Ideal.span s) ↔ ∀ f ∈ s, y f = 0 := by
  rw [zero_iff, Ideal.span_le]
  simp [Set.subset_def, RingHom.mem_ker]

lemma orbit_subset (A : AlgAction K G R) (x : R →ₐ[K] K) :
    orbit A x ⊆ zariskiClosure (orbit A x) := fun y hy f hf => hf y hy

lemma pt_mul (A : AlgAction K G R) (g h : G) (y : R →ₐ[K] K) :
    ptAct A g (ptAct A h y) = ptAct A (g * h) y := by
  ext f
  change y (A.act h⁻¹ (A.act g⁻¹ f)) = y (A.act (g*h)⁻¹ f)
  rw [mul_inv_rev, A.act_mul]

lemma pt_one (A : AlgAction K G R) (y : R →ₐ[K] K) :
    ptAct A 1 y = y := by
  ext f
  change y (A.act (1 : G)⁻¹ f) = y f
  rw [inv_one, A.act_one]

lemma orb_eq (A : AlgAction K G R) (x y : R →ₐ[K] K) (g : G) :
    ptAct A g y ∈ orbit A x ↔ y ∈ orbit A x := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨g⁻¹ * h, ?_⟩
    rw [← pt_mul, hh, pt_mul, inv_mul_cancel, pt_one]
  · rintro ⟨h, rfl⟩
    exact ⟨g*h, (pt_mul A g h x).symm⟩

lemma clos_stable (A : AlgAction K G R) (x y : R →ₐ[K] K) (g : G)
    (hy : y ∈ zariskiClosure (orbit A x)) :
    ptAct A g y ∈ zariskiClosure (orbit A x) := by
  intro f hf
  change y (A.act g⁻¹ f) = 0
  apply hy
  intro z hz
  exact hf (ptAct A g z) ((orb_eq A x z g).2 hz)

lemma boundary_eq (A : AlgAction K G R) (x : R →ₐ[K] K) (h : R)
    (hn : ∃ g₀ : G, ptAct A g₀ x h ≠ 0)
    (ho : basicOpen h ∩ zariskiClosure (orbit A x) ⊆ orbit A x) :
    zeroLocus (boundaryIdeal A x h) = orbitBoundary A x := by
  ext y
  change y ∈ zeroLocus (vanishingIdeal (orbit A x) ⊔ orbitIdeal A h) ↔
    y ∈ zariskiClosure (orbit A x) ∧ y ∉ orbit A x
  rw [zero_sup]
  change (y ∈ zariskiClosure (orbit A x) ∧ y ∈ zeroLocus (orbitIdeal A h)) ↔ _
  simp only [orbitIdeal, zero_span, Set.mem_setOf_eq, forall_exists_index]
  constructor
  · rintro ⟨hy, hz⟩
    refine ⟨hy, ?_⟩
    rintro ⟨g, rfl⟩
    obtain ⟨g₀, hg₀⟩ := hn
    apply hg₀
    have hh := hz (A.act (g * g₀⁻¹) h) (g * g₀⁻¹) rfl
    change x (A.act g⁻¹ (A.act (g * g₀⁻¹) h)) = 0 at hh
    rw [← A.act_mul, ← mul_assoc, inv_mul_cancel, one_mul] at hh
    exact hh
  · rintro ⟨hy, hnorb⟩
    refine ⟨hy, ?_⟩
    rintro f g rfl
    by_contra hnz
    apply hnorb
    apply (orb_eq A x y g⁻¹).1
    apply ho
    refine ⟨?_, clos_stable A x y g⁻¹ hy⟩
    simpa [basicOpen, ptAct] using hnz

lemma part_two (A : AlgAction K G R) (x : R →ₐ[K] K) (h : R)
    (hn : ∃ g₀ : G, ptAct A g₀ x h ≠ 0)
    (ho : basicOpen h ∩ zariskiClosure (orbit A x) ⊆ orbit A x) :
    zeroLocus (boundaryIdeal A x h) = orbitBoundary A x ∧
    (orbit A x = zariskiClosure (orbit A x) ↔ zeroLocus (K := K) (boundaryIdeal A x h) = ∅) ∧
    ((1 : R) ∈ boundaryIdeal A x h → orbit A x = zariskiClosure (orbit A x)) := by
  have e := boundary_eq A x h hn ho
  have eqv : orbit A x = zariskiClosure (orbit A x) ↔ zeroLocus (K := K) (boundaryIdeal A x h) = ∅ := by
    rw [e, orbitBoundary, Set.sdiff_eq_empty]
    exact ⟨fun h => h.ge, fun h => Set.Subset.antisymm (orbit_subset A x) h⟩
  refine ⟨e, eqv, fun hh => eqv.mpr ?_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using hy 1 hh)

lemma coeff_ideal (A : AlgAction K G R) (h : R) (m : ℕ)
    (c : Fin m → G → K) (f : Fin m → R)
    (hc : LinIndepFun c) (he : ∀ g : G, A.act g h = ∑ i : Fin m, c i g • f i) :
    orbitIdeal A h = Ideal.span (Set.range f) := by
  classical
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨g, rfl⟩
    rw [he]
    apply Submodule.sum_mem
    intro i hi
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    let W := (orbitIdeal A h).restrictScalars K
    change f i ∈ W
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W (f i)).mp
    intro φ hφ
    have hh (g : G) : φ (A.act g h) = 0 :=
      (Submodule.mem_dualAnnihilator φ).mp hφ _ (show A.act g h ∈ orbitIdeal A h from Ideal.subset_span ⟨g,rfl⟩)
    apply hc (fun j => φ (f j)) _ i
    intro g
    simpa [he, map_sum, smul_eq_mul, mul_comm] using hh g

end General

section Examples
variable {K : Type} [Field K]

lemma pt2_zero (u v : K) : pt2 u v (X 0) = u := by simp [pt2]
lemma pt2_one (u v : K) : pt2 u v (X 1) = v := by simp [pt2]

lemma pt_ext (y z : MvPolynomial (Fin 2) K →ₐ[K] K)
    (h₀ : y (X 0) = z (X 0)) (h₁ : y (X 1) = z (X 1)) : y = z := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> assumption

lemma pt_repr (y : MvPolynomial (Fin 2) K →ₐ[K] K) :
    y = pt2 (y (X 0)) (y (X 1)) := by
  apply pt_ext <;> simp [pt2_zero, pt2_one]

lemma gm_pt (t : Kˣ) (u v : K) :
    ptAct (gmAct K) t (pt2 u v) = pt2 ((t : K)*u) (((t⁻¹ : Kˣ) : K)*v) := by
  apply pt_ext
  · simp [ptAct, gmAct, pt2, AlgEquiv.ofAlgHom_apply]
  · simp [ptAct, gmAct, pt2, AlgEquiv.ofAlgHom_apply]

set_option maxHeartbeats 2000000 in
lemma sl_pt (g : SL2 K) (u v : K) :
    ptAct (sl2Act K) g (pt2 u v) = pt2 (g.a*u+g.b*v) (g.c*u+g.d*v) := by
  have ha : (g⁻¹).a = g.d := rfl
  have hb : (g⁻¹).b = -g.b := rfl
  have hc : (g⁻¹).c = -g.c := rfl
  have hd : (g⁻¹).d = g.a := rfl
  apply pt_ext
  · simp [ptAct, sl2Act, pt2, AlgEquiv.ofAlgHom_apply, ha,hb,hc,hd, sub_eq_add_neg]
  · simp [ptAct, sl2Act, pt2, AlgEquiv.ofAlgHom_apply, ha,hb,hc,hd]

lemma gm_orbit11 (y : MvPolynomial (Fin 2) K →ₐ[K] K) :
    y ∈ orbit (gmAct K) (pt2 1 1) ↔ y (X 0) * y (X 1) = 1 := by
  constructor
  · rintro ⟨t,rfl⟩
    simp [gm_pt, pt2_zero, pt2_one]
  · intro h
    have hn : y (X 0) ≠ 0 := by intro hz; simp [hz] at h
    let t := Units.mk0 (y (X 0)) hn
    refine ⟨t, ?_⟩
    rw [gm_pt]
    apply pt_ext
    · simp [pt2_zero, t]
    · simp [pt2_one, t]
      rw [← one_div]
      exact ((eq_div_iff_mul_eq hn).2 (show y (X 1) * y (X 0) = (1 : K) from (mul_comm _ _).trans h)).symm

lemma gm_orbit10 (y : MvPolynomial (Fin 2) K →ₐ[K] K) :
    y ∈ orbit (gmAct K) (pt2 1 0) ↔ y (X 0) ≠ 0 ∧ y (X 1) = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    simp [gm_pt, pt2_zero, pt2_one, t.ne_zero]
  · rintro ⟨h₀,h₁⟩
    refine ⟨Units.mk0 _ h₀, ?_⟩
    rw [gm_pt]
    apply pt_ext <;> simp [pt2_zero, pt2_one, h₁]

lemma sl_orbit10 (y : MvPolynomial (Fin 2) K →ₐ[K] K) :
    y ∈ orbit (sl2Act K) (pt2 1 0) ↔ y (X 0) ≠ 0 ∨ y (X 1) ≠ 0 := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [sl_pt]
    simp only [mul_one, mul_zero, add_zero, pt2_zero, pt2_one]
    by_contra! hh
    have hd := g.det_one
    simp [hh.1, hh.2] at hd
  · intro hy
    let u := y (X 0)
    let v := y (X 1)
    have hex : ∃ g : SL2 K, g.a = u ∧ g.c = v := by
      by_cases hu : u = 0
      · have hv : v ≠ 0 := hy.resolve_left (fun h => h hu)
        exact ⟨⟨u, -v⁻¹, v, 0, by simp [hv]⟩, rfl, rfl⟩
      · exact ⟨⟨u, 0, v, u⁻¹, by simp [hu]⟩, rfl, rfl⟩
    obtain ⟨g,ha,hc⟩ := hex
    refine ⟨g, ?_⟩
    rw [sl_pt]
    apply pt_ext <;> simp [pt2_zero, pt2_one, ha,hc,u,v]

lemma origin_clos [Infinite K] (S : Set (MvPolynomial (Fin 2) K →ₐ[K] K))
    (hS : ∀ t : K, t ≠ 0 → pt2 t 0 ∈ S) :
    pt2 (K := K) 0 0 ∈ zariskiClosure S := by
  intro p hp
  let q : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else 0)
  have he (t : K) : (q p).eval t = pt2 t 0 p := by
    have hq : (Polynomial.aeval t).comp q = pt2 t 0 := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [q, pt2]
    exact AlgHom.congr_fun hq p
  have hz : Polynomial.X * q p = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro t
    rw [Polynomial.eval_mul, Polynomial.eval_X, he]
    by_cases ht : t = 0
    · simp [ht]
    · rw [hp _ (hS t ht), mul_zero]
  have hq : q p = 0 := (mul_eq_zero.mp hz).resolve_left Polynomial.X_ne_zero
  rw [← he, hq, Polynomial.eval_zero]

lemma both_zero (y : MvPolynomial (Fin 2) K →ₐ[K] K) :
    y (X 0) = 0 ∧ y (X 1) = 0 ↔ y = pt2 0 0 := by
  constructor
  · rintro ⟨h₀,h₁⟩
    apply pt_ext <;> simp [pt2_zero, pt2_one, h₀,h₁]
  · rintro rfl
    simp [pt2_zero, pt2_one]

lemma sl_ideal : orbitIdeal (sl2Act K) (X 0) = Ideal.span (Set.range (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) K)) := by
  classical
  have hg (g : SL2 K) : (sl2Act K).act g (X 0) = C g.d * X 0 - C g.b * X 1 := by
    simp [sl2Act, AlgEquiv.ofAlgHom_apply]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨g,rfl⟩
    rw [hg]
    apply Submodule.sub_mem
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, by simp⟩)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, by simp⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · have hh : (sl2Act K).act 1 (X 0) ∈ orbitIdeal (sl2Act K) (X 0) := Ideal.subset_span ⟨1,rfl⟩
      simpa [(sl2Act K).act_one] using hh
    · let g : SL2 K := ⟨0,-1,1,0,by ring⟩
      have hh : (sl2Act K).act g (X 0) ∈ orbitIdeal (sl2Act K) (X 0) := Ideal.subset_span ⟨g,rfl⟩
      simpa [hg,g] using hh

end Examples
end OMA.P_mo_476766

open OMA.P_mo_476766
open MvPolynomial

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_476766.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K G R H T _ _ _ _ _ _ _ _ A x psi ev i₁ i₂ μ h₁ h₂ he
    have hs : graphIdeal i₁ i₂ psi ≤ RingHom.ker μ.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨f,rfl⟩
      simp [RingHom.mem_ker,h₁,h₂]
    constructor
    · ext f
      change i₂ f ∈ graphIdeal i₁ i₂ psi ↔ psi f = 0
      constructor
      · intro hf
        have h := RingHom.mem_ker.mp (hs hf)
        simpa [h₂] using h
      · intro hf
        have hh : i₂ f - i₁ (psi f) ∈ graphIdeal i₁ i₂ psi := Ideal.subset_span ⟨f,rfl⟩
        simpa [hf] using hh
    · intro h
      have e : RingHom.ker psi.toRingHom = vanishingIdeal (orbit A x) := by
        ext f
        rw [RingHom.mem_ker]
        change psi f = 0 ↔ ∀ y ∈ orbit A x, y f = 0
        constructor
        · rintro hf _ ⟨g,rfl⟩
          rw [← he, hf, map_zero]
        · intro hf
          apply h
          intro g
          rw [he]
          exact hf _ ⟨g,rfl⟩
      exact ⟨e, by rw [e]; rfl⟩
  · intro K G R _ _ _ _ A x h hn ho
    exact part_two A x h hn ho
  · intro K G R _ _ _ _ A x h m c f hn ho hc he
    have eq := coeff_ideal A h m c f hc he
    refine ⟨eq, ?_, ?_⟩
    · simp [coactionBoundaryIdeal,boundaryIdeal,eq]
    · simpa [coactionBoundaryIdeal,boundaryIdeal,eq] using boundary_eq A x h hn ho
  · intro K _
    dsimp only
    have h₀ : (X 0 : MvPolynomial (Fin 2) K) ∈
        coactionBoundaryIdeal (Ideal.span {X 0 * X 1 - 1}) ![X 0] :=
      Submodule.mem_sup_right (Ideal.subset_span ⟨0,by simp⟩)
    have h₁ : (X 0 * X 1 - 1 : MvPolynomial (Fin 2) K) ∈
        coactionBoundaryIdeal (Ideal.span {X 0 * X 1 - 1}) ![X 0] :=
      Submodule.mem_sup_left (Ideal.subset_span (by simp))
    have hone : (1 : MvPolynomial (Fin 2) K) ∈
        coactionBoundaryIdeal (Ideal.span {X 0 * X 1 - 1}) ![X 0] := by
      have hh := Ideal.mul_mem_left _ (X 1) h₀
      rw [mul_comm (X 1 : MvPolynomial (Fin 2) K) (X 0)] at hh
      simpa using Submodule.sub_mem _ hh h₁
    have hclosed : orbit (gmAct K) (pt2 1 1) = zariskiClosure (orbit (gmAct K) (pt2 1 1)) := by
      apply Set.Subset.antisymm (orbit_subset _ _)
      intro y hy
      apply (gm_orbit11 y).2
      have hh : X 0 * X 1 - 1 ∈ vanishingIdeal (orbit (gmAct K) (pt2 1 1)) := by
        intro z hz
        simpa [map_sub,map_mul,sub_eq_zero] using (gm_orbit11 z).1 hz
      simpa [map_sub,map_mul,sub_eq_zero] using hy _ hh
    refine ⟨hone, ?_, ?_, hclosed⟩
    · apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using hy 1 hone)
    · simp [orbitBoundary, ← hclosed]
  · intro K _ _
    dsimp only
    have horg : pt2 (K := K) 0 0 ∈ zariskiClosure (orbit (gmAct K) (pt2 1 0)) := by
      apply origin_clos
      intro t ht
      exact (gm_orbit10 _).2 (by simp [pt2_zero,pt2_one,ht])
    have hb : orbitBoundary (gmAct K) (pt2 1 0) = {pt2 (K := K) 0 0} := by
      ext y
      change (y ∈ zariskiClosure _ ∧ y ∉ orbit _ _) ↔ _
      rw [Set.mem_singleton_iff, ← both_zero, gm_orbit10]
      constructor
      · rintro ⟨hy,hn⟩
        have hh : X 1 ∈ vanishingIdeal (orbit (gmAct K) (pt2 1 0)) :=
          fun z hz => (gm_orbit10 z).1 hz |>.2
        have h₁ := hy _ hh
        exact ⟨by simpa [h₁] using hn, h₁⟩
      · rintro ⟨h₀,h₁⟩
        have e := (both_zero y).1 ⟨h₀,h₁⟩
        exact ⟨e ▸ horg, by simp [h₀]⟩
    refine ⟨?_, hb, ?_⟩
    · ext y
      rw [coactionBoundaryIdeal, zero_sup, zero_span, zero_span, Set.mem_singleton_iff, ← both_zero]
      simp [Fin.exists_fin_succ]
      tauto
    · intro he
      have hh := horg
      rw [← he, gm_orbit10] at hh
      simpa [pt2_zero] using hh.1
  · intro K _ _
    dsimp only
    have he := sl_ideal (K := K)
    have horg : pt2 (K := K) 0 0 ∈ zariskiClosure (orbit (sl2Act K) (pt2 1 0)) := by
      apply origin_clos
      intro t ht
      exact (sl_orbit10 _).2 (by simp [pt2_zero,pt2_one,ht])
    have hb : orbitBoundary (sl2Act K) (pt2 1 0) = {pt2 (K := K) 0 0} := by
      ext y
      change (y ∈ zariskiClosure _ ∧ y ∉ orbit _ _) ↔ _
      rw [Set.mem_singleton_iff, ← both_zero, sl_orbit10]
      constructor
      · tauto
      · rintro ⟨h₀,h₁⟩
        exact ⟨(both_zero y).1 ⟨h₀,h₁⟩ ▸ horg, by simp [h₀,h₁]⟩
    have eq : coactionBoundaryIdeal (vanishingIdeal (orbit (sl2Act K) (pt2 1 0))) ![X 0, X 1] =
      boundaryIdeal (sl2Act K) (pt2 1 0) (X 0) := by simp [coactionBoundaryIdeal,boundaryIdeal,he]
    refine ⟨eq, ?_, hb⟩
    ext y
    rw [coactionBoundaryIdeal, zero_sup, zero_span, Set.mem_singleton_iff, ← both_zero]
    change (y ∈ zariskiClosure _ ∧ _) ↔ _
    constructor
    · rintro ⟨_,hy⟩
      exact ⟨hy _ ⟨0,by simp⟩, hy _ ⟨1,by simp⟩⟩
    · rintro ⟨h₀,h₁⟩
      refine ⟨(both_zero y).1 ⟨h₀,h₁⟩ ▸ horg, ?_⟩
      rintro _ ⟨i,rfl⟩
      fin_cases i <;> simp [h₀,h₁]
