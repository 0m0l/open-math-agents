import OMAStatements.S_mo_207744
import Mathlib

open OMA.S_mo_207744

namespace OMA.P_mo_207744

open Polynomial

section
variable (k : Type) [Field k]

abbrev A2 := Polynomial (Polynomial k) × Polynomial (Polynomial k)

def B : Subring (A2 k) where
  carrier := {m | m.1.coeff 0 = m.2.coeff 0}
  mul_mem' := by
    intro a b ha hb
    change a.1.coeff 0 = a.2.coeff 0 at ha
    change b.1.coeff 0 = b.2.coeff 0 at hb
    change (a.1 * b.1).coeff 0 = (a.2 * b.2).coeff 0
    rw [mul_coeff_zero, mul_coeff_zero, ha, hb]
  one_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change a.1.coeff 0 = a.2.coeff 0 at ha
    change b.1.coeff 0 = b.2.coeff 0 at hb
    change (a.1 + b.1).coeff 0 = (a.2 + b.2).coeff 0
    rw [coeff_add, coeff_add, ha, hb]
  zero_mem' := rfl
  neg_mem' := by
    intro a ha
    change a.1.coeff 0 = a.2.coeff 0 at ha
    change (-a.1).coeff 0 = (-a.2).coeff 0
    rw [coeff_neg, coeff_neg, ha]

noncomputable def iota : nodalSubring k →+* B k :=
  RingHom.codRestrict (((mapRingHom (C : k →+* k[X])).prodMap (mapRingHom C)).comp
    (nodalSubring k).subtype) (B k) (fun r => by
      have h : r.1.1.eval 0 = r.1.2.eval 0 := r.2
      change (r.1.1.map C).coeff 0 = (r.1.2.map C).coeff 0
      rw [coeff_map, coeff_map, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, h])

noncomputable def jj : Polynomial k →+* B k :=
  RingHom.codRestrict (RingHom.prod (C : k[X] →+* k[X][X]) C) (B k) (fun _ => rfl)

noncomputable def psi (c : k) : B k →+* nodalSubring k :=
  RingHom.codRestrict (((mapRingHom (evalRingHom c)).prodMap (mapRingHom (evalRingHom c))).comp
    (B k).subtype) (nodalSubring k) (fun m => by
      have h : m.1.1.coeff 0 = m.1.2.coeff 0 := m.2
      change (m.1.1.map (evalRingHom c)).eval 0 = (m.1.2.map (evalRingHom c)).eval 0
      rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map, coeff_map, h])

noncomputable def MM : Ideal (B k) :=
  RingHom.ker ((evalRingHom (X : k[X])).comp ((RingHom.fst _ _).comp (B k).subtype))

noncomputable def II (c : k) : Ideal (nodalSubring k) :=
  RingHom.ker ((evalRingHom c).comp ((RingHom.fst _ _).comp (nodalSubring k).subtype))

theorem mem_MM {m : B k} : m ∈ MM k ↔ m.1.1.eval X = 0 := RingHom.mem_ker

theorem mem_II {c : k} {r : nodalSubring k} : r ∈ II k c ↔ r.1.1.eval c = 0 := RingHom.mem_ker

noncomputable instance (priority := high) instPolyMod : Module (Polynomial k) (MM k) := Module.compHom (MM k) (jj k)

noncomputable instance (priority := high) instRMod : Module (nodalSubring k) (MM k) := Module.compHom (MM k) (iota k)

noncomputable instance (priority := high) instPolySMul : SMul (Polynomial k) (MM k) := (instPolyMod k).toSMul

noncomputable instance (priority := high) instRSMul : SMul (nodalSubring k) (MM k) := (instRMod k).toSMul

instance (priority := high) instComm : SMulCommClass (Polynomial k) (nodalSubring k) (MM k) where
  smul_comm a r m := by
    apply Subtype.ext
    change jj k a * (iota k r * (m : B k)) = iota k r * (jj k a * m)
    ring

theorem hid (c : k) : (evalRingHom c).comp (C : k →+* k[X]) = RingHom.id k := by
  ext; simp

theorem psi_iota (c : k) (r : nodalSubring k) : psi k c (iota k r) = r := by
  apply Subtype.ext
  change ((r.1.1.map C).map (evalRingHom c), (r.1.2.map C).map (evalRingHom c)) = r.1
  rw [Polynomial.map_map, Polynomial.map_map, hid, Polynomial.map_id, Polynomial.map_id]

theorem psi_mem (c : k) (m : B k) (hm : m ∈ MM k) : psi k c m ∈ II k c := by
  rw [mem_II]
  rw [mem_MM] at hm
  change (m.1.1.map (evalRingHom c)).eval c = 0
  have h2 := congrArg (evalRingHom c) hm
  rw [map_zero] at h2
  change evalRingHom c (eval₂ (RingHom.id _) X m.1.1) = 0 at h2
  rw [hom_eval₂] at h2
  rw [eval_map]
  simpa using h2

noncomputable def spec (c : k) : MM k →ₗ[nodalSubring k] II k c where
  toFun m := ⟨psi k c m, psi_mem k c m m.2⟩
  map_add' x y := by
    apply Subtype.ext
    change psi k c ((x : B k) + y) = psi k c x + psi k c y
    exact map_add _ _ _
  map_smul' r m := by
    apply Subtype.ext
    change psi k c (iota k r * m) = r * psi k c m
    rw [map_mul, psi_iota]

theorem not_cyclic : ¬ ∃ m : nodeMaximalIdeal k, ∀ u : nodeMaximalIdeal k,
    ∃ r : nodalSubring k, r • m = u := by
  rintro ⟨m, hm⟩
  have hm0 : m.1.1.1.eval 0 = 0 := m.2
  have hmR : m.1.1.1.eval 0 = m.1.1.2.eval 0 := m.1.2
  let u1 : nodeMaximalIdeal k := ⟨⟨((X : k[X]), (0 : k[X])), by
    change eval 0 (X : k[X]) = eval 0 (0 : k[X]); simp⟩, by change eval 0 (X : k[X]) = 0; simp⟩
  let u2 : nodeMaximalIdeal k := ⟨⟨((0 : k[X]), (X : k[X])), by
    change eval 0 (0 : k[X]) = eval 0 (X : k[X]); simp⟩, by change eval 0 (0 : k[X]) = 0; simp⟩
  obtain ⟨r1, h1⟩ := hm u1
  obtain ⟨r2, h2⟩ := hm u2
  have e1 : (r1.1.1 * m.1.1.1, r1.1.2 * m.1.1.2) = ((X : k[X]), (0 : k[X])) :=
    congrArg (fun z : nodeMaximalIdeal k => z.1.1) h1
  have e2 : (r2.1.1 * m.1.1.1, r2.1.2 * m.1.1.2) = ((0 : k[X]), (X : k[X])) :=
    congrArg (fun z : nodeMaximalIdeal k => z.1.1) h2
  rw [Prod.mk.injEq] at e1 e2
  have hq : m.1.1.2 ≠ 0 := by
    intro h; rw [h, mul_zero] at e2; exact X_ne_zero e2.2.symm
  have hr12 : r1.1.2 = 0 := (mul_eq_zero.mp e1.2).resolve_right hq
  have hr1R : r1.1.1.eval 0 = r1.1.2.eval 0 := r1.2
  rw [hr12, eval_zero] at hr1R
  obtain ⟨a, ha⟩ := (X_dvd_iff (f := r1.1.1)).mpr (by rw [coeff_zero_eq_eval_zero]; exact hr1R)
  obtain ⟨b, hb⟩ := (X_dvd_iff (f := m.1.1.1)).mpr (by rw [coeff_zero_eq_eval_zero]; exact hm0)
  have e := e1.1
  rw [ha, hb] at e
  have e' : X * (a * (X * b)) = X * 1 := by
    calc X * (a * (X * b)) = X * a * (X * b) := by ring
      _ = X := e
      _ = X * 1 := (mul_one _).symm
  have e'' := congrArg (eval 0) (mul_left_cancel₀ X_ne_zero e')
  simp at e''

theorem flat : Module.Flat (Polynomial k) (MM k) := by
  refine (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout (R := Polynomial k) (M := MM k)).mpr ?_
  rw [eq_bot_iff]
  intro m hm
  obtain ⟨⟨a, ha⟩, h⟩ := (Submodule.mem_torsion_iff m).mp hm
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have h' : (jj k a * (m : B k)) = 0 := congrArg Subtype.val h
  have h1 : C a * m.1.1.1 = 0 := congrArg (fun z : B k => z.1.1) h'
  have h2 : C a * m.1.1.2 = 0 := congrArg (fun z : B k => z.1.2) h'
  rw [mul_eq_zero] at h1 h2
  have hC : (C a : k[X][X]) ≠ 0 := C_ne_zero.mpr ha0
  rw [Submodule.mem_bot]
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · exact h1.resolve_left hC
  · exact h2.resolve_left hC

theorem surj (c : k) : Function.Surjective (spec k c) := by
  rintro ⟨⟨⟨p, q⟩, hpq⟩, hy⟩
  have hpq' : p.eval 0 = q.eval 0 := hpq
  have hy' : p.eval c = 0 := hy
  set s := p /ₘ (X - C c)
  have hs : (X - C c) * s = p := mul_divByMonic_eq_iff_isRoot.mpr hy'
  set τ := q.divX
  have hτ : X * τ + C (q.coeff 0) = q := X_mul_divX_add q
  have hq0 : q.coeff 0 = -c * s.coeff 0 := by
    rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, ← hpq', ← hs]; simp
  let P : k[X][X] := (X - C X) * s.map C
  let Q : k[X][X] := C (-(X : k[X]) * C (s.coeff 0)) + X * τ.map C
  have hB : (P, Q) ∈ B k := by
    change P.coeff 0 = Q.coeff 0
    simp [P, Q, coeff_map]
  have hM : (⟨(P, Q), hB⟩ : B k) ∈ MM k := by
    rw [mem_MM]
    change P.eval X = 0
    simp [P]
  refine ⟨⟨⟨(P, Q), hB⟩, hM⟩, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  change (P.map (evalRingHom c), Q.map (evalRingHom c)) = (p, q)
  refine Prod.ext ?_ ?_
  · change ((X - C X) * s.map C).map (evalRingHom c) = p
    rw [Polynomial.map_mul, Polynomial.map_map, hid, Polynomial.map_id, ← hs]
    simp
  · change (C (-(X : k[X]) * C (s.coeff 0)) + X * τ.map C).map (evalRingHom c) = q
    conv_rhs => rw [← hτ]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, hid, Polynomial.map_id, hq0]
    simp [add_comm]
    ring

theorem ker (c : k) (m : MM k) : spec k c m = 0 ↔ ∃ n : MM k, (X - C c) • n = m := by
  constructor
  · intro h
    have h1 : m.1.1.1.map (evalRingHom c) = 0 := congrArg (fun z : II k c => z.1.1.1) h
    have h2 : m.1.1.2.map (evalRingHom c) = 0 := congrArg (fun z : II k c => z.1.1.2) h
    have hdiv : ∀ F : k[X][X], F.map (evalRingHom c) = 0 → ∃ G, F = C (X - C c) * G := by
      intro F hF
      have hF' : F ∈ Ideal.map (C : k[X] →+* k[X][X]) (Ideal.span {X - C c}) := by
        rw [Ideal.mem_map_C_iff]
        intro n
        rw [← ker_evalRingHom, RingHom.mem_ker]
        have := congrArg (fun G => G.coeff n) hF
        simpa [coeff_map] using this
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hF'
      obtain ⟨G, hG⟩ := hF'
      exact ⟨G, by rw [← hG, mul_comm]⟩
    obtain ⟨G1, hG1⟩ := hdiv _ h1
    obtain ⟨G2, hG2⟩ := hdiv _ h2
    have hne' : (X - C c : k[X]) ≠ 0 := X_sub_C_ne_zero c
    have hB : (G1, G2) ∈ B k := by
      change G1.coeff 0 = G2.coeff 0
      have hm : m.1.1.1.coeff 0 = m.1.1.2.coeff 0 := m.1.2
      rw [hG1, hG2, coeff_C_mul, coeff_C_mul] at hm
      exact mul_left_cancel₀ hne' hm
    have hM : (⟨(G1, G2), hB⟩ : B k) ∈ MM k := by
      rw [mem_MM]
      change G1.eval X = 0
      have hm : m.1.1.1.eval X = 0 := (mem_MM k).mp m.2
      rw [hG1, eval_mul, eval_C] at hm
      exact (mul_eq_zero.mp hm).resolve_left hne'
    refine ⟨⟨⟨(G1, G2), hB⟩, hM⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    change (C (X - C c) * G1, C (X - C c) * G2) = m.1.1
    rw [← hG1, ← hG2]
  · rintro ⟨n, rfl⟩
    apply Subtype.ext
    change psi k c (jj k (X - C c) * n) = 0
    rw [map_mul]
    have : psi k c (jj k (X - C c)) = 0 := by
      apply Subtype.ext
      change ((C (X - C c) : k[X][X]).map (evalRingHom c),
        (C (X - C c) : k[X][X]).map (evalRingHom c)) = ((0 : k[X]), (0 : k[X]))
      simp
    rw [this, zero_mul]

noncomputable def e0 : II k 0 ≃ₗ[nodalSubring k] nodeMaximalIdeal k :=
  LinearEquiv.ofEq (II k 0) (nodeMaximalIdeal k) (by
    ext r
    rw [mem_II]
    exact Iff.rfl)

noncomputable def gen (c : k) : nodalSubring k :=
  ⟨(X - C c, C (-c)), by change eval 0 (X - C c) = eval 0 (C (-c)); simp⟩

theorem gen_mem (c : k) : gen k c ∈ II k c := by
  rw [mem_II]; change eval c (X - C c) = 0; simp

theorem ec_bij (c : k) (hc : c ≠ 0) :
    Function.Bijective (LinearMap.toSpanSingleton (nodalSubring k) (II k c) ⟨gen k c, gen_mem k c⟩) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro r hr
    rw [LinearMap.toSpanSingleton_apply] at hr
    have e : (r.1.1 * (X - C c), r.1.2 * C (-c)) = ((0 : k[X]), (0 : k[X])) :=
      congrArg (fun z : II k c => z.1.1) hr
    rw [Prod.mk.injEq] at e
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact (mul_eq_zero.mp e.1).resolve_right (X_sub_C_ne_zero c)
    · exact (mul_eq_zero.mp e.2).resolve_right (C_ne_zero.mpr (neg_ne_zero.mpr hc))
  · rintro ⟨⟨⟨p, q⟩, hpq⟩, hy⟩
    have hpq' : p.eval 0 = q.eval 0 := hpq
    have hy' : p.eval c = 0 := (mem_II k).mp hy
    set s := p /ₘ (X - C c)
    have hs : (X - C c) * s = p := mul_divByMonic_eq_iff_isRoot.mpr hy'
    have hq0 : q.eval 0 = -c * s.eval 0 := by rw [← hpq', ← hs]; simp
    refine ⟨⟨(s, C (-c⁻¹) * q), by
      change s.eval 0 = (C (-c⁻¹) * q).eval 0
      rw [eval_mul, eval_C, hq0]
      field_simp⟩, ?_⟩
    rw [LinearMap.toSpanSingleton_apply]
    apply Subtype.ext; apply Subtype.ext
    change (s * (X - C c), C (-c⁻¹) * q * C (-c)) = (p, q)
    refine Prod.ext ?_ ?_
    · change s * (X - C c) = p
      rw [mul_comm, hs]
    · change C (-c⁻¹) * q * C (-c) = q
      have h1 : (-c⁻¹) * (-c) = 1 := by field_simp
      rw [mul_comm, ← mul_assoc, ← C_mul, mul_comm (-c), h1, C_1, one_mul]

theorem part2 (k : Type) [Field k] [Infinite k] (r : Nat) (A₁ A₂ : Matrix (Fin r) (Fin r) k) :
    ∃ (P₁ P₂ : Matrix (Fin r) (Fin r) (Polynomial k)) (S : Finset k),
      P₁.map (Polynomial.eval 0) = A₁ ∧
      P₂.map (Polynomial.eval 0) = A₂ ∧
      S.card ≤ 2 * r ∧
      (∀ t : k, t ∉ S →
        IsLocallyFreeGlueing (P₁.map (Polynomial.eval t)) (P₂.map (Polynomial.eval t))) ∧
      (∃ t : k,
        IsLocallyFreeGlueing (P₁.map (Polynomial.eval t)) (P₂.map (Polynomial.eval t))) := by
  classical
  have key : ∀ A : Matrix (Fin r) (Fin r) k, (Matrix.charmatrix (-A)).map (eval 0) = A ∧
      (∀ t, ((Matrix.charmatrix (-A)).map (eval t)).det = (Matrix.charpoly (-A)).eval t) := by
    intro A
    refine ⟨?_, fun t => ?_⟩
    · ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    · rw [Matrix.charpoly]
      have := RingHom.map_det (evalRingHom t) (Matrix.charmatrix (-A))
      rw [coe_evalRingHom] at this
      rw [this]
      rfl
  have hS : ∀ A : Matrix (Fin r) (Fin r) k, ((Matrix.charpoly (-A)).roots.toFinset).card ≤ r :=
    fun A => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (by rw [Matrix.charpoly_natDegree_eq_dim (-A), Fintype.card_fin]))
  have hmem : ∀ A : Matrix (Fin r) (Fin r) k, ∀ t, t ∉ (Matrix.charpoly (-A)).roots.toFinset →
      IsUnit ((Matrix.charmatrix (-A)).map (eval t)).det := by
    intro A t ht
    rw [(key A).2, isUnit_iff_ne_zero]
    intro h0; apply ht
    rw [Multiset.mem_toFinset, mem_roots (Matrix.charpoly_monic _).ne_zero]
    exact h0
  let S := (Matrix.charpoly (-A₁)).roots.toFinset ∪ (Matrix.charpoly (-A₂)).roots.toFinset
  have hgood : ∀ t, t ∉ S → IsLocallyFreeGlueing ((Matrix.charmatrix (-A₁)).map (eval t))
      ((Matrix.charmatrix (-A₂)).map (eval t)) := fun t ht =>
    ⟨hmem A₁ t (fun h => ht (Finset.mem_union_left _ h)),
      hmem A₂ t (fun h => ht (Finset.mem_union_right _ h))⟩
  obtain ⟨t0, ht0⟩ := Infinite.exists_notMem_finset S
  refine ⟨Matrix.charmatrix (-A₁), Matrix.charmatrix (-A₂), S, (key A₁).1, (key A₂).1, ?_, hgood,
    t0, hgood t0 ht0⟩
  show ((Matrix.charpoly (-A₁)).roots.toFinset ∪ (Matrix.charpoly (-A₂)).roots.toFinset).card ≤ 2 * r
  have := hS A₁
  have := hS A₂
  have := Finset.card_union_le ((Matrix.charpoly (-A₁)).roots.toFinset)
    ((Matrix.charpoly (-A₂)).roots.toFinset)
  omega

end

end OMA.P_mo_207744

theorem OMA.solution : type_of% @OMA.S_mo_207744.main := by
  refine ⟨fun k _ => ⟨OMA.P_mo_207744.not_cyclic k, ?_⟩, OMA.P_mo_207744.part2⟩
  exact ⟨OMA.P_mo_207744.MM k, inferInstance, inferInstance, inferInstance, inferInstance,
    fun c => OMA.P_mo_207744.II k c, fun _ => inferInstance, fun _ => inferInstance,
    fun c => OMA.P_mo_207744.spec k c, OMA.P_mo_207744.flat k, OMA.P_mo_207744.surj k,
    OMA.P_mo_207744.ker k, ⟨OMA.P_mo_207744.e0 k⟩,
    fun c hc => ⟨LinearEquiv.ofBijective _ (OMA.P_mo_207744.ec_bij k c hc)⟩⟩
