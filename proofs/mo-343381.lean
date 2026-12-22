import OMAStatements.S_mo_343381
import Mathlib

/-! Proof for mo-343381. The trace form `T z = tr(L_z)` is nondegenerate on the basis, and
every element of the Jacobson radical has nilpotent left translates, so the radical vanishes;
hence the algebra is semisimple and Wedderburn-Artin over ℂ applies. Dimension count gives
`∑ dᵢ² = |G|²`; the number of blocks is the dimension of the center, which is computed as
the span of the orbit sums over conjugacy orbits of commuting pairs. -/

namespace OMA.P343381

/-- The center of an algebra, as a `ℂ`-submodule. -/
def Zs (B : Type) [Ring B] [Algebra ℂ B] : Submodule ℂ B where
  carrier := {x | ∀ y, x * y = y * x}
  add_mem' := by
    intro x x' hx hx' y
    simp only [Set.mem_setOf_eq] at *
    rw [add_mul, mul_add, hx, hx']
  zero_mem' := by intro y; simp
  smul_mem' := by
    intro c x hx y
    simp only [Set.mem_setOf_eq] at *
    rw [smul_mul_assoc, mul_smul_comm, hx]

lemma finrank_Zs_eq {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) : Module.finrank ℂ (Zs A) = Module.finrank ℂ (Zs B) := by
  have hmap : (Zs A).map (e.toLinearEquiv : A →ₗ[ℂ] B) = Zs B := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩ z
      have ha : ∀ w, a * w = w * a := ha
      simp only [LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply]
      rw [← e.apply_symm_apply z, ← map_mul, ha, map_mul]
    · intro hy
      have hy : ∀ w, y * w = w * y := hy
      refine ⟨e.symm y, ?_, by simp⟩
      intro z
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply]
      exact hy (e z)
  rw [← hmap, LinearEquiv.finrank_map_eq]

section Bpart

variable {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)]

/-- Scalars in each block. -/
noncomputable def psi : (Fin n → ℂ) →ₗ[ℂ] (Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
  LinearMap.pi (fun i => (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ).smulRight
    (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ))

omit [∀ i, NeZero (d i)] in
lemma psi_apply (c : Fin n → ℂ) (i : Fin n) : psi d c i = c i • 1 := by
  simp [psi]

lemma psi_inj : Function.Injective (psi d) := by
  intro c c' h
  funext i
  have := congrFun (congrFun (congrFun h i) 0) 0
  simpa [psi_apply] using this

lemma range_psi : LinearMap.range (psi d) = Zs (Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩ y
    funext i
    simp [psi_apply, Pi.mul_apply]
  · intro hx
    have hx : ∀ y, x * y = y * x := hx
    have hi : ∀ i, ∃ r : ℂ, x i = r • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
      intro i
      have hc : x i ∈ Set.center (Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
        rw [Semigroup.mem_center_iff]
        intro m
        have := congrFun (hx (Pi.single i m)) i
        simpa [Pi.mul_apply] using this.symm
      rw [Matrix.center_eq_range] at hc
      obtain ⟨r, hr⟩ := hc
      exact ⟨r, by rw [← hr, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
    choose r hr using hi
    exact ⟨r, funext fun i => by rw [psi_apply, hr]⟩

lemma finrank_Zs_B :
    Module.finrank ℂ (Zs (Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) = n := by
  rw [← range_psi d, LinearMap.finrank_range_of_inj (psi_inj d), Module.finrank_fin_fun]

end Bpart


variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {A : Type} [Ring A] [Algebra ℂ A] (b : Module.Basis (G × G) ℂ A)
  (hb : ∀ h₁ g₁ h₂ g₂ : G,
      b (h₁, g₁) * b (h₂, g₂) = if h₁ = g₁ * h₂ * g₁⁻¹ then b (h₁, g₁ * g₂) else 0)
include hb

/-- The group-like element `u a = ∑ₖ b(k,a)`. -/
noncomputable def uu (a : G) : A := ∑ k : G, b (k, a)

omit hb in
lemma conj_iff (h g k : G) : h = g * k * g⁻¹ ↔ k = g⁻¹ * h * g := by
  constructor
  · rintro rfl; group
  · rintro rfl; group

lemma u_mul (a h g : G) : uu b a * b (h, g) = b (a * h * a⁻¹, a * g) := by
  simp only [uu, Finset.sum_mul, hb]
  simp [Finset.sum_ite_eq']

lemma mul_u (h g a : G) : b (h, g) * uu b a = b (h, g * a) := by
  simp only [uu, Finset.mul_sum, hb, conj_iff]
  simp

lemma one_eq : (1 : A) = uu b 1 := by
  have h1 : ∀ p, uu b 1 * b p = b p := by
    rintro ⟨h, g⟩; rw [u_mul b hb]; simp
  calc (1 : A) = uu b 1 * 1 := by
        conv_rhs => rw [← b.sum_repr 1]
        rw [Finset.mul_sum]; simp_rw [mul_smul_comm, h1]; exact (b.sum_repr 1).symm
    _ = uu b 1 := mul_one _

lemma u_mul_u (a c : G) : uu b a * uu b c = uu b (a * c) := by
  rw [show uu b c = ∑ k, b (k, c) from rfl, Finset.mul_sum]
  simp_rw [u_mul b hb]
  exact Fintype.sum_equiv (MulAut.conj a).toEquiv _ _ (fun k => by simp [MulAut.conj_apply])

lemma u_inv_mul_u (a : G) : uu b a⁻¹ * uu b a = 1 := by
  rw [u_mul_u b hb, inv_mul_cancel, ← one_eq b hb]

lemma u_mul_u_inv (a : G) : uu b a * uu b a⁻¹ = 1 := by
  rw [u_mul_u b hb, mul_inv_cancel, ← one_eq b hb]

lemma bh1_u (h g : G) : b (h, 1) * uu b g = b (h, g) := by
  rw [mul_u b hb]; simp

omit hb in
lemma repr_of_eq (x : A) (c : G × G → ℂ) (h : x = ∑ p, c p • b p) (q : G × G) :
    b.repr x q = c q := by
  subst h; rw [b.repr_sum_self]

/-- The trace form. -/
noncomputable def T : A →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ A).comp (Algebra.lmul ℂ A).toLinearMap

omit hb in
lemma T_apply (z : A) : T z = LinearMap.trace ℂ A (Algebra.lmul ℂ A z) := rfl

lemma T_basis (h g : G) : T (b (h, g)) = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  rw [T_apply, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']
  have key : ∀ q : G × G, b.repr (b (h, g) * b q) q = if g = 1 ∧ q.1 = h then 1 else 0 := by
    rintro ⟨q1, q2⟩
    rw [hb]
    by_cases e : h = g * q1 * g⁻¹
    · rw [if_pos e, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hg : g = 1
      · subst hg; simp at e; subst e; simp
      · have hne : ¬ ((h, g * q2) = (q1, q2)) := by
          intro hh
          apply hg
          have h2 : g * q2 = q2 := (Prod.ext_iff.mp hh).2
          calc g = g * q2 * q2⁻¹ := by group
            _ = 1 := by rw [h2]; group
        rw [if_neg hne, if_neg (by tauto)]
    · rw [if_neg e, map_zero, Finsupp.zero_apply, if_neg]
      rintro ⟨rfl, rfl⟩; exact e (by group)
  simp_rw [key]
  rw [Fintype.sum_prod_type]
  by_cases hg : g = 1 <;> simp [hg]

lemma T_mul_basis (x : A) (k l : G) :
    T (x * b (k, l)) = b.repr x (l⁻¹ * k * l, l⁻¹) * (Fintype.card G : ℂ) := by
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.sum_mul, map_sum]
  simp_rw [smul_mul_assoc, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single (l⁻¹ * k * l, l⁻¹)]
  · rw [hb, if_pos (by group), T_basis b hb, if_pos (by group)]
  · rintro ⟨p1, p2⟩ _ hp
    rw [hb]
    split_ifs with e
    · rw [T_basis b hb]
      split_ifs with e2
      · exfalso; apply hp
        have hp2 : p2 = l⁻¹ := eq_inv_of_mul_eq_one_left e2
        subst hp2
        rw [e]; simp
      · simp
    · simp
  · simp

lemma T_comm (x y : A) : T (x * y) = T (y * x) := by
  rw [T_apply, T_apply, map_mul (Algebra.lmul ℂ A) x y, map_mul (Algebra.lmul ℂ A) y x, LinearMap.trace_mul_comm]

lemma jac_bot : Ring.jacobson A = ⊥ := by
  have : Module.Finite ℂ A := Module.Finite.of_basis b
  have : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  obtain ⟨m, hm⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hnil : ∀ y : A, T (x * y) = 0 := by
    intro y
    rw [T_comm b hb]
    have hyx : y * x ∈ Ring.jacobson A := (Ring.jacobson A).smul_mem y hx
    have hpow : (y * x) ^ m = 0 := by
      have := Ideal.pow_mem_pow hyx m
      rw [hm] at this
      simpa using this
    have hyxn : IsNilpotent (y * x) := ⟨m, hpow⟩
    have hN : IsNilpotent (Algebra.lmul ℂ A (y * x)) := hyxn.map _
    exact (LinearMap.isNilpotent_trace_of_isNilpotent hN).eq_zero
  apply b.ext_elem
  rintro ⟨q1, q2⟩
  have h := hnil (b (q2⁻¹ * q1 * q2, q2⁻¹))
  rw [T_mul_basis b hb] at h
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h' := (mul_eq_zero.mp h).resolve_right hc
  have e : ((q2⁻¹)⁻¹ * (q2⁻¹ * q1 * q2) * q2⁻¹, (q2⁻¹)⁻¹) = (q1, q2) := by
    ext <;> simp [mul_assoc]
  rw [e] at h'
  simpa using h'


/-- Conjugation of pairs. -/
def cj (a : G) (p : G × G) : G × G := (a * p.1 * a⁻¹, a * p.2 * a⁻¹)

omit hb in
lemma cj_inv_cj (a : G) (p : G × G) : cj a⁻¹ (cj a p) = p := by
  ext <;> simp only [cj] <;> group

omit hb in
lemma cj_cj_inv (a : G) (p : G × G) : cj a (cj a⁻¹ p) = p := by
  ext <;> simp only [cj] <;> group

omit hb in
lemma smul_eq_cj (a : G) (p : G × G) : (ConjAct.toConjAct a) • p = cj a p := by
  rcases p with ⟨p1, p2⟩
  simp [cj, Prod.smul_mk, ConjAct.toConjAct_smul]

omit hb in
lemma comm_cj (a : G) (p : G × G) :
    (cj a p).1 * (cj a p).2 = (cj a p).2 * (cj a p).1 ↔ p.1 * p.2 = p.2 * p.1 := by
  have e1 : (cj a p).1 * (cj a p).2 = a * (p.1 * p.2) * a⁻¹ := by simp only [cj]; group
  have e2 : (cj a p).2 * (cj a p).1 = a * (p.2 * p.1) * a⁻¹ := by simp only [cj]; group
  rw [e1, e2]
  constructor
  · intro h; simpa using h
  · intro h; rw [h]

lemma repr_mul_bk1 (x : A) (k : G) (q : G × G) :
    b.repr (x * b (k, 1)) q = if q.1 = q.2 * k * q.2⁻¹ then b.repr x q else 0 := by
  refine repr_of_eq b _ (fun q => if q.1 = q.2 * k * q.2⁻¹ then b.repr x q else 0) ?_ q
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rcases p with ⟨p1, p2⟩
  rw [smul_mul_assoc, hb, mul_one]
  split_ifs <;> simp

lemma repr_bk1_mul (x : A) (k : G) (q : G × G) :
    b.repr (b (k, 1) * x) q = if k = q.1 then b.repr x q else 0 := by
  refine repr_of_eq b _ (fun q => if k = q.1 then b.repr x q else 0) ?_ q
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rcases p with ⟨p1, p2⟩
  rw [mul_smul_comm, hb]
  simp only [one_mul, inv_one, mul_one]
  split_ifs with h1 <;> simp_all

lemma repr_conj (x : A) (a : G) (q : G × G) :
    b.repr (uu b a * x * uu b a⁻¹) q = b.repr x (cj a⁻¹ q) := by
  refine repr_of_eq b _ (fun q => b.repr x (cj a⁻¹ q)) ?_ q
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [mul_smul_comm, smul_mul_assoc, u_mul b hb, mul_u b hb]
  let e : G × G ≃ G × G := ⟨cj a, cj a⁻¹, cj_inv_cj a, fun p => by
    simpa using cj_cj_inv a p⟩
  refine Fintype.sum_equiv e _ _ (fun p => ?_)
  rcases p with ⟨p1, p2⟩
  show b.repr x (p1, p2) • b (a * p1 * a⁻¹, a * p2 * a⁻¹) =
    b.repr x (cj a⁻¹ (cj a (p1, p2))) • b (cj a (p1, p2))
  rw [cj_inv_cj]; rfl

lemma mem_Zs_iff (x : A) : x ∈ Zs A ↔
    (∀ p : G × G, p.1 * p.2 ≠ p.2 * p.1 → b.repr x p = 0) ∧
    (∀ (a : G) (p : G × G), b.repr x (cj a p) = b.repr x p) := by
  constructor
  · intro hx
    have hx : ∀ y, x * y = y * x := hx
    refine ⟨fun p hp => ?_, fun a p => ?_⟩
    · have e := congrArg (fun z => b.repr z p) (hx (b (p.1, 1)))
      rw [repr_mul_bk1 b hb, repr_bk1_mul b hb, if_pos rfl, if_neg] at e
      · exact e.symm
      · intro h
        apply hp
        nth_rewrite 1 [h]
        group
    · have hc : uu b a⁻¹ * x * uu b a⁻¹⁻¹ = x := by
        rw [← hx (uu b a⁻¹), mul_assoc, u_mul_u_inv b hb, mul_one]
      have := repr_conj b hb x a⁻¹ p
      rw [hc, inv_inv] at this
      exact this.symm
  · rintro ⟨h1, h2⟩
    have hk : ∀ k, x * b (k, 1) = b (k, 1) * x := by
      intro k
      apply b.ext_elem
      intro q
      rw [repr_mul_bk1 b hb, repr_bk1_mul b hb]
      by_cases hq : q.1 * q.2 = q.2 * q.1
      · have hq' : q.2⁻¹ * q.1 * q.2 = q.1 := by
          rw [mul_assoc, hq, ← mul_assoc, inv_mul_cancel, one_mul]
        have : (q.1 = q.2 * k * q.2⁻¹ ↔ k = q.1) := by
          rw [conj_iff, hq']
        simp only [this]
      · rw [h1 q hq]; simp
    have hu : ∀ a, x * uu b a = uu b a * x := by
      intro a
      have hc : uu b a * x * uu b a⁻¹ = x := by
        apply b.ext_elem
        intro q
        rw [repr_conj b hb]
        exact h2 a⁻¹ q
      calc x * uu b a = (uu b a * x * uu b a⁻¹) * uu b a := by rw [hc]
        _ = uu b a * x := by rw [mul_assoc, u_inv_mul_u b hb, mul_one]
    show ∀ y, x * y = y * x
    intro y
    conv_lhs => rw [← b.sum_repr y]
    conv_rhs => rw [← b.sum_repr y]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rcases p with ⟨p1, p2⟩
    rw [mul_smul_comm, smul_mul_assoc, ← bh1_u b hb p1 p2]
    congr 1
    rw [← mul_assoc, hk, mul_assoc, hu, ← mul_assoc]

omit hb in
variable (G) in
/-- Orbits of commuting pairs. -/
abbrev Qs : Set (Set (G × G)) :=
  {s : Set (G × G) | ∃ p : G × G, p.1 * p.2 = p.2 * p.1 ∧ s = MulAction.orbit (ConjAct G) p}

omit hb in
/-- Coefficients of the central element attached to a function on orbits. -/
noncomputable def phiCoef : (Qs G → ℂ) →ₗ[ℂ] (G × G → ℂ) :=
  LinearMap.pi (fun p => if hp : p.1 * p.2 = p.2 * p.1 then
    LinearMap.proj (⟨MulAction.orbit (ConjAct G) p, p, hp, rfl⟩ : Qs G) else 0)

omit hb in
lemma phiCoef_apply (f : Qs G → ℂ) (p : G × G) :
    phiCoef f p = if hp : p.1 * p.2 = p.2 * p.1 then
      f ⟨MulAction.orbit (ConjAct G) p, p, hp, rfl⟩ else 0 := by
  simp only [phiCoef, LinearMap.pi_apply]
  split_ifs <;> rfl

omit hb in
noncomputable def phi : (Qs G → ℂ) →ₗ[ℂ] A := b.equivFun.symm.toLinearMap ∘ₗ phiCoef

omit hb in
lemma repr_phi (f : Qs G → ℂ) (p : G × G) : b.repr (phi b f) p = phiCoef f p := by
  have := congrFun (b.equivFun.apply_symm_apply (phiCoef f)) p
  rw [Module.Basis.equivFun_apply] at this
  exact this

omit hb in
lemma phi_inj : Function.Injective (phi b) := by
  intro f g hfg
  funext q
  rcases q with ⟨s, p, hp, rfl⟩
  have := congrArg (fun z => b.repr z p) hfg
  simp only [repr_phi, phiCoef_apply, dif_pos hp] at this
  exact this

lemma range_phi : LinearMap.range (phi b) = Zs A := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    rw [mem_Zs_iff b hb]
    constructor
    · intro p hp
      rw [repr_phi, phiCoef_apply, dif_neg hp]
    · intro a p
      rw [repr_phi, repr_phi, phiCoef_apply, phiCoef_apply]
      by_cases hp : p.1 * p.2 = p.2 * p.1
      · have hp' := (comm_cj a p).mpr hp
        rw [dif_pos hp, dif_pos hp']
        congr 1
        apply Subtype.ext
        show MulAction.orbit (ConjAct G) (cj a p) = MulAction.orbit (ConjAct G) p
        rw [← smul_eq_cj, MulAction.orbit_smul]
      · have hp' : ¬ ((cj a p).1 * (cj a p).2 = (cj a p).2 * (cj a p).1) :=
          fun h => hp ((comm_cj a p).mp h)
        rw [dif_neg hp, dif_neg hp']
  · intro hx
    rw [mem_Zs_iff b hb] at hx
    obtain ⟨h1, h2⟩ := hx
    refine ⟨fun q => b.repr x (Classical.choose q.2), ?_⟩
    apply b.ext_elem
    intro p
    rw [repr_phi, phiCoef_apply]
    split_ifs with hp
    · generalize hq : (⟨MulAction.orbit (ConjAct G) p, p, hp, rfl⟩ : Qs G) = q
      have hqv : (q : Set (G × G)) = MulAction.orbit (ConjAct G) p := by rw [← hq]
      obtain ⟨_, hs⟩ := Classical.choose_spec q.2
      have hmem : p ∈ MulAction.orbit (ConjAct G) (Classical.choose q.2) := by
        rw [← hs, hqv]; exact MulAction.mem_orbit_self p
      obtain ⟨c, hc⟩ := MulAction.mem_orbit_iff.mp hmem
      calc b.repr x (Classical.choose q.2)
          = b.repr x (cj (ConjAct.ofConjAct c) (Classical.choose q.2)) :=
            (h2 _ _).symm
        _ = b.repr x p := by rw [← smul_eq_cj, ConjAct.toConjAct_ofConjAct, hc]
    · exact (h1 p hp).symm

lemma finrank_Zs_A : Module.finrank ℂ (Zs A) = (Qs G).ncard := by
  rw [← range_phi b hb, LinearMap.finrank_range_of_inj (phi_inj b)]
  haveI : Fintype (Qs G) := Fintype.ofFinite _
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end OMA.P343381

theorem OMA.solution : type_of% @OMA.S_mo_343381.main := by
  intro G _ _ _ A _ _ b hb
  have : Module.Finite ℂ A := Module.Finite.of_basis b
  have : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  have : IsSemisimpleRing A :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (P343381.jac_bot b hb)
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  refine ⟨n, d, fun i => Nat.pos_of_ne_zero (hd i).out, ⟨e⟩, ?_, ?_⟩
  · have h1 := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_eq_card_basis b, Module.finrank_pi_fintype] at h1
    simp only [Module.finrank_matrix, Fintype.card_fin, Fintype.card_prod, Module.finrank_self, mul_one] at h1
    simp only [sq]
    exact h1.symm
  · calc n = Module.finrank ℂ (P343381.Zs (Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) :=
          (P343381.finrank_Zs_B d).symm
      _ = Module.finrank ℂ (P343381.Zs A) := (P343381.finrank_Zs_eq e).symm
      _ = _ := P343381.finrank_Zs_A b hb

