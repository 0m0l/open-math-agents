import OMAStatements.S_mo_55995
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Matrix.PosDef

namespace OMA.P_mo_55995

open MvPolynomial
noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev MUnit := Matˣ
abbrev P := MvPolynomial (Fin 2) ℂ
abbrev x : P := X 0
abbrev y : P := X 1

def act (M : Mat) : P →ₐ[ℂ] P :=
  aeval fun j => ∑ i, M i j • X i

lemma act_X (M : Mat) (j : Fin 2) :
    act M (X j) = ∑ i, M i j • X i := by
  simp [act]

lemma act_one : act 1 = AlgHom.id ℂ P := by
  apply algHom_ext
  intro j
  simp [act_X, Matrix.one_apply]

lemma act_mul (M N : Mat) : act (M * N) = (act M).comp (act N) := by
  apply algHom_ext
  intro j
  simp only [AlgHom.comp_apply, act_X, map_sum, map_smul, Matrix.mul_apply,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (N _ j)]

def auto (g : MUnit) : P ≃ₐ[ℂ] P :=
  AlgEquiv.ofAlgHom (act g.val) (act (↑g⁻¹))
    (by rw [← act_mul, Units.mul_inv, act_one])
    (by rw [← act_mul, Units.inv_mul, act_one])

def rho : MUnit →* (P ≃ₐ[ℂ] P) where
  toFun := auto
  map_one' := by
    apply AlgEquiv.ext
    intro f
    change act 1 f = f
    rw [act_one]
    rfl
  map_mul' g h := by
    apply AlgEquiv.ext
    intro f
    change act (g.val * h.val) f = act g.val (act h.val f)
    rw [act_mul]
    rfl

lemma rho_X (g : MUnit) (j : Fin 2) :
    rho g (X j) = ∑ i, g.val i j • X i := act_X _ _

def fixed (G : Subgroup MUnit) : Subalgebra ℂ P where
  carrier := {f | ∀ g ∈ G, rho g f = f}
  mul_mem' ha hb g hg := by rw [map_mul, ha g hg, hb g hg]
  one_mem' g _ := map_one (rho g)
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  zero_mem' g _ := map_zero (rho g)
  algebraMap_mem' c g _ := (rho g).commutes c

def avg (G : Subgroup MUnit) [Fintype G] : P →ₗ[ℂ] P where
  toFun f := (Fintype.card G : ℂ)⁻¹ • ∑ g : G, rho g.val f
  map_add' f h := by simp [Finset.sum_add_distrib, smul_add]
  map_smul' c f := by
    simp only [map_smul, RingHom.id_apply]
    rw [← Finset.smul_sum, smul_comm]

lemma reynolds (G : Subgroup MUnit) [Fintype G] :
    (∃ S : Subalgebra ℂ P, (S : Set P) = {f | ∀ g ∈ G, rho g f = f}) ∧
    (∃ R : P →ₗ[ℂ] P,
      (∀ f, R f = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, rho g.val f) ∧
      (∀ f g, g ∈ G → rho g (R f) = R f) ∧
      (∀ f, (∀ g ∈ G, rho g f = f) → R f = f) ∧
      (∀ f h, h ∈ G → R (rho h f) = R f) ∧
      (∀ p q, (∀ g ∈ G, rho g p = p) → R (p * q) = p * R q)) := by
  refine ⟨⟨fixed G, rfl⟩, avg G, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro f g hg
    change rho g ((Fintype.card G : ℂ)⁻¹ • ∑ a : G, rho a.val f) =
      (Fintype.card G : ℂ)⁻¹ • ∑ a : G, rho a.val f
    rw [map_smul, map_sum]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : G))
    intro a
    change rho g (rho a.val f) = rho (g * a.val) f
    rw [map_mul, AlgEquiv.mul_apply]
  · intro f hf
    change (Fintype.card G : ℂ)⁻¹ • ∑ g : G, rho g.val f = f
    have hs : ∑ g : G, rho g.val f = ∑ _g : G, f :=
      Finset.sum_congr rfl fun g _ => hf _ g.property
    rw [hs, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_smul]
  · intro f h hh
    change (Fintype.card G : ℂ)⁻¹ • ∑ a : G, rho a.val (rho h f) =
      (Fintype.card G : ℂ)⁻¹ • ∑ a : G, rho a.val f
    congr 1
    apply Fintype.sum_equiv (Equiv.mulRight (⟨h, hh⟩ : G))
    intro a
    change rho a.val (rho h f) = rho (a.val * h) f
    rw [map_mul, AlgEquiv.mul_apply]
  · intro p q hp
    change (Fintype.card G : ℂ)⁻¹ • ∑ g : G, rho g.val (p * q) =
      p * ((Fintype.card G : ℂ)⁻¹ • ∑ g : G, rho g.val q)
    have hm : ∀ g : G, rho g.val (p * q) = p * rho g.val q := fun g => by
      rw [map_mul, hp _ g.property]
    simp_rw [hm]
    rw [← Finset.mul_sum, mul_smul_comm]

def diag (z : ℂˣ) : MUnit where
  val := !![z.val, 0; 0, (z⁻¹).val]
  inv := !![(z⁻¹).val, 0; 0, z.val]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

def D : ℂˣ →* MUnit where
  toFun := diag
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag]
  map_mul' z t := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diag, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma D_inj : Function.Injective D := by
  intro z t h
  exact Units.ext (congrArg (fun g : MUnit => g.val 0 0) h)

lemma D_det (z : ℂˣ) : (D z).val.det = 1 := by
  simp [D, diag, Matrix.det_fin_two]

lemma D_x (z : ℂˣ) : rho (D z) x = C z.val * x := by
  simp [x, rho_X, Fin.sum_univ_two, D, diag, smul_eq_C_mul]

lemma D_y (z : ℂˣ) : rho (D z) y = C (z.val⁻¹) * y := by
  simp [y, rho_X, Fin.sum_univ_two, D, diag, smul_eq_C_mul]

lemma D_fixed {n : ℕ} (z : ℂˣ) (hz : z ∈ rootsOfUnity n ℂ) :
    rho (D z) (x ^ n) = x ^ n ∧ rho (D z) (y ^ n) = y ^ n ∧
    rho (D z) (x * y) = x * y := by
  have hp := (mem_rootsOfUnity' n z).mp hz
  refine ⟨?_, ?_, ?_⟩
  · rw [map_pow, D_x, mul_pow, ← map_pow, hp, map_one, one_mul]
  · rw [map_pow, D_y, mul_pow, ← map_pow, inv_pow, hp, inv_one, map_one, one_mul]
  · rw [map_mul, D_x, D_y, mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ z.ne_zero,
      map_one, one_mul]

lemma mono (d : Fin 2 →₀ ℕ) (c : ℂ) :
    monomial d c = C c * (x ^ d 0 * y ^ d 1) := by
  rw [monomial_eq, Finsupp.prod_of_support_subset d (Finset.subset_univ _) _
    (by simp), Fin.prod_univ_two]

lemma D_mono (z : ℂˣ) (d : Fin 2 →₀ ℕ) (c : ℂ) :
    rho (D z) (monomial d c) =
      monomial d (c * (z.val ^ d 0 * (z.val ^ d 1)⁻¹)) := by
  have hc : rho (D z) (C c) = C c := (rho (D z)).commutes c
  rw [mono, mono, map_mul, hc, map_mul, map_pow, map_pow, D_x, D_y,
    mul_pow, mul_pow, ← map_pow, ← map_pow, inv_pow, map_mul, map_mul]
  ring

lemma equal_powers (z : ℂˣ) (f : P) (hf : rho (D z) f = f)
    (d : Fin 2 →₀ ℕ) (hd : d ∈ f.support) :
    z.val ^ d 0 = z.val ^ d 1 := by
  have h : coeff d (rho (D z) f) = coeff d f := by rw [hf]
  conv_lhs at h => rw [f.as_sum, map_sum, coeff_sum]
  simp_rw [D_mono, coeff_monomial] at h
  simp [hd] at h
  have he : z.val ^ d 0 * (z.val ^ d 1)⁻¹ = 1 := by
    apply mul_left_cancel₀ (mem_support_iff.mp hd)
    rwa [mul_one]
  exact (div_eq_one_iff_eq (pow_ne_zero _ z.ne_zero)).mp (by rwa [div_eq_mul_inv])

lemma pair_mem {n i j : ℕ} {ζ : ℂ} (hz : ζ ≠ 0) (hp : IsPrimitiveRoot ζ n)
    (h : ζ ^ i = ζ ^ j) (hle : j ≤ i) {S : Subalgebra ℂ P} {a b : P}
    (ha : a ^ n ∈ S) (hab : a * b ∈ S) : a ^ i * b ^ j ∈ S := by
  have he : ζ ^ (i - j) = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero j hz)
    rw [pow_sub_mul_pow _ hle, h, one_mul]
  obtain ⟨k, hk⟩ := hp.dvd_of_pow_eq_one _ he
  have hi : i = n * k + j := by omega
  rw [hi, pow_add, pow_mul, mul_assoc, ← mul_pow]
  exact S.mul_mem (S.pow_mem ha _) (S.pow_mem hab _)

def generators (n : ℕ) : Set P := {x ^ n, y ^ n, x * y}

lemma fixed_iff (n : ℕ) [NeZero n] (f : P) :
    (∀ g ∈ (rootsOfUnity n ℂ).map D, rho g f = f) ↔
      f ∈ Algebra.adjoin ℂ (generators n) := by
  constructor
  · intro hf
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hz : ζ ≠ 0 := Complex.exp_ne_zero _
    have hp : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (NeZero.ne _)
    let z := Units.mk0 ζ hz
    have hz' : z ∈ rootsOfUnity n ℂ := (mem_rootsOfUnity' n z).mpr hp.pow_eq_one
    have h := hf (D z) ⟨z, hz', rfl⟩
    let S := Algebra.adjoin ℂ (generators n)
    have hx : x ^ n ∈ S := Algebra.subset_adjoin (by simp [generators])
    have hy : y ^ n ∈ S := Algebra.subset_adjoin (by simp [generators])
    have hxy : x * y ∈ S := Algebra.subset_adjoin (by simp [generators])
    rw [f.as_sum]
    refine S.sum_mem fun d hd => ?_
    have he : ζ ^ d 0 = ζ ^ d 1 := equal_powers z f h d hd
    rw [mono]
    refine S.mul_mem (S.algebraMap_mem _) ?_
    rcases le_total (d 1) (d 0) with hle | hle
    · exact pair_mem hz hp he hle hx hxy
    · rw [mul_comm]
      exact pair_mem hz hp he.symm hle hy (by rwa [mul_comm])
  · intro hf
    change f ∈ fixed ((rootsOfUnity n ℂ).map D)
    refine Algebra.adjoin_le ?_ hf
    intro p h
    change p ∈ ({x ^ n, y ^ n, x * y} : Set P) at h
    change ∀ g ∈ (rootsOfUnity n ℂ).map D, rho g p = p
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hx, hy, hxy⟩ := D_fixed z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl <;> assumption

lemma cyclic (n : ℕ) (hn : 1 ≤ n) :
    ∃ (G : Subgroup MUnit) (_ : Fintype G),
      Fintype.card G = n ∧ (∀ g ∈ G, g.val.det = 1) ∧
      (∀ f : P, (∀ g ∈ G, rho g f = f) ↔ f ∈ Algebra.adjoin ℂ (generators n)) ∧
      x ^ n * y ^ n = (x * y) ^ n := by
  let : NeZero n := ⟨by omega⟩
  let G := (rootsOfUnity n ℂ).map D
  let e : rootsOfUnity n ℂ ≃ G :=
    Equiv.ofBijective (fun z => ⟨D z.val, z.val, z.property, rfl⟩)
      ⟨fun _ _ h => Subtype.ext (D_inj (congrArg Subtype.val h)), by
        rintro ⟨_, z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩⟩
  let := Fintype.ofFinite (rootsOfUnity n ℂ)
  let : Fintype G := Fintype.ofEquiv _ e
  refine ⟨G, inferInstance, ?_, ?_, fixed_iff n, (mul_pow _ _ _).symm⟩
  · rw [← Nat.card_eq_fintype_card, Nat.card_congr e.symm, Complex.card_rootsOfUnity]
  · rintro _ ⟨z, _, rfl⟩
    exact D_det z

def J : MUnit where
  val := !![0, 1; -1, 0]
  inv := !![0, -1; 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma J_det : J.val.det = 1 := by simp [J, Matrix.det_fin_two]

lemma J_sq : J * J = D (-1) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, diag, J, Matrix.mul_apply, Fin.sum_univ_two]

lemma J_D (z : ℂˣ) : J * D z = D z⁻¹ * J := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, diag, J, Matrix.mul_apply, Fin.sum_univ_two]

lemma distinct (z t : ℂˣ) : D z ≠ D t * J := by
  intro h
  have he := congrArg (fun g : MUnit => g.val 0 0) h
  simp [D, diag, J, Matrix.mul_apply, Fin.sum_univ_two] at he

abbrev Roots (n : ℕ) := rootsOfUnity (2 * n) ℂ

def B (n : ℕ) : Roots n × Bool → MUnit
  | (z, false) => D z.val
  | (z, true) => D z.val * J

lemma B_inj (n : ℕ) : Function.Injective (B n) := by
  rintro ⟨z, a⟩ ⟨t, b⟩ h
  cases a <;> cases b
  · exact Prod.ext (Subtype.ext (D_inj h)) rfl
  · exact (distinct _ _ h).elim
  · exact (distinct _ _ h.symm).elim
  · exact Prod.ext (Subtype.ext (D_inj (mul_right_cancel h))) rfl

def minus (n : ℕ) : Roots n :=
  ⟨-1, (mem_rootsOfUnity _ _).mpr (by rw [pow_mul, neg_one_sq, one_pow])⟩

lemma B_mul (n : ℕ) (u v : Roots n × Bool) : B n u * B n v ∈ Set.range (B n) := by
  rcases u with ⟨z, a⟩
  rcases v with ⟨t, b⟩
  cases a <;> cases b
  · exact ⟨(z * t, false), map_mul D _ _⟩
  · refine ⟨(z * t, true), ?_⟩
    simp only [B, Subgroup.coe_mul, map_mul, mul_assoc]
  · refine ⟨(z * t⁻¹, true), ?_⟩
    simp only [B, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, mul_assoc, J_D]
  · refine ⟨(z * t⁻¹ * minus n, false), ?_⟩
    simp only [B, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, minus]
    rw [mul_assoc (D z.val) J, ← mul_assoc J, J_D, mul_assoc (D t.val⁻¹), J_sq]
    simp only [mul_assoc]

def binary (n : ℕ) : Subgroup MUnit where
  carrier := Set.range (B n)
  one_mem' := ⟨(1, false), map_one D⟩
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact B_mul n u v
  inv_mem' := by
    rintro _ ⟨⟨z, a⟩, rfl⟩
    cases a
    · exact ⟨(z⁻¹, false), map_inv D _⟩
    · refine ⟨(minus n * z, true), ?_⟩
      symm
      apply inv_eq_of_mul_eq_one_left
      simp only [B, Subgroup.coe_mul, minus, map_mul]
      rw [mul_assoc _ J, ← mul_assoc J, J_D, mul_assoc (D z.val⁻¹), J_sq]
      rw [← map_mul, ← map_mul, ← map_mul]
      simp

def u : P := x ^ 2 * y ^ 2
def v (n : ℕ) : P := x ^ (2 * n) + y ^ (2 * n)
def w (n : ℕ) : P := x * y * (x ^ (2 * n) - y ^ (2 * n))

lemma rot_fixed (n : ℕ) (z : Roots n) :
    rho (D z.val) u = u ∧ rho (D z.val) (v n) = v n ∧ rho (D z.val) (w n) = w n := by
  obtain ⟨hx, hy, hxy⟩ := D_fixed (n := 2 * n) z.val z.property
  refine ⟨?_, ?_, ?_⟩
  · rw [u, ← mul_pow, map_pow, hxy]
  · rw [v, map_add, hx, hy]
  · rw [w, map_mul, hxy, map_sub, hx, hy]

lemma J_fixed (n : ℕ) :
    rho J u = u ∧ rho J (v n) = v n ∧ rho J (w n) = w n := by
  have hx : rho J x = -y := by simp [x, y, rho_X, Fin.sum_univ_two, J]
  have hy : rho J y = x := by simp [x, y, rho_X, Fin.sum_univ_two, J]
  have hn : (-y) ^ (2 * n) = y ^ (2 * n) := by rw [pow_mul, neg_sq, ← pow_mul]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [u, v, w, map_mul, map_pow, map_add, map_sub, hx, hy, hn] <;> ring

lemma dihedral (n : ℕ) (hn : 1 ≤ n) :
    ∃ (G : Subgroup MUnit) (_ : Fintype G),
      Fintype.card G = 4 * n ∧ (∀ g ∈ G, g.val.det = 1) ∧
      (∀ g ∈ G, rho g u = u ∧ rho g (v n) = v n ∧ rho g (w n) = w n) ∧
      w n ^ 2 = u * (v n ^ 2 - 4 * u ^ n) := by
  let _ : NeZero (2 * n) := ⟨by omega⟩
  let e : Roots n × Bool ≃ binary n := Equiv.ofInjective (B n) (B_inj n)
  let _ := Fintype.ofFinite (Roots n)
  let _ : Fintype (binary n) := Fintype.ofEquiv _ e
  refine ⟨binary n, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_congr e.symm, Fintype.card_prod, Fintype.card_bool,
      ← Nat.card_eq_fintype_card, Roots, Complex.card_rootsOfUnity]
    ring
  · rintro _ ⟨⟨z, b⟩, rfl⟩
    cases b
    · exact D_det _
    · rw [B, Units.val_mul, Matrix.det_mul, D_det, J_det, one_mul]
  · rintro _ ⟨⟨z, b⟩, rfl⟩
    cases b
    · exact rot_fixed n z
    · obtain ⟨hu, hv, hw⟩ := J_fixed n
      simp only [B, map_mul, AlgEquiv.mul_apply, hu, hv, hw]
      exact rot_fixed n z
  · have hu : u ^ n = x ^ (2 * n) * y ^ (2 * n) := by
      rw [u, mul_pow, ← pow_mul, ← pow_mul]
    rw [hu, u, v, w]
    ring

open Matrix
open scoped ComplexOrder

lemma weyl (G : Subgroup MUnit) [Fintype G] :
    (∀ g ∈ G, g.val.det ^ Fintype.card G = 1) ∧
    (∃ H : Mat, H.conjTranspose = H ∧
      (∀ g ∈ G, g.val.conjTranspose * H * g.val = H) ∧
      (∀ v : Fin 2 → ℂ, v ≠ 0 →
        0 < (∑ i, ∑ j, star (v i) * H i j * v j).re)) := by
  constructor
  · intro g hg
    have hp : (⟨g, hg⟩ : G) ^ Fintype.card G = 1 := pow_card_eq_one
    have hu : g ^ Fintype.card G = 1 := congrArg Subtype.val hp
    rw [← Matrix.det_pow, ← Units.val_pow_eq_pow_val, hu, Units.val_one, Matrix.det_one]
  let A (g : G) : Mat := g.val.val.conjTranspose * g.val.val
  have hpos : (∑ g : G, A g).PosDef := by
    apply Matrix.posDef_sum Finset.univ_nonempty
    intro g _
    have hi := Matrix.mulVec_injective_of_isUnit g.val.isUnit
    simpa only [Matrix.mul_one, A] using
      (Matrix.PosDef.one (n := Fin 2) (R := ℂ)).conjTranspose_mul_mul_same hi
  refine ⟨∑ g : G, A g, hpos.isHermitian, ?_, ?_⟩
  · intro h hh
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Fintype.sum_equiv (Equiv.mulRight (⟨h, hh⟩ : G))
    intro g
    change h.val.conjTranspose * A g * h.val = A (g * ⟨h, hh⟩)
    simp only [A, Subgroup.coe_mul, Units.val_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · intro v hv
    have hp : 0 < (star v ⬝ᵥ ((∑ g : G, A g) *ᵥ v)).re := hpos.re_dotProduct_pos hv
    simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc] using hp

end
end OMA.P_mo_55995

open OMA.P_mo_55995 in
theorem OMA.solution : type_of% @OMA.S_mo_55995.main := by
  refine ⟨rho, rho_X, ?_, cyclic, dihedral, ?_⟩
  · intro G _
    exact reynolds G
  · intro G _
    exact weyl G
