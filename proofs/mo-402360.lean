/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @petepp2 (upstream commit f0ff8f17686f8937c26016b4a8a1f1738ae4f204).
Proof from @apullin (PR #185095, commit 62cea4b43ae984bb49a91b320f6f772d6ae29676).
Source: https://github.com/apullin/open-math-agents/blob/62cea4b43ae984bb49a91b320f6f772d6ae29676/proofs/mo-402360.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_mo_402360

-- Problem: mo-402360
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Dyer and Formanek, Characteristic subgroups and complete automorphism groups,
-- American Journal of Mathematics 99 (1977), 713–753, gives the finite rank result.
-- This proof uses the Magnus edge-chain representation of the metabelian quotient.

open scoped BigOperators commutatorElement

namespace MetabelianCompleteness

noncomputable section


/-- Naturality of the embedding by conjugation. -/
theorem conj_natural {G : Type*} [Group G] (e : MulAut G) (x : G) :
    e * MulAut.conj x * e⁻¹ = MulAut.conj (e x) := by
  ext y
  simp [MulAut.mul_apply, MulAut.inv_apply, MulAut.conj_apply, map_mul, map_inv]

theorem conj_injective_of_center {G : Type*} [Group G]
    (hc : Subgroup.center G = ⊥) : Function.Injective (MulAut.conj : G →* MulAut G) := by
  apply (MulAut.conj : G →* MulAut G).ker_eq_bot_iff.mp
  apply le_bot_iff.mp
  intro x hx
  have hz : x ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro y
    have h := DFunLike.congr_fun (MonoidHom.mem_ker.mp hx) y
    change x * y * x⁻¹ = y at h
    calc
      y * x = (x * y * x⁻¹) * x := congrArg (· * x) h.symm
      _ = x * y := by group
  rwa [hc] at hz

/-- The elementary last step of the automorphism tower argument. -/
theorem complete_of_characteristic_inners {G : Type*} [Group G]
    (hc : Subgroup.center G = ⊥) (hI : (MulAut.conj : G →* MulAut G).range.Characteristic) :
    Subgroup.center (MulAut G) = ⊥ ∧
      ∀ Φ : MulAut G ≃* MulAut G, ∃ ψ : MulAut G, ∀ φ, Φ φ = ψ * φ * ψ⁻¹ := by
  let I := (MulAut.conj : G →* MulAut G).range
  have hi := conj_injective_of_center hc
  refine ⟨?_, fun Φ => ?_⟩
  · apply le_bot_iff.mp
    intro e he
    rw [Subgroup.mem_bot]
    ext x
    apply hi
    rw [← conj_natural, MulAut.one_apply, Subgroup.mem_center_iff.mp he (MulAut.conj x) |>.symm]
    group
  · let j : G ≃* I := MulEquiv.ofBijective (MulAut.conj : G →* MulAut G).rangeRestrict
      ⟨fun _ _ h => hi (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
    let : I.Characteristic := hI
    let ψ : MulAut G := (j.trans (MulAut.characteristic I Φ)).trans j.symm
    have hψ (x : G) : Φ (MulAut.conj x) = MulAut.conj (ψ x) := by
      have h := j.apply_symm_apply (MulAut.characteristic I Φ (j x))
      exact (congrArg Subtype.val h).symm
    refine ⟨ψ, fun e => ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := ψ.surjective y
    have he : Φ (e * MulAut.conj x * e⁻¹) = Φ (MulAut.conj (e x)) :=
      congrArg Φ (conj_natural e x)
    rw [map_mul, map_mul, map_inv, hψ, hψ, conj_natural] at he
    apply hi
    simpa [MulAut.mul_apply, MulAut.inv_apply] using he

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Met (ι : Type*) := FreeGroup ι ⧸ derivedSeries (FreeGroup ι) 2
abbrev Ab (ι : Type*) := Multiplicative (ι → ℤ)
abbrev RingA (ι : Type*) := MonoidAlgebra ℤ (Ab ι)
abbrev Vec (ι : Type*) := ι → RingA ι

def X (i : ι) : Ab ι := Multiplicative.ofAdd (Pi.single i 1)

def coord (i : ι) : Ab ι →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (a.toAdd i)
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Fintype ι] in
@[simp] lemma coord_X (i j : ι) :
    coord i (X j) = Multiplicative.ofAdd (if i = j then 1 else 0) := by
  simp [coord, X, Pi.single_apply]

omit [Fintype ι] [DecidableEq ι] in
lemma ab_ext {a b : Ab ι} (h : ∀ i, coord i a = coord i b) : a = b := funext h

lemma ab_prod (a : Ab ι) : (∏ i, X i ^ a.toAdd i) = a := by
  apply ab_ext
  intro j
  rw [map_prod, Finset.prod_eq_single j]
  · rw [map_zpow, coord_X, if_pos rfl]
    change Multiplicative.ofAdd (a.toAdd j • (1 : ℤ)) = Multiplicative.ofAdd (a.toAdd j)
    simp
  · intro i _ hij
    simp [Ne.symm hij]
  · simp

def q : FreeGroup ι →* Met ι := QuotientGroup.mk' _
def x (i : ι) : Met ι := q (FreeGroup.of i)

def piF : FreeGroup ι →* Ab ι := FreeGroup.lift X

omit [Fintype ι] in
@[simp] lemma piF_of (i : ι) : piF (FreeGroup.of i) = X i := FreeGroup.lift_apply_of

lemma piF_surj : Function.Surjective (piF : FreeGroup ι → Ab ι) := by
  intro a
  have h : a ∈ (piF : FreeGroup ι →* Ab ι).range := by
    rw [← ab_prod a]
    refine Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ ?_ _
    exact ⟨FreeGroup.of i, piF_of i⟩
  exact h

lemma piF_ker : (piF : FreeGroup ι →* Ab ι).ker = commutator (FreeGroup ι) := by
  apply le_antisymm _ (Abelianization.commutator_subset_ker _)
  let r : Ab ι →* Abelianization (FreeGroup ι) :=
    { toFun := fun a => ∏ i, Abelianization.of (FreeGroup.of i) ^ a.toAdd i
      map_one' := by change (∏ i : ι, _ ^ (0 : ℤ)) = _; simp
      map_mul' := fun a b => by
        change (∏ i, _ ^ (a.toAdd i + b.toAdd i)) = _
        simp [zpow_add, Finset.prod_mul_distrib] }
  have hr : r.comp piF = Abelianization.of := FreeGroup.ext_hom _ _ fun i => by
    change r (piF (FreeGroup.of i)) = _
    rw [piF_of]
    change (∏ j : ι, Abelianization.of (FreeGroup.of j) ^ (Pi.single (M := fun _ : ι => ℤ) i 1 j)) = _
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  intro g hg
  rw [← Abelianization.ker_of]
  change Abelianization.of g = 1
  rw [← hr]
  change r (piF g) = 1
  rw [MonoidHom.mem_ker.mp hg, map_one]

def π : Met ι →* Ab ι :=
  QuotientGroup.lift _ piF ((derivedSeries_antitone (FreeGroup ι) (by decide : 1 ≤ 2)).trans
    (by rw [derivedSeries_one, piF_ker]))

@[simp] lemma π_q (g : FreeGroup ι) : π (q g) = piF g := rfl

@[simp] lemma π_x (i : ι) : π (x i) = X i := piF_of i

lemma π_surj : Function.Surjective (π : Met ι →* Ab ι) := by
  intro a
  obtain ⟨g, rfl⟩ := piF_surj a
  exact ⟨q g, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
lemma met_derived_two : derivedSeries (Met ι) 2 = ⊥ := by
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective (derivedSeries (FreeGroup ι) 2)) 2]
  exact (Subgroup.map_eq_bot_iff _).2 (le_of_eq (QuotientGroup.ker_mk' _).symm)

abbrev C (ι : Type*) := commutator (Met ι)

instance : CommGroup (C ι) :=
  { (inferInstance : Group (C ι)) with
    mul_comm := fun a b => by
      have h : IsMulCommutative (C ι) := Subgroup.commutator_self_eq_bot_iff.mp
        (met_derived_two (ι := ι))
      let := h
      exact mul_comm' a b }

lemma π_ker : (π : Met ι →* Ab ι).ker = C ι := by
  apply le_antisymm _ (Abelianization.commutator_subset_ker _)
  intro m hm
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (derivedSeries (FreeGroup ι) 2) m
  have hg : g ∈ commutator (FreeGroup ι) := by
    rw [← piF_ker]
    exact hm
  have hh : (commutator (FreeGroup ι)).map q = C ι :=
    map_derivedSeries_eq (QuotientGroup.mk'_surjective (derivedSeries (FreeGroup ι) 2)) 1
  change q g ∈ C ι
  rw [← hh]
  exact Subgroup.mem_map_of_mem q hg

omit [Fintype ι] [DecidableEq ι] in
lemma met_hom_ext {G : Type*} [Group G] {f g : Met ι →* G}
    (h : ∀ i, f (x i) = g (x i)) : f = g := by
  apply MonoidHom.ext
  intro m
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (derivedSeries (FreeGroup ι) 2) m
  exact DFunLike.congr_fun (FreeGroup.ext_hom (f.comp q) (g.comp q) h) u

/-- The monomial corresponding to a vertex. -/
def t : Ab ι →* RingA ι := MonoidAlgebra.of ℤ (Ab ι)
def d (i : ι) : RingA ι := t (X i) - 1
def e (i : ι) : Vec ι := Pi.single i 1

omit [Fintype ι] in
lemma d_ne (i : ι) : d i ≠ 0 := by
  intro h
  have h' : X i = 1 := MonoidAlgebra.of_injective
    ((sub_eq_zero.mp h).trans (map_one t).symm)
  have := congrArg (coord i) h'
  simp [coord_X] at this

omit [Fintype ι] in
lemma e_apply (i j : ι) : e i j = if j = i then 1 else 0 := by
  simp [e, Pi.single_apply, eq_comm]

/-- The boundary row of the lattice edge-chain module. -/
def bd : Vec ι →ₗ[RingA ι] RingA ι where
  toFun v := ∑ i, v i * d i
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.mul_sum, mul_assoc]

@[simp] lemma bd_e (i : ι) : bd (e i) = d i := by
  change (∑ j, e i j * d j) = _
  simp [e_apply]

def act : Ab ι →* MulAut (Multiplicative (Vec ι)) where
  toFun a :=
    { toFun := fun u => Multiplicative.ofAdd (t a • u.toAdd)
      invFun := fun u => Multiplicative.ofAdd (t a⁻¹ • u.toAdd)
      left_inv := fun u => by
        change t a⁻¹ • t a • u.toAdd = u.toAdd
        rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      right_inv := fun u => by
        change t a • t a⁻¹ • u.toAdd = u.toAdd
        rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
      map_mul' := fun u v => by
        change t a • (u.toAdd + v.toAdd) = t a • u.toAdd + t a • v.toAdd
        exact smul_add _ _ _ }
  map_one' := by ext1 u; change t (1 : Ab ι) • u.toAdd = u.toAdd; simp
  map_mul' a b := by
    ext1 u
    change t (a * b) • u.toAdd = t a • t b • u.toAdd
    rw [map_mul, mul_smul]

abbrev Semi (ι : Type*) := Multiplicative (Vec ι) ⋊[(act : Ab ι →* _)] Ab ι

def fρ : FreeGroup ι →* Semi ι :=
  FreeGroup.lift fun i => ⟨Multiplicative.ofAdd (e i), X i⟩

omit [Fintype ι] in
lemma fρ_right (g : FreeGroup ι) : (fρ g).right = piF g := by
  exact DFunLike.congr_fun
    (FreeGroup.ext_hom (SemidirectProduct.rightHom.comp fρ) piF fun i => by
      simp [fρ, piF]) g

lemma fρ_ker : derivedSeries (FreeGroup ι) 2 ≤ (fρ : FreeGroup ι →* Semi ι).ker := by
  rw [show 2 = 1 + 1 by decide, derivedSeries_succ, derivedSeries_one, Subgroup.commutator_le]
  intro g hg h hh
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  have hr (y : FreeGroup ι) (hy : y ∈ commutator (FreeGroup ι)) : (fρ y).right = 1 := by
    rw [fρ_right, ← piF_ker] at *
    exact hy
  apply SemidirectProduct.ext
  · change (fρ g).left.toAdd + t (fρ g).right • (fρ h).left.toAdd =
      (fρ h).left.toAdd + t (fρ h).right • (fρ g).left.toAdd
    simp only [hr _ hg, hr _ hh, map_one, one_smul]
    exact add_comm ((fρ g).left.toAdd : Vec ι) (fρ h).left.toAdd
  · simp [hr _ hg, hr _ hh]

def ρ : Met ι →* Semi ι := QuotientGroup.lift _ fρ fρ_ker
def D (u : Met ι) : Vec ι := (ρ u).left.toAdd

lemma ρ_right (u : Met ι) : (ρ u).right = π u := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (derivedSeries (FreeGroup ι) 2) u
  exact fρ_right g

@[simp] lemma D_x (i : ι) : D (x i) = e i := by
  change (fρ (FreeGroup.of i)).left.toAdd = _
  simp [fρ]

@[simp] lemma D_one : D (1 : Met ι) = 0 := by simp [D]
lemma D_mul (u v : Met ι) : D (u * v) = D u + t (π u) • D v := by
  simp only [D, map_mul, SemidirectProduct.mul_left, ρ_right]
  rfl

lemma D_inv (u : Met ι) : D u⁻¹ = -(t (π u)⁻¹ • D u) := by
  simp only [D, map_inv, SemidirectProduct.inv_left, ρ_right]
  rw [← map_inv act]
  rfl

lemma D_conj (u v : Met ι) :
    D (u * v * u⁻¹) = t (π u) • D v + (1 - t (π v)) • D u := by
  rw [D_mul, D_mul, D_inv, map_mul, smul_neg, smul_smul, ← map_mul,
    mul_comm (π u), mul_assoc, mul_inv_cancel, mul_one, sub_smul, one_smul]
  abel

lemma D_comm (u v : Met ι) :
    D ⁅u, v⁆ = (t (π u) - 1) • D v - (t (π v) - 1) • D u := by
  change D ((u * v * u⁻¹) * v⁻¹) = _
  have h : π (u * v * u⁻¹) = π v := by simp
  rw [D_mul, D_conj, D_inv, h, smul_neg, smul_smul, ← map_mul, mul_inv_cancel, map_one]
  simp only [sub_smul, one_smul]
  abel

lemma bd_D (u : Met ι) : bd (D u) = t (π u) - 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (derivedSeries (FreeGroup ι) 2) u
  change bd (D (q g)) = t (π (q g)) - 1
  induction g using FreeGroup.induction_on with
  | C1 => simp only [map_one, D_one, map_zero, sub_self]
  | of i => change bd (D (x i)) = t (π (x i)) - 1; simp [d]
  | inv_of i hi =>
      simp only [map_inv, D_inv, map_neg, map_smul, smul_eq_mul, hi, mul_sub,
        ← map_mul, inv_mul_cancel, map_one]
      ring
  | mul a b ha hb =>
      simp only [map_mul, D_mul, map_add, map_smul, smul_eq_mul, ha, hb]
      ring

lemma D_conj_C (u v : Met ι) (hv : v ∈ C ι) :
    D (u * v * u⁻¹) = t (π u) • D v := by
  have h : π v = 1 := MonoidHom.mem_ker.mp ((π_ker (ι := ι)).symm ▸ hv)
  simp [D_conj, h]

lemma sum_basis (v : Vec ι) : (∑ i : ι, v i • e i) = v := by
  classical
  funext j
  simp [Finset.sum_apply, Pi.smul_apply, e_apply, mul_ite]

def extend {W : Type*} [AddCommGroup W] (f : Ab ι → W) : RingA ι →+ W :=
  (Finsupp.liftAddHom fun a : Ab ι =>
    { toFun := fun k : ℤ => k • f a
      map_zero' := zero_zsmul _
      map_add' := fun _ _ => add_zsmul _ _ _ }).comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

omit [Fintype ι] in
omit [DecidableEq ι] in
@[simp] lemma extend_t {W : Type*} [AddCommGroup W] (f : Ab ι → W) (a : Ab ι) :
    extend f (t a) = f a := by
  simp [extend, t, MonoidAlgebra.of]

def extendVec {W : Type*} [AddCommGroup W] (f : ι → Ab ι → W) : Vec ι →+ W where
  toFun v := ∑ i, extend (f i) (v i)
  map_zero' := by simp
  map_add' v w := by simp [Finset.sum_add_distrib]

@[simp] lemma extendVec_basis {W : Type*} [AddCommGroup W] (f : ι → Ab ι → W)
    (a : Ab ι) (i : ι) : extendVec f (t a • e i) = f i a := by
  classical
  simp [extendVec, Pi.smul_apply, e_apply, apply_ite]

lemma vec_addHom_ext {W : Type*} [AddCommGroup W] {f g : Vec ι →+ W}
    (h : ∀ (a : Ab ι) (i : ι), f (t a • e i) = g (t a • e i)) : f = g := by
  apply AddMonoidHom.ext
  intro v
  rw [← sum_basis v, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  generalize v i = r
  induction r using MonoidAlgebra.induction_on with
  | of a => exact h a i
  | add r s hr hs => simp only [add_smul, map_add, hr, hs]
  | smul k r hr =>
      rw [smul_assoc, map_zsmul, map_zsmul, hr]

def s (a : Ab ι) : Met ι := Classical.choose (π_surj a)
@[simp] lemma π_s (a : Ab ι) : π (s a) = a := Classical.choose_spec (π_surj a)

def edge (i : ι) (a : Ab ι) : C ι :=
  ⟨s a * x i * (s (a * X i))⁻¹, by
    rw [← π_ker, MonoidHom.mem_ker]
    simp⟩

/-- A lattice edge evaluates to the corresponding based loop, in the abelian commutator subgroup. -/
def evalChain : Vec ι →+ Additive (C ι) :=
  extendVec (fun i a => Additive.ofMul (edge i a))

@[simp] lemma evalChain_basis (a : Ab ι) (i : ι) :
    evalChain (t a • e i) = Additive.ofMul (edge i a) :=
  extendVec_basis _ _ _

def unC : Additive (C ι) → Met ι := fun c => c.toMul.val
omit [Fintype ι] in
omit [DecidableEq ι] in
@[simp] lemma unC_zero : unC (0 : Additive (C ι)) = 1 := rfl
omit [Fintype ι] in
omit [DecidableEq ι] in
@[simp] lemma unC_add (c b : Additive (C ι)) : unC (c + b) = unC c * unC b := rfl
omit [Fintype ι] in
omit [DecidableEq ι] in
@[simp] lemma unC_neg (c : Additive (C ι)) : unC (-c) = (unC c)⁻¹ := rfl
@[simp] lemma unC_edge (i : ι) (a : Ab ι) :
    unC (Additive.ofMul (edge i a)) = s a * x i * (s (a * X i))⁻¹ := rfl

/-- Telescoping the loop labels along a free word. -/
lemma evalChain_word (g : FreeGroup ι) (a : Ab ι) :
    unC (evalChain (t a • D (q g))) = s a * q g * (s (a * π (q g)))⁻¹ := by
  induction g using FreeGroup.induction_on generalizing a with
  | C1 => simp
  | of i =>
      change unC (evalChain (t a • D (x i))) = s a * x i * (s (a * π (x i)))⁻¹
      simp
  | inv_of i ih =>
      have hi := ih (a * (X i)⁻¹)
      change unC (evalChain (t (a * (X i)⁻¹) • D (x i))) =
        s (a * (X i)⁻¹) * x i * (s ((a * (X i)⁻¹) * π (x i)))⁻¹ at hi
      change unC (evalChain (t a • D ((x i)⁻¹))) =
        s a * (x i)⁻¹ * (s (a * π ((x i)⁻¹)))⁻¹
      simp only [D_inv, map_inv, π_x, smul_neg, smul_smul, ← map_mul, map_neg, unC_neg, hi,
        inv_mul_cancel_right]
      group
  | mul g h hg hh =>
      rw [map_mul q, D_mul, smul_add, smul_smul, ← map_mul t, map_add, unC_add, hg, hh,
        map_mul π, mul_assoc a]
      group

lemma evalChain_met (u : Met ι) (a : Ab ι) :
    unC (evalChain (t a • D u)) = s a * u * (s (a * π u))⁻¹ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (derivedSeries (FreeGroup ι) 2) u
  exact evalChain_word g a

lemma ρ_inj : Function.Injective (ρ : Met ι → Semi ι) := by
  apply ρ.ker_eq_bot_iff.mp
  apply le_bot_iff.mp
  intro u hu
  have hp : π u = 1 := by
    rw [← ρ_right, MonoidHom.mem_ker.mp hu, SemidirectProduct.one_right]
  have hd : D u = 0 := by simp [D, MonoidHom.mem_ker.mp hu]
  have h := evalChain_met u (1 : Ab ι)
  simp only [hd, hp, smul_zero, map_zero, unC_zero, mul_one] at h
  change u = 1
  calc
    u = (s (1 : Ab ι))⁻¹ * (s 1 * u * (s 1)⁻¹) * s 1 := by group
    _ = 1 := by rw [← h]; group

lemma met_ext {u v : Met ι} (hπ : π u = π v) (hD : D u = D v) : u = v :=
  ρ_inj (SemidirectProduct.ext hD (by simpa only [ρ_right] using hπ))

def Dadd : Additive (C ι) →+ Vec ι where
  toFun c := D (unC c)
  map_zero' := D_one
  map_add' u v := by
    have h : π (unC u) = 1 := MonoidHom.mem_ker.mp ((π_ker (ι := ι)).symm ▸ u.toMul.property)
    simp [D_mul, h]

lemma D_edge (a : Ab ι) (i : ι) :
    D (unC (Additive.ofMul (edge i a))) = D (s a) + t a • e i - D (s (a * X i)) := by
  rw [unC_edge, D_mul, D_mul, D_inv]
  simp only [π_s, π_x, D_x, map_mul π, smul_neg, smul_smul, ← map_mul, mul_inv_cancel,
    map_one, one_smul, sub_eq_add_neg]

lemma evalChain_cycle (v : Vec ι) (hv : bd v = 0) :
    D (unC (evalChain v)) = v := by
  let F := extend (fun a : Ab ι => D (s a))
  have h : Dadd.comp evalChain = AddMonoidHom.id (Vec ι) - F.comp bd.toAddMonoidHom := by
    apply vec_addHom_ext
    intro a i
    change D (unC (evalChain (t a • e i))) = t a • e i - F (bd (t a • e i))
    rw [evalChain_basis, D_edge, map_smul, bd_e]
    change _ = _ - F (t a * (t (X i) - 1))
    rw [mul_sub, mul_one, ← map_mul t, map_sub]
    simp only [F, extend_t]
    abel
  have hh := DFunLike.congr_fun h v
  change D (unC (evalChain v)) = v - F (bd v) at hh
  simpa [hv] using hh

lemma D_surj_cycle (v : Vec ι) (hv : bd v = 0) : ∃ u : C ι, D u.val = v :=
  ⟨(evalChain v).toMul, evalChain_cycle v hv⟩

lemma π_C {u : Met ι} (hu : u ∈ C ι) : π u = 1 :=
  MonoidHom.mem_ker.mp ((π_ker (ι := ι)).symm ▸ hu)

lemma bd_C (u : C ι) : bd (D u.val) = 0 := by rw [bd_D, π_C u.property, map_one, sub_self]

def clear (i : ι) : Ab ι →* Ab ι where
  toFun a := Multiplicative.ofAdd fun j => if j = i then 0 else a.toAdd j
  map_one' := by
    funext j
    change (if j = i then (0 : ℤ) else 0) = 0
    simp
  map_mul' a b := by
    funext j
    change (if j = i then 0 else a.toAdd j + b.toAdd j) =
      (if j = i then 0 else a.toAdd j) + (if j = i then 0 else b.toAdd j)
    split <;> simp_all

omit [Fintype ι] in
@[simp] lemma clear_X_same (i : ι) : clear i (X i) = 1 := by
  funext j
  change (if j = i then (0 : ℤ) else Pi.single (M := fun _ : ι => ℤ) i 1 j) = 0
  by_cases h : j = i
  · exact if_pos h
  · rw [if_neg h, Pi.single_eq_of_ne h]

omit [Fintype ι] in
lemma clear_X_ne {i j : ι} (h : j ≠ i) : clear i (X j) = X j := by
  funext k
  change (if k = i then (0 : ℤ) else Pi.single (M := fun _ : ι => ℤ) j 1 k) = Pi.single (M := fun _ : ι => ℤ) j 1 k
  by_cases hk : k = i <;> simp [hk, Pi.single_apply, Ne.symm h]

omit [Fintype ι] in
lemma clear_factor (i : ι) (a : Ab ι) : clear i a * X i ^ a.toAdd i = a := by
  apply ab_ext
  intro j
  rw [map_mul, map_zpow, coord_X]
  change (if j = i then 0 else a.toAdd j) + a.toAdd i • (if j = i then 1 else 0) = a.toAdd j
  by_cases h : j = i <;> simp [h]

def ev (i : ι) : RingA ι →+* RingA ι := MonoidAlgebra.mapDomainRingHom ℤ (clear i)

omit [Fintype ι] in
@[simp] lemma ev_t (i : ι) (a : Ab ι) : ev i (t a) = t (clear i a) :=
  MonoidAlgebra.mapDomain_single

omit [Fintype ι] in
@[simp] lemma ev_d_self (i : ι) : ev i (d i) = 0 := by simp [d]

omit [Fintype ι] in
lemma ev_d_ne {i j : ι} (h : j ≠ i) : ev i (d j) = d j := by simp [d, clear_X_ne h]

omit [Fintype ι] in
lemma ev_zero_dvd (i : ι) (r : RingA ι) (hr : ev i r = 0) : d i ∣ r := by
  let I : Ideal (RingA ι) := Ideal.span {d i}
  let f := Ideal.Quotient.mk I
  have hd : f (d i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have ht : f (t (X i)) = 1 := by
    rw [d, map_sub, map_one, sub_eq_zero] at hd
    exact hd
  have h (v : RingA ι) : f v = f (ev i v) := by
    induction v using MonoidAlgebra.induction_on with
    | of a =>
      change f (t a) = f (ev i (t a))
      rw [ev_t]
      let T : Ab ι →* (RingA ι ⧸ I) := f.toMonoidHom.comp t
      change T a = T (clear i a)
      have he : T (X i) = 1 := ht
      have hh : T (X i ^ a.toAdd i) = 1 :=
        MonoidHom.mem_ker.mp (T.ker.zpow_mem (MonoidHom.mem_ker.mpr he) _)
      conv_lhs => rw [← clear_factor i a]
      rw [map_mul, hh, mul_one]
    | add r s hr hs => simp only [map_add, hr, hs]
    | smul k r hr => simp only [map_zsmul, hr]
  have hh := h r
  rw [hr, map_zero] at hh
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh : r ∈ I)

omit [Fintype ι] in
lemma d_cancel_dvd {i j : ι} (h : i ≠ j) (r : RingA ι) (hr : d i ∣ d j * r) : d i ∣ r := by
  apply ev_zero_dvd
  obtain ⟨s, hs⟩ := hr
  have hh := congrArg (ev i) hs
  rw [map_mul, map_mul, ev_d_self, zero_mul, ev_d_ne h.symm] at hh
  exact (mul_eq_zero.mp hh).resolve_left (d_ne j)

def aug : RingA ι →+* ℤ := (MonoidAlgebra.lift ℤ ℤ (Ab ι) 1).toRingHom

omit [Fintype ι] in
omit [DecidableEq ι] in
@[simp] lemma aug_single (a : Ab ι) (r : ℤ) : aug (MonoidAlgebra.single a r) = r := by
  simp [aug, MonoidAlgebra.lift_single]

omit [Fintype ι] in
omit [DecidableEq ι] in
@[simp] lemma aug_t (a : Ab ι) : aug (t a) = 1 := aug_single a 1

omit [Fintype ι] in
lemma aug_ev (i : ι) (r : RingA ι) : aug (ev i r) = aug r := by
  induction r using MonoidAlgebra.induction_on with
  | of a => change aug (ev i (t a)) = aug (t a); simp
  | add r s hr hs => simp only [map_add, hr, hs]
  | smul k r hr => simp only [map_zsmul, hr]

lemma aug_D (m : Met ι) (i : ι) : aug (D m i) = (π m).toAdd i := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (derivedSeries (FreeGroup ι) 2) m
  change aug (D (q g) i) = (π (q g)).toAdd i
  induction g using FreeGroup.induction_on with
  | C1 => simp only [map_one, D_one, Pi.zero_apply, map_zero]; rfl
  | of j =>
    change aug (D (x j) i) = (π (x j)).toAdd i
    simp [X, e_apply, Pi.single_apply, apply_ite]
  | inv_of j ih =>
    simp only [map_inv, D_inv, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, map_neg,
      map_mul, aug_t, one_mul, ih]
    rfl
  | mul a b ha hb =>
    simp only [map_mul, D_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
      aug_t, one_mul, ha, hb]
    rfl

omit [DecidableEq ι] in
lemma aug_unit_monomial {r s : RingA ι} (hrs : r * s = 1) (hr : aug r = 1) :
    ∃ a : Ab ι, r = t a := by
  classical
  have hrn : r ≠ 0 := by intro h; simp [h] at hrs
  have hsn : s ≠ 0 := by intro h; simp [h] at hrs
  let R := r.coeff.support
  let S := s.coeff.support
  have hR : R.Nonempty := Finsupp.support_nonempty_iff.mpr (fun h => hrn (MonoidAlgebra.coeff_injective h))
  have hS : S.Nonempty := Finsupp.support_nonempty_iff.mpr (fun h => hsn (MonoidAlgebra.coeff_injective h))
  have hcard : R.card ≤ 1 := by
    by_contra! hc
    have hs : 0 < S.card := Finset.card_pos.mpr hS
    have hcs : 1 < R.card * S.card := Nat.one_lt_mul_iff.mpr ⟨Finset.card_pos.mpr hR, hs, Or.inl hc⟩
    obtain ⟨p, hp, q, hq, hne, hup, huq⟩ := TwoUniqueProds.uniqueMul_of_one_lt_card hcs
    have key (v : Ab ι × Ab ι) (hv : v ∈ R ×ˢ S) (hu : UniqueMul R S v.1 v.2) :
        v.1 * v.2 = 1 := by
      have hsupp := Finset.mem_product.mp hv
      by_contra hn
      have hl := MonoidAlgebra.coeff_mul_mul_of_uniqueMul (f := r) (g := s) hu
      rw [hrs] at hl
      change Finsupp.single (1 : Ab ι) (1 : ℤ) (v.1 * v.2) = _ at hl
      rw [Finsupp.single_eq_of_ne hn] at hl
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hsupp.1)
        (Finsupp.mem_support_iff.mp hsupp.2) hl.symm
    have hh := hup (Finset.mem_product.mp hq).1 (Finset.mem_product.mp hq).2
      ((key q hq huq).trans (key p hp hup).symm)
    exact hne (Prod.ext hh.1 hh.2).symm
  obtain ⟨a, ha⟩ := hR
  have he : R = {a} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨ha, fun b hb => (Finset.card_le_one.mp hcard) b hb a ha⟩
  have hf : r = MonoidAlgebra.single a (r.coeff a) := by
    apply MonoidAlgebra.coeff_injective
    ext b
    by_cases hb : b = a
    · subst b; simp
    · have hn : b ∉ r.coeff.support := by change b ∉ R; simp [he, hb]
      simpa [hb] using Finsupp.notMem_support_iff.mp hn
  refine ⟨a, ?_⟩
  have hc : r.coeff a = 1 := by
    calc
      r.coeff a = aug (MonoidAlgebra.single a (r.coeff a)) := (aug_single ..).symm
      _ = 1 := hf ▸ hr
  exact hf.trans (by rw [hc]; rfl)

abbrev AutM (ι : Type*) := MulAut (Met ι)

omit [Fintype ι] [DecidableEq ι] in
lemma in_C_aut (α : AutM ι) {u : Met ι} (hu : u ∈ C ι) : α u ∈ C ι :=
  Subgroup.characteristic_iff_le_comap.mp inferInstance α hu

def res : AutM ι →* MulAut (C ι) where
  toFun α := MulAut.characteristic (C ι) α
  map_one' := by ext1 u; apply Subtype.ext; rfl
  map_mul' _ _ := by ext1 u; apply Subtype.ext; rfl

omit [Fintype ι] in
omit [DecidableEq ι] in
@[simp] lemma res_val (α : AutM ι) (u : C ι) : (res α u).val = α u.val := rfl

def abEquiv : Abelianization (Met ι) ≃* Ab ι :=
  MulEquiv.ofBijective (Abelianization.lift π) ⟨by
    apply (Abelianization.lift π).ker_eq_bot_iff.mp
    apply le_bot_iff.mp
    intro a ha
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator (Met ι)) a
    change π g = 1 at ha
    have hg : g ∈ C ι := (π_ker (ι := ι)) ▸ (MonoidHom.mem_ker.mpr ha : g ∈ π.ker)
    exact MonoidHom.mem_ker.mp (show g ∈ Abelianization.of.ker from (Abelianization.ker_of (Met ι)).symm ▸ hg),
    fun a => by
      obtain ⟨g, rfl⟩ := π_surj a
      exact ⟨Abelianization.of g, rfl⟩⟩

def abAut (α : AutM ι) : MulAut (Ab ι) :=
  abEquiv.symm.trans (α.abelianizationCongr.trans abEquiv)

@[simp] lemma abAut_π (α : AutM ι) (u : Met ι) : abAut α (π u) = π (α u) := by
  have h : abEquiv (Abelianization.of u) = π u := rfl
  rw [← h]
  simp [abAut]
  rfl

/-- The universal property of the free metabelian group. -/
def metLift (f : ι → Met ι) : Met ι →* Met ι :=
  QuotientGroup.lift _ (FreeGroup.lift f)
    ((Subgroup.map_eq_bot_iff _).mp (le_bot_iff.mp
      ((map_derivedSeries_le_derivedSeries (FreeGroup.lift f) 2).trans (met_derived_two.le))))

omit [Fintype ι] in
omit [DecidableEq ι] in
@[simp] lemma metLift_x (f : ι → Met ι) (i : ι) : metLift f (x i) = f i := by
  change FreeGroup.lift f (FreeGroup.of i) = _
  simp

def metAut (f g : ι → Met ι) (hl : ∀ i, metLift g (f i) = x i)
    (hr : ∀ i, metLift f (g i) = x i) : AutM ι :=
  { metLift f with
    invFun := metLift g
    left_inv := fun u => DFunLike.congr_fun
      (met_hom_ext (f := (metLift g).comp (metLift f)) (g := MonoidHom.id _)
        (fun i => by simpa using hl i)) u
    right_inv := fun u => DFunLike.congr_fun
      (met_hom_ext (f := (metLift f).comp (metLift g)) (g := MonoidHom.id _)
        (fun i => by simpa using hr i)) u }

omit [Fintype ι] in
omit [DecidableEq ι] in
@[simp] lemma metAut_x (f g : ι → Met ι) (hl hr) (i : ι) : metAut f g hl hr (x i) = f i :=
  metLift_x f i

omit [Fintype ι] in
omit [DecidableEq ι] in
@[simp] lemma metAut_inv_x (f g : ι → Met ι) (hl hr) (i : ι) : (metAut f g hl hr)⁻¹ (x i) = g i :=
  metLift_x g i

def columns (f : ι → Vec ι) : Vec ι →ₗ[RingA ι] Vec ι where
  toFun v := ∑ i, v i • f i
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum, smul_smul]

@[simp] lemma columns_e (f : ι → Vec ι) (i : ι) : columns f (e i) = f i := by
  classical
  change (∑ j, e i j • f j) = _
  simp [e_apply, ite_smul]

def P (α : AutM ι) : Vec ι →ₗ[RingA ι] Vec ι := columns (fun i => D (α (x i)))

abbrev IA (α : AutM ι) : Prop := ∀ u : Met ι, π (α u) = π u

lemma ia_of_gen (α : AutM ι) (h : ∀ i, π (α (x i)) = π (x i)) : IA α := by
  intro u
  exact DFunLike.congr_fun (met_hom_ext (f := π.comp α.toMonoidHom) (g := π) h) u

lemma ia_inv {α : AutM ι} (h : IA α) : IA α⁻¹ := by
  intro u
  simpa using (h (α⁻¹ u)).symm

lemma P_D (α : AutM ι) (h : IA α) (u : Met ι) : P α (D u) = D (α u) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (derivedSeries (FreeGroup ι) 2) u
  change P α (D (q g)) = D (α (q g))
  induction g using FreeGroup.induction_on with
  | C1 => simp only [map_one, D_one, map_zero]
  | of i => change P α (D (x i)) = D (α (x i)); simp [P]
  | inv_of i ih => simp only [map_inv, D_inv, map_neg, map_smul, ih, h]
  | mul u v hu hv => simp only [map_mul, D_mul, map_add, map_smul, hu, hv, h]

lemma P_bd (α : AutM ι) (h : IA α) (v : Vec ι) : bd (P α v) = bd v := by
  have hh (i : ι) : bd (P α (e i)) = bd (e i) := by
    rw [← D_x, P_D α h, bd_D, bd_D, h]
  rw [← sum_basis v]
  simp only [map_sum, map_smul, hh]

def k (i j : ι) : Vec ι := d i • e j - d j • e i

omit [Fintype ι] in
lemma k_apply (i j l : ι) : k i j l = d i * (if l = j then 1 else 0) -
    d j * (if l = i then 1 else 0) := by
  simp [k, Pi.sub_apply, Pi.smul_apply, e_apply]

omit [Fintype ι] in
@[simp] lemma k_self (i : ι) : k i i = 0 := sub_self _
omit [Fintype ι] in
lemma k_swap (i j : ι) : k j i = -k i j := by simp [k]
omit [Fintype ι] in
lemma k_right {i j : ι} (h : i ≠ j) : k i j j = d i := by simp [k_apply, h.symm]
omit [Fintype ι] in
lemma k_left {i j : ι} (h : i ≠ j) : k i j i = -d j := by simp [k_apply, h]
omit [Fintype ι] in
lemma k_other {i j l : ι} (hi : l ≠ i) (hj : l ≠ j) : k i j l = 0 := by simp [k_apply, hi, hj]

omit [Fintype ι] in
lemma k_ne {i j : ι} (h : i ≠ j) : k i j ≠ 0 := by
  intro hh
  exact d_ne i (by simpa [k_right h] using congrFun hh j)

@[simp] lemma bd_k (i j : ι) : bd (k i j) = 0 := by
  simp [k, mul_comm (d i) (d j)]

lemma k_comm (i j : ι) : D ⁅x i, x j⁆ = k i j := by simp [D_comm, k, d]

omit [DecidableEq ι] in
lemma scalar_cancel {r s : RingA ι} {v : Vec ι} (hv : v ≠ 0)
    (h : r • v = s • v) : r = s := by
  by_contra hne
  apply hv
  funext i
  have hh : r * v i = s * v i := congrFun h i
  exact (mul_eq_zero.mp (show (r - s) * v i = 0 by rw [sub_mul, hh, sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

omit [Fintype ι] [DecidableEq ι] in
lemma scalar_vec_cancel {r : RingA ι} (hr : r ≠ 0) {v w : Vec ι}
    (h : r • v = r • w) : v = w := by
  funext i
  exact mul_left_cancel₀ hr (show r * v i = r * w i from congrFun h i)

lemma nonzero_C [Nontrivial ι] : ∃ u : C ι, D u.val ≠ 0 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨u, hu⟩ := D_surj_cycle (k i j) (bd_k i j)
  exact ⟨u, hu ▸ k_ne hij⟩

omit [Fintype ι] [DecidableEq ι] in
lemma t_inj : Function.Injective (t : Ab ι → RingA ι) := MonoidAlgebra.of_injective

lemma met_center [Nontrivial ι] : Subgroup.center (Met ι) = ⊥ := by
  apply le_bot_iff.mp
  intro u hu
  have hc (v : Met ι) : u * v * u⁻¹ = v := by
    rw [← Subgroup.mem_center_iff.mp hu v, mul_inv_cancel_right]
  obtain ⟨w, hw⟩ := nonzero_C (ι := ι)
  have hp : π u = 1 := by
    apply t_inj
    apply scalar_cancel hw
    rw [← D_conj_C u w.val w.property, hc, map_one, one_smul]
  have hm : u ∈ C ι := (π_ker (ι := ι)) ▸ (MonoidHom.mem_ker.mpr hp : u ∈ π.ker)
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have hd : d i • D u = 0 := by
    have hh : x i * u * (x i)⁻¹ = u := by
      rw [Subgroup.mem_center_iff.mp hu (x i), mul_inv_cancel_right]
    have hD := D_conj_C (x i) u hm
    rw [hh, π_x] at hD
    rw [d, sub_smul, one_smul, ← hD, sub_self]
  change u = 1
  apply met_ext
  · simpa only [map_one] using hp
  · rw [D_one]
    apply scalar_vec_cancel (d_ne i)
    simpa only [smul_zero] using hd

omit [Fintype ι] [DecidableEq ι] in
lemma t_ne (a : Ab ι) : t a ≠ 0 := by
  intro h
  have hh : t a * t a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [h, zero_mul] at hh
  exact zero_ne_one hh

lemma D_inj_C {u v : C ι} (h : D u.val = D v.val) : u = v :=
  Subtype.ext (met_ext ((π_C u.property).trans (π_C v.property).symm) h)

omit [Fintype ι] [DecidableEq ι] in
lemma C_conj (g : Met ι) (u : C ι) : g * u.val * g⁻¹ ∈ C ι :=
  (show (C ι).Normal from inferInstance).conj_mem _ u.property g

def Acts (α : AutM ι) (a : Ab ι) : Prop :=
  ∀ u : C ι, D (α u.val) = t a • D u.val

lemma ia_of_scalar [Nontrivial ι] {α : AutM ι} {a : Ab ι} (h : Acts α a) : IA α := by
  intro g
  obtain ⟨u, hu⟩ := nonzero_C (ι := ι)
  have hD : D (α u.val) ≠ 0 := by
    rw [h u]
    intro hh
    exact hu (scalar_vec_cancel (t_ne a) (by simpa only [smul_zero] using hh))
  have hc := h ⟨_, C_conj g u⟩
  change D (α (g * u.val * g⁻¹)) = t a • D (g * u.val * g⁻¹) at hc
  rw [map_mul, map_mul, map_inv, D_conj_C _ _ (in_C_aut α u.property),
    D_conj_C _ _ u.property, smul_smul, mul_comm (t a), ← smul_smul, ← h u] at hc
  exact t_inj (scalar_cancel hD hc)

/-- Fixing the commutator subgroup pointwise is conjugation by a closed chain. -/
lemma fixed_C_inner [Nontrivial ι] {α : AutM ι} (h : Acts α 1) :
    ∃ g : C ι, α = MulAut.conj g.val := by
  have ha := ia_of_scalar h
  let F : Vec ι →ₗ[RingA ι] Vec ι := P α - LinearMap.id
  let c := fun i : ι => F (e i)
  have hF (v : Vec ι) (hv : bd v = 0) : F v = 0 := by
    obtain ⟨u, rfl⟩ := D_surj_cycle v hv
    change P α (D u.val) - D u.val = 0
    rw [P_D _ ha, h u, map_one, one_smul, sub_self]
  have hb (i : ι) : bd (c i) = 0 := by
    change bd (P α (e i) - e i) = 0
    rw [map_sub, P_bd α ha, sub_self]
  have hrel (i j : ι) : d i • c j = d j • c i := by
    have hh := hF (k i j) (bd_k i j)
    rw [k, map_sub, map_smul, map_smul] at hh
    exact sub_eq_zero.mp hh
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hdiv (l : ι) : d i ∣ c i l := by
    apply d_cancel_dvd hij
    exact ⟨c j l, (congrFun (hrel i j) l).symm⟩
  choose w hw using hdiv
  have hi : c i = d i • w := funext hw
  have hci (l : ι) : c l = d l • w := by
    apply scalar_vec_cancel (d_ne i)
    rw [hrel, hi, smul_smul, smul_smul, mul_comm]
  have hwd : bd w = 0 := by
    have hh := hb i
    rw [hi, map_smul, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (d_ne i)
  obtain ⟨g, hg⟩ := D_surj_cycle (-w) (by simp [hwd])
  refine ⟨g, ?_⟩
  apply MulEquiv.toMonoidHom_injective
  apply met_hom_ext
  intro l
  change α (x l) = g.val * x l * g.val⁻¹
  apply met_ext
  · rw [ha, map_mul, map_mul, map_inv, π_C g.property, one_mul, inv_one, mul_one]
  · have hh := hci l
    change P α (e l) - e l = d l • w at hh
    rw [← D_x, P_D _ ha, D_x] at hh
    rw [D_conj, π_C g.property, map_one, one_smul, π_x, D_x, hg, smul_neg, ← neg_smul,
      neg_sub]
    exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)

lemma scalar_inner [Nontrivial ι] {α : AutM ι} {a : Ab ι} (h : Acts α a) :
    α ∈ (MulAut.conj : Met ι →* AutM ι).range := by
  obtain ⟨g, rfl⟩ := π_surj a
  let β := (MulAut.conj g)⁻¹ * α
  have hb : Acts β 1 := by
    intro u
    change D (g⁻¹ * α u.val * g) = t (1 : Ab ι) • D u.val
    have hD := D_conj_C g⁻¹ (α u.val) (in_C_aut α u.property)
    rw [inv_inv] at hD
    rw [hD, h u, map_inv π, smul_smul, ← map_mul, inv_mul_cancel]
  obtain ⟨v, hv⟩ := fixed_C_inner hb
  refine ⟨g * v.val, ?_⟩
  rw [map_mul, ← hv]
  change MulAut.conj g * ((MulAut.conj g)⁻¹ * α) = α
  group

lemma P_cols (α : AutM ι) (v : Vec ι) : P α v = ∑ i, v i • P α (e i) := by
  simp [P, columns_e]
  rfl

/-- Multiplying one generator by a commutator in two other generators. -/
lemma elementary {i j l : ι} (hi : l ≠ i) (hj : l ≠ j) :
    ∃ T : AutM ι, IA T ∧
      (∀ v : Vec ι, P T v = v + v l • k i j) ∧
      (∀ v : Vec ι, P T⁻¹ v = v - v l • k i j) := by
  let c := ⁅x i, x j⁆
  have hc : π c = 1 := by simp [c, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have hd : D c = k i j := k_comm i j
  let f := fun m : ι => if m = l then c * x m else x m
  let g := fun m : ι => if m = l then c⁻¹ * x m else x m
  have hf : metLift f c = c := by
    simp [c, map_commutatorElement, f, hi.symm, hj.symm]
  have hg : metLift g c = c := by
    simp [c, map_commutatorElement, g, hi.symm, hj.symm]
  have hfg (m : ι) : metLift g (f m) = x m := by
    by_cases hm : m = l <;> simp [f, g, hm, hg]
  have hgf (m : ι) : metLift f (g m) = x m := by
    by_cases hm : m = l <;> simp [f, g, hm, hf]
  let T := metAut f g hfg hgf
  have hT (m : ι) : T (x m) = f m := metAut_x _ _ _ _ _
  have hTi (m : ι) : T⁻¹ (x m) = g m := metAut_inv_x _ _ _ _ _
  refine ⟨T, ia_of_gen T (fun m => by rw [hT]; by_cases hm : m = l <;> simp [f, hm, hc]), ?_, ?_⟩
  · intro v
    have hcol (m : ι) : P T (e m) = e m + (if m = l then k i j else 0) := by
      simp only [P, columns_e, hT]
      by_cases hm : m = l
      · simp only [f, if_pos hm, D_mul, hc, map_one, one_smul, D_x, hd, add_comm]
      · simp [f, hm]
    rw [P_cols]
    simp only [hcol, smul_add, Finset.sum_add_distrib, sum_basis, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · intro v
    have hcol (m : ι) : P T⁻¹ (e m) = e m - (if m = l then k i j else 0) := by
      simp only [P, columns_e, hTi]
      by_cases hm : m = l
      · simp only [g, if_pos hm, D_mul, D_inv, map_inv π, hc, inv_one, map_one, one_smul,
          D_x, hd, sub_eq_add_neg, add_comm]
      · simp [g, hm]
    rw [P_cols]
    simp only [hcol, smul_sub, Finset.sum_sub_distrib, sum_basis, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]

def ComOnC (H : Subgroup (AutM ι)) : Prop :=
  ∀ ⦃α β : AutM ι⦄, α ∈ H → β ∈ H → Commute (res α) (res β)

lemma P_cycle_conj (α T : AutM ι) (ha : IA α) (hT : IA T)
    (u : C ι) :
    P T (P α (P T⁻¹ (D u.val))) = D ((T * α * T⁻¹) u.val) := by
  simp only [P_D _ (ia_inv hT), P_D _ ha, P_D _ hT, MulAut.mul_apply]

lemma P_conj_comm (H : Subgroup (AutM ι)) [H.Normal] (hC : ComOnC H)
    {α : AutM ι} (hα : α ∈ H) (ha : IA α) (T : AutM ι) (hT : IA T)
    (v : Vec ι) (hv : bd v = 0) :
    P α (P T (P α (P T⁻¹ v))) = P T (P α (P T⁻¹ (P α v))) := by
  obtain ⟨u, rfl⟩ := D_surj_cycle v hv
  have he := DFunLike.congr_fun
    (hC hα ((show H.Normal from inferInstance).conj_mem α hα T)).eq u
  have hh := congrArg (fun w : C ι => D w.val) he
  simpa only [map_mul res, ← map_inv res T, MulAut.mul_apply, res_val, P_D _ ha, P_D _ hT,
    P_D _ (ia_inv hT)] using hh

omit [Fintype ι] [DecidableEq ι] in
lemma rank_one_test (Q : Vec ι →ₗ[RingA ι] Vec ι)
    (u : Vec ι) (l j : ι) (hz : u l = 0) (hj : u j ≠ 0)
    (h₁ : Q ((Q (u - u l • u)) + (Q (u - u l • u)) l • u) =
      (Q (Q u - Q u l • u)) + (Q (Q u - Q u l • u)) l • u)
    (h₂ : Q ((Q (u + u l • u)) - (Q (u + u l • u)) l • u) =
      (Q (Q u + Q u l • u)) - (Q (Q u + Q u l • u)) l • u) :
    Q u l = 0 := by
  have ha := congrFun h₁ j
  have hb := congrFun h₂ j
  simp only [hz, zero_smul, sub_zero, add_zero, map_add, map_sub, map_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha hb
  have hh : 2 * (Q u l * Q u l) * u j = 0 := by linear_combination ha + hb
  have h2 : (2 : RingA ι) ≠ 0 := by
    intro h
    have hh := congrArg (aug (ι := ι)) h
    exact (by decide : (2 : ℤ) ≠ 0) (by simpa only [map_ofNat, map_zero] using hh)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hj)).resolve_left h2
    |> eq_zero_of_mul_self_eq_zero

lemma P_k_other (H : Subgroup (AutM ι)) [H.Normal] (hC : ComOnC H)
    {α : AutM ι} (hα : α ∈ H) (ha : IA α) {i j l : ι}
    (h : i ≠ j) (hi : l ≠ i) (hj : l ≠ j) : P α (k i j) l = 0 := by
  obtain ⟨T, hT, hpos, hneg⟩ := elementary hi hj
  have hp := P_conj_comm H hC hα ha T hT (k i j) (bd_k i j)
  have hm := P_conj_comm H hC hα ha T⁻¹ (ia_inv hT) (k i j) (bd_k i j)
  rw [inv_inv] at hm
  simp only [hpos, hneg] at hp hm
  exact rank_one_test _ _ l j (k_other hi hj) (by rw [k_right h]; exact d_ne i) hp hm

lemma supported_two_scalar {i j : ι} (h : i ≠ j) (v : Vec ι) (hv : bd v = 0)
    (hs : ∀ l : ι, l ≠ i → l ≠ j → v l = 0) :
    ∃ r : RingA ι, v = r • k i j := by
  have he : v = v i • e i + v j • e j := by
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, e_apply, smul_eq_mul]
    rcases eq_or_ne l i with rfl | hi
    · simp [h]
    rcases eq_or_ne l j with rfl | hj
    · simp [h.symm]
    simp [hi, hj, hs _ hi hj]
  have hb := congrArg bd he
  rw [hv, map_add, map_smul, map_smul, bd_e, bd_e] at hb
  change 0 = v i * d i + v j * d j at hb
  have ht : d i ∣ d j * v j := ⟨-v i, by linear_combination -hb⟩
  obtain ⟨r, hr⟩ := d_cancel_dvd h _ ht
  have hl : v i = r * (-d j) := by
    apply mul_right_cancel₀ (d_ne i)
    linear_combination -hb - d j * hr
  refine ⟨r, ?_⟩
  funext l
  rcases eq_or_ne l i with rfl | hi
  · simpa only [Pi.smul_apply, k_left h, smul_eq_mul] using hl
  rcases eq_or_ne l j with rfl | hj
  · simpa only [Pi.smul_apply, k_right h, smul_eq_mul, mul_comm] using hr
  simp [Pi.smul_apply, k_other hi hj, hs _ hi hj]

omit [Fintype ι] in
lemma k_three (i j l : ι) : d i • k j l - d j • k i l + d l • k i j = 0 := by
  funext m
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, k_apply, Pi.zero_apply]
  ring

lemma sum_k (i : ι) (v : Vec ι) (hv : bd v = 0) :
    (∑ j, v j • k i j) = d i • v := by
  calc
    (∑ j, v j • k i j) =
        d i • (∑ j, v j • e j) - (bd v) • e i := by
      simp only [k, smul_sub, smul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
      change (∑ j, (v j * d i) • e j) - (∑ j, (v j * d j) • e i) =
        (∑ j, (d i * v j) • e j) - (∑ j, v j * d j) • e i
      simp only [Finset.sum_smul, mul_comm _ (d i)]
    _ = _ := by simp [sum_basis, hv]

lemma P_scalar_cycle [Nontrivial ι] (H : Subgroup (AutM ι)) [H.Normal] (hC : ComOnC H)
    {α : AutM ι} (hα : α ∈ H) (ha : IA α) :
    ∃ r : RingA ι, ∀ v : Vec ι, bd v = 0 → P α v = r • v := by
  have hex (i j : ι) : ∃ r : RingA ι, P α (k i j) = r • k i j := by
    by_cases hij : i = j
    · subst j; exact ⟨0, by simp⟩
    apply supported_two_scalar hij _ (by rw [P_bd _ ha, bd_k])
    exact fun l hi hj => P_k_other H hC hα ha hij hi hj
  choose r hr using hex
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hrow (l : ι) : P α (k i l) = r i j • k i l := by
    rcases eq_or_ne l i with rfl | hli
    · simp
    rcases eq_or_ne l j with rfl | hlj
    · exact hr i _
    have ht := congrArg (P α) (k_three i j l)
    simp only [map_add, map_sub, map_smul, map_zero, hr] at ht
    have hh := congrFun ht l
    have hh' := congrFun ht j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      k_right hlj.symm, k_right hli.symm, k_other hli hlj, mul_zero, add_zero] at hh
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      k_right hij, k_left hlj.symm, k_other hij.symm hlj.symm, mul_zero, sub_zero] at hh'
    have h₁ : r j l = r i l := by
      apply mul_right_cancel₀ (mul_ne_zero (d_ne i) (d_ne j))
      linear_combination hh
    have h₂ : r j l = r i j := by
      apply mul_right_cancel₀ (mul_ne_zero (d_ne i) (d_ne l))
      linear_combination -hh'
    rw [hr, ← h₁, h₂]
  refine ⟨r i j, fun v hv => ?_⟩
  apply scalar_vec_cancel (d_ne i)
  calc
    d i • P α v = P α (d i • v) := (map_smul ..).symm
    _ = r i j • (d i • v) := by
      rw [← sum_k _ _ hv, map_sum, Finset.smul_sum]
      simp only [map_smul, hrow, smul_smul, mul_comm _ (r i j)]
    _ = d i • (r i j • v) := by rw [smul_smul, smul_smul, mul_comm]

lemma P_scalar_aug [Nontrivial ι] {α : AutM ι} (ha : IA α) {r : RingA ι}
    (hr : ∀ v : Vec ι, bd v = 0 → P α v = r • v) : aug r = 1 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have h₁ := congrFun (hr (k i j) (bd_k i j)) j
  have h₂ : d i * P α (e j) j - d j * P α (e i) j = r * d i := by
    change P α (k i j) j = r * k i j j at h₁
    rw [k_right hij] at h₁
    simpa only [k, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h₁
  have h₃ := congrArg (ev j) h₂
  rw [map_sub, map_mul, map_mul, map_mul, ev_d_ne hij, ev_d_self, zero_mul, sub_zero,
    mul_comm (ev j r)] at h₃
  have h₄ := congrArg aug (mul_left_cancel₀ (d_ne i) h₃)
  rw [aug_ev, aug_ev, P, columns_e, aug_D, ha, π_x] at h₄
  have hh : (X j).toAdd j = 1 := by simp [X]
  exact h₄.symm.trans hh

lemma IA_normal_inner [Nontrivial ι] (H : Subgroup (AutM ι)) [H.Normal] (hC : ComOnC H)
    {α : AutM ι} (hα : α ∈ H) (ha : IA α) :
    α ∈ (MulAut.conj : Met ι →* AutM ι).range := by
  obtain ⟨r, hr⟩ := P_scalar_cycle H hC hα ha
  obtain ⟨s, hs⟩ := P_scalar_cycle H hC (H.inv_mem hα) (ia_inv ha)
  obtain ⟨u, hu⟩ := nonzero_C (ι := ι)
  have h₁ : P α (P α⁻¹ (D u.val)) = D u.val := by
    simp only [P_D _ (ia_inv ha), P_D _ ha, MulAut.inv_apply, MulEquiv.apply_symm_apply]
  rw [hs _ (bd_C u), map_smul, hr _ (bd_C u), smul_smul] at h₁
  have h₂ : r * s = 1 := (mul_comm r s).trans (scalar_cancel hu (h₁.trans (one_smul _ _).symm))
  obtain ⟨a, rfl⟩ := aug_unit_monomial h₂ (P_scalar_aug ha hr)
  apply scalar_inner (a := a)
  intro v
  rw [← P_D _ ha, hr _ (bd_C v)]

lemma ab_hom_ext {G : Type*} [CommGroup G] (f g : Ab ι →* G)
    (h : ∀ i, f (X i) = g (X i)) : f = g := by
  apply MonoidHom.ext
  intro a
  calc
    f a = f (∏ i, X i ^ a.toAdd i) := congrArg f (ab_prod a).symm
    _ = g (∏ i, X i ^ a.toAdd i) := by
      rw [map_prod, map_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [map_zpow, map_zpow, h i]
    _ = g a := congrArg g (ab_prod a)

def flip (i : ι) : AutM ι :=
  let f := fun j : ι => if j = i then (x j)⁻¹ else x j
  have h (j : ι) : metLift f (f j) = x j := by
    by_cases hj : j = i <;> simp [f, hj]
  metAut f f h h

def flipAb (i : ι) : Ab ι →* Ab ι where
  toFun a := Multiplicative.ofAdd (fun j => if j = i then -a.toAdd j else a.toAdd j)
  map_one' := by
    funext j
    change (if j = i then -(0 : ℤ) else 0) = 0
    simp
  map_mul' a b := by
    funext j
    change (if j = i then -(a.toAdd j + b.toAdd j) else a.toAdd j + b.toAdd j) =
      (if j = i then -a.toAdd j else a.toAdd j) + (if j = i then -b.toAdd j else b.toAdd j)
    split <;> simp_all [add_comm]

omit [Fintype ι] in
lemma flipAb_X (i j : ι) : flipAb i (X j) = if j = i then (X j)⁻¹ else X j := by
  apply ab_ext
  intro l
  by_cases hji : j = i
  · subst j
    rw [if_pos rfl]
    change (if l = i then -(X i).toAdd l else (X i).toAdd l) = -(X i).toAdd l
    by_cases hl : l = i <;> simp [hl, X, Pi.single_eq_of_ne]
  · rw [if_neg hji]
    change (if l = i then -(X j).toAdd l else (X j).toAdd l) = (X j).toAdd l
    by_cases hl : l = i
    · subst l; simp [X, Pi.single_eq_of_ne (Ne.symm hji)]
    · simp [hl]

lemma ab_flip (i : ι) : (abAut (flip i)).toMonoidHom = flipAb i := by
  apply ab_hom_ext
  intro j
  change abAut (flip i) (X j) = flipAb i (X j)
  rw [← π_x j, abAut_π, π_x j, flipAb_X]
  by_cases h : j = i <;> simp [flip, h]

lemma flip_difference (i : ι) (a : Ab ι) :
    a * (abAut (flip i) a)⁻¹ = X i ^ (2 * a.toAdd i) := by
  rw [show abAut (flip i) a = flipAb i a from DFunLike.congr_fun (ab_flip i) a]
  apply ab_ext
  intro j
  rw [map_zpow, coord_X]
  change a.toAdd j + -(if j = i then -a.toAdd j else a.toAdd j) =
    (2 * a.toAdd i) • (if j = i then 1 else 0)
  by_cases h : j = i
  · subst j; simp [two_mul]
  · simp [h]

def perm (σ : Equiv.Perm ι) : AutM ι :=
  metAut (fun i => x (σ i)) (fun i => x (σ.symm i)) (by simp) (by simp)

lemma ab_perm_X (σ : Equiv.Perm ι) (i : ι) : abAut (perm σ) (X i) = X (σ i) := by
  rw [← π_x, abAut_π]
  simp [perm]

def chiRaw : Met ι →* MulAut (C ι) := res.comp MulAut.conj

omit [Fintype ι] [DecidableEq ι] in
lemma chiRaw_C {u : Met ι} (hu : u ∈ C ι) : chiRaw u = 1 := by
  ext1 v
  apply Subtype.ext
  change u * v.val * u⁻¹ = v.val
  let a : C ι := ⟨u, hu⟩
  have h : Commute u v.val := show u * v.val = v.val * u from
    congrArg Subtype.val (mul_comm a v)
  rw [h.eq, mul_inv_cancel_right]

def chiLift : Abelianization (Met ι) →* MulAut (C ι) :=
  QuotientGroup.lift (C ι) chiRaw (fun _ h => MonoidHom.mem_ker.mpr (chiRaw_C h))

/-- The faithful action by monomials, induced by conjugation in the metabelian group. -/
def chi : Ab ι →* MulAut (C ι) := chiLift.comp abEquiv.symm.toMonoidHom

@[simp] lemma chi_π (u : Met ι) : chi (π u) = res (MulAut.conj u) := by
  have h : abEquiv.symm (π u) = Abelianization.of u :=
    abEquiv.symm_apply_eq.mpr rfl
  change chiLift (abEquiv.symm (π u)) = _
  rw [h]
  rfl

lemma chi_D (a : Ab ι) (u : C ι) : D (chi a u).val = t a • D u.val := by
  obtain ⟨g, rfl⟩ := π_surj a
  rw [chi_π, res_val, MulAut.conj_apply, D_conj_C g u.val u.property]

lemma chi_inj [Nontrivial ι] : Function.Injective (chi : Ab ι → MulAut (C ι)) := by
  intro a b hab
  obtain ⟨u, hu⟩ := nonzero_C (ι := ι)
  apply t_inj
  apply scalar_cancel hu
  rw [← chi_D a, ← chi_D b, hab]

lemma chi_natural (α : AutM ι) (a : Ab ι) :
    chi (abAut α a) = res α * chi a * (res α)⁻¹ := by
  obtain ⟨g, rfl⟩ := π_surj a
  rw [abAut_π, chi_π, chi_π, ← map_inv res, ← map_mul res, ← map_mul res, conj_natural]

/-- A normal subgroup of the automorphism group that acts abelianly on the
commutator subgroup acts trivially on the abelianization. -/
lemma normal_IA [Nontrivial ι] (H : Subgroup (AutM ι)) [H.Normal] (hC : ComOnC H)
    {α : AutM ι} (hα : α ∈ H) : IA α := by
  let W := (H.map res).comap chi
  have hw (β : AutM ι) (a : Ab ι) (ha : a ∈ W) : abAut β a ∈ W := by
    obtain ⟨γ, hγ, hγa⟩ := ha
    exact ⟨β * γ * β⁻¹, (show H.Normal from inferInstance).conj_mem γ hγ β, by
      rw [map_mul, map_mul, map_inv, hγa, chi_natural]⟩
  have hfix (a : Ab ι) (ha : a ∈ W) : abAut α a = a := by
    obtain ⟨γ, hγ, hγa⟩ := ha
    apply chi_inj
    rw [chi_natural, ← hγa, (hC hα hγ).eq, mul_inv_cancel_right]
  by_cases hW : W = ⊥
  · intro g
    have hd : abAut α (π g) * (π g)⁻¹ ∈ W := by
      let β := MulAut.conj g
      refine ⟨α * β * α⁻¹ * β⁻¹, ?_, ?_⟩
      · change α * β * α⁻¹ * β⁻¹ ∈ H
        simpa only [mul_assoc] using
          H.mul_mem hα ((show H.Normal from inferInstance).conj_mem _ (H.inv_mem hα) β)
      · change res (α * β * α⁻¹ * β⁻¹) = chi (abAut α (π g) * (π g)⁻¹)
        rw [map_mul chi, map_inv chi, chi_natural, chi_π]
        simp only [β, map_mul, map_inv]
    rw [hW, Subgroup.mem_bot, mul_inv_eq_one, abAut_π] at hd
    exact hd
  · have ha : ∃ a ∈ W, a ≠ 1 := by
      by_contra! h
      apply hW
      apply le_bot_iff.mp
      exact fun a ha => Subgroup.mem_bot.mpr (h a ha)
    obtain ⟨a, ha, ha1⟩ := ha
    have hi : ∃ i : ι, a.toAdd i ≠ 0 := by
      by_contra! h
      exact ha1 (funext h)
    obtain ⟨i, hi⟩ := hi
    let m : ℤ := 2 * a.toAdd i
    have hm : m ≠ 0 := mul_ne_zero (by decide) hi
    have hiW : X i ^ m ∈ W := by
      rw [← flip_difference]
      exact W.mul_mem ha (W.inv_mem (hw (flip i) a ha))
    have hX (j : ι) : abAut α (X j) = X j := by
      have hjW := hw (perm (Equiv.swap i j)) _ hiW
      rw [map_zpow, ab_perm_X, Equiv.swap_apply_left] at hjW
      have hh := hfix _ hjW
      rw [map_zpow] at hh
      exact zpow_left_injective hm hh
    intro g
    have he := ab_hom_ext (abAut α).toMonoidHom (MonoidHom.id _) hX
    simpa only [abAut_π, MulEquiv.coe_toMonoidHom, MonoidHom.id_apply] using
      DFunLike.congr_fun he (π g)

theorem normal_comm_le_inner [Nontrivial ι] (H : Subgroup (AutM ι)) [H.Normal]
    (hC : ComOnC H) : H ≤ (MulAut.conj : Met ι →* AutM ι).range := by
  intro α hα
  exact IA_normal_inner H hC hα (normal_IA H hC hα)

abbrev Inn (ι : Type*) := (MulAut.conj : Met ι →* AutM ι).range

def innC_hom : C ι →* AutM ι := MulAut.conj.comp (C ι).subtype
abbrev InnC (ι : Type*) := (innC_hom : C ι →* AutM ι).range

instance : (Inn ι).Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ α
    exact ⟨α x, (conj_natural α x).symm⟩

instance : (InnC ι).Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ α
    exact ⟨⟨α x.val, in_C_aut α x.property⟩, (conj_natural α x.val).symm⟩

omit [Fintype ι] [DecidableEq ι] in
lemma innC_commutes {α β : AutM ι} (hα : α ∈ InnC ι) (hβ : β ∈ InnC ι) :
    Commute α β := by
  obtain ⟨u, rfl⟩ := hα
  obtain ⟨v, rfl⟩ := hβ
  exact (Commute.all u v).map innC_hom

omit [Fintype ι] [DecidableEq ι] in
lemma innC_ker : InnC ι ≤ (res : AutM ι →* MulAut (C ι)).ker := by
  rintro _ ⟨x, rfl⟩
  exact MonoidHom.mem_ker.mpr (chiRaw_C x.property)

lemma normal_abelian_le_innC [Nontrivial ι] (H : Subgroup (AutM ι)) [H.Normal]
    (hC : ∀ ⦃α β : AutM ι⦄, α ∈ H → β ∈ H → Commute α β) : H ≤ InnC ι := by
  have hCH : ComOnC H := by
    intro α β hα hβ
    exact (hC hα hβ).map res
  have hI : H ≤ Inn ι := normal_comm_le_inner H hCH
  intro α hα
  obtain ⟨g, rfl⟩ := hI hα
  obtain ⟨u, hu⟩ := nonzero_C (ι := ι)
  let v := ⁅g, u.val⁆
  have hv : v ∈ C ι := Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hvH : MulAut.conj v ∈ H := by
    let a := MulAut.conj g
    let b := MulAut.conj u.val
    change MulAut.conj ⁅g, u.val⁆ ∈ H
    rw [map_commutatorElement]
    change a * b * a⁻¹ * b⁻¹ ∈ H
    simpa only [mul_assoc] using
      H.mul_mem hα ((show H.Normal from inferInstance).conj_mem _ (H.inv_mem hα) b)
  have h := (hC hα hvH).eq
  have hconj : MulAut.conj ((MulAut.conj g) v) = MulAut.conj v := by
    rw [← conj_natural, h, mul_inv_cancel_right]
  have hvFix := conj_injective_of_center (met_center (ι := ι)) hconj
  change g * v * g⁻¹ = v at hvFix
  have hd := D_conj_C g v hv
  rw [hvFix] at hd
  have hvD : D v = (t (π g) - 1) • D u.val := by
    change D ⁅g, u.val⁆ = _
    rw [D_comm, π_C u.property, map_one, sub_self, zero_smul, sub_zero]
  have hh : ((t (π g) - 1) * (t (π g) - 1)) • D u.val = 0 := by
    rw [← smul_smul, ← hvD, sub_smul, one_smul, ← hd, sub_self]
  have ht := scalar_cancel hu (hh.trans (zero_smul _ _).symm)
  have hπ : π g = 1 := t_inj
    ((sub_eq_zero.mp (eq_zero_of_mul_self_eq_zero ht)).trans (map_one t).symm)
  have hg : g ∈ C ι := (π_ker (ι := ι)) ▸ (MonoidHom.mem_ker.mpr hπ : g ∈ π.ker)
  exact ⟨⟨g, hg⟩, rfl⟩

theorem innC_characteristic [Nontrivial ι] : (InnC ι).Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr fun Φ => by
    let H := (InnC ι).map Φ.toMonoidHom
    let : H.Normal := (show (InnC ι).Normal from inferInstance).map _ Φ.surjective
    apply normal_abelian_le_innC H
    rintro _ _ ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩
    exact (innC_commutes hα hβ).map Φ

/-- The normal abelian action criterion makes the inner automorphisms characteristic. -/
theorem inn_characteristic [Nontrivial ι] : (Inn ι).Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr fun Φ => by
    let H := (Inn ι).map Φ.toMonoidHom
    let : H.Normal := (show (Inn ι).Normal from inferInstance).map _ Φ.surjective
    apply normal_comm_le_inner H
    rintro _ _ ⟨_, ⟨u, rfl⟩, rfl⟩ ⟨_, ⟨v, rfl⟩, rfl⟩
    have hc : ⁅u, v⁆ ∈ C ι := Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hc' : MulAut.conj ⁅u, v⁆ ∈ InnC ι := ⟨⟨_, hc⟩, rfl⟩
    have hφ : Φ (MulAut.conj ⁅u, v⁆) ∈ InnC ι :=
      Subgroup.characteristic_iff_le_comap.mp (innC_characteristic (ι := ι)) Φ hc'
    have hres := MonoidHom.mem_ker.mp (innC_ker hφ)
    rw [map_commutatorElement, map_commutatorElement, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm] at hres
    exact hres

end

end MetabelianCompleteness

theorem OMA.solution : type_of% @OMA.S_mo_402360.main := by
  intro n hn
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact MetabelianCompleteness.complete_of_characteristic_inners
    (MetabelianCompleteness.met_center (ι := Fin n))
    (MetabelianCompleteness.inn_characteristic (ι := Fin n))
