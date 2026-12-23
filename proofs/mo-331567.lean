import OMAStatements.S_mo_331567

open OMA.S_mo_331567

namespace OMA.P_mo_331567

noncomputable section

/-- The affine group of `LPoly`, as pairs `(a, u)` standing for `x ↦ u x + a`. -/
structure Aff where
  a : LPoly
  u : LPolyˣ

lemma Aff.ext' {x y : Aff} (ha : x.a = y.a) (hu : x.u = y.u) : x = y := by
  cases x
  cases y
  simp only at ha hu
  subst ha hu
  rfl

instance : Mul Aff := ⟨fun x y => ⟨x.a + (x.u : LPoly) * y.a, x.u * y.u⟩⟩
instance : One Aff := ⟨⟨0, 1⟩⟩
instance : Inv Aff := ⟨fun x => ⟨-(((x.u⁻¹ : LPolyˣ) : LPoly) * x.a), x.u⁻¹⟩⟩

lemma mul_a (x y : Aff) : (x * y).a = x.a + (x.u : LPoly) * y.a := rfl
lemma mul_u (x y : Aff) : (x * y).u = x.u * y.u := rfl
lemma one_a : (1 : Aff).a = 0 := rfl
lemma one_u : (1 : Aff).u = 1 := rfl
lemma inv_a (x : Aff) : x⁻¹.a = -(((x.u⁻¹ : LPolyˣ) : LPoly) * x.a) := rfl
lemma inv_u (x : Aff) : x⁻¹.u = x.u⁻¹ := rfl

instance : Group Aff where
  mul_assoc x y z := Aff.ext' (by simp only [mul_a, mul_u, Units.val_mul]; ring)
    (by simp only [mul_u, mul_assoc])
  one_mul x := Aff.ext' (by simp only [mul_a, one_a, one_u, Units.val_one, one_mul, zero_add])
    (by simp only [mul_u, one_u, one_mul])
  mul_one x := Aff.ext' (by simp only [mul_a, one_a, mul_zero, add_zero])
    (by simp only [mul_u, one_u, mul_one])
  inv_mul_cancel x := Aff.ext' (by simp only [mul_a, inv_a, inv_u, one_a]; ring)
    (by simp only [mul_u, inv_u, one_u, inv_mul_cancel])

/-- The matrix of an affine map. -/
def toGLfun (x : Aff) : Matrix.GeneralLinearGroup (Fin 2) LPoly where
  val := !![(x.u : LPoly), x.a; 0, 1]
  inv := !![((x.u⁻¹ : LPolyˣ) : LPoly), -(((x.u⁻¹ : LPolyˣ) : LPoly) * x.a); 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma toGLfun_val (x : Aff) :
    (toGLfun x : Matrix (Fin 2) (Fin 2) LPoly) = !![(x.u : LPoly), x.a; 0, 1] := rfl

/-- Affine maps as invertible matrices. -/
def toGL : Aff →* Matrix.GeneralLinearGroup (Fin 2) LPoly where
  toFun := toGLfun
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toGLfun_val, one_a, one_u]
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toGLfun_val, mul_a, mul_u, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma toGL_val (x : Aff) :
    (toGL x : Matrix (Fin 2) (Fin 2) LPoly) = !![(x.u : LPoly), x.a; 0, 1] := rfl

lemma toGL_injective : Function.Injective toGL := by
  intro x y h
  have h00 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) LPoly =>
    (M : Matrix (Fin 2) (Fin 2) LPoly) 0 0) h
  have h01 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) LPoly =>
    (M : Matrix (Fin 2) (Fin 2) LPoly) 0 1) h
  simp only [toGL_val] at h00 h01
  simp at h00 h01
  exact Aff.ext' h01 (Units.ext h00)

/-- An affine matrix comes from an affine map. -/
def ofGL (M : Matrix.GeneralLinearGroup (Fin 2) LPoly) : Aff :=
  ⟨(M : Matrix (Fin 2) (Fin 2) LPoly) 0 1, Matrix.GeneralLinearGroup.det M⟩

lemma toGL_ofGL (M : Matrix.GeneralLinearGroup (Fin 2) LPoly) (hM : IsAffine M) :
    toGL (ofGL M) = M := by
  obtain ⟨h10, h11⟩ := hM
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toGL_val, ofGL, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h10, h11]

lemma lift_natural {G H : Type*} [Group G] [Group H] {n : ℕ} (φ : G →* H) (g : Fin n → G)
    (w : FreeGroup (Fin n)) : φ (FreeGroup.lift g w) = FreeGroup.lift (φ ∘ g) w := by
  have : φ.comp (FreeGroup.lift g) = FreeGroup.lift (φ ∘ g) :=
    FreeGroup.ext_hom _ _ fun x => by simp
  exact DFunLike.congr_fun this w

lemma isAffine_toGL (x : Aff) : IsAffine (toGL x) := by
  refine ⟨?_, ?_⟩ <;> simp [toGL_val]

/-! ### Monomials and the specializations `t_j ↦ 1` -/

/-- The monomial `t_m`, as a unit. -/
def T (m : ℕ) : LPolyˣ where
  val := AddMonoidAlgebra.single (Finsupp.single m 1) 1
  inv := AddMonoidAlgebra.single (Finsupp.single m (-1)) 1
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add]
    simp [AddMonoidAlgebra.one_def]
  inv_val := by
    rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add]
    simp [AddMonoidAlgebra.one_def]

lemma T_val (m : ℕ) : (T m : LPoly) = AddMonoidAlgebra.single (Finsupp.single m 1) 1 := rfl

lemma T_inv_val (m : ℕ) :
    (((T m)⁻¹ : LPolyˣ) : LPoly) = AddMonoidAlgebra.single (Finsupp.single m (-1)) 1 := rfl

/-- Erasing the `j`-th exponent. -/
def eraseHom (j : ℕ) : (ℕ →₀ ℤ) →+ (ℕ →₀ ℤ) where
  toFun := Finsupp.erase j
  map_zero' := Finsupp.erase_zero j
  map_add' := Finsupp.erase_add j

/-- The specialization `t_j ↦ 1`. -/
def psi (j : ℕ) : LPoly →+* LPoly := AddMonoidAlgebra.mapDomainRingHom ℤ (eraseHom j)

lemma psi_T_self (j : ℕ) : Units.map (psi j).toMonoidHom (T j) = 1 := by
  ext
  simp [psi, T_val, eraseHom, AddMonoidAlgebra.one_def]

/-- The specialization `t_j ↦ 1` on the affine group. -/
def Psi (j : ℕ) : Aff →* Aff where
  toFun x := ⟨psi j x.a, Units.map (psi j).toMonoidHom x.u⟩
  map_one' := Aff.ext' (by simp [one_a]) (by simp [one_u])
  map_mul' x y := Aff.ext' (by simp [mul_a]) (by simp [mul_u])

/-- Generic affine maps: `x_m ↦ (δ_{mk}, t_m)`. -/
def gen {n : ℕ} (k : Fin n) : Fin n → Aff := fun m => ⟨if m = k then 1 else 0, T m.val⟩

/-- The Fox-derivative polynomial of `W` with respect to `x_k`. -/
def Pk {n : ℕ} (W : FreeGroup (Fin n)) (k : Fin n) : LPoly := (FreeGroup.lift (gen k) W).a

lemma claimA {n : ℕ} (W : FreeGroup (Fin n))
    (hB : ∀ h : Fin n → Aff, (∃ i, h i = 1) → FreeGroup.lift h W = 1)
    (j k : Fin n) (hjk : j ≠ k) : psi j.val (Pk W k) = 0 := by
  have h1 : Psi j.val (FreeGroup.lift (gen k) W) = FreeGroup.lift (Psi j.val ∘ gen k) W :=
    lift_natural _ _ _
  have h2 : FreeGroup.lift (Psi j.val ∘ gen k) W = 1 := by
    apply hB
    refine ⟨j, Aff.ext' ?_ ?_⟩
    · simp [Psi, gen, hjk, one_a]
    · exact psi_T_self j.val
  have h3 := congrArg Aff.a (h1.trans h2)
  exact h3

/-! ### The unit part of a Brunnian word is trivial -/

/-- The linear part. -/
def uHom : Aff →* LPolyˣ where
  toFun x := x.u
  map_one' := rfl
  map_mul' _ _ := rfl

lemma exists_ne {n : ℕ} (hn : 2 ≤ n) (m : Fin n) : ∃ j : Fin n, j ≠ m := by
  by_cases h0 : m.val = 0
  · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
    have := congrArg Fin.val h
    simp only at this
    omega
  · refine ⟨⟨0, by omega⟩, fun h => h0 ?_⟩
    rw [← h]

lemma claimU {n : ℕ} (hn : 2 ≤ n) (W : FreeGroup (Fin n))
    (hB : ∀ h : Fin n → Aff, (∃ i, h i = 1) → FreeGroup.lift h W = 1) (g : Fin n → Aff) :
    (FreeGroup.lift g W).u = 1 := by
  let gm : Fin n → Fin n → Aff := fun m j => if j = m then g j else 1
  have hprod : uHom.comp (FreeGroup.lift g) = ∏ m, uHom.comp (FreeGroup.lift (gm m)) := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.finsetProd_apply]
    simp only [MonoidHom.coe_comp, Function.comp_apply, FreeGroup.lift_apply_of, gm]
    rw [Finset.prod_eq_single x]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
      rfl
    · simp
  have hW := DFunLike.congr_fun hprod W
  rw [MonoidHom.finsetProd_apply] at hW
  have hall : ∀ m, (uHom.comp (FreeGroup.lift (gm m))) W = 1 := by
    intro m
    obtain ⟨j, hj⟩ := exists_ne hn m
    have := hB (gm m) ⟨j, by simp [gm, hj]⟩
    simp only [MonoidHom.coe_comp, Function.comp_apply, this]
    rfl
  rw [Finset.prod_eq_one (fun m _ => hall m)] at hW
  exact hW

/-! ### Universality of the generic substitution -/

/-- The monoid hom sending the exponent vector `e` to `∏ ρ m ^ e m`. -/
def chi (ρ : ℕ → LPolyˣ) : Multiplicative (ℕ →₀ ℤ) →* LPolyˣ where
  toFun e := (Multiplicative.toAdd e).prod fun m z => ρ m ^ z
  map_one' := by simp
  map_mul' e f := by
    simp only [toAdd_mul]
    exact Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

/-- The ring hom `t_m ↦ ρ m`. -/
def sigma (ρ : ℕ → LPolyˣ) : LPoly →+* LPoly :=
  (AddMonoidAlgebra.lift ℤ LPoly (ℕ →₀ ℤ) ((Units.coeHom LPoly).comp (chi ρ))).toRingHom

lemma sigma_T (ρ : ℕ → LPolyˣ) (m : ℕ) : Units.map (sigma ρ).toMonoidHom (T m) = ρ m := by
  apply Units.ext
  rw [Units.coe_map]
  change AddMonoidAlgebra.lift ℤ LPoly (ℕ →₀ ℤ) ((Units.coeHom LPoly).comp (chi ρ)) (T m : LPoly)
    = ρ m
  rw [T_val, AddMonoidAlgebra.lift_single, one_smul]
  change ((chi ρ (Multiplicative.ofAdd (Finsupp.single m 1)) : LPolyˣ) : LPoly) = ρ m
  congr 1
  change (Finsupp.single m (1 : ℤ)).prod (fun m z => ρ m ^ z) = ρ m
  rw [Finsupp.prod_single_index (zpow_zero _), zpow_one]

/-- The units used by a substitution. -/
def rho {n : ℕ} (g : Fin n → Aff) (m : ℕ) : LPolyˣ := if h : m < n then (g ⟨m, h⟩).u else 1

lemma uIdentity {n : ℕ} (g : Fin n → Aff) (k : Fin n) (x : FreeGroup (Fin n)) :
    Units.map (sigma (rho g)).toMonoidHom (FreeGroup.lift (gen k) x).u = (FreeGroup.lift g x).u := by
  have : (Units.map (sigma (rho g)).toMonoidHom).comp (uHom.comp (FreeGroup.lift (gen k))) =
      uHom.comp (FreeGroup.lift g) := by
    apply FreeGroup.ext_hom
    intro m
    simp only [MonoidHom.coe_comp, Function.comp_apply, FreeGroup.lift_apply_of]
    change Units.map (sigma (rho g)).toMonoidHom (T m.val) = (g m).u
    rw [sigma_T]
    simp [rho]
  exact DFunLike.congr_fun this x

lemma sigma_unit {n : ℕ} (g : Fin n → Aff) (k : Fin n) (x : FreeGroup (Fin n)) :
    sigma (rho g) ((FreeGroup.lift (gen k) x).u : LPoly) = ((FreeGroup.lift g x).u : LPoly) := by
  have := congrArg (fun v : LPolyˣ => (v : LPoly)) (uIdentity g k x)
  simpa using this

lemma sigma_T_inv {n : ℕ} (g : Fin n → Aff) (m : Fin n) :
    sigma (rho g) (((T m.val)⁻¹ : LPolyˣ) : LPoly) = (((g m).u⁻¹ : LPolyˣ) : LPoly) := by
  have h := sigma_T (rho g) m.val
  have h2 := congrArg (fun v : LPolyˣ => ((v⁻¹ : LPolyˣ) : LPoly)) h
  simp only [← map_inv] at h2
  simpa [rho] using h2

lemma aFormula {n : ℕ} (g : Fin n → Aff) (x : FreeGroup (Fin n)) :
    (FreeGroup.lift g x).a =
      ∑ k, (g k).a * sigma (rho g) ((FreeGroup.lift (gen k) x).a) := by
  induction x using FreeGroup.induction_on with
  | C1 => simp [one_a]
  | of m =>
    simp only [FreeGroup.lift_apply_of, gen]
    simp [apply_ite]
  | inv_of m _ =>
    simp only [map_inv, FreeGroup.lift_apply_of, inv_a, gen]
    simp only [apply_ite, map_neg, map_zero, mul_one, mul_zero, neg_zero, sigma_T_inv]
    rw [Finset.sum_eq_single m]
    · simp [mul_comm]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  | mul x y hx hy =>
    simp only [map_mul, mul_a, hx, hy, map_add, sigma_unit g, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-! ### Counting monomials -/

lemma card_single_le (e : ℕ →₀ ℤ) (r : ℤ) :
    (AddMonoidAlgebra.single e r : LPoly).coeff.support.card ≤ 1 := by
  rw [AddMonoidAlgebra.coeff_single]
  exact (Finset.card_le_card (Finsupp.support_single_subset)).trans (by simp)

lemma card_single_mul (e : ℕ →₀ ℤ) (p : LPoly) :
    (AddMonoidAlgebra.single e 1 * p).coeff.support.card ≤ p.coeff.support.card := by
  have hsub : (AddMonoidAlgebra.single e 1 * p).coeff.support ⊆
      p.coeff.support.image (fun d => e + d) := by
    intro d hd
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at hd
    rw [Finset.mem_image]
    exact ⟨-e + d, Finsupp.mem_support_iff.mpr hd, by abel⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma card_add_le (p q : LPoly) :
    (p + q).coeff.support.card ≤ p.coeff.support.card + q.coeff.support.card := by
  rw [AddMonoidAlgebra.coeff_add]
  exact (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

lemma card_le_length {n : ℕ} (k : Fin n) (L : List (Fin n × Bool)) :
    (FreeGroup.lift (gen k) (FreeGroup.mk L)).a.coeff.support.card ≤ L.length := by
  induction L with
  | nil =>
    have : FreeGroup.mk ([] : List (Fin n × Bool)) = 1 := rfl
    simp [this, one_a]
  | cons x L ih =>
    have hmk : FreeGroup.mk (x :: L) = FreeGroup.mk [x] * FreeGroup.mk L := by
      rw [FreeGroup.mul_mk]
      rfl
    rw [hmk, map_mul, mul_a, List.length_cons]
    obtain ⟨m, b⟩ := x
    have hx : FreeGroup.lift (gen k) (FreeGroup.mk [(m, b)]) =
        cond b (gen k m) (gen k m)⁻¹ := by
      rw [FreeGroup.lift_mk]
      simp
    rw [hx]
    set X := (FreeGroup.lift (gen k) (FreeGroup.mk L)).a with hX
    refine (card_add_le _ _).trans ?_
    cases b with
    | true =>
      have h1 : (if m = k then (1 : LPoly) else 0).coeff.support.card ≤ 1 := by
        split_ifs
        · rw [AddMonoidAlgebra.one_def]
          exact card_single_le 0 1
        · simp
      have h3 := card_single_mul (Finsupp.single m.val 1) X
      simp only [cond_true, gen, T_val]
      omega
    | false =>
      have h1 : (-((AddMonoidAlgebra.single (Finsupp.single m.val (-1)) 1 : LPoly) *
          if m = k then (1 : LPoly) else 0)).coeff.support.card ≤ 1 := by
        split_ifs
        · rw [mul_one, AddMonoidAlgebra.coeff_neg, Finsupp.support_neg]
          exact card_single_le _ _
        · simp
      have h3 := card_single_mul (Finsupp.single m.val (-1)) X
      simp only [cond_false, inv_a, inv_u, gen, T_inv_val]
      omega

/-- The coefficient sums over the fibres of `t_j ↦ 1` vanish when the specialization vanishes. -/
lemma fiber_zero (j : ℕ) (P : LPoly) (h : psi j P = 0) (e' : ℕ →₀ ℤ) :
    ∑ e ∈ P.coeff.support.filter (fun e => Finsupp.erase j e = e'), P.coeff e = 0 := by
  have h2 : (psi j P).coeff e' = 0 := by rw [h]; rfl
  rw [← h2, Finset.sum_filter]
  simp only [psi, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.single_apply, eraseHom]
  rfl

/-- A nonzero Laurent polynomial killed by `t_j ↦ 1` for all `j ∈ S` has at least `2^|S|`
monomials. -/
lemma count (S : Finset ℕ) : ∀ F : (ℕ →₀ ℤ) →₀ ℤ, F ≠ 0 →
    (∀ j ∈ S, ∀ e', ∑ e ∈ F.support.filter (fun e => Finsupp.erase j e = e'), F e = 0) →
    2 ^ S.card ≤ F.support.card := by
  induction S using Finset.induction_on with
  | empty =>
    intro F hF _
    have := (Finsupp.support_nonempty_iff.mpr hF).card_pos
    simpa using this
  | insert j S hj ih =>
    intro F hF hS
    obtain ⟨e0, he0⟩ := Finsupp.support_nonempty_iff.mpr hF
    have hfib := hS j (Finset.mem_insert_self _ _) (Finsupp.erase j e0)
    obtain ⟨e1, he1, hne⟩ : ∃ e1 ∈ F.support.filter (fun e => Finsupp.erase j e = Finsupp.erase j e0),
        e1 ≠ e0 := by
      by_contra hcon
      push Not at hcon
      have he0F : e0 ∈ F.support.filter (fun e => Finsupp.erase j e = Finsupp.erase j e0) :=
        Finset.mem_filter.mpr ⟨he0, rfl⟩
      rw [Finset.sum_eq_single_of_mem e0 he0F (fun b hb hb0 => absurd (hcon b hb) hb0)] at hfib
      exact (Finsupp.mem_support_iff.mp he0) hfib
    obtain ⟨he1F, he1e⟩ := Finset.mem_filter.mp he1
    have hj01 : e1 j ≠ e0 j := by
      intro hjj
      apply hne
      ext i
      by_cases hij : i = j
      · subst hij
        exact hjj
      · have := congrArg (fun f : ℕ →₀ ℤ => f i) he1e
        simpa [Finsupp.erase_ne hij] using this
    -- the slices of `F` with fixed `j`-exponent
    have slice : ∀ c : ℤ, (∃ e ∈ F.support, e j = c) →
        2 ^ S.card ≤ (F.filter (fun e => e j = c)).support.card := by
      intro c ⟨e, he, hec⟩
      apply ih
      · intro h0
        have := congrArg (fun f : (ℕ →₀ ℤ) →₀ ℤ => f e) h0
        simp only [Finsupp.filter_apply, hec, if_true, Finsupp.coe_zero, Pi.zero_apply] at this
        exact (Finsupp.mem_support_iff.mp he) this
      · intro i hi e'
        have hij : j ≠ i := fun h => hj (h ▸ hi)
        have hS' := hS i (Finset.mem_insert_of_mem hi) e'
        rw [Finset.sum_filter] at hS' ⊢
        rw [Finsupp.support_filter, Finset.sum_filter]
        by_cases hc : e' j = c
        · refine Eq.trans ?_ hS'
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h2 : Finsupp.erase i e = e'
          · have hec : e j = c := by rw [← hc, ← h2, Finsupp.erase_ne hij]
            simp [h2, hec]
          · simp [h2]
        · refine Finset.sum_eq_zero fun e _ => ?_
          by_cases h2 : Finsupp.erase i e = e'
          · have hec : e j ≠ c := by
              rw [← h2, Finsupp.erase_ne hij] at hc
              exact hc
            simp [hec]
          · simp [h2]
    have h0 := slice (e0 j) ⟨e0, he0, rfl⟩
    have h1 := slice (e1 j) ⟨e1, he1F, rfl⟩
    have hdisj : Disjoint (F.filter (fun e => e j = e0 j)).support
        (F.filter (fun e => e j = e1 j)).support := by
      rw [Finsupp.support_filter, Finsupp.support_filter]
      exact Finset.disjoint_filter.mpr fun e _ h1 h2 => hj01 (h2.symm.trans h1)
    have hsub : (F.filter (fun e => e j = e0 j)).support ∪ (F.filter (fun e => e j = e1 j)).support
        ⊆ F.support := by
      rw [Finsupp.support_filter, Finsupp.support_filter]
      exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [Finset.card_insert_of_notMem hj, pow_succ]
    calc 2 ^ S.card * 2 = 2 ^ S.card + 2 ^ S.card := by ring
      _ ≤ (F.filter (fun e => e j = e0 j)).support.card +
          (F.filter (fun e => e j = e1 j)).support.card := add_le_add h0 h1
      _ = ((F.filter (fun e => e j = e0 j)).support ∪
          (F.filter (fun e => e j = e1 j)).support).card :=
        (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ F.support.card := Finset.card_le_card hsub

/-! ### Main argument in the affine group -/

theorem mainAff {n : ℕ} (hn : 2 ≤ n) (W : FreeGroup (Fin n))
    (hwit : ∃ g : Fin n → Aff, FreeGroup.lift g W ≠ 1)
    (hB : ∀ h : Fin n → Aff, (∃ i, h i = 1) → FreeGroup.lift h W = 1) :
    2 ^ (n - 1) ≤ W.toWord.length := by
  obtain ⟨k, hk⟩ : ∃ k, Pk W k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨g, hg⟩ := hwit
    apply hg
    apply Aff.ext'
    · rw [aFormula g W, one_a]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [show (FreeGroup.lift (gen k) W).a = 0 from hcon k, map_zero, mul_zero]
    · rw [claimU hn W hB g, one_u]
  set S : Finset ℕ := (Finset.univ.erase k).image Fin.val with hSdef
  have hS : S.card = n - 1 := by
    rw [hSdef, Finset.card_image_of_injective _ Fin.val_injective,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcond : ∀ j ∈ S, ∀ e', ∑ e ∈ (Pk W k).coeff.support.filter
      (fun e => Finsupp.erase j e = e'), (Pk W k).coeff e = 0 := by
    intro j hj e'
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
    exact fiber_zero _ _ (claimA W hB j' k (Finset.ne_of_mem_erase hj')) e'
  have h1 := count S (Pk W k).coeff (by simpa using hk) hcond
  have h2 := card_le_length k W.toWord
  rw [FreeGroup.mk_toWord] at h2
  rw [hS] at h1
  exact h1.trans h2

end

end OMA.P_mo_331567

open OMA.P_mo_331567 in
theorem OMA.solution : type_of% @OMA.S_mo_331567.main := by
  intro n hn W hW
  obtain ⟨⟨g, hgA, hg⟩, hB⟩ := hW
  apply mainAff hn W
  · refine ⟨fun i => ofGL (g i), ?_⟩
    intro h1
    apply hg
    have hgg : g = toGL ∘ fun i => ofGL (g i) := funext fun i => (toGL_ofGL (g i) (hgA i)).symm
    rw [hgg, ← lift_natural, h1, map_one]
  · rintro h ⟨i, hi⟩
    apply toGL_injective
    rw [lift_natural, map_one]
    apply hB (toGL ∘ h)
    · intro j
      exact isAffine_toGL (h j)
    · exact ⟨i, by simp [hi]⟩
