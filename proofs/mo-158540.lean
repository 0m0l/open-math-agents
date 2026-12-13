import OMAStatements.S_mo_158540

open OMA.S_mo_158540
open scoped Kronecker Matrix.Norms.Elementwise Pointwise

namespace OMA.P_mo_158540

abbrev B := Fin 2
abbrev X := B × B × B
abbrev U (n : Type*) [Fintype n] [DecidableEq n] := Matrix.unitaryGroup n ℂ

def tensor : (U B × U B × U B) →* U X where
  toFun a := ⟨a.1.val ⊗ₖ (a.2.1.val ⊗ₖ a.2.2.val),
    Matrix.kronecker_mem_unitary a.1.property
      (Matrix.kronecker_mem_unitary a.2.1.property a.2.2.property)⟩
  map_one' := by apply Subtype.ext; simp [Matrix.one_kronecker_one]
  map_mul' a b := by
    apply Subtype.ext
    change ((a.1.val * b.1.val) ⊗ₖ ((a.2.1.val * b.2.1.val) ⊗ₖ
      (a.2.2.val * b.2.2.val))) = _
    simp only [Matrix.mul_kronecker_mul]
    rfl

lemma tensor_apply (a : U B × U B × U B) (x y : X) :
    (tensor a).val x y = prod3 a.1.val a.2.1.val a.2.2.val x y := by
  simp [tensor, prod3, Matrix.kroneckerMap_apply, mul_assoc]

def L : Subgroup (U X) := tensor.range

lemma local_eq : localUnitarySet 2 2 2 = (L : Set (U X)) := by
  ext m
  constructor
  · rintro ⟨a,b,c,h⟩
    refine ⟨(a,b,c), Subtype.ext (Matrix.ext fun x y => ?_)⟩
    rw [tensor_apply, h]
  · rintro ⟨⟨a,b,c⟩,rfl⟩
    exact ⟨a,b,c,Matrix.ext (tensor_apply _)⟩

def pu {n : Type*} [Fintype n] [DecidableEq n] (e : Equiv.Perm n) : U n :=
  ⟨e.permMatrix ℂ, Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one])⟩

lemma pu_apply {n : Type*} [Fintype n] [DecidableEq n] (e : Equiv.Perm n) (x y : n) :
    (pu e).val x y = if y = e x then 1 else 0 := by
  simp [pu, Equiv.toPEquiv_apply, eq_comm]

lemma pu_mul (e f : Equiv.Perm X) : pu e * pu f = pu (f * e) :=
  Subtype.ext (Matrix.permMatrix_mul _ _).symm

lemma pu_one : pu (1 : Equiv.Perm X) = 1 := Subtype.ext Matrix.permMatrix_one

def rot : Equiv.Perm X where
  toFun x := (x.2.1,x.2.2,x.1)
  invFun x := (x.2.2,x.1,x.2.1)
  left_inv x := by rfl
  right_inv x := by rfl

def s12 : Equiv.Perm X where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv x := by rfl
  right_inv x := by rfl

def s23 : Equiv.Perm X where
  toFun x := (x.1,x.2.2,x.2.1)
  invFun x := (x.1,x.2.2,x.2.1)
  left_inv x := by rfl
  right_inv x := by rfl

def s13 : Equiv.Perm X where
  toFun x := (x.2.2,x.2.1,x.1)
  invFun x := (x.2.2,x.2.1,x.1)
  left_inv x := by rfl
  right_inv x := by rfl

lemma pu_comm (a : U B × U B × U B) :
    pu rot * tensor a = tensor (a.2.2,a.1,a.2.1) * pu rot := by
  apply Subtype.ext
  ext x y
  change (rot.permMatrix ℂ * (tensor a).val) x y =
    ((tensor (a.2.2,a.1,a.2.1)).val * rot.permMatrix ℂ) x y
  rw [PEquiv.toMatrix_mul_apply, PEquiv.mul_toMatrix_apply]
  simp only [← Equiv.toPEquiv_symm, Equiv.toPEquiv_apply, tensor_apply]
  simp [prod3, rot, mul_comm, mul_left_comm, mul_assoc]

lemma rot_norm : pu rot ∈ Subgroup.normalizer (L : Set (U X)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro m
  constructor
  · rintro ⟨a,rfl⟩
    rw [pu_comm, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨_, rfl⟩
  · rintro ⟨a,ha⟩
    have hh := pu_comm (a.2.1,a.2.2,a.1)
    have hh' : pu rot * tensor (a.2.1,a.2.2,a.1) * (pu rot)⁻¹ = tensor a := by
      rw [hh, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨_, by simpa using congrArg (fun z => (pu rot)⁻¹ * z * pu rot) (hh'.trans ha)⟩

def K : Subgroup (U X) := Subgroup.zpowers (pu rot)
def G : Subgroup (U X) := L ⊔ K

lemma Kcases {m : U X} (hm : m ∈ K) : m = pu 1 ∨ m = pu rot ∨ m = pu (rot * rot) := by
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
  have h : pu rot ^ 3 = 1 := by
    rw [pow_succ, pow_two, pu_mul, pu_mul, show rot * (rot * rot) = 1 by decide, pu_one]
  rw [zpow_eq_zpow_emod' k h]
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with hh|hh|hh <;> simp [hh, pu_one, pow_two, pu_mul]

lemma Gset : (G : Set (U X)) = (L : Set (U X)) * (K : Set (U X)) :=
  Subgroup.coe_mul_of_right_le_normalizer_left L K (Subgroup.zpowers_le.mpr rot_norm)

lemma compactU : CompactSpace (U B) := by
  apply isCompact_iff_compactSpace.mp
  have hc : IsClosed (unitary (Matrix B B ℂ) : Set (Matrix B B ℂ)) := by
    have he : (unitary (Matrix B B ℂ) : Set (Matrix B B ℂ)) =
        {m | m * star m = 1} := by ext; exact Matrix.mem_unitaryGroup_iff
    rw [he]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.star) continuous_const
  apply (isCompact_closedBall (0 : Matrix B B ℂ) 1).of_isClosed_subset hc
  intro m hm
  simpa [Metric.mem_closedBall, dist_zero_right] using entrywise_sup_norm_bound_of_unitary hm

lemma compactG : IsCompact (Subtype.val '' (G : Set (U X))) := by
  letI := compactU
  have hL : IsCompact (L : Set (U X)) := by
    change IsCompact (Set.range tensor)
    apply isCompact_range
    apply Continuous.subtype_mk
    change Continuous (fun a : U B × U B × U B => (tensor a).val)
    apply continuous_pi
    intro x
    apply continuous_pi
    intro y
    simp_rw [tensor_apply, prod3]
    have c (i j : B) : Continuous (fun u : U B => u.val i j) :=
      (continuous_subtype_val : Continuous (fun u : U B => u.val)).matrix_elem i j
    exact ((c _ _).comp continuous_fst).mul
      ((c _ _).comp (continuous_fst.comp continuous_snd)) |>.mul
        ((c _ _).comp (continuous_snd.comp continuous_snd))
  have hK : IsCompact (K : Set (U X)) := by
    apply Set.Finite.isCompact
    apply Set.Finite.subset (s := {pu 1, pu rot, pu (rot * rot)})
    · exact Set.toFinite _
    · intro m hm
      simpa using Kcases hm
  rw [Gset]
  exact (hL.mul hK).image continuous_subtype_val

def independent (e : Equiv.Perm X) : Prop :=
  ∀ x y : X, (x.1 = y.1 → (e x).1 = (e y).1) ∧
    (x.2.1 = y.2.1 → (e x).2.1 = (e y).2.1) ∧
    (x.2.2 = y.2.2 → (e x).2.2 = (e y).2.2)

lemma perm_independent {e : Equiv.Perm X} (hm : pu e ∈ L) : independent e := by
  obtain ⟨a,ha⟩ := hm
  have he (x y : X) : prod3 a.1.val a.2.1.val a.2.2.val x y =
      if y = e x then 1 else 0 := by rw [← tensor_apply, ha, pu_apply]
  have hn (x : X) : a.1.val x.1 (e x).1 ≠ 0 ∧
      a.2.1.val x.2.1 (e x).2.1 ≠ 0 ∧ a.2.2.val x.2.2 (e x).2.2 ≠ 0 := by
    have h := he x (e x)
    simp only [prod3, if_pos rfl] at h
    have hz : a.1.val x.1 (e x).1 * a.2.1.val x.2.1 (e x).2.1 *
        a.2.2.val x.2.2 (e x).2.2 ≠ 0 := by rw [h]; exact one_ne_zero
    simpa only [mul_ne_zero_iff, and_assoc] using hz
  intro x y
  have hn₁ := hn x
  have hn₂ := hn y
  have H (z : X) (hz : prod3 a.1.val a.2.1.val a.2.2.val x z ≠ 0) : z = e x := by
    rw [he] at hz
    split at hz <;> simp_all
  constructor
  · intro h
    have hc := H ((e y).1,(e x).2) (by
      simp only [prod3, h, ne_eq, mul_eq_zero, not_or]
      exact ⟨⟨hn₂.1, hn₁.2.1⟩, hn₁.2.2⟩)
    exact (congrArg Prod.fst hc).symm
  constructor
  · intro h
    have hc := H ((e x).1,(e y).2.1,(e x).2.2) (by
      simp only [prod3, h, ne_eq, mul_eq_zero, not_or]
      exact ⟨⟨hn₁.1, hn₂.2.1⟩, hn₁.2.2⟩)
    exact (congrArg (fun z : X => z.2.1) hc).symm
  · intro h
    have hc := H ((e x).1,(e x).2.1,(e y).2.2) (by
      simp only [prod3, h, ne_eq, mul_eq_zero, not_or]
      exact ⟨⟨hn₁.1, hn₁.2.1⟩, hn₂.2.2⟩)
    exact (congrArg (fun z : X => z.2.2) hc).symm

lemma swap_not_G (e : Equiv.Perm X) (h : e = s12 ∨ e = s23 ∨ e = s13) : pu e ∉ G := by
  intro hm
  have hh : pu e ∈ (L : Set (U X)) * (K : Set (U X)) := by rw [← Gset]; exact hm
  obtain ⟨l,hl,k,hk,he⟩ := hh
  have he' := congrArg (fun z => z * k⁻¹) he
  simp only [mul_assoc, mul_inv_cancel, mul_one] at he'
  have ip (r : Equiv.Perm X) (hr : k = pu r) : independent (r⁻¹ * e) := by
    have hi : (pu r)⁻¹ = pu r⁻¹ := by
      apply inv_eq_of_mul_eq_one_left
      rw [pu_mul, mul_inv_cancel, pu_one]
    rw [he', hr, hi, pu_mul] at hl
    exact perm_independent hl
  rcases h with rfl|rfl|rfl <;> rcases Kcases hk with h|h|h
  all_goals exact (by unfold independent; decide : ¬ independent _) (ip _ h)

lemma swap12_group : pu s12 ∈ group12_3Set 2 2 2 := by
  refine ⟨pu (Equiv.prodComm B B), 1, Matrix.ext fun x y => ?_⟩
  simp [pu_apply, prod12_3, Matrix.one_apply, s12, Prod.ext_iff]
  split_ifs <;> simp_all

lemma swap23_group : pu s23 ∈ group1_23Set 2 2 2 := by
  refine ⟨1, pu (Equiv.prodComm B B), Matrix.ext fun x y => ?_⟩
  simp [pu_apply, prod1_23, Matrix.one_apply, s23, Prod.ext_iff]
  split_ifs <;> simp_all

lemma swap13_group : pu s13 ∈ group13_2Set 2 2 2 := by
  refine ⟨pu (Equiv.prodComm B B), 1, Matrix.ext fun x y => ?_⟩
  simp [pu_apply, prod13_2, Matrix.one_apply, s13, Prod.ext_iff]
  split_ifs <;> simp_all

end OMA.P_mo_158540

open OMA.P_mo_158540

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158540.main) := by
  intro H
  have loc : localUnitarySet 2 2 2 ⊆ (G : Set (U X)) := by
    rw [local_eq]; change L ≤ L ⊔ K; exact le_sup_left
  have rG : pu rot ∈ G := (le_sup_right : K ≤ G) (Subgroup.mem_zpowers _)
  have n12 := swap_not_G s12 (Or.inl rfl)
  have n23 := swap_not_G s23 (Or.inr (Or.inl rfl))
  have n13 := swap_not_G s13 (Or.inr (Or.inr rfl))
  rcases H 2 2 2 (by decide) (by decide) (by decide) G compactG loc with h|h|⟨h,_⟩|h|⟨h,_⟩|h|⟨h,_⟩|⟨S,hS,h⟩
  · exact n12 (h ▸ Subgroup.mem_top _)
  · exact n12 (h ▸ Subgroup.subset_closure swap12_group)
  · omega
  · exact n23 (h ▸ Subgroup.subset_closure swap23_group)
  · omega
  · exact n13 (h ▸ Subgroup.subset_closure swap13_group)
  · omega
  · have hnil : S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro m hm
      have mg : m ∈ G := h ▸ Subgroup.subset_closure (Set.mem_union_right _ hm)
      have hs := hS hm
      simp only [dif_pos rfl, Set.mem_union] at hs
      rcases hs with (hs|hs)|hs
      · exact n12 (show pu s12 ∈ G from (show m = pu s12 from Subtype.ext (Matrix.ext fun x y => by rw [hs, pu_apply]; rfl)) ▸ mg)
      · exact n23 (show pu s23 ∈ G from (show m = pu s23 from Subtype.ext (Matrix.ext fun x y => by rw [hs, pu_apply]; rfl)) ▸ mg)
      · exact n13 (show pu s13 ∈ G from (show m = pu s13 from Subtype.ext (Matrix.ext fun x y => by rw [hs, pu_apply]; rfl)) ▸ mg)
    rw [hnil, Set.union_empty, local_eq, Subgroup.closure_eq] at h
    exact (by unfold independent; decide : ¬ independent rot) (perm_independent (h ▸ rG))
