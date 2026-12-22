import OMAStatements.S_oeis_a085495

-- Reduction for A085495 by @nixhound.
-- Only determinant-one groups lacking a normalizing rational involution of determinant
-- minus one need an order comparison. In dimension two, reflection in a rational line
-- for the averaged Gram matrix supplies such an involution for every finite subgroup.
-- The determinant-kernel bound and supremum argument are from @notswizz, reduction R1.
open Matrix OMA.S_oeis_a085495

namespace OMA.R_oeis_a085495_R2

def H1 : Prop := ∀ n : ℕ, Even n → 4 ≤ n → n ≤ 10 →
  ∀ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H →
    ¬ (∃ r : GL (Fin n) ℚ, r*r=1 ∧ GeneralLinearGroup.det r = -1 ∧
      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r) →
    ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

def H2 : Prop := ∀ n : ℕ, Even n → 12 ≤ n →
  ∀ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H →
    ¬ (∃ r : GL (Fin n) ℚ, r*r=1 ∧ GeneralLinearGroup.det r = -1 ∧
      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r) →
    ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

lemma plane_involution (H : Subgroup (SpecialLinearGroup (Fin 2) ℚ)) [Finite H] :
    ∃ r : GL (Fin 2) ℚ, r*r=1 ∧ GeneralLinearGroup.det r = -1 ∧
      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r := by
  classical
  let _ := Fintype.ofFinite H
  let mat (x : H) : Matrix (Fin 2) (Fin 2) ℚ := x.val.val
  have mat_mul (x y : H) : mat (x*y)=mat x * mat y := rfl
  have mat_one : mat 1=1 := rfl
  have mat_inv (x : H) : mat x⁻¹ = (mat x).adjugate := rfl
  let gram := ∑ x : H, (mat x).transpose * mat x
  have invariant (h : H) : (mat h).transpose * gram * mat h = gram := by
    dsimp only [gram]
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun x => by
      simp [mat_mul,Matrix.transpose_mul,mul_assoc])
  have sym : gram 1 0 = gram 0 1 := by
    have e : gram.transpose = gram := by simp [gram,Matrix.transpose_sum,Matrix.transpose_mul]
    exact congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m 0 1) e
  have pos : 0 < gram 0 0 := by
    simp only [gram,Matrix.sum_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
    apply Finset.sum_pos'
    · intro x _
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · refine ⟨1,Finset.mem_univ _, ?_⟩
      norm_num [mat_one, Matrix.one_apply]
  let z := 2*gram 0 1/gram 0 0
  let R : Matrix (Fin 2) (Fin 2) ℚ := !![1,z;0,-1]
  have square : R*R=1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R,Matrix.mul_apply,Fin.sum_univ_two]
  let r : GL (Fin 2) ℚ := ⟨R,R,square,square⟩
  have rr : r*r=1 := Units.ext square
  refine ⟨r,rr, ?_, ?_⟩
  · apply Units.ext
    change R.det = -1
    norm_num [R,Matrix.det_fin_two]
  · intro h
    refine ⟨h⁻¹, ?_⟩
    apply mul_right_cancel (b := r)
    rw [mul_assoc (SpecialLinearGroup.toGL _),rr,mul_one]
    have cancel : mat h * mat h⁻¹ = 1 := by rw [←mat_mul,mul_inv_cancel,mat_one]
    have comm : (mat h).transpose * gram = gram * mat h⁻¹ := by
      have e := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m * mat h⁻¹) (invariant h)
      simpa only [mul_assoc,cancel,mul_one] using e
    have eq := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m 0 0) comm
    simp [mat_inv,Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,sym] at eq
    have entry : mat h 1 1 = mat h 0 0 + z*mat h 1 0 := by
      dsimp [z]
      field_simp [pos.ne']
      linarith
    apply Units.ext
    change R * mat h * R = mat h⁻¹
    rw [mat_inv,Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct,entry] <;> ring

lemma extension {U V : Type*} [Group U] [Group V] [Finite U] (f : U →* V)
    (inj : Function.Injective f) (r : V) (square : r*r=1)
    (out : r ∉ f.range) (normalizes : ∀ x, ∃ y, r*f x=f y*r) :
    ∃ K : Subgroup V, Finite K ∧ Nat.card K = 2*Nat.card U := by
  classical
  have invr : r⁻¹ = r := inv_eq_of_mul_eq_one_right square
  let K : Subgroup V := {
    carrier := {z | ∃ u, z=f u ∨ z=f u*r}
    one_mem' := ⟨1,Or.inl f.map_one.symm⟩
    mul_mem' := by
      rintro _ _ ⟨i,hi|hi⟩ ⟨j,hj|hj⟩ <;> subst_vars
      · exact ⟨i*j,Or.inl (map_mul ..).symm⟩
      · exact ⟨i*j,Or.inr (by rw [map_mul,mul_assoc])⟩
      · obtain ⟨t,ht⟩ := normalizes j
        exact ⟨i*t, Or.inr (by rw [mul_assoc,ht,map_mul,mul_assoc])⟩
      · obtain ⟨t,ht⟩ := normalizes j
        exact ⟨i*t, Or.inl (by rw [←mul_assoc (f i*r),mul_assoc (f i) r,ht,
          ←mul_assoc (f i),mul_assoc _ r,square,mul_one,map_mul])⟩
    inv_mem' := by
      rintro _ ⟨i,hi|hi⟩ <;> subst_vars
      · exact ⟨i⁻¹,Or.inl (map_inv ..).symm⟩
      · obtain ⟨t,ht⟩ := normalizes i⁻¹
        exact ⟨t,Or.inr (by rw [_root_.mul_inv_rev,invr,← map_inv,ht])⟩ }
  let e : U ⊕ U → K := Sum.elim (fun h => ⟨f h,h,Or.inl rfl⟩)
    (fun h => ⟨f h*r,h,Or.inr rfl⟩)
  have different (i j : U) : f i ≠ f j*r := by
    intro eq
    apply out
    refine ⟨j⁻¹*i, ?_⟩
    rw [map_mul,map_inv,eq,inv_mul_cancel_left]
  have bij : Function.Bijective e := by
    constructor
    · intro a b eq
      have h := congrArg Subtype.val eq
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (inj h)
        | inr b => exact False.elim (different a b h)
      | inr a =>
        cases b with
        | inl b => exact False.elim (different b a h.symm)
        | inr b => exact congrArg Sum.inr (inj (mul_right_cancel h))
    · rintro ⟨v,u,hu|hu⟩
      · exact ⟨Sum.inl u,Subtype.ext hu.symm⟩
      · exact ⟨Sum.inr u,Subtype.ext hu.symm⟩
  let equiv := Equiv.ofBijective e bij
  refine ⟨K,Finite.of_equiv _ equiv, ?_⟩
  rw [←Nat.card_congr equiv,Nat.card_sum]
  omega

variable {n : ℕ}

theorem units_rat_torsion (x : ℚˣ) (m : ℕ) (hm : m ≠ 0) (hx : x ^ m = 1) : x = 1 ∨ x = -1 := by
  have h1 : ((x : ℚ)) ^ m = 1 := by
    have := congrArg Units.val hx; simpa using this
  have h2 : |(x : ℚ)| ^ m = 1 := by rw [← abs_pow, h1, abs_one]
  have h3 : |(x : ℚ)| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) hm).mp h2
  rcases abs_eq (zero_le_one) |>.mp h3 with h | h
  · left; ext; simpa using h
  · right; ext; simpa using h

theorem halve (H : Subgroup (GL (Fin n) ℚ)) [Finite H] :
    ∃ K : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite K ∧ Nat.card H ≤ 2 * Nat.card K := by
  set d : H →* ℚˣ := GeneralLinearGroup.det.comp H.subtype with hd
  have hr : Nat.card d.range ≤ 2 := by
    have hsub : (d.range : Set ℚˣ) ⊆ {1, -1} := by
      rintro _ ⟨h, rfl⟩
      have hm : Nat.card H ≠ 0 := Nat.card_pos.ne'
      have : (d h) ^ Nat.card H = 1 := by
        rw [← map_pow, pow_card_eq_one', map_one]
      rcases units_rat_torsion _ _ hm this with h1 | h1 <;> simp [h1]
    calc Nat.card d.range = (d.range : Set ℚˣ).ncard := (Nat.card_coe_set_eq _)
      _ ≤ ({1, -1} : Set ℚˣ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by
        rw [Set.ncard_pair (by decide)]
  have e : d.ker ≃ H.comap SpecialLinearGroup.toGL :=
    { toFun := fun h => ⟨⟨h.1.1.1, by
          have := h.2
          rw [MonoidHom.mem_ker] at this
          have := congrArg Units.val this
          simpa [hd] using this⟩, by
          show SpecialLinearGroup.toGL _ ∈ H
          convert h.1.2 using 1
          exact Units.ext rfl⟩
      invFun := fun s => ⟨⟨SpecialLinearGroup.toGL s.1, s.2⟩, by
          rw [MonoidHom.mem_ker]; ext; simp [hd]⟩
      left_inv := fun h => Subtype.ext (Subtype.ext (Units.ext rfl))
      right_inv := fun s => Subtype.ext (Subtype.ext rfl) }
  refine ⟨H.comap SpecialLinearGroup.toGL, ?_, ?_⟩
  · exact Finite.of_equiv _ e
  · rw [← Nat.card_congr e, Subgroup.card_eq_card_quotient_mul_card_subgroup d.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange d).toEquiv]
    exact Nat.mul_le_mul_right _ hr

lemma doubled_by_involution (H : Subgroup (SpecialLinearGroup (Fin n) ℚ)) [Finite H]
    (witness : ∃ r : GL (Fin n) ℚ, r*r=1 ∧ GeneralLinearGroup.det r = -1 ∧
      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r) : ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K := by
  obtain ⟨r,rr,det,act⟩ := witness
  let f := SpecialLinearGroup.toGL.comp H.subtype
  have inj : Function.Injective f := SpecialLinearGroup.toGL_injective.comp Subtype.val_injective
  have out : r ∉ f.range := by
    rintro ⟨h,rfl⟩
    have e : GeneralLinearGroup.det (f h) = 1 := by ext; simp [f]
    rw [e] at det
    exact (by decide : (1:ℚˣ) ≠ -1) det
  obtain ⟨K,hK,eq⟩ := extension f inj r rr out act
  exact ⟨K,hK,eq.ge⟩

lemma odd_involution (hn : Odd n) (H : Subgroup (SpecialLinearGroup (Fin n) ℚ)) :
    ∃ r : GL (Fin n) ℚ, r*r=1 ∧ GeneralLinearGroup.det r = -1 ∧
      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r := by
  let r := Units.map (Int.castRingHom (Matrix (Fin n) (Fin n) ℚ)).toMonoidHom (-1)
  refine ⟨r, ?_, ?_, fun h => ⟨h,?_⟩⟩
  · simp [r]
  · ext
    simp [r,Matrix.det_neg,hn.neg_one_pow]
  · simp [r]

lemma compare_orders (cover : ∀ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H →
    ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K) :
    2 * maxSL n = maxGL n := by
  set A := {k | ∃ H : Subgroup (GL (Fin n) ℚ), Finite H ∧ Nat.card H = k} with hAdef
  set B := {k | ∃ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H ∧ Nat.card H = k}
    with hBdef
  have hBA : ∀ k ∈ B, ∃ a ∈ A, 2*k ≤ a := by
    rintro _ ⟨H,hH,rfl⟩
    obtain ⟨K,hK,le⟩ := cover H hH
    exact ⟨_,⟨K,hK,rfl⟩,le⟩
  have hAB : ∀ k ∈ A, ∃ j ∈ B, k ≤ 2 * j := by
    rintro _ ⟨H, hH, rfl⟩
    obtain ⟨K, hK, hle⟩ := halve H
    exact ⟨_, ⟨K, hK, rfl⟩, hle⟩
  have hA1 : A.Nonempty := ⟨1, ⊥, inferInstance, Subgroup.card_bot⟩
  have hB1 : B.Nonempty := ⟨1, ⊥, inferInstance, Subgroup.card_bot⟩
  show 2 * sSup B = sSup A
  by_cases hBb : BddAbove B
  · obtain ⟨b, hb⟩ := hBb
    have hAb : BddAbove A := by
      refine ⟨2 * b, fun k hk => ?_⟩
      obtain ⟨j, hj, hkj⟩ := hAB k hk
      exact hkj.trans (Nat.mul_le_mul_left 2 (hb hj))
    have hBb' : BddAbove B := ⟨b, hb⟩
    apply le_antisymm
    · obtain ⟨a,ha,le⟩ := hBA _ (Nat.sSup_mem hB1 hBb')
      exact le.trans (le_csSup hAb ha)
    · obtain ⟨j, hj, hkj⟩ := hAB _ (Nat.sSup_mem hA1 hAb)
      exact hkj.trans (Nat.mul_le_mul_left 2 (le_csSup hBb' hj))
  · have hAb : ¬ BddAbove A := by
      rintro ⟨a, ha⟩
      apply hBb
      refine ⟨a,fun k hk => ?_⟩
      obtain ⟨j,hj,le⟩ := hBA k hk
      exact (show k ≤ 2*k by omega).trans (le.trans (ha hj))
    rw [csSup_of_not_bddAbove hBb, csSup_of_not_bddAbove hAb, csSup_empty]
    simp

theorem rank_two : 2 * maxSL 2 = maxGL 2 := by
  apply compare_orders
  intro H hH
  exact doubled_by_involution H (plane_involution H)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085495.main := by
  intro small large n hn
  by_cases two : n = 2
  · subst n
    exact rank_two
  apply compare_orders
  intro H hH
  by_cases norm : ∃ r : GL (Fin n) ℚ, r*r=1 ∧ GeneralLinearGroup.det r = -1 ∧
    ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r
  · exact doubled_by_involution H norm
  rcases Nat.even_or_odd n with ev | odd
  · obtain ⟨j,hj⟩ := ev
    by_cases low : n ≤ 10
    · exact small n ⟨j,hj⟩ (by omega) low H hH norm
    · exact large n ⟨j,hj⟩ (by omega) H hH norm
  · exact (norm (odd_involution odd H)).elim

end OMA.R_oeis_a085495_R2
