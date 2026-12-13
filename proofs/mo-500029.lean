import OMAStatements.S_mo_500029

namespace OMA.S_mo_500029

universe u

variable {R : Type*} [DivisionRing R]

private theorem equiv_image_eq_preimage {P : Type*} (A : Equiv.Perm P) (L : Set P) :
    A '' L = A.symm ⁻¹' L :=
  congrFun (Set.image_eq_preimage_of_inverse A.left_inv A.right_inv) L

private theorem collineation_trans {A B : Equiv.Perm (R × R)}
    (hA : IsCollineation A) (hB : IsCollineation B) : IsCollineation (A.trans B) := by
  intro L hL
  constructor
  · change IsLine ((fun p => B (A p)) '' L)
    rw [← Set.image_image]
    exact (hB _ (hA L hL).1).1
  · change IsLine ((fun p => A.symm (B.symm p)) '' L)
    rw [← Set.image_image]
    exact (hA _ (hB L hL).2).2

private theorem compose_collineation (factors : List (Equiv.Perm (R × R)))
    (hs : ∀ A ∈ factors, IsShear A) : IsCollineation (compose factors) := by
  induction factors with
  | nil =>
    intro L hL
    simpa [compose] using And.intro hL hL
  | cons A rest ih =>
    exact collineation_trans (hs A (by simp)).1 (ih fun B hB => hs B (by simp [hB]))

private def H (a : R) : Equiv.Perm (R × R) where
  toFun p := (p.1, p.2 + p.1 * a)
  invFun p := (p.1, p.2 - p.1 * a)
  left_inv p := by simp
  right_inv p := by simp

private theorem H_apply (a : R) (p : R × R) : H a p = (p.1, p.2 + p.1 * a) := rfl

private theorem H_image_vertical (a c : R) : H a '' vertical c = vertical c := by
  rw [equiv_image_eq_preimage]
  rfl

private theorem H_image_graph (a m b : R) : H a '' graph m b = graph (m + a) b := by
  rw [equiv_image_eq_preimage]
  ext p
  change p.2 - p.1 * a = p.1 * m + b ↔ p.2 = p.1 * (m + a) + b
  rw [sub_eq_iff_eq_add, mul_add]
  rw [show p.1 * m + b + p.1 * a = p.1 * m + p.1 * a + b by abel]

private theorem H_maps_lines (a : R) (L : Set (R × R)) (hL : IsLine L) :
    IsLine (H a '' L) := by
  rcases hL with ⟨c, rfl⟩ | ⟨m, b, rfl⟩
  · rw [H_image_vertical]
    exact Or.inl ⟨c, rfl⟩
  · rw [H_image_graph]
    exact Or.inr ⟨m + a, b, rfl⟩

private theorem H_shear (a : R) : IsShear (H a) := by
  refine ⟨?_, vertical 0, Or.inl ⟨0, rfl⟩, ?_, ?_⟩
  · intro L hL
    have hs : (H a).symm = H (-a) := by
      apply Equiv.ext
      intro p
      refine Prod.ext rfl ?_
      change p.2 - p.1 * a = p.2 + p.1 * (-a)
      rw [mul_neg, sub_eq_add_neg]
    exact ⟨H_maps_lines a L hL, hs ▸ H_maps_lines (-a) L hL⟩
  · intro p hp
    change p.1 = 0 at hp
    rw [H_apply]
    exact Prod.ext rfl (by simp [hp])
  · intro L hL hd
    rcases hL with ⟨c, rfl⟩ | ⟨m, b, rfl⟩
    · exact H_image_vertical a c
    · exact (Set.disjoint_left.mp hd (show ((0, b) : R × R) ∈ vertical 0 from rfl)
        (show b = 0 * m + b by simp)).elim

private def swap : Equiv.Perm (R × R) := Equiv.prodComm R R

private theorem swap_maps_lines (L : Set (R × R)) (hL : IsLine L) :
    IsLine (swap '' L) := by
  rcases hL with ⟨c, rfl⟩ | ⟨m, b, rfl⟩
  · refine Or.inr ⟨0, c, ?_⟩
    rw [equiv_image_eq_preimage]
    ext p
    change p.2 = c ↔ p.2 = p.1 * 0 + c
    simp
  · by_cases hm : m = 0
    · subst m
      refine Or.inl ⟨b, ?_⟩
      rw [equiv_image_eq_preimage]
      ext p
      change p.1 = p.2 * 0 + b ↔ p.1 = b
      simp
    · refine Or.inr ⟨m⁻¹, (-b) * m⁻¹, ?_⟩
      rw [equiv_image_eq_preimage]
      ext p
      change p.1 = p.2 * m + b ↔ p.2 = p.1 * m⁻¹ + (-b) * m⁻¹
      constructor
      · intro h
        rw [h, add_mul, mul_inv_cancel_right₀ hm, neg_mul, add_neg_cancel_right]
      · intro h
        rw [h, add_mul, inv_mul_cancel_right₀ hm, inv_mul_cancel_right₀ hm,
          neg_add_cancel_right]

private theorem swap_collineation : IsCollineation (swap : Equiv.Perm (R × R)) :=
  fun L hL => ⟨swap_maps_lines L hL, swap_maps_lines L hL⟩

private def V (b : R) : Equiv.Perm (R × R) := swap.trans ((H b).trans swap)

private theorem V_apply (b : R) (p : R × R) : V b p = (p.1 + p.2 * b, p.2) := rfl

private theorem V_shear (b : R) : IsShear (V b) := by
  refine ⟨collineation_trans swap_collineation
    (collineation_trans (H_shear b).1 swap_collineation),
    graph 0 0, Or.inr ⟨0, 0, rfl⟩, ?_, ?_⟩
  · intro p hp
    have hy : p.2 = 0 := by simpa [graph] using hp
    rw [V_apply]
    exact Prod.ext (by simp [hy]) rfl
  · intro L hL hd
    rcases hL with ⟨c, rfl⟩ | ⟨m, d, rfl⟩
    · exact (Set.disjoint_left.mp hd (show ((c, 0) : R × R) ∈ graph 0 0 by simp [graph]) rfl).elim
    · by_cases hm : m = 0
      · subst m
        rw [equiv_image_eq_preimage]
        ext p
        change p.2 = (p.1 - p.2 * b) * 0 + d ↔ p.2 = p.1 * 0 + d
        simp
      · let x := (-d) * m⁻¹
        exact (Set.disjoint_left.mp hd (show ((x, 0) : R × R) ∈ graph 0 0 by simp [graph])
          (show (0 : R) = x * m + d by
            dsimp [x]
            rw [inv_mul_cancel_right₀ hm, neg_add_cancel])).elim

private def block (a b : R) : List (Equiv.Perm (R × R)) := [H a, V b, H a]

private theorem block_shears (a b : R) {A : Equiv.Perm (R × R)} (h : A ∈ block a b) :
    IsShear A := by
  simp only [block, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact H_shear a
  · exact V_shear b
  · exact H_shear a

private theorem block_apply (a b : R) (hab : a * b = -1) (hba : b * a = -1) (p : R × R) :
    compose (block a b) p = (p.2 * b, p.1 * a) := by
  change
    (p.1 + (p.2 + p.1 * a) * b,
      p.2 + p.1 * a + (p.1 + (p.2 + p.1 * a) * b) * a) = _
  have hx : p.1 + (p.2 + p.1 * a) * b = p.2 * b := by
    rw [add_mul, mul_assoc, hab, mul_neg_one]
    abel
  rw [hx, mul_assoc, hba, mul_neg_one]
  congr 1
  abel

private theorem compose_append_apply {P : Type*} (xs ys : List (Equiv.Perm P)) (p : P) :
    compose (xs ++ ys) p = compose ys (compose xs p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons A xs ih => exact ih (A p)

private abbrev Q := ULift.{u} (Quaternion ℚ)

private def qi : Q := ULift.up (QuaternionAlgebra.mk 0 1 0 0)
private def qj : Q := ULift.up (QuaternionAlgebra.mk 0 0 1 0)
private def qk : Q := ULift.up (QuaternionAlgebra.mk 0 0 0 1)

private theorem qi_sq : qi.{u} * qi = -1 := by
  apply ULift.ext
  change (⟨0, 1, 0, 0⟩ : QuaternionAlgebra ℚ (-1) 0 (-1)) * ⟨0, 1, 0, 0⟩ = ⟨-1, 0, 0, 0⟩
  norm_num [QuaternionAlgebra.mk_mul_mk]

private theorem qj_sq : qj.{u} * qj = -1 := by
  apply ULift.ext
  change (⟨0, 0, 1, 0⟩ : QuaternionAlgebra ℚ (-1) 0 (-1)) * ⟨0, 0, 1, 0⟩ = ⟨-1, 0, 0, 0⟩
  norm_num [QuaternionAlgebra.mk_mul_mk]

private theorem qk_sq : qk.{u} * qk = -1 := by
  apply ULift.ext
  change (⟨0, 0, 0, 1⟩ : QuaternionAlgebra ℚ (-1) 0 (-1)) * ⟨0, 0, 0, 1⟩ = ⟨-1, 0, 0, 0⟩
  norm_num [QuaternionAlgebra.mk_mul_mk]

private theorem qi_mul_qj : qi.{u} * qj = qk := by
  apply ULift.ext
  change (⟨0, 1, 0, 0⟩ : QuaternionAlgebra ℚ (-1) 0 (-1)) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩
  norm_num [QuaternionAlgebra.mk_mul_mk]

private def factors : List (Equiv.Perm (Q × Q)) :=
  block qi qi ++ (block 1 (-1) ++ (block qj qj ++ block qk qk))

private theorem factors_shears (A : Equiv.Perm (Q × Q)) (h : A ∈ factors) : IsShear A := by
  simp only [factors, List.mem_append] at h
  rcases h with h | h | h | h
  all_goals exact block_shears _ _ h

private theorem witness_apply (p : Q × Q) : compose factors p = (p.1, -p.2) := by
  have hijk : (qi : Q) * (qj * qk) = -1 := by
    rw [← mul_assoc, qi_mul_qj, qk_sq]
  simp only [factors, compose_append_apply, block_apply qi qi qi_sq qi_sq,
    block_apply (1 : Q) (-1) (one_mul (-1 : Q)) (mul_one (-1 : Q)),
    block_apply qj qj qj_sq qj_sq, block_apply qk qk qk_sq qk_sq,
    mul_one, mul_neg_one]
  simp only [neg_mul, mul_assoc]
  rw [hijk, mul_neg_one, mul_neg_one, neg_neg]

private theorem fixed_second_zero {p : Q × Q} (h : compose factors p = p) : p.2 = 0 := by
  have hn : -p.2 = p.2 := congrArg Prod.snd ((witness_apply p).symm.trans h)
  have htwo : (2 : Q) ≠ 0 := by
    intro h
    have hre := congrArg (fun z : Q => z.down.re) h
    change (2 : ℚ) = 0 at hre
    norm_num at hre
  have hzero : (2 : Q) * p.2 = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr hn.symm
  exact (mul_eq_zero.mp hzero).resolve_left htwo

private theorem witness_has_fixed_line : HasFixedLine (compose (factors.{u})) := by
  refine ⟨graph 0 0, Or.inr ⟨0, 0, rfl⟩, ?_⟩
  intro p hp
  have hy : p.2 = 0 := by simpa [graph] using hp
  rw [witness_apply]
  exact Prod.ext rfl (by simp [hy])

private theorem witness_not_shear : ¬ IsShear (compose (factors.{u})) := by
  rintro ⟨_, L, hL, hfix, hdisjoint⟩
  have haxis : L = graph 0 0 := by
    rcases hL with ⟨c, rfl⟩ | ⟨m, b, rfl⟩
    · exact (one_ne_zero (fixed_second_zero (hfix (c, 1) rfl))).elim
    · have hb : b = 0 := fixed_second_zero (hfix (0, b) (by simp [graph]))
      have hm : m = 0 := fixed_second_zero (hfix (1, m) (by simp [graph, hb]))
      subst m
      subst b
      rfl
  have hd : Disjoint L (graph 0 1) := by
    rw [haxis, Set.disjoint_left]
    intro p hp hq
    have h0 : p.2 = 0 := by simpa [graph] using hp
    have h1 : p.2 = 1 := by simpa [graph] using hq
    exact one_ne_zero (h1.symm.trans h0)
  have hpres := hdisjoint (graph 0 1) (Or.inr ⟨0, 1, rfl⟩) hd
  have hmem : compose factors ((0, 1) : Q × Q) ∈ graph 0 1 := by
    rw [← hpres]
    exact ⟨(0, 1), by simp [graph], rfl⟩
  rw [witness_apply] at hmem
  have heq : (-1 : Q) = 1 := by simpa [graph] using hmem
  have hre := congrArg (fun z : Q => z.down.re) heq
  change -(1 : ℚ) = 1 at hre
  norm_num at hre

private theorem divisionRing_is_alternative : IsAlternativeDivisionRing R :=
  ⟨inferInstance, fun a b => ⟨mul_assoc a a b, mul_assoc a b b⟩,
    fun a ha => ⟨(Equiv.mulLeft₀ a ha).bijective, (Equiv.mulRight₀ a ha).bijective⟩⟩

private theorem both_claims_false :
    (¬ ∀ (R : Type u) [NonAssocRing R], IsAlternativeDivisionRing R →
      ∀ A : Equiv.Perm (R × R), IsCollineation A → IsEquiaffine A →
        (IsShear A ↔ HasFixedLine A)) ∧
    (¬ ∀ (R : Type u) [DivisionRing R],
      ∀ A : Equiv.Perm (R × R), IsCollineation A → IsEquiaffine A →
        (IsShear A ↔ HasFixedLine A)) := by
  let A : Equiv.Perm (Q.{u} × Q.{u}) := compose factors
  have hcol : IsCollineation A := compose_collineation _ factors_shears
  have heq : IsEquiaffine A := ⟨factors, factors_shears, rfl⟩
  have hfalse : ¬ (IsShear A ↔ HasFixedLine A) :=
    fun h => witness_not_shear (h.mpr witness_has_fixed_line)
  constructor
  · intro h
    exact hfalse (h Q divisionRing_is_alternative A hcol heq)
  · intro h
    exact hfalse (h Q A hcol heq)

end OMA.S_mo_500029

open OMA.S_mo_500029 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500029.main) :=
  fun h => both_claims_false.1 h.1
