import OMAStatements.S_mo_111110

namespace OMA.DisproofHelpers
open OMA.S_mo_111110 Matrix
noncomputable section

private lemma chain (a b c : Fin 7) (h : a ≠ b) (g : b ≠ c) (k : a ≠ c) :
    (plane a b).val * (plane b c).val = single a c 1 := by
  simp only [plane, sub_mul, mul_sub, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ g, single_mul_single_of_ne _ _ _ _ h,
    single_mul_single_of_ne _ _ _ _ k, one_mul, sub_zero, sub_self]

private lemma swap (a b : Fin 7) : plane a b = -plane b a := by
  apply Subtype.ext
  change _ - _ = -(_ - _)
  rw [neg_sub]

private lemma link (a b c : Fin 7) (h : a ≠ b) (g : b ≠ c) (k : a ≠ c) :
    ⁅plane a b, plane b c⁆ = plane a c := by
  apply Subtype.ext
  change (plane a b).val * (plane b c).val - (plane b c).val * (plane a b).val = _
  rw [chain a b c h g k, swap b c, swap a b]
  change single a c 1 - (-(plane c b).val) * (-(plane b a).val) = _
  rw [neg_mul_neg, chain c b a (Ne.symm g) (Ne.symm h) (Ne.symm k)]
  rfl

private lemma disj (a b c d : Fin 7) (h : a ≠ c) (g : b ≠ c) (k : a ≠ d) (l : b ≠ d) :
    (plane a b).val * (plane c d).val = 0 := by
  simp only [plane, sub_mul, mul_sub,
    single_mul_single_of_ne _ _ _ _ g, single_mul_single_of_ne _ _ _ _ h,
    single_mul_single_of_ne _ _ _ _ k, single_mul_single_of_ne _ _ _ _ l, sub_self]

private lemma sandwich (a b c d : Fin 7) (M : Mat 7 7) :
    single a b 1 * M * single c d 1 = single a d (M b c) := by
  ext i j
  by_cases hj : j = d
  · subst j
    rw [mul_single_apply_same, mul_one]
    by_cases hi : i = a
    · subst i
      rw [single_mul_apply_same, one_mul, single_apply_same]
    · rw [single_mul_apply_of_ne _ _ _ _ _ hi, single_apply_of_row_ne (Ne.symm hi)]
  · rw [mul_single_apply_of_ne _ _ _ _ _ hj, single_apply_of_col_ne _ _ (Ne.symm hj)]

private lemma four (M : So 7) (a b c d e f : Fin 7)
    (h : List.Nodup [a, b, c, d, e, f]) :
    ⁅plane d f, ⁅plane c e, ⁅plane b d, ⁅plane a c, M⁆⁆⁆⁆ = M.val a b • plane e f := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    not_false_eq_true, and_true, List.nodup_nil] at h
  obtain ⟨⟨ab, ac, ad, ae, af⟩, ⟨bc, bd, be, bf⟩, ⟨cd, ce, cf⟩, ⟨de, df⟩, ef⟩ := h
  have formula (A B C D X : Mat 7 7) (ba : B * A = 0) (ha : A * B = 0)
      (cb : C * B = 0) (bc' : B * C = 0) (dc : D * C = 0) (cd' : C * D = 0) :
      D * (C * (B * (A * X - X * A) - (A * X - X * A) * B) -
        (B * (A * X - X * A) - (A * X - X * A) * B) * C) -
      (C * (B * (A * X - X * A) - (A * X - X * A) * B) -
        (B * (A * X - X * A) - (A * X - X * A) * B) * C) * D =
      D * B * X * (A * C) + C * A * X * (B * D) := by
    have step : B * (A * X - X * A) - (A * X - X * A) * B =
        -(B * X * A) - A * X * B := by
      rw [mul_sub, sub_mul, ← Matrix.mul_assoc B A, ba, Matrix.mul_assoc X A, ha,
        Matrix.zero_mul, Matrix.mul_zero, zero_sub, sub_zero, Matrix.mul_assoc B X]
    rw [step]
    simp only [mul_sub, sub_mul, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
      cb, dc, Matrix.zero_mul]
    simp only [Matrix.mul_assoc, neg_zero, Matrix.zero_mul, bc', cd', Matrix.mul_zero, sub_zero, zero_sub,
      sub_neg_eq_add, add_zero, add_comm]
  have rev (i j k : Fin 7) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
      (plane j k).val * (plane i j).val = single k i 1 := by
    rw [swap j k, swap i j]
    change (-(plane k j).val) * (-(plane j i).val) = _
    rw [neg_mul_neg, chain k j i (Ne.symm jk) (Ne.symm ij) (Ne.symm ik)]
  have sk : M.val b a = -M.val a b :=
    congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so _ _ _).mp M.property) a) b
  apply Subtype.ext
  refine (formula (plane a c).val (plane b d).val (plane c e).val (plane d f).val M.val
    (disj _ _ _ _ (Ne.symm ab) (Ne.symm ad) bc (Ne.symm cd)) (disj _ _ _ _ ab (Ne.symm bc) ad cd)
    (disj _ _ _ _ (Ne.symm bc) (Ne.symm be) cd (Ne.symm de)) (disj _ _ _ _ bc (Ne.symm cd) be de)
    (disj _ _ _ _ (Ne.symm cd) (Ne.symm cf) de (Ne.symm ef)) (disj _ _ _ _ cd (Ne.symm de) cf ef)).trans ?_
  rw [rev b d f bd df bf, rev a c e ac ce ae, chain a c e ac ce ae,
    chain b d f bd df bf, sandwich, sandwich, sk]
  change _ = M.val a b • (single e f (1 : ℂ) - single f e 1)
  simp [Matrix.smul_single, Matrix.single_neg, sub_eq_add_neg, add_comm]

private abbrev Pairs := {p : Fin 7 × Fin 7 // p.1 < p.2}

private lemma independent :
    LinearIndependent ℂ (fun p : Pairs => plane p.val.1 p.val.2) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw p
  let L : So 7 →ₗ[ℂ] ℂ :=
    { toFun := fun M => M.val p.val.1 p.val.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have app (M : So 7) : L M = M.val p.val.1 p.val.2 := rfl
  have eq := congrArg L hw
  rw [map_sum, map_zero, Finset.sum_eq_single p] at eq
  · rw [map_smul] at eq
    simpa [app, plane, Matrix.single_apply, p.property.ne'] using eq
  · intro q _ hq
    have ne : ¬ (q.val.1 = p.val.1 ∧ q.val.2 = p.val.2) :=
      fun h => hq (Subtype.ext (Prod.ext h.1 h.2))
    have nr : ¬ (q.val.2 = p.val.1 ∧ q.val.1 = p.val.2) :=
      fun h => lt_asymm p.property (h.1 ▸ h.2 ▸ q.property)
    rw [map_smul]
    simp [app, plane, ne, nr]
  · simp

set_option maxHeartbeats 1000000 in
private lemma more (a b : Fin 7) (h : a ≠ b) :
    ∃ c d e f : Fin 7, List.Nodup [a, b, c, d, e, f] := by
  revert a b
  decide

private lemma vanish (ρ : So 7 →ₗ[ℂ] Mat 4 4)
    (ker : ∀ X Y : So 7, ρ Y = 0 → ρ ⁅X, Y⁆ = 0) :
    ∀ i j, ρ (plane i j) = 0 := by
  have hn : ¬ Function.Injective ρ := by
    intro hi
    have hh := (independent.map' ρ (LinearMap.ker_eq_bot.mpr hi)).fintype_card_le_finrank
    have hp : Fintype.card Pairs = 21 := by decide
    rw [hp, Module.finrank_matrix] at hh
    norm_num at hh
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨M, hM, hne⟩ := hn
  have hex : ∃ a b, a ≠ b ∧ M.val a b ≠ 0 := by
    by_contra! h
    apply hne
    apply Subtype.ext
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · have eq : M.val i i = -M.val i i :=
        congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so _ _ _).mp M.property) i) i
      change M.val i i = 0
      linear_combination eq / 2
    · exact h i j hij
  obtain ⟨a,b,ab,h⟩ := hex
  obtain ⟨c,d,e,f,nd⟩ := more a b ab
  have hz := ker (plane d f) _ (ker (plane c e) _ (ker (plane b d) _ (ker (plane a c) _ hM)))
  rw [four M _ _ _ _ _ _ nd, map_smul, smul_eq_zero] at hz
  have he := hz.resolve_left h
  have ef : e ≠ f := by simpa using nd.tail.tail.tail.tail
  have flip (i j : Fin 7) (hh : ρ (plane i j) = 0) : ρ (plane j i) = 0 := by
    rw [swap, map_neg, hh, neg_zero]
  have self (i : Fin 7) : ρ (plane i i) = 0 := by
    have hs : plane i i = 0 := Subtype.ext (sub_self _)
    rw [hs, map_zero]
  have col (i : Fin 7) : ρ (plane i f) = 0 := by
    by_cases ie : i = e
    · exact ie ▸ he
    by_cases fi : i = f
    · exact fi ▸ self f
    rw [← link i e f ie ef fi]
    exact ker _ _ he
  intro i j
  by_cases ij : i = j
  · exact ij ▸ self i
  by_cases hi : i = f
  · exact hi ▸ flip _ _ (col j)
  by_cases hj : j = f
  · exact hj ▸ col i
  rw [← link i f j hi (Ne.symm hj) ij]
  exact ker _ _ (flip _ _ (col j))

private lemma spin_plane {i j : Fin 7} (h : i < j) : spin (plane i j) = spinPlane i j := by
  unfold spin
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [plane, h, h.ne']
    · intro b _ hb
      simp [plane, h.ne', Ne.symm hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split
    next hab =>
      have hn : ¬ (j = a ∧ i = b) := fun ⟨ja, ib⟩ => lt_asymm h (ja.symm ▸ ib.symm ▸ hab)
      simp [plane, Ne.symm ha, hn]
    · rfl
  · simp

private def v (i : Fin 8) : Vec 8 := Pi.single i 1

private lemma moment_entry (a b : Fin 7) (h : a < b) :
    (orthMoment (v 0) (v 1)).val a b = spinPlane a b 0 1 := by
  let L : So 7 →ₗ[ℂ] ℂ :=
    { toFun := fun M => M.val a b
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have app (M : So 7) : L M = M.val a b := rfl
  rw [← app]
  unfold orthMoment
  rw [map_sum, Finset.sum_eq_single a]
  · rw [map_sum, Finset.sum_eq_single b]
    · rw [if_pos h, map_smul, app]
      simp [plane, h.ne', v]
    · intro j _ hj
      split
      · rw [map_smul, app]
        simp [plane, h.ne, hj]
      · exact map_zero L
    · simp
  · intro i _ hi
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    split
    next hij =>
      have hn : ¬(j = a ∧ i = b) := fun ⟨ja, ib⟩ => lt_asymm h (ja ▸ ib ▸ hij)
      rw [map_smul, app]
      simp [plane, hi, hn]
    · exact map_zero L
  · simp

set_option maxHeartbeats 1500000 in
private lemma calcInt :
    (∑ i : Fin 7, ∑ j : Fin 7, if i < j then
      (gamma i * gamma j) 0 1 * (gamma i * gamma j) 3 2 else 0) = (1 : ℤ) := by
  decide

private lemma moment_val : spin (orthMoment (v 0) (v 1)) 3 2 = 1 / 4 := by
  have hh := congrArg (Int.castRingHom ℂ) calcInt
  rw [map_sum, map_one] at hh
  conv_rhs => rw [← hh]
  unfold spin
  simp only [Matrix.sum_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  next h =>
    rw [Matrix.smul_apply, moment_entry i j h]
    simp [spinPlane, castMat]
    ring
  · simp

private def rot (i j k l : Fin 7) : FEven := (plane i j + plane k l, 0)

private lemma coord (i j k l : Fin 7) (h : i < j) (g : k < l)
    (a r : Fin 8) :
    (spin (rot i j k l).1 *ᵥ v a) r =
      -(1 / 2 : ℂ) * ↑((gamma i * gamma j) r a + (gamma k * gamma l) r a) := by
  have ha (A B : So 7) : spin (A + B) = spin A + spin B := by
    unfold spin
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split
    · exact add_smul (A.val x y) (B.val x y) _
    · exact (add_zero _).symm
  dsimp only [rot, v]
  rw [ha, spin_plane h, spin_plane g, mulVec_single_one]
  simp [spinPlane, castMat, mul_add]

private def A := rot 1 3 2 5
private def B := rot 0 1 2 4

set_option maxHeartbeats 1500000 in
private lemma testA :
    spin A.1 *ᵥ v 0 = 0 ∧ spin A.1 *ᵥ v 1 = 0 ∧ spin A.1 *ᵥ v 3 = -v 2 := by
  have calcA : ∀ r : Fin 8,
      (gamma 1 * gamma 3) r 0 + (gamma 2 * gamma 5) r 0 = 0 ∧
      (gamma 1 * gamma 3) r 1 + (gamma 2 * gamma 5) r 1 = 0 ∧
      (gamma 1 * gamma 3) r 3 + (gamma 2 * gamma 5) r 3 = if r = 2 then 2 else 0 := by
    decide
  refine ⟨?_, ?_, ?_⟩ <;> ext r <;>
    rw [A, coord 1 3 2 5 (by decide) (by decide)]
  · simp [(calcA r).1]
  · simp [(calcA r).2.1]
  · rw [(calcA r).2.2]
    by_cases hr : r = 2 <;> norm_num [v, Pi.single_apply, hr]

set_option maxHeartbeats 1500000 in
private lemma testB :
    spin B.1 *ᵥ v 0 = 0 ∧ spin B.1 *ᵥ v 3 = v 1 := by
  have calcB : ∀ r : Fin 8,
      (gamma 0 * gamma 1) r 0 + (gamma 2 * gamma 4) r 0 = 0 ∧
      (gamma 0 * gamma 1) r 3 + (gamma 2 * gamma 4) r 3 = if r = 1 then -2 else 0 := by
    decide
  constructor <;> ext r <;> rw [B, coord 0 1 2 4 (by decide) (by decide)]
  · simp [(calcB r).1]
  · rw [(calcB r).2]
    by_cases hr : r = 1 <;> norm_num [v, Pi.single_apply, hr]

private def X : FOdd := (v 0, 0)
private def Y : FOdd := (0, v 1)
private def Z : FOdd := (v 2, 0)

private lemma nonzero : fMixed (fOdd X Y) Z ≠ 0 := by
  intro hh
  have val := congrArg (fun x : FOdd => x.1 3) hh
  have h0 : orthMoment 0 0 = 0 := by simp [orthMoment]
  simp only [X, Y, Z, fMixed, fOdd, h0, sub_zero, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, Prod.fst_zero] at val
  have hz : v 2 3 = 0 := by simp [v]
  have hv : (spin (orthMoment (v 0) (v 1)) *ᵥ v 2) 3 = 1 / 4 := by
    rw [show v 2 = Pi.single 2 1 from rfl, mulVec_single_one]
    exact moment_val
  rw [hz, hv] at val
  norm_num at val

private lemma triple (U V W : OOdd) (uv : Uᵀ * V = 0) (uw : Uᵀ * W = 0)
    (vw : Vᵀ * W = 0) : oMixed (oOdd U V) W = 0 := by
  have vu : Vᵀ * U = 0 := by
    simpa using congrArg Matrix.transpose uv
  simp [oMixed, oOdd, lower, Matrix.add_mul, Matrix.mul_assoc, uv, vu, uw, vw]

private lemma gram (even : FEven →ₗ[ℂ] OEven) (odd : FOdd →ₗ[ℂ] OOdd)
    (ho : ∀ a, oEven (even a))
    (hm : ∀ a x, odd (fMixed a x) = oMixed (even a) (odd x))
    (a : FEven) (ha : (even a).2 = 0) (x y w : FOdd)
    (hx : fMixed a x = 0) (hw : fMixed a w = y) :
    (odd x)ᵀ * odd y = 0 := by
  have eq (z : FOdd) : odd (fMixed a z) = (even a).1 * odd z := by
    rw [hm, oMixed, ha, Matrix.mul_zero, sub_zero]
  have hz := eq x
  rw [hx, map_zero] at hz
  have ht := congrArg Matrix.transpose hz.symm
  rw [transpose_mul, (ho a).1, Matrix.mul_neg, transpose_zero, neg_eq_zero] at ht
  rw [← hw, eq, ← Matrix.mul_assoc, ht, Matrix.zero_mul]

private lemma tests :
    fMixed A X = 0 ∧ fMixed A Y = 0 ∧ fMixed A (-v 3, 0) = Z ∧
    fMixed B X = 0 ∧ fMixed B (0, v 3) = Y := by
  have hA : A.2.val = 0 := rfl
  have hB : B.2.val = 0 := rfl
  obtain ⟨a,b,c⟩ := testA
  obtain ⟨d,e⟩ := testB
  simp [fMixed, X, Y, Z, hA, hB, a,b,c,d,e, Matrix.mulVec_neg]

private lemma vanish_rot (even : FEven →ₗ[ℂ] OEven)
    (hlie : ∀ a b, even ⁅a, b⁆ =
      ((even a).1 * (even b).1 - (even b).1 * (even a).1,
       (even a).2 * (even b).2 - (even b).2 * (even a).2)) :
    ∀ i j k l, (even (rot i j k l)).2 = 0 := by
  let ρ := (LinearMap.snd ℂ (Mat 8 8) (Mat 4 4)) ∘ₗ even ∘ₗ
    (LinearMap.inl ℂ (So 7) Sl₂)
  have ker (x y : So 7) (hy : ρ y = 0) : ρ ⁅x, y⁆ = 0 := by
    have hh : (⁅x,y⁆, (0 : Sl₂)) = ⁅(x,(0 : Sl₂)), (y,(0 : Sl₂))⁆ := by
      apply Prod.ext
      · rfl
      · exact (lie_zero (0 : Sl₂)).symm
    change (even (⁅x, y⁆, 0)).2 = 0
    change (even (y, 0)).2 = 0 at hy
    rw [hh, hlie]
    simp [hy]
  intro i j k l
  change ρ (plane i j + plane k l) = 0
  rw [map_add, vanish ρ ker, vanish ρ ker, add_zero]

end
end OMA.DisproofHelpers

open OMA.S_mo_111110 OMA.DisproofHelpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_111110.main) := by
  rintro ⟨even, odd, _, hinj, ho, hl, hm, hb, _, _⟩
  have ha : (even A).2 = 0 := vanish_rot even hl 1 3 2 5
  have hB : (even B).2 = 0 := vanish_rot even hl 0 1 2 4
  obtain ⟨ax, ay, az, bx, by'⟩ := tests
  have xy := gram even odd ho hm B hB X Y _ bx by'
  have xz := gram even odd ho hm A ha X Z _ ax az
  have yz := gram even odd ho hm A ha Y Z _ ay az
  apply nonzero
  apply hinj
  rw [map_zero, hm, hb, triple _ _ _ xy xz yz]
