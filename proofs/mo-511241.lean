import OMAStatements.S_mo_511241
import Mathlib

-- Problem: mo-511241
-- Upstream: https://mathoverflow.net/questions/511241
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_511241
open OMA.S_mo_511241 MvPolynomial Filter Topology
variable {n : ℕ}
noncomputable def two : ℂˣ := Units.mk0 2 (by norm_num)

lemma inj {a b : ℤ} (h : (two : ℂ) ^ a = (two : ℂ) ^ b) : a = b := by
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  simpa [two, norm_zpow] using congrArg norm h

lemma weights {w : ℤ} {f : MvPolynomial (Fin (n+1)) ℂ} :
    f ∈ equivariantPoly n w ↔ ∀ d ∈ f.support, ((d.sum (fun _ => id) : ℕ) : ℤ) = w := by
  classical
  constructor
  · intro h d hd
    have e : (∑ b ∈ f.support, monomial b ((two : ℂ) ^ b.sum (fun _ => id) * coeff b f)) =
        (two : ℂ) ^ w • f := by
      apply MvPolynomial.funext
      intro y
      rw [Algebra.smul_def, map_mul, algebraMap_eq, eval_C, ← h two y, eval_eq (gmAction _ _ _), map_sum]
      apply Finset.sum_congr rfl
      intro b _
      simp only [eval_monomial, Finsupp.prod, Finsupp.sum, gmAction, Pi.smul_apply,
        smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, id_eq]
      ring
    have c := congrArg (coeff d) e
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', hd, if_true, coeff_smul,
      smul_eq_mul] at c
    apply inj
    rw [zpow_natCast]
    exact mul_right_cancel₀ (mem_support_iff.mp hd) c
  · intro h t y
    rw [eval_eq, eval_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [← h b hb, zpow_natCast]
    simp only [gmAction, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finsupp.sum, id_eq, Finset.prod_pow_eq_pow_sum]
    ring

lemma negpoly {w : ℤ} (hw : w < 0) : equivariantPoly n w = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  change f = 0
  ext d
  rw [coeff_zero]
  by_contra h
  have := weights.mp hf d (mem_support_iff.mpr h)
  omega

lemma dim (n k : ℕ) : Module.finrank ℂ (equivariantPoly n k) = (k+n).choose n := by
  classical
  let D := {d : Fin (n+1) →₀ ℕ // d.sum (fun _ => id) = k}
  let e : Sym (Fin (n+1)) k ≃ D := Sym.equivNatSum _ _
  let _ : Fintype D := Fintype.ofEquiv _ e
  let L : equivariantPoly n k →ₗ[ℂ] (D → ℂ) :=
    { toFun := fun f d => coeff d.val f.val
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have bij : Function.Bijective L := by
    constructor
    · intro f g h
      apply Subtype.ext
      ext d
      by_cases hd : d.sum (fun _ => id) = k
      · exact congrFun h (⟨d,hd⟩ : D)
      have z (p : equivariantPoly n k) : coeff d p.val = 0 := by
        by_contra hn
        exact hd (Int.ofNat_inj.mp (weights.mp p.property d (mem_support_iff.mpr hn)))
      rw [z f, z g]
    · intro g
      let p := ∑ d : D, monomial d.val (g d)
      have hp : p ∈ equivariantPoly n k := by
        apply weights.mpr
        intro b hb
        by_contra hn
        apply mem_support_iff.mp hb
        unfold p
        rw [coeff_sum]
        apply Finset.sum_eq_zero
        intro d _
        rw [coeff_monomial, if_neg]
        intro he
        subst b
        exact hn (congrArg Nat.cast d.property)
      refine ⟨⟨p,hp⟩, ?_⟩
      funext d
      change coeff d.val p = g d
      simp [p, coeff_sum, coeff_monomial, Subtype.val_inj]
      exact Finset.sum_ite_eq' _ d g |>.trans (if_pos (Finset.mem_univ _))
  rw [(LinearEquiv.ofBijective L bij).finrank_eq, Module.finrank_pi, ← Fintype.card_congr e,
    Sym.card_sym_eq_choose, Fintype.card_fin, show n+1+k-1 = k+n by omega,
    ← Nat.choose_symm (show k ≤ k+n by omega), Nat.add_sub_cancel_left]

noncomputable def sg (S : Finset (Fin (n+1))) (i : Fin (n+1)) : ℂ :=
  (-1) ^ (S.filter (· < i)).card

lemma signs {S : Finset (Fin (n+1))} {i j : Fin (n+1)} (hi : i ∉ S) (hj : j ∉ S)
    (hne : i ≠ j) :
    sg S i * sg (insert i S) j = -(sg S j * sg (insert j S) i) := by
  rcases lt_or_gt_of_ne hne with h | h
  · simp [sg, Finset.filter_insert, h, h.not_gt, Finset.card_insert_of_notMem
      (show i ∉ S.filter (· < j) by simp [hi]), pow_succ, mul_comm]
  · simp [sg, Finset.filter_insert, h, h.not_gt, Finset.card_insert_of_notMem
      (show j ∉ S.filter (· < i) by simp [hj]), pow_succ, mul_comm]

lemma sq (S : Finset (Fin (n+1))) (i : Fin (n+1)) : sg S i * sg S i = 1 := by
  simp [sg, ← mul_pow]

variable (x : Fin (n+1) → ℂ)
noncomputable def cf (S : Finset (Fin (n+1))) (i : Fin (n+1)) :=
  if i ∈ S then 0 else sg S i * x i

lemma diff (v : Finset (Fin (n+1)) → ℂ) (S) :
    koszulDiff n x v S = ∑ i, cf x S i * v (insert i S) := by
  simp [koszulDiff, cf, sg, ite_mul]

lemma square : (koszulDiff n x).comp (koszulDiff n x) = 0 := by
  apply LinearMap.ext
  intro v
  funext S
  change koszulDiff n x (koszulDiff n x v) S = 0
  simp only [diff, Finset.mul_sum]
  refine (mul_eq_zero.mp ?_).resolve_left (show (2 : ℂ) ≠ 0 by norm_num)
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : i = j
  · subst j; simp [cf]
  by_cases hi : i ∈ S
  · simp [cf, hi]
  by_cases hj : j ∈ S
  · simp [cf, hj]
  simp only [cf, Finset.mem_insert, hi, hj, h, Ne.symm h, or_self, if_false,
    Finset.insert_comm j i]
  linear_combination x i * x j * v (insert i (insert j S)) * signs hi hj h

lemma hom (i : Fin (n+1)) (hi : x i ≠ 0) :
    ∃ h : (Finset (Fin (n+1)) → ℂ) →ₗ[ℂ] (Finset (Fin (n+1)) → ℂ),
      (koszulDiff n x).comp h + h.comp (koszulDiff n x) = LinearMap.id := by
  let H : (Finset (Fin (n+1)) → ℂ) →ₗ[ℂ] (Finset (Fin (n+1)) → ℂ) :=
    { toFun := fun v S => if i ∈ S then sg (S.erase i) i / x i * v (S.erase i) else 0
      map_add' := by intros; funext S; simp; split <;> ring
      map_smul' := by intros; funext S; simp; split <;> ring }
  refine ⟨H, LinearMap.ext fun v => ?_⟩
  funext S
  change koszulDiff n x (H v) S + H (koszulDiff n x v) S = v S
  by_cases hs : i ∈ S
  · obtain ⟨T,ht,rfl⟩ : ∃ T : Finset (Fin (n+1)), i ∉ T ∧ S = insert i T :=
      ⟨S.erase i, Finset.notMem_erase _ _, (Finset.insert_erase hs).symm⟩
    rw [diff]
    simp only [H, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_insert_self, if_true,
      Finset.erase_insert ht, diff, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single i]
    · simp [cf, ht]
      field_simp
      simp [pow_two, sq]
    · intro j _ hj
      simp only [Finset.mem_insert, hj, hj.symm, true_or, or_true, false_or, if_true,
        Finset.erase_insert_of_ne hj, Finset.erase_insert ht, cf]
      by_cases hjt : j ∈ T
      · simp [hjt]
      simp only [hjt, if_false]
      have e : sg (insert i T) j * sg (insert j T) i = -(sg T i * sg T j) := by
        rcases lt_or_gt_of_ne hj with h | h
        · simp [sg, Finset.filter_insert, h, h.not_gt, hjt, pow_succ, mul_comm]
        · simp [sg, Finset.filter_insert, h, h.not_gt, ht, pow_succ, mul_comm]
      linear_combination x j / x i * v (insert j T) * e
    · simp
  · simp only [diff, H, LinearMap.coe_mk, AddHom.coe_mk, hs, if_false, add_zero]
    rw [Finset.sum_eq_single i]
    · simp [cf, hs]
      field_simp
      simp [pow_two, sq]
    · intro j _ hj
      simp [hj.symm, hs]
    · simp

lemma fixed (a : ℤ) (ha : a ≠ 0) : fixedLocus n a = {0} := by
  ext y
  constructor
  · intro h
    have e := h two
    rw [onePSAction, gmAction, Units.val_zpow_eq_zpow_val] at e
    have z : ((two : ℂ)^a - 1) • y = 0 := by rw [sub_smul, e, one_smul, sub_self]
    exact (smul_eq_zero.mp z).resolve_left fun he => ha (inj (by rw [zpow_zero, sub_eq_zero.mp he]))
  · rintro rfl t
    simp [onePSAction, gmAction]

lemma lim (a : ℤ) (ha : 0 < a) :
    Tendsto (fun t : ℂ => t ^ a) (𝓝[≠] 0) (𝓝 0) := by
  lift a to ℕ using ha.le
  simp only [zpow_natCast]
  simpa [zero_pow (show a ≠ 0 by omega)] using
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (α := ℂ) (x := 𝓝 0) |>.pow a)
      (s := ({0} : Set ℂ)ᶜ))

lemma pos (a : ℤ) (ha : 0 < a) : contractingLocus n a 0 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  simpa [contractingLocus] using (lim a ha).smul (tendsto_const_nhds (x := y))

lemma neg (a : ℤ) (ha : a < 0) : contractingLocus n a 0 = {0} := by
  ext y
  constructor
  · intro h
    have e := (lim (-a) (by omega)).smul (show Tendsto (fun t : ℂ => t ^ a • y)
      (𝓝[≠] 0) (𝓝 0) from h)
    rw [zero_smul] at e
    change y = 0
    refine tendsto_nhds_unique (tendsto_const_nhds (f := 𝓝[≠] (0 : ℂ))) ?_
    apply e.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_smul, ← zpow_add₀ (show t ≠ 0 from ht), neg_add_cancel, zpow_zero, one_smul]
  · rintro rfl
    simp [contractingLocus]

lemma slope (a : ℤ) (ha : a ≠ 0) (c : ℤ) :
    hilbertMumfordSlope a c = if a < 0 then (c : ℚ) else -c := by
  unfold hilbertMumfordSlope
  split
  · next h => rw [abs_of_neg (show (a : ℚ) < 0 by exact_mod_cast h)]; push_cast; field_simp
  · next h => rw [abs_of_nonneg (show (0 : ℚ) ≤ a by exact_mod_cast le_of_not_gt h)]; push_cast; field_simp

lemma unstable : unstableLocus n 1 = {0} := by
  ext y
  constructor
  · rintro ⟨a,ha,⟨z,hz,hy⟩,hp⟩
    rw [fixed a ha, Set.mem_singleton_iff] at hz
    subst z
    rw [slope a ha] at hp
    split at hp
    · next h => rwa [neg a h] at hy
    · norm_num at hp
  · intro hy
    refine ⟨-1, by decide, ⟨0, ?_, ?_⟩, by norm_num [hilbertMumfordSlope]⟩
    · rw [fixed _ (by decide)]; rfl
    · rwa [neg _ (by decide)]

lemma allunstable : unstableLocus n (-1) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  refine ⟨1, by decide, ⟨0, ?_, ?_⟩, by norm_num [hilbertMumfordSlope]⟩
  · rw [fixed _ (by decide)]; rfl
  · rw [pos _ (by decide)]; trivial

lemma coord (hy : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra! h
  exact hy (_root_.funext h)

end OMA.Aux_mo_511241
open OMA.S_mo_511241 OMA.Aux_mo_511241 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_511241.main := by
  intro n
  have ss : semistableLocus n 1 = ({0} : Set (Fin (n+1) → ℂ))ᶜ := by
    rw [semistableLocus, unstable]
  have se : semistableLocus n (-1) = ∅ := by
    rw [semistableLocus, allunstable, Set.compl_univ]
  refine ⟨fixed, ?_, pos, neg, ⟨?_, ?_, ?_, unstable, ss, ?_⟩,
    ⟨?_, ?_, ?_, allunstable, se, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨square, ?_, ?_⟩, ?_⟩
  · intro a c z w
    constructor
    · intro h
      apply inj
      simpa [linearizedAction, Units.val_zpow_eq_zpow_val, zpow_mul] using (h two 1).symm
    · rintro rfl t y
      simp [linearizedAction, Units.val_zpow_eq_zpow_val, zpow_mul]
  · norm_num [hilbertMumfordSlope]
  · norm_num [hilbertMumfordSlope]
  · intro a ha
    rw [slope a ha]
    split <;> norm_num [hilbertMumfordSlope]
  · rw [ss]
    ext y
    change _ ↔ y ≠ 0
    constructor
    · rintro ⟨m,f,hm,hf,hn⟩ rfl
      have e := hf two 0
      rw [gmAction, smul_zero, mul_one] at e
      have h : (m : ℤ) = 0 := by
        apply inj
        rw [zpow_zero]
        exact mul_right_cancel₀ hn (by rw [one_mul, ← e])
      omega
    · intro hy
      obtain ⟨i,hi⟩ := coord y hy
      refine ⟨1, X i, by decide, ?_, by simpa using hi⟩
      intro t z
      simp [gmAction]
  · norm_num [hilbertMumfordSlope]
  · norm_num [hilbertMumfordSlope]
  · intro a ha
    rw [slope a ha]
    split <;> norm_num [hilbertMumfordSlope]
  · rw [se]
    apply Set.eq_empty_of_forall_notMem
    rintro y ⟨m,f,hm,hf,hn⟩
    rw [negpoly (by simp [hm]), Submodule.mem_bot] at hf
    simp [hf] at hn
  · intro t
    rw [normalActionMap, LinearMap.det_smul]
    rw [show (n : ℤ) + 1 = ((n+1 : ℕ) : ℤ) by omega, zpow_neg, zpow_neg, zpow_natCast]
    simp
  · ext a
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  · simp [Int.card_Ico]
  · rw [ss]
    intro x hx
    obtain ⟨i,hi⟩ := coord x hx
    exact hom x i hi
  · apply LinearMap.ext
    intro v
    funext S
    simp [koszulDiff]
  · intro i j
    refine ⟨fun h => negpoly (by omega), ?_, ?_⟩
    · rintro rfl
      rw [sub_self]
      simpa using dim n 0
    · intro h
      rw [← Nat.cast_sub h, dim]
