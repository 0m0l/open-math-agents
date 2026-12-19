import OMAStatements.S_mo_405696

open OMA.S_mo_405696 Set Filter
open scoped ContDiff Manifold Topology

namespace OMA.P_mo_405696

universe u u₁ u₂ v

structure SignedPerm where
  perm : Equiv.Perm ℕ
  perm_fin : {n : ℕ | perm n ≠ n}.Finite
  neg : Finset ℕ

lemma SignedPerm.ext {a b : SignedPerm} (hp : a.perm = b.perm) (hn : a.neg = b.neg) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact ⟨hp, hn⟩

lemma mem_map_perm (s : Finset ℕ) (p : Equiv.Perm ℕ) (i : ℕ) :
    i ∈ s.map p.toEmbedding ↔ p⁻¹ i ∈ s := by
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro hi
    exact ⟨p⁻¹ i, hi, by simp⟩

instance : One SignedPerm where
  one := ⟨1, by simp, ∅⟩

instance : Mul SignedPerm where
  mul a b :=
    ⟨a.perm * b.perm,
     (b.perm_fin.union a.perm_fin).subset (fun n hn => by
       simp only [mem_setOf_eq, Equiv.Perm.coe_mul, Function.comp_apply] at hn
       simp only [mem_union, mem_setOf_eq]
       by_cases hb : b.perm n = n
       · right; rwa [hb] at hn
       · left; exact hb),
     symmDiff a.neg (b.neg.map a.perm.toEmbedding)⟩

instance : Inv SignedPerm where
  inv a :=
    ⟨a.perm⁻¹,
     a.perm_fin.subset (fun n hn => by
       simp only [mem_setOf_eq] at hn ⊢
       intro h
       apply hn
       exact (a.perm.symm_apply_eq).mpr h.symm),
     a.neg.map a.perm⁻¹.toEmbedding⟩

instance : Group SignedPerm where
  mul_assoc a b c := by
    apply SignedPerm.ext (mul_assoc _ _ _)
    ext i
    change i ∈ symmDiff (symmDiff a.neg (b.neg.map a.perm.toEmbedding))
        (c.neg.map (a.perm * b.perm).toEmbedding) ↔
      i ∈ symmDiff a.neg ((symmDiff b.neg (c.neg.map b.perm.toEmbedding)).map a.perm.toEmbedding)
    simp only [Finset.mem_symmDiff, mem_map_perm, mul_inv_rev,
      Equiv.Perm.coe_mul, Function.comp_apply]
    tauto
  one_mul a := by
    refine SignedPerm.ext (one_mul a.perm) ?_
    ext i
    change i ∈ symmDiff (∅ : Finset ℕ) (a.neg.map (1 : Equiv.Perm ℕ).toEmbedding) ↔ i ∈ a.neg
    simp [Finset.mem_symmDiff, mem_map_perm]
    rfl
  mul_one a := by
    refine SignedPerm.ext (mul_one a.perm) ?_
    ext i
    change i ∈ symmDiff a.neg ((∅ : Finset ℕ).map a.perm.toEmbedding) ↔ i ∈ a.neg
    simp [Finset.mem_symmDiff]
  inv_mul_cancel a := by
    apply SignedPerm.ext (inv_mul_cancel _)
    ext i
    change i ∈ symmDiff (a.neg.map a.perm⁻¹.toEmbedding) (a.neg.map a.perm⁻¹.toEmbedding) ↔
      i ∈ (∅ : Finset ℕ)
    simp

noncomputable def SignedPerm.toPair (g : SignedPerm) : Finset (ℕ × ℕ) × Finset ℕ :=
  (g.perm_fin.toFinset.image (fun n => (n, g.perm n)), g.neg)

lemma SignedPerm.toPair_injective : Function.Injective SignedPerm.toPair := by
  intro a b h
  have h1 : a.perm_fin.toFinset.image (fun n => (n, a.perm n)) =
      b.perm_fin.toFinset.image (fun n => (n, b.perm n)) := congrArg Prod.fst h
  have h2 : a.neg = b.neg := congrArg Prod.snd h
  apply SignedPerm.ext _ h2
  ext n
  by_cases ha : a.perm n = n
  · by_cases hb : b.perm n = n
    · rw [ha, hb]
    · have hmem : (n, b.perm n) ∈ b.perm_fin.toFinset.image (fun k => (k, b.perm k)) :=
        Finset.mem_image.mpr ⟨n, b.perm_fin.mem_toFinset.mpr hb, rfl⟩
      rw [← h1] at hmem
      rcases Finset.mem_image.mp hmem with ⟨k, hk, hkn⟩
      have hkeq : k = n := congrArg Prod.fst hkn
      subst hkeq
      exact absurd ha (a.perm_fin.mem_toFinset.mp hk)
  · have hmem : (n, a.perm n) ∈ a.perm_fin.toFinset.image (fun k => (k, a.perm k)) :=
      Finset.mem_image.mpr ⟨n, a.perm_fin.mem_toFinset.mpr ha, rfl⟩
    rw [h1] at hmem
    rcases Finset.mem_image.mp hmem with ⟨k, hk, hkn⟩
    have hkeq : k = n := congrArg Prod.fst hkn
    subst hkeq
    exact (congrArg Prod.snd hkn).symm

instance : Countable SignedPerm := SignedPerm.toPair_injective.countable

def SignedPerm.flip (k : ℕ) : SignedPerm :=
  ⟨1, by simp, {k}⟩

def SignedPerm.swap (i j : ℕ) : SignedPerm :=
  ⟨Equiv.swap i j,
   ((Set.finite_singleton j).insert i).subset (fun n hn => by
     by_contra h
     simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
     exact hn (Equiv.swap_apply_of_ne_of_ne h.1 h.2)),
   ∅⟩

def signVal (s : Finset ℕ) (i : ℕ) : ℂ :=
  if i ∈ s then -1 else 1

lemma norm_signVal (s : Finset ℕ) (i : ℕ) : ‖signVal s i‖ = 1 := by
  unfold signVal
  split_ifs <;> simp

lemma signVal_empty (i : ℕ) : signVal ∅ i = 1 := by
  simp [signVal]

lemma signVal_symmDiff (a b : Finset ℕ) (i : ℕ) :
    signVal (symmDiff a b) i = signVal a i * signVal b i := by
  unfold signVal
  simp only [Finset.mem_symmDiff]
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [ha, hb]

lemma signVal_map_perm (s : Finset ℕ) (p : Equiv.Perm ℕ) (i : ℕ) :
    signVal (s.map p.toEmbedding) i = signVal s (p⁻¹ i) := by
  unfold signVal
  simp [mem_map_perm]

abbrev Idx := ULift.{v} (ℕ × ℕ)
noncomputable abbrev L2Prod := lp (fun _ : Idx.{v} => ℂ) 2
noncomputable abbrev L2Nat := lp (fun _ : ℕ => ℂ) 2
noncomputable abbrev Scalar := lp (fun _ : PUnit.{v + 1} => ℂ) 2

def idxEquiv (g₁ g₂ : SignedPerm) : Idx.{v} ≃ Idx.{v} where
  toFun p := ULift.up (g₁.perm⁻¹ p.down.1, g₂.perm⁻¹ p.down.2)
  invFun p := ULift.up (g₁.perm p.down.1, g₂.perm p.down.2)
  left_inv p := by cases p with | up x => cases x; simp
  right_inv p := by cases p with | up x => cases x; simp

def actFun (g₁ g₂ : SignedPerm) (f : L2Prod.{v}) : Idx.{v} → ℂ :=
  fun p => signVal g₁.neg p.down.1 * signVal g₂.neg p.down.2 * f (idxEquiv g₁ g₂ p)

lemma actFun_memLp (g₁ g₂ : SignedPerm) (f : L2Prod.{v}) : Memℓp (actFun g₁ g₂ f) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hf := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have hcomp : Summable (fun p : Idx.{v} => ‖f (idxEquiv g₁ g₂ p)‖ ^ (2 : ENNReal).toReal) :=
    (idxEquiv g₁ g₂).summable_iff.mpr hf
  refine hcomp.congr fun p => ?_
  simp [actFun, norm_signVal]

noncomputable def actVec (g₁ g₂ : SignedPerm) (f : L2Prod.{v}) : L2Prod.{v} :=
  ⟨actFun g₁ g₂ f, actFun_memLp g₁ g₂ f⟩

lemma norm_actVec (g₁ g₂ : SignedPerm) (f : L2Prod.{v}) : ‖actVec g₁ g₂ f‖ = ‖f‖ := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  congr 1
  have h1 : (fun p : Idx.{v} => ‖actVec g₁ g₂ f p‖ ^ (2 : ENNReal).toReal) =
      fun p => ‖f (idxEquiv g₁ g₂ p)‖ ^ (2 : ENNReal).toReal := by
    ext p
    simp [actVec, actFun, norm_signVal]
  rw [h1]
  exact (idxEquiv g₁ g₂).tsum_eq (fun p => ‖f p‖ ^ (2 : ENNReal).toReal)

noncomputable def actLinear (g₁ g₂ : SignedPerm) : L2Prod.{v} →ₗ[ℂ] L2Prod.{v} where
  toFun := actVec g₁ g₂
  map_add' x y := by
    ext p
    change actFun g₁ g₂ (x + y) p = actFun g₁ g₂ x p + actFun g₁ g₂ y p
    simp [actFun, mul_add]
  map_smul' c x := by
    ext p
    change actFun g₁ g₂ (c • x) p = c * actFun g₁ g₂ x p
    simp [actFun]
    ring

lemma continuous_actLinear (g₁ g₂ : SignedPerm) : Continuous (actLinear.{v} g₁ g₂) :=
  ((actLinear.{v} g₁ g₂).mkContinuous 1 (fun x => by
    simp [actLinear, norm_actVec])).continuous

noncomputable def actHom : (ULift.{u₁} SignedPerm × ULift.{u₂} SignedPerm) →* (L2Prod.{v} →ₗ[ℂ] L2Prod.{v}) where
  toFun g := actLinear g.1.down g.2.down
  map_one' := by
    ext f p
    rcases p with ⟨⟨i, j⟩⟩
    change signVal ∅ i * signVal ∅ j * f (ULift.up (i, j)) = f (ULift.up (i, j))
    simp [signVal_empty]
  map_mul' a b := by
    ext f p
    rcases a with ⟨⟨a₁⟩, ⟨a₂⟩⟩
    rcases b with ⟨⟨b₁⟩, ⟨b₂⟩⟩
    rcases p with ⟨⟨i, j⟩⟩
    change signVal (symmDiff a₁.neg (b₁.neg.map a₁.perm.toEmbedding)) i *
        signVal (symmDiff a₂.neg (b₂.neg.map a₂.perm.toEmbedding)) j *
        f (ULift.up ((a₁.perm * b₁.perm)⁻¹ i, (a₂.perm * b₂.perm)⁻¹ j)) =
      signVal a₁.neg i * signVal a₂.neg j *
        (signVal b₁.neg (a₁.perm⁻¹ i) * signVal b₂.neg (a₂.perm⁻¹ j) *
          f (ULift.up (b₁.perm⁻¹ (a₁.perm⁻¹ i), b₂.perm⁻¹ (a₂.perm⁻¹ j))))
    simp only [signVal_symmDiff, signVal_map_perm, mul_inv_rev,
      Equiv.Perm.coe_mul, Function.comp_apply]
    ring

lemma contDiffInCharts_zero_fn {E : RepSpace.{v}} :
    ∀ (n : ℕ) {H : Type*} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H] [Subsingleton H]
      (s : Set H), contDiffInCharts (E := E) n (fun (_ : H) (_ : E) => (0 : E)) s
  | 0, _, _, _, _, _, _ => continuous_const.continuousOn
  | n + 1, _, _, _, _, _, s =>
    ⟨continuous_const.continuousOn, fun _ _ => 0,
     fun _ _ _ _ => by simp [tendsto_const_nhds],
     contDiffInCharts_zero_fn n (s ×ˢ univ)⟩

lemma contDiffInCharts_of_subsingleton {H : Type*} [TopologicalSpace H] [AddCommGroup H]
    [Module ℝ H] [Subsingleton H] {E : RepSpace.{v}} {f : H → E → E}
    (hf : Continuous (Function.uncurry f)) (s : Set H) :
    ∀ n, contDiffInCharts n f s
  | 0 => hf.continuousOn
  | n + 1 =>
    ⟨hf.continuousOn, fun _ _ => 0,
     fun x _ h e => by
       have hzero : (fun t : ℝ => t⁻¹ • (f (x + t • h) e - f x e)) = fun _ => 0 := by
         ext t
         have hx : x + t • h = x := Subsingleton.elim _ _
         rw [hx, sub_self, smul_zero]
       rw [hzero]
       exact tendsto_const_nhds,
     contDiffInCharts_zero_fn n (s ×ˢ univ)⟩

noncomputable def eVec (i j : ℕ) : L2Prod.{v} :=
  lp.single 2 (ULift.up (i, j)) (1 : ℂ)

lemma actVec_flip_left (i : ℕ) (f : L2Prod.{v}) (p : Idx.{v}) :
    actVec (SignedPerm.flip i) 1 f p = (if p.down.1 = i then -1 else 1) * f p := by
  rcases p with ⟨⟨a, b⟩⟩
  change signVal {i} a * signVal ∅ b * f (ULift.up (a, b)) = _
  simp [signVal]

lemma actVec_flip_right (j : ℕ) (f : L2Prod.{v}) (p : Idx.{v}) :
    actVec 1 (SignedPerm.flip j) f p = (if p.down.2 = j then -1 else 1) * f p := by
  rcases p with ⟨⟨a, b⟩⟩
  change signVal ∅ a * signVal {j} b * f (ULift.up (a, b)) = _
  simp [signVal]

lemma proj_entry (i j : ℕ) (f : L2Prod.{v}) :
    let w₁ := (2 : ℂ)⁻¹ • (f - actVec (SignedPerm.flip i) 1 f)
    (2 : ℂ)⁻¹ • (w₁ - actVec 1 (SignedPerm.flip j) w₁) = f (ULift.up (i, j)) • eVec.{v} i j := by
  ext p
  rcases p with ⟨⟨a, b⟩⟩
  simp only [lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    actVec_flip_right, actVec_flip_left, eVec, lp.single_apply, ULift.up_inj, Prod.mk.injEq]
  by_cases ha : a = i <;> by_cases hb : b = j
  · subst ha; subst hb; simp; ring
  · subst ha; simp [hb]
  · subst hb; simp [ha]
  · simp [ha, hb]

lemma actVec_swap_eVec (i j i' j' : ℕ) :
    actVec (SignedPerm.swap i i') (SignedPerm.swap j j') (eVec.{v} i j) = eVec.{v} i' j' := by
  ext p
  rcases p with ⟨⟨a, b⟩⟩
  have h1 : Equiv.swap i i' a = i ↔ a = i' := by
    rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
  have h2 : Equiv.swap j j' b = j ↔ b = j' := by
    rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
  simp [actVec, actFun, SignedPerm.swap, signVal_empty, idxEquiv, eVec,
    lp.single_apply, Pi.single_apply]
  change (if ULift.up (Equiv.swap i i' a, Equiv.swap j j' b) = ULift.up (i, j)
    then (1 : ℂ) else 0) = _
  simp [h1, h2]

noncomputable def projCol0 : L2Prod.{v} →L[ℂ] L2Nat :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun i => f (ULift.up (i, 0)), by
          change Memℓp (fun i => f (ULift.up (i, 0))) 2
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
          have hf := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
          exact hf.comp_injective (fun a b h => by simpa using h)⟩
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }
    1
    (fun f => by
      simp only [one_mul]
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) ?_ (by positivity)
      have hf := (lp.memℓp f).summable hp
      have hinj : Function.Injective (fun i : ℕ => (ULift.up (i, 0) : Idx.{v})) :=
        fun a b h => by simpa using h
      exact (hf.comp_injective hinj).tsum_le_tsum_of_inj (fun i => ULift.up (i, 0)) hinj
        (fun _ _ => by positivity) (fun _ => le_rfl) hf)

noncomputable def projRow0 : L2Prod.{v} →L[ℂ] L2Nat :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun j => f (ULift.up (0, j)), by
          change Memℓp (fun j => f (ULift.up (0, j))) 2
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
          have hf := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
          exact hf.comp_injective (fun a b h => by simpa using h)⟩
      map_add' := fun x y => by ext j; rfl
      map_smul' := fun c x => by ext j; rfl }
    1
    (fun f => by
      simp only [one_mul]
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) ?_ (by positivity)
      have hf := (lp.memℓp f).summable hp
      have hinj : Function.Injective (fun j : ℕ => (ULift.up (0, j) : Idx.{v})) :=
        fun a b h => by simpa using h
      exact (hf.comp_injective hinj).tsum_le_tsum_of_inj (fun j => ULift.up (0, j)) hinj
        (fun _ _ => by positivity) (fun _ => le_rfl) hf)

lemma holder_two : (2 : ENNReal).toReal.HolderConjugate (2 : ENNReal).toReal := by
  simp only [ENNReal.toReal_ofNat]
  exact Real.HolderConjugate.two_two

lemma summable_mul_l2 (u v : L2Nat) : Summable (fun k : ℕ => u k * v k) := by
  refine Summable.of_norm ?_
  simpa only [norm_mul] using lp.summable_mul holder_two u v

lemma norm_tsum_mul_l2 (u v : L2Nat) : ‖∑' k : ℕ, u k * v k‖ ≤ ‖u‖ * ‖v‖ := by
  calc ‖∑' k : ℕ, u k * v k‖
      ≤ ∑' k : ℕ, ‖u k * v k‖ := norm_tsum_le_tsum_norm (by
        simpa only [norm_mul] using lp.summable_mul holder_two u v)
    _ = ∑' k : ℕ, ‖u k‖ * ‖v k‖ := by simp only [norm_mul]
    _ ≤ ‖u‖ * ‖v‖ := lp.tsum_mul_le_mul_norm' holder_two u v

noncomputable def l2Pair : L2Nat →ₗ[ℂ] L2Nat →ₗ[ℂ] ℂ where
  toFun u :=
    { toFun := fun v => ∑' k : ℕ, u k * v k
      map_add' := fun v₁ v₂ => by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_mul_l2 u v₁).tsum_add (summable_mul_l2 u v₂)
      map_smul' := fun c v => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h : (fun k => u k * (c * v k)) = fun k => c * (u k * v k) := by ext k; ring
        rw [h, tsum_mul_left] }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, lp.coeFn_add, Pi.add_apply,
      add_mul]
    exact (summable_mul_l2 u₁ v).tsum_add (summable_mul_l2 u₂ v)
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact tsum_mul_left

lemma continuous_l2Pair : Continuous (fun p : L2Nat × L2Nat => l2Pair p.1 p.2) := by
  have hbd : IsBoundedBilinearMap ℂ (fun p : L2Nat × L2Nat => l2Pair p.1 p.2) :=
    { add_left := fun x₁ x₂ y => by simp [map_add]
      smul_left := fun c x y => by simp [map_smul]
      add_right := fun x y₁ y₂ => by simp [map_add]
      smul_right := fun c x y => by simp [map_smul]
      bound := ⟨1, zero_lt_one, fun x y => by simpa [one_mul, l2Pair] using norm_tsum_mul_l2 x y⟩ }
  exact hbd.continuous

lemma norm_diag_sum (N : ℕ) :
    ‖∑ k ∈ Finset.range N, eVec.{v} k k‖ = Real.sqrt N := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp]
  have hval : ∀ p : Idx.{v},
      (∑ k ∈ Finset.range N, eVec.{v} k k) p =
        if p.down.1 = p.down.2 ∧ p.down.1 < N then (1 : ℂ) else 0 := by
    intro ⟨⟨a, b⟩⟩
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [eVec, lp.single_apply, ULift.up_inj, Prod.mk.injEq]
    by_cases h : a = b ∧ a < N
    · rcases h with ⟨rfl, ha⟩
      simp only [true_and, ha, ↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka
        simp [Ne.symm hka]
      · intro ha'
        exact absurd (Finset.mem_range.mpr ha) ha'
    · simp only [h, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      simp only [Pi.single_apply, ULift.up_inj, Prod.mk.injEq]
      split_ifs with hkab
      · exfalso
        exact h ⟨hkab.1.trans hkab.2.symm, hkab.1 ▸ hkN⟩
      · rfl
  have htsum : (∑' p : Idx.{v}, ‖(∑ k ∈ Finset.range N, eVec.{v} k k) p‖ ^ (2 : ENNReal).toReal) =
      (N : ℝ) := by
    let S : Finset Idx.{v} := (Finset.range N).image (fun k => ULift.up (k, k))
    rw [tsum_eq_sum (s := S)]
    · rw [Finset.sum_image (by intro a _ b _ h; simpa using h)]
      calc ∑ k ∈ Finset.range N,
            ‖(∑ j ∈ Finset.range N, eVec.{v} j j) (ULift.up (k, k))‖ ^ (2 : ENNReal).toReal
          = ∑ k ∈ Finset.range N, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [hval]
            simp [Finset.mem_range.mp hk]
        _ = (N : ℝ) := by simp
    · intro p hp
      rw [hval]
      split_ifs with h
      · exfalso
        apply hp
        exact Finset.mem_image.mpr ⟨p.down.1, Finset.mem_range.mpr h.2, by
          rcases p with ⟨⟨a, b⟩⟩; exact congrArg ULift.up (Prod.ext rfl h.1)⟩
      · simp
  rw [htsum, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_405696.main.{u₁, u₂, v}) := by
  intro hmain
  let G₁ := ULift.{u₁} SignedPerm
  let G₂ := ULift.{u₂} SignedPerm
  let : TopologicalSpace G₁ := ⊥
  let : TopologicalSpace G₂ := ⊥
  have : DiscreteTopology G₁ := ⟨rfl⟩
  have : DiscreteTopology G₂ := ⟨rfl⟩
  let H₀ := EuclideanSpace ℝ (Fin 0)
  let : Unique H₀ := ⟨⟨0⟩, fun x => by ext i; exact Fin.elim0 i⟩
  let : ChartedSpace H₀ G₁ := ChartedSpace.ofDiscreteTopology
  let : ChartedSpace H₀ G₂ := ChartedSpace.ofDiscreteTopology
  have : IsManifold (𝓘(ℝ, H₀)) ∞ G₁ := IsManifold.of_discreteTopology ∞
  have : IsManifold (𝓘(ℝ, H₀)) ∞ G₂ := IsManifold.of_discreteTopology ∞
  have : ContMDiffMul (𝓘(ℝ, H₀)) ∞ G₁ := ⟨contMDiff_of_discreteTopology⟩
  have : ContMDiffMul (𝓘(ℝ, H₀)) ∞ G₂ := ⟨contMDiff_of_discreteTopology⟩
  have : LieGroup (𝓘(ℝ, H₀)) ∞ G₁ := ⟨contMDiff_of_discreteTopology⟩
  have : LieGroup (𝓘(ℝ, H₀)) ∞ G₂ := ⟨contMDiff_of_discreteTopology⟩
  have : Subsingleton (ModelProd H₀ H₀) := inferInstanceAs (Subsingleton (H₀ × H₀))
  have hlcV : LocallyConvexSpace ℝ L2Prod.{v} := (norm_withSeminorms ℝ L2Prod.{v}).toLocallyConvexSpace
  have hlcW : LocallyConvexSpace ℝ Scalar.{v} := (norm_withSeminorms ℝ Scalar.{v}).toLocallyConvexSpace
  let ρ : SmoothRep (G₁ × G₂) (ModelProd H₀ H₀)
      { carrier := L2Prod.{v}, locallyConvexSpace := hlcV } :=
    { action := actHom.{u₁, u₂, v}
      smooth := fun g n => by
        refine contDiffInCharts_of_subsingleton ?_ _ n
        have hconst : Function.uncurry (fun x e =>
            actHom.{u₁, u₂, v} ((chartAt (ModelProd H₀ H₀) g).symm x) e) =
            fun p : ModelProd H₀ H₀ × L2Prod.{v} =>
              actLinear.{v} ((chartAt (ModelProd H₀ H₀) g).symm (0 : ModelProd H₀ H₀)).1.down
                ((chartAt (ModelProd H₀ H₀) g).symm (0 : ModelProd H₀ H₀)).2.down p.2 := by
          ext ⟨x, e⟩
          have hx : x = 0 := Subsingleton.elim x 0
          simp [Function.uncurry, hx, actHom]
        rw [hconst]
        exact (continuous_actLinear.{v} _ _).comp continuous_snd }
  have hρ_irr : ρ.Irreducible := by
    refine ⟨⟨⟨eVec.{v} 0 0, 0, fun h => ?_⟩⟩, ?_⟩
    · have := congrArg (fun g : L2Prod.{v} => g (ULift.up (0, 0))) h
      simp [eVec, lp.single_apply, Pi.single_apply] at this
    · intro S hS_closed hS_inv
      by_cases hbot : S = ⊥
      · left; exact hbot
      · right
        rw [eq_top_iff]
        have hex : ∃ f ∈ S, f ≠ 0 := by
          by_contra h
          push_neg at h
          apply hbot
          ext f
          simp only [Submodule.mem_bot]
          exact ⟨h f, fun hf => hf ▸ S.zero_mem⟩
        rcases hex with ⟨f, hfS, hf0⟩
        have hexp : ∃ p : Idx.{v}, f p ≠ 0 := by
          by_contra h
          push_neg at h
          apply hf0
          ext p
          exact h p
        rcases hexp with ⟨⟨⟨i, j⟩⟩, hfij⟩
        have hw₁ : (2 : ℂ)⁻¹ • (f - actVec (SignedPerm.flip i) 1 f) ∈ S :=
          S.smul_mem _ (S.sub_mem hfS (hS_inv (ULift.up (SignedPerm.flip i), 1) f hfS))
        have hw₂ : (2 : ℂ)⁻¹ • (((2 : ℂ)⁻¹ • (f - actVec (SignedPerm.flip i) 1 f)) -
            actVec 1 (SignedPerm.flip j)
              ((2 : ℂ)⁻¹ • (f - actVec (SignedPerm.flip i) 1 f))) ∈ S :=
          S.smul_mem _ (S.sub_mem hw₁ (hS_inv (1, ULift.up (SignedPerm.flip j)) _ hw₁))
        rw [proj_entry i j f] at hw₂
        have heij : eVec.{v} i j ∈ S := by
          have := S.smul_mem (f (ULift.up (i, j)))⁻¹ hw₂
          rwa [smul_smul, inv_mul_cancel₀ hfij, one_smul] at this
        have hall : ∀ i' j' : ℕ, eVec.{v} i' j' ∈ S := fun i' j' => by
          have hmem := hS_inv (ULift.up (SignedPerm.swap i i'),
            ULift.up (SignedPerm.swap j j')) _ heij
          simpa [ρ, actHom, actLinear, actVec_swap_eVec] using hmem
        intro g _
        have hsum : HasSum (fun p : Idx.{v} => lp.single 2 p (g p)) g :=
          lp.hasSum_single (by norm_num) g
        refine hS_closed.mem_of_tendsto hsum (Eventually.of_forall fun t => ?_)
        refine S.sum_mem fun p _ => ?_
        have hsp : lp.single 2 p (g p) = g p • eVec.{v} p.down.1 p.down.2 := by
          ext q
          rcases p with ⟨⟨a, b⟩⟩
          simp [eVec, lp.single_apply, Pi.single_apply]
        rw [hsp]
        exact S.smul_mem _ (hall p.down.1 p.down.2)
  rcases hmain G₁ G₂ { carrier := L2Prod.{v}, locallyConvexSpace := hlcV } ρ hρ_irr with
    ⟨E₁, E₂, ρ₁, ρ₂, b, _, _, hproj, hequiv⟩
  have hb_ne : ∃ x₀ : E₁, ∃ y₀ : E₂, b x₀ y₀ ≠ 0 := by
    by_contra h
    push_neg at h
    rcases hproj.2 { carrier := Scalar.{v}, locallyConvexSpace := hlcW } 0 continuous_const with ⟨L, _, hL_uniq⟩
    let L₁ : L2Prod.{v} →L[ℂ] Scalar.{v} :=
      LinearMap.mkContinuous
        { toFun := fun f => lp.single 2 PUnit.unit (f (ULift.up (0, 0)))
          map_add' := fun x y => by ext u; simp [lp.single_apply]
          map_smul' := fun c x => by ext u; simp [lp.single_apply] }
        1
        (fun f => by
          simp only [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
          rw [lp.norm_single (by norm_num)]
          exact lp.norm_apply_le_norm (by norm_num) f (ULift.up (0, 0)))
    have hL₁_eq : L₁ = L := hL_uniq L₁ (fun x y => by simp [h x y])
    have h0_eq : (0 : L2Prod.{v} →L[ℂ] Scalar.{v}) = L :=
      hL_uniq 0 (fun x y => by simp)
    have h10 : L₁ (eVec.{v} 0 0) = 0 := by
      rw [hL₁_eq, ← h0_eq]; rfl
    have := congrArg (fun g : Scalar.{v} => g PUnit.unit) h10
    simp [L₁, eVec, lp.single_apply, Pi.single_apply] at this
  rcases hb_ne with ⟨x₀, y₀, hxy0⟩
  have hexij : ∃ p : Idx.{v}, (b x₀ y₀) p ≠ 0 := by
    by_contra h
    push_neg at h
    apply hxy0
    ext p
    exact h p
  rcases hexij with ⟨⟨⟨i₀, j₀⟩⟩, hα⟩
  let α : ℂ := (b x₀ y₀) (ULift.up (i₀, j₀))
  let x_base : E₁ := α⁻¹ • ((2 : ℂ)⁻¹ • (x₀ - ρ₁.action (ULift.up (SignedPerm.flip i₀)) x₀))
  let y_base : E₂ := (2 : ℂ)⁻¹ • (y₀ - ρ₂.action (ULift.up (SignedPerm.flip j₀)) y₀)
  have hb_base : b x_base y_base = eVec.{v} i₀ j₀ := by
    have hstep1 : b ((2 : ℂ)⁻¹ • (x₀ - ρ₁.action (ULift.up (SignedPerm.flip i₀)) x₀)) y₀ =
        (2 : ℂ)⁻¹ • (b x₀ y₀ - actVec (SignedPerm.flip i₀) 1 (b x₀ y₀)) := by
      have h1 := hequiv (ULift.up (SignedPerm.flip i₀)) 1 x₀ y₀
      simp only [map_one, Module.End.one_apply] at h1
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply]
      rw [← h1]
      rfl
    have hstep2 : b ((2 : ℂ)⁻¹ • (x₀ - ρ₁.action (ULift.up (SignedPerm.flip i₀)) x₀)) y_base =
        α • eVec.{v} i₀ j₀ := by
      let u := (2 : ℂ)⁻¹ • (x₀ - ρ₁.action (ULift.up (SignedPerm.flip i₀)) x₀)
      have h2 := hequiv 1 (ULift.up (SignedPerm.flip j₀)) u y₀
      simp only [map_one, Module.End.one_apply] at h2
      change b u ((2 : ℂ)⁻¹ • (y₀ - ρ₂.action (ULift.up (SignedPerm.flip j₀)) y₀)) = _
      simp only [map_smul, map_sub]
      rw [← h2]
      change (2 : ℂ)⁻¹ • (b u y₀ - actVec 1 (SignedPerm.flip j₀) (b u y₀)) = _
      rw [hstep1]
      exact proj_entry i₀ j₀ (b x₀ y₀)
    have hstep3 : b x_base y_base =
        α⁻¹ • b ((2 : ℂ)⁻¹ • (x₀ - ρ₁.action (ULift.up (SignedPerm.flip i₀)) x₀)) y_base := by
      simp only [x_base, map_smul, LinearMap.smul_apply]
    rw [hstep3, hstep2, smul_smul, inv_mul_cancel₀ hα, one_smul]
  let x : ℕ → E₁ := fun k => ρ₁.action (ULift.up (SignedPerm.swap i₀ k)) x_base
  let y : ℕ → E₂ := fun k => ρ₂.action (ULift.up (SignedPerm.swap j₀ k)) y_base
  have hb_xy : ∀ i j : ℕ, b (x i) (y j) = eVec.{v} i j := fun i j => by
    have h := hequiv (ULift.up (SignedPerm.swap i₀ i))
      (ULift.up (SignedPerm.swap j₀ j)) x_base y_base
    rw [← h]
    change actVec (SignedPerm.swap i₀ i) (SignedPerm.swap j₀ j) (b x_base y_base) = _
    rw [hb_base]
    exact actVec_swap_eVec i₀ j₀ i j
  let φ₁ : E₁ →ₗ[ℂ] L2Nat :=
    projCol0.{v}.toLinearMap.comp (b.flip (y 0))
  let φ₂ : E₂ →ₗ[ℂ] L2Nat :=
    projRow0.{v}.toLinearMap.comp (b (x 0))
  have hφ₁_cont : Continuous φ₁ := by
    have h1 : Continuous (fun u : E₁ => b u (y 0)) :=
      hproj.1.comp (continuous_id.prodMk continuous_const)
    exact projCol0.{v}.continuous.comp h1
  have hφ₂_cont : Continuous φ₂ := by
    have h2 : Continuous (fun w : E₂ => b (x 0) w) :=
      hproj.1.comp (continuous_const.prodMk continuous_id)
    exact projRow0.{v}.continuous.comp h2
  let toScalar : ℂ →L[ℂ] Scalar.{v} :=
    lp.singleContinuousLinearMap (𝕜 := ℂ) (p := 2) (E := fun _ : PUnit.{v + 1} => ℂ) PUnit.unit
  let c : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] Scalar.{v} :=
    { toFun := fun u =>
        { toFun := fun w => toScalar (l2Pair (φ₁ u) (φ₂ w))
          map_add' := fun w₁ w₂ => by simp [map_add]
          map_smul' := fun r w => by simp only [RingHom.id_apply, map_smul] }
      map_add' := fun u₁ u₂ => LinearMap.ext fun w => by simp [map_add]
      map_smul' := fun r u => LinearMap.ext fun w => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          map_smul] }
  have hc_cont : Continuous (fun p : E₁ × E₂ => c p.1 p.2) := by
    have hpair : Continuous (fun p : E₁ × E₂ => l2Pair (φ₁ p.1) (φ₂ p.2)) :=
      continuous_l2Pair.comp (hφ₁_cont.prodMap hφ₂_cont)
    exact toScalar.continuous.comp hpair
  rcases hproj.2 { carrier := Scalar.{v}, locallyConvexSpace := hlcW } c hc_cont with ⟨L, hL, _⟩
  have hL_diag : ∀ k : ℕ, L (eVec.{v} k k) = lp.single 2 PUnit.unit (1 : ℂ) := by
    intro k
    rw [← hb_xy k k, hL (x k) (y k)]
    change toScalar (l2Pair (φ₁ (x k)) (φ₂ (y k))) = toScalar 1
    congr 1
    have hφ₁k : φ₁ (x k) = lp.single 2 k (1 : ℂ) := by
      ext i
      change (b (x k) (y 0)) (ULift.up (i, 0)) = _
      rw [hb_xy k 0]
      simp [eVec, lp.single_apply, Pi.single_apply]
    have hφ₂k : φ₂ (y k) = lp.single 2 k (1 : ℂ) := by
      ext j
      change (b (x 0) (y k)) (ULift.up (0, j)) = _
      rw [hb_xy 0 k]
      simp [eVec, lp.single_apply, Pi.single_apply]
    rw [hφ₁k, hφ₂k]
    simp only [l2Pair, LinearMap.coe_mk, AddHom.coe_mk]
    rw [tsum_eq_single k]
    · simp [lp.single_apply]
    · intro m hm
      simp [lp.single_apply, hm]
  let M : ℕ := Nat.ceil ‖L‖ + 1
  let N : ℕ := M ^ 2
  have hbound := L.le_opNorm (∑ k ∈ Finset.range N, eVec.{v} k k)
  rw [map_sum] at hbound
  have hsumL : ∑ k ∈ Finset.range N, L (eVec.{v} k k) =
      (N : ℂ) • lp.single 2 PUnit.unit (1 : ℂ) := by
    calc ∑ k ∈ Finset.range N, L (eVec.{v} k k)
        = ∑ _k ∈ Finset.range N, lp.single 2 PUnit.unit (1 : ℂ) :=
          Finset.sum_congr rfl fun k _ => hL_diag k
      _ = (N : ℂ) • lp.single 2 PUnit.unit (1 : ℂ) := by
          rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  rw [hsumL, norm_smul, lp.norm_single (by norm_num), norm_one, mul_one, Complex.norm_natCast,
    norm_diag_sum N] at hbound
  have hsqrt : Real.sqrt (N : ℝ) = (M : ℝ) := by
    simp only [N, Nat.cast_pow]
    exact Real.sqrt_sq (Nat.cast_nonneg M)
  rw [hsqrt] at hbound
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hN_eq : (N : ℝ) = (M : ℝ) * (M : ℝ) := by
    simp [N, sq]
  rw [hN_eq] at hbound
  have hle : (M : ℝ) ≤ ‖L‖ := le_of_mul_le_mul_right hbound hMpos
  have hceil : ‖L‖ ≤ (Nat.ceil ‖L‖ : ℝ) := Nat.le_ceil ‖L‖
  have hMgt : (Nat.ceil ‖L‖ : ℝ) < (M : ℝ) := by
    simp [M]
  linarith

end OMA.P_mo_405696

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405696.main) :=
  OMA.P_mo_405696.disproof_aux
