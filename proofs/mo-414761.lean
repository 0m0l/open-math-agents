import OMAStatements.S_mo_414761

open OMA.S_mo_414761 UniformSpace Filter
open scoped Topology BigOperators Matrix
namespace OMA414761

section
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField (Padic p) (PadicAlgCl p))

noncomputable def padicInTame : Padic p →+* tameField p :=
  (algebraMap (Padic p) (PadicAlgCl p)).codRestrict _ (fun x => IntermediateField.algebraMap_mem _ x)
lemma padic_fixed (g : TameGalois p K) (x : Padic p) : g (padicInTame p x) = padicInTame p x := by
  let t : tameBase p K := ⟨padicInTame p x, K.algebraMap_mem x⟩
  exact g.commutes t
noncomputable instance : Algebra (Padic p) (tameField p) := (padicInTame p).toAlgebra
noncomputable def actAlg (g : TameGalois p K) : tameField p ≃ₐ[Padic p] tameField p :=
  {g.toRingEquiv with commutes' := padic_fixed p K g}
noncomputable def inclAlg : tameField p →ₐ[Padic p] PadicAlgCl p :=
  {(tameField p).subtype with commutes' := fun _ => rfl}
lemma act_norm (g : TameGalois p K) (x : tameField p) : ‖g x‖ = ‖x‖ := by
  change ‖inclAlg p (actAlg p K g x)‖ = ‖inclAlg p x‖
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  unfold spectralNorm
  rw [minpoly.algHom_eq (inclAlg p) (inclAlg p).injective,
    minpoly.algHom_eq (inclAlg p) (inclAlg p).injective, minpoly.algEquiv_eq]
lemma act_isometry (g : TameGalois p K) : Isometry (g : tameField p → tameField p) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, act_norm]
noncomputable def actRing (g : TameGalois p K) : TameCompletion p →+* TameCompletion p :=
  Completion.mapRingHom (g : tameField p →+* tameField p) (act_isometry p K g).continuous
lemma actRing_eq (g : TameGalois p K) : ⇑(actRing p K g) = tameAction p K g := rfl
lemma actRing_coe (g : TameGalois p K) (x : tameField p) :
    actRing p K g (x : TameCompletion p) = (g x : tameField p) := by
  rw [actRing_eq, tameAction, Completion.map_coe (act_isometry p K g).uniformContinuous]
lemma actRing_mul (g h : TameGalois p K) (x : TameCompletion p) :
    actRing p K (g * h) x = actRing p K g (actRing p K h x) :=
  (congrFun (Completion.map_comp (act_isometry p K g).uniformContinuous
    (act_isometry p K h).uniformContinuous) x).symm
lemma actRing_isometry (g : TameGalois p K) : Isometry (actRing p K g) :=
  (act_isometry p K g).completion_map
lemma actRing_norm (g : TameGalois p K) (x : TameCompletion p) : ‖actRing p K g x‖ = ‖x‖ := by
  simpa only [map_zero, dist_zero_right] using (actRing_isometry p K g).dist_eq x 0
@[simp] lemma actRing_one (x : TameCompletion p) : actRing p K 1 x = x := by
  change Completion.map id x = x
  rw [Completion.map_id]; rfl
instance : IsUltrametricDist (tameField p) := IsUltrametricDist.subtype _
instance : IsUltrametricDist (TameCompletion p) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  induction x using Completion.induction_on with
  | hp => exact isClosed_le ((continuous_id.add continuous_const).norm) (continuous_norm.max continuous_const)
  | ih x =>
    induction y using Completion.induction_on with
    | hp => exact isClosed_le ((continuous_const.add continuous_id).norm) (continuous_const.max continuous_norm)
    | ih y => simpa only [← Completion.coe_add, Completion.norm_coe] using
        IsUltrametricDist.norm_add_le_max x y
lemma alg_tame : Algebra.IsIntegral (tameBase p K) (tameField p) := by
  let f : Padic p →+* tameBase p K := (padicInTame p).codRestrict _ (fun x => K.algebraMap_mem x)
  let _ : Algebra (Padic p) (tameBase p K) := f.toAlgebra
  haveI : IsScalarTower (Padic p) (tameBase p K) (tameField p) := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.IsIntegral (Padic p) (tameField p) := ⟨fun x =>
    (isIntegral_algHom_iff (inclAlg p) (inclAlg p).injective).mp (Algebra.IsIntegral.isIntegral _)⟩
  exact ⟨fun x => (Algebra.IsIntegral.isIntegral (R := Padic p) x).tower_top⟩
lemma continuousAt_act (x : TameCompletion p) : ContinuousAt (fun g => actRing p K g x) 1 := by
  let _ : Algebra.IsIntegral (tameBase p K) (tameField p) := alg_tame p K
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp (Completion.denseRange_coe (α := tameField p)) x ε hε
  have hfix : {g : TameGalois p K | g y = y} ∈ 𝓝 1 :=
    (stabilizer_isOpen_of_isIntegral (K := ↥(tameBase p K)) y).mem_nhds rfl
  filter_upwards [hfix] with g hg
  rw [actRing_one]
  have hgy : actRing p K g (y : TameCompletion p) = y := by rw [actRing_coe, hg]
  have h1 := dist_triangle_max (actRing p K g x) (y : TameCompletion p) x
  rw [← hgy, (actRing_isometry p K g).dist_eq, hgy] at h1
  exact h1.trans_lt (max_lt hy (by rwa [dist_comm]))

abbrev N (p : ℕ) := {n : ℕ // 0 < n ∧ n.Coprime p}
def isGen (n : N p) (x : tameField p) : Prop := x ^ n.val = 1 ∨ x ^ n.val = p
lemma genMem {n : ℕ} (hn : 0 < n) (hc : n.Coprime p) {x : PadicAlgCl p}
    (hx : x ^ n = 1 ∨ x ^ n = p) : x ∈ tameField p :=
  IntermediateField.subset_adjoin _ _ ⟨n, hn, hc, hx⟩
lemma isGen_map (n : N p) (g : TameGalois p K) {x : tameField p} (hx : isGen p n x) :
    isGen p n (g x) := by
  rcases hx with h | h
  · exact Or.inl (by rw [← map_pow, h, map_one])
  · exact Or.inr (by rw [← map_pow, h, map_natCast])
noncomputable def lvl (n : N p) : Subgroup (TameGalois p K) where
  carrier := {g | ∀ x, isGen p n x → g x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb x hx
    change a (b x) = x
    rw [hb x hx, ha x hx]
  inv_mem' := by
    intro a ha x hx
    exact a.symm_apply_eq.mpr (ha x hx).symm
instance lvlNormal (n : N p) : (lvl p K n).Normal where
  conj_mem g hg h := by
    intro x hx
    change h (g (h⁻¹ x)) = x
    rw [hg _ (isGen_map p K n h⁻¹ hx)]
    exact h.apply_symm_apply x
lemma lvl_anti (n m : N p) (h : n.val ∣ m.val) : lvl p K m ≤ lvl p K n := by
  obtain ⟨k, hk⟩ := h
  have hk0 : 0 < k := by
    by_contra! h0
    simpa [hk, Nat.eq_zero_of_le_zero h0] using m.property.1
  intro g hg x hx
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : PadicAlgCl p) hk0
  have hy' : y ^ m.val = 1 ∨ y ^ m.val = p := by
    rw [hk, Nat.mul_comm, pow_mul, hy]
    exact hx.imp (congrArg Subtype.val) (congrArg Subtype.val)
  let z : tameField p := ⟨y, genMem p m.property.1 m.property.2 hy'⟩
  have hz : isGen p m z := hy'.imp Subtype.ext Subtype.ext
  have hz' : z ^ k = x := Subtype.ext hy
  rw [← hz', map_pow, hg _ hz]
def lvlMul (n m : N p) : N p :=
  ⟨n.val * m.val, Nat.mul_pos n.property.1 m.property.1, n.property.2.mul_left m.property.2⟩
lemma individuallyFixed (x : tameField p) : ∃ n : N p, ∀ g ∈ lvl p K n, g x = x := by
  let S : Subfield (tameField p) :=
    { carrier := {x | ∃ n : N p, ∀ g ∈ lvl p K n, g x = x}
      zero_mem' := ⟨⟨1, by simp⟩, fun g _ => map_zero g⟩
      one_mem' := ⟨⟨1, by simp⟩, fun g _ => map_one g⟩
      add_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        exact ⟨lvlMul p n m, fun g hg => by
          rw [map_add, hn _ (lvl_anti p K n _ (dvd_mul_right _ _) hg),
            hm _ (lvl_anti p K m _ (dvd_mul_left _ _) hg)]⟩
      mul_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        exact ⟨lvlMul p n m, fun g hg => by
          rw [map_mul, hn _ (lvl_anti p K n _ (dvd_mul_right _ _) hg),
            hm _ (lvl_anti p K m _ (dvd_mul_left _ _) hg)]⟩
      neg_mem' := by
        rintro a ⟨n, hn⟩
        exact ⟨n, fun g hg => by rw [map_neg, hn g hg]⟩
      inv_mem' := by
        rintro a ⟨n, hn⟩
        exact ⟨n, fun g hg => by rw [map_inv₀, hn g hg]⟩ }
  have hS : tameField p ≤ S.map (tameField p).subtype := by
    change (IntermediateField.adjoin (Padic p) _).toSubfield ≤ _
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro y (⟨z, rfl⟩ | ⟨n, hn, hc, hy⟩)
    · exact ⟨padicInTame p z, ⟨⟨1, by simp⟩, fun g _ => padic_fixed p K g z⟩, rfl⟩
    · let z : tameField p := ⟨y, genMem p hn hc hy⟩
      exact ⟨z, ⟨⟨n, hn, hc⟩, fun g hg => hg z (hy.imp Subtype.ext Subtype.ext)⟩, rfl⟩
  obtain ⟨y, hy, hxy⟩ := hS x.property
  have : y = x := Subtype.ext hxy
  exact this ▸ hy
lemma fixing_finite {B T : Type*} [Field B] [Field T] [Algebra B T]
    (D : IntermediateField B T) [FiniteDimensional B D] :
    ∃ f : Finset T, ∀ g : T ≃ₐ[B] T, (∀ x ∈ f, g x = x) → g ∈ D.fixingSubgroup := by
  classical
  let b := Module.finBasis B ↥D
  refine ⟨Finset.univ.image (fun i => ((b i : D) : T)), ?_⟩
  intro g hg
  change ∀ x : D, g (x : T) = x
  intro x
  let f := (g.toAlgHom.comp D.val).toLinearMap
  have he : f = D.val.toLinearMap := b.ext fun i => hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact DFunLike.congr_fun he x
lemma cofinal {s : Set (TameGalois p K)} (hs : s ∈ 𝓝 1) : ∃ n, (lvl p K n : Set _) ⊆ s := by
  classical
  obtain ⟨D, hD, hDs⟩ := (krullTopology_mem_nhds_one_iff ↥(tameBase p K) ↥(tameField p) s).mp hs
  obtain ⟨f, hf⟩ := @fixing_finite _ _ _ _ _ D hD
  have hfin (f : Finset (tameField p)) : ∃ n : N p, ∀ g ∈ lvl p K n, ∀ x ∈ f, g x = x := by
    induction f using Finset.induction_on with
    | empty => exact ⟨⟨1, by simp⟩, by simp⟩
    | insert x f _ ih =>
      obtain ⟨n, hn⟩ := individuallyFixed p K x
      obtain ⟨m, hm⟩ := ih
      refine ⟨lvlMul p n m, fun g hg y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hn _ (lvl_anti p K n _ (dvd_mul_right _ _) hg)
      · exact hm _ (lvl_anti p K m _ (dvd_mul_left _ _) hg) _ hy
  obtain ⟨n, hn⟩ := hfin f
  exact ⟨n, fun g hg => hDs (hf g (hn g hg))⟩
lemma generators (n : N p) : ∃ ζ α : tameField p, IsPrimitiveRoot ζ n.val ∧ α ^ n.val = p := by
  letI : NeZero (n.val : PadicAlgCl p) := ⟨Nat.cast_ne_zero.mpr (Nat.ne_of_gt n.property.1)⟩
  obtain ⟨ζ, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n.val (PadicAlgCl p))
    (Polynomial.degree_cyclotomic_pos n.val (PadicAlgCl p) n.property.1).ne'
  have hζ := Polynomial.isRoot_cyclotomic_iff.mp hz
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) n.property.1
  let a : tameField p := ⟨α, genMem p n.property.1 n.property.2 (Or.inr hα)⟩
  let z : tameField p := ⟨ζ, genMem p n.property.1 n.property.2 (Or.inl hζ.pow_eq_one)⟩
  exact ⟨z, a, ⟨Subtype.ext hζ.pow_eq_one, fun l hl => hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩,
    Subtype.ext hα⟩
lemma norm_natT (k : ℕ) (hk : k.Coprime p) : ‖(k : tameField p)‖ = 1 := by
  change ‖((tameField p).subtype (k : tameField p))‖ = 1
  rw [map_natCast, ← map_natCast (algebraMap (Padic p) (PadicAlgCl p)), PadicAlgCl.norm_extends]
  exact (PadicInt.norm_natCast_eq_one_iff (p := p)).mpr hk.symm
lemma eq_on_gen (n : N p) {a z : tameField p} (hz : IsPrimitiveRoot z n.val)
    (ha : a ^ n.val = p) (g : TameGalois p K) (hg : g z = z) (hg' : g a = a) :
    g ∈ lvl p K n := by
  letI : NeZero n.val := ⟨Nat.ne_of_gt n.property.1⟩
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨i, _, rfl⟩ := hz.eq_pow_of_pow_eq_one hx
    rw [map_pow, hg]
  · have hp : (p : tameField p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hqa : (x / a) ^ n.val = 1 := by rw [div_pow, hx, ha, div_self hp]
    obtain ⟨i, _, hi⟩ := hz.eq_pow_of_pow_eq_one hqa
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_pow (NeZero.ne _)] at ha; exact hp ha.symm
    have hx' := (eq_div_iff ha0).mp hi
    rw [← hx', map_mul, map_pow, hg, hg']
end

lemma ultraSum {V ι : Type*} [SeminormedAddCommGroup V] [IsUltrametricDist V]
    (s : Finset ι) (f : ι → V) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf a (by simp))
      (ih fun i hi => hf i (by simp [hi])))
lemma ultraLt {V ι : Type*} [SeminormedAddCommGroup V] [IsUltrametricDist V]
    (s : Finset ι) (f : ι → V) {r : ℝ} (hr : 0 < r) (hf : ∀ i ∈ s, ‖f i‖ < r) :
    ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hf a (by simp))
      (ih fun i hi => hf i (by simp [hi])))
lemma fourier {F : Type*} [Field F] {n : ℕ} {x : F} (hx : x ^ n = 1) [Decidable (x = 1)] :
    ∑ i ∈ Finset.range n, x ^ i = if x = 1 then (n : F) else 0 := by
  split_ifs with h
  · simp [h]
  · exact (mul_eq_zero.mp (show (∑ i ∈ Finset.range n, x ^ i) * (x - 1) = 0 by
      rw [geom_sum_mul, hx, sub_self])).resolve_right (sub_ne_zero.mpr h)
lemma tameTrace {G F : Type*} [Group G] [Fintype G] [NormedField F] [IsUltrametricDist F]
    [MulSemiringAction G F] {n : ℕ} [NeZero n] (hn : ‖(n : F)‖ = 1)
    (p : ℕ) [Fact p.Prime] (hcop : n.Coprime p)
    (hcast : ∀ k : ℕ, k.Coprime p → ‖(k : F)‖ = 1)
    {z a : F} (hz : IsPrimitiveRoot z n) (ha : a ≠ 0) (hb : ∀ g : G, g • a ^ n = a ^ n)
    (hfaith : ∀ g : G, g • z = z → g • a = a → g = 1) :
    ∃ x : F, ‖x‖ ≤ 1 ∧ ∑ g : G, g • x = 1 := by
  classical
  have power (g : G) (x : F) (i : ℕ) : g • x ^ i = (g • x) ^ i :=
    map_pow (MulSemiringAction.toRingHom G F g) x i
  have hz0 : z ≠ 0 := hz.ne_zero (NeZero.ne n)
  let H := MulAction.stabilizer G z
  have hrpow (g : G) : ((g • a) / a) ^ n = 1 := by
    rw [div_pow, ← power, hb, div_self (pow_ne_zero _ ha)]
  have hHroots (g : H) (b : F) (h : b ^ n = 1) : (g : G) • b = b := by
    obtain ⟨k, -, rfl⟩ := hz.eq_pow_of_pow_eq_one h
    rw [power, show (g : G) • z = z from g.property]
  have hnf (g : H) : (g : G) ^ n = 1 := by
    let b : F := ((g : G) • a) / a
    have hgb : (g : G) • b = b := hHroots g b (hrpow _)
    have hga : (g : G) • a = b * a := (div_mul_cancel₀ _ ha).symm
    have hiter (k : ℕ) : (g : G) ^ k • a = b ^ k * a := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_smul, ih, smul_mul', power, hgb, hga, pow_succ']; ring
    have hgz (k : ℕ) : (g : G) ^ k • z = z := ((g ^ k : H).property : _)
    exact hfaith _ (hgz _) (by rw [hiter, hrpow, one_mul])
  have hnd : ¬p ∣ Fintype.card H := by
    intro hh
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hh
    have h := orderOf_dvd_of_pow_eq_one (show g ^ n = 1 from Subtype.ext (hnf g))
    rw [hg] at h
    exact ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mp hcop.symm) h
  have hH : ‖(Fintype.card H : F)‖ = 1 :=
    hcast _ ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr hnd).symm
  have hnz : (n : F) ≠ 0 := by intro h; simp [h] at hn
  have hzn : ‖z‖ = 1 := by
    have h := congrArg (fun x : F => ‖x‖) hz.pow_eq_one
    rw [norm_pow, norm_one] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne n)).mp (h.trans (one_pow n).symm)
  let T : ℕ → F := fun i => ∑ g : G, g • (z ^ i)
  have hdelta : ∑ i ∈ Finset.range n, (n : F)⁻¹ * (z ^ i)⁻¹ * T i = Fintype.card H := by
    dsimp only [T]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (g : G) : (∑ i ∈ Finset.range n, (n : F)⁻¹ * (z ^ i)⁻¹ * (g • z ^ i)) =
        if g ∈ H then 1 else 0 := by
      have hroot : ((g • z) / z) ^ n = 1 := by rw [div_pow, ← power, hz.pow_eq_one]; simp
      have hr : (g • z) / z = 1 ↔ g ∈ H := by rw [div_eq_iff hz0, one_mul]; rfl
      calc
        _ = (n : F)⁻¹ * ∑ i ∈ Finset.range n, ((g • z) / z) ^ i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [div_pow, power, div_eq_mul_inv]
          ring
        _ = _ := by rw [fourier hroot, hr]; split_ifs <;> simp [hnz]
    simp only [hterm]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Fintype.card_subtype]
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ ‖T i‖ := by
    by_contra! h
    have hlt : ‖∑ i ∈ Finset.range n, (n : F)⁻¹ * (z ^ i)⁻¹ * T i‖ < 1 := by
      apply ultraLt _ _ zero_lt_one
      intro i _
      simpa [norm_mul, norm_inv, norm_pow, hn, hzn] using h i
    rw [hdelta, hH] at hlt
    exact (lt_irrefl _) hlt
  have hinv (g : G) : g • T i = T i := by
    change g • (∑ h : G, h • z ^ i) = _
    rw [Finset.smul_sum]
    simp only [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => h • z ^ i)
  refine ⟨(T i)⁻¹ * z ^ i, ?_, ?_⟩
  · rw [norm_mul, norm_inv, norm_pow, hzn, one_pow, mul_one]
    exact inv_le_one_of_one_le₀ hi
  · simp only [smul_mul', smul_inv'', hinv, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hi))

lemma quotAux {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (g : G) :
    QuotientGroup.mk g = (1 : G ⧸ H) ↔ g ∈ H := by
  change QuotientGroup.mk' H g = 1 ↔ g ∈ H
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
lemma eqOfOut {G : Type*} [Group G] (U : Subgroup G) [U.Normal] (q r : G ⧸ U)
    (h : r.out⁻¹ * q.out ∈ U) : q = r := by
  have H : (QuotientGroup.mk' U r.out)⁻¹ * QuotientGroup.mk' U q.out = 1 := by
    rw [← map_inv, ← map_mul, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact h
  exact (Quotient.out_eq q).symm.trans ((inv_mul_eq_one.mp H).symm.trans (Quotient.out_eq r))
section
variable {G F : Type*} [Group G] [Field F] [MulSemiringAction G F] (U : Subgroup G)
abbrev Fix := FixedPoints.subfield U F
lemma fix_def (x : Fix (F := F) U) (u : G) (hu : u ∈ U) : u • (x : F) = x := x.property ⟨u,hu⟩
variable [U.Normal]
lemma fix_stable (g : G) (x : Fix (F := F) U) : g • (x : F) ∈ Fix (F := F) U := by
  intro u
  change (u : G) • (g • (x : F)) = _
  have h := fix_def U x (g⁻¹ * u * g) (by
    simpa using (Subgroup.Normal.conj_mem ‹U.Normal› (u : G) u.property g⁻¹))
  rw [← mul_smul, ← show g * (g⁻¹ * u * g) = (u : G) * g by group, mul_smul, h]
noncomputable def fixHom : G →* ((Fix (F := F) U) →+* (Fix (F := F) U)) where
  toFun g := ((MulSemiringAction.toRingHom G F g).comp (Fix (F := F) U).subtype).codRestrict _
    (fix_stable U g)
  map_one' := by ext x; exact one_smul _ _
  map_mul' g h := by ext x; exact mul_smul _ _ _
noncomputable def quotientHom : G ⧸ U →* ((Fix (F := F) U) →+* (Fix (F := F) U)) :=
  QuotientGroup.lift U (fixHom U) (by intro a ha; ext x; exact fix_def U x a ha)
noncomputable instance : MulSemiringAction (G ⧸ U) (Fix (F := F) U) :=
  MulSemiringAction.compHom _ (quotientHom (F := F) U)
lemma quot_smul (g : G) (x : Fix (F := F) U) :
    (((QuotientGroup.mk g : G ⧸ U) • x : Fix (F := F) U) : F) = g • (x : F) := rfl
lemma qout (q : G ⧸ U) (x : Fix (F := F) U) : ((q • x : Fix (F := F) U) : F) = q.out • (x : F) :=
  (congrArg (fun t : G ⧸ U => ((t • x : Fix (F := F) U) : F)) (Quotient.out_eq q)).symm.trans (quot_smul U q.out x)
lemma quotFaith (q : G ⧸ U) {z a : Fix (F := F) U} (hz : q • z = z) (ha : q • a = a)
    (hfaith : ∀ g : G, g • (z : F) = z → g • (a : F) = a → g ∈ U) : q = 1 := by
  have h1 := congrArg (fun t : Fix (F := F) U => (t : F)) hz
  have h2 := congrArg (fun t : Fix (F := F) U => (t : F)) ha
  rw [qout] at h1 h2
  exact (Quotient.out_eq q).symm.trans ((quotAux U q.out).mpr (hfaith _ h1 h2))
lemma quot_fin {z a : Fix (F := F) U} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1)
    (ha : ∀ g : G, g • (a : F) ^ n = (a : F) ^ n)
    (hfaith : ∀ g : G, g • (z : F) = z → g • (a : F) = a → g ∈ U) : Finite (G ⧸ U) := by
  classical
  let E := Fix (F := F) U
  let f : G ⧸ U → ↥(Polynomial.nthRootsFinset n (1 : E)) × ↥(Polynomial.nthRootsFinset n (a ^ n)) :=
    fun q => (⟨q • z, (Polynomial.mem_nthRootsFinset hn 1).mpr (by
      change (MulSemiringAction.toRingHom (G ⧸ U) E q z) ^ n = 1
      rw [← map_pow, hz, map_one])⟩,
    ⟨q • a, (Polynomial.mem_nthRootsFinset hn _).mpr (by
      apply Subtype.ext
      change (((MulSemiringAction.toRingHom (G ⧸ U) E q) a ^ n : E) : F) = (a : F) ^ n
      rw [← map_pow, MulSemiringAction.toRingHom_apply, qout]
      exact ha _)⟩)
  apply Finite.of_injective f
  intro q r h
  have hz' : q • z = r • z := congrArg (fun x => x.1.val) h
  have ha' : q • a = r • a := congrArg (fun x => x.2.val) h
  apply eqOfOut U
  apply hfaith
  · have hv := congrArg (fun x : E => (x : F)) hz'
    rw [qout, qout] at hv
    rw [mul_smul, hv]
    exact inv_smul_smul _ _
  · have hv := congrArg (fun x : E => (x : F)) ha'
    rw [qout, qout] at hv
    rw [mul_smul, hv]
    exact inv_smul_smul _ _
end

section
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField (Padic p) (PadicAlgCl p))
variable {S : Type*} [Group S] [MulSemiringAction S (tameField p)]
noncomputable abbrev pull (f : S →* TameGalois p K) (n : N p) := (lvl p K n).comap f
lemma levelPair (f : S →* TameGalois p K) (hf : ∀ g x, g • x = f g x) (n : N p) :
    ∃ z a : Fix (F := tameField p) (pull p K f n),
      IsPrimitiveRoot z n.val ∧ a ^ n.val = p ∧
      (∀ g : S, g • (z : tameField p) = z → g • (a : tameField p) = a → g ∈ pull p K f n) := by
  obtain ⟨z, a, hz, ha⟩ := generators p n
  let Z : Fix (F := tameField p) (pull p K f n) := ⟨z, fun g => by
    change (g.val : S) • z = z
    rw [hf]; exact g.property _ (Or.inl hz.pow_eq_one)⟩
  let A : Fix (F := tameField p) (pull p K f n) := ⟨a, fun g => by
    change (g.val : S) • a = a
    rw [hf]; exact g.property _ (Or.inr ha)⟩
  refine ⟨Z, A, ⟨Subtype.ext hz.pow_eq_one, fun l hl => hz.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩,
    Subtype.ext ha, ?_⟩
  intro g h1 h2
  rw [hf] at h1 h2
  exact eq_on_gen p K n hz ha (f g) h1 h2
lemma normFixNat (U : Subgroup S) (k : ℕ) (hk : k.Coprime p) :
    ‖(k : Fix (F := tameField p) U)‖ = 1 := by
  change ‖((Fix (F := tameField p) U).subtype (k : Fix (F := tameField p) U))‖ = 1
  rw [map_natCast, norm_natT p k hk]
set_option maxHeartbeats 800000 in
lemma levelTrace (f : S →* TameGalois p K) (hf : ∀ g x, g • x = f g x) (n : N p) :
    ∃ fi : Fintype (S ⧸ pull p K f n),
    ∃ a : Fix (F := tameField p) (pull p K f n), ‖a‖ ≤ 1 ∧
      ∑ q : S ⧸ pull p K f n, q • a = 1 := by
  classical
  let U := pull p K f n
  let E := Fix (F := tameField p) U
  obtain ⟨z, a, hz, ha, hf'⟩ := levelPair p K f hf n
  have hp : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hfix (g : S) : g • (a : tameField p) ^ n.val = (a : tameField p) ^ n.val := by
    have h : (a : tameField p) ^ n.val = p := congrArg (fun x : E => (x : tameField p)) ha
    rw [h, hf, map_natCast]
  letI : Finite (S ⧸ U) := quot_fin U n.property.1 hz.pow_eq_one hfix hf'
  letI : Fintype (S ⧸ U) := Fintype.ofFinite _
  letI : NeZero n.val := ⟨Nat.ne_of_gt n.property.1⟩
  refine ⟨inferInstance, tameTrace (G := S ⧸ U) (F := E) (a := a) (normFixNat p U _ n.property.2) p
    n.property.2 (normFixNat p U) hz ?_ ?_ ?_⟩
  · intro e
    rw [e, zero_pow (NeZero.ne _)] at ha
    exact hp ha.symm
  · intro q
    rw [ha]
    exact map_natCast (MulSemiringAction.toRingHom (S ⧸ U) E q) p
  · exact fun q h1 h2 => quotFaith U q h1 h2 hf'
end

lemma transferTrace {G F T : Type*} [Group G] [NormedField T] [MulSemiringAction G T]
    [NormedField F] (U : Subgroup G) [U.Normal] [Fintype (G ⧸ U)]
    (ι : T →+* F) (hι : ∀ a, ‖ι a‖ = ‖a‖) (σ : G → F →+* F)
    (hσ : ∀ g a, σ g (ι a) = ι (g • a))
    (h : ∃ a : Fix (F := T) U, ‖a‖ ≤ 1 ∧ ∑ q : G ⧸ U, q • a = 1) :
    ∃ a : F, ‖a‖ ≤ 1 ∧ (∀ g ∈ U, σ g a = a) ∧ ∑ q : G ⧸ U, σ q.out a = 1 := by
  obtain ⟨a, ha, hsum⟩ := h
  refine ⟨ι a, (hι _).trans_le ha, fun g hg => ?_, ?_⟩
  · rw [hσ, fix_def U a g hg]
  · have hh := congrArg ((ι.comp (Fix (F := T) U).subtype) : Fix (F := T) U → F) hsum
    simpa only [map_sum, map_one, RingHom.comp_apply, Subfield.subtype_apply, qout, hσ] using hh

lemma avgStep {G F V : Type*} [Group G] [NormedField F] [NormedAddCommGroup V]
    [NormedSpace F V] [IsUltrametricDist V] (σ : G → F →+* F) (ρ : G → V →+ V)
    {U : Subgroup G} [U.Normal] [Fintype (G ⧸ U)]
    (hs : ∀ g a, ‖σ g a‖ = ‖a‖)
    (ht : ∀ g a v, ρ g (a • v) = (σ g a) • ρ g v)
    (hm : ∀ g h x, ρ (g * h) x = ρ g (ρ h x))
    (hb : ∀ g x, ‖ρ g x‖ ≤ ‖x‖)
    (a : F) (ha : ‖a‖ ≤ 1) (hau : ∀ h ∈ U, σ h a = a)
    (hsm : ∀ g h, σ (g * h) a = σ g (σ h a))
    (htrace : ∑ q : G ⧸ U, σ q.out a = 1)
    (v : V) (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hv : ∀ g, ‖ρ g v - v‖ ≤ D) (hvu : ∀ h ∈ U, ‖ρ h v - v‖ ≤ ε) :
    ∃ w, ‖w - v‖ ≤ D ∧ ∀ g, ‖ρ g w - w‖ ≤ ε := by
  classical
  let s : G ⧸ U → G := Quotient.out
  have hq (q : G ⧸ U) : QuotientGroup.mk' U (s q) = q := Quotient.out_eq q
  let f : (G ⧸ U) → V := fun q => σ (s q) a • ρ (s q) v
  let w := ∑ q, f q
  have hbase : ∑ q, (σ (s q) a) • v = v := by rw [← Finset.sum_smul, htrace, one_smul]
  have hsmul (g : G) (x : V) {r : ℝ} (hx : ‖x‖ ≤ r) : ‖σ g a • x‖ ≤ r := by
    rw [norm_smul, hs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hx
  refine ⟨w, ?_, ?_⟩
  · change ‖(∑ q, f q) - v‖ ≤ D
    rw [← hbase, ← Finset.sum_sub_distrib]
    apply ultraSum _ _ hD
    intro i hi
    dsimp [f]
    rw [← smul_sub]
    exact hsmul _ _ (hv _)
  · intro g
    let t : Equiv.Perm (G ⧸ U) := Equiv.mulLeft (QuotientGroup.mk' U g)
    have hp : (∑ q, f (t q)) = ∑ q, f q := Equiv.sum_comp t f
    change ‖ρ g (∑ q, f q) - ∑ q, f q‖ ≤ ε
    rw [map_sum, ← hp, ← Finset.sum_sub_distrib]
    apply ultraSum _ _ hε
    intro q _
    let h := (s (t q))⁻¹ * (g * s q)
    have hrel : h ∈ U := by
      apply (quotAux U _).mp
      change QuotientGroup.mk' U ((s (t q))⁻¹ * (g * s q)) = 1
      simp only [map_mul, map_inv, hq]
      exact inv_mul_cancel _
    have hh : s (t q) * h = g * s q := by dsimp [h]; group
    have hsa : σ g (σ (s q) a) = σ (s (t q)) a := by rw [← hsm, ← hh, hsm, hau _ hrel]
    have hrv : ρ g (ρ (s q) v) = ρ (s (t q)) (ρ h v) := by rw [← hm, ← hh, hm]
    dsimp only [f]
    rw [ht, hsa, hrv, ← smul_sub, ← map_sub]
    exact hsmul _ _ ((hb _ _).trans (hvu _ hrel))

lemma approxFixed {G V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (ρ : G → V →+ V) (hc : ∀ g, Continuous (ρ g))
    (step : ∀ v D ε, 0 ≤ D → 0 < ε → (∀ g, ‖ρ g v - v‖ ≤ D) →
      ∃ w, ‖w - v‖ ≤ D ∧ ∀ g, ‖ρ g w - w‖ ≤ ε)
    (v : V) {r : ℝ} (hr : 0 < r) (hv : ∀ g, ‖ρ g v - v‖ ≤ r) :
    ∃ w, ‖w - v‖ ≤ 2 * r ∧ ∀ g, ρ g w = w := by
  let e : ℕ → ℝ := fun n => r * (1 / 2) ^ n
  have epos (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  let W (n : ℕ) := {w : V // ∀ g, ‖ρ g w - w‖ ≤ e n}
  have nxt (n : ℕ) (w : W n) : ∃ z : W (n + 1), ‖z.val - w.val‖ ≤ e n := by
    obtain ⟨z, h1, h2⟩ := step w (e n) (e (n + 1)) (epos n).le (epos _) w.property
    exact ⟨⟨z, h2⟩, h1⟩
  let X : (n : ℕ) → W n := Nat.rec ⟨v, by simpa [e] using hv⟩
    (fun n w => (nxt n w).choose)
  let x (n : ℕ) : V := (X n).val
  have hdx (n : ℕ) : dist (x n) (x (n+1)) ≤ e n := by
    rw [dist_comm, dist_eq_norm]
    exact (nxt n (X n)).choose_spec
  have hsum : HasSum e (2 * r) := by
    have hs := (hasSum_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)).mul_left r
    rw [show (2 : ℝ) * r = r * (1 - 1 / 2)⁻¹ by norm_num; ring]
    exact hs
  have hx : CauchySeq x := cauchySeq_of_summable_dist (hsum.summable.of_nonneg_of_le
    (fun _ => dist_nonneg) hdx)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hx
  refine ⟨w, ?_, ?_⟩
  · rw [← dist_eq_norm]
    apply le_of_tendsto (continuous_id.dist continuous_const |>.continuousAt.tendsto.comp hw)
    filter_upwards with n
    change dist (x n) v ≤ 2 * r
    rw [dist_comm]
    exact (dist_le_range_sum_dist x n).trans ((Finset.sum_le_sum (fun i _ => hdx i)).trans
      (hsum.summable.sum_le_tsum _ (fun i _ => (epos i).le) |>.trans_eq hsum.tsum_eq))
  · intro g
    have hlim : Tendsto (fun n => ‖ρ g (x n) - x n‖) atTop (𝓝 ‖ρ g w - w‖) :=
      (((hc g).continuousAt.tendsto.comp hw).sub hw).norm
    have he : Tendsto e atTop (𝓝 0) := hsum.summable.tendsto_atTop_zero
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (le_of_tendsto_of_tendsto hlim he (Eventually.of_forall fun n => (X n).property g)) (norm_nonneg _)))

lemma spanFixed {G F V E : Type*} [Group G] [Field F] [Field E] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (σ : G → F →+* F) (ρ : G → V →+ V)
    (ht : ∀ g a v, ρ g (a • v) = σ g a • ρ g v)
    (hm : ∀ g h x, ρ (g * h) x = ρ g (ρ h x))
    (hsm : ∀ g h a, σ (g * h) a = σ g (σ h a))
    {U : Subgroup G} [U.Normal] [Fintype (G ⧸ U)]
    (ι : E →+* F) (hE : ∀ h ∈ U, ∀ a : E, σ h (ι a) = ι a)
    (hinj : Function.Injective (fun q : G ⧸ U => ((σ q.out).comp ι).toMonoidHom))
    (v : V) (hv : ∀ h ∈ U, ρ h v = v) :
    v ∈ Submodule.span F {v : V | ∀ g, ρ g v = v} := by
  classical
  let s : G ⧸ U → G := Quotient.out
  have hq (q : G ⧸ U) : QuotientGroup.mk' U (s q) = q := Quotient.out_eq q
  let W := Submodule.span F {v : V | ∀ g, ρ g v = v}
  change v ∈ W
  by_contra hvW
  obtain ⟨l, hlv, hlW⟩ := Submodule.exists_le_ker_of_notMem hvW
  have hs (a : E) : ∑ q, (σ (s q) (ι a)) • ρ (s q) v ∈ W := by
    apply Submodule.subset_span
    intro g
    let t : Equiv.Perm (G ⧸ U) := Equiv.mulLeft (QuotientGroup.mk' U g)
    rw [map_sum, ← (Equiv.sum_comp t (fun q => (σ (s q) (ι a)) • ρ (s q) v))]
    apply Finset.sum_congr rfl
    intro q _
    let h := (s (t q))⁻¹ * (g * s q)
    have hrel : h ∈ U := by
      apply (quotAux U h).mp
      change QuotientGroup.mk' U ((s (t q))⁻¹ * (g * s q)) = _
      simp only [map_mul, map_inv, hq]
      exact inv_mul_cancel _
    have hh : s (t q) * h = g * s q := by dsimp [h]; group
    simp only [ht, ← hsm, ← hm, ← hh, hsm, hm, hE _ hrel, hv _ hrel]
  have hzero : ∑ q, (l (ρ (s q) v)) • (fun a : E => σ (s q) (ι a)) = 0 := by
    ext a
    have H := hlW (hs a)
    rw [LinearMap.mem_ker, map_sum] at H
    simpa [mul_comm] using H
  have hi : LinearIndependent F (fun q (a : E) => σ (s q) (ι a)) :=
    (linearIndependent_monoidHom E F).comp _ hinj
  have hl := (Fintype.linearIndependent_iff.mp hi) _ hzero (1 : G ⧸ U)
  rw [show ρ (s 1) v = v from hv _ ((quotAux U _).mp (hq 1))] at hl
  exact hlv hl

lemma descentSpan {G T F V : Type*} [Group G] [Field T] [Field F] [MulSemiringAction G T]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (σ : G → F →+* F) (ρ : G → V →+ V)
    (ht : ∀ g a v, ρ g (a • v) = σ g a • ρ g v)
    (hm : ∀ g h x, ρ (g * h) x = ρ g (ρ h x))
    (hsm : ∀ g h a, σ (g * h) a = σ g (σ h a))
    (ι : T →+* F) (hσ : ∀ g a, σ g (ι a) = ι (g • a))
    (U : Subgroup G) [U.Normal] {n : ℕ} (hn : 0 < n) (z a : Fix (F := T) U)
    (hz : z ^ n = 1) (ha : ∀ g : G, g • (a : T) ^ n = (a : T) ^ n)
    (hfaith : ∀ g : G, g • (z : T) = z → g • (a : T) = a → g ∈ U)
    (hspan : Submodule.span F {v : V | ∀ g ∈ U, ρ g v = v} = ⊤) :
    Submodule.span F {v : V | ∀ g, ρ g v = v} = ⊤ := by
  classical
  let E := Fix (F := T) U
  let j : E →+* F := ι.comp (Fix (F := T) U).subtype
  letI : Finite (G ⧸ U) := quot_fin U hn hz ha hfaith
  letI : Fintype (G ⧸ U) := Fintype.ofFinite _
  have hj (g : G) (hg : g ∈ U) (x : E) : σ g (j x) = j x := by
    change σ g (ι x) = ι x
    rw [hσ, fix_def U x g hg]
  have hi : Function.Injective (fun q : G ⧸ U => ((σ q.out).comp j).toMonoidHom) := by
    intro q r heq
    have he (x : E) : q.out • (x : T) = r.out • (x : T) := by
      have h := DFunLike.congr_fun heq x
      change σ q.out (ι x) = σ r.out (ι x) at h
      rw [hσ, hσ] at h
      exact ι.injective h
    have hcanc (x : E) : (r.out⁻¹ * q.out) • (x : T) = x := by
      rw [mul_smul, he x]
      exact inv_smul_smul _ _
    exact eqOfOut U q r (hfaith _ (hcanc z) (hcanc a))
  rw [← top_le_iff, ← hspan]
  apply Submodule.span_le.mpr
  intro v hv
  exact spanFixed (U := U) σ ρ ht hm hsm j hj hi v hv

section
variable {F : Type*} [NormedField F] [IsUltrametricDist F] {d : ℕ}
instance piUltra : IsUltrametricDist (Fin d → F) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg x))]
  intro i
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max
    ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).mp le_rfl i))
lemma norm_mulVec_le (A : Matrix (Fin d) (Fin d) F) (x : Fin d → F) {r : ℝ}
    (hr : 0 ≤ r) (hc : ∀ i j, ‖A i j‖ ≤ r) : ‖A *ᵥ x‖ ≤ r * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hr (norm_nonneg _))]
  intro i
  change ‖∑ j, A i j * x j‖ ≤ r * ‖x‖
  apply ultraSum _ _ (mul_nonneg hr (norm_nonneg x))
  intro j _
  rw [norm_mul]
  exact mul_le_mul (hc i j) ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl j) (norm_nonneg _) hr
lemma nearBasis (s : Set (Fin d → F)) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hb : ∀ j : Fin d, ∃ w ∈ s, ‖w - Pi.single j 1‖ ≤ r) : Submodule.span F s = ⊤ := by
  classical
  choose w hw hd using hb
  let A : Matrix (Fin d) (Fin d) F := Matrix.of (fun i j => w j i)
  have hA : ∀ i j, ‖(1 - A) i j‖ ≤ r := by
    intro i j
    have H := (pi_norm_le_iff_of_nonneg hr).mp (hd j) i
    simpa [A, Pi.single_apply, Matrix.one_apply, norm_sub_rev, eq_comm] using H
  have hM : IsUnit A := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective A.mulVecLin)
    rw [Matrix.ker_mulVecLin_eq_bot_iff]
    intro x hx
    have hh := norm_mulVec_le (1 - A) x hr hA
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hx, sub_zero] at hh
    by_contra hn
    exact (not_le_of_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hr')) hh
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr hM
  rw [← top_le_iff]
  intro v _
  obtain ⟨u, rfl⟩ := hs v
  change A.mulVecLin u ∈ _
  apply show LinearMap.range A.mulVecLin ≤ Submodule.span F s from ?_
  · exact LinearMap.mem_range_self _ _
  · rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span (hw j)
lemma extractBasis (s : Set (Fin d → F)) (hs : Submodule.span F s = ⊤) :
    ∃ A : Matrix.GeneralLinearGroup (Fin d) F, ∀ j, A.val.col j ∈ s := by
  classical
  let h : LinearIndepOn F id (∅ : Set (Fin d → F)) := linearIndepOn_empty _ _
  let b := Module.Basis.extendLe h (Set.empty_subset s) (ge_of_eq hs)
  let e := b.indexEquiv (Pi.basisFun F (Fin d))
  let b' := b.reindex e
  let M : Matrix (Fin d) (Fin d) F := Matrix.of (fun i j => b' j i)
  have hm : IsUnit M := Matrix.linearIndependent_cols_iff_isUnit.mp b'.linearIndependent
  obtain ⟨a, ha⟩ := hm
  refine ⟨a, fun j => ?_⟩
  rw [ha]
  change b' j ∈ s
  simpa [b', b, Module.Basis.extendLe] using h.extend_subset (Set.empty_subset s) (e.symm j).property

variable {G : Type*} [Group G] [TopologicalSpace G] (σ : G → F →+* F)
  (c : G → Matrix.GeneralLinearGroup (Fin d) F)
noncomputable def rho (g : G) : (Fin d → F) →+ (Fin d → F) where
  toFun x := (c g).val.mulVec (fun i => σ g (x i))
  map_zero' := by simp only [Pi.zero_apply, map_zero]; exact Matrix.mulVec_zero _
  map_add' x y := by simp only [Pi.add_apply, map_add]; exact Matrix.mulVec_add _ _ _
lemma rho_apply (g : G) (x : Fin d → F) (i : Fin d) :
    rho σ c g x i = ∑ j, (c g).val i j * σ g (x j) := rfl
lemma rho_smul (g : G) (a : F) (x : Fin d → F) :
    rho σ c g (a • x) = σ g a • rho σ c g x := by
  change (c g).val *ᵥ (fun i => σ g (a * x i)) = _
  simp only [map_mul]
  rw [show (fun i => σ g a * σ g (x i)) = σ g a • (fun i => σ g (x i)) by rfl]
  exact Matrix.mulVec_smul _ _ _
lemma rho_mul (hsm : ∀ g h a, σ (g * h) a = σ g (σ h a))
    (hc : ∀ g h, (c (g*h)).val = (c g).val * (c h).val.map (σ g))
    (g h : G) (v : Fin d → F) : rho σ c (g*h) v = rho σ c g (rho σ c h v) := by
  change (c (g*h)).val *ᵥ (fun i => σ (g*h) (v i)) = _
  rw [hc, ← Matrix.mulVec_mulVec]
  simp only [hsm]
  change _ = (c g).val *ᵥ (fun i => σ g ((rho σ c h v) i))
  congr 1
  funext i
  simp only [rho_apply, map_sum, map_mul, Matrix.mulVec, dotProduct, Matrix.map_apply]
lemma cOne (hσ : ∀ x, σ 1 x = x)
    (hc : ∀ g h, (c (g*h)).val = (c g).val * (c h).val.map (σ g)) : c 1 = 1 := by
  have h := hc 1 1
  simp only [one_mul] at h
  have heq : (c 1).val.map (σ 1) = (c 1).val := Matrix.ext (fun i j => hσ _)
  rw [heq] at h
  apply mul_left_cancel (a := c 1)
  apply Units.ext
  simpa using h.symm
lemma rho_one (hσ : ∀ x, σ 1 x = x) (hc : c 1 = 1) (x : Fin d → F) : rho σ c 1 x = x := by
  change (c 1).val *ᵥ (fun i => σ 1 (x i)) = x
  simp [hc, hσ]
lemma rho_cont (hs : ∀ g, Continuous (σ g)) (g : G) : Continuous (rho σ c g) := by
  apply continuous_pi
  intro i
  simp only [rho_apply]
  fun_prop
lemma rho_cont_at (hc : ∀ i j : Fin d, Continuous (fun g => (c g).val i j))
    (hs : ∀ x, ContinuousAt (fun g => σ g x) 1) (v : Fin d → F) :
    ContinuousAt (fun g => rho σ c g v) 1 := by
  apply continuousAt_pi.mpr
  intro i
  simp only [rho_apply]
  have h (s : Finset (Fin d)) : ContinuousAt (fun g => ∑ j ∈ s, (c g).val i j * σ g (v j)) 1 := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuousAt_const : ContinuousAt (fun _ : G => (0 : F)) 1)
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((hc i j).continuousAt.mul (hs (v j))).add ih
  exact h _
lemma nearc (hc : ∀ i j : Fin d, Continuous (fun g => (c g).val i j))
    (hc1 : c 1 = 1) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ g : G in 𝓝 1, ∀ i j, ‖(c g).val i j - (1 : Matrix (Fin d) (Fin d) F) i j‖ ≤ r := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  have h := (Metric.tendsto_nhds.mp ((hc i j).continuousAt (x := (1 : G)))) r hr
  exact h.mono (fun g hg => (by simpa only [hc1, dist_eq_norm, Units.val_one] using hg.le))
lemma cBound (g : G) {r : ℝ} (hr : r ≤ 1)
    (h : ∀ i j, ‖(c g).val i j - (1 : Matrix (Fin d) (Fin d) F) i j‖ ≤ r) :
    ∀ i j, ‖(c g).val i j‖ ≤ 1 := by
  intro i j
  have h0 : ‖(1 : Matrix (Fin d) (Fin d) F) i j‖ ≤ 1 := by
    by_cases e : i = j <;> simp [Matrix.one_apply, e]
  have h' := IsUltrametricDist.norm_add_le_max ((c g).val i j - (1 : Matrix (Fin d) (Fin d) F) i j)
    ((1 : Matrix (Fin d) (Fin d) F) i j)
  rw [sub_add_cancel] at h'
  exact h'.trans (max_le ((h i j).trans hr) h0)
lemma rho_noninc (hσ : ∀ g x, ‖σ g x‖ = ‖x‖) (g : G)
    (hc : ∀ i j, ‖(c g).val i j‖ ≤ 1) (x : Fin d → F) : ‖rho σ c g x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  rw [rho_apply]
  apply ultraSum _ _ (norm_nonneg x)
  intro j _
  rw [norm_mul, hσ]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc i j)).trans
    ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl j)
lemma nearorbit (g : G) (r : ℝ) (hr : 0 ≤ r)
    (hh : ∀ i j, ‖(c g).val i j - (1 : Matrix (Fin d) (Fin d) F) i j‖ ≤ r)
    (j : Fin d) : ‖rho σ c g (Pi.single j 1) - Pi.single j 1‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  let e : Fin d → F := Pi.single j 1
  have hp : (fun k => σ g (e k)) = e := by
    funext k; by_cases h : k = j <;> simp [e, h]
  have eq : rho σ c g e = (c g).val.col j := by
    change (c g).val *ᵥ _ = _
    rw [hp]
    exact Matrix.mulVec_single_one _ _
  change ‖(rho σ c g e) i - e i‖ ≤ r
  rw [eq]
  simpa [Matrix.col, e, Pi.single_apply, Matrix.one_apply, eq_comm] using hh i j
lemma finish (A : Matrix.GeneralLinearGroup (Fin d) F)
    (hA : ∀ g j, rho σ c g (A.val.col j) = A.val.col j) :
    ∀ g, (c g).val = A.val * (A⁻¹).val.map (σ g) := by
  intro g
  let q : Matrix (Fin d) (Fin d) F →+* Matrix (Fin d) (Fin d) F := (σ g).mapMatrix
  have hh : (c g).val * q A.val = A.val := by
    ext i j
    exact congrFun (hA g j) i
  have hinv : q A.val * q (A⁻¹).val = 1 := by
    rw [← map_mul, show A.val * (A⁻¹).val = 1 from A.val_inv, map_one]
  change (c g).val = A.val * q (A⁻¹).val
  rw [← hh, mul_assoc, hinv, mul_one]
end
end OMA414761

open OMA414761

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem OMA.solution : type_of% @OMA.S_mo_414761.main := by
  intro p hp K hK d hd c hc hcc
  classical
  let G := TameGalois p K
  let T := ↥(tameField p)
  let F := TameCompletion p
  let V := Fin d → F
  let σ : G → F →+* F := actRing p K
  let R : G → V →+ V := rho σ c
  let ι : T →+* F := Completion.coeRingHom
  have hι (a : T) : ‖ι a‖ = ‖a‖ := Completion.norm_coe a
  have hσt (g : G) (a : T) : σ g (ι a) = ι (g • a) := actRing_coe p K g a
  have hsm := actRing_mul p K
  have hsn := actRing_norm p K
  have hcc' : ∀ g h : G, (c (g*h)).val = (c g).val * (c h).val.map (σ g) := hcc
  have hm := rho_mul σ c hsm hcc'
  have ht := rho_smul σ c
  have hc1 := cOne σ c (actRing_one p K) hcc'
  have hR1 := rho_one σ c (actRing_one p K) hc1
  have hRc := rho_cont σ c (fun g => (actRing_isometry p K g).continuous)
  have hR0 := rho_cont_at σ c hc (continuousAt_act p K)
  obtain ⟨n, hn⟩ := cofinal p K (nearc c hc hc1 (show (0 : ℝ) < 1/4 by norm_num))
  let H := lvl p K n
  let σH : H → F →+* F := fun h => σ h.val
  let RH : H → V →+ V := fun h => R h.val
  have hbound (g : H) (v : V) : ‖RH g v‖ ≤ ‖v‖ :=
    rho_noninc σ c hsn g.val (cBound c g.val (by norm_num) (hn g.property)) v
  have step (v : V) (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 < ε) (hv : ∀ g : H, ‖RH g v - v‖ ≤ D) :
      ∃ w : V, ‖w - v‖ ≤ D ∧ ∀ g : H, ‖RH g w - w‖ ≤ ε := by
    have Hε := (Metric.tendsto_nhds.mp (hR0 v)) ε hε
    obtain ⟨m, hmv⟩ := cofinal p K Hε
    let U := pull p K H.subtype m
    obtain ⟨fi, htr⟩ := levelTrace p K H.subtype (fun _ _ => rfl) m
    letI : Fintype (H ⧸ U) := fi
    obtain ⟨a, ha, haf, hat⟩ := transferTrace U ι hι σH (fun g a => hσt g.val a) htr
    apply avgStep σH RH (fun g => hsn g.val) (fun g => ht g.val)
      (fun g h => hm g.val h.val) hbound a ha haf (fun g h => hsm g.val h.val a) hat v D ε hD hε.le hv
    intro g hg
    have h : dist (R g.val v) (R 1 v) < ε := hmv (show g.val ∈ lvl p K m from hg)
    rw [show R 1 v = v from hR1 v, dist_eq_norm] at h
    exact h.le
  let sH : Set V := {v | ∀ g ∈ H, R g v = v}
  have hspanH : Submodule.span F sH = ⊤ := by
    apply nearBasis sH (r := 2 * (1/4)) (by norm_num) (by norm_num)
    intro j
    obtain ⟨w, h1, h2⟩ := approxFixed RH (fun g => hRc g.val) step (Pi.single j 1)
      (show (0 : ℝ) < 1/4 by norm_num) (fun g => nearorbit σ c g.val _ (by norm_num) (hn g.property) j)
    exact ⟨w, fun g hg => h2 ⟨g,hg⟩, h1⟩
  let sG : Set V := {v | ∀ g : G, R g v = v}
  have hspanG : Submodule.span F sG = ⊤ := by
    obtain ⟨z, a, hz, ha, hfaith⟩ := levelPair p K (MonoidHom.id G) (fun _ _ => rfl) n
    have hfix (g : G) : g • (a : T) ^ n.val = (a : T) ^ n.val := by
      have h : (a : T) ^ n.val = p := congrArg (fun x : Fix (F := T) H => (x : T)) ha
      rw [h]
      exact map_natCast g p
    exact @descentSpan G T F V _ _ _ _ _ _ _ σ R ht hm hsm ι hσt H _ n.val n.property.1
      z a hz.pow_eq_one hfix hfaith hspanH
  obtain ⟨A, hA⟩ := extractBasis sG hspanG
  refine ⟨A⁻¹, fun g => ?_⟩
  simpa only [inv_inv, ← actRing_eq] using finish σ c A (fun g j => hA j g) g
