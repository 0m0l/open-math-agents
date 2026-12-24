import OMAStatements.S_mo_337847

-- Credit: @ordinarybob

/-! A planar Banach measure and a bounded failure of the zero-or-one density theorem.
The construction extends completed Lebesgue measure by finite partitions, averages over
translations and rotations, and then averages the two orientation classes.
The parity of a rational-linear functional supplies arbitrarily small color-swapping
translations. Both colors consequently occupy exactly half of every disk. -/

open Set Filter MeasureTheory Metric Bornology
open scoped ENNReal Topology BigOperators
namespace BanachDensity
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private abbrev Event := {A : Set Plane // NullMeasurableSet A volume}
private noncomputable def finite_label (F : Finset Event) (x : Plane) : F → Bool := by
  classical
  exact fun E => decide (x ∈ E.val.val)

private theorem label_fiber (F : Finset Event) (k : F → Bool) :
    NullMeasurableSet {x : Plane | finite_label F x = k} volume := by
  classical
  let S (E : F) : Set Plane := if k E = true then E.val.val else E.val.valᶜ
  have heq : {x : Plane | finite_label F x = k} = ⋂ E : F, S E := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, funext_iff]
    apply forall_congr'
    intro E
    cases hk : k E <;> simp [S, finite_label, hk]
  rw [heq]
  apply NullMeasurableSet.iInter
  intro E
  dsimp [S]
  split <;> first | exact E.val.property | exact E.val.property.compl

private noncomputable def sample (F : Finset Event) (x : Plane) : Plane :=
  Function.invFun (finite_label F) (finite_label F x)

private theorem sample_null (F : Finset Event) (A : Set Plane) :
    NullMeasurableSet ((sample F) ⁻¹' A) volume := by
  classical
  let S (k : F → Bool) : Set Plane := if Function.invFun (finite_label F) k ∈ A
    then {x : Plane | finite_label F x = k} else ∅
  have heq : sample F ⁻¹' A = ⋃ k, S k := by
    ext x
    simp only [mem_preimage, mem_iUnion]
    constructor
    · intro h
      change Function.invFun (finite_label F) (finite_label F x) ∈ A at h
      exact ⟨finite_label F x, by simp [S, h]⟩
    · rintro ⟨k,hk⟩
      by_cases hm : Function.invFun (finite_label F) k ∈ A
      · have hk' : finite_label F x = k := by simpa [S,hm] using hk
        simpa [sample,hk'] using hm
      · simp [S,hm] at hk
  rw [heq]
  apply NullMeasurableSet.iUnion
  intro k
  dsimp [S]
  split <;> first | exact label_fiber F k | exact .empty

private theorem sample_event (F : Finset Event) (A : Event) (hA : A ∈ F) :
    sample F ⁻¹' A.val = A.val := by
  classical
  ext x
  have hlabel : finite_label F (sample F x) = finite_label F x := Function.invFun_eq ⟨x,rfl⟩
  have h := congrFun hlabel ⟨A,hA⟩
  simpa [finite_label] using h

-- First extend completed Lebesgue measure to all subsets with finite additivity.
-- Each finite list of measurable events can be modelled by one atom representative.
theorem exists_charge : ∃ ν : Set Plane → ENNReal, ν ∅ = 0 ∧
    (∀ A B, Disjoint A B → ν (A ∪ B) = ν A + ν B) ∧
    (∀ A, NullMeasurableSet A volume → ν A = volume A) := by
  classical
  let u : Ultrafilter (Finset Event) := Ultrafilter.of atTop
  let c (A : Set Plane) (F : Finset Event) := volume (sample F ⁻¹' A)
  let ν (A : Set Plane) := (u.map (c A)).lim
  have lim (A : Set Plane) : Tendsto (c A) (u : Filter _) (𝓝 (ν A)) := (u.map (c A)).le_nhds_lim
  refine ⟨ν, ?_, ?_, ?_⟩
  · apply tendsto_nhds_unique (lim ∅)
    simp [c]
  · intro A B hd
    apply tendsto_nhds_unique (lim (A ∪ B))
    refine ((lim A).add (lim B)).congr' (Eventually.of_forall fun F => ?_)
    change volume (sample F ⁻¹' A) + volume (sample F ⁻¹' B) = volume (sample F ⁻¹' (A ∪ B))
    exact (measure_union₀ (sample_null F B) (hd.preimage (sample F)).aedisjoint).symm
  · intro A hA
    let E : Event := ⟨A,hA⟩
    apply tendsto_nhds_unique (lim A)
    have hev : ∀ᶠ F : Finset Event in atTop, E ∈ F := by
      filter_upwards [eventually_ge_atTop ({E} : Finset Event)] with F h
      exact Finset.singleton_subset_iff.mp h
    refine tendsto_const_nhds.congr' ((hev.filter_mono (Ultrafilter.of_le _)).mono fun F hF => ?_)
    change volume A = volume (sample F ⁻¹' E.val)
    rw [sample_event F E hF]

private noncomputable abbrev seqFilter := Ultrafilter.of (atTop : Filter ℕ)
private noncomputable def average (u : ℕ → ENNReal) (n : ℕ) : ENNReal :=
  (∑ i ∈ Finset.range (n+1), u i) / ((n+1 : ℕ):ENNReal)
private noncomputable def seqMean (u : ℕ → ENNReal) : ENNReal := (seqFilter.map (average u)).lim
private theorem mean_limit (u : ℕ → ENNReal) :
    Tendsto (average u) (seqFilter:Filter ℕ) (𝓝 (seqMean u)) := (seqFilter.map _).le_nhds_lim

private theorem mean_const (c : ENNReal) : seqMean (fun _ => c) = c := by
  apply tendsto_nhds_unique (mean_limit _)
  refine tendsto_const_nhds.congr' (.of_forall fun n => ?_)
  change c = ((∑ _i ∈ Finset.range (n+1), c) / ((n+1 : ℕ):ENNReal))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, ENNReal.mul_div_cancel_right] <;> simp

private theorem mean_add (u v : ℕ → ENNReal) :
    seqMean (fun n => u n + v n) = seqMean u + seqMean v := by
  apply tendsto_nhds_unique (mean_limit _)
  refine ((mean_limit u).add (mean_limit v)).congr' (.of_forall fun n => ?_)
  simp [average, Finset.sum_add_distrib, ENNReal.add_div]

private theorem endpoint_limit {u : ℕ → ENNReal} {M : ENNReal} (hM : M ≠ ∞) (hu : ∀ n, u n ≤ M) :
    Tendsto (fun n : ℕ => u n / ((n+1:ℕ):ENNReal)) (seqFilter:Filter ℕ) (𝓝 0) := by
  apply Tendsto.mono_left _ (Ultrafilter.of_le _)
  have hrec : Tendsto (fun n : ℕ => (((n+1:ℕ):ENNReal))⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hhi : Tendsto (fun n : ℕ => M / ((n+1:ℕ):ENNReal)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,Function.comp_def] using ((ENNReal.continuous_const_mul hM).tendsto 0).comp hrec
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
    (fun _ => zero_le) (fun n => ENNReal.div_le_div_right (hu n) _)

-- The two end terms are the entire discrepancy between the shifted and unshifted averages.
private theorem mean_shift {u : ℕ → ENNReal} {M : ENNReal} (hM : M ≠ ∞) (hu : ∀ n, u n ≤ M) :
    seqMean (fun n => u (n+1)) = seqMean u := by
  have hz := endpoint_limit hM (fun _ : ℕ => hu 0)
  have he := endpoint_limit hM (fun n => hu (n+1))
  have hs := (mean_limit (fun n => u (n+1))).add hz
  have ht := (mean_limit u).add he
  rw [add_zero] at hs ht
  refine tendsto_nhds_unique hs (ht.congr' (.of_forall fun n => ?_))
  change average u n + u (n + 1) / ((n+1:ℕ):ENNReal) =
    average (fun i => u (i+1)) n + u 0 / ((n+1:ℕ):ENNReal)
  simp only [average, ← ENNReal.add_div]
  congr 1
  rw [←Finset.sum_range_succ, Finset.sum_range_succ']

private theorem mean_mono {u v : ℕ → ENNReal} (h : ∀ n, u n ≤ v n) : seqMean u ≤ seqMean v := by
  apply le_of_tendsto_of_tendsto (mean_limit u) (mean_limit v)
  exact .of_forall fun n => ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ => h i) _

private structure Mean (G : Type*) where
  val : (G → ENNReal) → ENNReal
  const : ∀ c, val (fun _ => c) = c
  add : ∀ u v, val (fun x => u x + v x) = val u + val v
  mono : ∀ {u v}, (∀ x, u x ≤ v x) → val u ≤ val v

private def ShiftInv {G : Type*} [AddCommGroup G] (m : Mean G) (k : G) : Prop :=
  ∀ (f : G → ENNReal) (M : ENNReal), M ≠ ∞ → (∀ x, f x ≤ M) →
    m.val (fun x => f (k+x)) = m.val f

private noncomputable def average_generator {G : Type*} [AddCommGroup G] (m : Mean G) (k : G) :
    Mean G where
  val f := seqMean (fun n => m.val (fun x => f (n • k + x)))
  const c := by simp [m.const,mean_const]
  add u v := by
    change seqMean (fun n => m.val (fun x => u (n • k + x) + v (n • k + x))) = _
    simp_rw [m.add]
    exact mean_add _ _
  mono h := mean_mono fun _ => m.mono fun _ => h _

private theorem inv_generator {G : Type*} [AddCommGroup G] (m : Mean G) (k : G) :
    ShiftInv (average_generator m k) k := by
  intro f M hM hf
  let u (n : ℕ) := m.val (fun x => f (n • k + x))
  have hb (n : ℕ) : u n ≤ M := (m.mono (v := fun _ => M) (fun x => hf _)).trans_eq (m.const M)
  have heq : (fun (n : ℕ) => m.val (fun x => f (k+(n • k+x)))) = (fun n => u (n+1)) := by
    funext n; congr 1; funext x
    simp [add_nsmul,add_comm,add_left_comm]
  change seqMean _ = seqMean u
  rw [heq]; exact mean_shift hM hb

private theorem inv_previous {G : Type*} [AddCommGroup G] (m : Mean G) (k a : G)
    (ha : ShiftInv m a) : ShiftInv (average_generator m k) a := by
  intro f M hM hf
  change seqMean _ = seqMean _
  congr 1; funext n
  convert ha (fun x => f (n • k + x)) M hM (fun _ => hf _) using 2
  funext x; abel

private theorem mean_finite {G : Type*} [AddCommGroup G] (F : Finset G) :
    ∃ m : Mean G, ∀ k ∈ F, ShiftInv m k := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun f => f 0,fun _ => rfl,fun _ _ => rfl,fun h => h 0⟩,by simp⟩
  | insert k F _ ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨average_generator m k, ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact inv_generator m a
    · exact inv_previous m k a (hm a ha)

-- Any abelian group admits a normalized positive linear mean invariant on bounded inputs.
private theorem abelian_mean (G : Type*) [AddCommGroup G] :
    ∃ m : Mean G, ∀ k, ShiftInv m k := by
  classical
  choose m hm using fun F : Finset G => mean_finite F
  let u : Ultrafilter (Finset G) := Ultrafilter.of atTop
  let L (f : G → ENNReal) := (u.map (fun F => (m F).val f)).lim
  have lim (f : G → ENNReal) : Tendsto (fun F => (m F).val f) (u:Filter _) (𝓝 (L f)) :=
    (u.map _).le_nhds_lim
  let M : Mean G := {
    val := L
    const := fun c => tendsto_nhds_unique (lim _) (tendsto_const_nhds.congr'
      (.of_forall fun F => ((m F).const c).symm))
    add := fun f g => tendsto_nhds_unique (lim _) (((lim f).add (lim g)).congr'
      (.of_forall fun F => ((m F).add f g).symm))
    mono := fun {f g} h => le_of_tendsto_of_tendsto (lim f) (lim g) (.of_forall fun F => (m F).mono h)
  }
  refine ⟨M, ?_⟩
  intro k f B hB hf
  have hev : ∀ᶠ F : Finset G in atTop, k ∈ F := by
    filter_upwards [eventually_ge_atTop ({k} : Finset G)] with F h
    exact Finset.singleton_subset_iff.mp h
  exact tendsto_nhds_unique (lim _) ((lim f).congr'
    ((hev.filter_mono (Ultrafilter.of_le _)).mono fun F hF => (hm F k hF f B hB hf).symm))

private def Charge (ν : Set Plane → ENNReal) : Prop :=
  ν ∅ = 0 ∧ (∀ A B, Disjoint A B → ν (A ∪ B) = ν A + ν B) ∧
    (∀ A, NullMeasurableSet A volume → ν A = volume A)
private theorem charge_mono {ν : Set Plane → ENNReal} (hν : Charge ν)
    {A B : Set Plane} (h : A ⊆ B) : ν A ≤ ν B := by
  have he : A ∪ (B \ A) = B := union_sdiff_cancel h
  rw [←he,hν.2.1 _ _ disjoint_sdiff_right]
  exact le_self_add
private def boundedInv (ν : Set Plane → ENNReal) (g : Plane ≃ᵢ Plane) : Prop :=
  ∀ A : Set Plane, IsBounded A → ν (g '' A) = ν A

-- Agreement and invariance on bounded sets suffice even for unbounded null-measurable sets.
theorem complete_charge {ν : Set Plane → ENNReal} (hν : Charge ν)
    (hinv : ∀ g, boundedInv ν g) : ∃ μ, OMA.S_mo_337847.IsBanachMeasure μ := by
  let D (n : ℕ) := ball (0 : Plane) (n : ℝ)
  let νn (A : Set Plane) (n : ℕ) := ν (A ∩ D n)
  let μ (A : Set Plane) := ⨆ n, νn A n
  have Dmono : Monotone D := fun i j h => ball_subset_ball (by exact_mod_cast h)
  have smono (A : Set Plane) : Monotone (fun n => A ∩ D n) :=
    fun _ _ h => inter_subset_inter_right _ (Dmono h)
  have mono (A : Set Plane) : Monotone (νn A) := fun _ _ h => charge_mono hν (smono A h)
  have local_le {A B : Set Plane} (hB : IsBounded B) (hBA : B ⊆ A) : ν B ≤ μ A := by
    obtain ⟨r,hr⟩ := hB.subset_ball (0 : Plane)
    obtain ⟨n,hn⟩ := exists_nat_gt r
    exact le_trans (charge_mono hν (subset_inter hBA (hr.trans (ball_subset_ball hn.le)))) (le_iSup (νn A) n)
  have invle (g : Plane ≃ᵢ Plane) (A : Set Plane) : μ A ≤ μ (g '' A) := by
    apply iSup_le
    intro n
    have hB : IsBounded (A ∩ D n) := isBounded_ball.subset inter_subset_right
    rw [show νn A n = ν (g '' (A ∩ D n)) from (hinv g _ hB).symm]
    exact local_le (g.isometry.lipschitz.isBounded_image hB) (image_mono inter_subset_left)
  refine ⟨μ,?_,?_,?_,?_⟩
  · simp [μ,νn,hν.1]
  · intro A B hd
    change (⨆ n, ν ((A ∪ B) ∩ D n)) = (⨆ n, νn A n) + ⨆ n, νn B n
    rw [ENNReal.iSup_add_iSup_of_monotone (mono A) (mono B)]
    congr 1
    funext n
    rw [union_inter_distrib_right, hν.2.1 _ _ (hd.mono inter_subset_left inter_subset_left)]
  · intro g A
    apply le_antisymm _ (invle g A)
    have he : g.symm '' (g '' A) = A := by
      ext x
      constructor
      · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩; simpa using hy
      · intro hx; exact ⟨g x,⟨x,hx,rfl⟩,g.symm_apply_apply x⟩
    simpa only [he] using invle g.symm (g '' A)
  · intro A hA
    have hcover : (⋃ n, A ∩ D n) = A := by
      rw [←inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
    change (⨆ n, ν (A ∩ D n)) = volume A
    calc
      _ = ⨆ n, volume (A ∩ D n) := by
        congr 1; funext n
        exact hν.2.2 _ (hA.inter measurableSet_ball.nullMeasurableSet)
      _ = volume (⋃ n, A ∩ D n) := (Monotone.measure_iUnion (smono A)).symm
      _ = _ := congrArg volume hcover

private abbrev Motion := Plane ≃ᵢ Plane
private noncomputable def lin (g : Motion) : Plane ≃ₗᵢ[ℝ] Plane :=
  g.toRealAffineIsometryEquiv.linearIsometryEquiv
private theorem affine_eq (g : Motion) (x : Plane) : g x = lin g x + g 0 := by
  simpa [lin] using g.toRealAffineIsometryEquiv.map_vadd (0:Plane) x

private theorem lin_trans (g h : Motion) : lin (g.trans h) = (lin g).trans (lin h) := by
  apply LinearIsometryEquiv.ext
  intro x
  have he := affine_eq (g.trans h) x
  change h (g x) = lin (g.trans h) x + h (g 0) at he
  rw [affine_eq h (g x),affine_eq g x,map_add,affine_eq h (g 0)] at he
  change lin (g.trans h) x = lin h (lin g x)
  rw [add_assoc] at he
  exact add_right_cancel he.symm

private noncomputable def motionDet (g : Motion) : ℝ := LinearMap.det (lin g).toLinearMap
private theorem det_nz (g : Motion) : motionDet g ≠ 0 := (lin g).toLinearEquiv.isUnit_det'.ne_zero
private theorem det_trans (g h : Motion) : motionDet (g.trans h) = motionDet h * motionDet g := by
  unfold motionDet
  rw [lin_trans]
  exact LinearMap.det_comp _ _
private theorem det_symm (g : Motion) : motionDet g.symm = (motionDet g)⁻¹ := by
  have hi : lin (g.trans g.symm) = LinearIsometryEquiv.refl ℝ Plane := by
    apply LinearIsometryEquiv.ext
    intro x
    have h := affine_eq (g.trans g.symm) x
    change g.symm (g x) = lin (g.trans g.symm) x + g.symm (g 0) at h
    simpa using h.symm
  have he := det_trans g g.symm
  unfold motionDet at he
  rw [hi] at he
  change LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane) = motionDet g.symm * motionDet g at he
  rw [LinearMap.det_id] at he
  exact (eq_div_iff (det_nz g)).mpr he.symm |>.trans (one_div _)

private noncomputable def tr (t : Plane) : Motion :=
  (AffineIsometryEquiv.constVAdd ℝ Plane t).toIsometryEquiv
private theorem tr_apply (t x : Plane) : tr t x = t+x := rfl
private instance : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩
private noncomputable def orient : Orientation ℝ Plane (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
private noncomputable def rot (a : Real.Angle) : Motion := (orient.rotation a).toIsometryEquiv
private theorem rot_apply (a : Real.Angle) (x : Plane) : rot a x = orient.rotation a x := rfl
private theorem rot_comp (a b : Real.Angle) (x : Plane) : rot a (rot b x) = rot (a+b) x := by
  exact orient.rotation_rotation a b x

private theorem motion_preserving (g : Motion) : MeasurePreserving g volume volume := by
  have h := (measurePreserving_add_right (volume : Measure Plane) (g 0)).comp (lin g).measurePreserving
  have he : (fun x : Plane => x + g 0) ∘ (lin g) = g := funext fun x => (affine_eq g x).symm
  rwa [he] at h

private theorem charge_image {ν : Set Plane → ENNReal} (hν : Charge ν) (g : Motion)
    {A : Set Plane} (hA : NullMeasurableSet A volume) : ν (g '' A) = volume A := by
  rw [←g.preimage_symm]
  rw [hν.2.2 _ (hA.preimage (motion_preserving g.symm).quasiMeasurePreserving)]
  exact (motion_preserving g.symm).measure_preimage hA

private theorem uniform_ball_bound {ν : Set Plane → ENNReal} (hν : Charge ν)
    {A : Set Plane} (hA : IsBounded A) : ∃ M : ENNReal, M ≠ ∞ ∧ ∀ g : Motion, ν (g '' A) ≤ M := by
  obtain ⟨r,hr⟩ := hA.subset_ball (0:Plane)
  refine ⟨volume (ball (0:Plane) r),measure_ball_lt_top.ne, fun g => ?_⟩
  exact (charge_mono hν (image_mono hr)).trans_eq (charge_image hν g measurableSet_ball.nullMeasurableSet)

private theorem pos_invariant {ν : Set Plane → ENNReal}
    (ht : ∀ t, boundedInv ν (tr t)) (hr : ∀ a, boundedInv ν (rot a))
    (g : Motion) (hg : 0 < motionDet g) : boundedInv ν g := by
  obtain ⟨a,ha⟩ := orient.exists_linearIsometryEquiv_eq_of_det_pos hg
  intro A hA
  have hfun : (g : Plane → Plane) = tr (g 0) ∘ rot a := by
    funext x
    rw [affine_eq g x]
    change lin g x + g 0 = g 0 + orient.rotation a x
    rw [ha,add_comm]
  have he : g '' A = tr (g 0) '' (rot a '' A) := by
    exact (congrArg (fun f : Plane → Plane => f '' A) hfun).trans (image_image (tr (g 0)) (rot a) A).symm
  rw [he, ht _ _ ((rot a).isometry.lipschitz.isBounded_image hA), hr _ _ hA]

private noncomputable def average_charge {G : Type*} (m : Mean G) (s : G → Motion)
    (ν : Set Plane → ENNReal) (A : Set Plane) := m.val (fun i => ν (s i '' A))

private theorem average_is_charge {G : Type*} (m : Mean G) (s : G → Motion)
    {ν : Set Plane → ENNReal} (hν : Charge ν) : Charge (average_charge m s ν) := by
  refine ⟨?_,?_,?_⟩
  · simp [average_charge,hν.1,m.const]
  · intro A B hd
    unfold average_charge
    have he (i : G) : ν (s i '' (A ∪ B)) = ν (s i '' A) + ν (s i '' B) := by
      rw [image_union]
      exact hν.2.1 _ _ (hd.image (s i).injective.injOn (subset_univ A) (subset_univ B))
    simp_rw [he]
    exact m.add _ _
  · intro A hA
    simp [average_charge,charge_image hν _ hA,m.const]

private theorem image_trans (g h : Motion) (A : Set Plane) :
    h '' (g '' A) = (g.trans h) '' A := image_image _ _ _

private theorem average_invariant {G : Type*} [AddCommGroup G]
    (m : Mean G) (hm : ∀ k, ShiftInv m k) (s : G → Motion)
    (comp : ∀ i k x, s i (s k x) = s (k+i) x)
    {ν : Set Plane → ENNReal} (hν : Charge ν) (k : G) : boundedInv (average_charge m s ν) (s k) := by
  intro A hA
  obtain ⟨M,hM,hbound⟩ := uniform_ball_bound hν hA
  have he (i : G) : s i '' (s k '' A) = s (k+i) '' A := by
    rw [image_image]
    exact congrArg (fun f : Plane → Plane => f '' A) (funext (comp i k))
  change m.val (fun i => ν (s i '' (s k '' A))) = m.val (fun i => ν (s i '' A))
  simp_rw [he]
  exact hm k _ M hM (fun i => hbound (s i))

private theorem pos_charge : ∃ ν : Set Plane → ENNReal, Charge ν ∧
    ∀ g : Motion, 0 < motionDet g → boundedInv ν g := by
  obtain ⟨ν,hν⟩ := exists_charge
  obtain ⟨mt,hmt⟩ := abelian_mean Plane
  let τ := average_charge mt tr ν
  have hτ : Charge τ := average_is_charge mt tr hν
  have htrans (t : Plane) : boundedInv τ (tr t) := by
    apply average_invariant mt hmt tr _ hν t
    intro i k x; simp only [tr_apply]; abel
  obtain ⟨mr,hmr⟩ := abelian_mean Real.Angle
  let ρ := average_charge mr rot τ
  have hρ : Charge ρ := average_is_charge mr rot hτ
  have hrot (k : Real.Angle) : boundedInv ρ (rot k) :=
    average_invariant mr hmr rot (fun i k x => by rw [rot_comp, add_comm i k]) hτ k
  have htr (t : Plane) : boundedInv ρ (tr t) := by
    intro A hA
    change mr.val (fun i => τ (rot i '' (tr t '' A))) = mr.val (fun i => τ (rot i '' A))
    congr 1; funext i
    have he : rot i '' (tr t '' A) = tr (rot i t) '' (rot i '' A) := by
      rw [image_image,image_image]
      apply congrArg (fun f : Plane → Plane => f '' A)
      funext x
      simp only [tr_apply,rot_apply,map_add]
    rw [he,htrans _ _ ((rot i).isometry.lipschitz.isBounded_image hA)]
  exact ⟨ρ,hρ,fun g hg => pos_invariant htr hrot g hg⟩

private noncomputable def pairMean : Mean Bool where
  val f := (f false + f true) / 2
  const c := by rw [←mul_two, ENNReal.mul_div_cancel_right] <;> norm_num
  add u v := by
    rw [←ENNReal.add_div]
    congr 1
    change (u false + v false) + (u true + v true) = (u false + u true) + (v false + v true)
    ac_rfl
  mono h := ENNReal.div_le_div_right (add_le_add (h false) (h true)) _

-- An orientation-reversing motion represents the second coset of the positive subgroup.
private theorem invariant_charge : ∃ ν : Set Plane → ENNReal, Charge ν ∧ ∀ g, boundedInv ν g := by
  obtain ⟨ν,hν,hpos⟩ := pos_charge
  by_cases allpos : ∀ g : Motion, 0 < motionDet g
  · exact ⟨ν,hν,fun g => hpos g (allpos g)⟩
  push Not at allpos
  obtain ⟨J,hJ'⟩ := allpos
  have hJ : motionDet J < 0 := lt_of_le_of_ne hJ' (det_nz J)
  let s (b : Bool) : Motion := if b then J else IsometryEquiv.refl Plane
  let σ := average_charge pairMean s ν
  have σeq (A : Set Plane) : σ A = (ν A + ν (J '' A))/2 := by
    change (ν (id '' A) + ν (J '' A))/2 = _
    rw [image_id]
  refine ⟨σ,average_is_charge pairMean s hν,?_⟩
  intro g A hA
  rw [σeq,σeq]
  have hJA : IsBounded (J '' A) := J.isometry.lipschitz.isBounded_image hA
  have cancel (h : Motion) : (J.symm.trans h) '' (J '' A) = h '' A := by
    rw [image_image]
    apply congrArg (fun f : Plane → Plane => f '' A)
    funext x; simp
  by_cases hg : 0 < motionDet g
  · have hk : 0 < motionDet (J.symm.trans (g.trans J)) := by
      rw [det_trans,det_trans,det_symm]
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hJ hg) (inv_lt_zero.mpr hJ)
    have he := hpos _ hk _ hJA
    rw [cancel,←image_trans] at he
    rw [hpos _ hg _ hA,he]
  · have hn : motionDet g < 0 := lt_of_le_of_ne (le_of_not_gt hg) (det_nz g)
    have h1 : 0 < motionDet (J.symm.trans g) := by
      rw [det_trans,det_symm]; exact mul_pos_of_neg_of_neg hn (inv_lt_zero.mpr hJ)
    have h2 : 0 < motionDet (g.trans J) := by
      rw [det_trans]; exact mul_pos_of_neg_of_neg hJ hn
    have e1 := hpos _ h1 _ hJA
    rw [cancel] at e1
    have e2 := hpos _ h2 _ hA
    rw [←image_trans] at e2
    rw [e1,e2,add_comm]

private theorem banach_exists : ∃ μ, OMA.S_mo_337847.IsBanachMeasure μ := by
  obtain ⟨ν,hν,hinv⟩ := invariant_charge
  exact complete_charge hν hinv

-- A rational-linear functional with dense kernel and a prescribed unit shift.
private theorem coloring : ∃ A : Set Plane, ∀ δ : ℝ, 0 < δ →
    ∃ t : Plane, ‖t‖ < δ ∧ ∀ y : Plane, t + y ∈ A ↔ y ∉ A := by
  let p := (Algebra.linearMap ℚ ℝ).range
  have hi : Real.sqrt 2 ∉ p := by
    rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, hq⟩
  obtain ⟨f,hzero,hone⟩ := LinearMap.exists_extend_of_notMem (0 : p →ₗ[ℚ] ℚ) hi 1
  have hrat (q : ℚ) : f (q : ℝ) = 0 := by
    have hmem : (q : ℝ) ∈ p := ⟨q, rfl⟩
    exact DFunLike.congr_fun hzero ⟨_,hmem⟩
  refine ⟨{y | ⌊f (y 0)⌋ % 2 = 0}, ?_⟩
  intro δ hδ
  obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn (show -Real.sqrt 2 < δ - Real.sqrt 2 by linarith)
  let t : Plane := EuclideanSpace.single 0 (Real.sqrt 2 + (q:ℝ))
  refine ⟨t, ?_, ?_⟩
  · simp only [t, PiLp.norm_single, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  · intro y
    change ⌊f ((t + y) 0)⌋ % 2 = 0 ↔ ¬ ⌊f (y 0)⌋ % 2 = 0
    have ht : (t + y) 0 = (Real.sqrt 2 + (q:ℝ)) + y 0 := by simp [t, EuclideanSpace.single ]
    rw [ht, map_add, map_add, hone, hrat, add_zero, add_comm 1, Int.floor_add_one]
    omega

open OMA.S_mo_337847
private theorem mass_mono {μ : Set Plane → ENNReal} (hm : IsBanachMeasure μ)
    {U V : Set Plane} (h : U ⊆ V) : μ U ≤ μ V := by
  have he : U ∪ (V \ U) = V := Set.union_sdiff_cancel h
  have hd : Disjoint U (V \ U) := Set.disjoint_left.mpr fun _ hz hz' => hz'.2 hz
  rw [←he, hm.2.1 U (V \ U) hd]
  exact le_self_add

private theorem ball_mass {μ : Set Plane → ENNReal} (hm : IsBanachMeasure μ) (x : Plane) (r : ℝ) :
    μ (ball x r) = volume (ball x r) :=
  hm.2.2.2 _ measurableSet_ball.nullMeasurableSet

private theorem split_mass {μ : Set Plane → ENNReal} (hm : IsBanachMeasure μ)
    (B C : Set Plane) : μ (B ∩ C) + μ (B ∩ Cᶜ) = μ B := by
  have he : (B ∩ C) ∪ (B ∩ Cᶜ) = B := by ext z; grind
  have hd : Disjoint (B ∩ C) (B ∩ Cᶜ) := Set.disjoint_left.mpr fun _ hz hz' => hz'.2 hz.2
  exact (hm.2.1 _ _ hd).symm.trans (congrArg μ he)

-- A color and its translate are disjoint copies inside a slightly larger disk.
private theorem twice_le {μ : Set Plane → ENNReal} (hm : IsBanachMeasure μ)
    {C : Set Plane} (hs : ∀ δ : ℝ, 0 < δ → ∃ t : Plane, ‖t‖ < δ ∧ ∀ y, t+y ∈ C ↔ y ∉ C)
    (x : Plane) (r : ℝ) : μ (ball x r ∩ C) + μ (ball x r ∩ C) ≤ volume (ball x r) := by
  have bound (s : ℝ) (hrs : r < s) :
      μ (ball x r ∩ C) + μ (ball x r ∩ C) ≤ volume (ball x s) := by
    obtain ⟨t,ht,hc⟩ := hs (s-r) (sub_pos.mpr hrs)
    let g : Plane ≃ᵢ Plane := (AffineIsometryEquiv.constVAdd ℝ Plane t).toIsometryEquiv
    have hImage : g '' (ball x r ∩ C) ⊆ ball x s ∩ Cᶜ := by
      rintro _ ⟨y, ⟨hy,hyC⟩,rfl⟩
      change t+y ∈ ball x s ∩ Cᶜ
      refine ⟨?_, fun h => (hc y).mp h hyC⟩
      change dist (t+y) x < s
      have hd : dist (t+y) y = ‖t‖ := by simp [dist_eq_norm]
      have htri := dist_triangle (t+y) y x
      change dist y x < r at hy
      linarith
    have hswap := mass_mono hm hImage
    rw [hm.2.2.1 g _] at hswap
    have hinc : ball x r ∩ C ⊆ ball x s ∩ C :=
      Set.inter_subset_inter_left C (ball_subset_ball hrs.le)
    calc
      _ ≤ μ (ball x s ∩ C) + μ (ball x s ∩ Cᶜ) := add_le_add (mass_mono hm hinc) hswap
      _ = μ (ball x s) := split_mass hm _ _
      _ = _ := ball_mass hm x s
  have hcont : Continuous (fun s : ℝ => volume (ball x s)) := by
    simp only [EuclideanSpace.volume_ball_fin_two]
    exact (ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).comp ((ENNReal.continuous_pow 2).comp ENNReal.continuous_ofReal)
  exact ge_of_tendsto (hcont.continuousWithinAt (s := Ioi r)).tendsto
    ((show ∀ᶠ s in 𝓝[>] r, r < s from self_mem_nhdsWithin).mono fun s hs => bound s hs)

private theorem half_ratio {μ : Set Plane → ENNReal} (hm : IsBanachMeasure μ)
    {C : Set Plane} (hs : ∀ δ : ℝ, 0 < δ → ∃ t : Plane, ‖t‖ < δ ∧ ∀ y, t+y ∈ C ↔ y ∉ C)
    (x : Plane) {r : ℝ} (hr : 0 < r) :
    μ (ball x r ∩ C) / μ (ball x r) = 1 / 2 := by
  have hsc : ∀ δ : ℝ, 0 < δ → ∃ t : Plane, ‖t‖ < δ ∧ ∀ y, t+y ∈ Cᶜ ↔ y ∉ Cᶜ := by
    intro δ hd
    obtain ⟨t, ht, hc⟩ := hs δ hd
    exact ⟨t,ht,fun y => not_congr (hc y)⟩
  let a := μ (ball x r ∩ C)
  let b := μ (ball x r ∩ Cᶜ)
  let v := μ (ball x r)
  have hv : v = volume (ball x r) := ball_mass hm x r
  have hvf : v ≠ ∞ := hv ▸ measure_ball_lt_top.ne
  have hvp : v ≠ 0 := by rw [hv, EuclideanSpace.volume_ball_fin_two]; positivity
  have hab : a+b = v := split_mass hm _ _
  have ha : a+a ≤ v := hv.symm ▸ twice_le hm hs x r
  have hb : b+b ≤ v := hv.symm ▸ twice_le hm hsc x r
  have haf : a ≠ ∞ := ne_top_of_le_ne_top hvf (hab ▸ le_self_add)
  have hbf : b ≠ ∞ := ne_top_of_le_ne_top hvf (hab ▸ le_add_self)
  have habr := congrArg ENNReal.toReal hab
  rw [ENNReal.toReal_add haf hbf] at habr
  have har := ENNReal.toReal_mono hvf ha
  have hbr := ENNReal.toReal_mono hvf hb
  rw [ENNReal.toReal_add haf haf] at har
  rw [ENNReal.toReal_add hbf hbf] at hbr
  have heq : a = b := (ENNReal.toReal_eq_toReal_iff' haf hbf).mp (by linarith)
  change a / v = 1 / 2
  apply (ENNReal.div_eq_div_iff (by norm_num) (by norm_num) hvp hvf).mpr
  rw [two_mul, mul_one, ←hab, heq]

theorem exists_everywhere_half : ∃ C : Set Plane, ∀ μ, IsBanachMeasure μ →
    ∀ x, HasDensity μ C x (1/2) := by
  obtain ⟨C,hC⟩ := coloring
  refine ⟨C, fun μ hm x => ?_⟩
  exact tendsto_const_nhds.congr' ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).mono fun r hr =>
    (half_ratio hm hC x hr).symm)

theorem counterexample_of_existence (exists_measure : ∃ μ, IsBanachMeasure μ) :
    ¬ (∀ μ, IsBanachMeasure μ → ∀ C : Set Plane, μ {x | ¬ (HasDensity μ C x 0 ∨ HasDensity μ C x 1)} = 0) := by
  obtain ⟨μ,hm⟩ := exists_measure
  obtain ⟨C,hC⟩ := exists_everywhere_half
  intro hall
  have failure : {x | ¬ (HasDensity μ C x 0 ∨ HasDensity μ C x 1)} = univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    rintro (h | h)
    · have heq := tendsto_nhds_unique (hC μ hm x) h
      norm_num at heq
    · have heq := tendsto_nhds_unique (hC μ hm x) h
      norm_num at heq
  have hbad := hall μ hm C
  rw [failure] at hbad
  have hone := mass_mono hm (subset_univ (ball (0:Plane) 1))
  rw [hbad, ball_mass hm, EuclideanSpace.volume_ball_fin_two] at hone
  norm_num at hone
  exact (not_le_of_gt Real.pi_pos) hone

/-- The failure is already visible inside a bounded set, on an open disk of area π. -/
theorem bounded_counterexample : ∃ A : Set Plane, Bornology.IsBounded A ∧
    ∀ μ, IsBanachMeasure μ →
      ENNReal.ofReal Real.pi ≤ μ {x | ¬ (HasDensity μ A x 0 ∨ HasDensity μ A x 1)} := by
  obtain ⟨C,hC⟩ := exists_everywhere_half
  let D := ball (0 : Plane) 1
  refine ⟨C ∩ D, isBounded_ball.subset inter_subset_right, ?_⟩
  intro μ hm
  have hd (x : Plane) (hx : x ∈ D) : HasDensity μ (C ∩ D) x (1/2) := by
    obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hx)
    apply (hC μ hm x).congr'
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, r < s :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)
    filter_upwards [hev] with r hr
    have hrd : ball x r ⊆ D := (ball_subset_ball hr.le).trans hsub
    have heq : ball x r ∩ (C ∩ D) = ball x r ∩ C := by
      ext y
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hrd h.1⟩⟩
    simp [heq]
  have hsub : D ⊆ {x | ¬ (HasDensity μ (C ∩ D) x 0 ∨ HasDensity μ (C ∩ D) x 1)} := by
    intro x hx h
    rcases h with h | h <;> have he := tendsto_nhds_unique (hd x hx) h <;> norm_num at he
  have hv : μ D = ENNReal.ofReal Real.pi := by
    rw [ball_mass hm, EuclideanSpace.volume_ball_fin_two]
    norm_num
  rw [←hv]
  exact mass_mono hm hsub

end BanachDensity

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337847.main) :=
  BanachDensity.counterexample_of_existence BanachDensity.banach_exists

