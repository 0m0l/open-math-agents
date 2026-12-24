import OMAStatements.S_mo_122200

open OMA.S_mo_122200
open scoped InnerProductSpace Cardinal
open Set Cardinal

namespace OMA.Mo122200

private noncomputable def refl {n : ℕ} (w z : Ambient n) : Ambient n :=
  z - (2 * ⟪w, z⟫_ℝ / ⟪w, w⟫_ℝ) • w

private lemma refl_inner {n : ℕ} (w z v : Ambient n) (hw : ⟪w, w⟫_ℝ ≠ 0) :
    ⟪refl w z, refl w v⟫_ℝ = ⟪z, v⟫_ℝ := by
  simp only [refl, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm z w]
  field_simp
  <;> ring

private lemma frames {n : ℕ} (hn : 2 < n) (i : Fin n) (y : UnitSphere n) :
    ∃ F : ℝ → Fin n → UnitSphere n,
      (∀ t, F t i = y) ∧
      (∀ j, j ≠ i → Function.Injective (fun t => F t j)) ∧
      ∀ t j k, j ≠ k → ⟪(F t j : Ambient n), (F t k : Ambient n)⟫_ℝ = 0 := by
  classical
  have hy : ‖(y : Ambient n)‖ = 1 := by simpa using y.property
  have ho : Orthonormal ℝ (({i} : Set (Fin n)).domRestrict
      (fun _ => (y : Ambient n))) := by
    rw [orthonormal_iff_ite]
    intro a b
    have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.mp a.property).trans
      (Set.mem_singleton_iff.mp b.property).symm)
    subst b
    simp [real_inner_self_eq_norm_sq, hy, Set.domRestrict]
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (Ambient n) = Fintype.card (Fin n))
  obtain ⟨k, hk⟩ : ∃ k : Fin n, k ≠ i := by
    by_contra! h
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i} := by
      intro j _
      simp [h j]
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  obtain ⟨l, hli, hlk⟩ : ∃ l : Fin n, l ≠ i ∧ l ≠ k := by
    by_contra! h
    have hh : Set.univ ⊆ ({i,k} : Set (Fin n)) := by
      intro j _
      by_cases hj : j = i
      · simp [hj]
      · simp [h j hj]
    have hc : Fintype.card (Fin n) ≤ 2 := by
      have hh' : (Finset.univ : Finset (Fin n)) ⊆ {i,k} := by
        intro j hj
        simpa using hh (Set.mem_univ j)
      exact (Finset.card_le_card hh').trans (by simp [Ne.symm hk])
    simp at hc
    omega
  let c (t : ℝ) (j : Fin n) : ℝ := if j = i then 0 else if j = k then Real.exp t else 1
  let w (t : ℝ) : Ambient n := b.repr.symm (WithLp.toLp 2 (c t))
  have hw (t : ℝ) (j : Fin n) : ⟪w t, b j⟫_ℝ = c t j := by
    rw [real_inner_comm]
    simpa [w] using (b.repr_apply_apply (w t) j).symm
  have hl (t : ℝ) : ⟪w t, b l⟫_ℝ = 1 := by simp [hw, c, hli, hlk]
  have hwne (t : ℝ) : ⟪w t, w t⟫_ℝ ≠ 0 := by
    intro h
    have hz : w t = 0 := by simpa [real_inner_self_eq_norm_sq] using h
    simpa [hz] using hl t
  let F (t : ℝ) (j : Fin n) : UnitSphere n := ⟨refl (w t) (b j), by
    have he := refl_inner (w t) (b j) (b j) (hwne t)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one j] at he
    simp only [Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg (refl (w t) (b j))]⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro t
    apply Subtype.ext
    change refl (w t) (b i) = _
    rw [refl, hw]
    simp [c, hb i (Set.mem_singleton i)]
  · intro j hj s t hst
    have he : refl (w s) (b j) = refl (w t) (b j) := congrArg Subtype.val hst
    unfold refl at he
    have hvec := sub_right_inj.mp he
    have ha := congrArg (fun v : Ambient n => ⟪v, b l⟫_ℝ) hvec
    simp only [real_inner_smul_left, hl, mul_one] at ha
    have haj : 2 * ⟪w s, b j⟫_ℝ / ⟪w s, w s⟫_ℝ ≠ 0 := by
      rw [hw]
      apply div_ne_zero (mul_ne_zero (by norm_num) _) (hwne s)
      by_cases h : j = k <;> simp [c, hj, h, hk, Real.exp_ne_zero]
    rw [← ha] at hvec
    have hww := smul_right_injective (Ambient n) haj hvec
    have hh := congrArg (fun v : Ambient n => ⟪v, b k⟫_ℝ) hww
    simpa [hw, c, hk] using hh
  · intro t j k hjk
    change ⟪refl (w t) (b j), refl (w t) (b k)⟫_ℝ = 0
    rw [refl_inner _ _ _ (hwne t)]
    exact b.orthonormal.inner_eq_zero hjk

private lemma coding (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
    [T2Space X] {A : Type} [TopologicalSpace A] (e : ℝ → A) (p : A → ℝ)
    (hp : Continuous p) (he : Function.LeftInverse p e) :
    ∃ (D : Set A) (g : D → X), Continuous g ∧ Function.Bijective g := by
  classical
  obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis X
  letI : Countable B := hBc
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat B
  let code (x : X) (m : ℕ) : Bool := decide (∃ b : B, idx b = m ∧ x ∈ (b : Set X))
  have hbit (x : X) (b : B) : code x (idx b) = true ↔ x ∈ (b : Set X) := by
    simp only [code, decide_eq_true_eq]
    exact ⟨fun ⟨d, hd, hx⟩ => hidx hd ▸ hx, fun hx => ⟨b, rfl, hx⟩⟩
  have hc : Function.Injective code := by
    intro x y hxy
    by_contra hne
    obtain ⟨V, hV, hx, hVsub⟩ :=
      hB.exists_subset_of_mem_open (show x ∈ ({y} : Set X)ᶜ by simpa using hne)
        isClosed_singleton.isOpen_compl
    let b : B := ⟨V, hV⟩
    have hb := (hbit x b).mpr hx
    rw [hxy] at hb
    simpa using hVsub ((hbit y b).mp hb)
  let H := cantorSetHomeomorphNatToBool
  let f (x : X) : A := e (H.symm (code x) : ℝ)
  have hf : Function.Injective f :=
    he.injective.comp (Subtype.val_injective.comp (H.symm.injective.comp hc))
  let E := Equiv.ofInjective f hf
  let g : Set.range f → X := E.symm
  have hg (x : X) : g ⟨f x, ⟨x, rfl⟩⟩ = x := E.symm_apply_apply x
  have hfg (a : Set.range f) : f (g a) = (a : A) :=
    congrArg Subtype.val (E.apply_symm_apply a)
  have hmem (a : Set.range f) : p (a : A) ∈ cantorSet := by
    rw [← hfg a]
    change p (e _) ∈ _
    rw [he]
    exact (H.symm (code (g a))).property
  let q (a : Set.range f) : cantorSet := ⟨p (a : A), hmem a⟩
  have hq : Continuous q := (hp.comp continuous_subtype_val).subtype_mk _
  have hqg (a : Set.range f) : H (q a) = code (g a) := by
    apply H.symm.injective
    rw [H.symm_apply_apply]
    apply Subtype.ext
    change p (a : A) = (H.symm (code (g a)) : ℝ)
    rw [← hfg a]
    exact he _
  refine ⟨Set.range f, g, hB.continuous_iff.mpr ?_, E.symm.bijective⟩
  intro V hV
  let b : B := ⟨V, hV⟩
  have hcv : Continuous (fun a : Set.range f => H (q a) (idx b)) :=
    (continuous_apply _).comp (H.continuous.comp hq)
  convert (isOpen_discrete ({true} : Set Bool)).preimage hcv using 1
  ext a
  change g a ∈ V ↔ H (q a) (idx b) ∈ ({true} : Set Bool)
  rw [hqg, Set.mem_singleton_iff, hbit]

set_option maxHeartbeats 1500000 in
private lemma matching {ι X : Type} [Fintype ι] [Nonempty (ι × X)]
    (R : (ι → X) → Prop) (hcard : #(ι × X) ≤ 𝔠)
    (hfamily : ∀ i y, ∃ F : ℝ → ι → X,
      (∀ t, F t i = y) ∧
      (∀ j, j ≠ i → Function.Injective (fun t => F t j)) ∧ ∀ t, R (F t)) :
    ∃ S : Set (ι → X), (∀ i, Function.Bijective (fun f : S => f.1 i)) ∧
      ∀ f : S, R f.1 := by
  classical
  let O := Cardinal.continuum.{0}.ord.ToType
  have hO : #O = 𝔠 := Cardinal.mk_ord_toType _
  obtain ⟨emb⟩ : Nonempty ((ι × X) ↪ O) := (Cardinal.le_def _ _).mp (by simpa only [hO] using hcard)
  let d : O → ι × X := Function.invFun emb
  have hd : Function.Surjective d := (Function.leftInverse_invFun emb.injective).surjective
  let Fresh (a : O) (prev : ∀ b : O, b < a → Option (ι → X)) (f : ι → X) :=
    ∀ (b : O) (hb : b < a) (g : ι → X), prev b hb = some g → ∀ j, f j ≠ g j
  let Good (a : O) (prev : ∀ b : O, b < a → Option (ι → X)) (f : ι → X) :=
    R f ∧ f (d a).1 = (d a).2 ∧ Fresh a prev f
  let step (a : O) (prev : ∀ b : O, b < a → Option (ι → X)) : Option (ι → X) :=
    if h : ∃ f, Good a prev f then some (Classical.choose h) else none
  let wf : WellFounded (fun a b : O => a < b) := wellFounded_lt
  let run : O → Option (ι → X) := wf.fix step
  have hrun (a : O) : run a = step a (fun b _ => run b) :=
    WellFounded.fix_eq wf step a
  have hgood (a : O) (f : ι → X) (hf : run a = some f) :
      Good a (fun b _ => run b) f := by
    rw [hrun] at hf
    dsimp only [step] at hf
    split at hf
    · rename_i h
      cases hf
      exact Classical.choose_spec h
    · contradiction
  have hex (a : O) (prev : ∀ b : O, b < a → Option (ι → X))
      (hold : ∀ b hb g, prev b hb = some g → g (d a).1 ≠ (d a).2) :
      ∃ f, Good a prev f := by
    obtain ⟨F, hF, hinj, hR⟩ := hfamily (d a).1 (d a).2
    suffices ∃ t, Fresh a prev (F t) by
      obtain ⟨t, ht⟩ := this
      exact ⟨F t, hR t, hF t, ht⟩
    by_contra! h
    have hc (t : ℝ) : ∃ q : ι × Set.Iio a, ∃ g,
        q.1 ≠ (d a).1 ∧ prev q.2 q.2.property = some g ∧ F t q.1 = g q.1 := by
      have ht := h t
      dsimp only [Fresh] at ht
      push Not at ht
      obtain ⟨b, hb, g, hg, hj⟩ := ht
      obtain ⟨j, hj⟩ := hj
      refine ⟨(j, ⟨b, hb⟩), g, ?_, hg, hj⟩
      intro hj'
      change j = (d a).1 at hj'
      rw [hj', hF] at hj
      exact hold b hb g hg hj.symm
    choose q hq using hc
    have hqinj : Function.Injective q := by
      intro s t hst
      obtain ⟨gs, hs, hgs, hes⟩ := hq s
      obtain ⟨gt, ht, hgt, het⟩ := hq t
      rw [← hst] at hgt het
      have hEq := Option.some.inj (hgs.symm.trans hgt)
      exact hinj (q s).1 hs (hes.trans (hEq ▸ het.symm))
    have hsmall : #(Set.Iio a) < 𝔠 := by
      have h := Cardinal.mk_Iio_lt a (by rw [hO]; exact (Ordinal.type_toType _).symm)
      simpa only [hO] using h
    have hi : #ι < 𝔠 := by
      rw [Cardinal.mk_fintype]
      exact Cardinal.nat_lt_continuum _
    have hprod : #(ι × Set.Iio a) < 𝔠 := by
      simpa only [Cardinal.mk_prod, Cardinal.lift_id] using
        (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hi hsmall)
    have hle := Cardinal.mk_le_of_injective hqinj
    rw [Cardinal.mk_real] at hle
    exact (not_lt_of_ge hle) hprod
  let S : Set (ι → X) := {f | ∃ a : O, run a = some f}
  refine ⟨S, ?_, ?_⟩
  · intro j
    constructor
    · intro f g hfg
      obtain ⟨a, ha⟩ := f.property
      obtain ⟨b, hb⟩ := g.property
      rcases lt_trichotomy a b with hab | hab | hab
      · exact False.elim ((hgood b g hb).2.2 a hab f ha j hfg.symm)
      · subst b
        exact Subtype.ext (Option.some.inj (ha.symm.trans hb))
      · exact False.elim ((hgood a f ha).2.2 b hab g hb j hfg)
    · intro y
      obtain ⟨a, ha⟩ := hd (j, y)
      by_cases h : ∃ b : O, b < a ∧ ∃ g, run b = some g ∧ g j = y
      · obtain ⟨b, _, g, hg, hj⟩ := h
        exact ⟨⟨g, b, hg⟩, hj⟩
      · have hx : ∃ f, Good a (fun b _ => run b) f := by
          apply hex
          intro b hb g hg he
          exact h ⟨b, hb, g, hg, by simpa [ha] using he⟩
        have hval : run a = some (Classical.choose hx) := by
          rw [hrun]
          exact dif_pos hx
        refine ⟨⟨_, a, hval⟩, ?_⟩
        simpa [ha] using (Classical.choose_spec hx).2.1
  · intro f
    obtain ⟨a, ha⟩ := f.property
    exact (hgood a f ha).1

end OMA.Mo122200

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_122200.main := by
  classical
  intro n hn
  let R (f : Fin n → UnitSphere n) : Prop :=
    ∀ j k, j ≠ k → ⟪(f j : Ambient n), (f k : Ambient n)⟫_ℝ = 0
  let i : Fin n := ⟨0, by omega⟩
  let y : UnitSphere n := ⟨EuclideanSpace.single i 1, by simp⟩
  letI : Nonempty (Fin n × UnitSphere n) := ⟨i, y⟩
  obtain ⟨D₀, g₀, _, hg₀⟩ := OMA.Mo122200.coding (Fin n × UnitSphere n)
    (id : ℝ → ℝ) id continuous_id (fun _ => rfl)
  have hc : #(Fin n × UnitSphere n) ≤ 𝔠 := by
    rw [← Cardinal.mk_real]
    exact Cardinal.mk_le_of_injective
      (Subtype.val_injective.comp (Equiv.ofBijective g₀ hg₀).symm.injective)
  obtain ⟨S, hS, hR⟩ := OMA.Mo122200.matching R hc (OMA.Mo122200.frames hn)
  let j : Fin (n - 1) := ⟨0, by omega⟩
  obtain ⟨D, g, hg, hgb⟩ := OMA.Mo122200.coding S
    (EuclideanSpace.single j : ℝ → Ambient (n - 1)) (fun v => v j)
    (by fun_prop) (by intro t; simp)
  refine ⟨D, fun i x => (g x).1 i, ?_, ?_⟩
  · intro i
    exact ⟨(continuous_apply i).comp (continuous_subtype_val.comp hg), (hS i).comp hgb⟩
  · intro x i j hij
    exact hR (g x) i j hij
