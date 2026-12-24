import OMAStatements.S_mo_396286

open OMA.S_mo_396286
open Filter Topology Set Polynomial

namespace OMA.Aux

section Basic
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

lemma punct_neBot {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    (𝓝[Icc 0 T \ {t}] t).NeBot := by
  rw [← accPt_principal_iff_nhdsWithin]
  have hn : (Icc 0 T).Nontrivial := ⟨0, ⟨le_refl _, hT.le⟩, T, ⟨hT.le, le_refl _⟩, hT.ne⟩
  exact (isPreconnected_Icc.preperfect_of_nontrivial hn) t ht

lemma ev_mem {T t : ℝ} : ∀ᶠ s in 𝓝[Icc 0 T \ {t}] t, s ∈ Icc 0 T := by
  filter_upwards [self_mem_nhdsWithin] with s hs using hs.1

lemma ev_ne {T t : ℝ} : ∀ᶠ s in 𝓝[Icc 0 T \ {t}] t, s ≠ t := by
  filter_upwards [self_mem_nhdsWithin] with s hs using hs.2

lemma hd_unique [T2Space F] {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) {f : ℝ → F}
    {a b : F} (h1 : HasDerivOn T f a t) (h2 : HasDerivOn T f b t) : a = b := by
  have := punct_neBot hT ht
  exact tendsto_nhds_unique h1 h2

lemma hd_congr {T t : ℝ} (ht : t ∈ Icc 0 T) {f g : ℝ → F}
    {a : F} (h1 : HasDerivOn T f a t) (h2 : EqOn f g (Icc 0 T)) : HasDerivOn T g a t := by
  refine Tendsto.congr' ?_ h1
  filter_upwards [ev_mem] with s hs
  rw [h2 hs, h2 ht]

lemma hd_add [ContinuousAdd F] {T t : ℝ} {f g : ℝ → F}
    {a b : F} (h1 : HasDerivOn T f a t) (h2 : HasDerivOn T g b t) :
    HasDerivOn T (fun s => f s + g s) (a + b) t := by
  refine Tendsto.congr ?_ (Tendsto.add h1 h2)
  intro s
  rw [← smul_add, add_sub_add_comm]

lemma hd_smul [ContinuousConstSMul ℂ F] {T t : ℝ} {f : ℝ → F}
    {a : F} (r : ℂ) (h1 : HasDerivOn T f a t) :
    HasDerivOn T (fun s => r • f s) (r • a) t := by
  refine Tendsto.congr ?_ (Tendsto.const_smul h1 r)
  intro s
  rw [← smul_sub, smul_comm]

lemma hd_zero {T t : ℝ} : HasDerivOn T (fun _ => (0 : F)) 0 t := by
  unfold HasDerivOn
  simp only [sub_self, smul_zero]
  exact tendsto_const_nhds

lemma hd_sum [ContinuousAdd F] {T t : ℝ} {ι : Type*} (S : Finset ι)
    {f : ι → ℝ → F} {a : ι → F}
    (h : ∀ i ∈ S, HasDerivOn T (f i) (a i) t) :
    HasDerivOn T (fun s => ∑ i ∈ S, f i s) (∑ i ∈ S, a i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hd_zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact hd_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma const_of_deriv_zero {T : ℝ} (hT : 0 < T) {h : ℝ → ℂ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivOn T h 0 t) : ∀ t ∈ Icc 0 T, h t = h 0 := by
  have key : ∀ t ∈ Icc 0 T, HasDerivWithinAt h 0 (Icc 0 T) t := by
    intro t ht
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine Tendsto.congr ?_ (hd t ht)
    intro s
    simp [slope, vsub_eq_sub]
  refine constant_of_derivWithin_zero (fun t ht => (key t ht).differentiableWithinAt) ?_
  intro t ht
  exact (key t (Ico_subset_Icc_self ht)).derivWithin
    (uniqueDiffOn_Icc hT t (Ico_subset_Icc_self ht))

lemma jets_unique [T2Space F] {T : ℝ} (hT : 0 < T) {k : ℕ} {d d' : ℕ → ℝ → F}
    (h : IsCkJet T k d) (h' : IsCkJet T k d') (h0 : EqOn (d 0) (d' 0) (Icc 0 T)) :
    ∀ j ≤ k, EqOn (d j) (d' j) (Icc 0 T) := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj t ht
    have h1 := hd_congr ht (h.deriv j hj t ht) (ih (by omega))
    exact hd_unique hT ht h1 (h'.deriv j hj t ht)

lemma sol_add [ContinuousAdd F] {T : ℝ} {k : ℕ} {c : ℕ → ℂ} {A : ℝ → F → F}
    (hA : ∀ t a b, A t (a + b) = A t a + A t b) {t₀ : ℝ} {x y : Fin k → F}
    {d e : ℕ → ℝ → F} (hd : IsSolutionJet T k c A t₀ x d) (he : IsSolutionJet T k c A t₀ y e) :
    IsSolutionJet T k c A t₀ (x + y) (fun j t => d j t + e j t) where
  jet := ⟨fun j hj t ht => hd_add (hd.jet.deriv j hj t ht) (he.jet.deriv j hj t ht),
    fun j hj => (hd.jet.cont j hj).add (he.jet.cont j hj)⟩
  eqn := by
    intro t ht
    simp only [smul_add, Finset.sum_add_distrib, hd.eqn t ht, he.eqn t ht, hA]
  data := by intro j; simp [hd.data j, he.data j]

lemma sol_smul [ContinuousConstSMul ℂ F] {T : ℝ} {k : ℕ} {c : ℕ → ℂ} {A : ℝ → F → F}
    (hA : ∀ t (r : ℂ) a, A t (r • a) = r • A t a) {t₀ : ℝ} {x : Fin k → F} (r : ℂ)
    {d : ℕ → ℝ → F} (hd : IsSolutionJet T k c A t₀ x d) :
    IsSolutionJet T k c A t₀ (r • x) (fun j t => r • d j t) where
  jet := ⟨fun j hj t ht => hd_smul r (hd.jet.deriv j hj t ht),
    fun j hj => (hd.jet.cont j hj).const_smul r⟩
  eqn := by
    intro t ht
    simp only [hA, ← hd.eqn t ht, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  data := by intro j; simp [hd.data j]

end Basic

section Joint
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E] [BarrelledSpace ℂ E]

/-- Banach-Steinhaus: pointwise bounded functionals can be evaluated along convergent vectors. -/
lemma joint (S : Set ℝ) (l : ℝ → E → ℂ) (hl : ∀ s ∈ S, ∃ L : E →L[ℂ] ℂ, ∀ z, L z = l s z)
    (hb : ∀ z, ∃ C, ∀ s ∈ S, ‖l s z‖ ≤ C) {α : Type*} {G : Filter α} {σ : α → ℝ}
    (hσ : ∀ᶠ a in G, σ a ∈ S) {g : α → E} {z : E} (hg : Tendsto g G (𝓝 z)) {w : ℂ}
    (h : Tendsto (fun a => l (σ a) z) G (𝓝 w)) :
    Tendsto (fun a => l (σ a) (g a)) G (𝓝 w) := by
  choose! L hL using hl
  have hue : UniformEquicontinuous ((↑) ∘ fun s : S => L s : S → E → ℂ) := by
    refine (norm_withSeminorms ℂ ℂ).banach_steinhaus ?_
    intro _ x
    obtain ⟨C, hC⟩ := hb x
    refine ⟨C, ?_⟩
    rintro _ ⟨s, rfl⟩
    simpa [hL s s.2] using hC s s.2
  have he := hue.equicontinuous 0
  rw [Metric.equicontinuousAt_iff_right] at he
  have hg0 : Tendsto (fun a => g a - z) G (𝓝 0) := by
    simpa using hg.sub_const z
  have h0 : Tendsto (fun a => l (σ a) (g a) - l (σ a) z) G (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hg0.eventually (he ε hε), hσ] with a ha hs
    have := ha ⟨σ a, hs⟩
    simp only [Function.comp, map_zero] at this
    rw [dist_comm] at this
    rw [← hL _ hs, ← hL _ hs, ← map_sub]
    exact this
  simpa using h0.add h

end Joint

/-- Punctured neighbourhoods of `t` in `[0,T]`. -/
abbrev pf (T t : ℝ) : Filter ℝ := 𝓝[Icc 0 T \ {t}] t

section Algebra

lemma telesc {k : ℕ} (hk : 0 < k) (a : ℕ → ℕ → ℂ) (ha : ∀ i m, k < i + m → a i m = 0) :
    ∑ i ∈ Finset.range k, ∑ m ∈ Finset.range k, (a i (m + 1) - a (i + 1) m) =
      ∑ m ∈ Finset.range (k + 1), a 0 m - ∑ i ∈ Finset.range (k + 1), a i 0 := by
  have h1 : ∀ i, ∑ m ∈ Finset.range k, a i (m + 1) =
      ∑ m ∈ Finset.range k, a i m + a i k - a i 0 := by
    intro i
    rw [← Finset.sum_range_succ, Finset.sum_range_succ' (fun m => a i m) k]; ring
  have h2 : ∀ m, ∑ i ∈ Finset.range k, a (i + 1) m =
      ∑ i ∈ Finset.range k, a i m + a k m - a 0 m := by
    intro m
    rw [← Finset.sum_range_succ (fun i => a i m), Finset.sum_range_succ' (fun i => a i m) k]; ring
  have h3 : ∑ i ∈ Finset.range k, a i k = a 0 k := by
    refine Finset.sum_eq_single 0 (fun i _ hi => ha _ _ (by omega)) ?_
    intro h; exact absurd (Finset.mem_range.2 hk) h
  have h4 : ∑ m ∈ Finset.range k, a k m = a k 0 := by
    refine Finset.sum_eq_single 0 (fun i _ hi => ha _ _ (by omega)) ?_
    intro h; exact absurd (Finset.mem_range.2 hk) h
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i m => a (i + 1) m)]
  simp only [h1, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, h3, h4,
    Finset.sum_range_succ]
  rw [Finset.sum_comm (f := fun i m => a m i)]
  ring

lemma tri_sum {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ} {c : ℕ → ℂ}
    (hcz : ∀ j, k < j → c j = 0) (e : ℕ → V) {i : ℕ} (hi : i < k) :
    ∑ l ∈ Finset.range k, c (l + (k - 1 - i) + 1) • e l =
      ∑ l ∈ Finset.range i, c (k - i + l) • e l + c k • e i := by
  have hs : Finset.range (i + 1) ⊆ Finset.range k := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hs, Finset.sum_range_succ]
  · congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      congr 2; omega
    · congr 2; omega
  · intro l _ hl
    rw [Finset.mem_range] at hl
    rw [hcz _ (by omega), zero_smul]

lemma tri {k : ℕ} {c : ℕ → ℂ} (hck : c k ≠ 0) (hcz : ∀ j, k < j → c j = 0) (β : ℕ → ℂ)
    (h : ∀ i < k, ∑ l ∈ Finset.range k, c (l + (k - 1 - i) + 1) * β l = 0) :
    ∀ i < k, β i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have h1 := h i hi
    have h2 := tri_sum hcz β hi
    simp only [smul_eq_mul] at h2
    rw [h2, Finset.sum_eq_zero, zero_add] at h1
    · exact (mul_eq_zero.1 h1).resolve_left hck
    · intro l hl
      rw [Finset.mem_range] at hl
      rw [ih l hl (by omega), mul_zero]

noncomputable def solveE {V : Type*} [AddCommGroup V] [Module ℂ V] (k : ℕ) (c : ℕ → ℂ)
    (H : ℕ → V) : ℕ → V
  | i => (c k)⁻¹ • (H i - ∑ l : Fin i, c (k - i + l) • solveE k c H l)
termination_by i => i
decreasing_by exact l.2

lemma solveE_spec {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ} {c : ℕ → ℂ}
    (H : ℕ → V) (i : ℕ) :
    solveE k c H i =
      (c k)⁻¹ • (H i - ∑ l ∈ Finset.range i, c (k - i + l) • solveE k c H l) := by
  rw [solveE, Finset.sum_range (fun l => c (k - i + l) • solveE k c H l)]

lemma solveE_sum {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ} {c : ℕ → ℂ}
    (hck : c k ≠ 0) (hcz : ∀ j, k < j → c j = 0) (H : ℕ → V) {i : ℕ} (hi : i < k) :
    ∑ l ∈ Finset.range k, c (l + (k - 1 - i) + 1) • solveE k c H l = H i := by
  rw [tri_sum hcz _ hi, solveE_spec H i, smul_inv_smul₀ hck]
  abel

end Algebra

section Main

variable {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [UniformSpace Φ] [IsUniformAddGroup Φ]
  [ContinuousSMul ℂ Φ]

omit [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ] in
lemma hd_eval {T t : ℝ} {D : ℝ → WeakDual ℂ Φ} {D' : WeakDual ℂ Φ} (h : HasDerivOn T D D' t)
    (z : Φ) : HasDerivOn T (fun s => D s z) (D' z) t :=
  ((WeakDual.eval_continuous z).tendsto D').comp h

omit [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ] in
lemma hd_of_eval {T t : ℝ} {D : ℝ → WeakDual ℂ Φ} {D' : WeakDual ℂ Φ}
    (h : ∀ z, HasDerivOn T (fun s => D s z) (D' z) t) : HasDerivOn T D D' t := by
  unfold HasDerivOn
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  exact h

omit [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ] in
lemma cont_eval {S : Set ℝ} {D : ℝ → WeakDual ℂ Φ} (h : ContinuousOn D S) (z : Φ) :
    ContinuousOn (fun s => D s z) S :=
  (WeakDual.eval_continuous z).comp_continuousOn h

omit [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ] in
lemma cont_of_eval {S : Set ℝ} {D : ℝ → WeakDual ℂ Φ}
    (h : ∀ z, ContinuousOn (fun s => D s z) S) : ContinuousOn D S := by
  intro s hs
  unfold ContinuousWithinAt
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  exact fun z => h z s hs

lemma product_rule [BarrelledSpace ℂ Φ] {T t : ℝ} (ht : t ∈ Icc 0 T)
    {D : ℝ → WeakDual ℂ Φ} {D' : WeakDual ℂ Φ} (hc : ContinuousOn D (Icc 0 T))
    (hD : HasDerivOn T D D' t) {v : ℝ → Φ} {v' : Φ} (hv : HasDerivOn T v v' t) :
    HasDerivOn T (fun s => D s (v s)) (D' (v t) + D t v') t := by
  have hb : ∀ z, ∃ C, ∀ s ∈ Icc 0 T, ‖D s z‖ ≤ C := fun z =>
    isCompact_Icc.exists_bound_of_continuousOn (cont_eval hc z)
  have h1 : Tendsto (fun s => D s v') (pf T t) (𝓝 (D t v')) :=
    (cont_eval hc v' t ht).mono_left (nhdsWithin_mono _ sdiff_subset)
  have h2 := joint (Icc 0 T) (fun s z => D s z)
    (fun s _ => ⟨WeakDual.toStrongDual (D s), fun _ => rfl⟩) hb ev_mem hv h1
  refine Tendsto.congr ?_ ((hd_eval hD (v t)).add h2)
  intro s
  simp only [map_smul, map_sub, smul_eq_mul]
  ring

variable {T : ℝ} {k : ℕ} {c : ℕ → ℂ} {A : ℝ → Φ →L[ℂ] Φ}

/-- The bilinear concomitant is constant along pairs of solutions. -/
lemma concomitant [BarrelledSpace ℂ Φ] (hT : 0 < T) (hk : 0 < k)
    (hcz : ∀ j, k < j → c j = 0) {x : Fin k → WeakDual ℂ Φ}
    {D : ℕ → ℝ → WeakDual ℂ Φ}
    (hD : IsSolutionJet T k (fun j => (-1) ^ j * c j) (fun t => adjointOp (A t)) 0 x D)
    {s : ℝ} {y : Fin k → Φ} {v : ℕ → ℝ → Φ}
    (hv : IsSolutionJet T k c (fun t φ => A t φ) s y v) : ∀ t ∈ Icc 0 T,
    ∑ i ∈ Finset.range k, ∑ m ∈ Finset.range k, ((-1) ^ i * c (i + m + 1)) * D i t (v m t) =
    ∑ i ∈ Finset.range k, ∑ m ∈ Finset.range k, ((-1) ^ i * c (i + m + 1)) * D i 0 (v m 0) := by
  refine const_of_deriv_zero hT
    (h := fun t => ∑ i ∈ Finset.range k, ∑ m ∈ Finset.range k,
      ((-1) ^ i * c (i + m + 1)) * D i t (v m t)) ?_
  intro t ht
  have h1 : HasDerivOn T (fun t => ∑ i ∈ Finset.range k, ∑ m ∈ Finset.range k,
      ((-1) ^ i * c (i + m + 1)) * D i t (v m t))
      (∑ i ∈ Finset.range k, ∑ m ∈ Finset.range k,
        ((-1) ^ i * c (i + m + 1)) • (D (i + 1) t (v m t) + D i t (v (m + 1) t))) t := by
    refine hd_sum _ fun i hi => hd_sum _ fun m hm => ?_
    rw [Finset.mem_range] at hi hm
    exact hd_smul ((-1) ^ i * c (i + m + 1))
      (product_rule ht (hD.jet.cont i hi.le) (hD.jet.deriv i hi t ht) (hv.jet.deriv m hm t ht))
  have h2 := telesc hk (fun i m => ((-1) ^ i * c (i + m)) * D i t (v m t))
    (fun i m h => by simp [hcz _ h])
  have e1 : ∑ m ∈ Finset.range (k + 1), ((-1) ^ 0 * c (0 + m)) * D 0 t (v m t) =
      D 0 t (A t (v 0 t)) := by
    rw [← hv.eqn t ht, map_sum]
    exact Finset.sum_congr rfl fun m _ => by simp
  have e2 : ∑ i ∈ Finset.range (k + 1), ((-1) ^ i * c (i + 0)) * D i t (v 0 t) =
      D 0 t (A t (v 0 t)) := by
    have h3 := congrArg (fun f : WeakDual ℂ Φ => f (v 0 t)) (hD.eqn t ht)
    have h4 : (adjointOp (A t) (D 0 t)) (v 0 t) = D 0 t (A t (v 0 t)) := rfl
    rw [h4] at h3
    rw [← h3]
    change _ = (WeakDual.toStrongDual (∑ j ∈ Finset.range (k + 1), ((-1) ^ j * c j) • D j t)) _
    rw [map_sum, _root_.sum_apply]
    exact Finset.sum_congr rfl fun m _ => by simp
  rw [e1, e2, sub_self] at h2
  rw [← h2]
  convert h1 using 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  have e3 : i + 1 + m = i + m + 1 := by ring
  rw [e3, ← add_assoc, smul_eq_mul, pow_succ]
  ring

end Main

section Flow

variable {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [UniformSpace Φ] [IsUniformAddGroup Φ]
  [ContinuousSMul ℂ Φ] [T2Space Φ]

/-- A chosen solution operator for the primal problem, for all initial times. -/
structure Setup (T : ℝ) (k : ℕ) (c : ℕ → ℂ) (A : ℝ → Φ →L[ℂ] Φ)
    (q : ℝ → (Fin k → Φ) → ℕ → ℝ → Φ) : Prop where
  hT : 0 < T
  hk : 0 < k
  hck : c k ≠ 0
  hcz : ∀ j, k < j → c j = 0
  hA : ∀ φ, ContinuousOn (fun t => A t φ) (Icc 0 T)
  hq : ∀ s ∈ Icc 0 T, ∀ y, IsSolutionJet T k c (fun t φ => A t φ) s y (q s y)
  hu : ∀ s ∈ Icc 0 T, ∀ y d, IsSolutionJet T k c (fun t φ => A t φ) s y d →
    EqOn (d 0) (q s y 0) (Icc 0 T)
  hc : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, Continuous fun y => q s y 0 t

variable {T : ℝ} {k : ℕ} {c : ℕ → ℂ} {A : ℝ → Φ →L[ℂ] Φ} {q : ℝ → (Fin k → Φ) → ℕ → ℝ → Φ}

omit [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ] in
lemma Setup.uniqJ (h : Setup T k c A q) {s : ℝ} (hs : s ∈ Icc 0 T) {y : Fin k → Φ}
    {d : ℕ → ℝ → Φ} (hd : IsSolutionJet T k c (fun t φ => A t φ) s y d) :
    ∀ j ≤ k, EqOn (d j) (q s y j) (Icc 0 T) :=
  jets_unique h.hT hd.jet (h.hq s hs y).jet (h.hu s hs y d hd)

omit [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ] in
lemma Setup.flow (h : Setup T k c A q) {s r : ℝ} (hs : s ∈ Icc 0 T) (hr : r ∈ Icc 0 T)
    (y : Fin k → Φ) : ∀ j ≤ k, EqOn (q s y j) (q r (fun m => q s y m r) j) (Icc 0 T) :=
  h.uniqJ hr ⟨(h.hq s hs y).jet, (h.hq s hs y).eqn, fun _ => rfl⟩

lemma Setup.lin [BarrelledSpace ℂ (Fin k → Φ)] [PolynormableSpace ℂ Φ]
    (h : Setup T k c A q) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∀ j ≤ k, ∀ t ∈ Icc 0 T, ∃ L : (Fin k → Φ) →L[ℂ] Φ, ∀ y, L y = q s y j t := by
  intro j
  induction j with
  | zero =>
    intro _ t ht
    refine ⟨⟨⟨⟨fun y => q s y 0 t, ?_⟩, ?_⟩, h.hc s hs t ht⟩, fun _ => rfl⟩
    · intro x y
      exact (h.uniqJ hs (sol_add (fun t a b => map_add (A t) a b) (h.hq s hs x) (h.hq s hs y))
        0 (Nat.zero_le _) ht).symm
    · intro r x
      exact (h.uniqJ hs (sol_smul (fun t r a => map_smul (A t) r a) r (h.hq s hs x))
        0 (Nat.zero_le _) ht).symm
  | succ j ih =>
    intro hj t ht
    have ih' := ih (by omega)
    choose! L hL using ih'
    have := punct_neBot h.hT ht
    have hlim : Tendsto (fun (r : ℝ) (y : Fin k → Φ) =>
        ((((r - t)⁻¹ : ℝ) : ℂ) • (L r - L t)) y) (pf T t) (𝓝 (fun y => q s y (j + 1) t)) := by
      rw [tendsto_pi_nhds]
      intro y
      refine Tendsto.congr' ?_ ((h.hq s hs y).jet.deriv j hj t ht)
      filter_upwards [ev_mem] with r hr
      simp [hL r hr, hL t ht]
    exact ⟨continuousLinearMapOfTendsto _ hlim, fun _ => rfl⟩

/-- The functional transported to initial time `s`. -/
noncomputable def Lam (k : ℕ) (c : ℕ → ℂ) (q : ℝ → (Fin k → Φ) → ℕ → ℝ → Φ)
    (X : ℕ → WeakDual ℂ Φ) (s : ℝ) (y : Fin k → Φ) : ℂ :=
  ∑ i ∈ Finset.range k, ∑ m ∈ Finset.range k, ((-1) ^ i * c (i + m + 1)) * X i (q s y m 0)

variable {X : ℕ → WeakDual ℂ Φ}

omit [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ] [T2Space Φ] in
lemma Setup.zero_mem (h : Setup T k c A q) : (0 : ℝ) ∈ Icc 0 T := ⟨le_refl _, h.hT.le⟩

lemma Setup.lamL [BarrelledSpace ℂ (Fin k → Φ)] [PolynormableSpace ℂ Φ]
    (h : Setup T k c A q) (X : ℕ → WeakDual ℂ Φ) :
    ∀ s ∈ Icc 0 T, ∃ L : (Fin k → Φ) →L[ℂ] ℂ, ∀ y, L y = Lam k c q X s y := by
  intro s hs
  have h1 := fun j (hj : j ≤ k) => h.lin hs j hj 0 h.zero_mem
  choose! L hL using h1
  refine ⟨∑ i ∈ Finset.range k, ∑ m ∈ Finset.range k,
    ((-1) ^ i * c (i + m + 1)) • (WeakDual.toStrongDual (X i)).comp (L m), fun y => ?_⟩
  simp only [_root_.sum_apply, Lam]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  simp [hL m hm.le y]

omit [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ] in
lemma Setup.lam_flow (h : Setup T k c A q) {s r : ℝ} (hs : s ∈ Icc 0 T) (hr : r ∈ Icc 0 T)
    (y : Fin k → Φ) : Lam k c q X r (fun m => q s y m r) = Lam k c q X s y := by
  unfold Lam
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [h.flow hs hr y m hm.le h.zero_mem]

omit [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ] [T2Space Φ] in
lemma Setup.state (h : Setup T k c A q) {s : ℝ} (hs : s ∈ Icc 0 T) (y : Fin k → Φ) :
    (fun m : Fin k => q s y m s) = y := funext (h.hq s hs y).data

/-- pointwise boundedness of the transported functionals -/
def LamBdd (T : ℝ) (k : ℕ) (c : ℕ → ℂ) (q : ℝ → (Fin k → Φ) → ℕ → ℝ → Φ)
    (X : ℕ → WeakDual ℂ Φ) : Prop :=
  ∀ z, ∃ C, ∀ s ∈ Icc 0 T, ‖Lam k c q X s z‖ ≤ C

lemma Setup.lam_cont [BarrelledSpace ℂ (Fin k → Φ)] [PolynormableSpace ℂ Φ]
    (h : Setup T k c A q) (hb : LamBdd T k c q X) (z : Fin k → Φ) :
    ContinuousOn (fun s => Lam k c q X s z) (Icc 0 T) := by
  intro s hs
  have hL := h.lamL X
  have h1 : Tendsto (fun r => z - fun m : Fin k => q s z m r) (𝓝[Icc 0 T] s) (𝓝 0) := by
    have h2 : Tendsto (fun r => fun m : Fin k => q s z m r) (𝓝[Icc 0 T] s)
        (𝓝 (fun m : Fin k => q s z m s)) := by
      rw [tendsto_pi_nhds]
      exact fun m => (h.hq s hs z).jet.cont m m.2.le s hs
    rw [h.state hs z] at h2
    simpa using h2.const_sub z
  have h0 : Tendsto (fun r => Lam k c q X r 0) (𝓝[Icc 0 T] s) (𝓝 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with r hr
    obtain ⟨L, hL'⟩ := hL r hr
    rw [← hL', map_zero]
  have h3 := joint (Icc 0 T) (Lam k c q X) hL hb self_mem_nhdsWithin h1 h0
  have h4 := h3.add_const (Lam k c q X s z)
  rw [zero_add] at h4
  refine Tendsto.congr' ?_ h4
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨L, hL'⟩ := hL r hr
  rw [← h.lam_flow hs hr z, ← hL', ← hL', ← hL', map_sub]
  ring

lemma Setup.lam_deriv [BarrelledSpace ℂ (Fin k → Φ)] [PolynormableSpace ℂ Φ]
    (h : Setup T k c A q) (hb : LamBdd T k c q X) (y : Fin k → Φ) {s : ℝ}
    (hs : s ∈ Icc 0 T) :
    HasDerivOn T (fun r => Lam k c q X r y)
      (-Lam k c q X s (fun m => q s y (m + 1) s)) s := by
  have hL := h.lamL X
  have h1 : Tendsto (fun r => fun m : Fin k => (((r - s)⁻¹ : ℝ) : ℂ) • (q s y m r - q s y m s))
      (pf T s) (𝓝 (fun m : Fin k => q s y (m + 1) s)) := by
    rw [tendsto_pi_nhds]
    exact fun m => (h.hq s hs y).jet.deriv m m.2 s hs
  have h2 := joint (Icc 0 T) (Lam k c q X) hL hb ev_mem h1
    ((h.lam_cont hb _ s hs).mono_left (nhdsWithin_mono _ sdiff_subset))
  refine Tendsto.congr' ?_ h2.neg
  filter_upwards [ev_mem] with r hr
  obtain ⟨L, hL'⟩ := hL r hr
  have e1 : (fun m : Fin k => (((r - s)⁻¹ : ℝ) : ℂ) • (q s y m r - q s y m s)) =
      (((r - s)⁻¹ : ℝ) : ℂ) • ((fun m : Fin k => q s y m r) - y) := by
    funext m
    simp only [Pi.smul_apply, Pi.sub_apply]
    rw [(h.hq s hs y).data m]
  rw [e1, ← h.lam_flow hs hr y, ← hL', ← hL', ← hL', map_smul, map_sub]
  simp only [smul_eq_mul]
  ring

end Flow

section Exist

variable {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [UniformSpace Φ] [IsUniformAddGroup Φ]
  [ContinuousSMul ℂ Φ] [T2Space Φ]

/-- The vector with entry `z` in position `m` and `0` elsewhere. -/
noncomputable def sg (k m : ℕ) : Φ →L[ℂ] (Fin k → Φ) :=
  ContinuousLinearMap.pi fun j => if (j : ℕ) = m then ContinuousLinearMap.id ℂ Φ else 0

omit [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ] [T2Space Φ] in
lemma sg_apply (k m : ℕ) (z : Φ) (j : Fin k) :
    sg k m z j = if (j : ℕ) = m then z else 0 := by
  unfold sg
  rw [ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

/-- Evaluation of a curve of functionals. -/
noncomputable def evL (t : ℝ) (z : Φ) : (ℝ → WeakDual ℂ Φ) →ₗ[ℂ] ℂ where
  toFun f := f t z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of a functional. -/
noncomputable def evW (z : Φ) : WeakDual ℂ Φ →ₗ[ℂ] ℂ where
  toFun f := f z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {T : ℝ} {k : ℕ} {c : ℕ → ℂ} {A : ℝ → Φ →L[ℂ] Φ} {q : ℝ → (Fin k → Φ) → ℕ → ℝ → Φ}
  {X : ℕ → WeakDual ℂ Φ}

omit [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ] [T2Space Φ] in
/-- The derivative of the state with data `sg (k-1-i) z`. -/
lemma Setup.shift (h : Setup T k c A q) {i : ℕ} (hi : i < k) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Φ) :
    (fun m : Fin k => q t (sg k (k - 1 - i) z) (m + 1) t) =
      (if i + 1 < k then sg k (k - 1 - (i + 1)) z else sg k (k - 1) ((c k)⁻¹ • A t z)) -
        sg k (k - 1) (((c k)⁻¹ * c (k - 1 - i)) • z) := by
  have hk := h.hk
  have hs := h.hq t ht (sg k (k - 1 - i) z)
  have hval : ∀ j < k, q t (sg k (k - 1 - i) z) j t = if j = k - 1 - i then z else 0 := by
    intro j hj
    have := hs.data ⟨j, hj⟩
    rw [sg_apply] at this
    exact this
  funext m
  have hm := m.2
  rw [Pi.sub_apply, sg_apply]
  by_cases hmk : (m : ℕ) + 1 < k
  · have hne : ¬ (m : ℕ) = k - 1 := by omega
    rw [hval _ hmk, if_neg hne, sub_zero]
    by_cases hik : i + 1 < k
    · rw [if_pos hik, sg_apply]
      by_cases h1 : (m : ℕ) + 1 = k - 1 - i
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
    · rw [if_neg hik, sg_apply, if_neg hne, if_neg (by omega)]
  · have hmk' : (m : ℕ) + 1 = k := by omega
    have hme : (m : ℕ) = k - 1 := by omega
    rw [if_pos hme, hmk']
    have he := hs.eqn t ht
    rw [Finset.sum_range_succ] at he
    have hsum : ∑ j ∈ Finset.range k, c j • q t (sg k (k - 1 - i) z) j t =
        c (k - 1 - i) • z := by
      rw [Finset.sum_eq_single (k - 1 - i)]
      · rw [hval _ (by omega), if_pos rfl]
      · intro j hj hne
        rw [hval _ (Finset.mem_range.1 hj), if_neg hne, smul_zero]
      · intro hn
        exact absurd (Finset.mem_range.2 (by omega)) hn
    rw [hsum, hval 0 hk] at he
    have he2 : q t (sg k (k - 1 - i) z) k t =
        (c k)⁻¹ • (A t (if 0 = k - 1 - i then z else 0) - c (k - 1 - i) • z) := by
      rw [← he, add_sub_cancel_left, inv_smul_smul₀ h.hck]
    rw [he2]
    by_cases hik : i + 1 < k
    · rw [if_pos hik, sg_apply, if_neg (by omega), if_neg (by omega), map_zero, zero_sub,
        zero_sub, smul_neg, smul_smul]
    · rw [if_neg hik, sg_apply, if_pos hme, if_pos (by omega), smul_sub, smul_smul]

lemma Setup.exists_dual [BarrelledSpace ℂ (Fin k → Φ)] [PolynormableSpace ℂ Φ]
    (h : Setup T k c A q) (hb : LamBdd T k c q X) :
    ∃ D : ℕ → ℝ → WeakDual ℂ Φ,
      IsSolutionJet T k (fun j => (-1) ^ j * c j) (fun t => adjointOp (A t)) 0
        (fun i => X i) D := by
  have hk := h.hk
  have hL := h.lamL X
  choose! L hL using hL
  let H : ℕ → ℝ → WeakDual ℂ Φ := fun i t =>
    if i < k then StrongDual.toWeakDual ((L t).comp (sg k (k - 1 - i)))
    else (c k)⁻¹ • StrongDual.toWeakDual ((L t).comp ((sg k (k - 1)).comp (A t)))
  have H1 : ∀ i < k, ∀ t z, H i t z = L t (sg k (k - 1 - i) z) := by
    intro i hi t z
    simp only [H, if_pos hi]
    rfl
  have H2 : ∀ t z, H k t z = (c k)⁻¹ * L t (sg k (k - 1) (A t z)) := by
    intro t z
    simp only [H, if_neg (lt_irrefl k)]
    rfl
  let E := solveE k c H
  have hE : ∀ i t z, E i t z =
      (c k)⁻¹ * (H i t z - ∑ l ∈ Finset.range i, c (k - i + l) * E l t z) := by
    intro i t z
    have := congrArg (evL t z) (solveE_spec (k := k) (c := c) H i)
    simp only [map_smul, map_sub, map_sum, smul_eq_mul] at this
    exact this
  have hE0 : ∀ t z, E 0 t z = (c k)⁻¹ * L t (sg k (k - 1) z) := by
    intro t z
    rw [hE 0 t z, H1 0 hk]
    simp
  -- derivative of `H`
  have dH : ∀ i < k, ∀ t ∈ Icc 0 T, ∀ z, HasDerivOn T (fun s => H i s z)
      (-(H (i + 1) t z - c (k - 1 - i) * E 0 t z)) t := by
    intro i hi t ht z
    have h1 := h.lam_deriv hb (sg k (k - 1 - i) z) ht
    have h2 := hd_congr (g := fun s => H i s z) ht h1
      (fun s hs => by simp only [H1 i hi, hL s hs])
    have h3 : Lam k c q X t (fun m => q t (sg k (k - 1 - i) z) (m + 1) t) =
        H (i + 1) t z - c (k - 1 - i) * E 0 t z := by
      rw [h.shift hi ht z, ← hL t ht, map_sub, hE0]
      have h5 : L t (sg k (k - 1) (((c k)⁻¹ * c (k - 1 - i)) • z)) =
          c (k - 1 - i) * ((c k)⁻¹ * L t (sg k (k - 1) z)) := by
        rw [map_smul, map_smul, smul_eq_mul]; ring
      rw [h5]
      congr 1
      by_cases hik : i + 1 < k
      · rw [if_pos hik, H1 _ hik]
      · have : i + 1 = k := by omega
        rw [if_neg hik, this, H2, map_smul, map_smul, smul_eq_mul]
    rw [h3] at h2
    exact h2
  -- derivative of `E`
  have dE : ∀ i < k, ∀ t ∈ Icc 0 T, ∀ z, HasDerivOn T (fun s => E i s z)
      (-(E (i + 1) t z)) t := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi t ht z
      have h1 : HasDerivOn T (fun s => ∑ l ∈ Finset.range i, c (k - i + l) • E l s z)
          (∑ l ∈ Finset.range i, c (k - i + l) • (-(E (l + 1) t z))) t := by
        refine hd_sum _ fun l hl => ?_
        rw [Finset.mem_range] at hl
        exact hd_smul _ (ih l hl (by omega) t ht z)
      have h2 := hd_smul ((c k)⁻¹) (hd_add (dH i hi t ht z) (hd_smul (-1) h1))
      have h3 := hd_congr (g := fun s => E i s z) ht h2 (fun s _ => by
        simp only [hE i s z, smul_eq_mul]; ring)
      convert h3 using 1
      rw [hE (i + 1) t z, Finset.sum_range_succ']
      have h4 : ∑ l ∈ Finset.range i, c (k - (i + 1) + (l + 1)) * E (l + 1) t z =
          ∑ l ∈ Finset.range i, c (k - i + l) * E (l + 1) t z := by
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 2; omega
      have h5 : k - (i + 1) + 0 = k - 1 - i := by omega
      rw [h4, h5]
      simp only [smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
      ring
  -- continuity
  have cH : ∀ i ≤ k, ∀ z, ContinuousOn (fun s => H i s z) (Icc 0 T) := by
    intro i hi z
    rcases hi.lt_or_eq with hi | hi
    · refine (h.lam_cont hb (sg k (k - 1 - i) z)).congr fun s hs => ?_
      simp only [H1 i hi, hL s hs]
    · rw [hi]
      intro s hs
      have h1 : Tendsto (fun r => sg k (k - 1) (A r z)) (𝓝[Icc 0 T] s)
          (𝓝 (sg k (k - 1) (A s z))) :=
        ((sg k (k - 1)).continuous.tendsto _).comp (h.hA z s hs)
      have h2 := joint (Icc 0 T) (Lam k c q X) (h.lamL X) hb self_mem_nhdsWithin h1
        (h.lam_cont hb _ s hs)
      have h3 := h2.const_mul ((c k)⁻¹)
      change Tendsto _ _ (𝓝 (H k s z))
      rw [H2 s z, hL s hs]
      refine Tendsto.congr' ?_ h3
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [H2 r z, hL r hr]
  have cE : ∀ i ≤ k, ∀ z, ContinuousOn (fun s => E i s z) (Icc 0 T) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi z
      have h1 : ContinuousOn (fun s => (c k)⁻¹ *
          (H i s z - ∑ l ∈ Finset.range i, c (k - i + l) * E l s z)) (Icc 0 T) := by
        refine continuousOn_const.mul ((cH i hi z).sub (continuousOn_finsetSum _ fun l hl => ?_))
        rw [Finset.mem_range] at hl
        exact continuousOn_const.mul (ih l hl (by omega) z)
      exact h1.congr fun s _ => hE i s z
  refine ⟨fun i t => ((-1 : ℂ) ^ i) • E i t, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j hj t ht
    refine hd_of_eval fun z => ?_
    have h1 := hd_smul ((-1 : ℂ) ^ j) (dE j hj t ht z)
    have h2 : ((-1 : ℂ) ^ (j + 1) • E (j + 1) t) z = (-1 : ℂ) ^ j • (-(E (j + 1) t z)) := by
      change (-1 : ℂ) ^ (j + 1) • (E (j + 1) t z) = _
      simp only [smul_eq_mul, pow_succ]; ring
    rw [h2]
    exact h1
  · intro j hj
    refine cont_of_eval fun z => ?_
    exact (cE j hj z).const_smul ((-1 : ℂ) ^ j)
  · intro t ht
    refine ContinuousLinearMap.ext fun z => ?_
    have h1 : (∑ j ∈ Finset.range (k + 1), ((-1) ^ j * c j) • ((-1 : ℂ) ^ j) • E j t) z =
        ∑ j ∈ Finset.range (k + 1), c j * E j t z := by
      have := map_sum (evW z) (fun j => ((-1) ^ j * c j) • ((-1 : ℂ) ^ j) • E j t)
        (Finset.range (k + 1))
      refine this.trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change (-1) ^ j * c j * ((-1) ^ j * E j t z) = _
      have h2 : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by
        rw [← mul_pow]; simp
      linear_combination (c j * E j t z) * h2
    refine h1.trans ?_
    have h3 : (adjointOp (A t) (((-1 : ℂ) ^ 0) • E 0 t)) z = E 0 t (A t z) := by
      rw [pow_zero, one_smul]; rfl
    refine Eq.trans ?_ h3.symm
    rw [Finset.sum_range_succ, hE k t z, H2, hE0, mul_inv_cancel_left₀ h.hck]
    simp
  · intro j
    have h0 := h.zero_mem
    refine ContinuousLinearMap.ext fun z => ?_
    change (-1 : ℂ) ^ (j : ℕ) * E j 0 z = X j z
    have h1 := tri h.hck h.hcz (fun l => E l 0 z - (-1) ^ l * X l z) (by
      intro i hi
      simp only [mul_sub, Finset.sum_sub_distrib]
      have h2 := congrArg (evL 0 z) (solveE_sum h.hck h.hcz H hi)
      simp only [map_sum, map_smul, smul_eq_mul] at h2
      have h3 : ∑ l ∈ Finset.range k, c (l + (k - 1 - i) + 1) * E l 0 z = H i 0 z := h2
      rw [h3, H1 i hi, hL 0 h0, sub_eq_zero]
      unfold Lam
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single (k - 1 - i)]
      · have h4 := (h.hq 0 h0 (sg k (k - 1 - i) z)).data ⟨k - 1 - i, by omega⟩
        rw [sg_apply, if_pos rfl] at h4
        change q 0 _ (k - 1 - i) 0 = z at h4
        rw [h4]; ring
      · intro m hm hne
        have h4 := (h.hq 0 h0 (sg k (k - 1 - i) z)).data ⟨m, Finset.mem_range.1 hm⟩
        rw [sg_apply, if_neg hne] at h4
        change q 0 _ m 0 = 0 at h4
        rw [h4, map_zero, mul_zero]
      · intro hn
        exact absurd (Finset.mem_range.2 (by omega)) hn) j j.2
    have h2 : ((-1 : ℂ) ^ (j : ℕ)) * (-1) ^ (j : ℕ) = 1 := by
      rw [← mul_pow]; simp
    change E j 0 z - (-1) ^ (j : ℕ) * X j z = 0 at h1
    linear_combination (-1 : ℂ) ^ (j : ℕ) * h1 + X j z * h2

end Exist

section PartOne

variable {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [UniformSpace Φ] [IsUniformAddGroup Φ]
  [ContinuousSMul ℂ Φ]

variable {T : ℝ} {k : ℕ} {c : ℕ → ℂ} {A : ℝ → Φ →L[ℂ] Φ} {q : ℝ → (Fin k → Φ) → ℕ → ℝ → Φ}

lemma formula [BarrelledSpace ℂ Φ] (hT : 0 < T) (hk : 0 < k)
    (hcz : ∀ j, k < j → c j = 0) {x : Fin k → WeakDual ℂ Φ}
    {D : ℕ → ℝ → WeakDual ℂ Φ}
    (hD : IsSolutionJet T k (fun j => (-1) ^ j * c j) (fun t => adjointOp (A t)) 0 x D)
    {t : ℝ} (ht : t ∈ Icc 0 T) {φ : Φ} {d : ℕ → ℝ → Φ}
    (hd : IsSolutionJet T k c (fun t φ => A t φ) t
      (fun j => if (j : ℕ) + 1 = k then φ else 0) d) :
    c k * D 0 t φ = ∑ i : Fin k, ∑ m : Fin k,
      (-1) ^ (i : ℕ) * c (i + m + 1) * x i (d m 0) := by
  have h1 := concomitant hT hk hcz hD hd t ht
  have hval : ∀ m < k, d m t = if m + 1 = k then φ else 0 := fun m hm => hd.data ⟨m, hm⟩
  have h2 : ∑ i ∈ Finset.range k, ∑ m ∈ Finset.range k,
      ((-1) ^ i * c (i + m + 1)) * D i t (d m t) = c k * D 0 t φ := by
    rw [Finset.sum_eq_single 0, Finset.sum_eq_single (k - 1)]
    · rw [hval _ (by omega), if_pos (by omega)]
      have : 0 + (k - 1) + 1 = k := by omega
      rw [this]; simp
    · intro m hm hne
      rw [hval _ (Finset.mem_range.1 hm), if_neg (by omega), map_zero, mul_zero]
    · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
    · intro i hi hne
      refine Finset.sum_eq_zero fun m hm => ?_
      by_cases h3 : m + 1 = k
      · rw [hcz _ (by omega)]; simp
      · rw [hval _ (Finset.mem_range.1 hm), if_neg h3, map_zero, mul_zero]
    · intro hn; exact absurd (Finset.mem_range.2 hk) hn
  rw [← h2, h1, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hD.data i]

lemma Setup.dual_unique [T2Space Φ] [BarrelledSpace ℂ Φ] (h : Setup T k c A q)
    {x : Fin k → WeakDual ℂ Φ} {D D' : ℕ → ℝ → WeakDual ℂ Φ}
    (hD : IsSolutionJet T k (fun j => (-1) ^ j * c j) (fun t => adjointOp (A t)) 0 x D)
    (hD' : IsSolutionJet T k (fun j => (-1) ^ j * c j) (fun t => adjointOp (A t)) 0 x D') :
    EqOn (D 0) (D' 0) (Icc 0 T) := by
  intro t ht
  refine ContinuousLinearMap.ext fun φ => ?_
  have hd := h.hq t ht (fun j => if (j : ℕ) + 1 = k then φ else 0)
  have h1 := formula h.hT h.hk h.hcz hD ht hd
  have h2 := formula h.hT h.hk h.hcz hD' ht hd
  exact mul_left_cancel₀ h.hck (h1.trans h2.symm)

/-- scalar boundedness in the initial time, for general coefficients -/
def Bdd (T : ℝ) (k : ℕ) (c : ℕ → ℂ) (A : ℝ → Φ →L[ℂ] Φ) : Prop :=
  ∀ (y : Fin k → Φ) (f : Φ →L[ℂ] ℂ) (j : Fin k), ∃ C : ℝ,
    ∀ s ∈ Icc 0 T, ∀ d : ℕ → ℝ → Φ,
      IsSolutionJet T k c (fun t φ => A t φ) s y d → ‖f (d j 0)‖ ≤ C

lemma necessity [BarrelledSpace ℂ Φ] (hT : 0 < T) (hk : 0 < k) (hck : c k ≠ 0)
    (hcz : ∀ j, k < j → c j = 0)
    (hex : ∀ x : Fin k → WeakDual ℂ Φ, ∃ D : ℕ → ℝ → WeakDual ℂ Φ,
      IsSolutionJet T k (fun j => (-1) ^ j * c j) (fun t => adjointOp (A t)) 0 x D) :
    Bdd T k c A := by
  intro y f j
  let H : ℕ → WeakDual ℂ Φ := fun i => if k - 1 - i = j then StrongDual.toWeakDual f else 0
  let e := solveE k c H
  obtain ⟨D, hD⟩ := hex fun i => ((-1 : ℂ) ^ (i : ℕ)) • e i
  let y' : ℕ → Φ := fun m => if h : m < k then y ⟨m, h⟩ else 0
  have hcont : ContinuousOn (fun s => ∑ i ∈ Finset.range k, ∑ m ∈ Finset.range k,
      ((-1) ^ i * c (i + m + 1)) * D i s (y' m)) (Icc 0 T) := by
    refine continuousOn_finsetSum _ fun i hi => continuousOn_finsetSum _ fun m _ => ?_
    exact continuousOn_const.mul (cont_eval (hD.jet.cont i (Finset.mem_range.1 hi).le) _)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨C, fun s hs d hd => ?_⟩
  have h1 := concomitant hT hk hcz hD hd s hs
  have h2 : ∑ i ∈ Finset.range k, ∑ m ∈ Finset.range k,
      ((-1) ^ i * c (i + m + 1)) * D i s (d m s) = ∑ i ∈ Finset.range k, ∑ m ∈ Finset.range k,
      ((-1) ^ i * c (i + m + 1)) * D i s (y' m) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have h3 : d m s = y' m := by
      simp only [y', dif_pos hm]
      exact hd.data ⟨m, hm⟩
    rw [h3]
  have h4 : ∑ i ∈ Finset.range k, ∑ m ∈ Finset.range k,
      ((-1) ^ i * c (i + m + 1)) * D i 0 (d m 0) = f (d j 0) := by
    rw [Finset.sum_comm, Finset.sum_eq_single (j : ℕ)]
    · have h5 := congrArg (evW (d j 0)) (solveE_sum hck hcz H (i := k - 1 - j) (by omega))
      simp only [map_sum, map_smul, smul_eq_mul] at h5
      have hj := j.2
      have h6 : k - 1 - (k - 1 - (j : ℕ)) = j := by omega
      have h7 : H (k - 1 - j) = StrongDual.toWeakDual f := by simp only [H, h6, if_true]
      rw [h6, h7] at h5
      refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) h5
      have h8 := hD.data ⟨i, Finset.mem_range.1 hi⟩
      change D i 0 = ((-1 : ℂ) ^ i) • e i at h8
      rw [h8]
      change (-1) ^ i * c (i + j + 1) * ((-1) ^ i * e i (d j 0)) = c (i + j + 1) * e i (d j 0)
      have h9 : ((-1 : ℂ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
      linear_combination (c (i + j + 1) * e i (d j 0)) * h9
    · intro m hm hne
      rw [Finset.mem_range] at hm
      have h5 := congrArg (evW (d m 0)) (solveE_sum hck hcz H (i := k - 1 - m) (by omega))
      simp only [map_sum, map_smul, smul_eq_mul] at h5
      have h6 : k - 1 - (k - 1 - m) = m := by omega
      have h7 : H (k - 1 - m) = 0 := by simp only [H, h6, if_neg hne]
      rw [h6, h7, map_zero] at h5
      refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) h5
      have h8 := hD.data ⟨i, Finset.mem_range.1 hi⟩
      change D i 0 = ((-1 : ℂ) ^ i) • e i at h8
      rw [h8]
      change (-1) ^ i * c (i + m + 1) * ((-1) ^ i * e i (d m 0)) = c (i + m + 1) * e i (d m 0)
      have h9 : ((-1 : ℂ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
      linear_combination (c (i + m + 1) * e i (d m 0)) * h9
    · intro hn; exact absurd (Finset.mem_range.2 j.2) hn
  rw [← h4, ← h1, h2]
  exact hC s hs

lemma Setup.sufficiency [T2Space Φ] [BarrelledSpace ℂ Φ] [BarrelledSpace ℂ (Fin k → Φ)]
    [PolynormableSpace ℂ Φ] (h : Setup T k c A q) (hB : Bdd T k c A)
    (x : Fin k → WeakDual ℂ Φ) : ∃ D : ℕ → ℝ → WeakDual ℂ Φ,
      IsSolutionJet T k (fun j => (-1) ^ j * c j) (fun t => adjointOp (A t)) 0 x D := by
  let X : ℕ → WeakDual ℂ Φ := fun i => if h : i < k then x ⟨i, h⟩ else 0
  have hb : LamBdd T k c q X := by
    intro z
    have h1 : ∀ i m, m < k → ∃ C, ∀ s ∈ Icc 0 T, ‖X i (q s z m 0)‖ ≤ C := by
      intro i m hm
      obtain ⟨C, hC⟩ := hB z (WeakDual.toStrongDual (X i)) ⟨m, hm⟩
      exact ⟨C, fun s hs => hC s hs _ (h.hq s hs z)⟩
    choose! C hC using h1
    refine ⟨∑ i ∈ Finset.range k, ∑ m ∈ Finset.range k, ‖(-1) ^ i * c (i + m + 1)‖ * C i m,
      fun s hs => ?_⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC i m (Finset.mem_range.1 hm) s hs) (norm_nonneg _)
  obtain ⟨D, hD⟩ := h.exists_dual hb
  have hX : (fun i : Fin k => X i) = x := by
    funext i
    simp only [X, dif_pos i.2]
  rw [hX] at hD
  exact ⟨D, hD⟩

lemma Setup.dual_wellPosed [T2Space Φ] [BarrelledSpace ℂ Φ] [BarrelledSpace ℂ (Fin k → Φ)]
    [PolynormableSpace ℂ Φ] (h : Setup T k c A q) (hB : Bdd T k c A) :
    WellPosedAt T k (fun j => (-1) ^ j * c j) (fun t => adjointOp (A t)) 0 := by
  have hex := h.sufficiency hB
  choose D hD using hex
  refine ⟨fun x => D x 0, fun x => ⟨D x, rfl, hD x⟩, ?_, ?_⟩
  · rintro x u ⟨d, rfl, hd⟩
    exact h.dual_unique hd (hD x)
  · intro t ht
    refine WeakDual.continuous_of_continuous_eval fun φ => ?_
    have hd := h.hq t ht (fun j => if (j : ℕ) + 1 = k then φ else 0)
    have h1 : ∀ x, D x 0 t φ = (c k)⁻¹ * ∑ i : Fin k, ∑ m : Fin k,
        (-1) ^ (i : ℕ) * c (i + m + 1) *
          x i (q t (fun j => if (j : ℕ) + 1 = k then φ else 0) m 0) := by
      intro x
      rw [← formula h.hT h.hk h.hcz (hD x) ht hd, inv_mul_cancel_left₀ h.hck]
    simp only [h1]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun m _ => continuous_const.mul ?_)
    exact (WeakDual.eval_continuous _).comp (continuous_apply i)

omit [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ] in
lemma exists_setup (hT : 0 < T) (hk : 0 < k) (hck : c k ≠ 0) (hcz : ∀ j, k < j → c j = 0)
    (hA : ∀ φ, ContinuousOn (fun t => A t φ) (Icc 0 T))
    (hP : ∀ t₀ ∈ Icc 0 T, WellPosedAt T k c (fun t φ => A t φ) t₀) :
    ∃ q, Setup T k c A q := by
  unfold WellPosedAt at hP
  choose! S h1 h2 h3 using hP
  have h4 : ∀ s, ∃ q : (Fin k → Φ) → ℕ → ℝ → Φ, s ∈ Icc 0 T → ∀ y, q y 0 = S s y ∧
      IsSolutionJet T k c (fun t φ => A t φ) s y (q y) := by
    intro s
    by_cases hs : s ∈ Icc 0 T
    · choose q hq using h1 s hs
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose q hq using h4
  refine ⟨q, hT, hk, hck, hcz, hA, fun s hs y => (hq s hs y).2, ?_, ?_⟩
  · intro s hs y d hd
    rw [(hq s hs y).1]
    exact h2 s hs y (d 0) ⟨d, rfl, hd⟩
  · intro s hs t ht
    have : (fun y => q s y 0 t) = fun y => S s y t := by
      funext y; rw [(hq s hs y).1]
    rw [this]
    exact h3 s hs t ht

end PartOne

section Criterion

/-! ### The positive theorem for general order and coefficients

`B(u,v)(t) = ∑_{i,m<k} (-1)ⁱ c_{i+m+1} ⟨u⁽ⁱ⁾(t), v⁽ᵐ⁾(t)⟩` is constant in `t` if `v` solves
`∑ cⱼ ∂ₜʲ v = A t v` and `u` solves `∑ (-1)ʲ cⱼ ∂ₜʲ u = (A t)* u` (`concomitant`).

* With `v` having data `(0, ..., 0, φ)` at `t` this is the formula for `u(t)` (`formula`), and hence
  uniqueness and continuous dependence.
* With `v = v_s` having data `y` at `s` it shows that `B(u,v_s)(0)` is continuous, so bounded, in `s`
  (`necessity`).
* If the states `v_s⁽ʲ⁾(0)` are scalarly bounded in `s`, the functionals `Lam ... s` on `Φᵏ` are
  equicontinuous by Banach-Steinhaus, hence differentiable in `s` (`Setup.lam_cont`,
  `Setup.lam_deriv`), and `c_k ⟨u(t), φ⟩ = Lam ... t (0, ..., 0, φ)` is the solution
  (`Setup.exists_dual`, `Setup.sufficiency`). -/

variable {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [UniformSpace Φ] [IsUniformAddGroup Φ]
  [ContinuousSMul ℂ Φ]

variable {T : ℝ} {k : ℕ} {c : ℕ → ℂ} {A : ℝ → Φ →L[ℂ] Φ} {q : ℝ → (Fin k → Φ) → ℕ → ℝ → Φ}

/-- The backward propagators are continuous linear operators. -/
lemma Setup.propagator [T2Space Φ] [BarrelledSpace ℂ (Fin k → Φ)] [PolynormableSpace ℂ Φ]
    (h : Setup T k c A q) :
    ∃ R : ℝ → Fin k → Φ →L[ℂ] Φ, ∀ t ∈ Icc 0 T, ∀ φ m, R t m φ = q t (lastData k φ) m 0 := by
  have h1 := fun t (ht : t ∈ Icc 0 T) (m : Fin k) => h.lin ht m m.2.le 0 h.zero_mem
  choose! L hL using h1
  refine ⟨fun t m => (L t m).comp (sg k (k - 1)), fun t ht φ m => ?_⟩
  have h2 : sg k (k - 1) φ = lastData k φ := by
    funext j
    rw [sg_apply, lastData]
    have := h.hk
    exact if_congr (by omega) rfl rfl
  rw [ContinuousLinearMap.comp_apply, h2, hL t ht m]

/-- The dual solution in terms of the adjoints of the backward propagators. -/
lemma dual_eq [BarrelledSpace ℂ Φ] (hT : 0 < T) (hk : 0 < k) (hck : c k ≠ 0)
    (hcz : ∀ j, k < j → c j = 0) {R : Fin k → Φ →L[ℂ] Φ} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hR : ∀ φ, ∃ d : ℕ → ℝ → Φ, IsSolutionJet T k c (fun t φ => A t φ) t (lastData k φ) d ∧
      ∀ m, R m φ = d m 0)
    {x : Fin k → WeakDual ℂ Φ} {D : ℕ → ℝ → WeakDual ℂ Φ}
    (hD : IsSolutionJet T k (fun j => (-1) ^ j * c j) (fun t => adjointOp (A t)) 0 x D) :
    D 0 t = (c k)⁻¹ • ∑ i : Fin k, ∑ m : Fin k,
      ((-1 : ℂ) ^ (i : ℕ) * c (i + m + 1)) • adjointOp (R m) (x i) := by
  refine ContinuousLinearMap.ext fun φ => ?_
  obtain ⟨d, hd, hRd⟩ := hR φ
  have h1 := formula hT hk hcz hD ht hd
  change D 0 t φ = evW φ ((c k)⁻¹ • ∑ i : Fin k, ∑ m : Fin k,
    ((-1 : ℂ) ^ (i : ℕ) * c (i + m + 1)) • adjointOp (R m) (x i))
  rw [map_smul, map_sum, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hck, h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul, ← hRd m]
  rfl

/-- The generalisation of the first-order result, for arbitrary order and coefficients. -/
private lemma criterion [T2Space Φ] [CompleteSpace Φ]
    (p : ℕ → Seminorm ℂ Φ) (hp : WithSeminorms p) (hT : 0 < T) (hk : 0 < k) (hck : c k ≠ 0)
    (hcz : ∀ j, k < j → c j = 0)
    (hA : ∀ φ, ContinuousOn (fun t => A t φ) (Icc 0 T))
    (hP : ∀ t₀ ∈ Icc 0 T, WellPosedAt T k c (fun t φ => A t φ) t₀) :
    (WellPosedAt T k (fun j => (-1) ^ j * c j) (fun t => adjointOp (A t)) 0 ↔ Bdd T k c A) ∧
    ∃ R : ℝ → Fin k → Φ →L[ℂ] Φ,
      (∀ t ∈ Icc 0 T, ∀ φ, ∃ d : ℕ → ℝ → Φ,
        IsSolutionJet T k c (fun t φ => A t φ) t (lastData k φ) d ∧ ∀ m, R t m φ = d m 0) ∧
      ∀ (x : Fin k → WeakDual ℂ Φ) (D : ℕ → ℝ → WeakDual ℂ Φ),
        IsSolutionJet T k (fun j => (-1) ^ j * c j) (fun t => adjointOp (A t)) 0 x D →
        ∀ t ∈ Icc 0 T, D 0 t = (c k)⁻¹ • ∑ i : Fin k, ∑ m : Fin k,
          ((-1 : ℂ) ^ (i : ℕ) * c (i + m + 1)) • adjointOp (R t m) (x i) := by
  have : FirstCountableTopology Φ := hp.firstCountableTopology
  have : (uniformity Φ).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : PolynormableSpace ℂ Φ := hp.toPolynormableSpace
  obtain ⟨q, h⟩ := exists_setup hT hk hck hcz hA hP
  refine ⟨⟨?_, h.dual_wellPosed⟩, ?_⟩
  · rintro ⟨S, hS, -⟩
    refine necessity hT hk hck hcz fun x => ?_
    obtain ⟨D, -, hD⟩ := hS x
    exact ⟨D, hD⟩
  · obtain ⟨R, hR⟩ := h.propagator
    have hR' : ∀ t ∈ Icc 0 T, ∀ φ, ∃ d : ℕ → ℝ → Φ,
        IsSolutionJet T k c (fun t φ => A t φ) t (lastData k φ) d ∧ ∀ m, R t m φ = d m 0 :=
      fun t ht φ => ⟨q t (lastData k φ), h.hq t ht _, hR t ht φ⟩
    exact ⟨R, hR', fun x D hD t ht => dual_eq hT hk hck hcz ht (hR' t ht) hD⟩

end Criterion

section Powers

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

/-- The coefficients of `X ^ k`. -/
def pc (k j : ℕ) : ℂ := if j = k then 1 else 0

omit [TopologicalSpace F] in
lemma sum_pc (k : ℕ) (e : ℕ → ℂ) (v : ℕ → F) :
    ∑ j ∈ Finset.range (k + 1), (e j * pc k j) • v j = e k • v k := by
  rw [Finset.sum_eq_single k]
  · simp [pc]
  · intro j _ hj; simp [pc, hj]
  · intro h; exact absurd (Finset.self_mem_range_succ k) h

lemma pow_iff {T : ℝ} {k : ℕ} {B : ℝ → F → F} {s : ℝ} {x : Fin k → F} {d : ℕ → ℝ → F} :
    IsPowerJet T k B s x d ↔ IsSolutionJet T k (pc k) B s x d := by
  have h (t : ℝ) : ∑ j ∈ Finset.range (k + 1), pc k j • d j t = d k t := by
    simpa using sum_pc k (fun _ => 1) (fun j => d j t)
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun t ht => (h t).trans (h2 t ht), h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun t ht => (h t).symm.trans (h2 t ht), h3⟩

/-- `(-1)ᵏ ∂ₜᵏ u = B t u` is the same equation as `∂ₜᵏ u = (-1)ᵏ B t u`. -/
lemma pow_iff_dual {T : ℝ} {k : ℕ} {B : ℝ → F → F} {s : ℝ} {x : Fin k → F} {d : ℕ → ℝ → F} :
    IsPowerJet T k (fun t f => (-1 : ℂ) ^ k • B t f) s x d ↔
      IsSolutionJet T k (fun j => (-1) ^ j * pc k j) B s x d := by
  have h (t : ℝ) : ∑ j ∈ Finset.range (k + 1), ((-1) ^ j * pc k j) • d j t =
      (-1 : ℂ) ^ k • d k t := sum_pc k (fun j => (-1) ^ j) (fun j => d j t)
  have h9 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun t ht => ?_, h3⟩
    rw [h t, h2 t ht, smul_smul, h9, one_smul]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun t ht => ?_, h3⟩
    rw [← h2 t ht, h t, smul_smul, h9, one_smul]

lemma pow_wellPosed {T : ℝ} {k : ℕ} {B B' : ℝ → F → F} {c : ℕ → ℂ} {s : ℝ}
    (h : ∀ x d, IsPowerJet T k B s x d ↔ IsSolutionJet T k c B' s x d) :
    PowerWellPosedAt T k B s ↔ WellPosedAt T k c B' s := by
  constructor
  · rintro ⟨S, h1, h2, h3⟩
    refine ⟨S, fun x => ?_, ?_, h3⟩
    · obtain ⟨d, h4, h5⟩ := h1 x
      exact ⟨d, h4, (h x d).1 h5⟩
    · rintro x u ⟨d, rfl, hd⟩
      exact h2 x d ((h x d).2 hd)
  · rintro ⟨S, h1, h2, h3⟩
    refine ⟨S, fun x => ?_, fun x d hd => h2 x (d 0) ⟨d, rfl, (h x d).1 hd⟩, h3⟩
    obtain ⟨d, h4, h5⟩ := h1 x
    exact ⟨d, h4, (h x d).2 h5⟩

omit [TopologicalSpace F] in
/-- For `X ^ k` only the antidiagonal terms `i + m + 1 = k` of the formula remain. -/
lemma pow_sum {k : ℕ} (w : Fin k → Fin k → F) :
    (pc k k)⁻¹ • ∑ i : Fin k, ∑ m : Fin k, ((-1 : ℂ) ^ (i : ℕ) * pc k (i + m + 1)) • w i m =
      ∑ i : Fin k, (-1 : ℂ) ^ (i : ℕ) • w i i.rev := by
  have h1 : pc k k = 1 := by simp [pc]
  rw [h1, inv_one, one_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i.rev]
  · have h2 : (i : ℕ) + (i.rev : ℕ) + 1 = k := by rw [Fin.val_rev]; omega
    rw [h2, h1, mul_one]
  · intro m _ hm
    have h2 : (i : ℕ) + (m : ℕ) + 1 ≠ k := fun h => hm (Fin.ext (by rw [Fin.val_rev]; omega))
    simp [pc, h2]
  · intro h; exact absurd (Finset.mem_univ _) h

end Powers

/-- All nonconstant polynomials. -/
theorem all_polynomials.{u} (P : ℂ[X]) (hk : 0 < P.natDegree)
    (Φ : Type u) [AddCommGroup Φ] [Module ℂ Φ] [UniformSpace Φ] [IsUniformAddGroup Φ]
    [ContinuousSMul ℂ Φ] [T2Space Φ] [CompleteSpace Φ]
    (p : ℕ → Seminorm ℂ Φ) (hp : WithSeminorms p)
    (T : ℝ) (hT : 0 < T) (A : ℝ → Φ →L[ℂ] Φ)
    (hA : ∀ φ, ContinuousOn (fun t => A t φ) (Icc 0 T))
    (hP : ∀ t₀ ∈ Icc 0 T, PrimalWellPosedAt P T A t₀) :
    (DualWellPosed P T A ↔ BoundedInInitialTime P T A) ∧
    ∃ R : ℝ → Fin P.natDegree → Φ →L[ℂ] Φ, IsBackwardPropagator P T A R ∧
      ∀ x u, IsDualSolution P T A x u → ∀ t ∈ Icc 0 T,
        u t = P.leadingCoeff⁻¹ • ∑ i : Fin P.natDegree, ∑ m : Fin P.natDegree,
          ((-1 : ℂ) ^ (i : ℕ) * P.coeff (i + m + 1)) • adjointOp (R t m) (x i) := by
  have hck : P.coeff P.natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
    rintro rfl
    simp at hk
  have hcz : ∀ j, P.natDegree < j → P.coeff j = 0 :=
    fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt hj
  obtain ⟨h1, R, h2, h3⟩ := criterion p hp hT hk hck hcz hA hP
  refine ⟨h1, R, h2, ?_⟩
  rintro x u ⟨D, rfl, hD⟩ t ht
  exact h3 x D hD t ht

/-- All pure powers, with the equations written out. -/
theorem all_powers.{u} (k : ℕ) (hk : 0 < k)
    (Φ : Type u) [AddCommGroup Φ] [Module ℂ Φ] [UniformSpace Φ] [IsUniformAddGroup Φ]
    [ContinuousSMul ℂ Φ] [T2Space Φ] [CompleteSpace Φ]
    (p : ℕ → Seminorm ℂ Φ) (hp : WithSeminorms p)
    (T : ℝ) (hT : 0 < T) (A : ℝ → Φ →L[ℂ] Φ)
    (hA : ∀ φ, ContinuousOn (fun t => A t φ) (Icc 0 T))
    (hP : ∀ t₀ ∈ Icc 0 T, PowerWellPosedAt T k (fun t φ => A t φ) t₀) :
    (PowerWellPosedAt T k (fun t f => (-1 : ℂ) ^ k • adjointOp (A t) f) 0 ↔
      ∀ (y : Fin k → Φ) (f : Φ →L[ℂ] ℂ) (j : Fin k), ∃ C : ℝ, ∀ s ∈ Icc 0 T,
        ∀ d : ℕ → ℝ → Φ, IsPowerJet T k (fun t φ => A t φ) s y d → ‖f (d j 0)‖ ≤ C) ∧
    ∃ R : ℝ → Fin k → Φ →L[ℂ] Φ,
      (∀ t ∈ Icc 0 T, ∀ φ, ∃ d : ℕ → ℝ → Φ,
        IsPowerJet T k (fun t φ => A t φ) t (lastData k φ) d ∧ ∀ m, R t m φ = d m 0) ∧
      ∀ (x : Fin k → WeakDual ℂ Φ) (d : ℕ → ℝ → WeakDual ℂ Φ),
        IsPowerJet T k (fun t f => (-1 : ℂ) ^ k • adjointOp (A t) f) 0 x d →
        ∀ t ∈ Icc 0 T,
          d 0 t = ∑ i : Fin k, (-1 : ℂ) ^ (i : ℕ) • adjointOp (R t i.rev) (x i) := by
  have hck : pc k k ≠ 0 := by simp [pc]
  have hcz : ∀ j, k < j → pc k j = 0 := fun j hj => if_neg hj.ne'
  obtain ⟨h1, R, h2, h3⟩ := criterion p hp hT hk hck hcz hA
    fun t₀ ht₀ => (pow_wellPosed fun _ _ => pow_iff).1 (hP t₀ ht₀)
  refine ⟨((pow_wellPosed fun _ _ => pow_iff_dual).trans h1).trans ?_, R, ?_, ?_⟩
  · unfold Bdd
    simp only [pow_iff]
  · intro t ht φ
    obtain ⟨d, hd, hR⟩ := h2 t ht φ
    exact ⟨d, pow_iff.2 hd, hR⟩
  · intro x d hd t ht
    rw [h3 x d (pow_iff_dual.1 hd) t ht]
    exact pow_sum fun i m => adjointOp (R t m) (x i)

theorem part_one.{u} (P : ℂ[X]) (hk : 0 < P.natDegree)
    (Φ : Type u) [AddCommGroup Φ] [Module ℂ Φ] [UniformSpace Φ] [IsUniformAddGroup Φ]
    [ContinuousSMul ℂ Φ] [T2Space Φ] [CompleteSpace Φ]
    (p : ℕ → Seminorm ℂ Φ) (hp : WithSeminorms p)
    (T : ℝ) (hT : 0 < T) (A : ℝ → Φ →L[ℂ] Φ)
    (hA : ∀ φ, ContinuousOn (fun t => A t φ) (Icc 0 T))
    (hP : ∀ t₀ ∈ Icc 0 T, PrimalWellPosedAt P T A t₀) :
    (∀ x u u', IsDualSolution P T A x u → IsDualSolution P T A x u' →
      EqOn u u' (Icc 0 T)) ∧
    (∀ x u, IsDualSolution P T A x u → ∀ t ∈ Icc 0 T, ∀ (φ : Φ) (d : ℕ → ℝ → Φ),
      IsSolutionJet T P.natDegree P.coeff (fun t φ => A t φ) t
        (fun j => if (j : ℕ) + 1 = P.natDegree then φ else 0) d →
      P.leadingCoeff * u t φ =
        ∑ i : Fin P.natDegree, ∑ m : Fin P.natDegree,
          (-1) ^ (i : ℕ) * P.coeff (i + m + 1) * x i (d m 0)) ∧
    (DualWellPosed P T A ↔ BoundedInInitialTime P T A) := by
  have : FirstCountableTopology Φ := hp.firstCountableTopology
  have : (uniformity Φ).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : PolynormableSpace ℂ Φ := hp.toPolynormableSpace
  have hck : P.coeff P.natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
    rintro rfl
    simp at hk
  have hcz : ∀ j, P.natDegree < j → P.coeff j = 0 :=
    fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt hj
  obtain ⟨q, h⟩ := exists_setup hT hk hck hcz hA hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x u u' ⟨D, rfl, hD⟩ ⟨D', rfl, hD'⟩
    exact h.dual_unique hD hD'
  · rintro x u ⟨D, rfl, hD⟩ t ht φ d hd
    exact formula hT hk hcz hD ht hd
  · rintro ⟨S, hS, -⟩
    refine necessity hT hk hck hcz fun x => ?_
    obtain ⟨D, -, hD⟩ := hS x
    exact ⟨D, hD⟩
  · intro hB
    exact h.dual_wellPosed hB

section Autonomous

lemma glue_tendsto {α : Type*} {f : ℝ → α} {S : Set ℝ} {s t : ℝ} {l : Filter α}
    (h1 : t ≤ s → Tendsto f (𝓝[S ∩ Iic s] t) l) (h2 : s ≤ t → Tendsto f (𝓝[S ∩ Ici s] t) l) :
    Tendsto f (𝓝[S] t) l := by
  have hS : S = S ∩ Iic s ∪ S ∩ Ici s := by
    rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ]
  rw [hS, nhdsWithin_union]
  refine Tendsto.sup ?_ ?_
  · by_cases h : t ≤ s
    · exact h1 h
    · have h3 : 𝓝[Iic s] t = ⊥ := by
        rw [← notMem_closure_iff_nhdsWithin_eq_bot, isClosed_Iic.closure_eq]
        exact h
      have h4 : 𝓝[S ∩ Iic s] t = ⊥ :=
        le_bot_iff.1 (h3 ▸ nhdsWithin_mono t inter_subset_right)
      rw [h4]; exact tendsto_bot
  · by_cases h : s ≤ t
    · exact h2 h
    · have h3 : 𝓝[Ici s] t = ⊥ := by
        rw [← notMem_closure_iff_nhdsWithin_eq_bot, isClosed_Ici.closure_eq]
        exact h
      have h4 : 𝓝[S ∩ Ici s] t = ⊥ :=
        le_bot_iff.1 (h3 ▸ nhdsWithin_mono t inter_subset_right)
      rw [h4]; exact tendsto_bot

variable {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [UniformSpace Φ] [IsUniformAddGroup Φ]
  [ContinuousSMul ℂ Φ] [T2Space Φ]

variable {T : ℝ} {k : ℕ} {c : ℕ → ℂ} {B : Φ →L[ℂ] Φ} {q : ℝ → (Fin k → Φ) → ℕ → ℝ → Φ}

omit [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ] in
/-- Translating and gluing: for time-independent operators, the state at `0` of the solution
with data `y` at `s` is the state at `T - s` of the solution with data `y` at `T`. -/
lemma Setup.translate (h : Setup T k c (fun _ => B) q) (y : Fin k → Φ) {s : ℝ}
    (hs : s ∈ Icc 0 T) : ∀ j ≤ k, q s y j 0 = q T y j (T - s) := by
  have hTm : T ∈ Icc 0 T := ⟨h.hT.le, le_rfl⟩
  have ha := h.hq T hTm y
  have hb := h.hq s hs y
  have hlow : ∀ j < k, q T y j T = q s y j s := fun j hj =>
    (ha.data ⟨j, hj⟩).trans (hb.data ⟨j, hj⟩).symm
  have hag : ∀ j ≤ k, q T y j T = q s y j s := by
    intro j hj
    rcases hj.lt_or_eq with hj | rfl
    · exact hlow j hj
    · have e1 := ha.eqn T hTm
      have e2 := hb.eqn s hs
      rw [Finset.sum_range_succ] at e1 e2
      have e3 : ∑ i ∈ Finset.range j, c i • q T y i T = ∑ i ∈ Finset.range j, c i • q s y i s :=
        Finset.sum_congr rfl fun i hi => by rw [hlow i (Finset.mem_range.1 hi)]
      rw [e3, hlow 0 h.hk, ← e2] at e1
      exact smul_right_injective Φ h.hck (add_left_cancel e1)
  let z : ℕ → ℝ → Φ := fun j t => if t ≤ s then q T y j (t + (T - s)) else q s y j t
  have zl : ∀ j t, t ≤ s → z j t = q T y j (t + (T - s)) := fun j t ht => by
    simp only [z, if_pos ht]
  have zr : ∀ j ≤ k, ∀ t, s ≤ t → z j t = q s y j t := by
    intro j hj t ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [zl j s le_rfl, add_sub_cancel, hag j hj]
    · simp only [z, if_neg (not_le.2 ht)]
  have hmem : ∀ t ∈ Icc 0 T, t ≤ s → t + (T - s) ∈ Icc 0 T := fun t ht hts =>
    ⟨by linarith [ht.1, hs.2], by linarith⟩
  have hz : IsSolutionJet T k c (fun _ φ => B φ) s y z := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro j hj t ht
      refine glue_tendsto (s := s) (fun hts => ?_) (fun hst => ?_)
      · have h1 := ha.jet.deriv j hj _ (hmem t ht hts)
        have h2 : Tendsto (fun r : ℝ => r + (T - s)) (𝓝[(Icc 0 T \ {t}) ∩ Iic s] t)
            (pf T (t + (T - s))) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · exact ((continuous_id.add continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with r hr
            refine ⟨hmem r hr.1.1 hr.2, fun h3 => hr.1.2 ?_⟩
            exact add_right_cancel (h3 : r + (T - s) = t + (T - s))
        rw [zl (j + 1) t hts]
        refine Tendsto.congr' ?_ (Tendsto.comp h1 h2)
        filter_upwards [self_mem_nhdsWithin] with r hr
        simp only [Function.comp]
        rw [zl j t hts, zl j r hr.2, add_sub_add_right_eq_sub]
      · have h1 := (hb.jet.deriv j hj t ht).mono_left
          (nhdsWithin_mono t (inter_subset_left (t := Ici s)))
        rw [zr (j + 1) hj t hst]
        refine Tendsto.congr' ?_ h1
        filter_upwards [self_mem_nhdsWithin] with r hr
        rw [zr j hj.le t hst, zr j hj.le r hr.2]
    · intro j hj t ht
      refine glue_tendsto (s := s) (fun hts => ?_) (fun hst => ?_)
      · have h2 : Tendsto (fun r : ℝ => r + (T - s)) (𝓝[Icc 0 T ∩ Iic s] t)
            (𝓝[Icc 0 T] (t + (T - s))) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · exact ((continuous_id.add continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with r hr using hmem r hr.1 hr.2
        rw [zl _ t hts]
        refine Tendsto.congr' ?_ (Tendsto.comp (ha.jet.cont j hj _ (hmem t ht hts)) h2)
        filter_upwards [self_mem_nhdsWithin] with r hr
        simp only [Function.comp]
        rw [zl _ r hr.2]
      · rw [zr _ hj t hst]
        refine Tendsto.congr' ?_ (Tendsto.mono_left (hb.jet.cont j hj t ht)
          (nhdsWithin_mono t (inter_subset_left (t := Ici s))))
        filter_upwards [self_mem_nhdsWithin] with r hr
        rw [zr _ hj r hr.2]
    · intro t ht
      by_cases hts : t ≤ s
      · simp only [zl _ t hts]
        exact ha.eqn _ (hmem t ht hts)
      · have hst := (not_le.1 hts).le
        rw [zr 0 (Nat.zero_le _) t hst, ← hb.eqn t ht]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [zr j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) t hst]
    · intro j
      rw [zr j j.2.le s le_rfl]
      exact hb.data j
  intro j hj
  rw [← h.uniqJ hs hz j hj h.zero_mem, zl j 0 hs.1, zero_add]

omit [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ] in
lemma Setup.autonomous_bdd (h : Setup T k c (fun _ => B) q) : Bdd T k c (fun _ => B) := by
  intro y f j
  have hTm : T ∈ Icc 0 T := ⟨h.hT.le, le_rfl⟩
  have h1 : ContinuousOn (fun t => f (q T y j t)) (Icc 0 T) :=
    f.continuous.comp_continuousOn ((h.hq T hTm y).jet.cont j j.2.le)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  refine ⟨C, fun s hs d hd => ?_⟩
  rw [h.uniqJ hs hd j j.2.le h.zero_mem, h.translate y hs j j.2.le]
  exact hC _ ⟨by linarith [hs.2], by linarith [hs.1]⟩

end Autonomous

/-- For time-independent operators the additional assumption is automatic.
Not part of `main`. -/
private lemma part_three.{u} (P : ℂ[X]) (hk : 0 < P.natDegree)
    (Φ : Type u) [AddCommGroup Φ] [Module ℂ Φ] [UniformSpace Φ] [IsUniformAddGroup Φ]
    [ContinuousSMul ℂ Φ] [T2Space Φ] [CompleteSpace Φ]
    (p : ℕ → Seminorm ℂ Φ) (hp : WithSeminorms p)
    (T : ℝ) (hT : 0 < T) (B : Φ →L[ℂ] Φ)
    (hP : ∀ t₀ ∈ Icc 0 T, PrimalWellPosedAt P T (fun _ => B) t₀) :
    DualWellPosed P T (fun _ => B) := by
  have hck : P.coeff P.natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
    rintro rfl
    simp at hk
  have hcz : ∀ j, P.natDegree < j → P.coeff j = 0 :=
    fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt hj
  have hA : ∀ φ, ContinuousOn (fun _ : ℝ => B φ) (Icc 0 T) := fun _ => continuousOn_const
  obtain ⟨q, h⟩ := exists_setup hT hk hck hcz hA hP
  exact (part_one P hk Φ p hp T hT (fun _ => B) hA hP).2.2.2 h.autonomous_bdd

section Sequence

open BoundedContinuousFunction

/-- Rapidly decreasing sequences, realised inside a countable product of Banach spaces: the
`m`-th component of `f` is the bounded sequence `(n+1)^m * f 0 n`. -/
def Rapid : Submodule ℂ (ℕ → (ℕ →ᵇ ℂ)) where
  carrier := {f | ∀ m n, f m n = ((n : ℂ) + 1) ^ m * f 0 n}
  add_mem' := by
    intro f g hf hg m n
    simp only [Pi.add_apply, BoundedContinuousFunction.coe_add]
    rw [hf m n, hg m n]; ring
  zero_mem' := by intro m n; simp
  smul_mem' := by
    intro r f hf m n
    simp only [Pi.smul_apply, BoundedContinuousFunction.coe_smul, smul_eq_mul]
    rw [hf m n]; ring

lemma rapid_closed : IsClosed (Rapid : Set (ℕ → (ℕ →ᵇ ℂ))) := by
  have : (Rapid : Set (ℕ → (ℕ →ᵇ ℂ))) =
      ⋂ m : ℕ, ⋂ n : ℕ, {f : ℕ → (ℕ →ᵇ ℂ) | f m n = ((n : ℂ) + 1) ^ m * f 0 n} := by
    ext f
    simp only [mem_iInter, mem_ofPred_eq]
    exact Iff.rfl
  rw [this]
  refine isClosed_iInter fun m => isClosed_iInter fun n => ?_
  have h1 : ∀ i : ℕ, Continuous fun f : ℕ → (ℕ →ᵇ ℂ) => f i n := fun i =>
    (continuous_eval_const n).comp (continuous_apply i)
  exact isClosed_eq (h1 m) (continuous_const.mul (h1 0))

instance : IsUniformAddGroup Rapid := inferInstanceAs (IsUniformAddGroup Rapid.toAddSubgroup)

instance : CompleteSpace Rapid := rapid_closed.completeSpace_coe

/-- The coordinates. -/
noncomputable def co (x : Rapid) (n : ℕ) : ℂ := x.1 0 n

/-- The weighted sup seminorms. -/
noncomputable def sn (m : ℕ) : Seminorm ℂ Rapid :=
  (normSeminorm ℂ (ℕ →ᵇ ℂ)).comp ((LinearMap.proj m).comp Rapid.subtype)

lemma sn_apply (m : ℕ) (x : Rapid) : sn m x = ‖x.1 m‖ := rfl

lemma sn_with : WithSeminorms sn := by
  have h1 := withSeminorms_pi (𝕜 := ℂ) (E := fun _ : ℕ => (ℕ →ᵇ ℂ))
    (fun _ : ℕ => norm_withSeminorms ℂ (ℕ →ᵇ ℂ))
  have h2 : Topology.IsInducing (Rapid.subtype : Rapid →ₗ[ℂ] (ℕ → (ℕ →ᵇ ℂ))) :=
    Topology.IsInducing.subtypeVal
  exact (h2.withSeminorms h1).congr_equiv (Equiv.sigmaUnique ℕ (fun _ => Fin 1)).symm

lemma co_bound (x : Rapid) (m n : ℕ) : ((n : ℝ) + 1) ^ m * ‖co x n‖ ≤ ‖x.1 m‖ := by
  have h1 := (x.1 m).norm_coe_le_norm n
  rw [x.2 m n, norm_mul, norm_pow] at h1
  have h2 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    have : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]; push_cast; ring
  rwa [h2] at h1

lemma co_add (x y : Rapid) (n : ℕ) : co (x + y) n = co x n + co y n := rfl
lemma co_smul (r : ℂ) (x : Rapid) (n : ℕ) : co (r • x) n = r * co x n := rfl

lemma co_ext {x y : Rapid} (h : ∀ n, co x n = co y n) : x = y := by
  refine Subtype.ext (funext fun m => BoundedContinuousFunction.ext fun n => ?_)
  rw [x.2 m n, y.2 m n]
  exact congrArg _ (h n)

/-- Coordinates are continuous linear functionals. -/
noncomputable def coL (n : ℕ) : Rapid →L[ℂ] ℂ where
  toFun x := co x n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_eval_const n).comp
    ((continuous_apply 0).comp continuous_subtype_val)

lemma norm_wt (m n : ℕ) (z : ℂ) :
    ‖((n : ℂ) + 1) ^ m * z‖ = ((n : ℝ) + 1) ^ m * ‖z‖ := by
  have h2 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    have : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]; push_cast; ring
  rw [norm_mul, norm_pow, h2]

/-- Constructor. -/
noncomputable def mk (x : ℕ → ℂ) (h : ∀ m, ∃ C, ∀ n : ℕ, ((n : ℝ) + 1) ^ m * ‖x n‖ ≤ C) :
    Rapid :=
  ⟨fun m => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => ((n : ℂ) + 1) ^ m * x n) (Classical.choose (h m))
    (fun n => by rw [norm_wt]; exact Classical.choose_spec (h m) n), by
    intro m n
    simp⟩

lemma co_mk (x : ℕ → ℂ) (h) (n : ℕ) : co (mk x h) n = x n := by
  simp [co, mk]

/-- Dominated convergence in the space of rapidly decreasing sequences. -/
lemma conv {α : Type*} {l : Filter α} {f : α → Rapid} {g : Rapid} (D : ℕ → ℝ)
    (hD : ∀ m, ∃ C, ∀ n : ℕ, ((n : ℝ) + 1) ^ m * D n ≤ C)
    (hf : ∀ᶠ a in l, ∀ n, ‖co (f a) n‖ ≤ D n) (hg : ∀ n, ‖co g n‖ ≤ D n)
    (hc : ∀ n, Tendsto (fun a => co (f a) n) l (𝓝 (co g n))) : Tendsto f l (𝓝 g) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro m
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC⟩ := hD (m + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * C / ε)
  have h1 : ∀ᶠ a in l, ∀ n ∈ Finset.range N,
      ((n : ℝ) + 1) ^ m * ‖co (f a) n - co g n‖ < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro n _
    have h2 : Tendsto (fun a => ((n : ℝ) + 1) ^ m * ‖co (f a) n - co g n‖) l (𝓝 0) := by
      have := ((hc n).sub_const (co g n)).norm.const_mul (((n : ℝ) + 1) ^ m)
      simpa using this
    exact h2.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [h1, hf] with a ha hb
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun n => ?_)
    (half_lt_self hε)
  have h3 : ((f a).1 m - g.1 m) n = ((n : ℂ) + 1) ^ m * (co (f a) n - co g n) := by
    rw [BoundedContinuousFunction.sub_apply, (f a).2 m n, g.2 m n, mul_sub]; rfl
  rw [h3, norm_wt]
  by_cases hn : n < N
  · exact (ha n (Finset.mem_range.2 hn)).le
  · have h4 : ‖co (f a) n - co g n‖ ≤ 2 * D n :=
      (norm_sub_le _ _).trans (by linarith [hb n, hg n])
    have h5 := hC n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast not_lt.1 hn
    have h6 : 4 * C / ε < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hε] at h6
    have h7 : ((n : ℝ) + 1) ^ m * ‖co (f a) n - co g n‖ ≤ ((n : ℝ) + 1) ^ m * (2 * D n) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    refine h7.trans ?_
    have h8 : ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ m * (2 * D n)) ≤ ((n : ℝ) + 1) * (ε / 2) := by
      have : ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ m * (2 * D n)) =
        2 * (((n : ℝ) + 1) ^ (m + 1) * D n) := by ring
      rw [this]; linarith
    exact le_of_mul_le_mul_left h8 hn1

/-- Polynomially bounded multipliers. -/
def PB (b : ℕ → ℂ) : Prop := ∃ (C : ℝ) (r : ℕ), ∀ n : ℕ, ‖b n‖ ≤ C * ((n : ℝ) + 1) ^ r

lemma pb_dom {b : ℕ → ℂ} {C : ℝ} {r : ℕ} (h : ∀ n : ℕ, ‖b n‖ ≤ C * ((n : ℝ) + 1) ^ r) (x : Rapid)
    (m n : ℕ) : ((n : ℝ) + 1) ^ m * ‖b n * co x n‖ ≤ C * ‖x.1 (m + r)‖ := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (h 0)
    simpa using this
  have h1 := co_bound x (m + r) n
  calc ((n : ℝ) + 1) ^ m * ‖b n * co x n‖
      = ((n : ℝ) + 1) ^ m * (‖b n‖ * ‖co x n‖) := by rw [norm_mul]
    _ ≤ ((n : ℝ) + 1) ^ m * ((C * ((n : ℝ) + 1) ^ r) * ‖co x n‖) := by gcongr; exact h n
    _ = C * (((n : ℝ) + 1) ^ (m + r) * ‖co x n‖) := by ring
    _ ≤ C * ‖x.1 (m + r)‖ := by gcongr

/-- Diagonal operators. -/
lemma exists_mult (b : ℕ → ℂ) : ∃ M : Rapid →L[ℂ] Rapid, PB b → ∀ x n, co (M x) n = b n * co x n := by
  by_cases h : PB b
  · obtain ⟨C, r, hC⟩ := h
    let f : Rapid →ₗ[ℂ] Rapid :=
      { toFun := fun x => mk (fun n => b n * co x n) fun m => ⟨_, pb_dom hC x m⟩
        map_add' := fun x y => co_ext fun n => by
          rw [co_add, co_mk, co_mk, co_mk, co_add]; ring
        map_smul' := fun s x => co_ext fun n => by
          rw [RingHom.id_apply, co_smul, co_mk, co_mk, co_smul]; ring }
    have hf : Continuous f := by
      refine WithSeminorms.continuous_of_isBounded sn_with sn_with f
        (Seminorm.IsBounded.of_real fun m => ⟨{m + r}, C, fun x => ?_⟩)
      rw [Finset.sup_singleton, sn_apply, sn_apply]
      have hC0 : 0 ≤ C := by
        have := (norm_nonneg _).trans (hC 0)
        simpa using this
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun n => ?_
      rw [(f x).2 m n, norm_wt]
      have h1 : (f x).1 0 n = b n * co x n := co_mk _ _ n
      rw [h1]
      exact pb_dom hC x m n
    exact ⟨⟨f, hf⟩, fun _ x n => co_mk _ _ n⟩
  · exact ⟨0, fun h' => absurd h' h⟩

noncomputable def mult (b : ℕ → ℂ) : Rapid →L[ℂ] Rapid := Classical.choose (exists_mult b)

lemma co_mult {b : ℕ → ℂ} (h : PB b) (x : Rapid) (n : ℕ) : co (mult b x) n = b n * co x n :=
  Classical.choose_spec (exists_mult b) h x n

lemma dom_ok (C : ℝ) (r : ℕ) (hC : 0 ≤ C) (x : Rapid) :
    ∀ m, ∃ C', ∀ n : ℕ, ((n : ℝ) + 1) ^ m * (C * ((n : ℝ) + 1) ^ r * ‖co x n‖) ≤ C' := by
  intro m
  refine ⟨C * ‖x.1 (m + r)‖, fun n => ?_⟩
  have h1 := co_bound x (m + r) n
  calc ((n : ℝ) + 1) ^ m * (C * ((n : ℝ) + 1) ^ r * ‖co x n‖)
      = C * (((n : ℝ) + 1) ^ (m + r) * ‖co x n‖) := by ring
    _ ≤ C * ‖x.1 (m + r)‖ := by gcongr

/-- The summation functional. -/
lemma exists_sum : ∃ f : Rapid →L[ℂ] ℂ, ∀ x, (Summable fun n => co x n) ∧ f x = ∑' n, co x n := by
  have hs : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  have hb : ∀ (x : Rapid) (n : ℕ), ‖co x n‖ ≤ ‖x.1 2‖ * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro x n
    have h1 := co_bound x 2 n
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have hsx : ∀ x : Rapid, Summable fun n => co x n := fun x =>
    Summable.of_norm_bounded (hs.mul_left _) (hb x)
  let f : Rapid →ₗ[ℂ] ℂ :=
    { toFun := fun x => ∑' n, co x n
      map_add' := fun x y => (hsx x).tsum_add (hsx y)
      map_smul' := fun r x => tsum_mul_left }
  have hf : Continuous f := by
    refine WithSeminorms.continuous_of_isBounded sn_with (norm_withSeminorms ℂ ℂ) f
      (Seminorm.IsBounded.of_real fun _ => ⟨{2}, ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2, fun x => ?_⟩)
    rw [Finset.sup_singleton, sn_apply]
    have := tsum_of_norm_bounded ((hs.mul_left ‖x.1 2‖).hasSum) (hb x)
    rw [tsum_mul_left] at this
    change ‖∑' n, co x n‖ ≤ _
    linarith
  exact ⟨⟨f, hf⟩, fun x => ⟨hsx x, rfl⟩⟩

end Sequence

section Counterexample

/-- `G n t = N² t / (1 + N² t²)`, `N = n + 1`: small for fixed `t`, but `G n (1/N) = N/2`. -/
noncomputable def G (n : ℕ) (t : ℝ) : ℝ := ((n : ℝ) + 1) ^ 2 * t / (1 + ((n : ℝ) + 1) ^ 2 * t ^ 2)

/-- The derivative of `G n`. -/
noncomputable def gd (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) + 1) ^ 2 * (1 - ((n : ℝ) + 1) ^ 2 * t ^ 2) / (1 + ((n : ℝ) + 1) ^ 2 * t ^ 2) ^ 2

lemma den_pos (n : ℕ) (t : ℝ) : 0 < 1 + ((n : ℝ) + 1) ^ 2 * t ^ 2 := by positivity

lemma G_deriv (n : ℕ) (t : ℝ) : HasDerivAt (G n) (gd n t) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((n : ℝ) + 1) ^ 2 * t) (((n : ℝ) + 1) ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (((n : ℝ) + 1) ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => 1 + ((n : ℝ) + 1) ^ 2 * t ^ 2)
      (((n : ℝ) + 1) ^ 2 * (2 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (((n : ℝ) + 1) ^ 2)).const_add 1
    simpa using this
  have h3 := h1.div h2 (den_pos n t).ne'
  refine HasDerivAt.congr_deriv (f := G n) h3 ?_
  unfold gd
  congr 1
  ring

lemma gd_cont (n : ℕ) : Continuous (gd n) := by
  unfold gd
  refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
  exact (pow_pos (den_pos n t) 2).ne'

lemma gd_bound (n : ℕ) (t : ℝ) : |gd n t| ≤ ((n : ℝ) + 1) ^ 2 := by
  have h := den_pos n t
  have hu : 0 ≤ ((n : ℝ) + 1) ^ 2 * t ^ 2 := by positivity
  unfold gd
  rw [abs_div, abs_of_pos (pow_pos h 2), div_le_iff₀ (pow_pos h 2), abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [abs_le]
  constructor <;> nlinarith

lemma G_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ G n t := by
  unfold G; positivity

lemma G_zero (n : ℕ) : G n 0 = 0 := by simp [G]

lemma G_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : G n t ≤ t⁻¹ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [G]
  · unfold G
    rw [div_le_iff₀ (den_pos n t), inv_mul_eq_div, le_div_iff₀ ht]
    nlinarith

lemma G_peak (n : ℕ) : G n (((n : ℝ) + 1)⁻¹) = ((n : ℝ) + 1) / 2 := by
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold G
  field_simp
  norm_num

/-- The scalar propagator from time `s` to time `r`. -/
noncomputable def ps (n : ℕ) (s r : ℝ) : ℝ := Real.exp (G n s - G n r)

lemma ps_deriv (n : ℕ) (s r : ℝ) : HasDerivAt (ps n s) (-gd n r * ps n s r) r := by
  have := ((G_deriv n r).const_sub (G n s)).exp
  refine HasDerivAt.congr_deriv (f := ps n s) this ?_
  unfold ps; ring

lemma ps_pos (n : ℕ) (s r : ℝ) : 0 < ps n s r := Real.exp_pos _

lemma ps_le (n : ℕ) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) : ps n s r ≤ Real.exp s⁻¹ := by
  unfold ps
  exact Real.exp_le_exp.2 (by linarith [G_le n hs, G_nonneg n hr])

noncomputable def ee (s r : ℝ) (n : ℕ) : ℂ := (ps n s r : ℂ)
noncomputable def bb (t : ℝ) (n : ℕ) : ℂ := ((-gd n t : ℝ) : ℂ)

lemma ee_bound {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (n : ℕ) :
    ‖ee s r n‖ ≤ Real.exp s⁻¹ * ((n : ℝ) + 1) ^ 0 := by
  unfold ee
  rw [Complex.norm_real, Real.norm_of_nonneg (ps_pos _ _ _).le, pow_zero, mul_one]
  exact ps_le n hs hr

lemma bb_bound (t : ℝ) (n : ℕ) : ‖bb t n‖ ≤ ((n : ℝ) + 1) ^ 2 := by
  unfold bb
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
  exact gd_bound n t

lemma be_bound {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (n : ℕ) :
    ‖bb r n * ee s r n‖ ≤ Real.exp s⁻¹ * ((n : ℝ) + 1) ^ 2 := by
  have h1 := ee_bound hs hr n
  rw [pow_zero, mul_one] at h1
  rw [norm_mul, mul_comm]
  exact mul_le_mul h1 (bb_bound r n) (norm_nonneg _) (Real.exp_pos _).le

variable (c : ℕ → ℂ)

lemma ab_bound (t : ℝ) (n : ℕ) :
    ‖c 1 * bb t n + c 0‖ ≤ (‖c 1‖ + ‖c 0‖) * ((n : ℝ) + 1) ^ 2 := by
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  calc ‖c 1 * bb t n + c 0‖ ≤ ‖c 1‖ * ‖bb t n‖ + ‖c 0‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ ‖c 1‖ * ((n : ℝ) + 1) ^ 2 + ‖c 0‖ * ((n : ℝ) + 1) ^ 2 := by
        gcongr
        · exact bb_bound t n
        · exact le_mul_of_one_le_right (norm_nonneg _) h1
    _ = _ := by ring

/-- The operators of the counterexample. -/
noncomputable def AA (t : ℝ) : Rapid →L[ℂ] Rapid := mult fun n => c 1 * bb t n + c 0

lemma co_AA (t : ℝ) (x : Rapid) (n : ℕ) : co (AA c t x) n = (c 1 * bb t n + c 0) * co x n :=
  co_mult ⟨_, 2, ab_bound c t⟩ x n

lemma bb_cont (n : ℕ) : Continuous fun t => bb t n :=
  Complex.continuous_ofReal.comp (gd_cont n).neg

lemma AA_cont (x : Rapid) : ContinuousOn (fun t => AA c t x) (Icc 0 1) := by
  intro t _
  refine conv (fun n => (‖c 1‖ + ‖c 0‖) * ((n : ℝ) + 1) ^ 2 * ‖co x n‖)
    (dom_ok _ _ (by positivity) x) ?_ ?_ ?_
  · refine Eventually.of_forall fun r n => ?_
    rw [co_AA, norm_mul]
    exact mul_le_mul_of_nonneg_right (ab_bound c r n) (norm_nonneg _)
  · intro n
    rw [co_AA, norm_mul]
    exact mul_le_mul_of_nonneg_right (ab_bound c t n) (norm_nonneg _)
  · intro n
    simp only [co_AA]
    exact (((continuous_const.mul (bb_cont n)).add continuous_const).mul
      continuous_const).continuousWithinAt

/-- The explicit solution and its derivative. -/
noncomputable def dd (s : ℝ) (y : Rapid) (j : ℕ) (t : ℝ) : Rapid :=
  if j = 0 then mult (ee s t) y else mult (fun n => bb t n * ee s t n) y

lemma co_dd0 {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y : Rapid) (n : ℕ) :
    co (dd s y 0 t) n = ee s t n * co y n := by
  unfold dd
  rw [if_pos rfl]
  exact co_mult ⟨_, 0, ee_bound hs ht⟩ y n

lemma co_dd1 {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y : Rapid) (n : ℕ) :
    co (dd s y 1 t) n = bb t n * ee s t n * co y n := by
  unfold dd
  rw [if_neg one_ne_zero]
  exact co_mult (b := fun n => bb t n * ee s t n) ⟨_, 2, be_bound hs ht⟩ y n

lemma ee_cont (s : ℝ) (n : ℕ) : Continuous fun t => ee s t n :=
  Complex.continuous_ofReal.comp
    (continuous_iff_continuousAt.2 fun t => (ps_deriv n s t).continuousAt)

lemma dd_deriv {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc (0 : ℝ) 1) (y : Rapid) :
    HasDerivOn 1 (dd s y 0) (dd s y 1 t) t := by
  refine conv (fun n => Real.exp s⁻¹ * ((n : ℝ) + 1) ^ 2 * ‖co y n‖)
    (dom_ok _ _ (Real.exp_pos _).le y) ?_ ?_ ?_
  · filter_upwards [ev_mem, ev_ne] with r hr hne n
    have e1 : co ((((r - t)⁻¹ : ℝ) : ℂ) • (dd s y 0 r - dd s y 0 t)) n =
        (((r - t)⁻¹ * (ps n s r - ps n s t) : ℝ) : ℂ) * co y n := by
      change (((r - t)⁻¹ : ℝ) : ℂ) * (co (dd s y 0 r) n - co (dd s y 0 t) n) = _
      rw [co_dd0 hs hr.1, co_dd0 hs ht.1]
      unfold ee
      push_cast; ring
    rw [e1, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_real, norm_mul, norm_inv]
    have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ps n s) (f' := fun r => -gd n r * ps n s r)
      (C := Real.exp s⁻¹ * ((n : ℝ) + 1) ^ 2)
      (fun x _ => (ps_deriv n s x).hasDerivWithinAt) (fun x hx => by
        rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (ps_pos _ _ _).le, mul_comm]
        exact mul_le_mul (ps_le n hs hx.1) (gd_bound n x) (abs_nonneg _) (Real.exp_pos _).le)
      ht hr
    have h2 : 0 < ‖r - t‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [inv_mul_le_iff₀ h2]
    linarith
  · intro n
    rw [co_dd1 hs ht.1, norm_mul]
    exact mul_le_mul_of_nonneg_right (be_bound hs ht.1 n) (norm_nonneg _)
  · intro n
    have h1 := (hasDerivAt_iff_tendsto_slope.1 (ps_deriv n s t)).mono_left
      (nhdsWithin_mono t (fun x hx => hx.2 : Icc (0 : ℝ) 1 \ {t} ⊆ {t}ᶜ))
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul_const (co y n)
    rw [co_dd1 hs ht.1]
    have e2 : bb t n * ee s t n = ((-gd n t * ps n s t : ℝ) : ℂ) := by
      unfold bb ee; push_cast; ring
    rw [e2]
    refine Tendsto.congr' ?_ h2
    filter_upwards [ev_mem] with r hr
    change _ = (((r - t)⁻¹ : ℝ) : ℂ) * (co (dd s y 0 r) n - co (dd s y 0 t) n)
    rw [co_dd0 hs hr.1, co_dd0 hs ht.1]
    simp only [Function.comp, slope, vsub_eq_sub, smul_eq_mul]
    unfold ee
    push_cast; ring

lemma dd_cont {s : ℝ} (hs : 0 ≤ s) (y : Rapid) {j : ℕ} (hj : j ≤ 1) :
    ContinuousOn (dd s y j) (Icc 0 1) := by
  intro t ht
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · refine conv (fun n => Real.exp s⁻¹ * ((n : ℝ) + 1) ^ 0 * ‖co y n‖)
      (dom_ok _ _ (Real.exp_pos _).le y) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr n
      rw [co_dd0 hs hr.1, norm_mul]
      exact mul_le_mul_of_nonneg_right (ee_bound hs hr.1 n) (norm_nonneg _)
    · intro n
      rw [co_dd0 hs ht.1, norm_mul]
      exact mul_le_mul_of_nonneg_right (ee_bound hs ht.1 n) (norm_nonneg _)
    · intro n
      rw [co_dd0 hs ht.1]
      refine Tendsto.congr' ?_
        (((ee_cont s n).mul continuous_const).continuousWithinAt (s := Icc 0 1) (x := t))
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [co_dd0 hs hr.1]
      rfl
  · refine conv (fun n => Real.exp s⁻¹ * ((n : ℝ) + 1) ^ 2 * ‖co y n‖)
      (dom_ok _ _ (Real.exp_pos _).le y) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr n
      rw [co_dd1 hs hr.1, norm_mul]
      exact mul_le_mul_of_nonneg_right (be_bound hs hr.1 n) (norm_nonneg _)
    · intro n
      rw [co_dd1 hs ht.1, norm_mul]
      exact mul_le_mul_of_nonneg_right (be_bound hs ht.1 n) (norm_nonneg _)
    · intro n
      rw [co_dd1 hs ht.1]
      refine Tendsto.congr' ?_
        ((((bb_cont n).mul (ee_cont s n)).mul continuous_const).continuousWithinAt
          (s := Icc 0 1) (x := t))
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [co_dd1 hs hr.1]
      rfl

lemma dd_sol {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : Fin 1 → Rapid) :
    IsSolutionJet 1 1 c (fun t x => AA c t x) s y (dd s (y 0)) where
  jet := by
    refine ⟨fun j hj t ht => ?_, fun j hj => dd_cont hs.1 _ hj⟩
    obtain rfl : j = 0 := by omega
    exact dd_deriv hs.1 ht _
  eqn := by
    intro t ht
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    refine co_ext fun n => ?_
    rw [co_add, co_smul, co_smul, co_AA, co_dd0 hs.1 ht.1, co_dd1 hs.1 ht.1]
    ring
  data := by
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    refine co_ext fun n => ?_
    change co (dd s (y 0) 0 s) n = _
    rw [co_dd0 hs.1 hs.1]
    simp [ee, ps]

lemma hd_within {T t : ℝ} {h : ℝ → ℂ} {a : ℂ} (hd : HasDerivOn T h a t) :
    HasDerivWithinAt h a (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine Tendsto.congr ?_ hd
  intro s
  simp [slope, vsub_eq_sub]

lemma dd_unique (hc : c 1 ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : Fin 1 → Rapid)
    {d : ℕ → ℝ → Rapid} (hd : IsSolutionJet 1 1 c (fun t x => AA c t x) s y d) :
    EqOn (d 0) (dd s (y 0) 0) (Icc 0 1) := by
  intro t ht
  refine co_ext fun n => ?_
  have h1 : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => co (d 0 r) n)
      (bb r n * co (d 0 r) n) (Icc 0 1) r := by
    intro r hr
    have h2 : HasDerivOn 1 (fun r => co (d 0 r) n) (co (d 1 r) n) r :=
      ((coL n).continuous.tendsto _).comp (hd.jet.deriv 0 one_pos r hr)
    have h3 := congrArg (fun x => co x n) (hd.eqn r hr)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h3
    simp only [co_add, co_smul, co_AA] at h3
    have h4 : co (d 1 r) n = bb r n * co (d 0 r) n := by
      refine mul_left_cancel₀ hc ?_
      linear_combination h3
    rw [← h4]
    exact hd_within h2
  have h5 : ∀ r, HasDerivAt (fun r => ((Real.exp (G n r) : ℝ) : ℂ))
      ((Real.exp (G n r) * gd n r : ℝ) : ℂ) r := fun r => ((G_deriv n r).exp).ofReal_comp
  have h6 : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun r => co (d 0 r) n * ((Real.exp (G n r) : ℝ) : ℂ)) 0 (Icc 0 1) r := by
    intro r hr
    refine ((h1 r hr).mul (h5 r).hasDerivWithinAt).congr_deriv ?_
    unfold bb
    push_cast; ring
  have h7 := constant_of_derivWithin_zero (fun r hr => (h6 r hr).differentiableWithinAt)
    (fun r hr => (h6 r (Ico_subset_Icc_self hr)).derivWithin
      (uniqueDiffOn_Icc one_pos r (Ico_subset_Icc_self hr)))
  have h8 := (h7 t ht).trans (h7 s hs).symm
  have h9 : d 0 s = y 0 := hd.data 0
  rw [co_dd0 hs.1 ht.1]
  simp only [h9] at h8
  have h10 : ((Real.exp (G n t) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  refine mul_right_cancel₀ h10 ?_
  rw [h8]
  have h11 : ee s t n * ((Real.exp (G n t) : ℝ) : ℂ) = ((Real.exp (G n s) : ℝ) : ℂ) := by
    unfold ee ps
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  linear_combination (-(co (y 0) n)) * h11

lemma AA_wellPosed (hc : c 1 ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    WellPosedAt 1 1 c (fun t x => AA c t x) s := by
  refine ⟨fun y => dd s (y 0) 0, fun y => ⟨_, rfl, dd_sol c hs y⟩, ?_, ?_⟩
  · rintro y u ⟨d, rfl, hd⟩
    exact dd_unique c hc hs y hd
  · intro t _
    exact (mult (ee s t)).continuous.comp (continuous_apply 0)

lemma rapid_exp (m : ℕ) : ∃ C, ∀ n : ℕ,
    ((n : ℝ) + 1) ^ m * ‖((Real.exp (-(((n : ℝ) + 1) / 4)) : ℝ) : ℂ)‖ ≤ C := by
  refine ⟨4 ^ m * m.factorial, fun n => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg]
  have h1 := Real.pow_div_factorial_le_exp (((n : ℝ) + 1) / 4) (by positivity) m
  have h2 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [div_le_iff₀ h2, div_pow, div_le_iff₀ (by positivity)] at h1
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

lemma AA_not_bdd : ¬ Bdd 1 1 c (AA c) := by
  intro hB
  obtain ⟨f, hf⟩ := exists_sum
  let y : Rapid := mk _ rapid_exp
  obtain ⟨C, hC⟩ := hB (fun _ => y) f 0
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * C)
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : ((n : ℝ) + 1)⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ hN⟩
  have h1 := hC _ hs _ (dd_sol c hs fun _ => y)
  change ‖f (dd (((n : ℝ) + 1)⁻¹) y 0 0)‖ ≤ C at h1
  obtain ⟨h2, h3⟩ := hf (dd (((n : ℝ) + 1)⁻¹) y 0 0)
  have h4 : ∀ m, co (dd (((n : ℝ) + 1)⁻¹) y 0 0) m =
      ((ps m (((n : ℝ) + 1)⁻¹) 0 * Real.exp (-(((m : ℝ) + 1) / 4)) : ℝ) : ℂ) := by
    intro m
    rw [co_dd0 hs.1 le_rfl, co_mk]
    unfold ee
    push_cast; ring
  simp only [h4] at h2 h3
  rw [← Complex.ofReal_tsum] at h3
  have h5 := Complex.summable_ofReal.1 h2
  have h6 := h5.le_tsum n (fun m _ => mul_nonneg (ps_pos _ _ _).le (Real.exp_pos _).le)
  have h7 : ps n (((n : ℝ) + 1)⁻¹) 0 * Real.exp (-(((n : ℝ) + 1) / 4)) =
      Real.exp (((n : ℝ) + 1) / 4) := by
    unfold ps
    rw [G_peak, G_zero, ← Real.exp_add]
    congr 1; ring
  rw [h7] at h6
  rw [h3, Complex.norm_real] at h1
  have h8 := (le_abs_self _).trans h1
  have h9 := Real.add_one_le_exp (((n : ℝ) + 1) / 4)
  linarith

end Counterexample

/-- With the original assumptions only, the transfer already fails for every `P` of degree one.
Not part of `main`. -/
private lemma part_two (P : ℂ[X]) (hP : P.natDegree = 1) : ¬ LiteralTransfer P := by
  intro hL
  have hc : P.coeff 1 ≠ 0 := by
    rw [← hP, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
    rintro rfl
    simp at hP
  have h1 : ∀ t₀ ∈ Icc (0 : ℝ) 1, PrimalWellPosedAt P 1 (AA P.coeff) t₀ := by
    intro s hs
    unfold PrimalWellPosedAt
    rw [hP]
    exact AA_wellPosed P.coeff hc hs
  have h2 := hL Rapid sn sn_with 1 one_pos (AA P.coeff) (AA_cont P.coeff) h1
  have h3 := (part_one P (by omega) Rapid sn sn_with 1 one_pos (AA P.coeff) (AA_cont P.coeff)
    h1).2.2.1 h2
  have h4 : Bdd 1 P.natDegree P.coeff (AA P.coeff) := h3
  rw [hP] at h4
  exact AA_not_bdd P.coeff h4

section Cutoff

/-- Derivatives of the smooth step. -/
noncomputable def th (j : ℕ) : ℝ → ℝ := iteratedDeriv j Real.smoothTransition

lemma th_deriv (j : ℕ) (x : ℝ) : HasDerivAt (th j) (th (j + 1) x) x := by
  have h : ContDiff ℝ ((j + 1 : ℕ) : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : Differentiable ℝ (iteratedDeriv j Real.smoothTransition) :=
    h.differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_self j)
  have h2 := (h1 x).hasDerivAt
  unfold th
  rw [iteratedDeriv_succ]
  exact h2

lemma th_cont (j : ℕ) : Continuous (th j) :=
  continuous_iff_continuousAt.2 fun x => (th_deriv j x).continuousAt

lemma th_nonpos (j : ℕ) {x : ℝ} (hx : x ≤ 0) : th j x = 0 := by
  have h1 : Iio (0 : ℝ) ⊆ {x | th j x = 0} := by
    intro y hy
    have h2 : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    have h3 := h2.iteratedDeriv_eq j
    change iteratedDeriv j Real.smoothTransition y = 0
    rw [h3, iteratedDeriv_const]
    split_ifs <;> rfl
  have h4 := closure_minimal h1 (isClosed_eq (th_cont j) continuous_const)
  rw [closure_Iio] at h4
  exact h4 hx

lemma th_one {x : ℝ} (hx : 1 ≤ x) : th 0 x = 1 := by
  unfold th
  rw [iteratedDeriv_zero]
  exact Real.smoothTransition.one_of_one_le hx

lemma th_ge (j : ℕ) {x : ℝ} (hx : 1 ≤ x) : th (j + 1) x = 0 := by
  have h1 : Ioi (1 : ℝ) ⊆ {x | th (j + 1) x = 0} := by
    intro y hy
    have h2 : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
    have h3 := h2.iteratedDeriv_eq (j + 1)
    change iteratedDeriv (j + 1) Real.smoothTransition y = 0
    rw [h3, iteratedDeriv_const, if_neg (Nat.succ_ne_zero j)]
  have h4 := closure_minimal h1 (isClosed_eq (th_cont (j + 1)) continuous_const)
  rw [closure_Ioi] at h4
  exact h4 hx

lemma th_bound (j : ℕ) : ∃ C, ∀ x, |th j x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (th_cont j).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨max C 1, fun x => ?_⟩
  rcases le_total x 0 with h | h
  · rw [th_nonpos j h, abs_zero]; exact hC0.trans (le_max_left _ _)
  rcases le_total x 1 with h' | h'
  · exact (hC x ⟨h, h'⟩).trans (le_max_left _ _)
  · cases j with
    | zero => rw [th_one h', abs_one]; exact le_max_right _ _
    | succ j => rw [th_ge j h', abs_zero]; exact hC0.trans (le_max_left _ _)

lemma th_bound_all : ∃ C, 1 ≤ C ∧ ∀ j ≤ 3, ∀ x, |th j x| ≤ C := by
  choose C hC using th_bound
  refine ⟨1 + ∑ j ∈ Finset.range 4, |C j|, ?_, fun j hj x => ?_⟩
  · have : 0 ≤ ∑ j ∈ Finset.range 4, |C j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have h1 : |C j| ≤ ∑ j ∈ Finset.range 4, |C j| :=
      Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    linarith [hC j x, le_abs_self (C j)]

/-- Third order Leibniz rule for lists of derivatives. -/
def lb (f g : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0 * g 0
  | 1 => f 1 * g 0 + f 0 * g 1
  | 2 => f 2 * g 0 + 2 * (f 1 * g 1) + f 0 * g 2
  | 3 => f 3 * g 0 + 3 * (f 2 * g 1) + 3 * (f 1 * g 2) + f 0 * g 3
  | _ => 0

lemma lb_deriv {f g : ℕ → ℝ → ℝ} {t : ℝ} (hf : ∀ j < 3, HasDerivAt (f j) (f (j + 1) t) t)
    (hg : ∀ j < 3, HasDerivAt (g j) (g (j + 1) t) t) :
    ∀ j < 3, HasDerivAt (fun t => lb (fun i => f i t) (fun i => g i t) j)
      (lb (fun i => f i t) (fun i => g i t) (j + 1)) t := by
  have f0 := hf 0 (by norm_num)
  have f1 := hf 1 (by norm_num)
  have f2 := hf 2 (by norm_num)
  have g0 := hg 0 (by norm_num)
  have g1 := hg 1 (by norm_num)
  have g2 := hg 2 (by norm_num)
  intro j hj
  interval_cases j
  · exact (f0.mul g0).congr_deriv (by simp only [lb])
  · exact ((f1.mul g0).add (f0.mul g1)).congr_deriv (by simp only [lb]; ring)
  · exact (((f2.mul g0).add ((f1.mul g1).const_mul 2)).add (f0.mul g2)).congr_deriv
      (by simp only [lb]; ring)

lemma lb_cont {f g : ℕ → ℝ → ℝ} (hf : ∀ j ≤ 3, Continuous (f j)) (hg : ∀ j ≤ 3, Continuous (g j)) :
    ∀ j ≤ 3, Continuous (fun t => lb (fun i => f i t) (fun i => g i t) j) := by
  have f0 := hf 0 (by norm_num)
  have f1 := hf 1 (by norm_num)
  have f2 := hf 2 (by norm_num)
  have f3 := hf 3 (by norm_num)
  have g0 := hg 0 (by norm_num)
  have g1 := hg 1 (by norm_num)
  have g2 := hg 2 (by norm_num)
  have g3 := hg 3 (by norm_num)
  intro j hj
  interval_cases j <;> simp only [lb] <;> fun_prop

lemma lb_bound {f g : ℕ → ℝ} {A B : ℝ} (hf : ∀ j ≤ 3, |f j| ≤ A) (hg : ∀ j ≤ 3, |g j| ≤ B) :
    ∀ j ≤ 3, |lb f g j| ≤ 8 * (A * B) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hf 0 (by norm_num))
  have hB : 0 ≤ B := (abs_nonneg _).trans (hg 0 (by norm_num))
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  have h : ∀ i ≤ 3, ∀ k ≤ 3, |f i * g k| ≤ A * B := fun i hi k hk => by
    rw [abs_mul]; exact mul_le_mul (hf i hi) (hg k hk) (abs_nonneg _) hA
  have h' : ∀ i ≤ 3, ∀ k ≤ 3, -(A * B) ≤ f i * g k ∧ f i * g k ≤ A * B :=
    fun i hi k hk => abs_le.1 (h i hi k hk)
  intro j hj
  interval_cases j <;> simp only [lb] <;> rw [abs_le]
  · have := h' 0 (by norm_num) 0 (by norm_num)
    constructor <;> linarith [this.1, this.2]
  · have a := h' 1 (by norm_num) 0 (by norm_num)
    have b := h' 0 (by norm_num) 1 (by norm_num)
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · have a := h' 2 (by norm_num) 0 (by norm_num)
    have b := h' 1 (by norm_num) 1 (by norm_num)
    have c := h' 0 (by norm_num) 2 (by norm_num)
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  · have a := h' 3 (by norm_num) 0 (by norm_num)
    have b := h' 2 (by norm_num) 1 (by norm_num)
    have c := h' 1 (by norm_num) 2 (by norm_num)
    have d := h' 0 (by norm_num) 3 (by norm_num)
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]

/-- Derivatives of `2 (t - c)`. -/
def li (c : ℝ) (j : ℕ) (t : ℝ) : ℝ := if j = 0 then 2 * (t - c) else if j = 1 then 2 else 0

/-- Derivatives of `θ (h + ρ (t - c)) * θ (h - ρ (t - c))`. -/
noncomputable def ch (c ρ h : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  lb (fun i => ρ ^ i * th i (h + ρ * (t - c))) (fun i => (-ρ) ^ i * th i (h - ρ * (t - c))) j

/-- Derivatives of `Q(t) = 2 (t - c) θ (h + ρ (t - c)) θ (h - ρ (t - c))`. -/
noncomputable def Qj (c ρ h : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  lb (fun i => li c i t) (fun i => ch c ρ h i t) j

lemma li_deriv (c : ℝ) (j : ℕ) (t : ℝ) : HasDerivAt (li c j) (li c (j + 1) t) t := by
  unfold li
  rcases j with _ | _ | j
  · simpa using ((hasDerivAt_id t).sub_const c).const_mul 2
  · simpa using hasDerivAt_const t (2 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)

lemma thp_deriv (c ρ h : ℝ) (i : ℕ) (t : ℝ) : HasDerivAt
    (fun t => ρ ^ i * th i (h + ρ * (t - c))) (ρ ^ (i + 1) * th (i + 1) (h + ρ * (t - c))) t := by
  have h1 : HasDerivAt (fun t : ℝ => h + ρ * (t - c)) ρ t := by
    simpa using (((hasDerivAt_id t).sub_const c).const_mul ρ).const_add h
  exact (((th_deriv i _).comp t h1).const_mul (ρ ^ i)).congr_deriv (by ring)

lemma thm_deriv (c ρ h : ℝ) (i : ℕ) (t : ℝ) : HasDerivAt
    (fun t => (-ρ) ^ i * th i (h - ρ * (t - c)))
    ((-ρ) ^ (i + 1) * th (i + 1) (h - ρ * (t - c))) t := by
  have h1 : HasDerivAt (fun t : ℝ => h - ρ * (t - c)) (-ρ) t := by
    simpa using (((hasDerivAt_id t).sub_const c).const_mul ρ).const_sub h
  exact (((th_deriv i _).comp t h1).const_mul ((-ρ) ^ i)).congr_deriv (by ring)

lemma ch_deriv (c ρ h t : ℝ) : ∀ j < 3, HasDerivAt (ch c ρ h j) (ch c ρ h (j + 1) t) t :=
  lb_deriv (f := fun i t => ρ ^ i * th i (h + ρ * (t - c)))
    (g := fun i t => (-ρ) ^ i * th i (h - ρ * (t - c)))
    (fun i _ => thp_deriv c ρ h i t) (fun i _ => thm_deriv c ρ h i t)

lemma ch_cont (c ρ h : ℝ) : ∀ j ≤ 3, Continuous (ch c ρ h j) :=
  lb_cont (f := fun i t => ρ ^ i * th i (h + ρ * (t - c)))
    (g := fun i t => (-ρ) ^ i * th i (h - ρ * (t - c)))
    (fun i _ => continuous_iff_continuousAt.2 fun t => (thp_deriv c ρ h i t).continuousAt)
    (fun i _ => continuous_iff_continuousAt.2 fun t => (thm_deriv c ρ h i t).continuousAt)

lemma Qj_deriv (c ρ h t : ℝ) : ∀ j < 3, HasDerivAt (Qj c ρ h j) (Qj c ρ h (j + 1) t) t :=
  lb_deriv (f := li c) (g := ch c ρ h) (fun i _ => li_deriv c i t) (ch_deriv c ρ h t)

lemma Qj_cont (c ρ h : ℝ) : ∀ j ≤ 3, Continuous (Qj c ρ h j) :=
  lb_cont (f := li c) (g := ch c ρ h)
    (fun i _ => continuous_iff_continuousAt.2 fun t => (li_deriv c i t).continuousAt)
    (ch_cont c ρ h)

/-- `Q` and its derivatives vanish outside the pulse interval. -/
lemma Qj_out {c ρ h t : ℝ} (ht : h ≤ |ρ * (t - c)|) (j : ℕ) : Qj c ρ h j t = 0 := by
  have h1 : (∀ i, th i (h + ρ * (t - c)) = 0) ∨ (∀ i, th i (h - ρ * (t - c)) = 0) := by
    rcases le_abs'.1 ht with h2 | h2
    · exact Or.inl fun i => th_nonpos i (by linarith)
    · exact Or.inr fun i => th_nonpos i (by linarith)
  have h2 : ∀ i, ch c ρ h i t = 0 := by
    intro i
    unfold ch
    rcases h1 with h1 | h1 <;> rcases i with _ | _ | _ | _ | i <;> simp [lb, h1]
  unfold Qj
  rcases j with _ | _ | _ | _ | j <;> simp [lb, h2]

/-- On the plateau `Q` is the linear function `2 (t - c)`. -/
lemma Qj_in {c ρ h t : ℝ} (ht : |ρ * (t - c)| ≤ h - 1) {j : ℕ} (hj : j ≤ 3) :
    Qj c ρ h j t = li c j t := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have a : 1 ≤ h + ρ * (t - c) := by linarith
  have b : 1 ≤ h - ρ * (t - c) := by linarith
  have h2 : ch c ρ h 0 t = 1 ∧ ch c ρ h 1 t = 0 ∧ ch c ρ h 2 t = 0 ∧ ch c ρ h 3 t = 0 := by
    unfold ch
    simp [lb, th_one a, th_one b, th_ge _ a, th_ge _ b]
  obtain ⟨e0, e1, e2, e3⟩ := h2
  unfold Qj
  interval_cases j <;> simp [lb, e0, e1, e2, e3]

lemma Qj_bound : ∃ C, 0 ≤ C ∧ ∀ c ρ h t : ℝ, |t - c| ≤ 1 → 1 ≤ ρ → ∀ j ≤ 3,
    |Qj c ρ h j t| ≤ C * ρ ^ 6 := by
  obtain ⟨C, hC1, hC⟩ := th_bound_all
  refine ⟨8 * (2 * (8 * (C * C))), by positivity, fun c ρ h t ht hρ => ?_⟩
  have hp : ∀ i ≤ 3, ρ ^ i ≤ ρ ^ 3 := fun i hi => pow_le_pow_right₀ hρ hi
  have h1 : ∀ i ≤ 3, |ρ ^ i * th i (h + ρ * (t - c))| ≤ ρ ^ 3 * C := fun i hi => by
    rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : (0 : ℝ) ≤ ρ)]
    exact mul_le_mul (hp i hi) (hC i hi _) (abs_nonneg _) (by positivity)
  have h2 : ∀ i ≤ 3, |(-ρ) ^ i * th i (h - ρ * (t - c))| ≤ ρ ^ 3 * C := fun i hi => by
    rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ ρ)]
    exact mul_le_mul (hp i hi) (hC i hi _) (abs_nonneg _) (by positivity)
  have h3 : ∀ i ≤ 3, |li c i t| ≤ 2 := by
    intro i _
    unfold li
    split_ifs
    · rw [abs_mul, abs_two]; linarith
    · rw [abs_two]
    · rw [abs_zero]; norm_num
  intro j hj
  refine (lb_bound h3 (lb_bound h1 h2) j hj).trans (le_of_eq ?_)
  ring

end Cutoff

section Schedule

/-- Centre of the time interval of block `n = √N`. -/
noncomputable def cc (N : ℕ) : ℝ := ((Nat.sqrt N : ℝ) + 1)⁻¹
/-- Inverse length scale of block `n = √N`. -/
noncomputable def rr (N : ℕ) : ℝ := 4 * ((Nat.sqrt N : ℝ) + 1) ^ 3
/-- Distance from `N` to the end of its block. -/
noncomputable def hh (N : ℕ) : ℝ := ((Nat.sqrt N : ℝ) + 1) ^ 2 - 1 - N

/-- The pulse functions `Q_N` and their derivatives. -/
noncomputable def qq (N j : ℕ) (t : ℝ) : ℝ := Qj (cc N) (rr N) (hh N) j t

lemma hh_le (N : ℕ) : hh N ≤ 2 * (Nat.sqrt N : ℝ) := by
  have h : ((Nat.sqrt N : ℝ)) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  unfold hh; linarith

lemma qq_deriv (N : ℕ) {j : ℕ} (hj : j < 3) (t : ℝ) : HasDerivAt (qq N j) (qq N (j + 1) t) t :=
  Qj_deriv _ _ _ _ j hj

lemma qq_cont (N : ℕ) {j : ℕ} (hj : j ≤ 3) : Continuous (qq N j) := Qj_cont _ _ _ j hj

lemma qq_bound : ∃ C, 0 ≤ C ∧ ∀ N : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ 3,
    |qq N j t| ≤ C * ((N : ℝ) + 1) ^ 18 := by
  obtain ⟨C, hC, h⟩ := Qj_bound
  refine ⟨C * 4 ^ 6, by positivity, fun N t ht j hj => ?_⟩
  have h0 : (0 : ℝ) ≤ Nat.sqrt N := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by linarith
  have h2 : (Nat.sqrt N : ℝ) ≤ N := by exact_mod_cast Nat.sqrt_le_self N
  have hr : 1 ≤ rr N := by
    unfold rr
    have := one_le_pow₀ (n := 3) h1
    linarith
  have hc : |t - cc N| ≤ 1 := by
    have a : 0 < cc N := by unfold cc; positivity
    have b : cc N ≤ 1 := inv_le_one_of_one_le₀ h1
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  refine (h (cc N) (rr N) (hh N) t hc hr j hj).trans ?_
  have h3 : rr N ≤ 4 * ((N : ℝ) + 1) ^ 3 := by unfold rr; gcongr
  calc C * rr N ^ 6 ≤ C * (4 * ((N : ℝ) + 1) ^ 3) ^ 6 := by gcongr
    _ = _ := by ring

lemma qq_end {N : ℕ} (h : N + 1 = (Nat.sqrt N + 1) ^ 2) (j : ℕ) (t : ℝ) : qq N j t = 0 := by
  have h1 : hh N = 0 := by
    have : (N : ℝ) + 1 = ((Nat.sqrt N : ℝ) + 1) ^ 2 := by exact_mod_cast h
    unfold hh; linarith
  exact Qj_out (by rw [h1]; exact abs_nonneg _) j

lemma sqrt_step {N : ℕ} (h : N + 1 ≠ (Nat.sqrt N + 1) ^ 2) : Nat.sqrt (N + 1) = Nat.sqrt N := by
  have h1 : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have h2 : Nat.sqrt (N + 1) < Nat.sqrt N + 1 := Nat.sqrt_lt'.2 (by omega)
  have h3 : Nat.sqrt N ≤ Nat.sqrt (N + 1) := Nat.sqrt_le_sqrt (Nat.le_succ N)
  omega

/-- When the entry at `N` is active, the donor `N + 1` is at rest. -/
lemma qq_nest (N j : ℕ) (t : ℝ) : qq N 3 t * qq (N + 1) j t = 0 := by
  by_cases h : N + 1 = (Nat.sqrt N + 1) ^ 2
  · rw [qq_end h, zero_mul]
  · have h1 := sqrt_step h
    rcases le_total |rr N * (t - cc N)| (hh N - 1) with h2 | h2
    · have : qq N 3 t = 0 := by
        unfold qq
        rw [Qj_in h2 le_rfl]
        simp [li]
      rw [this, zero_mul]
    · have : qq (N + 1) j t = 0 := by
        refine Qj_out ?_ j
        have a : cc (N + 1) = cc N := by unfold cc; rw [h1]
        have b : rr (N + 1) = rr N := by unfold rr; rw [h1]
        have c : hh (N + 1) = hh N - 1 := by unfold hh; rw [h1]; push_cast; ring
        rw [a, b, c]; exact h2
      rw [this, mul_zero]

lemma rc_eq (N : ℕ) : rr N * cc N = 4 * ((Nat.sqrt N : ℝ) + 1) ^ 2 := by
  have : (Nat.sqrt N : ℝ) + 1 ≠ 0 := by positivity
  unfold rr cc; field_simp

lemma qq_zero (N j : ℕ) : qq N j 0 = 0 := by
  refine Qj_out ((hh_le N).trans ?_) j
  have h0 : (0 : ℝ) ≤ Nat.sqrt N := Nat.cast_nonneg _
  rw [zero_sub, mul_neg, abs_neg, rc_eq]
  refine le_trans ?_ (le_abs_self _)
  nlinarith

/-- At a fixed time only finitely many entries are displaced. -/
lemma qq_ev {s : ℝ} (hs : 0 ≤ s) : ∃ M : ℕ, ∀ N ≥ M, ∀ j, qq N j s = 0 := by
  rcases hs.eq_or_lt with rfl | hs
  · exact ⟨0, fun N _ j => qq_zero N j⟩
  · obtain ⟨K, hK⟩ := exists_nat_gt (2 / s)
    refine ⟨K ^ 2, fun N hN j => Qj_out ((hh_le N).trans ?_) j⟩
    have h1 : (K : ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.le_sqrt'.2 hN
    have h0 : (0 : ℝ) ≤ Nat.sqrt N := Nat.cast_nonneg _
    rw [div_lt_iff₀ hs] at hK
    have h2 : 2 ≤ ((Nat.sqrt N : ℝ) + 1) * s := by nlinarith
    have h3 : rr N * (s - cc N) =
        4 * ((Nat.sqrt N : ℝ) + 1) ^ 2 * (((Nat.sqrt N : ℝ) + 1) * s - 1) := by
      rw [mul_sub, rc_eq]; unfold rr; ring
    refine le_trans ?_ (le_abs_self _)
    rw [h3]
    have h4 : 4 * ((Nat.sqrt N : ℝ) + 1) ^ 2 * 1 ≤
        4 * ((Nat.sqrt N : ℝ) + 1) ^ 2 * (((Nat.sqrt N : ℝ) + 1) * s - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

/-- At the centre of block `n` all other blocks are at rest. -/
lemma qq_other {N n : ℕ} (h : Nat.sqrt N ≠ n) (j : ℕ) : qq N j (((n : ℝ) + 1)⁻¹) = 0 := by
  refine Qj_out ((hh_le N).trans ?_) j
  have h3 : rr N * (((n : ℝ) + 1)⁻¹ - cc N) =
      4 * ((Nat.sqrt N : ℝ) + 1) ^ 2 * ((Nat.sqrt N : ℝ) - n) / ((n : ℝ) + 1) := by
    have a : (Nat.sqrt N : ℝ) + 1 ≠ 0 := by positivity
    have b : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_sub, rc_eq]; unfold rr; field_simp; ring
  rw [h3]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ Nat.sqrt N := Nat.cast_nonneg _
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  generalize Nat.sqrt N = m at *
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h1
    refine le_trans ?_ (neg_le_abs _)
    rw [← neg_div, le_div_iff₀ hp]
    obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (n : ℝ) - m := ⟨_, rfl⟩
    have hk1 : 1 ≤ k := by linarith
    have e : (n : ℝ) = m + k := by linarith
    rw [e]
    have a1 : 0 ≤ ((m : ℝ) + 1) ^ 2 * (k - 1) := mul_nonneg (by positivity) (by linarith)
    have a2 : 0 ≤ (m : ℝ) * k := by positivity
    have a3 : 0 ≤ (m : ℝ) ^ 2 * k := by positivity
    nlinarith
  · have h2 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h1
    refine le_trans ?_ (le_abs_self _)
    rw [le_div_iff₀ hp]
    have a1 : 0 ≤ ((m : ℝ) + 1) ^ 2 * ((m : ℝ) - n - 1) := mul_nonneg (by positivity) (by linarith)
    have a2 : (m : ℝ) * ((n : ℝ) + 1) ≤ m * m := mul_le_mul_of_nonneg_left h2 hm
    nlinarith

/-- At the centre of block `n` every active entry of the block sits on its plateau. -/
lemma qq_peak {N n : ℕ} (h : Nat.sqrt N = n) (h' : N + 1 ≠ (n + 1) ^ 2) :
    qq N 1 (((n : ℝ) + 1)⁻¹) = 2 ∧ qq N 2 (((n : ℝ) + 1)⁻¹) = 0 := by
  subst h
  have h1 : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have h2 : (N : ℝ) + 1 + 1 ≤ ((Nat.sqrt N : ℝ) + 1) ^ 2 := by
    exact_mod_cast (by omega : N + 1 + 1 ≤ (Nat.sqrt N + 1) ^ 2)
  have h3 : |rr N * (((Nat.sqrt N : ℝ) + 1)⁻¹ - cc N)| ≤ hh N - 1 := by
    unfold cc hh
    rw [sub_self, mul_zero, abs_zero]; linarith
  unfold qq
  rw [Qj_in h3 (by norm_num), Qj_in h3 (by norm_num)]
  simp [li]

lemma qq_two (N n : ℕ) : qq N 2 (((n : ℝ) + 1)⁻¹) = 0 := by
  by_cases h : Nat.sqrt N = n
  · by_cases h' : N + 1 = (n + 1) ^ 2
    · exact qq_end (by rw [h]; exact h') _ _
    · exact (qq_peak h h').2
  · exact qq_other h 2

end Schedule

section Multipliers

/-- Families of functions on `[0,1]`, polynomially bounded in the index. -/
def Good (f : ℕ → ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧ ∀ N : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, |f N t| ≤ C * ((N : ℝ) + 1) ^ r

lemma Good.add {f g : ℕ → ℝ → ℝ} (hf : Good f) (hg : Good g) : Good fun N t => f N t + g N t := by
  obtain ⟨C, r, hC, h⟩ := hf
  obtain ⟨C', r', hC', h'⟩ := hg
  refine ⟨C + C', r + r', by positivity, fun N t ht => (abs_add_le _ _).trans ?_⟩
  have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  calc |f N t| + |g N t| ≤ C * ((N : ℝ) + 1) ^ r + C' * ((N : ℝ) + 1) ^ r' :=
        add_le_add (h N t ht) (h' N t ht)
    _ ≤ C * ((N : ℝ) + 1) ^ (r + r') + C' * ((N : ℝ) + 1) ^ (r + r') := by
        gcongr
        · exact Nat.le_add_right _ _
        · exact Nat.le_add_left _ _
    _ = _ := by ring

lemma Good.mul_bdd {f : ℕ → ℝ → ℝ} (hf : Good f) {g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ B) : Good fun N t => g t * f N t := by
  obtain ⟨C, r, hC, h⟩ := hf
  refine ⟨B * C, r, by positivity, fun N t ht => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul (hg t ht) (h N t ht) (abs_nonneg _) hB

/-- The diagonal operators of a family. -/
noncomputable def Mu (f : ℕ → ℝ → ℝ) (t : ℝ) : Rapid →L[ℂ] Rapid := mult fun N => ((f N t : ℝ) : ℂ)

lemma co_Mu {f : ℕ → ℝ → ℝ} (hf : Good f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Rapid) (N : ℕ) :
    co (Mu f t x) N = ((f N t : ℝ) : ℂ) * co x N := by
  obtain ⟨C, r, -, h⟩ := hf
  refine co_mult (b := fun N => ((f N t : ℝ) : ℂ)) ⟨C, r, fun n => ?_⟩ x N
  rw [Complex.norm_real]; exact h n t ht

lemma Mu_cont {f : ℕ → ℝ → ℝ} (hf : Good f) (hc : ∀ N, Continuous (f N)) (x : Rapid) :
    ContinuousOn (fun t => Mu f t x) (Icc 0 1) := by
  intro t ht
  have hf' := hf
  obtain ⟨C, r, hC, h⟩ := hf'
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ N, ‖co (Mu f t x) N‖ ≤ C * ((N : ℝ) + 1) ^ r * ‖co x N‖ := by
    intro t ht N
    rw [co_Mu hf ht, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (h N t ht) (norm_nonneg _)
  refine conv _ (dom_ok C r hC x) ?_ (hb t ht) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs using hb s hs
  · intro N
    rw [co_Mu hf ht]
    refine Tendsto.congr' ?_ (((Complex.continuous_ofReal.comp (hc N)).mul
      (continuous_const (y := co x N))).continuousWithinAt (s := Icc 0 1) (x := t))
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [co_Mu hf hs]; rfl

lemma Mu_deriv {f f' : ℕ → ℝ → ℝ} (hf : Good f) (hf' : Good f')
    (hd : ∀ N t, HasDerivAt (f N) (f' N t) t) (x : Rapid) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivOn 1 (fun t => Mu f t x) (Mu f' t x) t := by
  have hg := hf'
  obtain ⟨C, r, hC, h⟩ := hg
  have e : ∀ s ∈ Icc (0 : ℝ) 1, ∀ N,
      co ((((s - t)⁻¹ : ℝ) : ℂ) • (Mu f s x - Mu f t x)) N =
        (((s - t)⁻¹ * (f N s - f N t) : ℝ) : ℂ) * co x N := by
    intro s hs N
    change (((s - t)⁻¹ : ℝ) : ℂ) * (co (Mu f s x) N - co (Mu f t x) N) = _
    rw [co_Mu hf hs, co_Mu hf ht]
    push_cast; ring
  refine conv _ (dom_ok C r hC x) ?_ ?_ ?_
  · filter_upwards [ev_mem, ev_ne] with s hs hne N
    rw [e s hs, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_real, norm_mul, norm_inv]
    have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f N) (f' := f' N) (C := C * ((N : ℝ) + 1) ^ r)
      (fun y _ => (hd N y).hasDerivWithinAt) (fun y hy => h N y hy) ht hs
    have h2 : 0 < ‖s - t‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [inv_mul_le_iff₀ h2]
    linarith
  · intro N
    rw [co_Mu hf' ht, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (h N t ht) (norm_nonneg _)
  · intro N
    have h1 := (hasDerivAt_iff_tendsto_slope.1 (hd N t)).mono_left
      (nhdsWithin_mono t (fun x hx => hx.2 : Icc (0 : ℝ) 1 \ {t} ⊆ {t}ᶜ))
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul_const (co x N)
    rw [co_Mu hf' ht]
    refine Tendsto.congr' ?_ h2
    filter_upwards [ev_mem] with s hs
    rw [e s hs]
    simp only [Function.comp, slope, vsub_eq_sub, smul_eq_mul]

/-- The shift `(x_N) ↦ (x_{N+1})`. -/
lemma exists_shift : ∃ S : Rapid →L[ℂ] Rapid, ∀ x N, co (S x) N = co x (N + 1) := by
  have hb : ∀ (x : Rapid) (m N : ℕ), ((N : ℝ) + 1) ^ m * ‖co x (N + 1)‖ ≤ ‖x.1 m‖ := by
    intro x m N
    refine le_trans ?_ (co_bound x m (N + 1))
    have : (N : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    gcongr
  let f : Rapid →ₗ[ℂ] Rapid :=
    { toFun := fun x => mk (fun N => co x (N + 1)) fun m => ⟨_, hb x m⟩
      map_add' := fun x y => co_ext fun n => by
        rw [co_add, co_mk, co_mk, co_mk, co_add]
      map_smul' := fun s x => co_ext fun n => by
        rw [RingHom.id_apply, co_smul, co_mk, co_mk, co_smul] }
  have hf : Continuous f := by
    refine WithSeminorms.continuous_of_isBounded sn_with sn_with f
      (Seminorm.IsBounded.of_real fun m => ⟨{m}, 1, fun x => ?_⟩)
    rw [Finset.sup_singleton, sn_apply, sn_apply, one_mul]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun n => ?_
    rw [(f x).2 m n, norm_wt]
    have h1 : (f x).1 0 n = co x (n + 1) := co_mk _ _ n
    rw [h1]
    exact hb x m n
  exact ⟨⟨f, hf⟩, fun x n => co_mk _ _ n⟩

noncomputable def Sh : Rapid →L[ℂ] Rapid := Classical.choose exists_shift

lemma co_Sh (x : Rapid) (N : ℕ) : co (Sh x) N = co x (N + 1) := Classical.choose_spec exists_shift x N

end Multipliers

section OrderTwo

/-- Coefficient families of the solutions with data at time `0`. -/
def E0 (j : ℕ) (_ : ℕ) (_ : ℝ) : ℝ := if j = 0 then 1 else 0
def E1 (j : ℕ) (_ : ℕ) (t : ℝ) : ℝ := if j = 0 then t else if j = 1 then 1 else 0
noncomputable def FF (j N : ℕ) (t : ℝ) : ℝ := qq N (j + 1) t
noncomputable def GG (j N : ℕ) (t : ℝ) : ℝ := t * qq N (j + 1) t + ((j : ℝ) - 2) * qq N j t

lemma E0_good (j : ℕ) : Good (E0 j) := by
  refine ⟨1, 0, zero_le_one, fun N t _ => ?_⟩
  unfold E0; split_ifs <;> simp

lemma E1_good (j : ℕ) : Good (E1 j) := by
  refine ⟨1, 0, zero_le_one, fun N t ht => ?_⟩
  unfold E1
  split_ifs
  · rw [abs_of_nonneg ht.1]; simpa using ht.2
  · simp
  · simp

lemma qq_good {j : ℕ} (hj : j ≤ 3) : Good fun N t => qq N j t := by
  obtain ⟨C, hC, h⟩ := qq_bound
  exact ⟨C, 18, hC, fun N t ht => h N t ht j hj⟩

lemma FF_good {j : ℕ} (hj : j ≤ 2) : Good (FF j) := qq_good (by omega)

lemma GG_good {j : ℕ} (hj : j ≤ 2) : Good (GG j) := by
  refine ((qq_good (j := j + 1) (by omega)).mul_bdd (g := fun t => t) zero_le_one
    fun t ht => ?_).add
    ((qq_good (j := j) (by omega)).mul_bdd (g := fun _ => (j : ℝ) - 2) (abs_nonneg _)
      fun _ _ => le_rfl)
  rw [abs_of_nonneg ht.1]; exact ht.2

lemma E0_deriv (j N : ℕ) (t : ℝ) : HasDerivAt (E0 j N) (E0 (j + 1) N t) t := by
  unfold E0
  rw [if_neg (Nat.succ_ne_zero j)]
  exact hasDerivAt_const t _

lemma E1_deriv (j N : ℕ) (t : ℝ) : HasDerivAt (E1 j N) (E1 (j + 1) N t) t := by
  unfold E1
  rcases j with _ | j
  · have := hasDerivAt_id' t
    simpa using this
  · simpa using hasDerivAt_const t _

lemma FF_deriv {j : ℕ} (hj : j < 2) (N : ℕ) (t : ℝ) : HasDerivAt (FF j N) (FF (j + 1) N t) t :=
  qq_deriv N (by omega) t

lemma GG_deriv {j : ℕ} (hj : j < 2) (N : ℕ) (t : ℝ) : HasDerivAt (GG j N) (GG (j + 1) N t) t := by
  refine (((hasDerivAt_id t).mul (qq_deriv N (j := j + 1) (by omega) t)).add
    ((qq_deriv N (j := j) (by omega) t).const_mul ((j : ℝ) - 2))).congr_deriv ?_
  unfold GG
  simp only [id]
  push_cast; ring

/-- The `j`-th derivative at time `t` of the solution with data `x` at time `0`, as an operator. -/
noncomputable def DL (j : ℕ) (t : ℝ) : (Rapid × Rapid) →L[ℂ] Rapid :=
  (Mu (E0 j) t).comp (ContinuousLinearMap.fst ℂ Rapid Rapid) +
  (Mu (E1 j) t).comp (ContinuousLinearMap.snd ℂ Rapid Rapid) +
  (Mu (FF j) t).comp (Sh.comp (ContinuousLinearMap.fst ℂ Rapid Rapid)) +
  (Mu (GG j) t).comp (Sh.comp (ContinuousLinearMap.snd ℂ Rapid Rapid))

lemma DL_apply (j : ℕ) (t : ℝ) (x : Rapid × Rapid) : DL j t x =
    Mu (E0 j) t x.1 + Mu (E1 j) t x.2 + Mu (FF j) t (Sh x.1) + Mu (GG j) t (Sh x.2) := rfl

lemma co_DL {j : ℕ} (hj : j ≤ 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Rapid × Rapid) (N : ℕ) :
    co (DL j t x) N = ((E0 j N t : ℝ) : ℂ) * co x.1 N + ((E1 j N t : ℝ) : ℂ) * co x.2 N +
      ((FF j N t : ℝ) : ℂ) * co x.1 (N + 1) + ((GG j N t : ℝ) : ℂ) * co x.2 (N + 1) := by
  rw [DL_apply, co_add, co_add, co_add, co_Mu (E0_good j) ht, co_Mu (E1_good j) ht,
    co_Mu (FF_good hj) ht, co_Mu (GG_good hj) ht, co_Sh, co_Sh]

lemma DL_jet (x : Rapid × Rapid) : IsCkJet 1 2 fun j t => DL j t x where
  deriv := by
    intro j hj t ht
    simp only [DL_apply]
    exact hd_add (hd_add (hd_add
      (Mu_deriv (E0_good j) (E0_good _) (E0_deriv j) _ ht)
      (Mu_deriv (E1_good j) (E1_good _) (E1_deriv j) _ ht))
      (Mu_deriv (FF_good hj.le) (FF_good hj) (FF_deriv hj) _ ht))
      (Mu_deriv (GG_good hj.le) (GG_good hj) (GG_deriv hj) _ ht)
  cont := by
    intro j hj
    simp only [DL_apply]
    refine ((ContinuousOn.add (Mu_cont (E0_good j) (fun N => ?_) _)
      (Mu_cont (E1_good j) (fun N => ?_) _)).add (Mu_cont (FF_good hj) (fun N => ?_) _)).add
      (Mu_cont (GG_good hj) (fun N => ?_) _)
    · exact continuous_iff_continuousAt.2 fun t => (E0_deriv j N t).continuousAt
    · exact continuous_iff_continuousAt.2 fun t => (E1_deriv j N t).continuousAt
    · exact qq_cont N (by omega)
    · exact (continuous_id.mul (qq_cont N (by omega))).add
        (continuous_const.mul (qq_cont N (by omega)))

/-- The operators of the order two counterexample: `(A t x)_N = Q_N'''(t) x_{N+1}`. -/
noncomputable def A2 (t : ℝ) : Rapid →L[ℂ] Rapid := (Mu (FF 2) t).comp Sh

lemma co_A2 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Rapid) (N : ℕ) :
    co (A2 t x) N = ((qq N 3 t : ℝ) : ℂ) * co x (N + 1) := by
  change co (Mu (FF 2) t (Sh x)) N = _
  rw [co_Mu (FF_good le_rfl) ht, co_Sh]; rfl

lemma A2_cont (x : Rapid) : ContinuousOn (fun t => A2 t x) (Icc 0 1) :=
  Mu_cont (FF_good le_rfl) (fun N => qq_cont N le_rfl) (Sh x)

lemma DL_eqn {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Rapid × Rapid) :
    DL 2 t x = A2 t (DL 0 t x) := by
  refine co_ext fun N => ?_
  rw [co_A2 ht, co_DL le_rfl ht, co_DL (by norm_num) ht]
  have h0 : ((qq N 3 t : ℝ) : ℂ) * ((qq (N + 1) 0 t : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_mul, qq_nest, Complex.ofReal_zero]
  have h1 : ((qq N 3 t : ℝ) : ℂ) * ((qq (N + 1) 1 t : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_mul, qq_nest, Complex.ofReal_zero]
  simp only [E0, E1, FF, GG]
  push_cast
  norm_num
  linear_combination (-(co x.1 (N + 1 + 1)) - t * co x.2 (N + 1 + 1)) * h1 +
    2 * co x.2 (N + 1 + 1) * h0

lemma DL_zero (x : Rapid × Rapid) : DL 0 0 x = x.1 ∧ DL 1 0 x = x.2 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  constructor
  · refine co_ext fun N => ?_
    rw [co_DL (by norm_num) h0]
    simp [E0, E1, FF, GG, qq_zero]
  · refine co_ext fun N => ?_
    rw [co_DL (by norm_num) h0]
    simp [E0, E1, FF, GG, qq_zero]

/-- The state at time `s` as a function of the state at time `0`. -/
noncomputable def Vs (s : ℝ) : (Rapid × Rapid) →L[ℂ] (Rapid × Rapid) := (DL 0 s).prod (DL 1 s)

/-- The free flow. -/
noncomputable def Fr (s : ℂ) : (Rapid × Rapid) →L[ℂ] (Rapid × Rapid) :=
  (ContinuousLinearMap.fst ℂ Rapid Rapid + s • ContinuousLinearMap.snd ℂ Rapid Rapid).prod
    (ContinuousLinearMap.snd ℂ Rapid Rapid)

lemma Fr_apply (s : ℂ) (x : Rapid × Rapid) : Fr s x = (x.1 + s • x.2, x.2) := rfl

lemma Fr_mul (s : ℂ) : Fr s * Fr (-s) = 1 := by
  refine ContinuousLinearMap.ext fun x => ?_
  change Fr s (Fr (-s) x) = x
  rw [Fr_apply, Fr_apply]
  refine Prod.ext ?_ rfl
  change x.1 + (-s) • x.2 + s • x.2 = x.1
  rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]

lemma nilp {K : (Rapid × Rapid) →L[ℂ] (Rapid × Rapid)} {M : ℕ}
    (h : ∀ x N, (M ≤ N ∨ (co x.1 (N + 1) = 0 ∧ co x.2 (N + 1) = 0)) →
      co (K x).1 N = 0 ∧ co (K x).2 N = 0) : IsNilpotent K := by
  have h1 : ∀ k x N, M ≤ N + k → co ((K ^ (k + 1)) x).1 N = 0 ∧ co ((K ^ (k + 1)) x).2 N = 0 := by
    intro k
    induction k with
    | zero =>
      intro x N hN
      rw [zero_add, pow_one]
      exact h x N (Or.inl hN)
    | succ k ih =>
      intro x N hN
      rw [pow_succ']
      exact h _ N (Or.inr (ih x (N + 1) (by omega)))
  refine ⟨M + 1, ContinuousLinearMap.ext fun x => ?_⟩
  exact Prod.ext (co_ext fun N => (h1 M x N (by omega)).1)
    (co_ext fun N => (h1 M x N (by omega)).2)

/-- For each fixed `s` the state map is invertible with continuous inverse. -/
lemma Vs_unit {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : IsUnit (Vs s) := by
  obtain ⟨M, hM⟩ := qq_ev hs.1
  have h1 : IsNilpotent (Fr (-(s : ℂ)) * Vs s - 1) := by
    refine nilp (M := M) fun x N hN => ?_
    have e1 : ((Fr (-(s : ℂ)) * Vs s - 1) x).1 = DL 0 s x + (-(s : ℂ)) • DL 1 s x - x.1 := rfl
    have e2 : ((Fr (-(s : ℂ)) * Vs s - 1) x).2 = DL 1 s x - x.2 := rfl
    have c1 := co_DL (j := 0) (by norm_num) hs x N
    have c2 := co_DL (j := 1) (by norm_num) hs x N
    have hsub : ∀ a b : Rapid, co (a - b) N = co a N - co b N := fun _ _ => rfl
    rw [e1, e2, hsub, hsub, co_add, co_smul, c1, c2]
    rcases hN with hN | ⟨h2, h3⟩
    · have q0 := hM N hN 0
      have q1 := hM N hN 1
      have q2 := hM N hN 2
      constructor <;> simp [E0, E1, FF, GG, q0, q1, q2]
    · rw [h2, h3]
      constructor <;> simp [E0, E1]
  have h2 : IsUnit (Fr (-(s : ℂ)) * Vs s) := by
    have := IsNilpotent.isUnit_one_add (R := (Rapid × Rapid) →L[ℂ] (Rapid × Rapid)) h1
    have e : (1 : (Rapid × Rapid) →L[ℂ] (Rapid × Rapid)) + (Fr (-(s : ℂ)) * Vs s - 1) =
        Fr (-(s : ℂ)) * Vs s := by abel
    exact Eq.mp (congrArg IsUnit e) this
  have h3 : IsUnit (Fr (s : ℂ)) :=
    ⟨⟨Fr s, Fr (-s), Fr_mul s, by simpa using Fr_mul (-(s : ℂ))⟩, rfl⟩
  have h4 := h3.mul h2
  rwa [← mul_assoc, Fr_mul, one_mul] at h4

variable {c : ℕ → ℂ}

lemma DL_sol (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 1) {s : ℝ} (x : Rapid × Rapid)
    {y : Fin 2 → Rapid} (hy : Vs s x = (y 0, y 1)) :
    IsSolutionJet 1 2 c (fun t φ => A2 t φ) s y (fun j t => DL j t x) where
  jet := DL_jet x
  eqn := by
    intro t ht
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, zero_smul,
      zero_smul, one_smul, zero_add, zero_add]
    exact DL_eqn ht x
  data := by
    intro j
    fin_cases j
    · exact congrArg Prod.fst hy
    · exact congrArg Prod.snd hy

lemma second_zero {h h1 : ℝ → ℂ} (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivOn 1 h (h1 t) t)
    (hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivOn 1 h1 0 t) (e : h 0 = 0) (e1 : h1 0 = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, h t = 0 := by
  have a := const_of_deriv_zero one_pos hd1
  have b : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivOn 1 h 0 r := fun r hr => by
    have := hd r hr
    rwa [a r hr, e1] at this
  intro t ht
  rw [const_of_deriv_zero one_pos b t ht, e]

lemma exists_end (N : ℕ) : ∃ k, ∀ j t, qq (N + k) j t = 0 := by
  have h1 : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have h2 : Nat.sqrt N ^ 2 ≤ N := Nat.sqrt_le' N
  refine ⟨(Nat.sqrt N + 1) ^ 2 - 1 - N, fun j t => qq_end ?_ j t⟩
  have h3 : N + ((Nat.sqrt N + 1) ^ 2 - 1 - N) = Nat.sqrt N ^ 2 + 2 * Nat.sqrt N := by
    have : (Nat.sqrt N + 1) ^ 2 = Nat.sqrt N ^ 2 + 2 * Nat.sqrt N + 1 := by ring
    omega
  rw [h3, Nat.sqrt_add_eq' _ (by omega)]
  ring

lemma sol_zero (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 1) {s : ℝ} {y : Fin 2 → Rapid}
    {d : ℕ → ℝ → Rapid} (hd : IsSolutionJet 1 2 c (fun t φ => A2 t φ) s y d)
    (e0 : d 0 0 = 0) (e1 : d 1 0 = 0) : ∀ t ∈ Icc (0 : ℝ) 1, d 0 t = 0 := by
  have hstep : ∀ N, (∀ t ∈ Icc (0 : ℝ) 1, ((qq N 3 t : ℝ) : ℂ) * co (d 0 t) (N + 1) = 0) →
      ∀ t ∈ Icc (0 : ℝ) 1, co (d 0 t) N = 0 := by
    intro N hN
    refine second_zero (h := fun t => co (d 0 t) N) (h1 := fun t => co (d 1 t) N)
      (fun t ht => ((coL N).continuous.tendsto _).comp (hd.jet.deriv 0 (by norm_num) t ht))
      (fun t ht => ?_) (by simp only [e0]; rfl) (by simp only [e1]; rfl)
    have a : HasDerivOn 1 (fun t => co (d 1 t) N) (co (d 2 t) N) t :=
      ((coL N).continuous.tendsto _).comp (hd.jet.deriv 1 (by norm_num) t ht)
    have b := hd.eqn t ht
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, zero_smul,
      zero_smul, one_smul, zero_add, zero_add] at b
    rwa [b, co_A2 ht, hN t ht] at a
  have key : ∀ k N, (∀ j t, qq (N + k) j t = 0) → ∀ t ∈ Icc (0 : ℝ) 1, co (d 0 t) N = 0 := by
    intro k
    induction k with
    | zero =>
      intro N hN
      exact hstep N fun t _ => by rw [← add_zero N, hN, Complex.ofReal_zero, zero_mul]
    | succ k ih =>
      intro N hN
      refine hstep N fun t ht => ?_
      rw [ih (N + 1) (fun j t => by rw [add_right_comm]; exact hN j t) t ht, mul_zero]
  intro t ht
  refine co_ext fun N => ?_
  obtain ⟨k, hk⟩ := exists_end N
  exact key k N hk t ht

/-- Every solution is given by the explicit formula in terms of its state at time `0`. -/
lemma sol_formula (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 1) {s : ℝ} {y : Fin 2 → Rapid}
    {d : ℕ → ℝ → Rapid} (hd : IsSolutionJet 1 2 c (fun t φ => A2 t φ) s y d) :
    ∀ j ≤ 2, EqOn (d j) (fun t => DL j t (d 0 0, d 1 0)) (Icc 0 1) := by
  refine jets_unique one_pos hd.jet (DL_jet _) fun t ht => ?_
  have a := DL_sol h0 h1 h2 (s := s) (d 0 0, d 1 0)
    (y := fun i => if i = 0 then DL 0 s (d 0 0, d 1 0) else DL 1 s (d 0 0, d 1 0)) (by simp [Vs])
  have b := sol_add (fun t a b => map_add (A2 t) a b) hd
    (sol_smul (fun t r a => map_smul (A2 t) r a) (-1) a)
  have z := DL_zero (d 0 0, d 1 0)
  have e := sol_zero h0 h1 h2 b (by simp [z.1]) (by simp [z.2]) t ht
  simpa [← sub_eq_add_neg, sub_eq_zero] using e

lemma A2_wellPosed (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : WellPosedAt 1 2 c (fun t φ => A2 t φ) s := by
  obtain ⟨u, hu⟩ := Vs_unit hs
  let W : (Rapid × Rapid) →L[ℂ] (Rapid × Rapid) := ((u⁻¹ : Units _) : _ →L[ℂ] _)
  have hVW : ∀ x, Vs s (W x) = x := fun x => by
    rw [← hu]; exact congrArg (fun L : (Rapid × Rapid) →L[ℂ] (Rapid × Rapid) => L x) u.mul_inv
  have hWV : ∀ x, W (Vs s x) = x := fun x => by
    rw [← hu]; exact congrArg (fun L : (Rapid × Rapid) →L[ℂ] (Rapid × Rapid) => L x) u.inv_mul
  refine ⟨fun y t => DL 0 t (W (y 0, y 1)), fun y => ⟨_, rfl, DL_sol h0 h1 h2 _ (hVW _)⟩, ?_, ?_⟩
  · rintro y v ⟨d, rfl, hd⟩ t ht
    have a := sol_formula h0 h1 h2 hd
    have b : Vs s (d 0 0, d 1 0) = (y 0, y 1) :=
      Prod.ext ((a 0 (by norm_num) hs).symm.trans (hd.data 0))
        ((a 1 (by norm_num) hs).symm.trans (hd.data 1))
    change d 0 t = DL 0 t (W (y 0, y 1))
    rw [← b, hWV]
    exact a 0 (by norm_num) ht
  · intro t _
    exact (DL 0 t).continuous.comp (W.continuous.comp
      ((continuous_apply 0).prodMk (continuous_apply 1)))

end OrderTwo

section BlowUp

lemma geom_bdd (m : ℕ) : ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) ^ m * (1 / 2) ^ n ≤ C := by
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one m (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)
  obtain ⟨C, hC⟩ := h1.bddAbove_range
  refine ⟨2 * C, fun n => ?_⟩
  have h2 := hC ⟨n + 1, rfl⟩
  simp only at h2
  push_cast at h2
  have e : ((n : ℝ) + 1) ^ m * (1 / 2) ^ (n + 1) = ((n : ℝ) + 1) ^ m * (1 / 2) ^ n / 2 := by
    rw [pow_succ]; ring
  rw [e] at h2
  linarith

lemma rapid_w (m : ℕ) : ∃ C, ∀ N : ℕ,
    ((N : ℝ) + 1) ^ m * ‖(((1 / 2 : ℝ) ^ Nat.sqrt N : ℝ) : ℂ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := geom_bdd (2 * m)
  refine ⟨C, fun N => le_trans ?_ (hC (Nat.sqrt N))⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_mul]
  have h : (N : ℝ) + 1 ≤ ((Nat.sqrt N : ℝ) + 1) ^ 2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' N : N < (Nat.sqrt N + 1) ^ 2)
  gcongr

/-- The fixed Cauchy datum: `(1/2)^n` on block `n`. -/
noncomputable def ww : Rapid := mk _ rapid_w

lemma co_ww (N : ℕ) : co ww N = (((1 / 2 : ℝ) ^ Nat.sqrt N : ℝ) : ℂ) := co_mk _ _ N

variable {c : ℕ → ℂ}

/-- Backward recursion for the velocity at time `0` of a solution whose velocity at the centre of
block `n` is `ww`. -/
lemma back_rec (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 1) {n : ℕ} {y : Fin 2 → Rapid}
    (hy : y 1 = ww) {d : ℕ → ℝ → Rapid}
    (hd : IsSolutionJet 1 2 c (fun t φ => A2 t φ) (((n : ℝ) + 1)⁻¹) y d) (N : ℕ) :
    co (d 1 0) N = (((1 / 2 : ℝ) ^ Nat.sqrt N : ℝ) : ℂ) +
      ((qq N 1 (((n : ℝ) + 1)⁻¹) : ℝ) : ℂ) * co (d 1 0) (N + 1) := by
  have hs : ((n : ℝ) + 1)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have a := sol_formula h0 h1 h2 hd 1 (by norm_num) hs
  have b : d 1 (((n : ℝ) + 1)⁻¹) = ww := (hd.data 1).trans hy
  have e := congrArg (fun x => co x N) (b.symm.trans a)
  simp only [co_DL (j := 1) (by norm_num) hs] at e
  rw [co_ww] at e
  simp only [E0, E1, FF, GG, Nat.reduceAdd, qq_two] at e
  rw [e]
  push_cast
  norm_num

lemma back_nonneg (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 1) {n : ℕ} {y : Fin 2 → Rapid}
    (hy : y 1 = ww) {d : ℕ → ℝ → Rapid}
    (hd : IsSolutionJet 1 2 c (fun t φ => A2 t φ) (((n : ℝ) + 1)⁻¹) y d) :
    ∀ k ≤ 2 * n, ∀ N, N + k = n ^ 2 + 2 * n →
      ∃ β : ℝ, 2 ^ k * (1 / 2) ^ n ≤ β ∧ co (d 1 0) N = β := by
  have hrec := back_rec h0 h1 h2 hy hd
  have hsq : ∀ k ≤ 2 * n, ∀ N, N + k = n ^ 2 + 2 * n → Nat.sqrt N = n := by
    intro k hk N hN
    obtain ⟨i, rfl⟩ : ∃ i, N = n ^ 2 + i := ⟨2 * n - k, by omega⟩
    exact Nat.sqrt_add_eq' n (by omega)
  intro k
  induction k with
  | zero =>
    intro hk N hN
    have h3 := hsq 0 hk N hN
    refine ⟨(1 / 2) ^ n, by simp, ?_⟩
    have h4 : N + 1 = (Nat.sqrt N + 1) ^ 2 := by
      rw [h3]
      have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      omega
    rw [hrec N, qq_end h4, h3]
    simp
  | succ k ih =>
    intro hk N hN
    have h3 := hsq (k + 1) hk N hN
    obtain ⟨β, hβ, e⟩ := ih (by omega) (N + 1) (by omega)
    have h4 : N + 1 ≠ (n + 1) ^ 2 := by
      have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      omega
    refine ⟨(1 / 2) ^ n + 2 * β, ?_, ?_⟩
    · have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      rw [pow_succ]; linarith
    · rw [hrec N, (qq_peak h3 h4).1, h3, e]
      push_cast; ring

lemma back_all (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 1) {n : ℕ} {y : Fin 2 → Rapid}
    (hy : y 1 = ww) {d : ℕ → ℝ → Rapid}
    (hd : IsSolutionJet 1 2 c (fun t φ => A2 t φ) (((n : ℝ) + 1)⁻¹) y d) (N : ℕ) :
    ∃ β : ℝ, 0 ≤ β ∧ co (d 1 0) N = β := by
  by_cases h : Nat.sqrt N = n
  · have a : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
    have b : Nat.sqrt N ^ 2 ≤ N := Nat.sqrt_le' N
    rw [h] at a b
    have e : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    obtain ⟨β, hβ, hc⟩ := back_nonneg h0 h1 h2 hy hd (n ^ 2 + 2 * n - N) (by omega) N (by omega)
    exact ⟨β, le_trans (by positivity) hβ, hc⟩
  · refine ⟨(1 / 2) ^ Nat.sqrt N, by positivity, ?_⟩
    rw [back_rec h0 h1 h2 hy hd N, qq_other h]
    simp

/-- The states at time `0` are unbounded in the initial time. -/
lemma A2_not_bdd (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 1) : ¬ Bdd 1 2 c A2 := by
  intro hB
  obtain ⟨f, hf⟩ := exists_sum
  obtain ⟨C, hC⟩ := hB (fun _ => ww) f 1
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hs : ((n : ℝ) + 1)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  obtain ⟨S, hS, -⟩ := A2_wellPosed h0 h1 h2 hs
  obtain ⟨d, -, hd⟩ := hS fun _ => ww
  have h3 := hC _ hs d hd
  change ‖f (d 1 0)‖ ≤ C at h3
  obtain ⟨h4, h5⟩ := hf (d 1 0)
  choose β hβ hβ' using back_all h0 h1 h2 rfl hd
  simp only [hβ'] at h4 h5
  rw [← Complex.ofReal_tsum] at h5
  have h6 := (Complex.summable_ofReal.1 h4).le_tsum (n ^ 2) fun m _ => hβ m
  obtain ⟨γ, hγ, e⟩ := back_nonneg h0 h1 h2 rfl hd (2 * n) le_rfl (n ^ 2) rfl
  have h7 : γ = β (n ^ 2) := by exact_mod_cast e.symm.trans (hβ' _)
  rw [h5, Complex.norm_real] at h3
  have h8 := (le_abs_self _).trans h3
  have h9 : (2 : ℝ) ^ (2 * n) * (1 / 2) ^ n = 2 ^ n := by
    rw [pow_mul, ← mul_pow]; norm_num
  have h10 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  linarith

end BlowUp

/-- The counterexample is an instance of the criterion in which both sides are false: the primal
problem `∂ₜ² v = A2 t v` is well posed for every initial time, its states at time `0` are not bounded
in the initial time, and therefore the dual problem `∂ₜ² u = (A2 t)* u` is not well posed. -/
private lemma counterexample :
    (∀ t₀ ∈ Icc (0 : ℝ) 1, PrimalWellPosedAt (X ^ 2) 1 A2 t₀) ∧
    ¬ BoundedInInitialTime (X ^ 2) 1 A2 ∧ ¬ DualWellPosed (X ^ 2) 1 A2 := by
  have hP : (X ^ 2 : ℂ[X]).natDegree = 2 := natDegree_X_pow 2
  have c0 : (X ^ 2 : ℂ[X]).coeff 0 = 0 := by simp [coeff_X_pow]
  have c1 : (X ^ 2 : ℂ[X]).coeff 1 = 0 := by simp [coeff_X_pow]
  have c2 : (X ^ 2 : ℂ[X]).coeff 2 = 1 := by simp [coeff_X_pow]
  have h1 : ∀ t₀ ∈ Icc (0 : ℝ) 1, PrimalWellPosedAt (X ^ 2) 1 A2 t₀ := by
    intro s hs
    unfold PrimalWellPosedAt
    rw [hP]
    exact A2_wellPosed c0 c1 c2 hs
  have h2 : ¬ BoundedInInitialTime (X ^ 2) 1 A2 := by
    intro h3
    have h4 : Bdd 1 (X ^ 2 : ℂ[X]).natDegree (X ^ 2 : ℂ[X]).coeff A2 := h3
    rw [hP] at h4
    exact A2_not_bdd c0 c1 c2 h4
  exact ⟨h1, h2, fun h =>
    h2 ((all_polynomials (X ^ 2) (by omega) Rapid sn sn_with 1 one_pos A2 A2_cont h1).1.1 h)⟩

/-- The original assumptions do not suffice for `∂ₜ² u = A t u`. -/
theorem order_two : ¬ LiteralTransfer (X ^ 2) := fun hL =>
  counterexample.2.2 (hL Rapid sn sn_with 1 one_pos A2 A2_cont counterexample.1)

section Constant

/-! ### Constant polynomials are excluded

If `P = p₀` is constant, there is no time derivative and no Cauchy datum. On `C([0,1], ℂ)` let `B` be
multiplication by `p₀ + x`. Then `p₀ v = B v` has only the solution `0`, but the evaluation at `0`
solves `p₀ u = B* u`. The boundedness condition is empty, so the equivalence of `main` fails. -/

private lemma constant_fails (P : ℂ[X]) (hP : P.natDegree = 0) :
    ∃ B : C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ),
      (∀ t₀ ∈ Icc (0 : ℝ) 1, PrimalWellPosedAt P 1 (fun _ => B) t₀) ∧
      BoundedInInitialTime P 1 (fun _ => B) ∧ ¬ DualWellPosed P 1 (fun _ => B) := by
  let g : C(Icc (0 : ℝ) 1, ℂ) := ⟨fun x => ((x : ℝ) : ℂ), by fun_prop⟩
  let B : C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ) :=
    P.coeff 0 • ContinuousLinearMap.id ℂ _ + ContinuousLinearMap.mul ℂ _ g
  have hB : ∀ v x, B v x = P.coeff 0 * v x + ((x : ℝ) : ℂ) * v x := fun v x => rfl
  have hinj : ∀ v, P.coeff 0 • v = B v → v = 0 := by
    intro v hv
    have h1 : ∀ x : Icc (0 : ℝ) 1, ((x : ℝ) : ℂ) * v x = 0 := by
      intro x
      have h2 := congrArg (fun w : C(Icc (0 : ℝ) 1, ℂ) => w x) hv
      simp only [hB, ContinuousMap.smul_apply, smul_eq_mul] at h2
      linear_combination -h2
    have h3 : EqOn v (fun _ => 0) {0}ᶜ := by
      intro x hx
      refine (mul_eq_zero.1 (h1 x)).resolve_left ?_
      exact_mod_cast fun h => hx (Subtype.ext h)
    have h4 : Dense ({0}ᶜ : Set (Icc (0 : ℝ) 1)) := dense_compl_singleton 0
    exact ContinuousMap.ext fun x =>
      congrFun (Continuous.ext_on h4 v.continuous continuous_const h3) x
  refine ⟨B, fun t₀ _ => ?_, fun y f j => (Fin.cast hP j).elim0, ?_⟩
  · unfold PrimalWellPosedAt
    rw [hP]
    refine ⟨fun _ _ => 0, fun x => ⟨fun _ _ => 0, rfl, ⟨?_, ?_⟩, ?_, fun j => j.elim0⟩, ?_, ?_⟩
    · intro j hj; omega
    · exact fun _ _ => continuousOn_const
    · intro t _; simp
    · rintro x u ⟨d, rfl, hd⟩ t ht
      have h1 := hd.eqn t ht
      rw [zero_add, Finset.sum_range_one] at h1
      exact hinj _ h1
    · exact fun _ _ => continuous_const
  · unfold DualWellPosed
    rw [hP]
    rintro ⟨S, -, h2, -⟩
    let δ : WeakDual ℂ C(Icc (0 : ℝ) 1, ℂ) :=
      StrongDual.toWeakDual (ContinuousMap.evalCLM ℂ (0 : Icc (0 : ℝ) 1))
    have hsol : ∀ r : ℂ, IsSolution 1 0 (fun j => (-1) ^ j * P.coeff j)
        (fun _ => adjointOp B) 0 Fin.elim0 fun _ => r • δ := by
      intro r
      refine ⟨fun _ _ => r • δ, rfl, ⟨?_, ?_⟩, ?_, fun j => j.elim0⟩
      · intro j hj; omega
      · exact fun _ _ => continuousOn_const
      · intro t _
        rw [zero_add, Finset.sum_range_one]
        refine ContinuousLinearMap.ext fun v => ?_
        change ((-1) ^ 0 * P.coeff 0) * (r * v 0) = r * B v 0
        rw [hB]
        simp
        ring
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h3 := (h2 _ _ (hsol 1) h0).trans (h2 _ _ (hsol 0) h0).symm
    have h4 := congrArg (fun f : WeakDual ℂ C(Icc (0 : ℝ) 1, ℂ) => f 1) h3
    change (1 : ℂ) * (1 : C(Icc (0 : ℝ) 1, ℂ)) 0 = 0 * (1 : C(Icc (0 : ℝ) 1, ℂ)) 0 at h4
    simp at h4

end Constant

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_396286.main := by
  exact ⟨fun P hk Φ _ _ _ _ _ _ _ p hp T hT A hA hP =>
      OMA.Aux.all_polynomials P hk Φ p hp T hT A hA hP,
    fun k hk Φ _ _ _ _ _ _ _ p hp T hT A hA hP =>
      OMA.Aux.all_powers k hk Φ p hp T hT A hA hP,
    OMA.Aux.order_two⟩
