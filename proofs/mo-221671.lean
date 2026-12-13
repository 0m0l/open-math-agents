import OMAStatements.S_mo_221671

open OMA.S_mo_221671 Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology
namespace OMA.Aux221671

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev S := OnePoint ℕ
abbrev X := S × S
abbrev infS : S := OnePoint.infty

lemma diagMul {a b : Mat} (ha : a.IsDiag) (hb : b.IsDiag) : (a*b).IsDiag := by
  rw [← ha.diagonal_diag, ← hb.diagonal_diag, Matrix.diagonal_mul_diagonal]
  exact Matrix.isDiag_diagonal _

noncomputable def alg : StarSubalgebra ℂ C(X, Mat) where
  carrier := {a | ∀ x : S, (a (x, infS)).IsDiag}
  mul_mem' := fun ha hb x => diagMul (ha x) (hb x)
  add_mem' := fun ha hb x => Matrix.IsDiag.add (ha x) (hb x)
  algebraMap_mem' := by
    intro z x
    change (algebraMap ℂ Mat z).IsDiag
    rw [Algebra.algebraMap_eq_smul_one]
    exact Matrix.isDiag_smul_one _ _
  star_mem' := fun ha x => Matrix.IsDiag.conjTranspose (ha x)

noncomputable def entry (i j : Fin 2) : Mat →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => a i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

noncomputable def ambientEval (u : X) : C(X, Mat) →L[ℂ] Mat :=
  LinearMap.mkContinuous
    { toFun := fun a : C(X, Mat) => a u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (by
    intro a
    simpa using ContinuousMap.norm_coe_le_norm a u)

instance : IsClosed (alg : Set C(X, Mat)) := by
  change IsClosed {a : C(X, Mat) | ∀ (x : S) (i j : Fin 2), i ≠ j → a (x, infS) i j = 0}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter; intro x
  apply isClosed_iInter; intro i
  apply isClosed_iInter; intro j
  apply isClosed_iInter; intro hij
  exact isClosed_eq ((entry i j).continuous.comp (ambientEval _).continuous) continuous_const

noncomputable abbrev B := alg
noncomputable instance : CStarAlgebra B := StarSubalgebra.cstarAlgebra alg

noncomputable def atPoint (u : X) : B →L[ℂ] Mat :=
  (ambientEval u).comp (alg.toSubalgebra.toSubmodule.subtypeL)
@[simp] lemma atPoint_app (u : X) (a : B) : atPoint u a = a.val u := rfl

noncomputable def cut (U : Set X) (hU : IsClopen U) : B →L[ℂ] B := by
  classical
  refine LinearMap.mkContinuous {toFun := fun a => ⟨⟨U.indicator a.val, hU.continuous_indicator a.val.continuous⟩, ?_⟩, map_add' := ?_, map_smul' := ?_} 1 ?_
  · intro x
    change (U.indicator a.val (x, infS)).IsDiag
    by_cases h : (x, infS) ∈ U
    · simpa [Set.indicator_of_mem h] using a.property x
    · simp [Set.indicator_of_notMem h]
  · intro a b
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change U.indicator (fun x => a.val x + b.val x) x = U.indicator a.val x + U.indicator b.val x
    by_cases h : x ∈ U <;> simp [Set.indicator, h]
  · intro z a
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change U.indicator (fun x => z • a.val x) x = z • U.indicator a.val x
    by_cases h : x ∈ U <;> simp [Set.indicator, h]
  · intro a
    rw [one_mul]
    change ‖(⟨U.indicator a.val, _⟩ : C(X, Mat))‖ ≤ ‖a.val‖
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro x
    by_cases h : x ∈ U <;> simp [Set.indicator, h, ContinuousMap.norm_coe_le_norm]

@[simp] lemma cut_app (U : Set X) (hU : IsClopen U) (a : B) (x : X) : (cut U hU a).val x = U.indicator a.val x := rfl

lemma unit_test (f : StrongDual ℂ B) : ∃ a : B, ‖a‖ ≤ 1 ∧ f a = (‖f a‖ : ℂ) ∧ ‖f‖ / 2 ≤ ‖f a‖ := by
  by_cases hf : f = 0
  · subst f; exact ⟨0, by simp, by simp, by simp⟩
  have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have h := not_le.mpr (show ‖f‖ / 2 < ‖f‖ by linarith)
  have h' : ¬ ∀ a : B, ‖f a‖ ≤ (‖f‖ / 2) * ‖a‖ := fun H => h (f.opNorm_le_bound (by positivity) H)
  push Not at h'
  obtain ⟨a, ha⟩ := h'
  have hp : 0 < ‖f a‖ := lt_of_le_of_lt (by positivity) ha
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr (fun H => by simpa [H] using hp)
  let z : ℂ := (‖f a‖ : ℂ) / (f a) / (‖a‖ : ℂ)
  have hnz : ‖z‖ = ‖a‖⁻¹ := by simp [z, ne_of_gt hp, one_div]
  refine ⟨z • a, ?_, ?_, ?_⟩
  · rw [norm_smul, hnz, inv_mul_cancel₀ (ne_of_gt hn)]
  · rw [map_smul, smul_eq_mul, norm_mul, hnz]
    push_cast
    have hc : f a ≠ 0 := norm_pos_iff.mp hp
    have hca : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hn
    dsimp [z]
    field_simp
  · rw [map_smul, smul_eq_mul, norm_mul, hnz, ← div_eq_inv_mul]
    exact le_of_lt ((lt_div_iff₀ hn).2 ha)

lemma summable_cuts (f : StrongDual ℂ B) (U : ℕ → Set X) (hU : ∀ n, IsClopen (U n))
    (hd : Pairwise fun n m => Disjoint (U n) (U m)) : Summable (fun n => ‖f.comp (cut (U n) (hU n))‖) := by
  classical
  choose a ha hreal hnorm using fun n : ℕ => unit_test (f.comp (cut (U n) (hU n)))
  refine summable_of_sum_le (fun _ => norm_nonneg _) (c := 2 * ‖f‖) fun F => ?_
  let b : B := ∑ n ∈ F, cut (U n) (hU n) (a n)
  have hb : ‖b‖ ≤ 1 := by
    change ‖b.val‖ ≤ 1
    apply (ContinuousMap.norm_le _ zero_le_one).2
    intro x
    have hb' : b.val x = ∑ n ∈ F, (U n).indicator (a n).val x := by
      simpa [b] using map_sum (atPoint x) (fun n => cut (U n) (hU n) (a n)) F
    rw [hb']
    by_cases hx : ∃ n ∈ F, x ∈ U n
    · obtain ⟨n, hn, hxn⟩ := hx
      rw [Finset.sum_eq_single n]
      · rw [Set.indicator_of_mem hxn]
        exact (ContinuousMap.norm_coe_le_norm (a n).val x).trans (ha n)
      · intro m hm hmn
        exact Set.indicator_of_notMem (fun hxm => Set.disjoint_left.mp (hd hmn) hxm hxn) _
      · exact fun h => (h hn).elim
    · rw [Finset.sum_eq_zero fun n hn => Set.indicator_of_notMem (fun h => hx ⟨n, hn, h⟩) _]
      simp
  have hfb : f b = ((∑ n ∈ F, ‖(f.comp (cut (U n) (hU n))) (a n)‖ : ℝ) : ℂ) := by
    simp only [b, map_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun n _ => hreal n
  have hbound := (f.le_opNorm b).trans (mul_le_of_le_one_right (norm_nonneg _) hb)
  rw [hfb, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hbound
  have hh := Finset.sum_le_sum (s := F) (fun n _ => hnorm n)
  rw [← Finset.sum_div] at hh
  linarith

noncomputable def clip (N : ℕ) : C(S,S) :=
  OnePoint.continuousMapMkNat (fun n => if n < N then (n : S) else infS) infS
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n h => by simp [Nat.not_lt.mpr h]⟩))
@[simp] lemma clip_fin (N n : ℕ) : clip N (n : S) = (if n < N then (n : S) else infS) := rfl
@[simp] lemma clip_inf (N : ℕ) : clip N infS = infS := rfl
lemma clip_zero (s : S) : clip 0 s = infS := by cases s <;> simp [show (none : S) = infS from rfl, show ∀ n : ℕ, (some n : S) = (n : S) from fun _ => rfl]

noncomputable def rex (b : Bool) (N : ℕ) : C(X,X) :=
  if b then ⟨fun x => (x.1, clip N x.2), continuous_fst.prodMk ((clip N).continuous.comp continuous_snd)⟩
  else ⟨fun x => (clip N x.1, x.2), ((clip N).continuous.comp continuous_fst).prodMk continuous_snd⟩
@[simp] lemma rex_false (N : ℕ) (x : X) : rex false N x = (clip N x.1, x.2) := rfl
@[simp] lemma rex_true (N : ℕ) (x : X) : rex true N x = (x.1, clip N x.2) := rfl

set_option maxHeartbeats 1000000 in
noncomputable def tr (b : Bool) (N : ℕ) : B →L[ℂ] B :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟨a.val.comp (rex b N), by intro x; cases b <;> exact a.property _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (by
    intro a
    rw [one_mul]
    change ‖a.val.comp (rex b N)‖ ≤ ‖a.val‖
    refine (ContinuousMap.norm_le _ (norm_nonneg (a.val : C(X, Mat)))).2 ?_
    intro x
    exact ContinuousMap.norm_coe_le_norm a.val (rex b N x))

@[simp] lemma tr_app (b : Bool) (N : ℕ) (a : B) (x : X) : (tr b N a).val x = a.val (rex b N x) := rfl

abbrev coord (b : Bool) (x : X) : S := if b then x.2 else x.1
abbrev slice (b : Bool) (n : ℕ) : Set X := {x | coord b x = (n : S)}

lemma slice_clopen (b : Bool) (n : ℕ) : IsClopen (slice b n) := by
  have h : IsClopen ({(n : S)} : Set S) := ⟨isClosed_singleton, by
    have := OnePoint.isOpenEmbedding_coe (X := ℕ)
    simpa using this.isOpenMap ({n} : Set ℕ) (isOpen_discrete _)⟩
  cases b
  · exact h.preimage continuous_fst
  · exact h.preimage continuous_snd

lemma slice_disjoint (b : Bool) : Pairwise fun n m => Disjoint (slice b n) (slice b m) := by
  intro n m h
  exact Set.disjoint_left.mpr (fun {x} (hx : coord b x = (n : S)) (hy : coord b x = (m : S)) => h (OnePoint.coe_injective (hx.symm.trans hy)))

set_option maxHeartbeats 1000000 in
lemma tr_diff (b : Bool) (N : ℕ) (a : B) :
    tr b N a = tr b 0 a + ∑ n ∈ Finset.range N, cut (slice b n) (slice_clopen _ _) (a - tr b 0 a) := by
  classical
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change (tr b N a).val x = (tr b 0 a).val x + atPoint x (∑ n ∈ Finset.range N, cut (slice b n) (slice_clopen _ _) (a - tr b 0 a))
  rw [map_sum]
  simp only [atPoint_app, cut_app]
  by_cases hx : ∃ n < N, coord b x = (n : S)
  · obtain ⟨n, hn, hx⟩ := hx
    rw [Finset.sum_eq_single n]
    · rw [Set.indicator_of_mem (show x ∈ slice b n from hx)]
      have hfix : rex b N x = x := by
        cases b
        · change x.1 = (n : S) at hx
          simp only [rex_false, hx, clip_fin, if_pos hn]
          exact Prod.ext hx.symm rfl
        · change x.2 = (n : S) at hx
          simp only [rex_true, hx, clip_fin, if_pos hn]
          exact Prod.ext rfl hx.symm
      rw [tr_app, hfix]
      change _ = (tr b 0 a).val x + (a.val x - (tr b 0 a).val x)
      abel
    · intro m hm hmn
      have hh : x ∉ slice b m := fun hm' => hmn (OnePoint.coe_injective ((show coord b x = (m : S) from hm').symm.trans hx))
      exact Set.indicator_of_notMem hh _
    · simp [hn]
  · have hh (n : ℕ) (hn : n ∈ Finset.range N) : x ∉ slice b n := fun h => hx ⟨n, Finset.mem_range.mp hn, h⟩
    rw [Finset.sum_eq_zero (fun n hn => Set.indicator_of_notMem (hh n hn) _), add_zero, tr_app, tr_app]
    congr 1
    have hclip : clip N (coord b x) = infS := by
      generalize ht : coord b x = t
      cases t with
      | none => rfl
      | some n =>
        change clip N (n : S) = infS
        simp [show ¬ n < N from fun h => hx ⟨n, h, ht⟩]
    cases b <;> simp_all [coord, clip_zero]

lemma tr_tendsto_aux {D : Type} [NormedAddCommGroup D] (a : C(X,D)) :
    Tendsto (fun N => a.comp (rex false N)) atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h := (OnePoint.continuous_iff_from_nat _).mp a.curry.continuous
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) (ε / 2) (by positivity)
  refine ⟨N, fun M hM => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply (ContinuousMap.dist_le (by positivity)).2
  intro x
  change dist (a (clip M x.1, x.2)) (a x) ≤ ε / 2
  obtain ⟨s,t⟩ := x
  cases s with
  | none => simpa [show (none : S) = infS from rfl] using (show (0 : ℝ) ≤ ε / 2 by positivity)
  | some n =>
    change dist (a (clip M (n : S), t)) (a ((n : S), t)) ≤ ε / 2
    by_cases hn : n < M
    · simpa [hn] using (show (0 : ℝ) ≤ ε / 2 by positivity)
    · simp only [clip_fin, if_neg hn]
      rw [dist_comm]
      have hi := hN n (hM.trans (Nat.le_of_not_gt hn))
      exact ((ContinuousMap.dist_le (by positivity : 0 ≤ ε / 2)).1 hi.le t)

lemma tr_tendsto (b : Bool) (a : B) : Tendsto (fun n => tr b n a) atTop (𝓝 a) := by
  apply tendsto_subtype_rng.mpr
  cases b
  · exact tr_tendsto_aux a.val
  · let k : C(X, Mat) → C(X, Mat) := fun f => f.comp ContinuousMap.prodSwap
    have hk : LipschitzWith 1 k := LipschitzWith.of_dist_le_mul (fun f g => by
      simp only [NNReal.coe_one, one_mul]
      exact (ContinuousMap.dist_le dist_nonneg).2 (fun x => (ContinuousMap.dist_le dist_nonneg).1 le_rfl x.swap))
    exact (hk.continuous.tendsto (k a.val)).comp (tr_tendsto_aux (k a.val))

lemma tr_dual (b : Bool) (f : StrongDual ℂ B) : Tendsto (fun N => f.comp (tr b N)) atTop (𝓝 f) := by
  let D : B →L[ℂ] B := ContinuousLinearMap.id ℂ B - tr b 0
  let g : ℕ → StrongDual ℂ B := fun n => (f.comp (cut (slice b n) (slice_clopen b n))).comp D
  have hg : Summable g := Summable.of_norm_bounded (g := fun n => ‖f.comp (cut (slice b n) (slice_clopen b n))‖ * ‖D‖)
    ((summable_cuts f _ _ (slice_disjoint b)).mul_right _) (fun n => ContinuousLinearMap.opNorm_comp_le _ _)
  have heq (N : ℕ) : f.comp (tr b N) = f.comp (tr b 0) + ∑ n ∈ Finset.range N, g n := by
    apply ContinuousLinearMap.ext
    intro a
    change f (tr b N a) = _
    rw [tr_diff b N a]
    simp only [map_add, map_sum, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
      g, D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
  have hl : Tendsto (fun N => f.comp (tr b N)) atTop (𝓝 (f.comp (tr b 0) + ∑' n, g n)) :=
    (tendsto_const_nhds.add hg.hasSum.tendsto_sum_nat).congr fun n => (heq n).symm
  have hu : f.comp (tr b 0) + ∑' n, g n = f := by
    apply ContinuousLinearMap.ext
    intro a
    have H := ((ContinuousLinearMap.apply ℂ ℂ a).continuous.tendsto _).comp hl
    exact tendsto_nhds_unique H ((f.continuous.tendsto a).comp (tr_tendsto b a))
  simpa only [hu] using hl

lemma finite_factor {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type} [Fintype ι] (e : ι → StrongDual ℂ V) (f : StrongDual ℂ V)
    (hf : ∀ v : V, (∀ i, e i v = 0) → f v = 0) :
    ∃ c : ι → ℂ, f = ∑ i, c i • e i := by
  classical
  let E : V →ₗ[ℂ] (ι → ℂ) := LinearMap.pi fun i => (e i).toLinearMap
  have hker : LinearMap.ker E ≤ LinearMap.ker f.toLinearMap := by
    intro v hv
    exact hf v (fun i => congrFun (LinearMap.mem_ker.mp hv) i)
  let g₀ := (E.ker).liftQ f.toLinearMap hker
  let g : (LinearMap.range E) →ₗ[ℂ] ℂ := g₀.comp E.quotKerEquivRange.symm.toLinearMap
  obtain ⟨G,hG⟩ := g.exists_extend
  refine ⟨fun i => G (Pi.single i 1), ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have he := LinearMap.congr_fun hG (E.rangeRestrict v)
  change G (E v) = g (E.rangeRestrict v) at he
  have hgv : g (E.rangeRestrict v) = f v := by
    change g₀ (E.quotKerEquivRange.symm (E.quotKerEquivRange (E.ker.mkQ v))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hv : E v = ∑ i : ι, (e i v) • Pi.single i (1 : ℂ) := by
    funext i
    simp [E, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, apply_ite]
  rw [← hgv, ← he, hv, map_sum]
  simp only [map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

noncomputable def cf (u : X) (i j : Fin 2) : StrongDual ℂ B := (entry i j).comp (atPoint u)
@[simp] lemma cf_apply (u : X) (i j : Fin 2) (a : B) : cf u i j a = a.val u i j := rfl

abbrev nodes (N : ℕ) := Option (Fin N)
def node {N} (i : nodes N) : S := i.map Fin.val
lemma clip_range (N : ℕ) (s : S) : ∃ i : nodes N, clip N s = node i := by
  cases s with
  | none => exact ⟨none, rfl⟩
  | some n =>
    change ∃ i : nodes N, clip N (n : S) = node i
    by_cases h : n < N
    · exact ⟨some ⟨n,h⟩, (clip_fin N n).trans (if_pos h)⟩
    · exact ⟨none, (clip_fin N n).trans (if_neg h)⟩

lemma finite_agree (x y : Bidual B) (h : ∀ u i j, x (cf u i j) = y (cf u i j))
    (f : StrongDual ℂ B) (M N : ℕ) :
    x ((f.comp (tr false M)).comp (tr true N)) = y ((f.comp (tr false M)).comp (tr true N)) := by
  classical
  let e : nodes M × nodes N × Fin 2 × Fin 2 → StrongDual ℂ B := fun i => cf (node i.1, node i.2.1) i.2.2.1 i.2.2.2
  obtain ⟨c,hc⟩ := finite_factor e ((f.comp (tr false M)).comp (tr true N)) (by
    intro a ha
    have hz : tr false M (tr true N a) = 0 := by
      apply Subtype.ext
      apply ContinuousMap.ext
      rintro ⟨s,t⟩
      obtain ⟨m,hm⟩ := clip_range M s
      obtain ⟨n,hn⟩ := clip_range N t
      change (tr false M (tr true N a)).val (s,t) = (0 : Mat)
      simp only [tr_app, rex_false, rex_true, hm, hn]
      ext i j
      exact ha (m,n,i,j)
    change f (tr false M (tr true N a)) = 0
    rw [hz, map_zero])
  rw [hc, map_sum, map_sum]
  simp only [map_smul, e, h]

lemma eval_ext (x y : Bidual B) (h : ∀ u i j, x (cf u i j) = y (cf u i j)) : x = y := by
  apply ContinuousLinearMap.ext
  intro f
  have lim {g : StrongDual ℂ B} (b : Bool) (H : ∀ n, x (g.comp (tr b n)) = y (g.comp (tr b n))) : x g = y g :=
    tendsto_nhds_unique ((x.continuous.tendsto g).comp (tr_dual b g))
      (((y.continuous.tendsto g).comp (tr_dual b g)).congr fun n => (H n).symm)
  exact lim false (fun n => lim true (finite_agree x y h f n))

noncomputable abbrev emb : B →L[ℂ] Bidual B := NormedSpace.inclusionInDoubleDual ℂ B
noncomputable abbrev wk : Bidual B ≃ₗ[ℂ] WeakDual ℂ (StrongDual ℂ B) := StrongDual.toWeakDual
noncomputable def act (f : StrongDual ℂ B) : B →L[ℂ] StrongDual ℂ B :=
  ((ContinuousLinearMap.compL ℂ B (B →L[ℂ] B) (StrongDual ℂ B)).flip
    (ContinuousLinearMap.mul ℂ B)) ((ContinuousLinearMap.compL ℂ B B ℂ) f)
@[simp] lemma act_apply (f : StrongDual ℂ B) (a b : B) : act f a b = f (a * b) := rfl
lemma mul_apply (x y : Bidual B) (f : StrongDual ℂ B) : arensMul x y f = x (y.comp (act f)) := rfl
lemma star_apply (f : StrongDual ℂ B) (a : B) : dualStar f a = star (f (star a)) := rfl

lemma ds_add (f g : StrongDual ℂ B) : dualStar (f+g) = dualStar f + dualStar g := by
  apply ContinuousLinearMap.ext
  intro a
  simp [star_apply]
lemma ds_smul (z : ℂ) (f : StrongDual ℂ B) : dualStar (z • f) = star z • dualStar f := by
  apply ContinuousLinearMap.ext
  intro a
  simp [star_apply]
lemma ds_norm (g : StrongDual ℂ B) : ‖dualStar g‖ ≤ ‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  simpa [star_apply] using g.le_opNorm (star a)
noncomputable def bstar (x : Bidual B) : Bidual B :=
  LinearMap.mkContinuous
    {toFun := fun f => star (x (dualStar f))
     map_add' := fun f g => by rw [ds_add, map_add, star_add]
     map_smul' := fun z f => by simp [ds_smul]}
    ‖x‖ (by
      intro g
      change ‖star (x (dualStar g))‖ ≤ _
      rw [norm_star]
      exact (x.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ds_norm g) (norm_nonneg _)))

noncomputable def fiber (x : Bidual B) (u : X) : Mat := Matrix.of (fun i j => x (cf u i j))
@[simp] lemma fiber_app (x : Bidual B) (u : X) (i j : Fin 2) : fiber x u i j = x (cf u i j) := rfl
@[simp] lemma fiber_emb (a : B) (u : X) : fiber (emb a) u = a.val u := rfl
@[simp] lemma fiber_zero (u : X) : fiber (0 : Bidual B) u = 0 := rfl
lemma fiber_inj : Function.Injective fiber := fun x y h => eval_ext x y (fun u i j => congrArg (fun F : X → Mat => F u i j) h)
lemma fiber_diag (x : Bidual B) (s : S) : (fiber x (s,infS)).IsDiag := by
  intro i j hij
  have hh : cf (s,infS) i j = 0 := by
    apply ContinuousLinearMap.ext
    intro a
    exact a.property s hij
  rw [fiber_app, hh, map_zero]

lemma fiber_mul (x y : Bidual B) (u : X) : fiber (arensMul x y) u = fiber x u * fiber y u := by
  ext i j
  simp only [fiber_app, mul_apply, Matrix.mul_apply]
  have ha (a : B) : act (cf u i j) a = ∑ k : Fin 2, (a.val u i k) • cf u k j := by
    apply ContinuousLinearMap.ext
    intro b
    simp only [act_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    change (a.val u * b.val u) i j = ∑ k : Fin 2, a.val u i k * b.val u k j
    rw [Matrix.mul_apply]
  have hy : y.comp (act (cf u i j)) = ∑ k : Fin 2, y (cf u k j) • cf u i k := by
    apply ContinuousLinearMap.ext
    intro a
    simp only [ContinuousLinearMap.comp_apply, ha, map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  rw [hy, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

lemma star_cf (u : X) (i j : Fin 2) : dualStar (cf u i j) = cf u j i := by
  apply ContinuousLinearMap.ext
  intro a
  rw [star_apply]
  change star (star (a.val u j i)) = a.val u j i
  simp

lemma fiber_cond (x : Bidual B) : IsBidualProjection x ↔ ∀ u, IsStarProjection (fiber x u) := by
  constructor
  · intro h u
    constructor
    · change fiber x u * fiber x u = _
      rw [← fiber_mul, h.1]
    · ext i j
      change star (x (cf u j i)) = x (cf u i j)
      rw [← star_cf, ← h.2, star_cf, star_cf]
  · intro h
    constructor
    · apply fiber_inj; funext u
      rw [fiber_mul]
      exact (h u).1
    · intro f
      have hi : dualStar (dualStar f) = f := by
        apply ContinuousLinearMap.ext
        intro a
        simp [star_apply]
      have heq : bstar x = x := by
        apply eval_ext
        intro u i j
        change star (x (dualStar (cf u i j))) = _
        rw [star_cf]
        exact congrArg (fun d : Mat => d i j) (h u).2
      have hh := congrArg (fun y : Bidual B => y (dualStar f)) heq
      change star (x (dualStar (dualStar f))) = x (dualStar f) at hh
      rw [hi] at hh
      exact hh.symm

lemma cluster_fibers (a : ℕ → B) (C : ℝ) (hb : ∀ n, ‖a n‖ ≤ C) (v : X → Mat)
    (hv : ∀ u, ∀ᶠ n in (atTop : Filter ℕ), (a n).val u = v u) :
    ∃ x : Bidual B, fiber x = v ∧ MapClusterPt (wk x) atTop (fun n => wk (emb (a n))) := by
  let seq (n : ℕ) : WeakDual ℂ (StrongDual ℂ B) := wk (emb (a n))
  let K := ⇑WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : Bidual B) C
  have hK : IsCompact K := WeakDual.isCompact_closedBall (0 : Bidual B) C
  have hmem : K ∈ Filter.map seq atTop := by
    change ∀ᶠ n in (atTop : Filter ℕ), seq n ∈ K
    apply Eventually.of_forall
    intro n
    change emb (a n) ∈ Metric.closedBall (0 : Bidual B) C
    apply Metric.mem_closedBall.mpr
    calc
      dist (NormedSpace.inclusionInDoubleDual ℂ B (a n)) (0 : Bidual B) = ‖NormedSpace.inclusionInDoubleDual ℂ B (a n)‖ :=
        dist_zero_right (NormedSpace.inclusionInDoubleDual ℂ B (a n))
      _ ≤ C := (NormedSpace.double_dual_bound ℂ B (a n)).trans (hb n)
  obtain ⟨w,_,hcl⟩ := hK.exists_mapClusterPt (Filter.le_principal_iff.mpr hmem)
  refine ⟨wk.symm w, ?_, ?_⟩
  · funext u; ext i j
    let e : WeakDual ℂ (StrongDual ℂ B) → ℂ := fun w => w (cf u i j)
    have he : Continuous e := WeakDual.eval_continuous _
    have hf : ∀ᶠ n in atTop, e (seq n) ∈ ({v u i j} : Set ℂ) := (hv u).mono (fun n hn => by
      change (a n).val u i j = v u i j
      rw [hn])
    exact isClosed_singleton.mem_of_mapClusterPt (he.continuousAt.mapClusterPt hcl) hf
  · change MapClusterPt (wk (wk.symm w)) atTop seq
    rw [LinearEquiv.apply_symm_apply]
    exact hcl

lemma clip_eventually (s : S) : ∀ᶠ n in atTop, clip n s = s := by
  cases s with
  | none => exact Eventually.of_forall fun _ => rfl
  | some i =>
    exact eventually_atTop.mpr ⟨i+1, fun n hn => by
      change clip n (i : S) = (i : S)
      simp [show i < n by omega]⟩

lemma clip_cont {D : Type} [TopologicalSpace D] (g : S → D) (N : ℕ) : Continuous (fun s => g (clip N s)) := by
  apply (OnePoint.continuous_iff_from_nat _).2
  apply tendsto_const_nhds.congr'
  exact eventually_atTop.mpr ⟨N, fun i hi => by simp [Nat.not_lt.mpr hi]⟩

lemma clip_both_cont (v : X → Mat) (N : ℕ) : Continuous (fun u : X => v (clip N u.1, clip N u.2)) := by
  let g (x : S) : C(S,Mat) := ⟨fun y => v (x, clip N y), clip_cont (fun y => v (x,y)) N⟩
  exact (clip_cont g N |>.comp continuous_fst).eval continuous_snd

noncomputable instance : LE (Projection B) := projectionOrder B
abbrev corner (s : Projection B) (a : B) : Prop := arensMul s.val (arensMul (emb a) s.val) = emb a
noncomputable abbrev ff (s : Projection B) := fiber s.val

lemma field_proj (v : X → Mat) (h : ∀ u, IsStarProjection (v u)) (hd : ∀ s : S, (v (s,infS)).IsDiag) :
    ∃ p : Projection B, ff p = v := by
  let a (n : ℕ) : B := ⟨⟨fun u => v (clip n u.1, clip n u.2), clip_both_cont v n⟩, fun s => hd (clip n s)⟩
  obtain ⟨x,hx,_⟩ := cluster_fibers a 1 (by
    intro n
    change ‖(a n).val‖ ≤ 1
    apply (ContinuousMap.norm_le _ zero_le_one).2
    intro u
    exact (h (clip n u.1, clip n u.2)).norm_le) v (by
    intro u
    filter_upwards [clip_eventually u.1, clip_eventually u.2] with n h1 h2
    change v (clip n u.1, clip n u.2) = v u
    rw [h1,h2])
  exact ⟨⟨x, (fiber_cond x).2 (by rw [hx]; exact h)⟩, hx⟩

lemma proj_le {p q : Projection B} : p ≤ q ↔ ∀ u, ff q u * ff p u = ff p u := by
  change arensMul q.val p.val = p.val ↔ _
  constructor
  · intro h u
    change fiber q.val u * fiber p.val u = _
    rw [← fiber_mul, h]
  · intro h
    apply fiber_inj; funext u
    rw [fiber_mul]; exact h u

lemma corner_iff {p : Projection B} {a : B} : corner p a ↔ ∀ u, ff p u * (a.val u * ff p u) = a.val u := by
  constructor
  · intro h u
    have h' := congrArg (fun x => fiber x u) h
    simpa only [fiber_mul, fiber_emb] using h'
  · intro h
    apply fiber_inj; funext u
    simpa only [fiber_mul, fiber_emb] using h u

lemma cl_open (s : Projection B) (a : ℕ → B) (h : ∀ n, corner s (a n))
    (hc : MapClusterPt (wk s.val) atTop (fun n => wk (emb (a n)))) : IsOpenProjection s := by
  change wk s.val ∈ closure {w | ∃ a : B, corner s a ∧ w = wk (emb a)}
  exact isClosed_closure.mem_of_mapClusterPt hc (Eventually.of_forall fun n => subset_closure ⟨a n, h n, rfl⟩)

lemma embedded_open (s : Projection B) (a : B) (h : s.val = emb a) : IsOpenProjection s := by
  apply cl_open s (fun _ => a)
  · intro n
    change arensMul s.val (arensMul (emb a) s.val) = emb a
    rw [← h, s.property.1, s.property.1]
  · rw [h]
    exact tendsto_const_nhds.mapClusterPt

lemma eval_ne_corner (s : Projection B) (hs : IsOpenProjection s) (f : StrongDual ℂ B)
    (hf : s.val f ≠ 0) : ∃ a : B, corner s a ∧ f a ≠ 0 := by
  by_contra! hh
  apply hf
  change wk s.val ∈ closure {w | ∃ a : B, corner s a ∧ w = wk (emb a)} at hs
  exact closure_minimal (t := {w : WeakDual ℂ (StrongDual ℂ B) | w f = 0})
    (by rintro w ⟨a,ha,rfl⟩; exact hh a ha) (isClosed_eq (WeakDual.eval_continuous f) continuous_const) hs

lemma zero_of_corner (s : Projection B) (hs : IsOpenProjection s) (h : ∀ a, corner s a → a = 0) : s.val = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  by_contra! H
  obtain ⟨a,ha,hf⟩ := eval_ne_corner s hs f (by simpa using H)
  exact hf (by simp [h a ha])

noncomputable def Q : Mat := Matrix.diagonal ![1,0]
noncomputable def R : Mat := Matrix.diagonal ![0,1]
lemma QR : Q + R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, R, Matrix.one_apply, Matrix.diagonal_apply]
lemma Qproj : IsStarProjection Q := by
  constructor
  · change Q * Q = Q
    rw [Q, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
lemma Rproj : IsStarProjection R := by
  constructor
  · change R * R = R
    rw [R, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R]

noncomputable def tilt (t : ℝ) : Mat :=
  ((↑(1 + t^2 : ℝ) : ℂ)⁻¹) • !![(t : ℂ)^2, (t : ℂ); (t : ℂ), 1]
lemma tilt_zero : tilt 0 = R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tilt, R]
lemma tilt_proj (t : ℝ) : IsStarProjection (tilt t) := by
  have hz : (↑(1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 1 + t^2 ≠ 0 by positivity)
  constructor
  · change tilt t * tilt t = tilt t
    rw [tilt, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [smul_eq_mul] <;> push_cast at * <;> field_simp <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [tilt, smul_eq_mul]
lemma continuous_tilt : Continuous tilt := by
  have hp : Continuous (fun t : ℝ => (↑(1 + t ^ 2 : ℝ) : ℂ)) := by fun_prop
  apply Continuous.smul (hp.inv₀ fun t => by exact_mod_cast (show 1 + t^2 ≠ 0 by positivity))
  let e : Mat ≃L[ℂ] (Fin 2 → Fin 2 → ℂ) := (LinearEquiv.refl ℂ Mat).toContinuousLinearEquiv
  apply e.symm.continuous.comp (continuous_pi fun i => continuous_pi fun j => ?_)
  fin_cases i <;> fin_cases j
  · change Continuous (fun a : ℝ => (a : ℂ)^2); fun_prop
  · change Continuous (fun a : ℝ => (a : ℂ)); fun_prop
  · change Continuous (fun a : ℝ => (a : ℂ)); fun_prop
  · change Continuous (fun _ : ℝ => (1 : ℂ)); fun_prop
lemma disj_tilt {t : ℝ} (ht : t ≠ 0) {z : Mat} (hr : R * z = z) (hp : tilt t * z = z) : z = 0 := by
  have h0 (j : Fin 2) : z 0 j = 0 := by
    have h := congrArg (fun a : Mat => a 0 j) hr
    simpa [R, Matrix.diagonal_mul] using h.symm
  have h1 (j : Fin 2) : z 1 j = 0 := by
    have h := congrArg (fun a : Mat => a 0 j) hp
    have hn : (1 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (show 1 + t^2 ≠ 0 by positivity)
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    simpa [Matrix.mul_apply, Fin.sum_univ_two, tilt, h0, hn, htc, smul_eq_mul] using h
  ext i j; fin_cases i <;> simp [h0, h1]
lemma diag_Q {d : Mat} (hd : d.IsDiag) (h : d 1 1 = 0) : Q * d = d := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Q, Matrix.diagonal_mul, h, hd (show (1 : Fin 2) ≠ 0 by decide)]
lemma diag_R {d : Mat} (hd : d.IsDiag) (h : d 1 1 = 1) : d * R = R := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [R, Matrix.mul_diagonal, h, hd (show (0 : Fin 2) ≠ 1 by decide)]
noncomputable def rot : C(S, Mat) :=
  OnePoint.continuousMapMkNat (fun n => tilt ((↑(n+1) : ℝ)⁻¹)) R (by
    rw [← tilt_zero]
    have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    exact (continuous_tilt.tendsto 0).comp ((tendsto_add_atTop_iff_nat 1).2 h))
@[simp] lemma rot_inf : rot infS = R := rfl
@[simp] lemma rot_fin (n : ℕ) : rot (n : S) = tilt ((↑(n+1) : ℝ)⁻¹) := rfl
lemma rot_proj (s : S) : IsStarProjection (rot s) := by
  cases s with
  | none => exact Rproj
  | some n => exact tilt_proj _

noncomputable def pv (u : X) : Mat := by classical exact if u.1 = infS then 0 else rot u.2
noncomputable def qv (u : X) : Mat := by classical exact if u.1 = infS then Q else 1
noncomputable def mv (u : X) : Mat := by classical exact if u.1 ≠ infS ∧ u.2 = infS then R else 0
noncomputable def constant (d : Mat) (hd : d.IsDiag) : B := ⟨ContinuousMap.const X d, fun _ => hd⟩
lemma finiteRows (n : ℕ) : IsClopen (⋃ i : Fin n, slice false (i : ℕ)) :=
  ⟨isClosed_iUnion_of_finite (fun _ => (slice_clopen _ _).1), isOpen_iUnion (fun _ => (slice_clopen _ _).2)⟩

set_option maxHeartbeats 1000000 in
lemma open_field (v : X → Mat) (a : ℕ → B) (hproj : ∀ u, IsStarProjection (v u))
    (hna : ∀ n u, IsStarProjection ((a n).val u))
    (hconv : ∀ u, ∀ᶠ n in atTop, (a n).val u = v u)
    (hcorner : ∀ n u, v u * ((a n).val u * v u) = (a n).val u) :
    ∃ p : Projection B, ff p = v ∧ IsOpenProjection p := by
  obtain ⟨x,hx,hc⟩ := cluster_fibers a 1 (fun n =>
    (ContinuousMap.norm_le _ zero_le_one).2 (fun u => (hna n u).norm_le)) v hconv
  let p : Projection B := ⟨x,(fiber_cond x).2 (by rw [hx]; exact hproj)⟩
  refine ⟨p,hx,cl_open p a (fun n => corner_iff.mpr ?_) hc⟩
  change ∀ u, fiber x u * ((a n).val u * fiber x u) = (a n).val u
  rw [hx]
  exact hcorner n

lemma rows_eventual (u : X) (h : u.1 ≠ infS) : ∀ᶠ n in atTop, u ∈ ⋃ i : Fin n, slice false (i : ℕ) := by
  obtain ⟨k,hk⟩ := OnePoint.ne_infty_iff_exists.mp h
  exact eventually_atTop.mpr ⟨k+1, fun n hn => Set.mem_iUnion.mpr ⟨⟨k,by omega⟩, hk.symm⟩⟩
lemma rows_not (u : X) (h : u.1 = infS) (n : ℕ) : u ∉ ⋃ i : Fin n, slice false (i : ℕ) := by
  intro hm
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hm
  exact (OnePoint.coe_ne_infty (i : ℕ)) (hi.symm.trans h)

set_option maxHeartbeats 1500000 in
lemma ex_p : ∃ p : Projection B, ff p = pv ∧ IsOpenProjection p := by
  let v : B := ⟨⟨fun u => rot u.2, rot.continuous.comp continuous_snd⟩, fun _ => Matrix.isDiag_diagonal _⟩
  let a (n : ℕ) := cut _ (finiteRows n) v
  refine open_field pv a (fun u => ?_) (fun n u => ?_) (fun u => ?_) (fun n u => ?_)
  · by_cases h : u.1 = infS <;> simp [pv, h, rot_proj]
  · by_cases h : u ∈ ⋃ i : Fin n, slice false (i : ℕ)
    · simpa [a, Set.indicator_of_mem h, v] using rot_proj u.2
    · simp [a, Set.indicator_of_notMem h]
  · by_cases h : u.1 = infS
    · exact Eventually.of_forall fun n => by simp [a, pv, h, Set.indicator_of_notMem (rows_not u h n)]
    · filter_upwards [rows_eventual u h] with n hn
      simp [a, pv, h, Set.indicator_of_mem hn, v]
  · by_cases h : u ∈ ⋃ i : Fin n, slice false (i : ℕ)
    · have h' : u.1 ≠ infS := fun hh => rows_not u hh n h
      have he : rot u.2 * rot u.2 = rot u.2 := (rot_proj u.2).1
      simp [a, pv, h', Set.indicator_of_mem h, v, he]
    · simp [a, Set.indicator_of_notMem h]

set_option maxHeartbeats 1500000 in
lemma ex_q : ∃ q : Projection B, ff q = qv ∧ IsOpenProjection q := by
  classical
  let a (n : ℕ) : B := constant Q (Matrix.isDiag_diagonal _) + cut _ (finiteRows n) (constant R (Matrix.isDiag_diagonal _))
  have a1 (n : ℕ) (u : X) : (a n).val u = if u ∈ ⋃ i : Fin n, slice false (i : ℕ) then 1 else Q := by
    change Q + (cut _ (finiteRows n) (constant R _)).val u = _
    rw [cut_app]
    split_ifs with h
    · rw [Set.indicator_of_mem h]; exact QR
    · rw [Set.indicator_of_notMem h, add_zero]
  refine open_field qv a (fun u => ?_) (fun n u => ?_) (fun u => ?_) (fun n u => ?_)
  · by_cases h : u.1 = infS <;> simp [qv,h,Qproj]
  · rw [a1]; split_ifs <;> simp [Qproj]
  · by_cases h : u.1 = infS
    · exact Eventually.of_forall fun n => by simp [a1, qv, h, rows_not u h n]
    · filter_upwards [rows_eventual u h] with n hn
      simp [a1, qv, h, hn]
  · by_cases h : u.1 = infS
    · have he : Q * Q = Q := Qproj.1
      simp [a1, qv, h, rows_not u h n, he]
    · simp [qv,h]

lemma eval_limit (a : B) (s : S) : Tendsto (fun n : ℕ => a.val (s,(n : S))) atTop (𝓝 (a.val (s,infS))) :=
  (OnePoint.continuous_iff_from_nat _).mp (a.val.continuous.comp (continuous_const.prodMk continuous_id))

set_option maxHeartbeats 4000000 in
lemma counterexample : ∃ p q : Projection B, IsOpenProjection p ∧ IsOpenProjection q ∧ ConditionFour p q ∧ ¬ ConditionThree p q := by
  classical
  obtain ⟨p,hp,hop⟩ := ex_p
  obtain ⟨q,hq,hoq⟩ := ex_q
  obtain ⟨r,hr⟩ := field_proj (fun _ => R) (fun _ => Rproj) (fun _ => Matrix.isDiag_diagonal _)
  obtain ⟨m,hm⟩ := field_proj mv (by intro u; unfold mv; split_ifs <;> simp [Rproj])
    (by intro u; unfold mv; split_ifs <;> simp [R])
  obtain ⟨o,ho⟩ := field_proj (fun _ => 1) (by simp) (by simp)
  obtain ⟨z,hz⟩ := field_proj (fun _ => 0) (by simp) (by simp)
  have hz0 : z.val = 0 := fiber_inj (by funext u; rw [fiber_zero]; exact congrFun hz u)
  have hoR : IsOpenProjection r := embedded_open r (constant R (Matrix.isDiag_diagonal _))
    (fiber_inj (by funext u; rw [fiber_emb]; exact congrFun hr u))
  have hoZ : IsOpenProjection z := embedded_open z 0 (by rw [hz0,map_zero])
  have hpq : p ≤ q := proj_le.mpr (fun u => by rw [hq,hp]; by_cases h : u.1 = infS <;> simp [pv,qv,h])
  have htop (s : Projection B) : s ≤ o := proj_le.mpr (by intro u; simp [ho])
  have hj : JoinIsOne r q := by
    refine ⟨o, ⟨?_, ?_⟩, Set.mem_univ _, fun s _ => htop s⟩
    · intro s hs; exact htop s
    · intro s hs
      apply proj_le.mpr
      intro u
      rw [ho]
      have hsr := proj_le.mp (hs (Set.mem_insert r {q})) u
      have hsq := proj_le.mp (hs (Set.mem_insert_of_mem r (Set.mem_singleton q))) u
      rw [hr] at hsr
      rw [hq] at hsq
      by_cases h : u.1 = infS
      · simp [qv,h] at hsq
        change ff s u * 1 = 1
        calc
          ff s u * 1 = ff s u * (Q+R) := by rw [QR]
          _ = 1 := by rw [mul_add, hsq, hsr, QR]
      · simpa [qv,h] using hsq
  have hglb : IsGLB ({r,p} : Set (Projection B)) m := by
    have hmr : m ≤ r := proj_le.mpr (by
      intro u; rw [hr,hm]; unfold mv; split_ifs <;> simp [show R * R = R from Rproj.1])
    have hmp : m ≤ p := proj_le.mpr (by
      intro u; rw [hp,hm]; unfold mv; split_ifs with h
      · simp [pv, h.1, h.2, show R * R = R from Rproj.1]
      · simp)
    refine ⟨?_, ?_⟩
    · intro s hs
      rcases Set.mem_insert_iff.mp hs with h|h
      · simpa [h] using hmr
      · simpa [Set.mem_singleton_iff.mp h] using hmp
    · intro s hs
      apply proj_le.mpr
      rintro ⟨x,y⟩
      have hsr := proj_le.mp (hs (Set.mem_insert r {p})) (x,y)
      have hsp := proj_le.mp (hs (Set.mem_insert_of_mem r (Set.mem_singleton p))) (x,y)
      rw [hr] at hsr
      rw [hp] at hsp
      rw [hm]
      by_cases hx : x = infS
      · have hzero : ff s (x,y) = 0 := by simpa [pv,hx] using hsp.symm
        rw [hzero, mul_zero]
      · by_cases hy : y = infS
        · subst y; simpa [mv, hx] using hsr
        · obtain ⟨n,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hy
          have hz' := disj_tilt (t := (↑(n+1) : ℝ)⁻¹) (by positivity) hsr (by simpa [pv,hx] using hsp)
          rw [hz',mul_zero]
  refine ⟨p,q,hop,hoq,⟨hpq,r,hoR,⟨m,z,hglb,?_,hz0⟩,hj⟩,?_⟩
  · refine ⟨⟨hoZ,proj_le.mpr (by simp [hz])⟩, ?_⟩
    intro s hs
    have hs0 : s.val = 0 := zero_of_corner s hs.1 (by
      intro a ha
      apply Subtype.ext; apply ContinuousMap.ext
      rintro ⟨x,y⟩
      change a.val (x,y) = 0
      have hfin (n : ℕ) : a.val (x,(n:S)) = 0 := by
        have hms := proj_le.mp hs.2 (x,(n:S))
        have hsz : ff s (x,(n:S)) = 0 := by simpa [hm,mv] using hms.symm
        simpa [hsz] using (corner_iff.mp ha (x,(n:S))).symm
      cases y with
      | none => exact tendsto_nhds_unique (eval_limit a x) (tendsto_const_nhds.congr fun n => (hfin n).symm)
      | some n => exact hfin n)
    exact proj_le.mpr (by intro u; change ff z u * fiber s.val u = fiber s.val u; rw [hs0,fiber_zero,mul_zero])
  · rintro ⟨_,s,hos,⟨b,hb,hb0⟩,hsj⟩
    let u0 : X := (infS,infS)
    have hn0 : ff s u0 1 1 ≠ 0 := by
      intro hn
      let v : X → Mat := fun u => if u = u0 then Q else 1
      obtain ⟨w,hw⟩ := field_proj v (by intro u; unfold v; split_ifs <;> simp [Qproj])
        (by intro u; unfold v; split_ifs <;> simp [Q])
      have hsw : s ≤ w := proj_le.mpr (by
        intro u; rw [hw]; by_cases h : u = u0
        · subst u; simpa [v] using diag_Q (fiber_diag s.val infS) hn
        · simp [v,h])
      have hqw : q ≤ w := proj_le.mpr (by
        intro u; rw [hw,hq]; by_cases h : u = u0
        · subst u; simpa [v,qv,u0] using (show Q * Q = Q from Qproj.1)
        · simp [v,h])
      obtain ⟨t,ht,htop'⟩ := hsj
      have htw := ht.2 (show w ∈ upperBounds ({s,q} : Set (Projection B)) from by
        intro j hj'
        rcases Set.mem_insert_iff.mp hj' with h|h
        · simpa [h] using hsw
        · simpa [Set.mem_singleton_iff.mp h] using hqw)
      have hto : ff t u0 = 1 := by simpa [ho] using proj_le.mp (htop'.2 (Set.mem_univ o)) u0
      have hh := proj_le.mp htw u0
      rw [hw,hto, mul_one] at hh
      have hc := congrArg (fun M : Mat => M 1 1) hh
      norm_num [v,Q,Matrix.one_apply] at hc
    obtain ⟨a,ha,hane⟩ := eval_ne_corner s hos (cf u0 1 1) hn0
    have hu : Continuous (fun x : S => a.val (x,infS) 1 1) :=
      (entry (1 : Fin 2) 1).continuous.comp (a.val.continuous.comp (continuous_id.prodMk continuous_const))
    have ht := (OnePoint.continuous_iff_from_nat _).mp hu
    have hev : ∀ᶠ (n : ℕ) in atTop, a.val ((n : S),infS) 1 1 ≠ 0 :=
      ht (isOpen_ne.mem_nhds (show a.val u0 1 1 ≠ 0 from hane))
    obtain ⟨n,hn⟩ := hev.exists
    let u : X := ((n : S),infS)
    let d := ff s u
    have hd : d.IsDiag := fiber_diag s.val _
    have hd10 := hd (show (1 : Fin 2) ≠ 0 by decide)
    have hdne : d 1 1 ≠ 0 := by
      intro h
      have he := congrArg (fun M : Mat => M 1 1) (corner_iff.mp ha u)
      change (d * (a.val u * d)) 1 1 = a.val u 1 1 at he
      simp [Matrix.mul_apply, Fin.sum_univ_two, hd10, h] at he
      exact hn he.symm
    have hidem : d * d = d := ((fiber_cond _).mp s.property u).1
    have hidem11 : d 1 1 * d 1 1 = d 1 1 := by
      have he := congrArg (fun M : Mat => M 1 1) hidem
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hd10] using he
    have hd11 : d 1 1 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (show d 1 1 * (d 1 1 - 1) = 0 by rw [mul_sub, hidem11, mul_one, sub_self])).resolve_left hdne)
    let v : X → Mat := fun x => if x = u then R else 0
    obtain ⟨w,hw⟩ := field_proj v (by intro x; unfold v; split_ifs <;> simp [Rproj])
      (by intro x; unfold v; split_ifs <;> simp [R])
    have hws : w ≤ s := proj_le.mpr (by
      intro x; rw [hw]; by_cases h : x = u
      · subst x; simpa [v] using diag_R hd hd11
      · simp [v,h])
    have hwp : w ≤ p := proj_le.mpr (by
      intro x; rw [hw,hp]; by_cases h : x = u
      · subst x; simpa [v,pv,u,OnePoint.coe_ne_infty] using (show R * R = R from Rproj.1)
      · simp [v,h])
    have hwb := hb.2 (show w ∈ lowerBounds ({s,p} : Set (Projection B)) from by
      intro j hj'
      rcases Set.mem_insert_iff.mp hj' with h|h
      · simpa [h] using hws
      · simpa [Set.mem_singleton_iff.mp h] using hwp)
    have he := proj_le.mp hwb u
    rw [hw] at he
    change fiber b.val u * v u = v u at he
    rw [hb0, fiber_zero, zero_mul] at he
    have hc := congrArg (fun M : Mat => M 1 1) he
    norm_num [v,R] at hc

end OMA.Aux221671

theorem OMA.solution : type_of% @OMA.S_mo_221671.main := by
  exact ⟨OMA.Aux221671.B, inferInstance, OMA.Aux221671.counterexample⟩
