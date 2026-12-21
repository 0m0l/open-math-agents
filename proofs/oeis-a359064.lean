/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit 94692c1d2770cc618510984328b871ad3898a4a7).
Proof from @xor2k (PR #168232, commit ea1a2445c1b4719accd5f15ca0df976d156b8391).
Source: https://github.com/xor2k/open-math-agents/blob/ea1a2445c1b4719accd5f15ca0df976d156b8391/proofs/oeis-a359064.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a359064

open Filter Topology Matrix BigOperators
open scoped Classical

/-!
A qualifying tree has a diametral path with only stars attached to it. An ordered description
of these stars gives a geometric bound. For a lower bound on all trees, a rooted spine can
carry branches of five shapes, and a terminal path makes the spine recoverable from the root.
-/

namespace OMA.A359064

open S_oeis_a359064

private theorem count_squeeze {x y : ℕ → ℕ} {p q c C : ℝ}
    (hp : 0 < p) (hpq : p < q) (hc : 0 < c)
    (hu : ∀ᶠ n in atTop, (x n : ℝ) * q ^ n ≤ C)
    (hl : ∀ᶠ n in atTop, c ≤ (y n : ℝ) * p ^ n * (n : ℝ)) :
    Tendsto (fun n : ℕ => (x n : ℝ) / (y n : ℝ)) atTop (𝓝 0) := by
  have hq : 0 < q := hp.trans hpq
  have ht : Tendsto (fun n : ℕ => C / c * ((n : ℝ) * (p / q) ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 1 (div_nonneg hp.le hq.le)
      ((div_lt_one hq).2 hpq)).const_mul (C / c)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ ht
  filter_upwards [hu, hl] with n hun hln
  have hy : 0 < (y n : ℝ) := by
    by_contra! hn
    have : (y n : ℝ) * p ^ n * (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)) (by positivity)
    linarith
  apply (div_le_iff₀ hy).2
  have hqn : 0 < q ^ n := by positivity
  apply (le_of_mul_le_mul_right · hqn)
  rw [div_pow]
  have hprod : (C / c * ((n : ℝ) * (p ^ n / q ^ n)) * (y n : ℝ)) * q ^ n =
      (C / c) * ((y n : ℝ) * p ^ n * (n : ℝ)) := by
    field_simp
  rw [hprod]
  have hC : 0 ≤ C := (by positivity : 0 ≤ (x n : ℝ) * q ^ n).trans hun
  calc
    (x n : ℝ) * q ^ n ≤ C := hun
    _ = C / c * c := by field_simp
    _ ≤ C / c * ((y n : ℝ) * p ^ n * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hln (div_nonneg hC hc.le)

private noncomputable def smallCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((G.lapMatrix ℝ).charpoly.roots.filter (fun x => 0 ≤ x ∧ x < 1)).card

private noncomputable def lapForm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) : ℝ :=
  Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x - ∑ v, (x v)^2

/-- A strictly negative subspace of the shifted Laplacian has dimension at most the small spectrum. -/
private theorem dim_le_smallCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (f : (Fin k → ℝ) →ₗ[ℝ] (V → ℝ))
    (hf : ∀ t ≠ 0, lapForm G (f t) < 0) :
    k ≤ smallCount G := by
  let A := G.lapMatrix ℝ
  have hA := G.posSemidef_lapMatrix ℝ
  let hH : A.IsHermitian := hA.isHermitian
  let b := hH.eigenvectorBasis
  let eigs := hH.eigenvalues
  let s := Finset.univ.filter (fun i => eigs i < 1)
  let e := WithLp.linearEquiv 2 ℝ (V → ℝ)
  let P := (LinearMap.funLeft ℝ ℝ (fun i : s => (i : V))).comp
    (e.toLinearMap.comp (b.repr.toLinearEquiv.toLinearMap.comp (e.symm.toLinearMap.comp f)))
  have hcount : smallCount G = s.card := by
    unfold smallCount s eigs
    rw [hH.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map,
      ← Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro i _
    simp [RCLike.ofReal_real_eq_id, show 0 ≤ hH.eigenvalues i from hA.eigenvalues_nonneg i]
  have hzero : ∀ t, P t = 0 → t = 0 := by
    intro t ht
    by_contra hne
    let v : EuclideanSpace ℝ V := e.symm (f t)
    have hcoord : ∀ i, eigs i < 1 → (inner ℝ (b i) (v)) = 0 := by
      intro i hi
      let j : s := ⟨i, by simp [s, hi]⟩
      have hz := congrFun ht j
      rw [← b.repr_apply_apply]
      exact hz
    have hdiag (i : V) : (Matrix.toLpLin 2 2 A) (b i) = eigs i • b i := by
      simpa [Matrix.toLpLin_apply] using
        congrArg (WithLp.toLp 2) (hH.mulVec_eigenvectorBasis i)
    have href : (Matrix.toLpLin 2 2 A) v - v = ∑ i, (inner ℝ (b i) (v)) • ((eigs i - 1) • b i) := by
      conv_lhs =>
        rw [← b.sum_repr' v, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hdiag, ← smul_sub, sub_smul, one_smul]
    have hQ : lapForm G (f t) = (inner ℝ (v) ((Matrix.toLpLin 2 2 A) v - v)) := by
      simp only [lapForm, inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, Matrix.toLinearMap₂'_apply', Matrix.toLpLin_apply]
      change _ = (A *ᵥ f t) ⬝ᵥ f t - f t ⬝ᵥ f t
      rw [dotProduct_comm (A *ᵥ f t)]
      simp only [A, dotProduct, pow_two]
    have hnonneg : 0 ≤ (inner ℝ (v) ((Matrix.toLpLin 2 2 A) v - v)) := by
      rw [href, inner_sum]
      apply Finset.sum_nonneg
      intro i _
      rw [inner_smul_right, inner_smul_right]
      have heq : inner ℝ v (b i) = inner ℝ (b i) v := real_inner_comm _ _
      rw [heq]
      change 0 ≤ inner ℝ (b i) v * ((eigs i - 1) * inner ℝ (b i) v)
      by_cases hi : eigs i < 1
      · simp [hcoord i hi]
      · have hh : 0 ≤ eigs i - 1 := sub_nonneg.mpr (le_of_not_gt hi)
        simpa [mul_left_comm, pow_two] using mul_nonneg hh (sq_nonneg (inner ℝ (b i) v))
    exact (not_lt_of_ge (hQ ▸ hnonneg)) (hf t hne)
  have hinj : Function.Injective P := by
    intro t u htu
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, htu, sub_self]
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card, hcount, Fintype.card_coe] using h

private structure Rooting {V : Type*} (G : SimpleGraph V) (r : V) where
  parent : V → V
  depth : V → ℕ
  parent_root : parent r = r
  depth_root : depth r = 0
  depth_parent : ∀ v ≠ r, depth v = depth (parent v) + 1
  adj_iff : ∀ u v, G.Adj u v ↔ (u ≠ r ∧ parent u = v) ∨ (v ≠ r ∧ parent v = u)

private theorem tree_path_dist {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} {w : G.Walk u v} (hw : w.IsPath) : w.length = G.dist u v := by
  obtain ⟨p, hp, hlen⟩ := hG.connected.exists_path_of_dist u v
  obtain rfl : w = p := congrArg Subtype.val
    ((hG.isAcyclic.subsingleton_path u v).elim (⟨w, hw⟩ : G.Path u v) ⟨p, hp⟩)
  exact hlen

private noncomputable def rootTree {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) : Rooting G r := by
  choose w hw hwd using hG.connected.exists_path_of_dist r
  let p := fun v => (w v).penultimate
  have hp {v : V} (hv : v ≠ r) : G.Adj (p v) v := by
    have hn : ¬ (w v).Nil := fun h => hv h.eq.symm
    exact (w v).adj_penultimate hn
  have hd {v : V} (hv : v ≠ r) : G.dist r v = G.dist r (p v) + 1 := by
    have hpos := hG.connected.pos_dist_of_ne hv.symm
    have ht := tree_path_dist hG ((hw v).take ((w v).length - 1))
    rw [SimpleGraph.Walk.take_length, min_eq_left (by omega)] at ht
    change (w v).length - 1 = G.dist r (p v) at ht
    have hvlen := hwd v
    omega
  have hp_unique {u v : V} (ha : G.Adj u v) (hdist : G.dist r u = G.dist r v + 1) :
      p u = v := by
    have hlen : ((w v).concat ha.symm).length = G.dist r u := by
      rw [SimpleGraph.Walk.length_concat, hwd, hdist]
    have hpath := ((w v).concat ha.symm).isPath_of_length_eq_dist hlen
    have heq : (w v).concat ha.symm = w u := congrArg Subtype.val
      ((hG.isAcyclic.subsingleton_path r u).elim
        (⟨_, hpath⟩ : G.Path r u) ⟨_, hw u⟩)
    rw [← SimpleGraph.Walk.penultimate_concat (w v) ha.symm, heq]
  refine ⟨p, G.dist r, ?_, by simp, fun v hv => hd hv, ?_⟩
  · have he : w r = SimpleGraph.Walk.nil := congrArg Subtype.val
      ((hG.isAcyclic.subsingleton_path r r).elim (⟨_, hw r⟩ : G.Path r r) ⟨_, by simp⟩)
    simp [p, he]
  · intro u v
    constructor
    · intro ha
      rcases hG.dist_eq_dist_add_one_of_adj r ha with hh | hh
      · exact Or.inl ⟨by rintro rfl; simp at hh, hp_unique ha hh⟩
      · exact Or.inr ⟨by rintro rfl; simp at hh, hp_unique ha.symm hh⟩
    · rintro (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
      · exact (hp hu).symm
      · exact hp hv

private theorem Rooting.depth_zero {V : Type*} {G : SimpleGraph V} {r : V}
    (R : Rooting G r) (v : V) : R.depth v = 0 ↔ v = r := by
  by_cases h : v = r
  · simp [h, R.depth_root]
  · simp [h, R.depth_parent v h]

private theorem Rooting.parent_step {V : Type*} {G : SimpleGraph V} {r : V}
    (R : Rooting G r) {v : V} (h : v ≠ r) : G.Adj v (R.parent v) :=
  (R.adj_iff _ _).2 (Or.inl ⟨h, rfl⟩)

private noncomputable def Rooting.edgeEquiv {V : Type*} {G : SimpleGraph V} {r : V}
    (R : Rooting G r) : {v : V // v ≠ r} ≃ G.edgeSet := by
  refine Equiv.ofBijective (fun v => ⟨s((v : V), R.parent v), R.parent_step v.property⟩) ⟨?_, ?_⟩
  · intro u v huv
    have he : s((u : V), R.parent u) = s((v : V), R.parent v) := congrArg Subtype.val huv
    rcases Sym2.eq_iff.mp he with h | h
    · exact Subtype.ext h.1
    · have hu := R.depth_parent u u.property
      have hv := R.depth_parent v v.property
      have h₁ := congrArg R.depth h.1
      have h₂ := congrArg R.depth h.2
      omega
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      rcases (R.adj_iff u v).1 he with ⟨hu,hp⟩ | ⟨hv,hp⟩
      · exact ⟨⟨u, hu⟩, Subtype.ext (by change s(u, R.parent u) = s(u,v); rw [hp])⟩
      · exact ⟨⟨v, hv⟩, Subtype.ext (by change s(v, R.parent v) = s(u,v); rw [hp, Sym2.eq_swap])⟩

private theorem Rooting.isTree {V : Type*} [Finite V] {G : SimpleGraph V} {r : V}
    (R : Rooting G r) : G.IsTree := by
  have hreach (v : V) : G.Reachable v r := by
    induction h : R.depth v using Nat.strong_induction_on generalizing v with
    | h d ih =>
      by_cases hv : v = r
      · subst v; rfl
      · exact (R.parent_step hv).reachable.trans (ih _ (by have := R.depth_parent v hv; omega) _ rfl)
  apply SimpleGraph.isTree_iff_connected_and_card.2
  refine ⟨@SimpleGraph.Connected.mk _ _ (fun u v => (hreach u).trans (hreach v).symm) ⟨r⟩, ?_⟩
  rw [← Nat.card_congr R.edgeEquiv]
  change Nat.card ↥({r}ᶜ : Set V) + 1 = Nat.card V
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  have h := Set.ncard_add_ncard_compl ({r} : Set V)
  simpa [add_comm] using h

private theorem Rooting.lapForm_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : V}
    (R : Rooting G r) (x : V → ℝ) :
    lapForm G x = ∑ v, ((x v - x (R.parent v)) ^ 2 - x v ^ 2) := by
  have hsquare (u v : V) : (x u - x v)^2 = (x v - x u)^2 := by ring
  let E : V → V → ℝ := fun u v =>
    if u ≠ r ∧ R.parent u = v then (x u - x v)^2 else 0
  have hterm (u v : V) : (if G.Adj u v then (x u - x v)^2 else 0) = E u v + E v u := by
    simp only [R.adj_iff]
    unfold E
    by_cases hu : u ≠ r ∧ R.parent u = v <;> by_cases hv : v ≠ r ∧ R.parent v = u
    · have hdu := R.depth_parent u hu.1
      have hdv := R.depth_parent v hv.1
      rw [hu.2] at hdu
      rw [hv.2] at hdv
      omega
    · simp [hu, hv]
    · simp [hu, hv, hsquare u v]
    · simp [hu, hv]
  have hsum (u : V) : ∑ v, E u v = (x u - x (R.parent u))^2 := by
    by_cases hu : u = r
    · subst u
      simp [E, R.parent_root]
    · simp [E, hu]
  unfold lapForm
  simp_rw [G.lapMatrix_toLinearMap₂' ℝ, hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => E v u)]
  simp_rw [hsum, Finset.sum_sub_distrib]
  ring

private theorem Rooting.parent_iter_depth {V : Type*} {G : SimpleGraph V} {r : V}
    (R : Rooting G r) (v : V) (k : ℕ) :
    R.depth (R.parent^[k] v) = R.depth v - k := by
  have hs (u : V) : R.depth (R.parent u) = R.depth u - 1 := by
    by_cases h : u = r
    · simp [h, R.parent_root, R.depth_root]
    · rw [R.depth_parent u h, Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', hs, ih]
    omega

private noncomputable def Rooting.project {V : Type*} {G : SimpleGraph V} {r : V}
    (R : Rooting G r) (S : Set V) (hr : r ∈ S) (v : V) : S :=
  let h : ∃ k, R.parent^[k] v ∈ S :=
    ⟨R.depth v, by
      rw [(R.depth_zero _).1 (show R.depth (R.parent^[R.depth v] v) = 0 by
        simp [R.parent_iter_depth])]
      exact hr⟩
  ⟨R.parent^[Nat.find h] v, Nat.find_spec h⟩

private theorem Rooting.project_inside {V : Type*} {G : SimpleGraph V} {r : V}
    (R : Rooting G r) (S : Set V) (hr : r ∈ S) {v : V} (hv : v ∈ S) :
    R.project S hr v = ⟨v, hv⟩ := by
  apply Subtype.ext
  unfold Rooting.project
  dsimp only
  have hh : Nat.find (show ∃ k, R.parent^[k] v ∈ S from ⟨0, hv⟩) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' _ (show R.parent^[0] v ∈ S from hv))
  rw [hh]
  rfl

private theorem Rooting.project_outside {V : Type*} {G : SimpleGraph V} {r : V}
    (R : Rooting G r) (S : Set V) (hr : r ∈ S) {v : V} (hv : v ∉ S) :
    R.project S hr v = R.project S hr (R.parent v) := by
  apply Subtype.ext
  unfold Rooting.project
  dsimp only
  let h : ∃ k, R.parent^[k] v ∈ S :=
    ⟨R.depth v, by
      rw [(R.depth_zero _).1 (show R.depth (R.parent^[R.depth v] v) = 0 by
        simp [R.parent_iter_depth])]
      exact hr⟩
  let h' : ∃ k, R.parent^[k] (R.parent v) ∈ S :=
    ⟨R.depth (R.parent v), by
      rw [(R.depth_zero _).1 (show R.depth (R.parent^[R.depth (R.parent v)] (R.parent v)) = 0 by
        simp [R.parent_iter_depth])]
      exact hr⟩
  change R.parent^[Nat.find h] v = R.parent^[Nat.find h'] (R.parent v)
  have hpos : 0 < Nat.find h := by
    by_contra! hk
    have hs := Nat.find_spec h
    rw [Nat.eq_zero_of_le_zero hk] at hs
    exact hv hs
  have hle : Nat.find h ≤ Nat.find h' + 1 :=
    Nat.find_min' _ (by rw [Function.iterate_succ_apply]; exact Nat.find_spec h')
  have hle' : Nat.find h' ≤ Nat.find h - 1 :=
    Nat.find_min' _ (by
      rw [← Function.iterate_succ_apply, show (Nat.find h - 1).succ = Nat.find h by omega]
      exact Nat.find_spec h)
  rw [show Nat.find h = (Nat.find h').succ by omega, Function.iterate_succ_apply]

private theorem Rooting.core_smallCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : V}
    (R : Rooting G r) (S : Set V) [Fintype S] (hr : r ∈ S)
    (hS : ∀ (v : S), R.parent v ∈ S) {k : ℕ}
    (f : (Fin k → ℝ) →ₗ[ℝ] (S → ℝ))
    (hf : ∀ t ≠ 0, ∑ v : S, ((f t v - f t ⟨R.parent v, hS v⟩)^2 - (f t v)^2) < 0) :
    k ≤ smallCount G := by
  let lift : (Fin k → ℝ) →ₗ[ℝ] (V → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (R.project S hr)).comp f
  apply dim_le_smallCount G lift
  intro t ht
  rw [R.lapForm_eq]
  apply lt_of_le_of_lt ?_ (hf t ht)
  have hfilter :
      ∑ v ∈ Finset.univ.filter (· ∈ S), ((lift t v - lift t (R.parent v))^2 - (lift t v)^2) =
      ∑ v : S, ((f t v - f t ⟨R.parent v, hS v⟩)^2 - (f t v)^2) := by
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    apply Finset.sum_congr rfl
    intro v _
    change ((f t (R.project S hr v) - f t (R.project S hr (R.parent v)))^2 -
      (f t (R.project S hr v))^2) = _
    rw [R.project_inside S hr v.property, R.project_inside S hr (hS v)]
  rw [← hfilter, ← Finset.sum_filter_add_sum_filter_not _ (· ∈ S)]
  apply add_le_of_nonpos_right
  apply Finset.sum_nonpos
  intro v hv
  have hv' : v ∉ S := (Finset.mem_filter.mp hv).2
  change (f t (R.project S hr v) - f t (R.project S hr (R.parent v)))^2 -
    (f t (R.project S hr v))^2 ≤ 0
  rw [R.project_outside S hr hv', sub_self]
  simpa using neg_nonpos.mpr (sq_nonneg (f t (R.project S hr (R.parent v))))

private theorem Rooting.embedded_smallCount {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : V}
    (R : Rooting G r) (e : W ↪ V) (hr : r ∈ Set.range e)
    (pred : W → W) (he : ∀ w, R.parent (e w) = e (pred w)) {k : ℕ}
    (f : (Fin k → ℝ) →ₗ[ℝ] (W → ℝ))
    (hf : ∀ t ≠ 0, ∑ w, ((f t w - f t (pred w))^2 - (f t w)^2) < 0) :
    k ≤ smallCount G := by
  let ev : W ≃ Set.range e := Equiv.ofInjective e e.injective
  have hc : ∀ v : Set.range e, R.parent v ∈ Set.range e := by
    intro v
    obtain ⟨w, hw⟩ := v.property
    exact ⟨pred w, (he w).symm.trans (congrArg R.parent hw)⟩
  apply R.core_smallCount _ hr hc ((LinearMap.funLeft ℝ ℝ ev.symm).comp f)
  intro t ht
  let summand (v : Set.range e) := (f t (ev.symm v) -
    f t (ev.symm ⟨R.parent v, hc v⟩))^2 - (f t (ev.symm v))^2
  change (∑ v, summand v) < 0
  rw [← ev.sum_comp summand]
  change (∑ w : W, ((f t (ev.symm (ev w)) -
    f t (ev.symm ⟨R.parent (e w), hc (ev w)⟩))^2 -
    (f t (ev.symm (ev w)))^2)) < 0
  have hp (w : W) : (⟨R.parent (e w), hc (ev w)⟩ : Set.range e) = ev (pred w) :=
    Subtype.ext (he w)
  simpa only [hp, Equiv.symm_apply_apply] using hf t ht

/-- On each triple of path vertices the two end values sum to twice the middle value.
The first value of a triple matches the last value of the preceding block. -/
private def pathLast {A : Type*} [AddGroup A] (x : ℕ → A) : ℕ → A
  | 0 => x 0
  | k + 1 => x (k+1) + x (k+1) - pathLast x k

private def pathValue {A : Type*} [AddGroup A] (x : ℕ → A) (b i : ℕ) : A :=
  if i < b then x 0
  else match (i-b)%3 with
    | 0 => pathLast x ((i-b)/3)
    | 1 => x ((i-b)/3+1)
    | _ => pathLast x ((i-b)/3+1)

private theorem pathValue_last {A : Type*} [AddGroup A] (x : ℕ → A) {b : ℕ}
    (hb : 0 < b) (k : ℕ) :
    pathValue x b (b+3*k-1) = pathLast x k := by
  cases k with
  | zero =>
    simp [pathValue, pathLast, show b - 1 < b by omega]
  | succ k =>
    have he : b + 3*(k+1)-1 = b+3*k+2 := by omega
    rw [he]
    simp [pathValue, show ¬ b+3*k+2 < b by omega,
      show (b+3*k+2-b)%3 = 2 by omega, show (b+3*k+2-b)/3 = k by omega]

private theorem pathValue_block {A : Type*} [AddGroup A] (x : ℕ → A) (b k : ℕ) :
    pathValue x b (b+3*k) = pathLast x k ∧
    pathValue x b (b+3*k+1) = x (k+1) ∧
    pathValue x b (b+3*k+2) = pathLast x (k+1) := by
  simp [pathValue, show ¬ b+3*k < b by omega,
    show ¬ b+3*k+1 < b by omega, show ¬ b+3*k+2 < b by omega,
    show (b+3*k+1-b)%3 = 1 by omega, show (b+3*k+2-b)%3 = 2 by omega,
    show (b+3*k+1-b)/3 = k by omega, show (b+3*k+2-b)/3 = k by omega]

private theorem pathValue_form {A : Type*} [AddGroup A] (g : A →+ ℝ)
    (x : ℕ → A) {b : ℕ} (hb : 0 < b) (k : ℕ) :
    (∑ i ∈ Finset.range (b+3*k), ((g (pathValue x b i) -
      g (pathValue x b (i-1)))^2 - (g (pathValue x b i))^2)) =
      - (b : ℝ) * (g (x 0))^2 - 3 * ∑ j ∈ Finset.range k, (g (x (j+1)))^2 := by
  induction k with
  | zero =>
    simp only [mul_zero, add_zero, Finset.range_zero, Finset.sum_empty, sub_zero]
    have h (i : ℕ) (hi : i ∈ Finset.range b) :
        ((g (pathValue x b i) - g (pathValue x b (i-1)))^2 - (g (pathValue x b i))^2) =
        -(g (x 0))^2 := by
      have hi' := Finset.mem_range.mp hi
      simp [pathValue, hi', show i-1 < b by omega]
    rw [Finset.sum_congr rfl h]
    simp
  | succ k ih =>
    have hlen : b + 3*(k+1) = b+3*k+1+1+1 := by omega
    have hsplit := pathValue_block x b k
    rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    rw [show b+3*k+1+1-1 = b+3*k+1 by omega]
    simp only [Nat.add_sub_cancel, hsplit.1, hsplit.2.1, hsplit.2.2,
      pathValue_last x hb, pathLast, map_add, map_sub]
    ring

private theorem path_spur_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : V} (R : Rooting G r)
    {b k : ℕ} (hb : 0 < b)
    (e : Fin (b+3*k) ⊕ Fin 3 ↪ V) (j : Fin (b+3*k))
    (hr : e (.inl ⟨0, by omega⟩) = r)
    (htrunk : ∀ i : Fin (b+3*k), R.parent (e (.inl i)) = e (.inl ⟨i.val-1, by omega⟩))
    (hspur₀ : R.parent (e (.inr 0)) = e (.inl j))
    (hspur₁ : R.parent (e (.inr 1)) = e (.inr 0))
    (hspur₂ : R.parent (e (.inr 2)) = e (.inr 1)) :
    k+2 ≤ smallCount G := by
  let pred : Fin (b+3*k) ⊕ Fin 3 → Fin (b+3*k) ⊕ Fin 3
    | .inl i => .inl ⟨i.val - 1, by omega⟩
    | .inr i => if i = 0 then .inl j else .inr ⟨i.val-1, by omega⟩
  have he (w : Fin (b+3*k) ⊕ Fin 3) : R.parent (e w) = e (pred w) := by
    rcases w with i | i
    · exact htrunk i
    · fin_cases i <;> first | exact hspur₀ | exact hspur₁ | exact hspur₂
  let coef (i : ℕ) : (Fin (k+2) → ℝ) →ₗ[ℝ] ℝ :=
    if h : i < k+2 then LinearMap.proj ⟨i,h⟩ else 0
  let y := pathValue coef b j.val
  let z := coef (k+1)
  let Vals : Fin (b+3*k) ⊕ Fin 3 → (Fin (k+2) → ℝ) →ₗ[ℝ] ℝ
    | .inl i => pathValue coef b i.val
    | .inr i => if i = 0 then y else if i = 1 then z else z+z-y
  let f := LinearMap.pi Vals
  apply R.embedded_smallCount e ⟨.inl ⟨0, by omega⟩, hr⟩ pred he f
  intro t ht
  let g : ((Fin (k+2) → ℝ) →ₗ[ℝ] ℝ) →+ ℝ :=
    { toFun := fun m => m t
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have htr :
      (∑ i : Fin (b+3*k), ((f t (.inl i) - f t (pred (.inl i)))^2 - (f t (.inl i))^2)) =
        -(b : ℝ)*(g (coef 0))^2 - 3*∑ i ∈ Finset.range k, (g (coef (i+1)))^2 := by
    change (∑ i : Fin (b+3*k), ((g (pathValue coef b i.val) -
      g (pathValue coef b (i.val-1)))^2 - (g (pathValue coef b i.val))^2)) = _
    let H (i : ℕ) := (g (pathValue coef b i) - g (pathValue coef b (i-1)))^2 -
      (g (pathValue coef b i))^2
    change (∑ i : Fin (b+3*k), H i.val) = _
    rw [Fin.sum_univ_eq_sum_range H]
    exact pathValue_form g coef hb k
  have hsp :
      (∑ i : Fin 3, ((f t (.inr i) - f t (pred (.inr i)))^2 - (f t (.inr i))^2)) =
        -3 * (g z)^2 := by
    simp [Fin.sum_univ_three, f, Vals, pred, y, z, g]
    ring
  rw [Fintype.sum_sum_type, htr, hsp]
  have hnn : 0 ≤ ∑ i ∈ Finset.range k, (g (coef (i+1)))^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hbp : 0 < (b : ℝ) := by exact_mod_cast hb
  have hex : ∃ i : Fin (k+2), t i ≠ 0 := by
    contrapose! ht
    exact funext ht
  obtain ⟨i, hi⟩ := hex
  have hcoef (h : i.val < k+2) : g (coef i.val) = t i := by
    simp [g, coef, h]
  have hs : 0 < (g (coef i.val))^2 := by rw [hcoef i.isLt]; positivity
  by_cases hzero : i.val = 0
  · rw [hzero] at hs
    have hpos := mul_pos hbp hs
    nlinarith [sq_nonneg (g z)]
  by_cases hlast : i.val = k+1
  · rw [hlast] at hs
    have hz : 0 < (g z)^2 := hs
    nlinarith [mul_nonneg hbp.le (sq_nonneg (g (coef 0)))]
  have hmid : i.val - 1 ∈ Finset.range k := Finset.mem_range.2 (by omega)
  have hle := Finset.single_le_sum
    (f := fun j : ℕ => (g (coef (j+1)))^2) (fun _ _ => sq_nonneg _) hmid
  rw [show i.val-1+1 = i.val by omega] at hle
  nlinarith [mul_nonneg hbp.le (sq_nonneg (g (coef 0))), sq_nonneg (g z)]

private theorem rootTree_spine {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) :
    ∃ (r : V) (e : Fin (G.diam+1) ↪ V),
      e 0 = r ∧ ∀ i : Fin (G.diam+1),
        (rootTree hG r).parent (e i) = e ⟨i.val-1, by omega⟩ := by
  have := hG.connected.nonempty
  obtain ⟨r,v,hd⟩ := G.exists_dist_eq_diam
  obtain ⟨w, hw, hl⟩ := hG.connected.exists_path_of_dist r v
  have hwlen : w.length = G.diam := hl.trans hd
  let e : Fin (G.diam+1) ↪ V :=
    ⟨fun i => w.getVert i.val, fun i j h => Fin.ext (hw.getVert_injOn
        (show i.val ≤ w.length by omega) (show j.val ≤ w.length by omega) h)⟩
  refine ⟨r, e, w.getVert_zero, ?_⟩
  intro i
  let R := rootTree hG r
  change R.parent (w.getVert i.val) = w.getVert (i.val-1)
  by_cases hi : i.val = 0
  · simp [hi, R.parent_root]
  have hadj : G.Adj (w.getVert (i.val-1)) (w.getVert i.val) := by
    simpa only [show i.val-1+1=i.val by omega] using
      w.adj_getVert_succ (i := i.val-1) (by omega)
  have hdepth (j : ℕ) (hj : j ≤ w.length) : R.depth (w.getVert j) = j := by
    change G.dist r (w.getVert j) = j
    exact (tree_path_dist hG (hw.take j)).symm.trans (by rw [w.take_length, min_eq_left hj])
  rcases (R.adj_iff _ _).1 hadj with ⟨hp, hpar⟩ | ⟨_, hpar⟩
  · have h1 := R.depth_parent _ hp
    rw [hpar, hdepth _ (by omega), hdepth _ (by omega)] at h1
    omega
  · exact hpar

/-- A path of three vertices attached by one edge to a diametral path adds a negative
direction to the shifted Laplacian form. Every qualifying tree therefore stays within two
edges of its diametral path. -/
private theorem no_spur {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) (hg : Good G)
    (r : Fin n) (e : Fin (G.diam+1) ↪ Fin n) (hr : e 0 = r)
    (he : ∀ i : Fin (G.diam+1), (rootTree hG r).parent (e i) = e ⟨i.val-1, by omega⟩) :
    ∀ v, v ∈ Set.range e ∨ (rootTree hG r).parent v ∈ Set.range e ∨
      (rootTree hG r).parent ((rootTree hG r).parent v) ∈ Set.range e := by
  let R := rootTree hG r
  let S := Set.range e
  intro v
  change v ∈ S ∨ R.parent v ∈ S ∨ R.parent (R.parent v) ∈ S
  induction h : R.depth v using Nat.strong_induction_on generalizing v with
  | h d ih =>
    by_contra! hmiss
    rcases hmiss with ⟨hv,hp,hpp⟩
    have hroot : r ∈ S := ⟨0,hr⟩
    have hv' : v ≠ r := fun hc => hv (by rw [hc]; exact hroot)
    have hp' : R.parent v ≠ r := fun hc => hp (by rw [hc]; exact hroot)
    have hpp' : R.parent (R.parent v) ≠ r := fun hc => hpp (by rw [hc]; exact hroot)
    have hd₁ := R.depth_parent v hv'
    have hd₂ := R.depth_parent _ hp'
    have hd₃ := R.depth_parent _ hpp'
    obtain ⟨j,hj⟩ : R.parent (R.parent (R.parent v)) ∈ S := by
      rcases ih _ (by omega) (R.parent v) rfl with h0 | h1 | h2
      · exact (hp h0).elim
      · exact (hpp h1).elim
      · exact h2
    let L := G.diam + 1
    let b := G.diam % 3 + 1
    let k := G.diam / 3
    have hL : b+3*k=L := by dsimp [b,k,L]; omega
    let castIndex : Fin (b+3*k) ≃ Fin (G.diam+1) := finCongr hL
    let wing : Fin 3 → Fin n := ![R.parent (R.parent v), R.parent v, v]
    have wing_out (i : Fin 3) : wing i ∉ S := by
      fin_cases i
      · exact hpp
      · exact hp
      · exact hv
    have wing_inj : Function.Injective wing := by
      intro i j hij
      have hh := congrArg R.depth hij
      fin_cases i <;> fin_cases j <;> first | rfl | (simp [wing] at hh; omega)
    let inc : Fin (b+3*k) ⊕ Fin 3 ↪ Fin n :=
      ⟨Sum.elim (e ∘ castIndex) wing, by
        intro u w h
        rcases u with u | u <;> rcases w with w | w
        · exact congrArg Sum.inl (castIndex.injective (e.injective h))
        · exact (wing_out w ⟨castIndex u,h⟩).elim
        · exact (wing_out u ⟨castIndex w,h.symm⟩).elim
        · exact congrArg Sum.inr (wing_inj h)⟩
    have hc : ∀ i : Fin (b+3*k), R.parent (inc (.inl i)) =
        inc (.inl ⟨i.val-1, by omega⟩) := by
      intro i
      change R.parent (e (castIndex i)) = e (castIndex ⟨i.val-1, by omega⟩)
      exact he (castIndex i)
    have hs := path_spur_spectrum R (show 0 < b by dsimp [b]; omega) inc
      (castIndex.symm j) (by
        change e (castIndex ⟨0, _⟩) = r
        exact hr)
      hc (by
        change R.parent (R.parent (R.parent v)) = e (castIndex (castIndex.symm j))
        simpa only [Equiv.apply_symm_apply] using hj.symm) rfl rfl
    have hgood : smallCount G = (G.diam + 3) / 3 := hg
    dsimp [k] at hs
    omega

open scoped ENNReal

private def listCost {α : Type*} (w : α → ℕ) (l : List α) : ℕ :=
  (l.map w).sum

private theorem listCost_cons {α : Type*} (w : α → ℕ) (a : α) (l : List α) :
    listCost w (a :: l) = w a + listCost w l := rfl

private theorem listCost_ofFn {α : Type*} (w : α → ℕ) {k : ℕ} (f : Fin k → α) :
    listCost w (List.ofFn f) = ∑ i, w (f i) := by
  simp [listCost, List.map_ofFn, List.sum_ofFn, Function.comp_def]

private theorem tsum_listCost {α : Type*} (w : α → ℕ) (q : ℝ≥0∞) :
    (∑' l : List α, q ^ listCost w l) = (1 - ∑' a : α, q ^ w a)⁻¹ := by
  rw [← List.equivSigmaTuple.symm.tsum_eq]
  change (∑' p : Σ n, Fin n → α, q ^ listCost w (List.ofFn p.2)) = _
  rw [ENNReal.tsum_sigma (fun n (f : Fin n → α) => q ^ listCost w (List.ofFn f))]
  simp only [listCost_ofFn, ← Finset.prod_pow_eq_pow_sum]
  have ht (n : ℕ) :
      (∑' f : Fin n → α, ∏ i, q ^ w (f i)) = (∑' a : α, q ^ w a) ^ n := by
    induction n with
    | zero =>
      have : Unique (Fin 0 → α) := Pi.uniqueOfIsEmpty _
      simp
    | succ n ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).tsum_eq, ENNReal.tsum_prod']
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      simp_rw [ENNReal.tsum_mul_left, ih]
      rw [ENNReal.tsum_mul_right, pow_succ']
  simp_rw [ht]
  exact ENNReal.tsum_geometric _

private abbrev UpperSite := ℕ × ℕ × List ℕ

/-- The two multiplicities record stars of orders one and two. The list records the larger stars. -/
private def upperCost (b : UpperSite) : ℕ :=
  1 + b.1 + 2 * b.2.1 + listCost (fun k => k + 3) b.2.2

private theorem tsum_product_weights {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' x : α × β, f x.1 * g x.2) = (∑' x, f x) * (∑' x, g x) := by
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private theorem upper_mass_formula (q : ℝ≥0∞) :
    (∑' l : List UpperSite, q ^ listCost upperCost l) =
      (1 - q * (1 - q)⁻¹ * (1 - q^2)⁻¹ *
        (1 - q^3 * (1 - q)⁻¹)⁻¹)⁻¹ := by
  have htail : (∑' l : List ℕ, q ^ listCost (fun k => k+3) l) =
        (1 - q^3 * (1-q)⁻¹)⁻¹ := by
    rw [tsum_listCost]
    simp_rw [add_comm _ 3, pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [tsum_listCost]
  congr 2
  change (∑' x : UpperSite, q ^ (1 + x.1 + 2*x.2.1 + listCost (·+3) x.2.2)) = _
  simp_rw [pow_add, pow_one, pow_mul]
  simp only [mul_assoc]
  simp_rw [ENNReal.tsum_mul_left]
  rw [tsum_product_weights (fun i : ℕ => q^i)
    (fun x : ℕ × List ℕ => (q^2)^x.1 * q ^ listCost (·+3) x.2),
    tsum_product_weights (fun i : ℕ => (q^2)^i) (fun l : List ℕ => q ^ listCost (·+3) l),
    ENNReal.tsum_geometric, ENNReal.tsum_geometric, htail]

private theorem upper_bound_from_encoding {β : Type*} [Finite β]
    (n : ℕ) (f : β → List UpperSite) (hi : Function.Injective f)
    (hw : ∀ b, listCost upperCost (f b) = n) :
    (Nat.card β : ℝ) * (5/12 : ℝ)^n ≤ 100 := by
  let := Fintype.ofFinite β
  let q : ℝ≥0∞ := (↑(5/12 : NNReal) : ℝ≥0∞)
  have hsum : ((Nat.card β : ℝ≥0∞) * q^n) ≤
      ∑' l : List UpperSite, q ^ listCost upperCost l := by
    have h := ENNReal.sum_le_tsum (f := fun l : List UpperSite => q ^ listCost upperCost l)
      (Finset.univ.image f)
    rw [Finset.sum_image hi.injOn] at h
    simpa [hw, Nat.card_eq_fintype_card, nsmul_eq_mul] using h
  have hcalc : (∑' l : List UpperSite, q ^ listCost upperCost l) ≤ 100 := by
    rw [upper_mass_formula]
    have step (z d : NNReal) (hd : 1 - z = d) (hd₀ : d ≠ 0) :
        (1 - (z : ℝ≥0∞))⁻¹ = (d⁻¹ : NNReal) := by
      rw [← ENNReal.coe_one, ← ENNReal.coe_sub, hd, ENNReal.coe_inv hd₀]
    let z : NNReal := 5/12
    have h₁ : (1 - (z : ℝ≥0∞))⁻¹ = ((12/7 : NNReal) : ℝ≥0∞) := by
      rw [step z (7/12) (by
        apply NNReal.coe_injective
        rw [NNReal.coe_sub (show (z : ℝ) ≤ 1 by norm_num [z])]
        norm_num [z]) (by norm_num)]
      norm_num
    have h₂ : (1 - (z : ℝ≥0∞)^2)⁻¹ = ((144/119 : NNReal) : ℝ≥0∞) := by
      rw [← ENNReal.coe_pow, step (z^2) (119/144) (by
        apply NNReal.coe_injective
        rw [NNReal.coe_sub (show ((z^2 : NNReal) : ℝ) ≤ 1 by norm_num [z])]
        norm_num [z]) (by norm_num)]
      norm_num
    have h₃ : (1 - (z : ℝ≥0∞)^3 * ((12/7 : NNReal) : ℝ≥0∞))⁻¹ =
        ((1008/883 : NNReal) : ℝ≥0∞) := by
      rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, step _ (883/1008) (by
        apply NNReal.coe_injective
        rw [NNReal.coe_sub (show (((z^3 * (12/7) : NNReal)) : ℝ) ≤ 1 by norm_num [z])]
        norm_num [z]) (by norm_num)]
      norm_num
    change (1 - (z : ℝ≥0∞) * (1 - (z : ℝ≥0∞))⁻¹ * (1 - (z : ℝ≥0∞)^2)⁻¹ *
        (1 - (z : ℝ≥0∞)^3 * (1 - (z : ℝ≥0∞))⁻¹)⁻¹)⁻¹ ≤ 100
    rw [h₁, h₂, h₃, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
      step _ (1397/105077) (by
        apply NNReal.coe_injective
        rw [NNReal.coe_sub (show ((z * (12/7) * (144/119) * (1008/883) : NNReal) : ℝ) ≤ 1
          by norm_num [z])]
        norm_num [z]) (by norm_num)]
    exact ENNReal.coe_le_coe.2 (show (((1397/105077 : NNReal)⁻¹ : NNReal) : ℝ) ≤ 100 by norm_num)
  have hz := ENNReal.toReal_mono (b := 100) (by simp) (hsum.trans hcalc)
  simpa [q, ENNReal.toReal_mul, ENNReal.toReal_pow] using hz

private abbrev WeightSlice {α : Type*} (w : α → ℕ) (n : ℕ) :=
  {l : List α // listCost w l = n}

private theorem length_le_listCost {α : Type*} (w : α → ℕ) (hw : ∀ a, 0 < w a)
    (l : List α) : l.length ≤ listCost w l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [listCost_cons, List.length_cons]
    have := hw a
    omega

private instance {α : Type*} [Finite α] (w : α → ℕ) (n : ℕ)
    [Fact (∀ a, 0 < w a)] : Finite (WeightSlice w n) := by
  have : Finite ↥{l : List α | l.length ≤ n} := List.finite_length_le α n
  apply Finite.of_injective (fun l : WeightSlice w n =>
    (⟨l.val, by
      change l.val.length ≤ n
      simpa only [l.property] using length_le_listCost w Fact.out l.val⟩ : ↥{l : List α | l.length ≤ n}))
  exact fun x y h => Subtype.ext (congrArg (fun z : ↥{l : List α | l.length ≤ n} => z.val) h)

private noncomputable def splitWeightSlice {α : Type*} (w : α → ℕ) {n : ℕ}
    (hn : 0 < n) (hw : ∀ a, w a ≤ n) :
    WeightSlice w n ≃ Σ a : α, WeightSlice w (n - w a) := by
  let f : (Σ a : α, WeightSlice w (n - w a)) → WeightSlice w n :=
    fun p => ⟨p.1 :: p.2.val, by
      rw [listCost_cons, p.2.property]
      exact Nat.add_sub_of_le (hw p.1)⟩
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · rintro ⟨a, l, hl⟩ ⟨b, m, hm⟩ h
    have he : a :: l = b :: m := congrArg Subtype.val h
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    rfl
  · rintro ⟨l, hl⟩
    cases l with
    | nil =>
      change 0 = n at hl
      omega
    | cons a l =>
      rw [listCost_cons] at hl
      exact ⟨⟨a, ⟨l, by omega⟩⟩, rfl⟩

private theorem listCost_replicate {α : Type*} (w : α → ℕ) (a : α) (n : ℕ) :
    listCost w (List.replicate n a) = n * w a := by
  simp [listCost, List.sum_replicate, smul_eq_mul]

private theorem lower_weightSlice {α : Type*} [Fintype α] (w : α → ℕ)
    [Fact (∀ a, 0 < w a)] (a₀ : α) (h₀ : w a₀ = 1)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) {M : ℕ}
    (hM : ∀ a, w a ≤ M) (hm : 1 ≤ ∑ a, p ^ w a) (n : ℕ) :
    p ^ M ≤ (Nat.card (WeightSlice w n) : ℝ) * p ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < M
    · have : Nonempty (WeightSlice w n) :=
        ⟨⟨List.replicate n a₀, by simp [listCost_replicate, h₀]⟩⟩
      have hpos : 1 ≤ (Nat.card (WeightSlice w n) : ℝ) := by
        exact_mod_cast (show 1 ≤ Nat.card (WeightSlice w n) from Nat.card_pos)
      exact (pow_le_pow_of_le_one hp.le hp' hsmall.le).trans
        (le_mul_of_one_le_left (by positivity) hpos)
    have hn : 0 < n := by have := hM a₀; omega
    rw [Nat.card_congr (splitWeightSlice w hn (fun a => (hM a).trans (by omega))),
      Nat.card_sigma, Nat.cast_sum, Finset.sum_mul]
    calc
      p ^ M = p ^ M * 1 := (mul_one _).symm
      _ ≤ p ^ M * (∑ a, p ^ w a) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = ∑ a, p ^ M * p ^ w a := Finset.mul_sum _ _ _
      _ ≤ ∑ a, (Nat.card (WeightSlice w (n - w a)) : ℝ) * p ^ n := by
        apply Finset.sum_le_sum
        intro a _
        have hw' : 0 < w a := (Fact.out : ∀ a, 0 < w a) a
        have hle := hM a
        have hh := mul_le_mul_of_nonneg_right (ih (n - w a) (by omega)) (pow_nonneg hp.le (w a))
        have he : p ^ (n - w a) * p ^ w a = p ^ n := by
          rw [← pow_add, Nat.sub_add_cancel (show w a ≤ n by omega)]
        simpa only [mul_assoc, he] using hh

private def parentGraph {V : Type*} (r : V) (p : V → V) : SimpleGraph V where
  Adj u v := (u ≠ r ∧ p u = v ∧ u ≠ v) ∨ (v ≠ r ∧ p v = u ∧ v ≠ u)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by simp at h⟩

private theorem parentGraph_adj {V : Type*} {r : V} {p : V → V}
    (hd : ∀ v ≠ r, p v ≠ v) (u v : V) :
    (parentGraph r p).Adj u v ↔ (u ≠ r ∧ p u = v) ∨ (v ≠ r ∧ p v = u) := by
  change (_ ∨ _) ↔ _
  constructor
  · rintro (⟨hu,hp,_⟩ | ⟨hv,hp,_⟩)
    · exact Or.inl ⟨hu,hp⟩
    · exact Or.inr ⟨hv,hp⟩
  · rintro (⟨hu,hp⟩ | ⟨hv,hp⟩)
    · exact Or.inl ⟨hu,hp,fun h => hd u hu (hp.trans h.symm)⟩
    · exact Or.inr ⟨hv,hp,fun h => hd v hv (hp.trans h.symm)⟩

private theorem isoClass_eq_of_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    isoClass G = isoClass H := by
  ext K
  exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

private theorem iso_of_isoClass_eq {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : isoClass G = isoClass H) : Nonempty (G ≃g H) := by
  have hh : H ∈ isoClass H := ⟨SimpleGraph.Iso.refl⟩
  rwa [← h] at hh

private abbrev UpperBranch (b : UpperSite) :=
  Fin b.1 ⊕ Fin b.2.1 ⊕ Fin b.2.2.length

private def upperBranchSize (b : UpperSite) : UpperBranch b → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr i) => b.2.2.get i+3

private theorem upperBranchSize_pos (b : UpperSite) (i : UpperBranch b) :
    0 < upperBranchSize b i := by
  rcases i with i | i
  · simp [upperBranchSize]
  · rcases i with i | i
    · simp [upperBranchSize]
    · simp [upperBranchSize]

private abbrev UpperVertex (w : List UpperSite) :=
  Σ i : Fin w.length, Option (Σ j : UpperBranch (w.get i), Fin (upperBranchSize (w.get i) j))

private def upperSpine {w : List UpperSite} (i : Fin w.length) : UpperVertex w := ⟨i, none⟩

private def upperParent {w : List UpperSite} (v : UpperVertex w) : UpperVertex w :=
  match v with
  | ⟨i, none⟩ => upperSpine ⟨i.val-1, by omega⟩
  | ⟨i, some ⟨j, k⟩⟩ =>
    if k.val = 0 then upperSpine i
    else ⟨i, some ⟨j, ⟨0, upperBranchSize_pos _ _⟩⟩⟩

private theorem upperParent_fixed {w : List UpperSite} (hw : 0 < w.length) (v : UpperVertex w)
    (h : upperParent v = v) : v = upperSpine ⟨0, hw⟩ := by
  obtain ⟨i, _ | a⟩ := v
  · have hi := congrArg (fun v : UpperVertex w => v.1.val) h
    change i.val-1 = i.val at hi
    have hz : i.val = 0 := by omega
    have he : i = ⟨0, hw⟩ := Fin.ext hz
    exact congrArg upperSpine he
  · obtain ⟨j, k⟩ := a
    by_cases hk : k.val = 0
    · simp [upperParent, hk, upperSpine] at h
    · simp [upperParent, hk] at h
      exact (hk (congrArg Fin.val h.symm)).elim

private theorem upperVertex_card (w : List UpperSite) :
    Nat.card (UpperVertex w) = listCost upperCost w := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hw := listCost_ofFn upperCost w.get
  rw [List.ofFn_get] at hw
  rw [hw]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_option, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  simp only [Fintype.sum_sum_type, upperBranchSize,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, upperCost]
  have hh := listCost_ofFn (fun k => k+3) (w.get i).2.2.get
  rw [List.ofFn_get] at hh
  rw [hh]
  simp only [Fintype.card_fin, Nat.cast_id]
  omega

private abbrev SideRoot {V : Type*} {G : SimpleGraph V} {r : V} {L : ℕ}
    (R : Rooting G r) (s : Fin L ↪ V) (i : Fin L) :=
  {v : V // v ∉ Set.range s ∧ R.parent v = s i}

private abbrev SideLeaf {V : Type*} {G : SimpleGraph V} {r : V} {L : ℕ}
    (R : Rooting G r) (s : Fin L ↪ V) (b : V) :=
  {v : V // v ∉ Set.range s ∧ R.parent v = b}

private noncomputable def branchGroups {B : Type*} [Finite B] (c : B → ℕ) :
    B ≃ {b // c b = 0} ⊕ {b // c b = 1} ⊕ {b // 2 ≤ c b} := by
  let e : B ≃ {b // c b = 0} ⊕ {b // c b ≠ 0} := (Equiv.sumCompl _).symm
  let f : {b // c b ≠ 0} ≃ {b // c b = 1} ⊕ {b // 2 ≤ c b} := by
    apply ((Equiv.sumCompl (fun b : {b : B // c b ≠ 0} => c b.val = 1)).symm.trans _)
    apply Equiv.sumCongr
    · exact {toFun := fun b => ⟨b.val.val, b.property⟩
             invFun := fun b => ⟨⟨b.val, by rw [b.property]; decide⟩, b.property⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl}
    · exact {toFun := fun b => ⟨b.val.val, by have h : c b.val.val ≠ 0 := b.val.property; have h' : c b.val.val ≠ 1 := b.property; omega⟩
             invFun := fun b => ⟨⟨b.val, by have := b.property; omega⟩,
               by change c b.val ≠ 1; have := b.property; omega⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl}
  exact e.trans ((Equiv.refl _).sumCongr f)

private noncomputable def branchNumbers {B : Type*} [Finite B] (c : B → ℕ) :
    Σ b : UpperSite, {e : UpperBranch b ≃ B // ∀ j, upperBranchSize b j = c (e j) + 1} := by
  let B₀ : Type _ := {b : B // c b = 0}
  let B₁ : Type _ := {b : B // c b = 1}
  let B₂ : Type _ := {b : B // 2 ≤ c b}
  let e₀ : Fin (Nat.card B₀) ≃ B₀ := (Finite.equivFin B₀).symm
  let e₁ : Fin (Nat.card B₁) ≃ B₁ := (Finite.equivFin B₁).symm
  let e₂ : Fin (Nat.card B₂) ≃ B₂ := (Finite.equivFin B₂).symm
  let l := List.ofFn (fun j : Fin (Nat.card B₂) => c (e₂ j).val - 2)
  let e₂' : Fin l.length ≃ B₂ := (finCongr List.length_ofFn).trans e₂
  let b : UpperSite := (Nat.card B₀, Nat.card B₁, l)
  let e : UpperBranch b ≃ B :=
    (e₀.sumCongr (e₁.sumCongr e₂')).trans (branchGroups c).symm
  refine ⟨b, ⟨e, ?_⟩⟩
  intro j
  rcases j with j | (j | j)
  · change 1 = c (e₀ j).val + 1
    rw [(e₀ j).property]
  · change 2 = c (e₁ j).val + 1
    rw [(e₁ j).property]
  · change l.get j+3 = c (e₂' j).val + 1
    simp only [l, List.get_ofFn]
    change c (e₂' j).val - 2 + 3 = _
    have := (e₂' j).property
    omega

private noncomputable def sideLabel {V : Type*} [Finite V] {G : SimpleGraph V}
    {r : V} {L : ℕ} (R : Rooting G r) (s : Fin L ↪ V) (i : Fin L) :=
  branchNumbers (B := SideRoot R s i) (fun b => Nat.card (SideLeaf R s b.val))

private noncomputable def leafLabel {D : Type*} [Finite D] {k : ℕ} (hk : k = Nat.card D + 1) :
    Fin k ≃ Option D :=
  (finCongr hk).trans ((finSuccEquiv _).trans ((Finite.equivFin D).symm.optionCongr))

private theorem leafLabel_none {D : Type*} [Finite D] {k : ℕ} (hk : k = Nat.card D + 1)
    (i : Fin k) : leafLabel hk i = none ↔ i.val = 0 := by
  unfold leafLabel
  change ((Finite.equivFin D).symm.optionCongr)
    ((finSuccEquiv (Nat.card D)) (finCongr hk i)) = none ↔ i.val = 0
  rw [← show ((Finite.equivFin D).symm.optionCongr) none = none from rfl,
    ((Finite.equivFin D).symm.optionCongr).injective.eq_iff, finSuccEquiv_eq_none, Fin.ext_iff]
  rfl

private def upperGraph (w : List UpperSite) (h : 0 < w.length) : SimpleGraph (UpperVertex w) :=
  parentGraph (upperSpine ⟨0,h⟩) upperParent

private theorem encode_upper {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) (hgood : Good G) :
    ∃ (w : List UpperSite) (h : 0 < w.length),
      listCost upperCost w = n ∧ Nonempty (upperGraph w h ≃g G) := by
  obtain ⟨r, s, hroot, hspine⟩ := rootTree_spine hG
  let R := rootTree hG r
  have hcover := no_spur hG hgood r s hroot hspine
  let w := List.ofFn (fun i => (sideLabel R s i).1)
  have hwlen : w.length = G.diam+1 := List.length_ofFn
  have hw : 0 < w.length := by omega
  let ix := finCongr hwlen
  have hlabel (i : Fin w.length) : w.get i = (sideLabel R s (ix i)).1 :=
    List.get_ofFn _ _
  let labels (i : Fin w.length) :
      {e : UpperBranch (w.get i) ≃ SideRoot R s (ix i) //
        ∀ j, upperBranchSize (w.get i) j = Nat.card (SideLeaf R s (e j).val) + 1} := by
    rw [hlabel]
    exact (sideLabel R s (ix i)).2
  let br (i : Fin w.length) := (labels i).val
  have bsize (i : Fin w.length) (j : UpperBranch (w.get i)) :
      upperBranchSize (w.get i) j = Nat.card (SideLeaf R s (br i j).val) + 1 :=
    (labels i).property j
  let lf (i : Fin w.length) (j : UpperBranch (w.get i)) :=
    leafLabel (bsize i j)
  let dec : UpperVertex w → Fin n
    | ⟨i, none⟩ => s (ix i)
    | ⟨i, some ⟨j,k⟩⟩ =>
      match lf i j k with
      | none => (br i j).val
      | some v => v.val
  have hs (i : Fin w.length) : dec (upperSpine i) = s (ix i) := rfl
  have hb (i : Fin w.length) (j : UpperBranch (w.get i)) (k : Fin (upperBranchSize (w.get i) j))
      (hk : k.val = 0) : dec ⟨i, some ⟨j,k⟩⟩ = (br i j).val := by
    change (match lf i j k with | none => _ | some v => v.val) = _
    rw [(leafLabel_none (bsize i j) k).2 hk]
  have hbc (i : Fin w.length) (j : UpperBranch (w.get i)) (k : Fin (upperBranchSize (w.get i) j))
      (hk : k.val ≠ 0) : ∃ v : SideLeaf R s (br i j).val, lf i j k = some v ∧
        dec ⟨i, some ⟨j,k⟩⟩ = v.val := by
    cases h : lf i j k with
    | none => exact (hk ((leafLabel_none (bsize i j) k).1 h)).elim
    | some v =>
      refine ⟨v, rfl, ?_⟩
      change (match lf i j k with | none => _ | some v => v.val) = _
      rw [h]
  have hpc : ∀ v, dec (upperParent v) = R.parent (dec v) := by
    rintro ⟨i, _ | ⟨j,k⟩⟩
    · exact (hspine (ix i)).symm
    · by_cases hk : k.val = 0
      · simp only [upperParent, hk, if_true, hs, hb i j k hk]
        exact (br i j).property.2.symm
      · obtain ⟨v, -, hv⟩ := hbc i j k hk
        simp only [upperParent, hk, if_false, hv, hb i j ⟨0,upperBranchSize_pos _ _⟩ rfl]
        exact v.property.2.symm
  have hroot' : dec (upperSpine ⟨0,hw⟩) = r := hroot
  have hcase (v : UpperVertex w) :
      (v.2 = none ↔ dec v ∈ Set.range s) := by
    obtain ⟨i, _ | ⟨j,k⟩⟩ := v
    · exact iff_of_true rfl ⟨ix i,rfl⟩
    · simp only [reduceCtorEq, false_iff]
      by_cases hk : k.val = 0
      · rw [hb i j k hk]
        exact (br i j).property.1
      · obtain ⟨v, -, hv⟩ := hbc i j k hk
        rw [hv]
        exact v.property.1
  have hinj : Function.Injective dec := by
    rintro ⟨i, _ | ⟨j,k⟩⟩ ⟨i', _ | ⟨j',k'⟩⟩ h
    · have hi := ix.injective (s.injective h)
      subst i'
      rfl
    · have hs' : dec ⟨i',some ⟨j',k'⟩⟩ ∈ Set.range s := by
        rw [← h]
        exact ⟨ix i,rfl⟩
      have hh := (hcase ⟨i',some ⟨j',k'⟩⟩).2 hs'
      simp at hh
    · have hs' : dec ⟨i,some ⟨j,k⟩⟩ ∈ Set.range s := by
        rw [h]
        exact ⟨ix i',rfl⟩
      have hh := (hcase ⟨i,some ⟨j,k⟩⟩).2 hs'
      simp at hh
    by_cases hk : k.val = 0
    · have hpk : R.parent (dec ⟨i, some ⟨j,k⟩⟩) ∈ Set.range s :=
        ⟨ix i, by rw [hb i j k hk]; exact (br i j).property.2.symm⟩
      have hk' : k'.val = 0 := by
        by_contra hd
        obtain ⟨v, -, hv⟩ := hbc i' j' k' hd
        rw [h, hv, v.property.2] at hpk
        exact (br i' j').property.1 hpk
      rw [hb i j k hk, hb i' j' k' hk'] at h
      have hi := ix.injective (s.injective
        ((br i j).property.2.symm.trans
          ((congrArg R.parent h).trans (br i' j').property.2)))
      subst i'
      have hj := (br i).injective (Subtype.ext h)
      subst j'
      have hh : k = k' := Fin.ext (hk.trans hk'.symm)
      subst k'
      rfl
    · obtain ⟨v,hv₁,hv₂⟩ := hbc i j k hk
      have hk' : k'.val ≠ 0 := by
        intro hd
        have hh := congrArg R.parent (hv₂.symm.trans (h.trans (hb i' j' k' hd)))
        rw [v.property.2, (br i' j').property.2] at hh
        exact (br i j).property.1 ⟨ix i', hh.symm⟩
      obtain ⟨v',hv₁',hv₂'⟩ := hbc i' j' k' hk'
      have hl := hv₂.symm.trans (h.trans hv₂')
      have hh := congrArg R.parent hl
      rw [v.property.2, v'.property.2] at hh
      have hi := ix.injective (s.injective
        ((br i j).property.2.symm.trans
          ((congrArg R.parent hh).trans (br i' j').property.2)))
      subst i'
      have hj := (br i).injective (Subtype.ext hh)
      subst j'
      have heq : v = v' := Subtype.ext hl
      subst v'
      have hkk := (lf i j).injective (hv₁.trans hv₁'.symm)
      subst k'
      rfl
  have hsurj : Function.Surjective dec := by
    intro v
    by_cases hv : v ∈ Set.range s
    · obtain ⟨i,hi⟩ := hv
      exact ⟨upperSpine (ix.symm i), by rw [hs, Equiv.apply_symm_apply, hi]⟩
    by_cases hp : R.parent v ∈ Set.range s
    · obtain ⟨i,hi⟩ := hp
      let i' := ix.symm i
      let j := (br i').symm ⟨v,hv,by rw [Equiv.apply_symm_apply,hi]⟩
      refine ⟨⟨i',some ⟨j,⟨0,upperBranchSize_pos _ _⟩⟩⟩, ?_⟩
      rw [hb i' j _ rfl]
      exact congrArg Subtype.val ((br i').apply_symm_apply _)
    obtain ⟨i,hi⟩ := (hcover v).resolve_left hv |>.resolve_left hp
    let i' := ix.symm i
    let j := (br i').symm ⟨R.parent v,hp,by rw [Equiv.apply_symm_apply,hi]⟩
    have hj : (br i' j).val = R.parent v :=
      congrArg Subtype.val ((br i').apply_symm_apply _)
    let x : SideLeaf R s (br i' j).val := ⟨v,hv,hj.symm⟩
    let k := (lf i' j).symm (some x)
    refine ⟨⟨i',some ⟨j,k⟩⟩, ?_⟩
    change (match lf i' j k with | none => (br i' j).val | some u => u.val) = v
    have hl : lf i' j k = some x := (lf i' j).apply_symm_apply _
    rw [hl]
  let eqv := Equiv.ofBijective dec ⟨hinj,hsurj⟩
  refine ⟨w, hw, ?_, ⟨{toEquiv := eqv, map_rel_iff' := ?_}⟩⟩
  · rw [← upperVertex_card, Nat.card_congr eqv, Nat.card_fin]
  · intro v u
    change G.Adj (dec v) (dec u) ↔ (upperGraph w hw).Adj v u
    have hfix (x : UpperVertex w) (hx : x ≠ upperSpine ⟨0,hw⟩) : upperParent x ≠ x := by
      intro hh
      exact hx (upperParent_fixed hw x hh)
    unfold upperGraph
    have hr' (x : UpperVertex w) : dec x ≠ r ↔ x ≠ upperSpine ⟨0,hw⟩ := by
      rw [← hroot', hinj.ne_iff]
    rw [R.adj_iff, parentGraph_adj hfix, ← hpc, ← hpc]
    simp only [hinj.eq_iff, hr']

/-- A spine vertex may carry paths of orders one through four and a three-vertex star
joined at its center. The five multiplicities vary independently. -/
private abbrev LowerSite := Fin 5 × Fin 3 × Fin 2 × Fin 3 × Fin 2

private def lowerCopies (c : LowerSite) (j : Fin 5) : ℕ :=
  ![c.1.val,c.2.1.val,c.2.2.1.val,c.2.2.2.1.val,c.2.2.2.2.val] j

private def lowerSize (j : Fin 5) : ℕ := ![(1:ℕ),2,3,3,4] j

private def lowerCost (c : LowerSite) : ℕ :=
  1 + ∑ j : Fin 5, lowerCopies c j * lowerSize j

private instance : Fact (∀ c, 0 < lowerCost c) := ⟨fun c => by unfold lowerCost; omega⟩

private theorem lowerCost_max (c : LowerSite) : lowerCost c ≤ 22 := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩⟩ := c
  simp [lowerCost, lowerCopies, lowerSize, Fin.sum_univ_succ]
  omega

private theorem lower_mass : 1 ≤ ∑ c : LowerSite, (83/200 : ℝ)^lowerCost c := by
  have h (c : LowerSite) : lowerCost c =
      1 + c.1.val + 2*c.2.1.val + 3*c.2.2.1.val + 3*c.2.2.2.1.val + 4*c.2.2.2.2.val := by
    simp [lowerCost, lowerCopies, lowerSize, Fin.sum_univ_succ]
    omega
  simp_rw [h, pow_add, pow_one, pow_mul, Fintype.sum_prod_type]
  simp only [mul_assoc]
  norm_num [Fin.sum_univ_succ]

private def tailSites (w : List LowerSite) : List LowerSite :=
  w ++ List.replicate 5 (0,0,0,0,0)

private abbrev LowerVertex (w : List LowerSite) :=
  Σ i : Fin (tailSites w).length,
    Option (Σ j : Fin 5, Fin (lowerCopies ((tailSites w).get i) j) × Fin (lowerSize j))

private def lowerSpine {w : List LowerSite} (i : Fin (tailSites w).length) : LowerVertex w := ⟨i, none⟩

private def lowerRoot (w : List LowerSite) : LowerVertex w :=
  lowerSpine ⟨0, by simp [tailSites]⟩

private def lowerTip (w : List LowerSite) : LowerVertex w :=
  lowerSpine ⟨(tailSites w).length-1, by simp [tailSites]⟩

private theorem lowerSize_pos (j : Fin 5) : 0 < lowerSize j := by
  fin_cases j <;> decide

private def lowerParent {w : List LowerSite} (v : LowerVertex w) : LowerVertex w :=
  match v with
  | ⟨i, none⟩ => lowerSpine ⟨i.val-1, by omega⟩
  | ⟨i, some ⟨j,k,t⟩⟩ =>
    if t.val = 0 then lowerSpine i
    else ⟨i, some ⟨j,k,⟨if j = 3 then 0 else t.val-1, by
      split <;> have := lowerSize_pos j <;> omega⟩⟩⟩

private def lowerDepth {w : List LowerSite} (v : LowerVertex w) : ℕ :=
  match v with
  | ⟨i, none⟩ => i.val
  | ⟨i, some ⟨j,_,t⟩⟩ => i.val + if j = 3 ∧ t.val ≠ 0 then 2 else t.val+1

private theorem lowerParent_depth {w : List LowerSite} (v : LowerVertex w) (hv : v ≠ lowerRoot w) :
    lowerDepth v = lowerDepth (lowerParent v) + 1 := by
  obtain ⟨i, _ | ⟨j,k,t⟩⟩ := v
  · have hi : i.val ≠ 0 := by
      intro h
      apply hv
      have : i = ⟨0, by simp [tailSites]⟩ := Fin.ext h
      subst i
      rfl
    change i.val = i.val - 1 + 1
    omega
  · by_cases ht : t.val = 0
    · simp [lowerDepth, lowerParent, ht, lowerSpine]
    · by_cases hj : j = 3
      · simp [lowerDepth, lowerParent, ht, hj]
      · simp [lowerDepth, lowerParent, ht, hj]
        omega

private def lowerGraph (w : List LowerSite) : SimpleGraph (LowerVertex w) :=
  parentGraph (lowerRoot w) lowerParent

private def lowerRooting (w : List LowerSite) : Rooting (lowerGraph w) (lowerRoot w) where
  parent := lowerParent
  depth := lowerDepth
  parent_root := rfl
  depth_root := rfl
  depth_parent := lowerParent_depth
  adj_iff := parentGraph_adj (fun v hv h => by
    have hd := lowerParent_depth v hv
    rw [h] at hd
    omega)

private theorem listCost_append {α : Type*} (w : α → ℕ) (l m : List α) :
    listCost w (l ++ m) = listCost w l + listCost w m := by simp [listCost]

private theorem lowerVertex_card (w : List LowerSite) :
    Nat.card (LowerVertex w) = listCost lowerCost w + 5 := by
  have h := listCost_ofFn lowerCost (tailSites w).get
  rw [List.ofFn_get] at h
  have h' : listCost lowerCost (tailSites w) = listCost lowerCost w + 5 := by
    rw [tailSites, listCost_append, listCost_replicate]
    rfl
  rw [← h', h, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ => by
    simp [lowerCost, Fintype.card_option, Fintype.card_sigma, Fintype.card_prod, add_comm]

private theorem Rooting.reach_length {V : Type*} {G : SimpleGraph V} {r : V}
    (R : Rooting G r) (v : V) : ∃ w : G.Walk r v, w.length = R.depth v := by
  induction h : R.depth v using Nat.strong_induction_on generalizing v with
  | h d ih =>
    by_cases hv : v = r
    · subst v
      exact ⟨.nil, R.depth_root.symm.trans h⟩
    have hd := R.depth_parent v hv
    obtain ⟨w,hw⟩ := ih _ (by omega) (R.parent v) rfl
    exact ⟨w.concat (R.parent_step hv).symm, by rw [SimpleGraph.Walk.length_concat, hw, ← hd, h]⟩

private theorem Rooting.depth_le_walk {V : Type*} {G : SimpleGraph V} {r : V}
    (R : Rooting G r) {u v : V} (p : G.Walk u v) : R.depth v ≤ R.depth u + p.length := by
  induction p with
  | nil => simp
  | @cons u y v h p ih =>
    have hle : R.depth y ≤ R.depth u + 1 := by
      rcases (R.adj_iff _ _).1 h with ⟨hne,hp⟩ | ⟨hne,hp⟩
      · have hd := R.depth_parent _ hne
        rw [hp] at hd
        omega
      · have hd := R.depth_parent _ hne
        rw [hp] at hd
        omega
    rw [SimpleGraph.Walk.length_cons]
    omega

private theorem Rooting.depth_dist {V : Type*} {G : SimpleGraph V} {r : V} (R : Rooting G r) (v : V) :
    G.dist r v = R.depth v := by
  obtain ⟨p,hp⟩ := R.reach_length v
  obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
  have hle := R.depth_le_walk q
  rw [R.depth_root, zero_add,hq] at hle
  exact (G.dist_le p |>.trans_eq hp).antisymm hle

private theorem map_dist {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {u v : V} (h : G.Reachable u v) : H.dist (e u) (e v) = G.dist u v := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist
  obtain ⟨q,hq⟩ := (p.map e.toHom).reachable.exists_walk_length_eq_dist
  apply le_antisymm
  · have h₁ := H.dist_le (p.map e.toHom)
    simpa [SimpleGraph.Walk.length_map,hp] using h₁
  · have h₂ := G.dist_le (q.map e.symm.toHom)
    simpa [SimpleGraph.Walk.length_map,hq] using h₂

private theorem Rooting.iso_depth {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r : V} {s : W} (R : Rooting G r) (S : Rooting H s) (e : G ≃g H) (he : e r = s) (v : V) :
    S.depth (e v) = R.depth v := by
  obtain ⟨p,_⟩ := R.reach_length v
  have h := map_dist e p.reachable
  rw [he, S.depth_dist, R.depth_dist] at h
  exact h

private theorem Rooting.iso_parent {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r : V} {s : W} (R : Rooting G r) (S : Rooting H s) (e : G ≃g H) (he : e r = s) (v : V) :
    S.parent (e v) = e (R.parent v) := by
  by_cases hv : v = r
  · subst v
    simp [R.parent_root,he,S.parent_root]
  have hh := e.map_rel_iff.mpr (R.parent_step hv)
  rcases (S.adj_iff _ _).1 hh with ⟨_,hp⟩ | ⟨hne,hp⟩
  · exact hp
  · have hd := S.depth_parent _ hne
    rw [hp, R.iso_depth S e he, R.iso_depth S e he] at hd
    have h₁ := R.depth_parent v hv
    omega

private theorem Rooting.iso_iter {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r : V} {s : W} (R : Rooting G r) (S : Rooting H s) (e : G ≃g H) (he : e r = s)
    (v : V) (k : ℕ) : S.parent^[k] (e v) = e (R.parent^[k] v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, R.iso_parent S e he]

private theorem lowerIter_spine {w : List LowerSite} (i : Fin (tailSites w).length) (k : ℕ) :
    lowerParent^[k] (lowerSpine i) = lowerSpine ⟨i.val-k, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    change lowerSpine ⟨i.val-k-1, _⟩ = lowerSpine ⟨i.val-(k+1), _⟩
    congr 1

private theorem lowerSize_le (j : Fin 5) : lowerSize j ≤ 4 := by
  fin_cases j <;> decide

private theorem lowerCopies_tail {w : List LowerSite} (i : Fin (tailSites w).length)
    (hi : w.length ≤ i.val) (j : Fin 5) : lowerCopies ((tailSites w).get i) j = 0 := by
  have hs : (tailSites w).get i = (0,0,0,0,0) := by
    change (w ++ List.replicate 5 (0,0,0,0,0))[i.val] = _
    rw [List.getElem_append_right hi, List.getElem_replicate]
  rw [hs]
  fin_cases j <;> rfl

private theorem lowerTip_unique {w : List LowerSite} (x : LowerVertex w) :
    lowerDepth x ≤ w.length+4 ∧ (lowerDepth x = w.length+4 → x = lowerTip w) := by
  obtain ⟨i, _ | ⟨j,k,t⟩⟩ := x
  · have hi := i.isLt
    simp only [tailSites, List.length_append, List.length_replicate] at hi
    change i.val ≤ w.length+4 ∧ _
    refine ⟨by omega, fun h => ?_⟩
    change i.val = w.length+4 at h
    have he : i = ⟨(tailSites w).length-1, by simp [tailSites]⟩ :=
      Fin.ext (by simpa [tailSites] using h)
    exact congrArg lowerSpine he
  · have hi : i.val < w.length := by
      by_contra! hn
      have E := lowerCopies_tail i hn j
      have hpos : 0 < lowerCopies ((tailSites w).get i) j := Nat.zero_lt_of_lt k.isLt
      omega
    have ht := t.isLt
    have hsz := lowerSize_le j
    change i.val + (if j = 3 ∧ t.val ≠ 0 then 2 else t.val+1) ≤ w.length+4 ∧ _
    have hlt : lowerDepth (⟨i,some ⟨j,k,t⟩⟩ : LowerVertex w) < w.length+4 := by
      simp only [lowerDepth]
      split <;> omega
    exact ⟨hlt.le, fun h => (hlt.ne h).elim⟩

private def lowerBranch {w : List LowerSite} (i : Fin (tailSites w).length)
    (j : Fin 5) (k : Fin (lowerCopies ((tailSites w).get i) j)) : LowerVertex w :=
  ⟨i, some ⟨j,k,⟨0,lowerSize_pos j⟩⟩⟩

private abbrev BranchTag (w : List LowerSite) :=
  Σ i : Fin (tailSites w).length, Σ j : Fin 5, Fin (lowerCopies ((tailSites w).get i) j)

private def tag {w : List LowerSite} (v : LowerVertex w) : Option (BranchTag w)
  := match v with
  | ⟨_, none⟩ => none
  | ⟨i, some ⟨j,k,_⟩⟩ => some ⟨i,j,k⟩

private theorem tag_parent_of_some {w : List LowerSite} {v : LowerVertex w} {b : BranchTag w}
    (h : tag (lowerParent v) = some b) : tag v = some b := by
  obtain ⟨i, _ | ⟨j,k,t⟩⟩ := v
  · simp [lowerParent, lowerSpine, tag] at h
  · by_cases ht : t.val = 0
    · simp [lowerParent, lowerSpine, tag, ht] at h
    · simpa only [lowerParent, tag, ht, if_false] using h

private theorem tag_iter {w : List LowerSite} {v : LowerVertex w} {b : BranchTag w} (t : ℕ)
    (h : tag (lowerParent^[t] v) = some b) : tag v = some b := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih (tag_parent_of_some h)

private theorem lowerBranch_reach {w : List LowerSite} {i : Fin (tailSites w).length}
    {j : Fin 5} {k : Fin (lowerCopies ((tailSites w).get i) j)} (t : Fin (lowerSize j)) :
    ∃ m, lowerParent^[m] (⟨i,some ⟨j,k,t⟩⟩ : LowerVertex w) = lowerBranch i j k := by
  induction h : t.val using Nat.strong_induction_on generalizing t with
  | h u ih =>
    by_cases ht : t.val = 0
    · have hh : t = ⟨0, lowerSize_pos j⟩ := Fin.ext ht
      exact ⟨0,by rw [hh]; rfl⟩
    let t' : Fin (lowerSize j) := ⟨if j=3 then 0 else t.val-1, by split <;> have := lowerSize_pos j <;> omega⟩
    have hlt : t'.val < u := by dsimp [t']; split <;> omega
    obtain ⟨m,hm⟩ := ih _ hlt t' rfl
    exact ⟨m+1, by rw [Function.iterate_succ_apply]; simpa only [lowerParent, ht, if_false] using hm⟩

private noncomputable def subBranchEquiv {w : List LowerSite} (i : Fin (tailSites w).length) (j : Fin 5)
    (k : Fin (lowerCopies ((tailSites w).get i) j)) :
    Fin (lowerSize j) ≃ {v : LowerVertex w // ∃ m, lowerParent^[m] v = lowerBranch i j k} := by
  refine Equiv.ofBijective (fun t => ⟨⟨i,some ⟨j,k,t⟩⟩, lowerBranch_reach t⟩) ⟨?_,?_⟩
  · intro t u h
    have hh := congrArg Subtype.val h
    simpa using hh
  · rintro ⟨⟨p, _ | ⟨j', k', t⟩⟩, m, hm⟩
    · have h := tag_iter m (congrArg tag hm)
      simp [tag] at h
    · have h := tag_iter m (congrArg tag hm)
      change some (⟨p,j',k'⟩ : BranchTag w) = some ⟨i,j,k⟩ at h
      have hh := Option.some.inj h
      cases hh
      exact ⟨t, rfl⟩

private theorem lowerBranch_fork {w : List LowerSite} (i : Fin (tailSites w).length)
    (j : Fin 5) (k : Fin (lowerCopies ((tailSites w).get i) j)) :
    (∃ u v, u ≠ v ∧ lowerParent u = lowerBranch i j k ∧ lowerParent v = lowerBranch i j k) ↔ j = 3 := by
  constructor
  · rintro ⟨u,v,huv,hu,hv⟩
    by_contra hj
    have hc (x : LowerVertex w) (hx : lowerParent x = lowerBranch i j k) :
        ∃ t : Fin (lowerSize j), t.val = 1 ∧ x = ⟨i,some ⟨j,k,t⟩⟩ := by
      have hh := tag_parent_of_some (congrArg tag hx)
      obtain ⟨i', _ | ⟨j',k',t⟩⟩ := x
      · simp [tag] at hh
      · change some (⟨i',j',k'⟩ : BranchTag w) = some ⟨i,j,k⟩ at hh
        cases Option.some.inj hh
        by_cases ht : t.val = 0
        · simp [lowerParent, lowerBranch, lowerSpine, ht] at hx
        · simp [lowerParent, lowerBranch, ht, hj] at hx
          exact ⟨t,by omega,rfl⟩
    obtain ⟨t,ht,rfl⟩ := hc u hu
    obtain ⟨t',ht',rfl⟩ := hc v hv
    have he : t = t' := Fin.ext (ht.trans ht'.symm)
    exact huv (he ▸ rfl)
  · rintro rfl
    refine ⟨⟨i,some ⟨3,k,⟨1,by decide⟩⟩⟩, ⟨i,some ⟨3,k,⟨2,by decide⟩⟩⟩, ?_, rfl,rfl⟩
    simp

private theorem lower_isom_spine {w z : List LowerSite}
    (e : lowerGraph w ≃g lowerGraph z) (he : e (lowerRoot w) = lowerRoot z) :
    ∃ h : w.length = z.length, ∀ i : Fin (tailSites w).length,
      e (lowerSpine i) = lowerSpine (finCongr (by simp [tailSites,h]) i) := by
  let R := lowerRooting w
  let S := lowerRooting z
  have hd (v : LowerVertex w) : lowerDepth (e v) = lowerDepth v := R.iso_depth S e he v
  have hdepthTip (l : List LowerSite) : lowerDepth (lowerTip l) = l.length+4 := by
    simp [lowerTip,lowerSpine,lowerDepth,tailSites]
  have hlen : w.length = z.length := by
    have h₁ := (lowerTip_unique (e (lowerTip w))).1
    have h₂ := (lowerTip_unique (e.symm (lowerTip z))).1
    rw [hd, hdepthTip] at h₁
    rw [← hd] at h₂
    change lowerDepth (e.toEquiv (e.toEquiv.symm (lowerTip z))) ≤ w.length+4 at h₂
    rw [Equiv.apply_symm_apply, hdepthTip] at h₂
    omega
  have htip : e (lowerTip w) = lowerTip z := by
    apply (lowerTip_unique _).2
    rw [hd, hdepthTip, hlen]
  refine ⟨hlen, fun i => ?_⟩
  let k := w.length + 4 - i.val
  have hi := i.isLt
  simp only [tailSites,List.length_append,List.length_replicate] at hi
  have hh := R.iso_iter S e he (lowerTip w) k
  change lowerParent^[k] (e (lowerTip w)) = e (lowerParent^[k] (lowerTip w)) at hh
  rw [htip] at hh
  unfold lowerTip at hh
  rw [lowerIter_spine, lowerIter_spine] at hh
  have h₁ : (⟨(tailSites w).length-1-k, by simp [tailSites]; omega⟩ : Fin (tailSites w).length) = i := by
    apply Fin.ext
    dsimp [k]
    simp [tailSites]
    omega
  have h₂ : (⟨(tailSites z).length-1-k, by simp [tailSites]; omega⟩ : Fin (tailSites z).length) =
      finCongr (by simp [tailSites,hlen]) i := by
    apply Fin.ext
    dsimp [k]
    simp [tailSites, ← hlen]
    omega
  rw [h₁,h₂] at hh
  exact hh.symm

private def lowerBranchKind {w : List LowerSite} (v : LowerVertex w) (j : Fin 5) : Prop :=
  Nat.card {u : LowerVertex w // ∃ k, lowerParent^[k] u = v} = lowerSize j ∧
  ((∃ u u', u ≠ u' ∧ lowerParent u = v ∧ lowerParent u' = v) ↔ j = 3)

private theorem lowerKind_branch {w : List LowerSite} (i : Fin (tailSites w).length)
    (j : Fin 5) (k : Fin (lowerCopies ((tailSites w).get i) j)) (j' : Fin 5) :
    lowerBranchKind (lowerBranch i j k) j' ↔ j' = j := by
  have hs := Nat.card_congr (subBranchEquiv i j k)
  rw [Nat.card_fin] at hs
  unfold lowerBranchKind
  rw [← hs, lowerBranch_fork]
  fin_cases j <;> fin_cases j' <;> decide

private theorem Rooting.fiber_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r : V} {s : W} (R : Rooting G r) (S : Rooting H s) (e : G ≃g H) (he : e r = s)
    (v : V) :
    Nat.card {u : V // ∃ k, R.parent^[k] u = v} =
      Nat.card {u : W // ∃ k, S.parent^[k] u = e v} := by
  apply Nat.card_congr
  apply e.toEquiv.subtypeEquiv
  intro u
  exact ⟨fun ⟨k,hk⟩ => ⟨k,(R.iso_iter S e he u k).trans (congrArg e hk)⟩,
    fun ⟨k,hk⟩ => ⟨k,e.injective ((R.iso_iter S e he u k).symm.trans hk)⟩⟩

private theorem Rooting.fork_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r : V} {s : W} (R : Rooting G r) (S : Rooting H s) (e : G ≃g H) (he : e r = s)
    (v : V) :
    (∃ u u', u ≠ u' ∧ R.parent u = v ∧ R.parent u' = v) ↔
      (∃ u u', u ≠ u' ∧ S.parent u = e v ∧ S.parent u' = e v) := by
  constructor
  · rintro ⟨u,u',hne,h₁,h₂⟩
    exact ⟨e u,e u', e.injective.ne hne, (R.iso_parent S e he u).trans (congrArg e h₁),
      (R.iso_parent S e he u').trans (congrArg e h₂)⟩
  · rintro ⟨u,u',hne,h₁,h₂⟩
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨x',rfl⟩ := e.surjective u'
    exact ⟨x,x',fun h => hne (congrArg e h),
      e.injective ((R.iso_parent S e he x).symm.trans h₁),
      e.injective ((R.iso_parent S e he x').symm.trans h₂)⟩

private abbrev LowerChoices {w : List LowerSite} (i : Fin (tailSites w).length) (j : Fin 5) :=
  {v : LowerVertex w // (tag v).isSome ∧ lowerParent v = lowerSpine i ∧ lowerBranchKind v j}

private noncomputable def lowerChoicesEquiv {w : List LowerSite}
    (i : Fin (tailSites w).length) (j : Fin 5) :
    Fin (lowerCopies ((tailSites w).get i) j) ≃ LowerChoices i j := by
  refine Equiv.ofBijective (fun k => ⟨lowerBranch i j k, rfl, rfl,
    (lowerKind_branch i j k j).2 rfl⟩) ⟨?_,?_⟩
  · intro k l h
    have hh := congrArg (fun x : LowerChoices i j => tag x.val) h
    simpa [tag,lowerBranch] using hh
  · rintro ⟨⟨i', _ | ⟨j',k,t⟩⟩,ht,hp,hj⟩
    · simp [tag] at ht
    by_cases h : t.val = 0
    · have hp' := congrArg Sigma.fst hp
      simp only [lowerParent, h, if_true, lowerSpine] at hp'
      subst i'
      have ht' : t = ⟨0,lowerSize_pos j'⟩ := Fin.ext h
      subst t
      obtain rfl := (lowerKind_branch i j' k j).1 hj
      exact ⟨k,rfl⟩
    · have hh := congrArg tag hp
      simp [lowerParent,lowerSpine,h,tag] at hh

private theorem lowerChoices_invariant {w z : List LowerSite}
    (e : lowerGraph w ≃g lowerGraph z) (he : e (lowerRoot w) = lowerRoot z)
    (hlen : w.length = z.length)
    (hsp : ∀ i : Fin (tailSites w).length, e (lowerSpine i) =
      lowerSpine (finCongr (by simp [tailSites,hlen]) i))
    (i : Fin (tailSites w).length) (j : Fin 5) :
    lowerCopies ((tailSites w).get i) j =
      lowerCopies ((tailSites z).get (finCongr (by simp [tailSites,hlen]) i)) j := by
  let R := lowerRooting w
  let S := lowerRooting z
  let ix : Fin (tailSites w).length ≃ Fin (tailSites z).length := finCongr (by simp [tailSites,hlen])
  have htag {l : List LowerSite} (v : LowerVertex l) :
      (tag v).isSome ↔ v ∉ Set.range (@lowerSpine l) := by
    obtain ⟨i, _ | ⟨j,k,t⟩⟩ := v
    · simp only [tag, Option.isSome_none, Bool.false_eq_true, false_iff, not_not]
      exact ⟨i,rfl⟩
    · simp [tag,lowerSpine]
  have htag' (v : LowerVertex w) : (tag v).isSome ↔ (tag (e v)).isSome := by
    rw [htag, htag]
    constructor
    · intro hv
      rintro ⟨i,hi⟩
      apply hv
      refine ⟨ix.symm i, e.injective ?_⟩
      rw [hsp]
      exact (congrArg lowerSpine (ix.apply_symm_apply i)).trans hi
    · intro hv
      rintro ⟨i,rfl⟩
      exact hv ⟨ix i,(hsp i).symm⟩
  have hpar (v : LowerVertex w) :
      lowerParent v = lowerSpine i ↔ lowerParent (e v) = lowerSpine (ix i) := by
    have hh := R.iso_parent S e he v
    change lowerParent (e v) = e (lowerParent v) at hh
    rw [hh, ← hsp i, e.injective.eq_iff]
  have hkind (v : LowerVertex w) : lowerBranchKind v j ↔ lowerBranchKind (e v) j := by
    have h₁ := R.fiber_iso S e he v
    have h₂ := R.fork_iso S e he v
    change Nat.card {u : LowerVertex w // ∃ k, lowerParent^[k] u = v} =
      Nat.card {u : LowerVertex z // ∃ k, lowerParent^[k] u = e v} at h₁
    change (∃ u u', u ≠ u' ∧ lowerParent u = v ∧ lowerParent u' = v) ↔
      (∃ u u', u ≠ u' ∧ lowerParent u = e v ∧ lowerParent u' = e v) at h₂
    simp only [lowerBranchKind,h₁,h₂]
  let q : LowerChoices i j ≃ LowerChoices (ix i) j := by
    apply e.toEquiv.subtypeEquiv
    intro v
    exact and_congr (htag' v) (and_congr (hpar v) (hkind v))
  simpa only [Nat.card_fin] using
    Nat.card_congr ((lowerChoicesEquiv i j).trans (q.trans (lowerChoicesEquiv (ix i) j).symm))

private theorem lowerSite_eq {x y : LowerSite} (h : ∀ j, lowerCopies x j = lowerCopies y j) :
    x = y := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  exact Prod.ext (Fin.ext h₀) (Prod.ext (Fin.ext h₁)
    (Prod.ext (Fin.ext h₂) (Prod.ext (Fin.ext h₃) (Fin.ext h₄))))

private theorem lower_word_injective {w z : List LowerSite}
    (e : lowerGraph w ≃g lowerGraph z) (he : e (lowerRoot w) = lowerRoot z) : w = z := by
  obtain ⟨hlen,hsp⟩ := lower_isom_spine e he
  apply List.ext_get hlen
  intro i hi hi'
  let ix : Fin (tailSites w).length := ⟨i, by simp [tailSites]; omega⟩
  have hC := lowerChoices_invariant e he hlen hsp ix
  apply lowerSite_eq
  intro j
  have hh := hC j
  have hwi : i < (w ++ List.replicate 5 (0,0,0,0,0)).length := by simp; omega
  have hzi : i < (z ++ List.replicate 5 (0,0,0,0,0)).length := by simp; omega
  change lowerCopies ((w ++ List.replicate 5 (0,0,0,0,0))[i]'hwi) j =
      lowerCopies ((z ++ List.replicate 5 (0,0,0,0,0))[i]'hzi) j at hh
  change lowerCopies w[i] j = lowerCopies z[i] j
  simpa only [List.getElem_append_left hi,List.getElem_append_left hi'] using hh

private abbrev GoodClasses (n : ℕ) :=
  ↥{S : Set (SimpleGraph (Fin n)) |
    ∃ G : SimpleGraph (Fin n), G.IsTree ∧ Good G ∧ S = isoClass G}

private abbrev TreeClasses (n : ℕ) :=
  ↥{S : Set (SimpleGraph (Fin n)) |
    ∃ G : SimpleGraph (Fin n), G.IsTree ∧ S = isoClass G}

private theorem good_count_bound : ∃ C : ℝ, ∀ᶠ n in atTop,
    (a n : ℝ) * (5 / 12 : ℝ) ^ n ≤ C := by
  refine ⟨100, Eventually.of_forall fun n => ?_⟩
  have h (S : GoodClasses n) : ∃ (w : List UpperSite) (hp : 0 < w.length),
      listCost upperCost w = n ∧ ∃ G : SimpleGraph (Fin n),
        S.val = isoClass G ∧ Nonempty (upperGraph w hp ≃g G) := by
    obtain ⟨G,hG,hgood,hS⟩ := S.property
    obtain ⟨w,hw,hn,e⟩ := encode_upper hG hgood
    exact ⟨w,hw,hn,G,hS,e⟩
  choose f fp fw FG fiso using h
  apply upper_bound_from_encoding n f _ fw
  intro S T heq
  obtain ⟨hs,⟨e⟩⟩ := fiso S
  obtain ⟨ht,⟨e'⟩⟩ := fiso T
  have htrans (w w' : List UpperSite) (hw : 0 < w.length) (hw' : 0 < w'.length)
      (hh : w = w') : Nonempty (upperGraph w hw ≃g upperGraph w' hw') := by
    subst w'
    exact ⟨SimpleGraph.Iso.refl⟩
  obtain ⟨ee⟩ := htrans _ _ _ _ heq
  exact Subtype.ext (hs.trans ((isoClass_eq_of_iso (e.symm.trans (ee.trans e'))).trans ht.symm))

private noncomputable def treeRepresentative {n : ℕ} (s : TreeClasses n) : SimpleGraph (Fin n) :=
  s.property.choose

private theorem treeRepresentative_class {n : ℕ} (s : TreeClasses n) :
    s.val = isoClass (treeRepresentative s) := s.property.choose_spec.2

/-- Forgetting the root identifies at most as many rooted trees as there are vertices. -/
private theorem lower_word_count (n : ℕ) (hn : 5 ≤ n) :
    Nat.card (WeightSlice lowerCost (n-5)) ≤ numTrees n * n := by
  let W := WeightSlice lowerCost (n-5)
  let label (w : W) : LowerVertex w.val ≃ Fin n :=
    (Finite.equivFin _).trans (finCongr (by rw [lowerVertex_card, w.property]; omega))
  let graph (w : W) : SimpleGraph (Fin n) := (lowerGraph w.val).comap (label w).symm
  let iso (w : W) : lowerGraph w.val ≃g graph w :=
    {toEquiv := label w
     map_rel_iff' := by intro u v; simp [graph] }
  let cl (w : W) : TreeClasses n :=
    ⟨isoClass (graph w), ⟨graph w, (iso w).isTree_iff.mp (lowerRooting w.val).isTree, rfl⟩⟩
  let toRep (w : W) : graph w ≃g treeRepresentative (cl w) :=
    (iso_of_isoClass_eq (treeRepresentative_class (cl w))).some
  let key (w : W) : TreeClasses n × Fin n :=
    (cl w, (toRep w) (iso w (lowerRoot w.val)))
  have hi : Function.Injective key := by
    intro w z h
    have hcl : cl w = cl z := congrArg Prod.fst h
    have hroot : toRep w (iso w (lowerRoot w.val)) = toRep z (iso z (lowerRoot z.val)) :=
      congrArg Prod.snd h
    let transport {G H : SimpleGraph (Fin n)} (h : G = H) : G ≃g H := by
      subst H
      exact SimpleGraph.Iso.refl
    have transport_apply {G H : SimpleGraph (Fin n)} (h : G = H) (v : Fin n) :
        transport h v = v := by
      subst H
      rfl
    let mid := transport (congrArg treeRepresentative hcl)
    let e := ((iso w).trans (toRep w)).trans (mid.trans ((toRep z).symm.trans (iso z).symm))
    have hmid (v : Fin n) : mid v = v := transport_apply _ v
    have he : e (lowerRoot w.val) = lowerRoot z.val := by
      change (iso z).symm ((toRep z).symm (mid (toRep w (iso w (lowerRoot w.val))))) = _
      rw [hmid, hroot]
      simp
    exact Subtype.ext (lower_word_injective e he)
  calc
    Nat.card W ≤ Nat.card (TreeClasses n × Fin n) := Nat.card_le_card_of_injective key hi
    _ = Nat.card (TreeClasses n) * n := by rw [Nat.card_prod, Nat.card_fin]
    _ = numTrees n * n := rfl

private theorem tree_count_bound : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    c ≤ (numTrees n : ℝ) * (83 / 200 : ℝ) ^ n * (n : ℝ) := by
  let p : ℝ := 83 / 200
  refine ⟨p^27, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (5 : ℕ)] with n hn
  have h := lower_weightSlice lowerCost (0,0,0,0,0) (by decide)
    (show 0 < p by norm_num [p]) (show p ≤ 1 by norm_num [p])
    lowerCost_max lower_mass (n-5)
  have hc := lower_word_count n hn
  have hp : p ^ (n-5) * p ^ 5 = p ^ n := by rw [←pow_add, Nat.sub_add_cancel hn]
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ p ^ 5 by positivity)
  rw [mul_assoc, hp, ← pow_add] at h'
  apply h'.trans
  have ht : (Nat.card (WeightSlice lowerCost (n-5)) : ℝ) ≤ (numTrees n : ℝ) * (n : ℝ) := by
    exact_mod_cast hc
  simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right ht (show 0 ≤ p^n by positivity)

end OMA.A359064

theorem OMA.solution : type_of% @OMA.S_oeis_a359064.main := by
  obtain ⟨C, hC⟩ := OMA.A359064.good_count_bound
  obtain ⟨c, hc, hl⟩ := OMA.A359064.tree_count_bound
  exact OMA.A359064.count_squeeze (by norm_num) (by norm_num) hc hC hl
