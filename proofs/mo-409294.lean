import OMAStatements.S_mo_409294

/-!
# Reconstruction from one column

Source: https://mathoverflow.net/questions/409294
Credit: @Cameron-Lyons

The key operator is u = z⁻¹v in the p-corner. The column equation is
equivalent to d(u) = r(u) l(u). Amplify u by summing wᵢ u wᵢ* strictly.
Uniform boundedness follows from orthogonal supports after taking the
square of the norm. The two limits on the underlying algebra give a
double centralizer b. Test its comultiplication on each column. Then
y = b⁻¹ and x = z b are the required factors. Commutation on disjoint
legs is proved in matrix coefficients from commutation in the pq corner.
-/

namespace TensorTest
open OMA.S_mo_409294 Filter Topology
open scoped MultiplierAlgebra
noncomputable section
universe u v w z

section
variable {I : Type*} {J : Type*} {D : Type*} [NonUnitalCStarAlgebra D]
variable {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]

/-- The truncations of the diagonal amplification of a corner element. -/
def piece (w : I → B) (u : B) (s : Finset I) : B :=
  ∑ i ∈ s, w i * u * star (w i)

variable {p u v : B} {w : I → B} {s t : Finset I}

theorem adj_piece (w : I → B) (u : B) (s : Finset I) :
    star (piece w u s) = piece w (star u) s := by
  simp only [piece, star_sum, star_mul, star_star, mul_assoc]

theorem on_column (h : column p w) (hu : u * p = u) {i : I} (hi : i ∈ s) :
    piece w u s * w i = w i * u := by
  unfold piece
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
  · rw [mul_assoc, h.2.1, mul_assoc, hu]
  · intro j _ hj
    rw [mul_assoc, h.2.2.1 j i hj, mul_zero]

theorem nest (h : column p w) (hu : u * p = u) (v : B) (hs : s ⊆ t) :
    piece w u t * piece w v s = piece w (u * v) s := by
  change piece w u t * (∑ i ∈ s, w i * v * star (w i)) =
    ∑ i ∈ s, w i * (u * v) * star (w i)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [← mul_assoc, ← mul_assoc, on_column h hu (hs hi), mul_assoc (w i) u]

theorem on_proj (h : column p w) (s : Finset I) : piece w p s = ranges w s := by
  simp only [piece, h.1, ranges]

theorem adj_ranges (w : I → B) (s : Finset I) : star (ranges w s) = ranges w s := by
  simp only [ranges, star_sum, star_mul, star_star]

theorem nest_r (h : column p w) (hu : u * p = u) (hs : s ⊆ t) :
    piece w u t * ranges w s = piece w u s := by
  rw [← on_proj h, nest h hu p hs, hu]

theorem nest_l (h : column p w) (hu : star u * p = star u) (hs : s ⊆ t) :
    ranges w s * piece w u t = piece w u s := by
  have e := congrArg star (nest_r h hu hs)
  simpa only [star_mul, adj_ranges, adj_piece, star_star] using e


/-- Orthogonality controls the norm independently of the cardinality of s. -/
theorem piece_bound (h : column p w) (hu : star u * p = star u) (s : Finset I) :
    ‖piece w u s‖ ≤ ‖u‖ := by
  have hp : ‖p‖ ≤ 1 := IsStarProjection.norm_le p ⟨h.2.2.2.2, h.2.2.2.1⟩
  have hw (i : I) : ‖w i‖ ≤ 1 := by
    have e := CStarRing.norm_mul_self_le (w i)
    rw [h.2.1 i] at e
    nlinarith
  let a (i : I) := w i * (star u * u) * star (w i)
  have ha (i : I) (_ : i ∈ s) : IsSelfAdjoint (a i) := by
    unfold IsSelfAdjoint
    simp only [a, star_mul, star_star, mul_assoc]
  have ho : Pairwise (fun i j => a i * a j = 0) := by
    intro i j hij
    unfold a
    rw [mul_assoc, ← mul_assoc (star (w i)), ← mul_assoc (star (w i)),
      h.2.2.1 i j hij, zero_mul, zero_mul, mul_zero]
  have hb : ‖piece w (star u * u) s‖₊ ≤ ‖star u * u‖₊ := by
    change ‖∑ i ∈ s, a i‖₊ ≤ _
    rw [IsSelfAdjoint.nnnorm_sum_eq_sup s ha ho]
    apply Finset.sup_le
    intro i _
    change ‖w i * (star u * u) * star (w i)‖ ≤ ‖star u * u‖
    calc
      _ ≤ ‖w i * (star u * u)‖ * ‖star (w i)‖ := norm_mul_le _ _
      _ ≤ (‖w i‖ * ‖star u * u‖) * ‖star (w i)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖star u * u‖) * 1 := by
        rw [norm_star]
        gcongr <;> exact hw i
      _ = _ := by rw [one_mul, mul_one]
  have e := CStarRing.norm_mul_self_le (piece w u s)
  rw [adj_piece, nest h hu u (show s ⊆ s from fun _ b => b)] at e
  have hs : ‖piece w u s‖ * ‖piece w u s‖ ≤ ‖star u * u‖ := e.trans hb
  rw [CStarRing.norm_star_mul_self] at hs
  nlinarith [norm_nonneg u]

end

section
/-- Uniformly bounded compatible maps on an increasing family of ranges whose
projections converge pointwise to the identity have a strong limit. -/
theorem strong_limit {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (U V : Finset I → X →L[ℂ] X)
    (hv : ∀ a, Tendsto (fun s => V s a) atTop (𝓝 a))
    {M : ℝ} (hm : 0 < M) (hu : ∀ s, ‖U s‖ ≤ M)
    (hs : ∀ s t, s ⊆ t → ∀ a, U t (V s a) = U s a) :
    ∃ L : X →L[ℂ] X, ∀ a, Tendsto (fun s => U s a) atTop (𝓝 (L a)) := by
  classical
  have cv (a : X) : ∃ x, Tendsto (fun s => U s a) atTop (𝓝 x) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨s, hs'⟩ := (Metric.tendsto_nhds.mp (hv a) ((ε / 2) / M)
      (div_pos (half_pos hε) hm)).exists
    have small (t : Finset I) (ht : t ≥ s) : dist (U t a) (U s a) < ε / 2 := by
      rw [← hs s t ht a, dist_eq_norm, ← map_sub]
      apply lt_of_le_of_lt ((U t).le_of_opNorm_le (hu t) _)
      rw [mul_comm, ← lt_div_iff₀ hm, ← dist_eq_norm, dist_comm]
      exact hs'
    refine ⟨s, ?_⟩
    intro t ht r hr
    apply lt_of_le_of_lt (dist_triangle _ (U s a) _)
    rw [dist_comm (U s a)]
    exact add_halves ε ▸ add_lt_add (small t ht) (small r hr)
  choose L hL using cv
  let F : X →ₗ[ℂ] X := {
    toFun := L
    map_add' := by
      intro a b
      apply tendsto_nhds_unique (hL (a + b))
      simpa only [map_add] using (hL a).add (hL b)
    map_smul' := by
      intro c a
      apply tendsto_nhds_unique (hL (c • a))
      simpa only [map_smul, RingHom.id_apply] using (hL a).const_smul c }
  have bound (a : X) : ‖F a‖ ≤ M * ‖a‖ :=
    le_of_tendsto (hL a).norm (Eventually.of_forall fun t => (U t).le_of_opNorm_le (hu t) a)
  exact ⟨F.mkContinuous M bound, hL⟩

end

section
variable {I : Type*} {J : Type*} {D E : Type*}
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]
variable {p u v x y z : 𝓜(ℂ, D)} {w : I → 𝓜(ℂ, D)} {f : J → 𝓜(ℂ, D)}
  {d l r : 𝓜(ℂ, D) →⋆ₐ[ℂ] 𝓜(ℂ, E)}

theorem by_left (h : ∀ a, x.fst a = y.fst a) : x = y := by
  apply sub_eq_zero.mp
  rw [← norm_eq_zero, ← DoubleCentralizer.norm_fst, DoubleCentralizer.sub_fst,
    ContinuousLinearMap.ext h, sub_self, norm_zero]

theorem separate (hw : total w) (hh : ∀ i, x * w i = y * w i) : x = y := by
  have hp (s : Finset I) : x * ranges w s = y * ranges w s := by
    simp only [ranges, Finset.mul_sum, ← mul_assoc, hh]
  apply by_left
  intro a
  apply tendsto_nhds_unique ((x.fst.continuous.tendsto a).comp (hw a).1)
  have ey := (y.fst.continuous.tendsto a).comp (hw a).1
  apply ey.congr'
  filter_upwards with s
  exact congrArg (fun m : 𝓜(ℂ, D) => m.fst a) (hp s).symm

/-- Strict convergence as a double centralizer, without any norm
convergence requirement on the series in the multiplier algebra. -/
theorem strict_sum (h : column p w) (hw : total w)
    (hu : u * p = u) (hu' : star u * p = star u) :
    ∃ b : 𝓜(ℂ, D), (∀ i, b * w i = w i * u) ∧
      ∀ i, star b * w i = w i * star u := by
  classical
  have hm : 0 < ‖u‖ + 1 := by positivity
  have bound (s : Finset I) : ‖piece w u s‖ ≤ ‖u‖ + 1 :=
    le_trans (piece_bound h hu' s) (le_add_of_nonneg_right zero_le_one)
  obtain ⟨L, hL⟩ := strong_limit (fun s => (piece w u s).fst)
    (fun s => (ranges w s).fst) (fun a => (hw a).1)
    hm (fun s => by rw [DoubleCentralizer.norm_fst]; exact bound s)
    (fun _ _ hs a => congrArg (fun m : 𝓜(ℂ, D) => m.fst a) (nest_r h hu hs))
  obtain ⟨R, hR⟩ := strong_limit (fun s => (piece w u s).snd)
    (fun s => (ranges w s).snd) (fun a => (hw a).2)
    hm (fun s => by rw [DoubleCentralizer.norm_snd]; exact bound s)
    (fun _ _ hs a => congrArg (fun m : 𝓜(ℂ, D) => m.snd a) (nest_l h hu' hs))
  have compat (a c : D) : R a * c = a * L c := by
    apply tendsto_nhds_unique ((hR a).mul tendsto_const_nhds)
    apply (tendsto_const_nhds.mul (hL c)).congr'
    filter_upwards with s
    exact ((piece w u s).central a c).symm
  let b : 𝓜(ℂ, D) := ⟨(L, R), compat⟩
  refine ⟨b, ?_, ?_⟩
  · intro i
    apply by_left
    intro a
    apply tendsto_nhds_unique (hL ((w i).fst a))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset I)] with s hs
    have hi : i ∈ s := hs (Finset.mem_singleton_self _)
    exact congrArg (fun m : 𝓜(ℂ, D) => m.fst a) (on_column h hu hi).symm
  · intro i
    apply by_left
    intro a
    apply tendsto_nhds_unique (hR (star ((w i).fst a))).star
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset I)] with s hs
    have hi : i ∈ s := hs (Finset.mem_singleton_self _)
    have ha : star (piece w u s) * w i = w i * star u := by
      rw [adj_piece, on_column h hu' hi]
    exact congrArg (fun m : 𝓜(ℂ, D) => m.fst a) ha.symm

end

section
variable {I J : Type*} {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
variable {p q u v x y z xi yi zi a b : B} {w : I → B} {f : J → B}
  {d l r : B →⋆ₐ[ℂ] C} {k : Bool}

theorem undo (h : a * b = 1) (x : B) : a * (b * x) = x := by
  rw [← mul_assoc, h, one_mul]

theorem cancelL (h : a * b = 1) (e : b * x = b * y) : x = y := by
  rw [← undo h x, e, undo h]

theorem cancelR (h : a * b = 1) (e : x * a = y * a) : x = y := by
  simpa only [mul_assoc, h, mul_one] using congrArg (· * b) e

theorem mapped (m : B →⋆ₐ[ℂ] C) (h : a * b = 1) : m a * m b = 1 := by
  rw [← map_mul, h, map_one]

theorem swap_inv (h : xi * x = 1 ∧ x * xi = 1) (e : Commute x a) : Commute xi a := by
  apply cancelL h.1
  rw [← mul_assoc, h.2, one_mul, e.left_comm, h.2, mul_one]

theorem away_inv (h : xi * x = 1 ∧ x * xi = 1) (hx : away f x) : away f xi :=
  fun j => ⟨swap_inv h (hx j).1, swap_inv h (hx j).2⟩

theorem away_prod (hx : away f x) (hy : away f y) : away f (x * y) :=
  fun j => ⟨(hx j).1.mul_left (hy j).1, (hx j).2.mul_left (hy j).2⟩

theorem away_adj (hx : away f x) : away f (star x) :=
  fun j => ⟨(hx j).2.star_left, (hx j).1.star_star⟩

theorem away_flip (h : ∀ i, away f (w i)) (j : J) : away w (f j) :=
  fun i => ⟨(h i j).1.symm, (h i j).2.star_left.symm⟩

theorem inverse_rep (hx : rep k d l r x xi) : d xi = r xi * l xi := by
  apply cancelL (mapped d hx.1.1)
  rw [← map_mul, hx.1.2, map_one, hx.2.2, mul_assoc,
    undo (mapped r hx.1.2), mapped l hx.1.2]

theorem inv_order (hx : rep k d l r x xi) (hy : rep k d l r y yi)
    (hz : rep k d l r z zi) (he : z = x * y) : zi = yi * xi := by
  apply left_inv_eq_right_inv hz.1.1
  rw [he, mul_assoc, undo hy.1.2, hx.1.2]

end

section
variable {I J : Type*} {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
variable {p q u v x y z xi yi zi a b : B} {w : I → B} {f : J → B}
  {d l r : B →⋆ₐ[ℂ] C} {k : Bool}

theorem block_support (h : column p w) (x : B) (i j : I) :
    p * (star (w i) * x * w j) = star (w i) * x * w j ∧
    star (w i) * x * w j * p = star (w i) * x * w j := by
  have e := congrArg star (h.1 i)
  rw [star_mul, h.2.2.2.1] at e
  constructor
  · rw [← mul_assoc, ← mul_assoc, e]
  · rw [mul_assoc, h.1]

theorem compress (ha : p * a = a ∧ a * p = a) (hc : Commute a q) (hq : q * q = q) :
    p * q * a * (p * q) = a * q := by
  rw [hc.symm.right_comm, ha.1, ← mul_assoc, hc.eq, mul_assoc q a p, ha.2,
    ← hc.eq, mul_assoc, hq]

theorem remove_proj (ha : a * p = a) (hb : q * b = b) (hpq : Commute p q)
    (hp : r p = l p) (hq : r q = l q) :
    r (a * q) * l (p * b) = r a * l b := by
  rw [map_mul, map_mul, ← hp, ← mul_assoc, ← map_mul, ← map_mul, hpq.symm.right_comm,
    ha, map_mul, hq, mul_assoc, ← map_mul, hb]

theorem corner_commutes (hp : p * p = p) (hq : q * q = q) (hpq : Commute p q)
    (ep : r p = l p) (eq : r q = l q)
    (hc : ∀ a b, Commute (r (p * q * a * (p * q))) (l (p * q * b * (p * q))))
    (ha : p * a = a ∧ a * p = a) (hb : q * b = b ∧ b * q = b)
    (ea : Commute a q) (eb : Commute b p) : Commute (r a) (l b) := by
  have h := (hc a b).eq
  have h' : p * q * b * (p * q) = b * p := by
    rw [hpq.eq, compress hb eb hp]
  rw [compress ha ea hq, h'] at h
  change r a * l b = l b * r a
  rw [← remove_proj ha.2 hb.1 hpq ep eq, ← remove_proj hb.2 ha.1 hpq.symm eq.symm ep.symm,
    ← eb.eq, ← ea.eq]
  exact h

theorem block_mul {i j m n : B}
    (hx : Commute x j) (hy : Commute y m) (hj : Commute j m) :
    i * (j * (x * y * (m * n))) = (i * x * m) * (j * y * n) := by
  simp only [mul_assoc]
  rw [hx.symm.left_comm, hy.left_comm, hj.left_comm]

end

section
variable {I : Type*} {J : Type*} {D E : Type*}
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]
variable {p q u v x y z xi yi zi a b : 𝓜(ℂ, D)} {w : I → 𝓜(ℂ, D)} {f : J → 𝓜(ℂ, D)}
  {d l r : 𝓜(ℂ, D) →⋆ₐ[ℂ] 𝓜(ℂ, E)}
variable {k : Bool}

theorem left_separate (hw : total w) (hh : ∀ i, star (w i) * x = star (w i) * y) :
    x = y := by
  apply star_injective
  apply separate hw
  intro i
  simpa only [star_mul, star_star] using congrArg star (hh i)

theorem test_blocks (hw : total w) (hf : total f)
    (h : ∀ i j m n, star (w i) * (star (f j) * (x * (w m * f n))) =
      star (w i) * (star (f j) * (y * (w m * f n)))) : x = y := by
  apply separate hw
  intro m
  apply separate hf
  intro n
  rw [mul_assoc, mul_assoc y]
  apply left_separate hf
  intro j
  apply left_separate hw
  exact fun i => h i j m n

theorem away_of_column (hw : leg d l r p w) (e : ∀ i, Commute x (w i)) :
    away w x := by
  obtain ⟨o, ho⟩ := hw.2.1
  have hp : Commute x p := ho ▸ e o
  intro i
  refine ⟨e i, ?_⟩
  apply separate hw.2.2.1
  intro j
  rw [mul_assoc, mul_assoc, (e j).eq, ← mul_assoc (star (w i))]
  by_cases hij : i = j
  · subst j
    rw [hw.1.2.1, hp.eq]
  · rw [hw.1.2.2.1 i j hij, mul_zero, zero_mul]

theorem leg_base (hw : leg d l r p w) : d p = l p ∧ d p = r p := by
  obtain ⟨o, ho⟩ := hw.2.1
  rw [← ho]
  exact ⟨hw.2.2.2.2.1 o, hw.2.2.2.2.2 o⟩

theorem block_map (m : 𝓜(ℂ, D) →⋆ₐ[ℂ] 𝓜(ℂ, E))
    (e : ∀ i, d (w i) = m (w i)) (x : 𝓜(ℂ, D)) (i n : I) :
    star (d (w i)) * m x * d (w n) = m (star (w i) * x * w n) := by
  rw [e, e, map_mul, map_mul, map_star]

/-- Commutation on disjoint legs, deduced from the scalar corner relation. -/
theorem disjoint (H : layout d l r p q w f) (hx : away f x) (hy : away w y) :
    Commute (r x) (l y) := by
  obtain ⟨hw, hf, h0, hc⟩ := H
  obtain ⟨o, ho⟩ := hw.2.1
  obtain ⟨e, he⟩ := hf.2.1
  have hpq : Commute p q := by rw [← ho, ← he]; exact (h0 o e).1
  have ep := (leg_base hw).2.symm.trans (leg_base hw).1
  have eq := (leg_base hf).2.symm.trans (leg_base hf).1
  apply test_blocks hw.2.2.2.1 hf.2.2.2.1
  intro i j m n
  have hA := away_prod (away_prod (away_adj (h0 i)) hx) (h0 m)
  have hB := away_prod (away_prod (away_adj (away_flip h0 j)) hy) (away_flip h0 n)
  have ea := (hA e).1
  have eb := (hB o).1
  rw [he] at ea
  rw [ho] at eb
  have hb := corner_commutes hw.1.2.2.2.2 hf.1.2.2.2.2 hpq ep eq hc
    (block_support hw.1 x i m) (block_support hf.1 y j n) ea eb
  have hxf : Commute (r x) (star (d (f j))) := by
    rw [hf.2.2.2.2.2, ← map_star]
    exact (hx j).2.map r
  have hyw : Commute (l y) (d (w m)) := by
    rw [hw.2.2.2.2.1]
    exact (hy m).1.map l
  have hfj : Commute (star (d (f j))) (d (w m)) := by
    rw [← map_star]
    exact (h0 m j).2.symm.map d
  have hwi : Commute (star (d (w i))) (d (f n)) := by
    rw [← map_star]
    exact (h0 i n).2.star_left.map d
  have hleft := ((h0 i j).1.map d).star_star
  have hright := (h0 m n).1.map d
  change star (d (w i)) * (star (d (f j)) * (r x * l y * (d (w m) * d (f n)))) =
    star (d (w i)) * (star (d (f j)) * (l y * r x * (d (w m) * d (f n))))
  rw [block_mul hxf hyw hfj, hleft.left_comm, hright.eq]
  have hy' : Commute (l y) (star (d (w i))) := by
    rw [hw.2.2.2.2.1, ← map_star]
    exact (hy i).2.map l
  have hx' : Commute (r x) (d (f n)) := by
    rw [hf.2.2.2.2.2]
    exact (hx n).1.map r
  rw [block_mul hy' hx' hwi, block_map r hw.2.2.2.2.2, block_map l hf.2.2.2.2.1]
  exact hb.eq

end

section
variable {I : Type*} {J : Type*} {D E : Type*}
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]
variable {p q u v x y z xi yi zi a b : 𝓜(ℂ, D)} {w : I → 𝓜(ℂ, D)} {f : J → 𝓜(ℂ, D)}
  {d l r : 𝓜(ℂ, D) →⋆ₐ[ℂ] 𝓜(ℂ, E)}
variable {k : Bool}

theorem intertwines (hx : rep k d l r x xi) (hy : away w y) (he : z = x * y) (i : I) :
    z * w i = x * w i * xi * z := by
  rw [he, mul_assoc x y, (hy i).1.eq, mul_assoc _ xi, undo hx.1.1, mul_assoc]

theorem conj_eq (hz : rep k d l r z zi) (hx : rep k d l r x xi)
    (hy : away w y) (he : z = x * y) (i : I) :
    z * w i * zi = x * w i * xi := by
  rw [intertwines hx hy he, mul_assoc, hz.1.2, mul_one]

theorem factor_columns (hw : column p w) (hz : rep k d l r z zi)
    (ht : tensor k d l r w f z x y) (hv : x * p = v) (i : I) :
    x * w i = (z * w i * zi) * v := by
  obtain ⟨_, hy, ⟨xi,hx⟩, _, he⟩ := ht
  rw [conj_eq hz hx hy he, ← hv, mul_assoc _ xi, undo hx.1.1, mul_assoc, hw.1]

theorem second_rep (H : layout d l r p q w f) (hz : rep k d l r z zi)
    (hx : rep k d l r x xi) (ex : away f x) (ey : away w y) (he : z = x * y) :
    rep k d l r y (zi * x) := by
  have e : xi * z = y := by rw [he, undo hx.1.1]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [mul_assoc, ← he, hz.1.1]
  · rw [← e, mul_assoc, undo hz.1.2, hx.1.1]
  · intro h
    rw [← e, star_mul, hz.2.1 h, hx.2.1 h, star_star]
  · apply cancelL (mapped d hx.1.1)
    rw [← map_mul, ← he, hz.2.2, he, map_mul, map_mul, hx.2.2]
    simp only [mul_assoc]
    rw [(disjoint H ex ey).left_comm]

theorem given_first (H : layout d l r p q w f) (hz : rep k d l r z zi)
    (hx : rep k d l r x xi) (ex : away f x) :
    (∃ y, tensor k d l r w f z x y) ↔ ∀ i, z * w i = x * w i * xi * z := by
  constructor
  · rintro ⟨y, _, ey, _, _, he⟩
    exact intertwines hx ey he
  · intro h
    have ey : away w (xi * z) := by
      apply away_of_column H.1
      intro i
      change xi * z * w i = w i * (xi * z)
      rw [mul_assoc, h]
      simp only [mul_assoc, undo hx.1.1]
    have he := (undo hx.1.2 z).symm
    exact ⟨xi * z, ex, ey, ⟨xi, hx⟩, ⟨_, second_rep H hz hx ex ey he⟩, he⟩

theorem given_both (hw : leg d l r p w) (hx : rep k d l r x xi) (ey : away w y) :
    z = x * y ↔ (∀ i, z * w i = x * w i * xi * z) ∧ z * p = x * p * y := by
  obtain ⟨o, ho⟩ := hw.2.1
  have hp : Commute y p := by rw [← ho]; exact (ey o).1
  constructor
  · intro he
    refine ⟨intertwines hx ey he, ?_⟩
    rw [he, mul_assoc, hp.eq, mul_assoc]
  · rintro ⟨h, hv⟩
    apply separate hw.2.2.1
    intro i
    have eqp : xi * z * p = p * y := by
      rw [mul_assoc, hv, mul_assoc, undo hx.1.1]
    have ht' : Commute (xi * z) p := by
      rw [← ho]
      change xi * z * w o = w o * (xi * z)
      rw [mul_assoc, h]
      simp only [mul_assoc, undo hx.1.1]
    rw [h, mul_assoc _ xi, mul_assoc x, mul_assoc x y, (ey i).1.eq]
    have hwi := hw.1.1 i
    have em : w i * (xi * z) = w i * y := by
      calc
        _ = w i * (p * (xi * z)) := by rw [← mul_assoc (w i) p, hwi]
        _ = _ := by rw [← ht'.eq, eqp, ← mul_assoc, hwi]
    rw [em]

end

section
variable {I : Type*} {J : Type*} {D E : Type*}
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]
variable {p q u v x y z xi yi zi a b : 𝓜(ℂ, D)} {w : I → 𝓜(ℂ, D)} {f : J → 𝓜(ℂ, D)}
  {d l r : 𝓜(ℂ, D) →⋆ₐ[ℂ] 𝓜(ℂ, E)}
variable {k : Bool}

theorem pivot_equation (hz : rep k d l r z zi) :
    d v = l z * r v * l (zi * v) ↔ d (zi * v) = r (zi * v) * l (zi * v) := by
  have e : d z * (r (zi * v) * l (zi * v)) = l z * r v * l (zi * v) := by
    rw [hz.2.2, ← mul_assoc, mul_assoc (l z), ← map_mul r, undo hz.1.2]
  constructor
  · intro h
    apply cancelL (mapped d hz.1.1)
    rw [e, ← map_mul d, undo hz.1.2, h]
  · intro h
    rw [← e, ← h, ← map_mul, undo hz.1.2]

theorem necessary (H : layout d l r p q w f) (hz : rep k d l r z zi)
    (ht : tensor k d l r w f z x y) :
    (∀ i, away f (z * w i * zi)) ∧ pivot k d l r f p z zi (x * p) := by
  obtain ⟨ex, ey, ⟨xi,hx⟩, ⟨yi,hy⟩, he⟩ := ht
  obtain ⟨o, ho⟩ := H.1.2.1
  have ep : away f p := by rw [← ho]; exact H.2.2.1 o
  have pp := H.1.1.2.2.2.2
  have cs : Commute yi p := by rw [← ho]; exact (away_inv hy.1 ey o).1
  have e : zi * (x * p) = yi * p := by
    rw [inv_order hx hy hz he, mul_assoc, undo hx.1.1]
  refine ⟨?_, away_prod ex ep, ?_, ⟨p * xi, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [conj_eq hz hx ey he]
    exact away_prod (away_prod ex (H.2.2.1 i)) (away_inv hx.1 ex)
  · rw [mul_assoc, pp]
  · intro h
    rw [star_mul, H.1.1.2.2.2.1, hx.2.1 h]
  · rw [← mul_assoc, pp]
  · rw [mul_assoc, undo hx.1.1, pp]
  · have heq := conj_eq hz hx ey he o
    rw [ho] at heq
    rw [heq, ← mul_assoc, mul_assoc x p p, pp]
  · rw [pivot_equation hz, e, map_mul d, inverse_rep hy, map_mul r, map_mul l]
    have ec : Commute (r p) (l yi) := by
      rw [← (leg_base H.1).2, (leg_base H.1).1]
      exact cs.symm.map l
    rw [mul_assoc, mul_assoc, ec.left_comm, ← (leg_base H.1).1, ← (leg_base H.1).2,
      ← map_mul, pp]

/-- The pivot gives an invertible element of the p-corner with reversed
comultiplication. In the unitary convention its inverse is its adjoint. -/
theorem get_corner (hz : rep k d l r z zi) (hv : pivot k d l r f p z zi v) :
    ∃ t, (zi * v) * p = zi * v ∧ p * (zi * v) = zi * v ∧
      t * p = t ∧ p * t = t ∧ (zi * v) * t = p ∧ t * (zi * v) = p ∧
      (k = true → t = star (zi * v)) ∧ d (zi * v) = r (zi * v) * l (zi * v) := by
  obtain ⟨_, vp, ⟨a, ha, pa, av, va⟩, hd⟩ := hv
  have h1 : zi * v * (a * z) = p := by
    rw [mul_assoc, ← mul_assoc v, va, mul_assoc _ zi, hz.1.1, mul_one, undo hz.1.1]
  have h2 : a * z * (zi * v) = p := by rw [mul_assoc, undo hz.1.2, av]
  have h3 : zi * v * p = zi * v := by rw [mul_assoc, vp]
  have h4 : p * (a * z) = a * z := by rw [← mul_assoc, pa]
  refine ⟨a * z, h3, ?_, ?_, h4, h1, h2, ?_, (pivot_equation hz).mp hd⟩
  · rw [← h1, mul_assoc, h2, h3]
  · rw [← h1, ← mul_assoc, h2, h4]
  · intro h
    rw [star_mul, ha h, hz.2.1 h, star_star]

end

section
variable {I : Type*} {J : Type*} {D E : Type*}
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]
variable {p q u v x y z xi yi zi a b : 𝓜(ℂ, D)} {w : I → 𝓜(ℂ, D)} {f : J → 𝓜(ℂ, D)}
  {d l r : 𝓜(ℂ, D) →⋆ₐ[ℂ] 𝓜(ℂ, E)}
variable {k : Bool}

theorem lift_block (hw : leg d l r p w) (up : u * p = u) (pu : p * u = u) :
    ∃ b, away w b ∧ b * p = u ∧ (∀ i, b * w i = w i * u) ∧
      ∀ i, star b * w i = w i * star u := by
  have up' := congrArg star pu
  rw [star_mul, hw.1.2.2.2.1] at up'
  obtain ⟨b, hb, hb'⟩ := strict_sum hw.1 hw.2.2.1 up up'
  obtain ⟨o, ho⟩ := hw.2.1
  have bp : b * p = u := by rw [← ho, hb, ho, pu]
  have pb : p * b = u := by
    have e := congrArg star (hb' o)
    rw [star_mul, ho, hw.1.2.2.2.1, star_star, star_mul, star_star, hw.1.2.2.2.1, up] at e
    exact e
  refine ⟨b, away_of_column hw ?_, bp, hb, hb'⟩
  intro i
  change b * w i = w i * b
  rw [hb, ← pb, ← mul_assoc, hw.1.1]

theorem lift_product (hw : leg d l r p w)
    (hb : ∀ i, b * w i = w i * u) (ha : ∀ i, a * w i = w i * v) (e : u * v = p) :
    b * a = 1 := by
  apply separate hw.2.2.1
  intro i
  rw [mul_assoc, ha, ← mul_assoc, hb, mul_assoc, e, hw.1.1, one_mul]

theorem lift_delta (hw : leg d l r p w) (hb : ∀ i, b * w i = w i * u)
    (hd : d u = r u * l u) : d b = r b * l b := by
  apply separate hw.2.2.2.1
  intro i
  change d b * d (w i) = r b * l b * d (w i)
  have hl : l b * d (w i) = d (w i) * l u := by
    rw [hw.2.2.2.2.1, ← map_mul, hb, map_mul]
  have hr : r b * d (w i) = d (w i) * r u := by
    rw [hw.2.2.2.2.2, ← map_mul, hb, map_mul]
  rw [← map_mul, hb, map_mul, hd, mul_assoc (r b), hl, ← mul_assoc (r b), hr, mul_assoc]

theorem lift_factor (hw : leg d l r p w) (hz : rep k d l r z zi)
    (hv : pivot k d l r f p z zi v) :
    ∃ y b, rep k d l r y b ∧ away w y ∧ away w b ∧ d b = r b * l b ∧
      b * p = zi * v ∧ ∀ i, b * w i = w i * (zi * v) := by
  obtain ⟨t, up, pu, tp, pt, ut, tu, ht, hd⟩ := get_corner hz hv
  obtain ⟨b, eb, bp, hb, hb'⟩ := lift_block hw up pu
  obtain ⟨y, ey, _, hy, _⟩ := lift_block hw tp pt
  have hby := lift_product hw hb hy ut
  have hyb := lift_product hw hy hb tu
  have db := lift_delta hw hb hd
  refine ⟨y, b, ⟨⟨hby, hyb⟩, ?_, ?_⟩, ey, eb, db, bp, hb⟩
  · intro h
    have e : y = star b := by
      apply separate hw.2.2.1
      intro i
      rw [hy, hb', ht h]
    rw [e, star_star]
  · apply cancelL (mapped d hyb)
    rw [← map_mul, hby, map_one, db, mul_assoc, undo (mapped l hby), mapped r hby]

end

section
variable {I : Type*} {J : Type*} {D E : Type*}
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]
variable {p q u v x y z xi yi zi a b : 𝓜(ℂ, D)} {w : I → 𝓜(ℂ, D)} {f : J → 𝓜(ℂ, D)}
  {d l r : 𝓜(ℂ, D) →⋆ₐ[ℂ] 𝓜(ℂ, E)}
variable {k : Bool}

theorem away_by_columns (hw : total w) (h : ∀ i, away f (w i))
    (hx : ∀ i, away f (x * w i)) : away f x := by
  intro j
  constructor
  · apply separate hw
    intro i
    rw [mul_assoc, (h i j).1.symm.eq, ← mul_assoc, (hx i j).1.eq, mul_assoc]
  · apply separate hw
    intro i
    rw [mul_assoc, (h i j).2.symm.eq, ← mul_assoc, (hx i j).2.eq, mul_assoc]

theorem reconstruct (H : layout d l r p q w f) (hz : rep k d l r z zi)
    (ht : ∀ i, away f (z * w i * zi)) (hv : pivot k d l r f p z zi v) :
    ∃ x y, tensor k d l r w f z x y ∧ x * p = v := by
  obtain ⟨y, b, hy, ey, eb, db, bp, hb⟩ := lift_factor H.1 hz hv
  have ex : away f (z * b) := by
    apply away_by_columns H.1.2.2.1 H.2.2.1
    intro i
    rw [mul_assoc, hb, ← mul_assoc, ← mul_assoc]
    exact away_prod (ht i) hv.1
  have hx : rep k d l r (z * b) (y * zi) := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [mul_assoc, undo hz.1.1, hy.1.2]
    · rw [mul_assoc, undo hy.1.1, hz.1.2]
    · intro h
      rw [star_mul, hy.2.1 h, hz.2.1 h, star_star]
    · rw [map_mul d, hz.2.2, db, mul_assoc, ← mul_assoc (r z), ← map_mul r,
        (disjoint H ex eb).eq, ← mul_assoc, ← map_mul l]
  refine ⟨z * b, y, ⟨ex, ey, ⟨_, hx⟩, ⟨_, hy⟩, ?_⟩, ?_⟩
  · rw [mul_assoc, hy.1.1, mul_one]
  · rw [mul_assoc, bp, undo hz.1.2]

theorem only_pair (hw : leg d l r p w) (hz : rep k d l r z zi)
    (ht : tensor k d l r w f z x y) (hv : x * p = v)
    (ht' : tensor k d l r w f z a b) (hv' : a * p = v) : (a,b) = (x,y) := by
  have e : a = x := by
    apply separate hw.2.2.1
    intro i
    rw [factor_columns hw.1 hz ht hv, factor_columns hw.1 hz ht' hv']
  subst a
  obtain ⟨_, _, ⟨_, hx⟩, _, he⟩ := ht
  have h : b = y := cancelL hx.1.1 (ht'.2.2.2.2.symm.trans he)
  rw [h]

theorem all_factors (H : layout d l r p q w f) (hz : rep k d l r z zi) :
    (∃ x y, tensor k d l r w f z x y) ↔
      (∀ i, away f (z * w i * zi)) ∧ ∃ v, pivot k d l r f p z zi v := by
  constructor
  · rintro ⟨x, y, ht⟩
    obtain ⟨hc, hv⟩ := necessary H hz ht
    exact ⟨hc, x * p, hv⟩
  · rintro ⟨hc, v, hv⟩
    obtain ⟨x,y, ht, _⟩ := reconstruct H hz hc hv
    exact ⟨x, y, ht⟩

theorem fixed_column (H : layout d l r p q w f) (hz : rep k d l r z zi) (v : 𝓜(ℂ, D)) :
    ((∀ i, away f (z * w i * zi)) ∧ pivot k d l r f p z zi v) ↔
      ∃! xy : 𝓜(ℂ, D) × 𝓜(ℂ, D), tensor k d l r w f z xy.1 xy.2 ∧ xy.1 * p = v := by
  constructor
  · rintro ⟨hc, hv⟩
    obtain ⟨x,y, ht, hx⟩ := reconstruct H hz hc hv
    refine ⟨(x,y), ⟨ht, hx⟩, ?_⟩
    rintro ⟨a,b⟩ ⟨ht', ha⟩
    exact only_pair H.1 hz ht hx ht' ha
  · rintro ⟨xy, ⟨ht, hx⟩, _⟩
    rw [← hx]
    exact necessary H hz ht

end

end
end TensorTest

theorem OMA.solution : type_of% @OMA.S_mo_409294.main := by
  intro I J D E _ _ d l r p q w f H k z zi hz
  refine ⟨TensorTest.all_factors H hz, TensorTest.fixed_column H hz, ?_⟩
  intro x xi ex hx
  exact ⟨TensorTest.given_first H hz hx ex,
    fun _ _ ey _ => TensorTest.given_both H.1 hx ey⟩
