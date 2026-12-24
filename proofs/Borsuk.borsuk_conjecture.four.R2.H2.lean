import OMAReductions.R_Borsuk_borsuk_conjecture_four_R2
-- Credit: @longvvy
import Mathlib

/-!
# Five smaller pieces for large circumradius in dimension four

We use the reflected facet cones of Q. Peng and P. Wu, "Five-partitions of
sets in four dimensions with prescribed circumradius", §2 (version 3.1.0).
At the threshold 381/1000 one tangent plane to the lower bound on the
squared norm suffices. We certify a uniform bound by multiplying the
linear inequalities for the two endpoints.

To obtain the contact simplex, maximize the variance on the convex hull
of the lifted set of points (x, ‖x‖²).
-/

noncomputable section
namespace LargeFour
open Metric Set
open scoped RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 4)

lemma card_bound {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {p : ι → V} (hi : AffineIndependent ℝ p) :
    Fintype.card ι ≤ Module.finrank ℝ V + 1 := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    rw [← hi.finrank_vectorSpan_add_one]
    exact Nat.add_le_add_right (Submodule.finrank_le _) _

/-- Carathéodory reduces compactness of this hull to a finite union. -/
lemma compact_hull {s : Set (E × ℝ)} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let A (n : ℕ) := stdSimplex ℝ (Fin n) ×ˢ {p : Fin n → E × ℝ | ∀ i, p i ∈ s}
  let F (n : ℕ) (z : (Fin n → ℝ) × (Fin n → E × ℝ)) := ∑ i, z.1 i • z.2 i
  let I := Finset.range (Module.finrank ℝ (E × ℝ) + 2)
  have h : convexHull ℝ s = ⋃ n ∈ I, F n '' A n := by
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro hx
      obtain ⟨ι,fi,p,w,hp,hi,hw,hsw,hxw⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, Finset.mem_range.mpr (Nat.lt_succ_of_le (card_bound hi)),
        (w ∘ e, p ∘ e), ⟨⟨fun i => (hw _).le, (Equiv.sum_comp e w).trans hsw⟩,
          fun i => hp (mem_range_self _)⟩, ?_⟩
      exact (Equiv.sum_comp e (fun i => w i • p i)).trans hxw
    · rintro ⟨n,_,⟨w,p⟩,⟨⟨hw,hsw⟩,hp⟩,rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (t := Finset.univ) (w := w) (z := p)
        (fun i _ => hw i) hsw (fun i _ => subset_convexHull ℝ s (hp i))
  rw [h]
  apply I.isCompact_biUnion
  intro n _
  have ha : IsCompact (A n) :=
    (isCompact_stdSimplex ℝ _).prod (isCompact_pi_infinite fun _ => hs)
  exact ha.image (by unfold F; fun_prop)

/-- A segment towards a lifted point tests whether the ball contains it. -/
lemma variance_bound (c x : E) (z : ℝ) (hz : 0 ≤ z - ‖c‖^2)
    (h : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      z + t * (‖x‖^2-z) - ‖c + t • (x-c)‖^2 ≤ z - ‖c‖^2) :
    ‖x-c‖^2 ≤ z - ‖c‖^2 := by
  by_contra! hlt
  let t := (‖x-c‖^2 - (z - ‖c‖^2)) / (‖x-c‖^2 + 1)
  have ht : 0 < t := div_pos (sub_pos.mpr hlt) (by positivity)
  have he : t * (‖x-c‖^2 + 1) = ‖x-c‖^2 - (z - ‖c‖^2) :=
    div_mul_cancel₀ _ (by positivity)
  have ht1 : t ≤ 1 := (div_le_iff₀ (by positivity : 0 < ‖x-c‖^2 + 1)).mpr (by linarith)
  have hm := h t ⟨ht.le,ht1⟩
  rw [norm_add_sq_real, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hm
  have hi := norm_sub_sq_real x c
  rw [real_inner_comm] at hi
  linarith only [hm, congrArg (fun y => t*y) hi, congrArg (fun y => t*y) he, sq_pos_of_pos ht]

/-- A maximizing convex combination is supported on the boundary. -/
lemma contacts {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ (c : E) (r : ℝ), (∀ x ∈ K, ‖x-c‖^2 ≤ r) ∧
      (0 : E) ∈ convexHull ℝ {v | v+c ∈ K ∧ ‖v‖^2 = r} := by
  let L (x : E) := (x, ‖x‖^2)
  let A := convexHull ℝ (L '' K)
  have hA : IsCompact A := compact_hull (hK.image (show Continuous L by unfold L; fun_prop))
  have hL (x) (hx : x ∈ K) : L x ∈ A := subset_convexHull ℝ _ ⟨x,hx,rfl⟩
  obtain ⟨x₀,h₀⟩ := hne
  obtain ⟨⟨c,z⟩,hm,hmax⟩ := hA.exists_isMaxOn ⟨_,hL x₀ h₀⟩
    (f := fun p => p.2 - ‖p.1‖^2) (by fun_prop)
  have hz : 0 ≤ z - ‖c‖^2 := by
    have h : ‖x₀‖^2 - ‖x₀‖^2 ≤ z - ‖c‖^2 := hmax (hL x₀ h₀)
    rwa [sub_self] at h
  have hb (x) (hx : x ∈ K) : ‖x-c‖^2 ≤ z - ‖c‖^2 := by
    apply variance_bound c x z hz
    intro t ht
    exact hmax ((convex_convexHull ℝ _).add_smul_sub_mem hm (hL x hx) ht)
  refine ⟨c,z - ‖c‖^2,hb,?_⟩
  obtain ⟨ι,fi,p,w,hp,_,hw,hw1,hp1⟩ := eq_pos_convex_span_of_mem_convexHull hm
  have hx (i) : (p i).1 ∈ K ∧ (p i).2 = ‖(p i).1‖^2 := by
    obtain ⟨x,hx,he⟩ := hp (mem_range_self i)
    rw [← he]
    exact ⟨hx,rfl⟩
  have hc : ∑ i, w i • (p i).1 = c := by
    simpa only [Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst hp1
  have hs : ∑ i, w i * (p i).2 = z := by
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hp1
  have he : ∑ i, w i * (z - ‖c‖^2 - ‖(p i).1-c‖^2) = 0 := by
    have hi : (∑ i, w i * ⟪(p i).1, c⟫) = ‖c‖^2 := by
      have h := congrArg (fun y => ⟪y,c⟫) hc
      simpa only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq] using h
    calc
      _ = ∑ i, (w i * (z - 2*‖c‖^2) - w i * (p i).2 + 2 * (w i * ⟪(p i).1,c⟫)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_sub_sq_real, (hx i).2]
        ring
      _ = 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, hw1, hs, hi]
        ring
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (hw i).le (sub_nonneg.mpr (hb (p i).1 (hx i).1)))).mp he
  have hzero : ∑ i, w i • ((p i).1 - c) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, hc, ← Finset.sum_smul, hw1, one_smul, sub_self]
  rw [← hzero]
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => (hw i).le) hw1
  intro i _
  apply subset_convexHull
  refine ⟨by rw [sub_add_cancel]; exact (hx i).1, ?_⟩
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (ht i (Finset.mem_univ _))).resolve_left (hw i).ne')).symm

/-- Use the diagonal of the Gram matrix exactly, and bound its other
entries by the pairwise diameter condition. -/
lemma inner_bound {ι : Type} [Fintype ι] {p : ι → E} {r : ℝ}
    (hn : ∀ i, ‖p i‖^2 = r) (hd : ∀ i j, ‖p i - p j‖^2 ≤ 1)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (i : ι) :
    0.5 * a i + (r - 0.5) * (∑ j, a j) ≤ ⟪∑ j, a j • p j, p i⟫ := by
  classical
  rw [sum_inner, ← Fintype.sum_ite_eq i (fun j => 0.5 * a j), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [real_inner_smul_left]
  split_ifs with he
  · subst j
    rw [real_inner_self_eq_norm_sq, hn]
    exact le_of_eq (by ring)
  · have h := hd j i
    rw [norm_sub_sq_real, hn, hn] at h
    rw [zero_add, mul_comm (r - 0.5)]
    exact mul_le_mul_of_nonneg_left (by linarith) (ha j)

/-- Jung's bound in the form needed here. Each weight is at most
1 - 2r, so at this radius we need all five vertices. -/
lemma five {ι : Type} [Fintype ι] {p : ι → E} {r : ℝ} {w : ι → ℝ}
    (hr : 0.381 ≤ r) (hn : ∀ i, ‖p i‖^2 = r) (hd : ∀ i j, ‖p i - p j‖^2 ≤ 1)
    (hi : AffineIndependent ℝ p) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hp : ∑ i, w i • p i = 0) :
    Fintype.card ι = 5 ∧ r ≤ 0.4 := by
  have h (i) : w i ≤ 1 - 2*r := by
    have h := inner_bound hn hd (fun j => (hw j).le) i
    rw [hw1, hp, inner_zero_left] at h
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [hw1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hu := card_bound hi
  rw [finrank_euclideanSpace_fin] at hu
  have he : Fintype.card ι = 5 := by
    by_contra hn'
    have h4 : (Fintype.card ι : ℝ) ≤ 4 := by exact_mod_cast (show Fintype.card ι ≤ 4 by omega)
    linarith only [hs, h4, mul_le_mul_of_nonneg_left
      (show 1 - 2*r ≤ 0.238 by linarith) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  rw [he] at hs
  exact ⟨he, by norm_num at hs; linarith⟩

/-- Subtract the largest possible multiple of the positive dependence
from a vector's coordinates. One coefficient vanishes. -/
lemma facet {p : Fin 5 → E} {w : Fin 5 → ℝ}
    (hi : AffineIndependent ℝ p) (hw : ∀ i, 0 < w i) (hp : ∑ i, w i • p i = 0)
    (x : E) : ∃ (i : Fin 5) (a : Fin 4 → ℝ), (∀ j, 0 ≤ a j) ∧
      (∑ j, a j • p (i.succAbove j)) = x := by
  have htop : affineSpan ℝ (range p) = ⊤ :=
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  let B : AffineBasis (Fin 5) ℝ E := ⟨p,hi,htop⟩
  let b (j) := B.coord j x
  have hb : ∑ j, b j • p j = x := B.linear_combination_coord_eq_self x
  obtain ⟨i,_,hmin⟩ := Finset.univ.exists_min_image (fun j => b j / w j) Finset.univ_nonempty
  let t := b i / w i
  let u (j) := b j - t * w j
  have hu : u i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hw i).ne').symm
  have hx : ∑ j, u j • p j = x := by
    simp only [u, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      hb, hp, smul_zero, sub_zero]
  refine ⟨i, fun j => u (i.succAbove j), fun j => sub_nonneg.mpr ?_, ?_⟩
  · exact (le_div_iff₀ (hw _)).mp (hmin _ (Finset.mem_univ _))
  · rwa [Fin.sum_univ_succAbove _ i, hu, zero_smul, zero_add] at hx

/-- Linear constraints for a point in a reflected facet, with the four
coefficients listed in decreasing order. -/
def Bounds (a b c d q : ℝ) : Prop :=
  b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ 0 ≤ d ∧ q ≤ 0.4 ∧
  a + q ≤ 0.619 + 0.238 * (a+b+c+d) ∧
  0.7 * (a+b) - 0.3332 * (a+b+c+d) - 0.25676 ≤ q

lemma tangent (a b c d q : ℝ)
    (h : 0.5 * (a^2+b^2+c^2+d^2) - 0.119 * (a+b+c+d)^2 ≤ q) :
    0.7 * (a+b) - 0.3332 * (a+b+c+d) - 0.25676 ≤ q := by
  linarith only [h, sq_nonneg (a-b), sq_nonneg (c-d),
    sq_nonneg (a+b-c-d-1.4), sq_nonneg (a+b+c+d-1.4)]

-- Each product is nonnegative. Their linear combination bounds the
-- squared distance when the orders of the two coefficient lists are reversed.
set_option maxHeartbeats 2000000 in
lemma certificate {a b c d e f g h q r : ℝ} (hx : Bounds a b c d q) (hy : Bounds e f g h r) :
    q + r + 0.238 * (a+b+c+d) * (e+f+g+h) - (a*h+b*g+c*f+d*e) ≤ 0.99 := by
  obtain ⟨u,v,w,x4,j,k,l⟩ := hx
  have x1 := sub_nonneg.mpr u
  have x2 := sub_nonneg.mpr v
  have x3 := sub_nonneg.mpr w
  have x5 := sub_nonneg.mpr j
  have x6 := sub_nonneg.mpr k
  have x7 := sub_nonneg.mpr l
  obtain ⟨u,v,w,y4,j,k,l⟩ := hy
  have y1 := sub_nonneg.mpr u
  have y2 := sub_nonneg.mpr v
  have y3 := sub_nonneg.mpr w
  have y5 := sub_nonneg.mpr j
  have y6 := sub_nonneg.mpr k
  have y7 := sub_nonneg.mpr l
  linarith only [x4,x6,y2,y4,y6,
    mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 y4,
    mul_nonneg x1 y6, mul_nonneg x1 y7, mul_nonneg x2 y1,
    mul_nonneg x2 y3, mul_nonneg x2 y4, mul_nonneg x2 y6,
    mul_nonneg x2 y7, mul_nonneg x3 y2, mul_nonneg x3 y3,
    mul_nonneg x3 y4, mul_nonneg x3 y6, mul_nonneg x3 y7,
    mul_nonneg x4 y1, mul_nonneg x4 y2, mul_nonneg x4 y3,
    mul_nonneg x4 y4, mul_nonneg x4 y5, mul_nonneg x5 y2,
    mul_nonneg x5 y4, mul_nonneg x5 y7, mul_nonneg x6 y1,
    mul_nonneg x6 y2, mul_nonneg x6 y3, mul_nonneg x6 y5,
    mul_nonneg x7 y1, mul_nonneg x7 y5]

/-- Constraints before ordering the coefficients. -/
def Feasible (a : Fin 4 → ℝ) (q : ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ q ≤ 0.4 ∧
  (∀ i, a i + q ≤ 0.619 + 0.238 * ∑ j, a j) ∧
  0.5 * (∑ i, (a i)^2) - 0.119 * (∑ i, a i)^2 ≤ q

lemma ordered {a : Fin 4 → ℝ} {q : ℝ} (ha : Feasible a q) (σ : Equiv.Perm (Fin 4))
    (hσ : Antitone (a ∘ σ)) : Bounds (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3)) q := by
  obtain ⟨hn,hq,hm,hs⟩ := ha
  have he := hm (σ 0)
  rw [← Equiv.sum_comp σ a, Fin.sum_univ_four] at he
  rw [← Equiv.sum_comp σ a, ← Equiv.sum_comp σ (fun i => a i ^ 2),
    Fin.sum_univ_four, Fin.sum_univ_four] at hs
  exact ⟨hσ (show (0 : Fin 4) ≤ 1 by decide), hσ (show (1 : Fin 4) ≤ 2 by decide),
    hσ (show (2 : Fin 4) ≤ 3 by decide), hn _, hq, he, tangent _ _ _ _ _ hs⟩

lemma pair_bound {a b : Fin 4 → ℝ} {q r : ℝ} (ha : Feasible a q) (hb : Feasible b r) :
    q + r + 0.238 * (∑ i, a i) * (∑ i, b i) - (∑ i, a i * b i) ≤ 0.99 := by
  let σ := Fin.revPerm.trans (Tuple.sort a)
  let τ := Tuple.sort b
  have hσ : Antitone (a ∘ σ) :=
    fun _ _ h => Tuple.monotone_sort a (Fin.rev_le_rev.mpr h)
  have hτ : Monotone (b ∘ τ) := Tuple.monotone_sort b
  have hτ' : Antitone (b ∘ (Fin.revPerm.trans τ)) :=
    fun _ _ h => hτ (Fin.rev_le_rev.mpr h)
  have hr := (hσ.antivary hτ).sum_mul_le_sum_mul_comp_perm (σ := σ.trans τ.symm)
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] at hr
  rw [← Equiv.sum_comp σ (fun i => a i * b i)]
  refine le_trans (sub_le_sub_left hr _) ?_
  rw [← Equiv.sum_comp σ a, ← Equiv.sum_comp τ b]
  simp only [Fin.sum_univ_four]
  have h : q + r + 0.238 * (a (σ 0)+a (σ 1)+a (σ 2)+a (σ 3)) *
      (b (τ 3)+b (τ 2)+b (τ 1)+b (τ 0)) -
      (a (σ 0)*b (τ 0)+a (σ 1)*b (τ 1)+a (σ 2)*b (τ 2)+a (σ 3)*b (τ 3)) ≤ 0.99 :=
    certificate (ordered ha σ hσ) (ordered hb _ hτ')
  linarith only [h]

section Cone

variable {p : Fin 4 → E} {r : ℝ}
    (hr : 0.381 ≤ r) (hn : ∀ i, ‖p i‖^2 = r) (hd : ∀ i j, ‖p i - p j‖^2 ≤ 1)

include hr hn hd

lemma single_bound {a : Fin 4 → ℝ} {x : E} (ha : ∀ i, 0 ≤ a i)
    (hx : ∑ i, a i • p i = x) (i : Fin 4) :
    0.5 * a i - 0.119 * (∑ j, a j) ≤ ⟪x,p i⟫ := by
  have h := inner_bound hn hd ha i
  rw [hx] at h
  linarith only [h, mul_le_mul_of_nonneg_right hr (Finset.sum_nonneg
    (s := Finset.univ) (fun j _ => ha j))]

lemma cross_bound {a b : Fin 4 → ℝ} {x y : E}
    (ha : ∀ i, 0 ≤ a i) (hx : ∑ i, a i • p i = x)
    (hb : ∀ i, 0 ≤ b i) (hy : ∑ i, b i • p i = y) :
    0.5 * (∑ i, a i * b i) - 0.119 * (∑ i, a i) * (∑ i, b i) ≤ ⟪x,y⟫ := by
  rw [← hy, inner_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left (single_bound hr hn hd ha hx i) (hb i)]

lemma feasible {a : Fin 4 → ℝ} {x : E}
    (ha : ∀ i, 0 ≤ a i) (hx : ∑ i, a i • p i = x)
    (hq : ‖x‖^2 ≤ 0.4) (hb : ∀ i, ‖x + p i‖^2 ≤ 1) : Feasible a (‖x‖^2) := by
  refine ⟨ha,hq,?_,?_⟩
  · intro i
    have h := hb i
    rw [norm_add_sq_real, hn] at h
    linarith only [h, hr, single_bound hr hn hd ha hx i]
  · have h := cross_bound hr hn hd ha hx ha hx
    rw [real_inner_self_eq_norm_sq] at h
    simp only [sq, mul_assoc] at h ⊢
    exact h

lemma cone_bound {a b : Fin 4 → ℝ} {x y : E}
    (ha : ∀ i, 0 ≤ a i) (hx : ∑ i, a i • p i = x)
    (hb : ∀ i, 0 ≤ b i) (hy : ∑ i, b i • p i = y)
    (hq : ‖x‖^2 ≤ 0.4) (hs : ‖y‖^2 ≤ 0.4)
    (hu : ∀ i, ‖x + p i‖^2 ≤ 1) (hv : ∀ i, ‖y + p i‖^2 ≤ 1) :
    ‖x-y‖^2 ≤ 0.99 := by
  have h := pair_bound (feasible hr hn hd ha hx hq hu) (feasible hr hn hd hb hy hs hv)
  rw [norm_sub_sq_real]
  linarith only [h, cross_bound hr hn hd ha hx hb hy]

end Cone

/-- Work with the compact set of diameter one. The vector used for the
cone coordinates is c - x, so the original cones are reflected. -/
lemma normalized {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖^2 ≤ 1)
    (hR : ∀ (c : E) (r : ℝ), (∀ x ∈ K, ‖x-c‖^2 ≤ r) → 0.381 ≤ r) :
    ∃ C : Fin 5 → Set E, K ⊆ ⋃ i, C i ∧
      ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ‖x-y‖^2 ≤ 0.99 := by
  obtain ⟨c,r,hb,hc⟩ := contacts hK hne
  have hr := hR c r hb
  obtain ⟨ι,fi,v,w,hv,hi,hw,hw1,hv1⟩ := eq_pos_convex_span_of_mem_convexHull hc
  have hvK (i) : v i + c ∈ K := (hv (mem_range_self i)).1
  have hvn (i) : ‖v i‖^2 = r := (hv (mem_range_self i)).2
  have hvd (i j) : ‖v i - v j‖^2 ≤ 1 := by
    simpa only [add_sub_add_right_eq_sub] using hD _ (hvK i) _ (hvK j)
  obtain ⟨hcard,hu⟩ := five hr hvn hvd hi hw hw1 hv1
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let p := v ∘ e
  have hpi : AffineIndependent ℝ p := hi.comp_embedding e.toEmbedding
  have hpw : ∑ i, w (e i) • p i = 0 :=
    (Equiv.sum_comp e (fun i => w i • v i)).trans hv1
  let C (i : Fin 5) := {x ∈ K | ∃ a : Fin 4 → ℝ, (∀ j, 0 ≤ a j) ∧
    (∑ j, a j • p (i.succAbove j)) = c - x}
  refine ⟨C,?_,?_⟩
  · intro x hx
    obtain ⟨i,h⟩ := facet hpi (fun i => hw (e i)) hpw (c-x)
    exact mem_iUnion.mpr ⟨i,hx,h⟩
  · rintro i x ⟨hx,a,ha,he⟩ y ⟨hy,b,hb',hf⟩
    have hq (z) (hz : z ∈ K) : ‖c-z‖^2 ≤ 0.4 := by
      rw [norm_sub_rev]
      exact (hb z hz).trans hu
    have hs (z) (hz : z ∈ K) (j : Fin 4) : ‖c-z + p (i.succAbove j)‖^2 ≤ 1 := by
      rw [sub_add_eq_add_sub, add_comm]
      exact hD _ (hvK _) z hz
    have h := cone_bound (p := fun j => p (i.succAbove j)) hr
      (fun j => hvn _) (fun j k => hvd _ _) ha he hb' hf (hq x hx) (hq y hy) (hs x hx) (hs y hy)
    rwa [sub_sub_sub_cancel_left, norm_sub_rev] at h

end LargeFour

open LargeFour Metric Set

theorem OMA.solution : OMA.R_Borsuk_borsuk_conjecture_four_R2.H2 := by
  intro s hs hn hlarge
  have hpos := diam_pos hn hs
  let N (x : E) := (diam s)⁻¹ • x
  have hinv (x) : diam s • N x = x := smul_inv_smul₀ hpos.ne' x
  have hscale (x c : E) : dist x (diam s • c)^2 = ‖N x - c‖^2 * diam s^2 := by
    rw [mul_comm, ← sq_abs (diam s), ← Real.norm_eq_abs, ← mul_pow, ← norm_smul,
      smul_sub, hinv, dist_eq_norm]
  have hdist (x y : E) : dist x y ^ 2 = ‖N x - N y‖^2 * diam s^2 := by
    simpa only [hinv] using hscale x (N y)
  let K := N '' closure s
  have hK : IsCompact K := hs.isCompact_closure.image (show Continuous N by unfold N; fun_prop)
  have hne : K.Nonempty := hn.nonempty.closure.image N
  have hD : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖^2 ≤ 1 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
    rw [← hdist, one_mul, ← diam_closure]
    exact pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hs.closure hx hy) _
  have hR (c : E) (r : ℝ) (hb : ∀ x ∈ K, ‖x-c‖^2 ≤ r) : 0.381 ≤ r := by
    have h := hlarge (diam s • c) (r * diam s^2) (by
      intro x hx
      rw [hscale]
      exact mul_le_mul_of_nonneg_right (hb _ ⟨x,subset_closure hx,rfl⟩) (sq_nonneg _))
    rw [show (0.381 : ℝ) = 381 / 1000 by norm_num]
    exact le_of_mul_le_mul_right h (sq_pos_of_pos hpos)
  obtain ⟨C,hcov,hsmall⟩ := normalized hK hne hD hR
  refine ⟨fun i => s ∩ N ⁻¹' C i, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov (show N x ∈ K from ⟨x,subset_closure hx,rfl⟩))
    exact mem_iUnion.mpr ⟨i,hx,hi⟩
  · intro i
    have hi : Bornology.IsBounded (s ∩ N ⁻¹' C i) := hs.subset inter_subset_left
    apply (ENNReal.toReal_lt_toReal hi.ediam_ne_top hs.ediam_ne_top).mp
    change diam (s ∩ N ⁻¹' C i) < diam s
    refine lt_of_le_of_lt (b := 0.995 * diam s) ?_ (by linarith)
    apply diam_le_of_forall_dist_le (by positivity)
    rintro x ⟨_,hx⟩ y ⟨_,hy⟩
    apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 0.995 * diam s)).mp
    rw [hdist, mul_pow]
    exact mul_le_mul_of_nonneg_right ((hsmall i _ hx _ hy).trans (by norm_num)) (sq_nonneg _)
