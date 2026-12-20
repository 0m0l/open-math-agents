import OMAStatements.S_mo_49577
import Mathlib

namespace OMA.S_mo_49577

open scoped ComplexConjugate


theorem lattice_inj : Function.Injective lattice := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [lattice] at hr hi
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hb : (b : ℝ) = d := mul_left_cancel₀ hs (by linarith)
  have ha : (a : ℝ) = c := by linarith
  exact Prod.ext (by exact_mod_cast ha) (by exact_mod_cast hb)

/-- Every lattice direction belongs to a cone spanned by two successive unit
neighbours. Their two half-plane bounds imply the bound for that direction. -/
private theorem lattice_bound (m n : ℤ) (x y : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hd : |x-y| ≤ 1) :
    m * x + n * y ≤ (m : ℝ)^2 + m * n + (n : ℝ)^2 := by
  have cone {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) {u v : ℝ}
      (hu : u ≤ 1) (hv : v ≤ 1) :
      a*u + b*v ≤ (a : ℝ)^2 + a*b + (b : ℝ)^2 := by
    have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
    have hb' : 0 ≤ (b : ℝ) := by exact_mod_cast hb
    have hu' : (a : ℝ) ≤ (a : ℝ)^2 := by exact_mod_cast Int.le_self_sq a
    have hv' : (b : ℝ) ≤ (b : ℝ)^2 := by exact_mod_cast Int.le_self_sq b
    linarith only [mul_le_mul_of_nonneg_left hu ha', mul_le_mul_of_nonneg_left hv hb',
      mul_nonneg ha' hb', hu', hv']
  obtain ⟨hx₀,hx₁⟩ := abs_le.mp hx
  obtain ⟨hy₀,hy₁⟩ := abs_le.mp hy
  obtain ⟨hd₀,hd₁⟩ := abs_le.mp hd
  have hnx : -x ≤ 1 := by linarith
  have hny : -y ≤ 1 := by linarith
  have hnd : y-x ≤ 1 := by linarith
  rcases le_total 0 m with hm | hm
  · rcases le_total 0 n with hn | hn
    · exact cone hm hn hx₁ hy₁
    rcases le_total 0 (m+n) with h | h
    · have H := cone h (neg_nonneg.mpr hn) hx₁ hd₁
      push_cast at H
      linarith only [H]
    · have H := cone (neg_nonneg.mpr h) hm hny hd₁
      push_cast at H
      linarith only [H]
  · rcases le_total 0 n with hn | hn
    · rcases le_total 0 (m+n) with h | h
      · have H := cone h (neg_nonneg.mpr hm) hy₁ hnd
        push_cast at H
        linarith only [H]
      · have H := cone (neg_nonneg.mpr h) hn hnx hnd
        push_cast at H
        linarith only [H]
    · have H := cone (neg_nonneg.mpr hm) (neg_nonneg.mpr hn) hnx hny
      push_cast at H
      linarith only [H]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/Erdos173.erdos_173.variants.right_triangle.lean#L590-L602 (via LTS Wiki)
private theorem lattice_cmp (z : ℂ) (p : ℤ × ℤ) (m n : ℤ) :
    dist z (lattice p) ≤ dist z (lattice (p+(m,n))) ↔
      (m : ℝ) * (2 * (z - lattice p).re) +
      n * ((z - lattice p).re + Real.sqrt 3 * (z - lattice p).im) ≤
        (m : ℝ)^2 + m*n + (n : ℝ)^2 := by
  have he : lattice (p+(m,n)) = lattice p + lattice (m,n) := by
    apply Complex.ext <;> simp [lattice] <;> ring
  rw [he, ← sq_le_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm, ← sub_sub,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  generalize z - lattice p = w
  have h : Complex.normSq (w - lattice (m,n)) - Complex.normSq w =
      (m : ℝ)^2 + m*n + (n : ℝ)^2 - (m * (2*w.re) + n * (w.re + Real.sqrt 3*w.im)) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, lattice]
    linear_combination ((n : ℝ)^2 / 4) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  constructor <;> intro h' <;> linarith only [h,h']

theorem cell (z : ℂ) (p : ℤ × ℤ) :
    (∀ q : ℤ × ℤ, dist z (lattice p) ≤ dist z (lattice q)) ↔ honeycomb (z - lattice p) := by
  constructor
  · intro h
    have H (m n : ℤ) := (lattice_cmp z p m n).mp (h _)
    have a := H 1 0
    have b := H (-1) 0
    have c := H 0 1
    have d := H 0 (-1)
    have e := H 1 (-1)
    have f := H (-1) 1
    norm_num at a b c d e f
    refine ⟨abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩⟩ <;>
      simp only [Complex.sub_re, Complex.sub_im] <;> linarith
  · rintro ⟨hx,hy,hd⟩ q
    obtain ⟨m,n,hmn⟩ : ∃ m n : ℤ, q = p + (m,n) := by
      exact ⟨(q-p).1, (q-p).2, (add_sub_cancel p q).symm⟩
    rw [hmn, lattice_cmp]
    apply lattice_bound
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · exact hy
    · rw [show ∀ x y : ℝ, 2*x - (x+y) = x-y by intros; ring]
      exact hd

/-- A point no farther away than the origin has bounded integer coordinates.
This makes the nearest-site search finite. -/
theorem tile (z : ℂ) : ∃ p : ℤ × ℤ, honeycomb (z - lattice p) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (8 * ‖z‖^2)
  let s := Finset.Icc (-(K:ℤ),-(K:ℤ)) ((K:ℤ),(K:ℤ))
  have hz : lattice (0,0) = 0 := by apply Complex.ext <;> simp [lattice]
  have hz' : (0,0) ∈ s := by
    exact Finset.mem_Icc.mpr ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image s (fun q => dist z (lattice q)) ⟨_,hz'⟩
  refine ⟨p, (cell z p).mp ?_⟩
  rintro ⟨m,n⟩
  have hp0 := hp _ hz'
  rw [hz, dist_zero_right] at hp0
  rcases le_total ‖z‖ (dist z (lattice (m,n))) with h | h
  · exact hp0.trans h
  apply hp
  have hd : ‖lattice (m,n)‖ ≤ 2 * ‖z‖ := by
    have ht := dist_triangle (lattice (m,n)) z 0
    rw [dist_zero_right, dist_comm _ z, dist_zero_right] at ht
    linarith
  have hq : ‖lattice (m,n)‖^2 = (m : ℝ)^2 + m*n + (n : ℝ)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [lattice]
    linear_combination ((n : ℝ)^2 / 4) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hsum : m^2 + n^2 ≤ (K:ℤ) := by
    have hs : (m:ℝ)^2 + (n:ℝ)^2 ≤ K := by
      linarith only [hq, hK, pow_le_pow_left₀ (norm_nonneg _) hd 2,
        sq_nonneg ((m:ℝ) + n)]
    exact_mod_cast hs
  have hm := Int.le_self_sq m
  have hn := Int.le_self_sq n
  have hm' := Int.le_self_sq (-m)
  have hn' := Int.le_self_sq (-n)
  rw [neg_sq] at hm' hn'
  exact Finset.mem_Icc.mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩


namespace LipCenter

open scoped RealInnerProductSpace

-- Weighted form of the pairwise squared-distance identity, adapted from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/wpc-dixmier-unitarizability.lean#L1592-L1607 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/Borsuk.borsuk_conjecture.four.eight_parts.R1.H2.lean#L370-L383 (via LTS Wiki)
private theorem variance {ι : Type} [Fintype ι] (p : ι → ℂ) (w : ι → ℝ)
    (hw : ∑ i, w i = 1) (x : ℂ) :
    (∑ i, w i * ∑ j, w j * dist (p i) (p j) ^ 2) +
      2 * dist x (∑ i, w i • p i) ^ 2 =
      2 * ∑ i, w i * dist x (p i) ^ 2 := by
  let y := ∑ i, w i • p i
  let c := (∑ i, w i * ‖p i‖ ^ 2) - ‖y‖ ^ 2
  have hrow (z : ℂ) : (∑ i, w i * dist z (p i) ^ 2) = dist z y ^ 2 + c := by
    have hlin : (∑ i, w i * (2 * ⟪z, p i⟫)) = 2 * ⟪z, y⟫ := by
      simp only [y, inner_sum, real_inner_smul_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    simp only [dist_eq_norm, norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hlin, ← Finset.sum_mul, hw, one_mul]
    unfold c
    ring
  have hpair : (∑ i, w i * ∑ j, w j * dist (p i) (p j) ^ 2) = 2 * c := by
    calc
      _ = ∑ i, w i * (dist y (p i) ^ 2 + c) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hrow, dist_comm]
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, hrow,
          dist_self]
        ring
  rw [hpair, hrow]
  change 2 * c + 2 * dist x y ^ 2 = _
  ring

-- Separate zero from the upper set of attainable errors. The coefficients
-- of the separating functional are nonnegative on every coordinate ray.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-243098.lean#L17-L63 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/Erdos704.erdos_704.variants.davies_lower.R1.H2.R1.lean#L407-L460 (via LTS Wiki)
private theorem combine {ι : Type} [Fintype ι] {K : Set ℂ} (hK : K.Nonempty)
    (hc : IsCompact K) (hv : Convex ℝ K) (u : ℂ → ι → ℝ)
    (hcont : ∀ i, Continuous fun y => u y i)
    (hconv : ∀ i, ConvexOn ℝ K fun y => u y i)
    (havg : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∃ y ∈ K, ∑ i, w i * u y i ≤ 0) :
    ∃ y ∈ K, ∀ i, u y i ≤ 0 := by
  classical
  let T : Set (ι → ℝ) := {z | ∃ y ∈ K, ∀ i, u y i ≤ z i}
  have ht : Convex ℝ T := by
    rintro z ⟨x, hx, hzx⟩ z' ⟨y, hy, hzy⟩ a b ha hb hab
    refine ⟨_, hv hx hy ha hb hab, fun i => ?_⟩
    exact ((hconv i).2 hx hy ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hzx i) ha)
        (mul_le_mul_of_nonneg_left (hzy i) hb))
  have htc : IsClosed T := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hc
    let S : Set (K × (ι → ℝ)) := ⋂ i, {p | u p.1.val i ≤ p.2 i}
    have hs : IsClosed S := isClosed_iInter fun i =>
      isClosed_le ((hcont i).comp (continuous_subtype_val.comp continuous_fst))
        ((continuous_apply i).comp continuous_snd)
    have he : T = Prod.snd '' S := by
      ext z
      constructor
      · rintro ⟨y, hy, h⟩
        exact ⟨(⟨y, hy⟩, z), Set.mem_iInter.mpr h, rfl⟩
      · rintro ⟨⟨y,z⟩, hy, rfl⟩
        exact ⟨y, y.property, Set.mem_iInter.mp hy⟩
    rw [he]
    exact isClosedMap_snd_of_compactSpace _ hs
  suffices h : (0 : ι → ℝ) ∈ T from h
  by_contra hn
  obtain ⟨L, c, h₀, hL⟩ := geometric_hahn_banach_point_closed ht htc hn
  rw [map_zero] at h₀
  have hpos (y : ℂ) (hy : y ∈ K) : 0 < L (u y) :=
    h₀.trans (hL _ ⟨y, hy, fun _ => le_rfl⟩)
  obtain ⟨y, hy⟩ := hK
  let w (i : ι) := L (Pi.single i 1)
  have wh (i : ι) : 0 ≤ w i := by
    by_contra! hi
    let a := L (u y) / -w i
    have ha : 0 < a := div_pos (hpos y hy) (neg_pos.mpr hi)
    have ht' : u y + a • Pi.single i 1 ∈ T := by
      refine ⟨y, hy, fun j => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, le_add_iff_nonneg_right]
      apply mul_nonneg ha.le
      simp [Pi.single_apply]
      split <;> norm_num
    have hbad := hL _ ht'
    rw [map_add, map_smul, smul_eq_mul] at hbad
    have he : a * -w i = L (u y) := div_mul_cancel₀ _ (neg_pos.mpr hi).ne'
    change c < L (u y) + a * w i at hbad
    linarith
  have expand (z : ι → ℝ) : L z = ∑ i, w i * z i := by
    calc
      L z = L (∑ i, z i • Pi.single i (1 : ℝ)) := congrArg L (pi_eq_sum_univ' z)
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, w, mul_comm]
  let s := ∑ i, w i
  have hs : 0 < s := by
    by_contra! hs
    have hw : ∀ i, w i = 0 := fun i => le_antisymm
      ((Finset.single_le_sum (fun j _ => wh j) (Finset.mem_univ i)).trans hs) (wh i)
    have h := hpos y hy
    simp [expand, hw] at h
  obtain ⟨z, hz, hsum⟩ := havg (fun i => w i / s) (fun i => div_nonneg (wh i) hs.le)
    (by rw [← Finset.sum_div]; exact div_self hs.ne')
  simp only [div_mul_eq_mul_div, ← Finset.sum_div] at hsum
  have h := hpos z hz
  rw [expand] at h
  exact (div_pos h hs).not_ge hsum

end LipCenter

/-- The finite one-point case of Kirszbraun's theorem. A distribution on
constraints can always be met on average at the target barycenter. -/
theorem finite_lip {ι : Type} [Fintype ι] [Nonempty ι] (a b : ι → ℂ) {k : ℝ}
    (hk : 0 ≤ k) (h : ∀ i j, dist (b i) (b j) ≤ k * dist (a i) (a j)) (x : ℂ) :
    ∃ y : ℂ, ∀ i, dist y (b i) ≤ k * dist x (a i) := by
  let K := convexHull ℝ (Set.range b)
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hb (i : ι) : b i ∈ K := subset_convexHull ℝ _ (Set.mem_range_self i)
  let u (z : ℂ) (i : ι) := dist z (b i) ^ 2 - (k * dist x (a i)) ^ 2
  suffices H : ∃ y ∈ K, ∀ i, u y i ≤ 0 by
    obtain ⟨y, _, hy⟩ := H
    exact ⟨y, fun i => (sq_le_sq₀ dist_nonneg (mul_nonneg hk dist_nonneg)).mp
      (sub_nonpos.mp (hy i))⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine LipCenter.combine ⟨_, hb i₀⟩ ((Set.finite_range b).isCompact_convexHull ℝ) hK u
    (fun i => by unfold u; fun_prop) ?_ ?_
  · intro i
    exact ((convexOn_dist (b i) hK).pow (fun _ _ => dist_nonneg) 2).sub
      (concaveOn_const ((k * dist x (a i)) ^ 2) hK)
  · intro w hw hs
    let y := ∑ i, w i • b i
    refine ⟨y, hK.sum_mem (fun i _ => hw i) hs (fun i _ => hb i), ?_⟩
    have hpair :
        (∑ i, w i * ∑ j, w j * dist (b i) (b j) ^ 2) ≤
        k ^ 2 * ∑ i, w i * ∑ j, w j * dist (a i) (a j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm (k ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm (k ^ 2), ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (h i j) 2) (hw j)
    have ha := LipCenter.variance a w hs x
    have he := LipCenter.variance b w hs y
    change _ + 2 * dist y y ^ 2 = _ at he
    rw [dist_self] at he
    have hs' : (∑ i, w i * ∑ j, w j * dist (a i) (a j) ^ 2) ≤
        2 * ∑ i, w i * dist x (a i) ^ 2 := by
      rw [← ha]
      exact le_add_of_nonneg_right (by positivity)
    have hle := hpair.trans (mul_le_mul_of_nonneg_left hs' (sq_nonneg k))
    simp only [u, mul_sub, mul_pow, Finset.sum_sub_distrib]
    simp_rw [mul_left_comm (w _) (k ^ 2), ← Finset.mul_sum]
    linarith only [hle, he]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-89866.lean#L1241-L1280 (via LTS Wiki)
private lemma plane_ball_inter {k : ℝ} (hk : 0 ≤ k) (G : Set (ℂ × ℂ))
    (hG_lip : ∀ p ∈ G, ∀ q ∈ G, dist p.2 q.2 ≤ k * dist p.1 q.1)
    (x : ℂ) : ∃ z : ℂ, ∀ p ∈ G, dist z p.2 ≤ k * dist x p.1 := by
  classical
  by_cases hG_ne : G.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hG_ne
    let t : G → Set ℂ := fun q => Metric.closedBall q.1.2 (k * dist x q.1.1)
    let p₀' : G := ⟨p₀, hp₀⟩
    have hs_comp : IsCompact (t p₀') := isCompact_closedBall _ _
    have ht_closed : ∀ q : G, IsClosed (t q) := fun q => Metric.isClosed_closedBall
    have hfin : ∀ u : Finset G, (t p₀' ∩ ⋂ q ∈ u, t q).Nonempty := by
      intro u
      let u' : Finset G := insert p₀' u
      have hp0_mem : p₀' ∈ u' := Finset.mem_insert_self _ _
      have : Nonempty ↥u' := ⟨⟨p₀', hp0_mem⟩⟩
      let a : u' → ℂ := fun i => i.1.1.1
      let b : u' → ℂ := fun i => i.1.1.2
      have hlip : ∀ i j : u', dist (b i) (b j) ≤ k * dist (a i) (a j) := fun i j =>
        hG_lip _ i.1.2 _ j.1.2
      obtain ⟨z, hz⟩ := finite_lip a b hk hlip x
      refine ⟨z, hz ⟨p₀', hp0_mem⟩, Set.mem_iInter₂.mpr ?_⟩
      exact fun q hqu => hz ⟨q, Finset.mem_insert_of_mem hqu⟩
    obtain ⟨v, _, hv⟩ := hs_comp.inter_iInter_nonempty t ht_closed hfin
    exact ⟨v, fun q hq => Set.mem_iInter.mp hv ⟨q, hq⟩⟩
  · exact ⟨0, fun q hq => (hG_ne ⟨q, hq⟩).elim⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-89866.lean#L1283-L1330 (via LTS Wiki)
theorem extend_lip {s : Set ℂ} {f : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ k * dist x y) :
    ∃ g : ℂ → ℂ, Set.EqOn g f s ∧ ∀ x y, dist (g x) (g y) ≤ k * dist x y := by
  let G₀ : Set (ℂ × ℂ) := {p | p.1 ∈ s ∧ p.2 = f p.1}
  have hG₀_lip : ∀ p ∈ G₀, ∀ q ∈ G₀, dist p.2 q.2 ≤ k * dist p.1 q.1 := by
    intro p hp q hq
    rw [hp.2, hq.2]
    exact h _ hp.1 _ hq.1
  let Valid : Set (Set (ℂ × ℂ)) :=
    {G | G₀ ⊆ G ∧ ∀ p ∈ G, ∀ q ∈ G, dist p.2 q.2 ≤ k * dist p.1 q.1}
  have hG₀_valid : G₀ ∈ Valid := ⟨Set.Subset.refl _, hG₀_lip⟩
  have hchain : ∀ c ⊆ Valid, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ Valid, ∀ G ∈ c, G ⊆ ub := by
    intro c hc hch hc_ne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun G hG => Set.subset_sUnion_of_mem hG⟩
    · obtain ⟨G, hG⟩ := hc_ne
      exact Set.Subset.trans (hc hG).1 (Set.subset_sUnion_of_mem hG)
    · intro p hp q hq
      obtain ⟨G₁, hG₁c, hpG₁⟩ := Set.mem_sUnion.mp hp
      obtain ⟨G₂, hG₂c, hqG₂⟩ := Set.mem_sUnion.mp hq
      rcases hch.total hG₁c hG₂c with h12 | h21
      · exact (hc hG₂c).2 p (h12 hpG₁) q hqG₂
      · exact (hc hG₁c).2 p hpG₁ q (h21 hqG₂)
  obtain ⟨G, hG_sub0, hG_max⟩ := zorn_subset_nonempty Valid hchain G₀ hG₀_valid
  have hG_mem : G ∈ Valid := hG_max.prop
  have htotal : ∀ x : ℂ, ∃ y : ℂ, (x, y) ∈ G := by
    intro x
    by_contra hnone
    push Not at hnone
    obtain ⟨z, hz⟩ := plane_ball_inter hk G hG_mem.2 x
    let G' : Set (ℂ × ℂ) := insert (x, z) G
    have hG'_valid : G' ∈ Valid := by
      refine ⟨Set.Subset.trans hG_sub0 (Set.subset_insert _ _), ?_⟩
      intro p hp q hq
      rcases hp with rfl | hpG <;> rcases hq with rfl | hqG
      · simp
      · exact hz q hqG
      · rw [dist_comm p.2, dist_comm p.1]
        exact hz p hpG
      · exact hG_mem.2 p hpG q hqG
    have hsub : G ⊆ G' := Set.subset_insert _ _
    have hG'sub : G' ⊆ G := hG_max.le_of_ge hG'_valid hsub
    exact hnone z (hG'sub (Set.mem_insert _ _))
  let F : ℂ → ℂ := fun x => Classical.choose (htotal x)
  have hF_mem : ∀ x : ℂ, (x, F x) ∈ G := fun x => Classical.choose_spec (htotal x)

  refine ⟨F, ?_, fun x y => hG_mem.2 (x, F x) (hF_mem x) (y, F y) (hF_mem y)⟩
  intro x hx
  have h0 : dist (F x) (f x) ≤ k * dist x x :=
    hG_mem.2 (x, F x) (hF_mem x) (x, f x) (hG_sub0 ⟨hx, rfl⟩)
  rw [dist_self, mul_zero] at h0
  exact dist_eq_zero.mp (le_antisymm h0 dist_nonneg)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/Erdos910.erdos_910.parts.ii.R3.lean#L223-L246 (via LTS Wiki)
-- Adapted to the perturbation x ↦ x + w(2x) / 2.
private theorem perturb_half {w : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hw : ∀ x y, dist (w x) (w y) ≤ k * dist x y) :
    ∃ G : ℂ ≃ₜ ℂ, ∀ u, G (u / 2) = (u + w u) / 2 := by
  let F (x : ℂ) := (2 * x + w (2 * x)) / 2
  let A := ContinuousLinearEquiv.refl ℝ ℂ
  let K : NNReal := ⟨k, hk⟩
  have hK : K < 1 := hk1
  have approximation : ApproximatesLinearOn F (A : ℂ →L[ℝ] ℂ) Set.univ K := by
    intro x _ y _
    change ‖F x - F y - (x - y)‖ ≤ k * ‖x - y‖
    rw [show F x - F y - (x - y) = (w (2*x) - w (2*y)) / 2 by unfold F; ring,
      norm_div, Complex.norm_ofNat]
    have h := hw (2 * x) (2 * y)
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_ofNat] at h
    linarith
  have small : K < ‖(A.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by simpa [A] using hK
  refine ⟨approximation.toHomeomorph F (Or.inr small), fun u => ?_⟩
  change (2 * (u / 2) + w (2 * (u / 2))) / 2 = _
  rw [show 2 * (u / 2) = u by ring]

theorem lip_homeo {v : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hv : ∀ x y, dist (v x) (v y) ≤ k * dist x y) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ u, H ((u + v u) / 2) = (u - v u) / 2) ∧
      (∀ x y, ‖(x - y) - (H x - H y)‖ ≤ k * ‖(x - y) + (H x - H y)‖) ∧
      (∀ x y, dist (H x) (H y) ≤ ((1 + k) / (1 - k)) * dist x y ∧
        dist x y ≤ ((1 + k) / (1 - k)) * dist (H x) (H y)) := by
  obtain ⟨P, hP⟩ := perturb_half hk hk1 hv
  obtain ⟨Q, hQ⟩ := perturb_half (w := fun x => -v x) hk hk1
    (fun x y => by simpa using hv x y)
  let H := P.symm.trans Q
  have graph (u : ℂ) : H ((u + v u) / 2) = (u - v u) / 2 := by
    change Q (P.symm _) = _
    rw [← hP, P.symm_apply_apply, hQ, sub_eq_add_neg]
  have slope (x y : ℂ) : ‖(x - y) - (H x - H y)‖ ≤ k * ‖(x - y) + (H x - H y)‖ := by
    obtain ⟨u, rfl⟩ := P.surjective x
    obtain ⟨t, rfl⟩ := P.surjective y
    rw [show u = (2 * u) / 2 by ring, show t = (2 * t) / 2 by ring, hP, hP, graph, graph]
    have h := hv (2 * u) (2 * t)
    rw [dist_eq_norm, dist_eq_norm] at h
    have hp : ∀ a b : ℂ, (a + v a) / 2 - (b + v b) / 2 -
        ((a - v a) / 2 - (b - v b) / 2) = v a - v b := by intros; ring
    have hq : ∀ a b : ℂ, (a + v a) / 2 - (b + v b) / 2 +
        ((a - v a) / 2 - (b - v b) / 2) = a - b := by intros; ring
    rw [hp, hq]
    exact h
  refine ⟨H, graph, slope, fun x y => ?_⟩
  have h := (slope x y).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hk)
  have ha := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans h))
  rw [dist_eq_norm, dist_eq_norm]
  constructor <;> rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hk1)] <;> linarith


theorem moving_inj {k : ℝ} {H : ℂ ≃ₜ ℂ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hc : controlled id H k) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Function.Injective (fun p : ℂ => (1 - t) • p + t • H p) := by
  intro x y h
  have hs : (x - y) + (H x - H y) = (2 * t - 1) • ((x - y) - (H x - H y)) := by
    change (1 - t) • x + t • H x = (1 - t) • y + t • H y at h
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_ofNat] at h ⊢
    linear_combination 2 * h
  have hm : ‖(x - y) + (H x - H y)‖ ≤ ‖(x - y) - (H x - H y)‖ := by
    rw [hs, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hle := (hc x y).trans (mul_le_mul_of_nonneg_left hm hk)
  have hz : (x - y) - (H x - H y) = 0 := by
    by_contra hn
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hk1).not_ge hle
  rw [hz, smul_zero] at hs
  linear_combination (hs + hz) / 2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/erdos-1039.lean#L3704-L3710 (via LTS Wiki)
lemma norm_sub_sq_eq_norm_sq_add_norm_sq_sub_re
    (u v : ℂ) :
    ‖u - v‖ ^ (2 : ℕ)
      = ‖u‖ ^ (2 : ℕ) + ‖v‖ ^ (2 : ℕ)
          - 2 * (u * (starRingEnd ℂ) v).re := by
  rw [Complex.sq_norm, Complex.normSq_sub]
  rw [← Complex.sq_norm u, ← Complex.sq_norm v]

theorem align (a : ℂ) : ∃ r : ℂ, ‖r‖ = 1 ∧ r * a = ↑‖a‖ := by
  by_cases h : a = 0
  · exact ⟨1, norm_one, by simp [h]⟩
  refine ⟨↑‖a‖ / a, ?_, div_mul_cancel₀ _ h⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

variable {n : ℕ} {x y z w : Fin n → ℂ}

theorem cost_formula (x : Fin n → ℂ) (hz : fits y z) :
    cost x z = (∑ i, ‖x i‖ ^ 2) + (∑ i, ‖y i‖ ^ 2) - 2 * (score x z).re := by
  have hsum : ∑ i, ‖z i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
    obtain ⟨r, σ, hr, hrz⟩ := hz
    simp only [hrz, norm_mul, hr, one_mul]
    exact Equiv.sum_comp σ (fun i => ‖y i‖ ^ 2)
  unfold score cost
  rw [← hsum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dist_comm, dist_eq_norm, norm_sub_sq_eq_norm_sq_add_norm_sq_sub_re, add_comm,
    mul_comm (z i)]

theorem score_rotate (x w : Fin n → ℂ) (r : ℂ) :
    score x (fun i => r * w i) = r * score x w := by
  simp only [score, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem score_bound (hz : optimal x y z) (hw : fits y w) :
    ‖score x w‖ ≤ (score x z).re := by
  obtain ⟨r, hr, hsr⟩ := align (score x w)
  have hw' : fits y (fun i => r * w i) := by
    obtain ⟨s, σ, hs, he⟩ := hw
    exact ⟨r * s, σ, by rw [norm_mul, hr, hs, one_mul], fun i => by simp only [he, mul_assoc]⟩
  have hm := hz.2 _ hw'
  rw [cost_formula x hz.1, cost_formula x hw', score_rotate, hsr, Complex.ofReal_re] at hm
  linarith

theorem optimal_exists (x y : Fin n → ℂ) : ∃ z, optimal x y z := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_max_image Finset.univ
    (fun σ : Equiv.Perm (Fin n) => ‖score x (y ∘ σ)‖) Finset.univ_nonempty
  obtain ⟨r, hr, hsr⟩ := align (score x (y ∘ σ))
  have hz : fits y (fun i => r * (y ∘ σ) i) := ⟨r, σ, hr, fun _ => rfl⟩
  refine ⟨_, hz, fun w hw => ?_⟩
  rw [cost_formula x hz, cost_formula x hw, score_rotate, hsr, Complex.ofReal_re]
  suffices h : (score x w).re ≤ ‖score x (y ∘ σ)‖ by linarith
  obtain ⟨s, τ, hs, he⟩ := hw
  refine (Complex.re_le_norm _).trans ?_
  have hw' : w = fun i => s * (y ∘ τ) i := funext he
  rw [hw', score_rotate, norm_mul, hs, one_mul]
  exact hσ τ (Finset.mem_univ τ)

/-- The complex change to the score under a single transposition. -/
theorem score_swap (x z : Fin n → ℂ) {i j : Fin n} (hij : i ≠ j) :
    score x (z ∘ Equiv.swap i j) =
      score x z - conj (x i - x j) * (z i - z j) := by
  have hd : score x z - score x (z ∘ Equiv.swap i j) =
      conj (x i - x j) * (z i - z j) := by
    unfold score
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ l, ((if l = i then conj (x i) * (z i - z j) else 0) +
                (if l = j then conj (x j) * (z j - z i) else 0)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hi : l = i
        · subst l
          simp [hij, mul_sub]
        by_cases hj : l = j
        · subst l
          simp [hij.symm, mul_sub]
        simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
      _ = _ := by simp [Finset.sum_add_distrib, map_sub]; ring
  rw [← hd, sub_sub_cancel]

/-- Rotate the transposed assignment optimally before comparing it to z. -/
theorem acute (hx : Function.Injective x) (hy : Function.Injective y)
    (hz : optimal x y z) (i j : Fin n) (hij : i ≠ j) :
    let d := x i - x j
    let e := z i - z j
    0 < (conj d * e).re ∧
      ‖d‖ ^ 2 * ‖e‖ ^ 2 ≤ 2 * (score x z).re * (conj d * e).re := by
  let d := x i - x j
  let e := z i - z j
  let a := conj d * e
  have hs := score_bound hz hz.1
  have hn := (norm_nonneg _).trans hs
  have hi : (score x z).im = 0 := by
    rw [← Complex.abs_re_eq_norm, abs_of_nonneg hn]
    exact le_antisymm (Complex.re_le_norm _) hs
  obtain ⟨r, σ, hr, hσ⟩ := hz.1
  have hw : fits y (z ∘ Equiv.swap i j) :=
    ⟨r, (Equiv.swap i j).trans σ, hr, fun l => hσ _⟩
  have hb := score_bound hz hw
  rw [score_swap x z hij] at hb
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  change ‖score x z - a‖ ^ 2 ≤ (score x z).re ^ 2 at hsq
  rw [norm_sub_sq_eq_norm_sq_add_norm_sq_sub_re, Complex.mul_re,
    Complex.conj_re, Complex.sq_norm (score x z), Complex.normSq_apply, hi] at hsq
  have he : ‖a‖ ^ 2 = ‖d‖ ^ 2 * ‖e‖ ^ 2 := by
    rw [show a = conj d * e from rfl, norm_mul, Complex.norm_conj, mul_pow]
  have hp : ‖d‖ ^ 2 * ‖e‖ ^ 2 ≤ 2 * (score x z).re * a.re := by
    rw [← he]
    linarith
  refine ⟨?_, hp⟩
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hij))
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (hr ▸ one_ne_zero)
  have he' : 0 < ‖e‖ := by
    apply norm_pos_iff.mpr
    exact sub_ne_zero.mpr (by
      rw [hσ, hσ]
      exact fun h => hij (σ.injective (hy (mul_left_cancel₀ hr0 h))))
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hp) (by positivity)

/-- For strictly acute data the midpoint argument of Iriart, §3.2, works
exactly. Taking a maximum over pairs gives the sharp control parameter. -/
theorem certified (hn : 0 < n) (hx : Function.Injective x) (hy : Function.Injective y)
    (hz : optimal x y z) : guarantee x z := by
  classical
  refine ⟨acute hx hy hz, ?_⟩
  let u (i : Fin n) := x i + z i
  let v (i : Fin n) := x i - z i
  have hv (i j : Fin n) : dist (v i) (v j) = ‖(x i - x j) - (z i - z j)‖ := by
    rw [dist_eq_norm, show v i - v j = (x i - x j) - (z i - z j) by unfold v; ring]
  have hu (i j : Fin n) : dist (u i) (u j) = ‖(x i - x j) + (z i - z j)‖ := by
    rw [dist_eq_norm, show u i - u j = (x i - x j) + (z i - z j) by unfold u; ring]
  have hlt (i j : Fin n) (hij : i ≠ j) : dist (v i) (v j) < dist (u i) (u j) := by
    rw [hv, hu]
    have hdot := (acute hx hy hz i j hij).1
    have hsq : ‖(x i - x j) - (z i - z j)‖ ^ 2 < ‖(x i - x j) + (z i - z j)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hdot ⊢
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  have hpos (i j : Fin n) (hij : i ≠ j) : 0 < dist (u i) (u j) :=
    dist_nonneg.trans_lt (hlt i j hij)
  have inj : Function.Injective u := by
    intro i j h
    by_contra hij
    exact (dist_pos.mp (hpos i j hij)) h
  let ratio (p : Fin n × Fin n) := dist (v p.1) (v p.2) / dist (u p.1) (u p.2)
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  obtain ⟨⟨i,j⟩, _, hmax⟩ := Finset.exists_max_image _ ratio hne
  let k := ratio (i,j)
  have hk : 0 ≤ k := div_nonneg dist_nonneg dist_nonneg
  have hk1 : k < 1 := by
    by_cases hij : i = j
    · simp [k, ratio, hij]
    exact (div_lt_one (hpos i j hij)).mpr (hlt i j hij)
  have least (c : ℝ) (hc : 0 ≤ c) (h : controlled x z c) : k ≤ c := by
    by_cases hij : i = j
    · simpa [k, ratio, hij] using hc
    apply (div_le_iff₀ (hpos i j hij)).mpr
    rw [hv, hu]
    exact h i j
  let f := Function.extend u v (fun _ => (0 : ℂ))
  have hf (i : Fin n) : f (u i) = v i := inj.extend_apply _ _ i
  have hbound : ∀ a ∈ Set.range u, ∀ b ∈ Set.range u, dist (f a) (f b) ≤ k * dist a b := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    rw [hf, hf]
    by_cases hst : s = t
    · simp [hst]
    exact (div_le_iff₀ (hpos s t hst)).mp (hmax (s,t) (Finset.mem_univ _))
  obtain ⟨g, hg, hg'⟩ := extend_lip hk hbound
  obtain ⟨H, hH, hcontrol, hdist⟩ := lip_homeo hk hk1 hg'
  refine ⟨k, H, hk, hk1, ?_, least, hcontrol, hdist, moving_inj hk hk1 hcontrol⟩
  intro l
  have h := hH (u l)
  rw [hg (Set.mem_range_self l), hf] at h
  rw [show (u l + v l) / 2 = x l by unfold u v; ring,
    show (u l - v l) / 2 = z l by unfold u v; ring] at h
  exact h

end OMA.S_mo_49577

open OMA.S_mo_49577

theorem OMA.solution : type_of% @OMA.S_mo_49577.main := by
  refine ⟨⟨cell, tile⟩, ?_, ?_⟩
  · intro n hn x y hx hy
    exact ⟨optimal_exists x y, fun _ hz => certified hn hx hy hz⟩
  · intro n hn x P o hx hP
    have hy : Function.Injective (fun i => lattice (P i) - o) := by
      intro i j h
      exact hP (lattice_inj (sub_left_inj.mp h))
    obtain ⟨z, hz⟩ := optimal_exists x (fun i => lattice (P i) - o)
    exact ⟨z, hz, certified hn hx hy hz⟩

