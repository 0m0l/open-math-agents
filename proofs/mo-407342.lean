import OMAStatements.S_mo_407342
import Mathlib.Tactic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Convex.Combination

open OMA.S_mo_407342
namespace Balls

lemma hartogs (m : ℕ) (a b : ℂ) (r s : ℝ) :
    twoBallsUnion m a r b s =
      hartogsDomain m (openDisc a r ∪ openDisc b s) (twoBallsPotential a r b s) := by
  have E (c z : ℂ) (t : ℝ) (h : Complex.normSq (z - c) < t ^ 2) :
      Real.exp (-2 * ballPotential c t z) = t ^ 2 - Complex.normSq (z - c) := by
    unfold ballPotential
    rw [← mul_assoc, show (-2 : ℝ) * -(1 / 2) = 1 by norm_num, one_mul,
      Real.exp_log (sub_pos.mpr h)]
  ext z
  have hn : 0 ≤ normSqVec z.2 := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  simp only [twoBallsUnion, Set.mem_union, openBallCn, Set.mem_ofPred_eq, distSqCn, sub_zero,
    hartogsDomain, openDisc, twoBallsPotential]
  by_cases h : Complex.normSq (z.1 - a) < r ^ 2
  · rw [if_pos h, and_iff_right (Or.inl h)]
    by_cases k : Complex.normSq (z.1 - b) < s ^ 2
    · have anti : Antitone (fun x : ℝ => Real.exp (-2 * x)) := by
        intro x y le
        exact Real.exp_le_exp.mpr (by linarith)
      rw [if_pos k, anti.map_min, E _ _ _ h, E _ _ _ k, lt_max_iff]
      constructor <;> rintro (t | t) <;> [left; right; left; right] <;> linarith
    · rw [if_neg k, E _ _ _ h]
      constructor
      · rintro (t | t) <;> linarith
      · intro t; left; linarith
  · rw [if_neg h]
    by_cases k : Complex.normSq (z.1 - b) < s ^ 2
    · rw [and_iff_right (Or.inr k), E _ _ _ k]
      constructor
      · rintro (t | t) <;> linarith
      · intro t; right; linarith
    · simp only [h, k, or_self, false_and, iff_false, not_or]
      constructor <;> linarith

lemma mean {d : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w (d + 1))
    (c : Fin (d + 1) → ℂ) :
    (∑ j ∈ Finset.range (d + 1), ((↑(d + 1 : ℕ) : ℝ)⁻¹) • evalPoly c (w ^ j)) =
      evalPoly c 0 := by
  rw [← Finset.smul_sum]
  unfold evalPoly
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  by_cases hk : k.val = 0
  · have hn : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    simp only [hk, pow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    field_simp
  · have hg := geom_sum_mul (w ^ k.val) (d + 1)
    rw [← pow_mul, mul_comm k.val, pow_mul, hw.pow_eq_one, one_pow, sub_self] at hg
    have hz := (mul_eq_zero.mp hg).resolve_right
      (sub_ne_zero.mpr (hw.pow_ne_one_of_pos_of_lt hk k.isLt))
    simp_rw [show ∀ j : ℕ, (w ^ j) ^ k.val = (w ^ k.val) ^ j from
      fun j => by rw [← pow_mul, mul_comm, pow_mul]]
    rw [hz, zero_pow hk, mul_zero, smul_zero]

lemma closed {m : ℕ} {S : Set (ℂ × (Fin m → ℂ))} (h : Convex ℝ S) :
    PolyDiscClosed S := by
  intro d c f H
  obtain ⟨w, hw⟩ : ∃ w : ℂ, IsPrimitiveRoot w (d + 1) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero d)⟩
  let t := (↑(d + 1 : ℕ) : ℝ)⁻¹
  have ht : ∑ _j ∈ Finset.range (d + 1), t = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have he : (∑ j ∈ Finset.range (d + 1), t • evalPolyDisc c f (w ^ j)) =
      evalPolyDisc c f 0 := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact mean hw c
    · funext i
      rw [Prod.snd_sum, Finset.sum_apply]
      exact mean hw (f i)
  rw [← he]
  apply h.sum_mem (fun _ _ => by unfold t; positivity) ht
  intro j _
  apply H
  rw [Complex.normSq_eq_norm_sq, norm_pow, hw.norm'_eq_one (Nat.succ_ne_zero d),
    one_pow, one_pow]

lemma mix {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v = 1) (x y : ℂ) :
    Complex.normSq (u • x + v • y) ≤ u * Complex.normSq x + v * Complex.normSq y := by
  have e : Complex.normSq (u • x + v • y) + u*v*Complex.normSq (x-y) =
      (u+v)*(u*Complex.normSq x + v*Complex.normSq y) := by
    simp [Complex.real_smul, Complex.normSq_apply]
    ring
  rw [h, one_mul] at e
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hu hv) (Complex.normSq_nonneg _))) e.le

lemma combine {m : ℕ} {u v R : ℝ} {x y c b : ℂ × (Fin m → ℂ)}
    (hx : distSqCn x c < R ^ 2) (hy : distSqCn y b < R ^ 2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v = 1) :
    distSqCn (u • x + v • y) (u • c + v • b) < R ^ 2 := by
  have hm := mix hu hv h (x.1 - c.1) (y.1 - b.1)
  have hf := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mix hu hv h (x.2 i - c.2 i) (y.2 i - b.2 i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hf
  calc
    _ ≤ u * distSqCn x c + v * distSqCn y b := by
      simp only [distSqCn, normSqVec, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Pi.add_apply, Pi.smul_apply, add_sub_add_comm, ← smul_sub]
      linarith only [hm, hf]
    _ < R ^ 2 := by
      rcases hu.eq_or_lt with he | hp
      · rw [← he, show v = 1 by linarith, zero_mul, zero_add, one_mul]
        exact hy
      · nlinarith only [mul_lt_mul_of_pos_left hx hp, mul_le_mul_of_nonneg_left hy.le hv,
          congrArg (fun t => t * R ^ 2) h]

lemma ball (m : ℕ) (c : ℂ × (Fin m → ℂ)) (R : ℝ) :
    PolyDiscClosed (openBallCn c R) := by
  apply closed
  intro x hx y hy u v hu hv h
  have e := combine (c := c) (b := c) (x := x) (y := y) (R := R) hx hy hu hv h
  rw [← add_smul, h, one_smul] at e
  exact e

lemma side (a : ℝ) (z : ℂ) :
    ∃ c : ℂ, (c = -(a : ℂ) ∨ c = (a : ℂ)) ∧
      Complex.normSq (z - c) = Complex.normSq z + a^2 - 2*a*|z.re| := by
  rcases le_total 0 z.re with h | h
  · refine ⟨a, Or.inr rfl, ?_⟩
    rw [abs_of_nonneg h]
    simp [Complex.normSq_apply]
    ring
  · refine ⟨-(a : ℂ), Or.inl rfl, ?_⟩
    rw [abs_of_nonpos h]
    simp [Complex.normSq_apply]
    ring

lemma inside {m : ℕ} {a R : ℝ} {z : ℂ × (Fin m → ℂ)}
    (h : Complex.normSq z.1 + normSqVec z.2 < R^2 - a^2 + 2*a*|z.1.re|) :
    z ∈ twoBallsUnion m (-(a : ℂ)) R a R := by
  obtain ⟨c, hc, e⟩ := side a z.1
  have H : z ∈ openBallCn (c, fun _ => 0) R := by
    simp only [openBallCn, Set.mem_ofPred_eq, distSqCn, sub_zero, e]
    linarith
  rcases hc with rfl | rfl
  · exact Or.inl H
  · exact Or.inr H

lemma quad (u b : ℝ) {z : ℂ} (hz : Complex.normSq z = 1) :
    Complex.normSq ((u : ℂ) + b * z^2) = u^2 + b^2 + 2*u*b*(2*|z.re|^2 - 1) := by
  have e : (z^2).re = 2*|z.re|^2 - 1 := by
    rw [sq_abs, sq z, Complex.mul_re]
    rw [Complex.normSq_apply] at hz
    linarith
  have f : Complex.normSq (z^2) = 1 := by rw [map_pow, hz, one_pow]
  calc
    _ = u^2 + b^2 * Complex.normSq (z^2) + 2*u*b*(z^2).re := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    _ = _ := by rw [f, mul_one, e]

set_option maxHeartbeats 600000 in
lemma discs (m : ℕ) (hm : 0 < m) (a R : ℝ) (ha : 0 < a) (haR : a < R) :
    ∃ (d : ℕ) (c : Fin (d + 1) → ℂ) (f : ℝ → Fin m → Fin (d + 1) → ℂ),
      (∀ z : ℂ, Complex.normSq z ≤ 1 →
        evalPolyDisc c (f 0) z ∈ twoBallsUnion m (-(a : ℂ)) R a R) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ z : ℂ, Complex.normSq z = 1 →
        evalPolyDisc c (f t) z ∈ twoBallsUnion m (-(a : ℂ)) R a R) ∧
      evalPolyDisc c (f 1) 0 ∉ twoBallsUnion m (-(a : ℂ)) R a R := by
  let u := Real.sqrt (R^2 - a^2)
  have hU : 0 < R^2 - a^2 := by nlinarith
  have hu : 0 < u := Real.sqrt_pos.mpr hU
  have hu2 : u^2 = R^2 - a^2 := Real.sq_sqrt hU.le
  let r := min (a/2) (u/2)
  have hr : 0 < r := by unfold r; positivity
  have hra : r ≤ a/2 := min_le_left _ _
  have hru : r < u := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let b := r^2/u
  have hb : 0 < b := by unfold b; positivity
  have he : u*b = r^2 := mul_div_cancel₀ _ hu.ne'
  have hbr : b < r := by
    unfold b
    rw [div_lt_iff₀ hu]
    nlinarith
  let i : Fin m := ⟨0, hm⟩
  let c : Fin 3 → ℂ := ![0, r, 0]
  let f : ℝ → Fin m → Fin 3 → ℂ := fun t j =>
    if j = i then ![(t : ℂ)*u, 0, (t : ℂ)*b] else 0
  have hc (z : ℂ) : evalPoly c z = (r : ℂ)*z := by
    simp [c, evalPoly, Fin.sum_univ_succ]
  have hf (t : ℝ) (z : ℂ) : normSqVec (fun j => evalPoly (f t j) z) =
      t^2 * Complex.normSq ((u : ℂ) + b*z^2) := by
    unfold normSqVec
    rw [Finset.sum_eq_single i]
    · have h : evalPoly (f t i) z = (t : ℂ)*((u : ℂ) + b*z^2) := by
        simp [f, evalPoly, Fin.sum_univ_succ]
        ring
      dsimp only
      rw [h, map_mul, Complex.normSq_ofReal, sq t]
    · intro j _ hj
      simp [f, hj, evalPoly]
    · simp
  refine ⟨2, c, f, ?_, ?_, ?_⟩
  · intro z hz
    apply inside
    simp only [evalPolyDisc, hc, hf, map_mul, Complex.normSq_ofReal, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, add_zero]
    nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg r),
      mul_nonneg ha.le (abs_nonneg (((r : ℂ)*z).re))]
  · intro t ht ht' z hz
    apply inside
    simp only [evalPolyDisc, hc, hf, map_mul, Complex.normSq_ofReal, hz, mul_one,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      abs_mul, abs_of_pos hr]
    have hs : |z.re| ≤ 1 := by
      rw [Complex.normSq_apply] at hz
      nlinarith [sq_abs z.re, sq_nonneg z.im]
    have hbound : 4*r^2*|z.re|^2 ≤ 2*a*(r*|z.re|) := by
      have e1 : 2*r*|z.re| ≤ a := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right e1 (mul_nonneg hr.le (abs_nonneg z.re))]
    have hle := mul_le_of_le_one_left (Complex.normSq_nonneg ((u : ℂ) + b*z^2))
      (show t^2 ≤ 1 by nlinarith)
    rw [quad u b hz] at hle ⊢
    rw [show 2*u*b = 2*r^2 by linarith] at hle ⊢
    nlinarith only [hbound, hu2, hle, hb, hr, hbr]
  · simp only [twoBallsUnion, Set.mem_union, openBallCn, Set.mem_ofPred_eq, distSqCn,
      evalPolyDisc, sub_zero, hc, hf, mul_zero, zero_sub, Complex.normSq_neg,
      Complex.normSq_ofReal, one_pow, one_mul, not_or, not_lt]
    norm_num [Complex.normSq_ofReal]
    nlinarith

lemma logBound {U r s : ℝ} (hU : 0 < U) (hr : 0 < r) (hrU : 16*r^2 ≤ U)
    (hs : s^2 ≤ r^2) :
    (6*s^2 - 2*r^2)/U < Real.log (U - r^2 + 16*s^2) - Real.log U := by
  let V := U - r^2 + 16*s^2
  have h₁ : U < 2*V := by unfold V; nlinarith
  have h₂ : V ≤ 2*U := by unfold V; linarith
  have hv : 0 < V := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hU hv)
  rw [Real.log_div hU.ne' hv.ne'] at hlog
  refine lt_of_lt_of_le (b := (V-U)/V) ?_ ?_
  · rw [div_lt_div_iff₀ hU hv]
    have e : V - U = 16*s^2 - r^2 := by unfold V; ring
    rw [e]
    linarith only [mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos hr),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg s), mul_nonneg hU.le (sq_nonneg s)]
  · rw [sub_div, div_self hv.ne']
    linarith

lemma seam (a R : ℝ) (ha : 0 < a) (haR : a < R) :
    ∃ r C L : ℝ, 0 < r ∧ 0 < L ∧
      (∀ z : ℂ, Complex.normSq z = r^2 →
        z ∈ openDisc (-(a : ℂ)) R ∪ openDisc a R ∧
        twoBallsPotential (-(a : ℂ)) R a R z < C - L * (z^2).re) ∧
      C < twoBallsPotential (-(a : ℂ)) R a R 0 := by
  let U := R^2 - a^2
  have hU : 0 < U := by unfold U; nlinarith
  let r := min (a/8) (Real.sqrt U/4)
  have hr : 0 < r := by unfold r; positivity
  have hra : r ≤ a/8 := min_le_left _ _
  have hrU : 16*r^2 ≤ U := by
    have h : r ≤ Real.sqrt U/4 := min_le_right _ _
    nlinarith [Real.sq_sqrt hU.le]
  refine ⟨r, -(1/2)*Real.log U - r^2/(2*U), 3/(2*U), hr, by positivity, ?_, ?_⟩
  · intro z hz
    obtain ⟨c, hc, he⟩ := side a z
    have hs : |z.re|^2 ≤ r^2 := by
      rw [Complex.normSq_apply] at hz
      rw [sq_abs]
      nlinarith [sq_nonneg z.im]
    have ha' : |z.re| ≤ r := by nlinarith
    have hb : U - r^2 + 16*|z.re|^2 ≤ R^2 - Complex.normSq (z-c) := by
      rw [he, hz]
      unfold U
      nlinarith [abs_nonneg z.re]
    have hp : 0 < U - r^2 + 16*|z.re|^2 := by nlinarith
    have hd := sub_pos.mp (hp.trans_le hb)
    have hnear : z ∈ openDisc (-(a : ℂ)) R ∪ openDisc a R ∧
        twoBallsPotential (-(a : ℂ)) R a R z ≤ ballPotential c R z := by
      unfold twoBallsPotential
      rcases hc with rfl | rfl
      · refine ⟨Or.inl hd, ?_⟩
        rw [if_pos hd]
        split
        · exact min_le_left _ _
        · exact le_rfl
      · refine ⟨Or.inr hd, ?_⟩
        rw [if_pos hd]
        split
        · exact min_le_right _ _
        · exact le_rfl
    refine ⟨hnear.1, lt_of_le_of_lt hnear.2 ?_⟩
    have hl := logBound hU hr hrU hs
    have hl' := Real.log_le_log hp hb
    have e : (6*|z.re|^2 - 2*r^2)/U =
        2*(r^2/(2*U) + 3/(2*U)*(z^2).re) := by
      rw [Complex.normSq_apply] at hz
      rw [sq_abs, sq z, Complex.mul_re]
      field_simp
      linarith
    rw [e] at hl
    unfold ballPotential
    linarith
  · have h : a^2 < R^2 := by nlinarith
    simp only [twoBallsPotential, ballPotential, zero_sub, Complex.normSq_neg,
      Complex.normSq_ofReal, if_pos h, min_self, ← sq a]
    apply sub_lt_self
    positivity

lemma capsule (m : ℕ) (a R : ℝ) (ha : 0 < a) (haR : a < R) :
    twoBallsUnion m (-(a : ℂ)) R a R ⊆ symmetricCapsule m a R ∧
    PolyDiscClosed (symmetricCapsule m a R) ∧
    ∃ q : ℂ, (q, fun _ : Fin m => (0 : ℂ)) ∈ symmetricCapsule m a R ∧
      q ∉ openDisc (-(a : ℂ)) R ∪ openDisc a R ∧
      (∀ z ∈ twoBallsUnion m (-(a : ℂ)) R a R, z.1 - q ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro z (h | h)
    · exact ⟨-a, le_rfl, by linarith, by rw [Complex.ofReal_neg]; exact h⟩
    · exact ⟨a, by linarith, le_rfl, h⟩
  · apply closed
    rintro x ⟨s, hs, hs', hx⟩ y ⟨t, ht, ht', hy⟩ u v hu hv h
    have hi := convex_Icc (-a) a (show s ∈ Set.Icc (-a) a from ⟨hs, hs'⟩)
      (show t ∈ Set.Icc (-a) a from ⟨ht, ht'⟩) hu hv h
    refine ⟨u*s + v*t, hi.1, hi.2, ?_⟩
    have H := combine hx hy hu hv h
    have hz : (fun _ : Fin m => (0 : ℂ)) = 0 := rfl
    simpa [Prod.smul_mk, Prod.mk_add_mk, Complex.real_smul, hz] using H
  · let y := Real.sqrt (R^2 - a^2)
    have hy : y^2 = R^2 - a^2 := Real.sq_sqrt (by nlinarith)
    let q : ℂ := ⟨0,y⟩
    have hq : q ∉ openDisc (-(a : ℂ)) R ∪ openDisc a R := by
      simp [openDisc, q, Complex.normSq_apply]
      nlinarith
    refine ⟨q, ⟨0, by linarith, by linarith, ?_⟩, hq, ?_⟩
    · simp [distSqCn, normSqVec, q, Complex.normSq_apply]
      nlinarith
    · intro z hz e
      rw [hartogs] at hz
      exact hq (sub_eq_zero.mp e ▸ hz.1)

lemma weights {A B x y : ℝ} (ha : 0 < A) (hb : 0 < B) :
    (x ≤ A ∧ y ≤ B ∧ x/A + y/B ≤ 1) ↔
      ∀ p q : ℕ, (p : ℝ)*x + (q : ℝ)*y ≤ max (p*A) (q*B) := by
  have e : x/A + y/B ≤ 1 ↔ x*B + y*A ≤ A*B := by
    rw [div_add_div _ _ ha.ne' hb.ne', div_le_one (mul_pos ha hb)]
    ring_nf
  rw [e]
  constructor
  · rintro ⟨hx, hy, h⟩ p q
    rcases le_total ((p : ℝ)*A) (q*B) with hq | hp
    · rw [max_eq_right hq]
      apply le_of_mul_le_mul_right _ hb
      linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) p),
        mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hy)]
    · rw [max_eq_left hp]
      apply le_of_mul_le_mul_right _ ha
      linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) q),
        mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hx)]
  · intro h
    have hx : x ≤ A := by simpa [max_eq_left ha.le] using h 1 0
    have hy : y ≤ B := by simpa [max_eq_right hb.le] using h 0 1
    refine ⟨hx, hy, ?_⟩
    by_contra! hbad
    obtain ⟨q, hq⟩ := exists_nat_gt (A*(A-x)/(x*B + y*A - A*B))
    rw [div_lt_iff₀ (sub_pos.mpr hbad)] at hq
    let p := ⌊(q : ℝ)*B/A⌋₊ + 1
    have hp : (q : ℝ)*B < p*A := by
      rw [← div_lt_iff₀ ha]
      unfold p
      push_cast
      exact Nat.lt_floor_add_one _
    have hp' : (p : ℝ)*A ≤ q*B + A := by
      have hl := (le_div_iff₀ ha).mp (Nat.floor_le (show 0 ≤ (q : ℝ)*B/A by positivity))
      unfold p
      push_cast
      linarith
    have H := h p q
    rw [max_eq_left hp.le] at H
    linarith only [hq, mul_le_mul_of_nonneg_right hp' (sub_nonneg.mpr hx),
      mul_le_mul_of_nonneg_right H ha.le]

lemma logTest {r s R S x y : ℝ} (hr : 0 < r) (hrR : r < R) (hs : 0 < s) (hsS : s < S)
    (hx : 0 < x) (hy : 0 < y) :
    (x ≤ R ∧ y ≤ S ∧ Real.log (x/r)/Real.log (R/r) + Real.log (y/s)/Real.log (S/s) ≤ 1) ↔
      ∀ p q : ℕ, x^p*y^q ≤ max (r^p*S^q) (R^p*s^q) := by
  have hR := hr.trans hrR
  have hS := hs.trans hsS
  have ha := Real.log_pos ((one_lt_div hr).mpr hrR)
  have hb := Real.log_pos ((one_lt_div hs).mpr hsS)
  rw [← div_le_div_iff_of_pos_right hr (a := x) (b := R),
      ← div_le_div_iff_of_pos_right hs (a := y) (b := S),
      ← Real.log_le_log_iff (div_pos hx hr) (div_pos hR hr),
      ← Real.log_le_log_iff (div_pos hy hs) (div_pos hS hs), weights ha hb]
  refine forall_congr' fun p => forall_congr' fun q => ?_
  have em (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      Real.log (u^p*v^q) = p*Real.log u + q*Real.log v := by
    rw [Real.log_mul (pow_pos hu p).ne' (pow_pos hv q).ne', Real.log_pow, Real.log_pow]
  rw [le_max_iff, le_max_iff,
    ← Real.log_le_log_iff (mul_pos (pow_pos hx p) (pow_pos hy q))
      (mul_pos (pow_pos hr p) (pow_pos hS q)),
    ← Real.log_le_log_iff (mul_pos (pow_pos hx p) (pow_pos hy q))
      (mul_pos (pow_pos hR p) (pow_pos hs q)),
    em _ _ hx hy, em _ _ hr hS, em _ _ hR hs, Real.log_div hx.ne' hr.ne',
    Real.log_div hy.ne' hs.ne', Real.log_div hR.ne' hr.ne', Real.log_div hS.ne' hs.ne',
    or_comm]
  apply or_congr <;> constructor <;> intro H <;> linarith

lemma bidiscs (r S R s : ℝ) (hr : 0 < r) (hrR : r < R) (hs : 0 < s) (hsS : s < S) :
    (∀ z : ℂ × ℂ, z.1 ≠ 0 → z.2 ≠ 0 →
      (brosGlaserClosedLogHull r S R s z ↔ bidiscMonomialHull r S R s z)) ∧
    openBidisc r S ∪ openBidisc R s ⊆ brosGlaserOpenLogHull r S R s ∧
    ∃ z : ℂ × ℂ, z ∈ brosGlaserOpenLogHull r S R s ∧ z ∉ openBidisc r S ∪ openBidisc R s := by
  have hR := hr.trans hrR
  have hS := hs.trans hsS
  have hp (z : ℂ) (hz : z ≠ 0) : 0 < Real.sqrt (Complex.normSq z) :=
    Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hz)
  have small {z : ℂ} {a b : ℝ} (hz : z ≠ 0) (ha : 0 < a) (hab : a < b)
      (h : Complex.normSq z < a^2) :
      Real.log (Real.sqrt (Complex.normSq z)/a) / Real.log (b/a) < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg (div_pos (hp z hz) ha)
      ((div_lt_one ha).mpr ((Real.sqrt_lt' ha).mpr h))) (Real.log_pos ((one_lt_div ha).mpr hab))
  have large {z : ℂ} {a b : ℝ} (hz : z ≠ 0) (ha : 0 < a) (hab : a < b)
      (h : Complex.normSq z < b^2) :
      Real.log (Real.sqrt (Complex.normSq z)/a) / Real.log (b/a) < 1 := by
    rw [div_lt_one (Real.log_pos ((one_lt_div ha).mpr hab))]
    exact Real.log_lt_log (div_pos (hp z hz) ha)
      (div_lt_div_of_pos_right ((Real.sqrt_lt' (ha.trans hab)).mpr h) ha)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz hw
    unfold brosGlaserClosedLogHull bidiscMonomialHull
    rw [← Real.sqrt_le_left hR.le, ← Real.sqrt_le_left hS.le]
    exact logTest hr hrR hs hsS (hp _ hz) (hp _ hw)
  · intro z h
    have H : Complex.normSq z.1 < R^2 ∧ Complex.normSq z.2 < S^2 := by
      rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact ⟨by nlinarith, h₂⟩
      · exact ⟨h₁, by nlinarith⟩
    refine ⟨H.1, H.2, ?_⟩
    by_cases hz : z.1 = 0
    · exact Or.inl hz
    by_cases hw : z.2 = 0
    · exact Or.inr (Or.inl hw)
    right; right
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · linarith only [small hz hr hrR h₁, large hw hs hsS h₂]
    · linarith only [large hz hr hrR h₁, small hw hs hsS h₂]
  · refine ⟨((r : ℂ), (s : ℂ)), ?_, ?_⟩
    · simp only [brosGlaserOpenLogHull, Set.mem_ofPred_eq, Complex.normSq_ofReal, ← sq r,
        ← sq s, Real.sqrt_sq hr.le, Real.sqrt_sq hs.le, Real.log_div_self, zero_div, add_zero]
      exact ⟨by nlinarith, by nlinarith, Or.inr (Or.inr zero_lt_one)⟩
    · simp [openBidisc, Complex.normSq_ofReal, sq]

end Balls

theorem OMA.solution : type_of% @OMA.S_mo_407342.main :=
  ⟨Balls.hartogs, Balls.ball, Balls.discs, Balls.seam, Balls.capsule, Balls.bidiscs⟩
