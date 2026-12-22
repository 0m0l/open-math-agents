import OMAStatements.S_mo_294882
import Mathlib

/-
The sharp isoperimetric inequality for compact sets: an elementary proof

Question: Piotr Hajłasz, Isoperimetric inequality and geometric measure theory, MathOverflow 294882,
https://mathoverflow.net/questions/294882 : Is there a simple proof of the following result?
If K is a compact subset of R^n, then |K|^((n-1)/n) <= n^(-1) ω_n^(-1/n) H^(n-1)(∂K).
(∂K is the topological boundary, nothing is assumed about its regularity.) The theorem is known; the proof
that is described in the question uses the theory of sets of finite perimeter (De Giorgi, Federer; see the
book of Ambrosio, Fusco and Pallara).

The proof below uses only the Brunn-Minkowski inequality, the definition of the Hausdorff measure and
Tonelli's theorem. Everything is proved here from Mathlib.

Conventions: n = d + 1 >= 2; B(x,r) is the closed ball; ω_k is the volume of the unit ball of R^k;
H = (ω_d / 2^d) μH[d] is the normalized d-dimensional Hausdorff measure, where μH[d] is the measure of
Mathlib (built with diam^d); K is compact. We may assume that H(∂K) is finite.

Step 1 (Brunn-Minkowski inequality). If A, B are nonempty compact subsets of R, then |A+B| >= |A| + |B|,
because A+B contains the translates A + min B and max A + B, which have only one point in common. The
Prekopa-Leindler inequality on R follows by integration over the superlevel sets of the normalized
functions and the inequality between the arithmetic and the geometric mean; the inequality on R^n follows
by induction on n with Tonelli's theorem. Indicator functions give |l A + (1-l) B| >= |A|^l |B|^(1-l),
and scaling gives for a compact set A with |A| > 0 and for r > 0
  |A + B(0,r)| >= (|A|^(1/n) + r ω_n^(1/n))^n >= |A| + n r ω_n^(1/n) |A|^((n-1)/n).

Step 2 (isodiametric inequality). |S| <= ω_n (diam S / 2)^n for every S in R^n: if C is the closure of S,
then (C - C)/2 lies in B(0, diam S / 2), and |(C - C)/2| >= |C| by Step 1.

Step 3 (sweeping). Let S be any subset of R^n with H(S) finite, and let v be a vector. The set sweep(S,v)
of all y such that the segment [y, y+v] meets S has outer measure at most |v| H(S). Proof: given r > 0,
cover S by sets T_i of diameter at most r such that the sum of the numbers diam(T_i)^d is at most
μH[d](S) + r. A reflection maps v to a multiple of the first unit vector, so let v have this direction.
Then sweep(T_i,v) lies in the product of an interval of length |v| + diam T_i and the closure of the
projection of T_i along v, and by Step 2 (in R^d) the latter has measure at most ω_d (diam T_i / 2)^d.
Sum over i and let r tend to 0.

Step 4 (moving a ball). Let ε > 0, h > 0, U(x) = |K ∩ B(x,ε)| and V(x) = U(x) + h H(∂K ∩ B(x,ε+h)).
If |v| <= h, then U(x+v) <= V(x). Indeed, by translation U(x+v) is the measure of the set of all y in
B(x,ε) with y+v in K. If such a point y is not in K, then the segment [y,y+v] meets ∂K, in a point of
B(x,ε+h), so y lies in sweep(∂K ∩ B(x,ε+h), v), and Step 3 applies.

Step 5 (superlevel sets). Step 4 says that {U >= t} + B(0,h) is contained in {V >= t}. For t > 0 the set
{U >= t} is compact, and for 0 < t <= |B(0,ε)| it contains K_ε = {x : B(x,ε) is contained in K}. If
|K_ε| > 0, then Step 1 gives |{V >= t}| >= |{U >= t}| + n h ω_n^(1/n) |K_ε|^((n-1)/n) for these t; for all
other t > 0 we have |{V >= t}| >= |{U >= t}|. Integration over t gives
  ∫V >= ∫U + n h ω_n^(1/n) |K_ε|^((n-1)/n) |B(0,ε)|.

Step 6 (Tonelli). ∫V = ∫U + h H(∂K) |B(0,ε+h)|, and ∫U = |K| |B(0,ε)| is finite. With Step 5:
  n ω_n^(1/n) |K_ε|^((n-1)/n) ε^n <= H(∂K) (ε+h)^n.

Step 7 (limits). Let h tend to 0: n ω_n^(1/n) |K_ε|^((n-1)/n) <= H(∂K). Let ε tend to 0: the sets K_ε
increase to the interior of K, and |∂K| = 0 by Step 3 with v = 0, so |K_ε| tends to |K|. This is the claim.

Credits: the question is by Piotr Hajłasz. Step 1 is the standard proof of the Prekopa-Leindler and
Brunn-Minkowski inequalities (Prekopa, Leindler; see the survey of Gardner, Bull. Amer. Math. Soc. 39, 2002),
Step 2 is the standard proof of the inequality of Bieberbach. Steps 3 to 7 replace the structure theory of
sets of finite perimeter. The inequality with a constant that is not sharp has an elementary proof by
H. Vogt and J. Voigt, On Hausdorff measure and an inequality due to Maz'ya, arXiv:1910.07837 (2019).
Formal proofs of a statement of this kind have been announced before: the leaderboard of lean-eval
(problem isoperimetric_inequality) lists solutions by four systems (July to September 2026), whose
sources are not public. Nothing from there, and nothing from other Lean developments of the
Brunn-Minkowski inequality, was used here.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsoK

/-- One-dimensional Brunn-Minkowski inequality for compact sets. -/
lemma bm_one_compact {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (nA : A.Nonempty) (nB : B.Nonempty) : volume A + volume B ≤ volume (A + B) := by
  have ha : sSup A ∈ A := hA.sSup_mem nA
  have hb : sInf B ∈ B := hB.sInf_mem nB
  set a := sSup A
  set b := sInf B
  have h1 : volume ((fun x => x + b) '' A) = volume A := by
    rw [Set.image_add_right]; exact measure_preimage_add_right _ _ _
  have h2 : volume ((fun x => x + a) '' B) = volume B := by
    rw [Set.image_add_right]; exact measure_preimage_add_right _ _ _
  have hdisj : AEDisjoint volume ((fun x => x + b) '' A) ((fun x => x + a) '' B) := by
    have hsub : ((fun x => x + b) '' A) ∩ ((fun x => x + a) '' B) ⊆ {a + b} := by
      rintro x ⟨⟨u, hu, rfl⟩, ⟨w, hw, hwx⟩⟩
      have h3 : u ≤ a := le_csSup hA.bddAbove hu
      have h4 : b ≤ w := csInf_le hB.bddBelow hw
      simp only [mem_singleton_iff]
      simp only at hwx
      linarith
    exact measure_mono_null hsub (by simp)
  have hm : NullMeasurableSet ((fun x => x + a) '' B) volume :=
    ((hB.image (by fun_prop)).measurableSet).nullMeasurableSet
  calc volume A + volume B = volume ((fun x => x + b) '' A) + volume ((fun x => x + a) '' B) := by
        rw [h1, h2]
    _ = volume (((fun x => x + b) '' A) ∪ ((fun x => x + a) '' B)) := (measure_union₀ hm hdisj).symm
    _ ≤ volume (A + B) := by
        apply measure_mono
        rintro x (⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact Set.add_mem_add hu hb
        · exact ⟨a, ha, w, hw, add_comm a w⟩

/-- The one-dimensional inequality for measurable sets, in the form used for level sets. -/
lemma bm_one {S T W : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (nS : S.Nonempty) (nT : T.Nonempty) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (h : ∀ x ∈ S, ∀ y ∈ T, l * x + (1 - l) * y ∈ W) :
    ENNReal.ofReal l * volume S + ENNReal.ofReal (1 - l) * volume T ≤ volume W := by
  obtain ⟨x0, hx0⟩ := nS
  obtain ⟨y0, hy0⟩ := nT
  have key : ∀ C D : Set ℝ, C ⊆ S → IsCompact C → D ⊆ T → IsCompact D →
      ENNReal.ofReal l * volume C + ENNReal.ofReal (1 - l) * volume D ≤ volume W := by
    intro C D hCS hC hDT hD
    have hC' : IsCompact (insert x0 C) := hC.insert x0
    have hD' : IsCompact (insert y0 D) := hD.insert y0
    have e1 : volume (l • insert x0 C) = ENNReal.ofReal l * volume (insert x0 C) := by
      rw [Measure.addHaar_smul]; simp [abs_of_pos hl0]
    have e2 : volume ((1 - l) • insert y0 D) = ENNReal.ofReal (1 - l) * volume (insert y0 D) := by
      rw [Measure.addHaar_smul]; simp [abs_of_pos (sub_pos.2 hl1)]
    calc ENNReal.ofReal l * volume C + ENNReal.ofReal (1 - l) * volume D
        ≤ ENNReal.ofReal l * volume (insert x0 C) + ENNReal.ofReal (1 - l) * volume (insert y0 D) := by
          gcongr <;> exact subset_insert _ _
      _ = volume (l • insert x0 C) + volume ((1 - l) • insert y0 D) := by rw [e1, e2]
      _ ≤ volume (l • insert x0 C + (1 - l) • insert y0 D) :=
          bm_one_compact (hC'.smul l) (hD'.smul (1 - l))
            ((insert_nonempty _ _).smul_set) ((insert_nonempty _ _).smul_set)
      _ ≤ volume W := by
          apply measure_mono
          rintro z ⟨u, ⟨x, hx, rfl⟩, w, ⟨y, hy, rfl⟩, rfl⟩
          have hx' : x ∈ S := by
            rcases hx with rfl | hx
            · exact hx0
            · exact hCS hx
          have hy' : y ∈ T := by
            rcases hy with rfl | hy
            · exact hy0
            · exact hDT hy
          exact h x hx' y hy'
  have eS : ∀ S : Set ℝ, MeasurableSet S →
      volume S = ⨆ K : {K : Set ℝ // K ⊆ S ∧ IsCompact K}, volume (K : Set ℝ) := by
    intro S hS
    rw [hS.measure_eq_iSup_isCompact, iSup_subtype]
    simp only [iSup_and]
  have n1 : Nonempty {K : Set ℝ // K ⊆ S ∧ IsCompact K} := ⟨⟨∅, empty_subset _, isCompact_empty⟩⟩
  have n2 : Nonempty {K : Set ℝ // K ⊆ T ∧ IsCompact K} := ⟨⟨∅, empty_subset _, isCompact_empty⟩⟩
  rw [eS S hS, eS T hT, ENNReal.mul_iSup, ENNReal.mul_iSup]
  exact ENNReal.iSup_add_iSup_le fun i j => key i j i.2.1 i.2.2 j.2.1 j.2.2

/-- Normalized one-dimensional Prekopa-Leindler inequality (arithmetic form). -/
lemma pl_one_norm {f g h : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) (h0 : ∀ x, 0 ≤ h x)
    (f1 : ∀ x, f x ≤ 1) (g1 : ∀ x, g x ≤ 1)
    (fs : ∀ t < 1, ∃ x, t < f x) (gs : ∀ t < 1, ∃ x, t < g x)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (H : ∀ t : ℝ, 0 < t → ∀ x y, t < f x → t < g y → t < h (l * x + (1 - l) * y)) :
    ENNReal.ofReal l * (∫⁻ x, ENNReal.ofReal (f x)) +
      ENNReal.ofReal (1 - l) * (∫⁻ x, ENNReal.ofReal (g x)) ≤ ∫⁻ x, ENNReal.ofReal (h x) := by
  rw [lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall f0) hf.aemeasurable,
    lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall g0) hg.aemeasurable,
    lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall h0) hh.aemeasurable]
  have mf : Measurable fun t : ℝ => volume {x | t < f x} :=
    Antitone.measurable fun s t hst => measure_mono fun x hx => lt_of_le_of_lt hst hx
  have mg : Measurable fun t : ℝ => volume {x | t < g x} :=
    Antitone.measurable fun s t hst => measure_mono fun x hx => lt_of_le_of_lt hst hx
  rw [← lintegral_const_mul _ mf, ← lintegral_const_mul _ mg,
    ← lintegral_add_left (mf.const_mul _)]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  have ht0 : 0 < t := ht
  rcases lt_or_ge t 1 with ht1 | ht1
  · refine bm_one (measurableSet_lt measurable_const hf) (measurableSet_lt measurable_const hg)
      (fs t ht1) (gs t ht1) hl0 hl1 ?_
    intro x hx y hy
    exact H t ht0 x y hx hy
  · have ef : {x | t < f x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact (f1 x).trans ht1
    have eg : {x | t < g x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact (g1 x).trans ht1
    simp [ef, eg]

lemma rpow_mul_pair (p q x y : ℝ≥0∞) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    (p * x) ^ l * (q * y) ^ (1 - l) = (p ^ l * q ^ (1 - l)) * (x ^ l * y ^ (1 - l)) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hl0.le, ENNReal.mul_rpow_of_nonneg _ _ (sub_pos.2 hl1).le]
  exact mul_mul_mul_comm _ _ _ _

lemma amgm (a b : ℝ≥0∞) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    a ^ l * b ^ (1 - l) ≤ ENNReal.ofReal l * a + ENNReal.ofReal (1 - l) * b := by
  have p1 : ENNReal.ofReal l ≠ 0 := by simpa using hl0
  have p2 : ENNReal.ofReal (1 - l) ≠ 0 := by simpa using hl1
  rcases eq_or_ne a ∞ with rfl | ha
  · rw [ENNReal.mul_top p1, top_add]; exact le_top
  rcases eq_or_ne b ∞ with rfl | hb
  · rw [ENNReal.mul_top p2, add_top]; exact le_top
  lift a to NNReal using ha
  lift b to NNReal using hb
  have hl1' : 0 < 1 - l := sub_pos.2 hl1
  have hw : l.toNNReal + (1 - l).toNNReal = 1 := by
    rw [← Real.toNNReal_add hl0.le hl1'.le]; simp
  have h := NNReal.geom_mean_le_arith_mean2_weighted l.toNNReal (1 - l).toNNReal a b hw
  rw [Real.coe_toNNReal _ hl0.le, Real.coe_toNNReal _ hl1'.le] at h
  change (a : ℝ≥0∞) ^ l * (b : ℝ≥0∞) ^ (1 - l) ≤
    (l.toNNReal : ℝ≥0∞) * a + ((1 - l).toNNReal : ℝ≥0∞) * b
  rw [← ENNReal.coe_rpow_of_nonneg _ hl0.le, ← ENNReal.coe_rpow_of_nonneg _ hl1'.le]
  exact_mod_cast h

/-- One-dimensional Prekopa-Leindler inequality for bounded functions. -/
lemma pl_one {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {Cf Cg : ℝ≥0∞} (hCf : Cf ≠ ∞) (hCg : Cg ≠ ∞) (bf : ∀ x, f x ≤ Cf) (bg : ∀ x, g x ≤ Cg)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (H : ∀ x y, f x ^ l * g y ^ (1 - l) ≤ h (l * x + (1 - l) * y)) :
    (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l) ≤ ∫⁻ x, h x := by
  have hl1' : 0 < 1 - l := sub_pos.2 hl1
  obtain ⟨a, ea⟩ : ∃ a, a = ⨆ x, f x := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, b = ⨆ x, g x := ⟨_, rfl⟩
  have ha : a ≠ ∞ := ne_top_of_le_ne_top hCf (ea ▸ iSup_le bf)
  have hb : b ≠ ∞ := ne_top_of_le_ne_top hCg (eb ▸ iSup_le bg)
  have fa : ∀ x, f x ≤ a := fun x => ea ▸ le_iSup f x
  have gb : ∀ x, g x ≤ b := fun x => eb ▸ le_iSup g x
  rcases eq_or_ne a 0 with a0 | a0
  · have : ∀ x, f x = 0 := fun x => le_antisymm (a0 ▸ fa x) zero_le
    simp [this, ENNReal.zero_rpow_of_pos hl0]
  rcases eq_or_ne b 0 with b0 | b0
  · have : ∀ x, g x = 0 := fun x => le_antisymm (b0 ▸ gb x) zero_le
    simp [this, ENNReal.zero_rpow_of_pos hl1']
  -- normalisation
  obtain ⟨c, ec⟩ : ∃ c, c = a ^ l * b ^ (1 - l) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by
    rw [ec]
    exact mul_ne_zero (by simp [ENNReal.rpow_eq_zero_iff, a0, ha]) (by
      simp [ENNReal.rpow_eq_zero_iff, b0, hb])
  have ct : c ≠ ∞ := by
    rw [ec]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hl0.le ha)
      (ENNReal.rpow_ne_top_of_nonneg hl1'.le hb)
  have cinv : c⁻¹ = (a⁻¹) ^ l * (b⁻¹) ^ (1 - l) := by
    rw [ENNReal.inv_rpow, ENNReal.inv_rpow, ec]
    exact ENNReal.mul_inv (Or.inr (ENNReal.rpow_ne_top_of_nonneg hl1'.le hb))
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hl0.le ha))
  have ua : ∀ x, a⁻¹ * f x ≤ 1 := fun x => by
    calc a⁻¹ * f x ≤ a⁻¹ * a := by gcongr; exact fa x
      _ = 1 := ENNReal.inv_mul_cancel a0 ha
  have ub : ∀ x, b⁻¹ * g x ≤ 1 := fun x => by
    calc b⁻¹ * g x ≤ b⁻¹ * b := by gcongr; exact gb x
      _ = 1 := ENNReal.inv_mul_cancel b0 hb
  have ta : ∀ x, a⁻¹ * f x ≠ ∞ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (ua x)
  have tb : ∀ x, b⁻¹ * g x ≠ ∞ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (ub x)
  have tc : ∀ x, min (c⁻¹ * h x) 1 ≠ ∞ := fun x =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have key := pl_one_norm (f := fun x => (a⁻¹ * f x).toReal) (g := fun x => (b⁻¹ * g x).toReal)
    (h := fun x => (min (c⁻¹ * h x) 1).toReal)
    (hf.const_mul _).ennreal_toReal (hg.const_mul _).ennreal_toReal
    ((hh.const_mul _).min measurable_const).ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg)
    (fun x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ua x))
    (fun x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ub x))
    (by
      intro t ht
      by_contra hcon
      push Not at hcon
      have h1 : a ≤ a * ENNReal.ofReal t := by
        conv_lhs => rw [ea]
        refine iSup_le fun x => ?_
        have h2 : a⁻¹ * f x ≤ ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_toReal (ta x)]
          exact ENNReal.ofReal_le_ofReal (hcon x)
        calc f x = a * (a⁻¹ * f x) := by rw [← mul_assoc, ENNReal.mul_inv_cancel a0 ha, one_mul]
          _ ≤ a * ENNReal.ofReal t := by gcongr
      have h3 : a * ENNReal.ofReal t < a * 1 :=
        ENNReal.mul_lt_mul_right a0 ha (by simpa using ht)
      rw [mul_one] at h3
      exact absurd h1 (not_le.2 h3))
    (by
      intro t ht
      by_contra hcon
      push Not at hcon
      have h1 : b ≤ b * ENNReal.ofReal t := by
        conv_lhs => rw [eb]
        refine iSup_le fun x => ?_
        have h2 : b⁻¹ * g x ≤ ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_toReal (tb x)]
          exact ENNReal.ofReal_le_ofReal (hcon x)
        calc g x = b * (b⁻¹ * g x) := by rw [← mul_assoc, ENNReal.mul_inv_cancel b0 hb, one_mul]
          _ ≤ b * ENNReal.ofReal t := by gcongr
      have h3 : b * ENNReal.ofReal t < b * 1 :=
        ENNReal.mul_lt_mul_right b0 hb (by simpa using ht)
      rw [mul_one] at h3
      exact absurd h1 (not_le.2 h3))
    hl0 hl1
    (by
      intro t ht x y hx hy
      have hx' : ENNReal.ofReal t < a⁻¹ * f x := by
        rw [← ENNReal.ofReal_toReal (ta x)]
        exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans hx)).2 hx
      have hy' : ENNReal.ofReal t < b⁻¹ * g y := by
        rw [← ENNReal.ofReal_toReal (tb y)]
        exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans hy)).2 hy
      have e0 : ENNReal.ofReal t = ENNReal.ofReal t ^ l * ENNReal.ofReal t ^ (1 - l) := by
        rw [← ENNReal.rpow_add _ _ (by simpa using ht) ENNReal.ofReal_ne_top]
        simp
      have h1 : ENNReal.ofReal t < (a⁻¹ * f x) ^ l * (b⁻¹ * g y) ^ (1 - l) := by
        conv_lhs => rw [e0]
        exact ENNReal.mul_lt_mul (ENNReal.rpow_lt_rpow hx' hl0) (ENNReal.rpow_lt_rpow hy' hl1')
      have h2 : (a⁻¹ * f x) ^ l * (b⁻¹ * g y) ^ (1 - l) ≤ c⁻¹ * h (l * x + (1 - l) * y) := by
        rw [rpow_mul_pair _ _ _ _ hl0 hl1, ← cinv]
        gcongr
        exact H x y
      have h3 : (a⁻¹ * f x) ^ l * (b⁻¹ * g y) ^ (1 - l) ≤ 1 := by
        calc (a⁻¹ * f x) ^ l * (b⁻¹ * g y) ^ (1 - l) ≤ 1 ^ l * 1 ^ (1 - l) := by
              gcongr
              · exact ua x
              · exact ub y
          _ = 1 := by simp
      have h4 : ENNReal.ofReal t < min (c⁻¹ * h (l * x + (1 - l) * y)) 1 :=
        h1.trans_le (le_min h2 h3)
      rw [← ENNReal.ofReal_toReal (tc _)] at h4
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).1 h4)
  simp only [ENNReal.ofReal_toReal (ta _), ENNReal.ofReal_toReal (tb _),
    ENNReal.ofReal_toReal (tc _)] at key
  rw [lintegral_const_mul _ hf, lintegral_const_mul _ hg] at key
  have k2 : c⁻¹ * ((∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l)) ≤ c⁻¹ * ∫⁻ x, h x := by
    calc c⁻¹ * ((∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l))
        = (a⁻¹ * ∫⁻ x, f x) ^ l * (b⁻¹ * ∫⁻ x, g x) ^ (1 - l) := by
          rw [rpow_mul_pair _ _ _ _ hl0 hl1, ← cinv]
      _ ≤ _ := amgm _ _ hl0 hl1
      _ ≤ ∫⁻ x, min (c⁻¹ * h x) 1 := key
      _ ≤ ∫⁻ x, c⁻¹ * h x := lintegral_mono fun x => min_le_left _ _
      _ = c⁻¹ * ∫⁻ x, h x := lintegral_const_mul _ hh
  calc (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l)
      = c * (c⁻¹ * ((∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l))) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel c0 ct, one_mul]
    _ ≤ c * (c⁻¹ * ∫⁻ x, h x) := by gcongr
    _ = ∫⁻ x, h x := by rw [← mul_assoc, ENNReal.mul_inv_cancel c0 ct, one_mul]

/-- Measurable, bounded, with bounded support. -/
def Nice {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞) : Prop :=
  Measurable f ∧ (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x, f x ≤ C) ∧
    ∃ R : ℝ, ∀ x, f x ≠ 0 → ∀ i, x i ∈ Icc (-R) R

/-- The Prekopa-Leindler inequality, by induction on the dimension. -/
lemma pl_n {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) : ∀ (n : ℕ) (f g h : (Fin n → ℝ) → ℝ≥0∞),
    Nice f → Nice g → Measurable h →
    (∀ x y, f x ^ l * g y ^ (1 - l) ≤ h (l • x + (1 - l) • y)) →
    (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l) ≤ ∫⁻ x, h x := by
  intro n
  induction n with
  | zero =>
    intro f g h _ _ _ H
    have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by simp [volume_pi]
    have hI : ∀ F : (Fin 0 → ℝ) → ℝ≥0∞, ∫⁻ x, F x = F 0 := by
      intro F
      rw [lintegral_unique, hv, mul_one]
      exact congrArg F (Subsingleton.elim _ _)
    rw [hI, hI, hI]
    simpa using H 0 0
  | succ n ih =>
    intro f g h hf hg hh H
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have e0 : ∀ (s : ℝ) (y : Fin n → ℝ), e.symm (s, y) 0 = s := fun s y =>
      congrArg Prod.fst (e.apply_symm_apply (s, y))
    have e1 : ∀ (s : ℝ) (y : Fin n → ℝ) (i : Fin n), e.symm (s, y) i.succ = y i := fun s y i =>
      congrFun (congrArg Prod.snd (e.apply_symm_apply (s, y))) i
    have red : ∀ F : (Fin (n + 1) → ℝ) → ℝ≥0∞, Measurable F →
        ∫⁻ x, F x = ∫⁻ s : ℝ, ∫⁻ y : Fin n → ℝ, F (e.symm (s, y)) := by
      intro F hF
      rw [← (he.symm e).lintegral_comp hF, Measure.volume_eq_prod]
      exact lintegral_prod (fun z => F (e.symm z)) (hF.comp e.symm.measurable).aemeasurable
    have meas : ∀ F : (Fin (n + 1) → ℝ) → ℝ≥0∞, Measurable F →
        Measurable fun s : ℝ => ∫⁻ y : Fin n → ℝ, F (e.symm (s, y)) := fun F hF =>
      (hF.comp e.symm.measurable).lintegral_prod_right'
    have slice : ∀ F : (Fin (n + 1) → ℝ) → ℝ≥0∞, Nice F → ∀ s : ℝ,
        Nice fun y : Fin n → ℝ => F (e.symm (s, y)) := by
      rintro F ⟨m, ⟨C, hC, bC⟩, R, hR⟩ s
      refine ⟨m.comp (e.symm.measurable.comp measurable_prodMk_left), ⟨C, hC, fun y => bC _⟩,
        R, fun y hy i => ?_⟩
      have := hR _ hy i.succ
      rwa [e1] at this
    have bound : ∀ F : (Fin (n + 1) → ℝ) → ℝ≥0∞, Nice F → ∃ C : ℝ≥0∞, C ≠ ∞ ∧
        ∀ s : ℝ, ∫⁻ y : Fin n → ℝ, F (e.symm (s, y)) ≤ C := by
      rintro F ⟨m, ⟨C, hC, bC⟩, R, hR⟩
      refine ⟨C * volume (Icc (fun _ : Fin n => -R) (fun _ => R)),
        ENNReal.mul_ne_top hC isCompact_Icc.measure_lt_top.ne, fun s => ?_⟩
      calc ∫⁻ y : Fin n → ℝ, F (e.symm (s, y))
          ≤ ∫⁻ y : Fin n → ℝ, (Icc (fun _ : Fin n => -R) (fun _ => R)).indicator (fun _ => C) y := by
            apply lintegral_mono
            intro y
            by_cases hy : y ∈ Icc (fun _ : Fin n => -R) (fun _ => R)
            · rw [indicator_of_mem hy]; exact bC _
            · rw [indicator_of_notMem hy]
              by_contra hne
              apply hy
              have h2 := hR _ (fun h0 => hne (h0 ▸ le_refl _))
              refine ⟨fun i => ?_, fun i => ?_⟩
              · have := (h2 i.succ).1; rwa [e1] at this
              · have := (h2 i.succ).2; rwa [e1] at this
        _ = C * volume (Icc (fun _ : Fin n => -R) (fun _ => R)) :=
            lintegral_indicator_const measurableSet_Icc _
    obtain ⟨Cf, hCf, bf⟩ := bound f hf
    obtain ⟨Cg, hCg, bg⟩ := bound g hg
    rw [red f hf.1, red g hg.1, red h hh]
    refine pl_one (meas f hf.1) (meas g hg.1) (meas h hh) hCf hCg bf bg hl0 hl1 ?_
    intro s r
    refine ih _ _ _ (slice f hf s) (slice g hg r)
      (hh.comp (e.symm.measurable.comp measurable_prodMk_left)) ?_
    intro x y
    have lin : e.symm (l * s + (1 - l) * r, l • x + (1 - l) • y) =
        l • e.symm (s, x) + (1 - l) • e.symm (r, y) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1]
    rw [lin]
    exact H _ _

/-- Multiplicative Brunn-Minkowski inequality for compact sets. -/
lemma bm_mul_pi {n : ℕ} {A B : Set (Fin n → ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    volume A ^ l * volume B ^ (1 - l) ≤ volume (l • A + (1 - l) • B) := by
  have nice : ∀ A : Set (Fin n → ℝ), IsCompact A → Nice (A.indicator (fun _ => (1 : ℝ≥0∞))) := by
    intro A hA
    obtain ⟨R, hR⟩ := hA.isBounded.exists_norm_le
    refine ⟨measurable_const.indicator hA.measurableSet, ⟨1, ENNReal.one_ne_top, fun x => ?_⟩,
      R, fun x hx i => ?_⟩
    · exact indicator_le_self' (fun _ _ => zero_le) x
    · have hxA : x ∈ A := by
        by_contra hn
        exact hx (indicator_of_notMem hn _)
      have h1 := (norm_le_pi_norm x i).trans (hR x hxA)
      exact abs_le.1 h1
  have hS : IsCompact (l • A + (1 - l) • B) := (hA.smul l).add (hB.smul (1 - l))
  have key := pl_n hl0 hl1 n _ _ ((l • A + (1 - l) • B).indicator (fun _ => (1 : ℝ≥0∞)))
    (nice A hA) (nice B hB) (measurable_const.indicator hS.measurableSet) (by
      intro x y
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem
            (Set.add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy))]
          simp
        · rw [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos (sub_pos.2 hl1), mul_zero]
          exact zero_le
      · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hl0, zero_mul]
        exact zero_le)
  simpa [lintegral_indicator_const, hA.measurableSet, hB.measurableSet, hS.measurableSet] using key

/-- Euclidean space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma vol_ofLp {n : ℕ} {A : Set (E n)} (hA : MeasurableSet A) :
    volume ((WithLp.ofLp : E n → (Fin n → ℝ)) '' A) = volume A := by
  have h : ((WithLp.ofLp : E n → (Fin n → ℝ)) '' A) = (WithLp.toLp 2 : (Fin n → ℝ) → E n) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨WithLp.toLp 2 x, hx, rfl⟩
  rw [h]
  exact (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hA.nullMeasurableSet

/-- Multiplicative Brunn-Minkowski inequality in Euclidean space. -/
lemma bm_mul {n : ℕ} {A B : Set (E n)} (hA : IsCompact A) (hB : IsCompact B)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    volume A ^ l * volume B ^ (1 - l) ≤ volume (l • A + (1 - l) • B) := by
  have hc : Continuous (WithLp.ofLp : E n → (Fin n → ℝ)) := PiLp.continuous_ofLp 2 _
  have hS : IsCompact (l • A + (1 - l) • B) := (hA.smul l).add (hB.smul (1 - l))
  rw [← vol_ofLp hA.measurableSet, ← vol_ofLp hB.measurableSet, ← vol_ofLp hS.measurableSet]
  refine (bm_mul_pi (hA.image hc) (hB.image hc) hl0 hl1).trans (measure_mono ?_)
  rintro _ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
  exact ⟨l • a + (1 - l) • b,
    Set.add_mem_add (smul_mem_smul_set ha) (smul_mem_smul_set hb), rfl⟩

/-- The isodiametric inequality. -/
lemma isodiametric {n : ℕ} (hn : n ≠ 0) (S : Set (E n)) :
    volume S ≤ volume (Metric.closedBall (0 : E n) 1) * (Metric.ediam S / 2) ^ n := by
  have hw : volume (Metric.closedBall (0 : E n) 1) ≠ 0 :=
    (Metric.measure_closedBall_pos volume 0 one_pos).ne'
  rcases eq_or_ne (Metric.ediam S) ∞ with htop | hfin
  · rw [htop, ENNReal.top_div_of_ne_top (by simp), ENNReal.top_pow hn, ENNReal.mul_top hw]
    exact le_top
  have hb : Bornology.IsBounded S := Metric.isBounded_iff_ediam_ne_top.2 hfin
  have hK : IsCompact (closure S) := Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Metric.diam S := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ Metric.diam_nonneg
  have hde : Metric.ediam S = ENNReal.ofReal d := by
    rw [hd, Metric.diam, ENNReal.ofReal_toReal hfin]
  have hKn : IsCompact (-closure S) := hK.neg
  have h1 := bm_mul hK hKn (l := 1 / 2) (by norm_num) (by norm_num)
  have h2 : ((1 / 2 : ℝ) • closure S + (1 - 1 / 2 : ℝ) • (-closure S)) ⊆
      Metric.closedBall (0 : E n) (d / 2) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have hy' : -y ∈ closure S := hy
    have h3 : dist x (-y) ≤ d := by
      rw [hd, ← Metric.diam_closure]
      exact Metric.dist_le_diam_of_mem hK.isBounded hx hy'
    rw [dist_eq_norm, sub_neg_eq_add] at h3
    rw [mem_closedBall_zero_iff]
    have e : (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y = (1 / 2 : ℝ) • (x + y) := by
      rw [smul_add]; norm_num
    change ‖(1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y‖ ≤ d / 2
    rw [e, norm_smul]
    norm_num
    linarith
  have h4 : volume (closure S) ^ (1 / 2 : ℝ) * volume (-closure S) ^ (1 - 1 / 2 : ℝ) =
      volume (closure S) := by
    rw [Measure.measure_neg, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  rw [h4] at h1
  calc volume S ≤ volume (closure S) := measure_mono subset_closure
    _ ≤ _ := h1
    _ ≤ volume (Metric.closedBall (0 : E n) (d / 2)) := measure_mono h2
    _ = ENNReal.ofReal ((d / 2) ^ n) * volume (Metric.closedBall (0 : E n) 1) := by
        rw [Measure.addHaar_closedBall' _ _ (by positivity), finrank_euclideanSpace_fin]
    _ = volume (Metric.closedBall (0 : E n) 1) * (Metric.ediam S / 2) ^ n := by
        rw [mul_comm, hde, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos two_pos]
        norm_num

/-- Brunn-Minkowski inequality for the sum of a compact set and a ball, in differentiated form. -/
lemma bm_ball {n : ℕ} (hn : n ≠ 0) {A : Set (E n)} (hA : IsCompact A) (h0 : volume A ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    volume A + ENNReal.ofReal ((n : ℝ) * r *
        (volume (Metric.closedBall (0 : E n) 1)).toReal ^ ((n : ℝ)⁻¹) *
        (volume A).toReal ^ (((n : ℝ) - 1) / n)) ≤
      volume (A + Metric.closedBall (0 : E n) r) := by
  have hAt : volume A ≠ ∞ := hA.measure_lt_top.ne
  have hBt : volume (Metric.closedBall (0 : E n) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  have hB0 : volume (Metric.closedBall (0 : E n) 1) ≠ 0 :=
    (Metric.measure_closedBall_pos volume 0 one_pos).ne'
  obtain ⟨a, ha⟩ : ∃ a, a = (volume A).toReal := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (volume (Metric.closedBall (0 : E n) 1)).toReal := ⟨_, rfl⟩
  have a0 : 0 < a := ha ▸ ENNReal.toReal_pos h0 hAt
  have w0 : 0 < w := hw ▸ ENNReal.toReal_pos hB0 hBt
  have eA : volume A = ENNReal.ofReal a := by rw [ha, ENNReal.ofReal_toReal hAt]
  have eB : volume (Metric.closedBall (0 : E n) 1) = ENNReal.ofReal w := by
    rw [hw, ENNReal.ofReal_toReal hBt]
  rw [← ha, ← hw]
  obtain ⟨α, hα⟩ : ∃ α, α = a ^ ((n : ℝ)⁻¹) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = r * w ^ ((n : ℝ)⁻¹) := ⟨_, rfl⟩
  have α0 : 0 < α := hα ▸ Real.rpow_pos_of_pos a0 _
  have β0 : 0 < β := hβ ▸ mul_pos hr (Real.rpow_pos_of_pos w0 _)
  have αn : α ^ n = a := by rw [hα]; exact Real.rpow_inv_natCast_pow a0.le hn
  have βn : β ^ n = r ^ n * w := by
    rw [hβ, mul_pow, Real.rpow_inv_natCast_pow w0.le hn]
  have s0 : 0 < α + β := add_pos α0 β0
  have hsm : ∀ (c : ℝ) (S : Set (E n)), 0 < c →
      volume (c • S) = ENNReal.ofReal (c ^ n) * volume S := by
    intro c S hc
    rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hc n)]
  have v1 : volume (α⁻¹ • A) = 1 := by
    rw [hsm _ _ (inv_pos.2 α0), eA, ← ENNReal.ofReal_mul (by positivity), inv_pow, αn,
      inv_mul_cancel₀ a0.ne', ENNReal.ofReal_one]
  have v2 : volume (β⁻¹ • Metric.closedBall (0 : E n) r) = 1 := by
    rw [hsm _ _ (inv_pos.2 β0), Measure.addHaar_closedBall' _ _ hr.le, finrank_euclideanSpace_fin,
      eB, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), inv_pow, βn,
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have l0 : 0 < α / (α + β) := div_pos α0 s0
  have l1 : α / (α + β) < 1 := (div_lt_one s0).2 (by linarith)
  have hBc : IsCompact (Metric.closedBall (0 : E n) r) := isCompact_closedBall _ _
  have key := bm_mul (hA.smul α⁻¹) (hBc.smul β⁻¹) l0 l1
  rw [v1, v2, ENNReal.one_rpow, ENNReal.one_rpow, one_mul] at key
  have hsub : ((α / (α + β)) • (α⁻¹ • A) + (1 - α / (α + β)) • (β⁻¹ • Metric.closedBall (0 : E n) r)) ⊆
      (α + β)⁻¹ • (A + Metric.closedBall (0 : E n) r) := by
    rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨x + y, Set.add_mem_add hx hy, ?_⟩
    have e1 : α / (α + β) * α⁻¹ = (α + β)⁻¹ := by field_simp
    have e2 : (1 - α / (α + β)) * β⁻¹ = (α + β)⁻¹ := by field_simp; ring
    simp only [smul_smul, e1, e2, smul_add]
  have k2 : 1 ≤ ENNReal.ofReal (((α + β)⁻¹) ^ n) * volume (A + Metric.closedBall (0 : E n) r) := by
    rw [← hsm _ _ (inv_pos.2 s0)]
    exact key.trans (measure_mono hsub)
  have k3 : ENNReal.ofReal ((α + β) ^ n) ≤ volume (A + Metric.closedBall (0 : E n) r) := by
    calc ENNReal.ofReal ((α + β) ^ n) = ENNReal.ofReal ((α + β) ^ n) * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal ((α + β) ^ n) *
          (ENNReal.ofReal (((α + β)⁻¹) ^ n) * volume (A + Metric.closedBall (0 : E n) r)) := by gcongr
      _ = volume (A + Metric.closedBall (0 : E n) r) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_pow,
            mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  refine le_trans ?_ k3
  rw [eA, ← ENNReal.ofReal_add a0.le (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have b1 : 1 + (n : ℝ) * (β / α) ≤ (1 + β / α) ^ n :=
    one_add_mul_le_pow (by have := div_pos β0 α0; linarith) n
  have b2 : (α + β) ^ n = α ^ n * (1 + β / α) ^ n := by
    rw [← mul_pow]; congr 1; field_simp
  have b3 : α ^ n * (1 + (n : ℝ) * (β / α)) ≤ (α + β) ^ n := by
    rw [b2]; gcongr
  refine le_trans (le_of_eq ?_) b3
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have b4 : a ^ ((((m.succ : ℕ) : ℝ) - 1) / ((m.succ : ℕ) : ℝ)) = α ^ m := by
    rw [hα, ← Real.rpow_natCast, ← Real.rpow_mul a0.le]
    congr 1
    push_cast
    field_simp
    ring
  rw [b4, mul_add, mul_one, αn, hβ]
  have e5 : a * (((m.succ : ℕ) : ℝ) * (r * w ^ (((m.succ : ℕ) : ℝ))⁻¹ / α)) =
      ((m.succ : ℕ) : ℝ) * r * w ^ (((m.succ : ℕ) : ℝ))⁻¹ * α ^ m := by
    rw [← αn, pow_succ]
    field_simp
  rw [e5]

/-- The set of all points from which a segment in direction `v` meets `S`. -/
def sweep {n : ℕ} (S : Set (E n)) (v : E n) : Set (E n) :=
  {y | ∃ s ∈ Icc (0 : ℝ) 1, y + s • v ∈ S}

/-- Projection that forgets the first coordinate. -/
noncomputable def proj {d : ℕ} (x : E (d + 1)) : E d := WithLp.toLp 2 fun i => x i.succ

lemma proj_lip {d : ℕ} : LipschitzWith 1 (proj : E (d + 1) → E d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succ]
  apply Real.sqrt_le_sqrt
  have : (0 : ℝ) ≤ dist (x 0) (y 0) ^ 2 := by positivity
  simp only [proj]
  linarith

lemma coord_lip {d : ℕ} (x y : E (d + 1)) : |x 0 - y 0| ≤ dist x y := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_succ, ← Real.dist_eq]
  apply Real.le_sqrt_of_sq_le
  have : (0 : ℝ) ≤ ∑ i : Fin d, dist (x i.succ) (y i.succ) ^ 2 := by positivity
  linarith

lemma vol_box {d : ℕ} (a b : ℝ) {T : Set (E d)} (hT : IsClosed T) :
    volume {x : E (d + 1) | x 0 ∈ Icc a b ∧ proj x ∈ T} = ENNReal.ofReal (b - a) * volume T := by
  have h1 : MeasurePreserving (WithLp.ofLp : E (d + 1) → (Fin (d + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin (d + 1))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0)
      volume volume := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have h3 := h2.comp h1
  have hc : Continuous (WithLp.toLp 2 : (Fin d → ℝ) → E d) := PiLp.continuous_toLp 2 _
  have hT' : MeasurableSet ((WithLp.toLp 2 : (Fin d → ℝ) → E d) ⁻¹' T) :=
    (hT.preimage hc).measurableSet
  have hR : MeasurableSet (Icc a b ×ˢ ((WithLp.toLp 2 : (Fin d → ℝ) → E d) ⁻¹' T)) :=
    measurableSet_Icc.prod hT'
  have h4 := h3.measure_preimage hR.nullMeasurableSet
  have e : {x : E (d + 1) | x 0 ∈ Icc a b ∧ proj x ∈ T} =
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0) ∘
        (WithLp.ofLp : E (d + 1) → (Fin (d + 1) → ℝ))) ⁻¹'
        (Icc a b ×ˢ ((WithLp.toLp 2 : (Fin d → ℝ) → E d) ⁻¹' T)) := rfl
  rw [e, h4, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hT.measurableSet.nullMeasurableSet]

lemma sweep_axis {d : ℕ} (hd : d ≠ 0) {S : Set (E (d + 1))} (hS : Metric.ediam S ≠ ∞) {a : ℝ}
    (ha : 0 ≤ a) :
    volume (sweep S (a • EuclideanSpace.single 0 1)) ≤
      (ENNReal.ofReal a + Metric.ediam S) *
        (volume (Metric.closedBall (0 : E d) 1) * (Metric.ediam S / 2) ^ d) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · have : sweep (∅ : Set (E (d + 1))) (a • EuclideanSpace.single 0 1) = ∅ := by
      ext y; simp [sweep]
    rw [this]; simp
  have hb : Bornology.IsBounded S := Metric.isBounded_iff_ediam_ne_top.2 hS
  obtain ⟨D, hD⟩ : ∃ D, D = Metric.diam S := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ Metric.diam_nonneg
  have hde : Metric.ediam S = ENNReal.ofReal D := by
    rw [hD, Metric.diam, ENNReal.ofReal_toReal hS]
  have hdist : ∀ x ∈ S, ∀ y ∈ S, |x 0 - y 0| ≤ D := fun x hx y hy =>
    (coord_lip x y).trans (hD ▸ Metric.dist_le_diam_of_mem hb hx hy)
  obtain ⟨m, hm⟩ : ∃ m, m = sInf ((fun x : E (d + 1) => x 0) '' S) := ⟨_, rfl⟩
  have hbd : BddBelow ((fun x : E (d + 1) => x 0) '' S) := by
    refine ⟨x0 0 - D, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := (abs_le.1 (hdist x hx x0 hx0)).1
    simp only
    linarith
  have hm1 : ∀ x ∈ S, m ≤ x 0 := fun x hx => hm ▸ csInf_le hbd ⟨x, hx, rfl⟩
  have hm2 : ∀ x ∈ S, x 0 ≤ m + D := by
    intro x hx
    have : x 0 - D ≤ m := by
      rw [hm]
      refine le_csInf (Set.Nonempty.image _ ⟨x0, hx0⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      have := (abs_le.1 (hdist x hx y hy)).2
      simp only
      linarith
    linarith
  have hsub : sweep S (a • EuclideanSpace.single 0 1) ⊆
      {x : E (d + 1) | x 0 ∈ Icc (m - a) (m + D) ∧ proj x ∈ closure (proj '' S)} := by
    rintro y ⟨s, hs, hy⟩
    have e0 : (y + s • a • (EuclideanSpace.single 0 1 : E (d + 1))) 0 = y 0 + s * a := by
      simp
    have e1 : proj (y + s • a • (EuclideanSpace.single 0 1 : E (d + 1))) = proj y := by
      ext i
      simp [proj]
    have h1 := hm1 _ hy
    have h2 := hm2 _ hy
    rw [e0] at h1 h2
    refine ⟨⟨?_, ?_⟩, subset_closure ⟨_, hy, e1⟩⟩
    · have : s * a ≤ a := mul_le_of_le_one_left ha hs.2
      linarith
    · have : 0 ≤ s * a := mul_nonneg hs.1 ha
      linarith
  have hp : Metric.ediam (closure (proj '' S)) ≤ Metric.ediam S := by
    rw [Metric.ediam_closure]
    simpa using proj_lip.ediam_image_le S
  calc volume (sweep S (a • EuclideanSpace.single 0 1)) ≤ _ := measure_mono hsub
    _ = ENNReal.ofReal (m + D - (m - a)) * volume (closure (proj '' S)) := vol_box _ _ isClosed_closure
    _ = (ENNReal.ofReal a + Metric.ediam S) * volume (closure (proj '' S)) := by
        rw [hde, ← ENNReal.ofReal_add ha hD0]; congr 2; ring
    _ ≤ (ENNReal.ofReal a + Metric.ediam S) *
        (volume (Metric.closedBall (0 : E d) 1) * (Metric.ediam (closure (proj '' S)) / 2) ^ d) := by
        gcongr
        exact isodiametric hd _
    _ ≤ _ := by gcongr

lemma sweep_le {d : ℕ} (hd : d ≠ 0) {S : Set (E (d + 1))} (hS : Metric.ediam S ≠ ∞)
    (v : E (d + 1)) :
    volume (sweep S v) ≤ (ENNReal.ofReal ‖v‖ + Metric.ediam S) *
        (volume (Metric.closedBall (0 : E d) 1) * (Metric.ediam S / 2) ^ d) := by
  obtain ⟨w, hw⟩ : ∃ w : E (d + 1), w = ‖v‖ • EuclideanSpace.single 0 1 := ⟨_, rfl⟩
  have hnorm : ‖v‖ = ‖w‖ := by rw [hw, norm_smul]; simp
  obtain ⟨R, hR⟩ : ∃ R : E (d + 1) ≃ₗᵢ[ℝ] E (d + 1), R v = w :=
    ⟨_, Submodule.reflection_sub hnorm⟩
  have e : sweep S v = R ⁻¹' (sweep (R '' S) w) := by
    ext y
    constructor
    · rintro ⟨s, hs, hy⟩
      refine ⟨s, hs, ?_⟩
      rw [← hR, ← map_smul, ← map_add]
      exact mem_image_of_mem _ hy
    · rintro ⟨s, hs, hy⟩
      refine ⟨s, hs, ?_⟩
      rw [← hR, ← map_smul, ← map_add] at hy
      exact (R.injective.mem_set_image).1 hy
  have hd' : Metric.ediam (R '' S) = Metric.ediam S := R.isometry.ediam_image S
  rw [e, R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding, hw, ← hd']
  exact sweep_axis hd (by rw [hd']; exact hS) (norm_nonneg v)

/-- The volume swept by a set that moves along a segment is bounded by its Hausdorff measure. -/
lemma sweep_hausdorff {d : ℕ} (hd : d ≠ 0) (S : Set (E (d + 1))) (hS : μH[(d : ℝ)] S ≠ ∞)
    (v : E (d + 1)) :
    volume (sweep S v) ≤ ENNReal.ofReal ‖v‖ *
      (volume (Metric.closedBall (0 : E d) 1) / 2 ^ d * μH[(d : ℝ)] S) := by
  obtain ⟨c, hc⟩ : ∃ c, c = volume (Metric.closedBall (0 : E d) 1) / 2 ^ d := ⟨_, rfl⟩
  have hct : c ≠ ∞ := hc ▸ ENNReal.div_ne_top measure_closedBall_lt_top.ne (by simp)
  rw [← hc]
  have key : ∀ r : ℝ≥0∞, 0 < r → r ≠ ∞ →
      volume (sweep S v) ≤ (ENNReal.ofReal ‖v‖ + r) * (c * (μH[(d : ℝ)] S + r)) := by
    intro r hr0 hrt
    have h1 : (⨅ (t : ℕ → Set (E (d + 1))) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
          ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (d : ℝ)) < μH[(d : ℝ)] S + r := by
      refine lt_of_le_of_lt ?_ (ENNReal.lt_add_right hS hr0.ne')
      rw [Measure.hausdorffMeasure_apply]
      exact le_iSup₂_of_le r hr0 le_rfl
    obtain ⟨t, h2⟩ := iInf_lt_iff.1 h1
    obtain ⟨hcov, h3⟩ := iInf_lt_iff.1 h2
    obtain ⟨hdiam, h4⟩ := iInf_lt_iff.1 h3
    have hterm : ∀ n, volume (sweep (t n) v) ≤ (ENNReal.ofReal ‖v‖ + r) *
        (c * ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (d : ℝ)) := by
      intro n
      rcases (t n).eq_empty_or_nonempty with he | hne
      · have : sweep (t n) v = ∅ := by
          ext y; simp [sweep, he]
        rw [this]; simp
      · have hfin : Metric.ediam (t n) ≠ ∞ := ne_top_of_le_ne_top hrt (hdiam n)
        have e1 : (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (d : ℝ)) = Metric.ediam (t n) ^ d := by
          rw [iSup_pos hne, ENNReal.rpow_natCast]
        have e2 : volume (Metric.closedBall (0 : E d) 1) * (Metric.ediam (t n) / 2) ^ d =
            c * Metric.ediam (t n) ^ d := by
          rw [hc, div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
          ring
        rw [e1, ← e2]
        refine (sweep_le hd hfin v).trans ?_
        gcongr
        exact hdiam n
    have hsub : sweep S v ⊆ ⋃ n, sweep (t n) v := by
      rintro y ⟨s, hs, hy⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov hy)
      exact mem_iUnion.2 ⟨n, s, hs, hn⟩
    calc volume (sweep S v) ≤ volume (⋃ n, sweep (t n) v) := measure_mono hsub
      _ ≤ ∑' n, volume (sweep (t n) v) := measure_iUnion_le _
      _ ≤ ∑' n, (ENNReal.ofReal ‖v‖ + r) *
            (c * ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (d : ℝ)) := ENNReal.tsum_le_tsum hterm
      _ = (ENNReal.ofReal ‖v‖ + r) *
            (c * ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (d : ℝ)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ _ := by gcongr
  have ht1 : Filter.Tendsto (fun r : ℝ≥0∞ => ENNReal.ofReal ‖v‖ + r) (nhdsWithin 0 (Ioi 0))
      (nhds (ENNReal.ofReal ‖v‖)) := by
    have : Filter.Tendsto (fun r : ℝ≥0∞ => ENNReal.ofReal ‖v‖ + r) (nhds 0)
        (nhds (ENNReal.ofReal ‖v‖ + 0)) := tendsto_const_nhds.add Filter.tendsto_id
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ht2 : Filter.Tendsto (fun r : ℝ≥0∞ => c * (μH[(d : ℝ)] S + r)) (nhdsWithin 0 (Ioi 0))
      (nhds (c * μH[(d : ℝ)] S)) := by
    have : Filter.Tendsto (fun r : ℝ≥0∞ => c * (μH[(d : ℝ)] S + r)) (nhds 0)
        (nhds (c * (μH[(d : ℝ)] S + 0))) :=
      ENNReal.Tendsto.const_mul (tendsto_const_nhds.add Filter.tendsto_id) (Or.inr hct)
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ht := ENNReal.Tendsto.mul ht1 (Or.inr (ENNReal.mul_ne_top hct hS)) ht2
    (Or.inr ENNReal.ofReal_ne_top)
  refine ge_of_tendsto ht ?_
  have hlt : ∀ᶠ r : ℝ≥0∞ in nhdsWithin 0 (Ioi 0), r < ∞ :=
    nhdsWithin_le_nhds (gt_mem_nhds ENNReal.zero_lt_top)
  filter_upwards [hlt, self_mem_nhdsWithin] with r hr1 hr2
  exact key r hr2 hr1.ne

/-- The constant that turns the unnormalized Hausdorff measure into the normalized one. -/
noncomputable def cc (d : ℕ) : ℝ≥0∞ := volume (Metric.closedBall (0 : E d) 1) / 2 ^ d

lemma cc_ne_top (d : ℕ) : cc d ≠ ∞ := ENNReal.div_ne_top measure_closedBall_lt_top.ne (by simp)

lemma cc_ne_zero (d : ℕ) : cc d ≠ 0 :=
  (ENNReal.div_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne' (by simp)).ne'

/-- Tonelli: integration of the measure of balls over the centres. -/
lemma tonelli {n : ℕ} (ν : Measure (E n)) [SFinite ν] {A : Set (E n)} (hA : MeasurableSet A)
    (r : ℝ) :
    Measurable (fun x => ν (A ∩ Metric.closedBall x r)) ∧
    ∫⁻ x, ν (A ∩ Metric.closedBall x r) = ν A * volume (Metric.closedBall (0 : E n) r) := by
  have hm : MeasurableSet {p : E n × E n | p.2 ∈ A ∧ dist p.2 p.1 ≤ r} :=
    (measurable_snd hA).inter (measurableSet_le
      (by fun_prop : Measurable fun p : E n × E n => dist p.2 p.1) measurable_const)
  have h1 : (fun x => ν (A ∩ Metric.closedBall x r)) =
      fun x => ν (Prod.mk x ⁻¹' {p : E n × E n | p.2 ∈ A ∧ dist p.2 p.1 ≤ r}) := rfl
  refine ⟨measurable_measure_prodMk_left hm, ?_⟩
  rw [h1, ← Measure.prod_apply hm, Measure.prod_apply_symm hm]
  have h2 : ∀ y, volume ((fun x => (x, y)) ⁻¹' {p : E n × E n | p.2 ∈ A ∧ dist p.2 p.1 ≤ r}) =
      A.indicator (fun _ => volume (Metric.closedBall (0 : E n) r)) y := by
    intro y
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, ← Measure.addHaar_closedBall_center volume y r]
      congr 1
      ext x
      simp [hy, Metric.mem_closedBall, dist_comm]
    · rw [indicator_of_notMem hy]
      have : (fun x => (x, y)) ⁻¹' {p : E n × E n | p.2 ∈ A ∧ dist p.2 p.1 ≤ r} = ∅ := by
        ext x; simp [hy]
      rw [this, measure_empty]
  simp_rw [h2]
  rw [lintegral_indicator_const hA, mul_comm]

/-- A segment from a point outside of `K` to a point of `K` meets the boundary. -/
lemma segment_frontier {n : ℕ} {K : Set (E n)} {y v : E n} (h0 : y ∉ K) (h1 : y + v ∈ K) :
    ∃ s ∈ Icc (0 : ℝ) 1, y + s • v ∈ frontier K := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hfd⟩ : ∃ f : ℝ → E n, f = fun s => y + s • v := ⟨_, rfl⟩
  have hf : Continuous f := by rw [hfd]; fun_prop
  have f0 : f 0 = y := by simp [hfd]
  have f1 : f 1 = y + v := by simp [hfd]
  have hpre : IsPreconnected (f '' Icc (0 : ℝ) 1) := isPreconnected_Icc.image f hf.continuousOn
  have hsub : f '' Icc 0 1 ⊆ interior K ∪ (closure K)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases hc : f s ∈ closure K
    · left
      by_contra hi
      exact hcon s hs (by have : f s ∈ frontier K := ⟨hc, hi⟩
                          rwa [hfd] at this)
    · right; exact hc
  have m0 : f 0 ∈ f '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have m1 : f 1 ∈ f '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hy : f 0 ∈ (closure K)ᶜ := by
    rcases hsub m0 with h | h
    · exact absurd (interior_subset h) (by rw [f0]; exact h0)
    · exact h
  have hyv : f 1 ∈ interior K := by
    rcases hsub m1 with h | h
    · exact h
    · exact absurd (subset_closure (by rw [f1]; exact h1)) h
  obtain ⟨z, _, hz1, hz2⟩ := hpre _ _ isOpen_interior isClosed_closure.isOpen_compl hsub
    ⟨f 1, m1, hyv⟩ ⟨f 0, m0, hy⟩
  exact hz2 (interior_subset_closure hz1)

/-- How much the volume of `K` in a ball can change when the ball is moved. -/
lemma ball_shift {d : ℕ} (hd : d ≠ 0) {K : Set (E (d + 1))}
    (hM : μH[(d : ℝ)] (frontier K) ≠ ∞) {ε h : ℝ} (x v : E (d + 1)) (hv : ‖v‖ ≤ h) :
    volume (K ∩ Metric.closedBall (x + v) ε) ≤ volume (K ∩ Metric.closedBall x ε) +
      ENNReal.ofReal h * (cc d * μH[(d : ℝ)] (frontier K ∩ Metric.closedBall x (ε + h))) := by
  have e : volume (K ∩ Metric.closedBall (x + v) ε) =
      volume ((fun y => y + v) ⁻¹' (K ∩ Metric.closedBall (x + v) ε)) :=
    (measure_preimage_add_right volume v _).symm
  have hsub : (fun y => y + v) ⁻¹' (K ∩ Metric.closedBall (x + v) ε) ⊆
      (K ∩ Metric.closedBall x ε) ∪ sweep (frontier K ∩ Metric.closedBall x (ε + h)) v := by
    rintro y ⟨hy1, hy2⟩
    have hyb : dist y x ≤ ε := by
      have h3 : dist (y + v) (x + v) ≤ ε := hy2
      rwa [dist_add_right] at h3
    by_cases hyK : y ∈ K
    · left; exact ⟨hyK, hyb⟩
    · right
      obtain ⟨s, hs, hsf⟩ := segment_frontier hyK hy1
      refine ⟨s, hs, hsf, ?_⟩
      have h4 : dist (y + s • v) y ≤ h := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg v) hs.2).trans hv
      change dist (y + s • v) x ≤ ε + h
      calc dist (y + s • v) x ≤ dist (y + s • v) y + dist y x := dist_triangle _ _ _
        _ ≤ h + ε := add_le_add h4 hyb
        _ = ε + h := add_comm _ _
  have hfin : μH[(d : ℝ)] (frontier K ∩ Metric.closedBall x (ε + h)) ≠ ∞ :=
    ne_top_of_le_ne_top hM (measure_mono inter_subset_left)
  rw [e]
  calc volume ((fun y => y + v) ⁻¹' (K ∩ Metric.closedBall (x + v) ε)) ≤ _ := measure_mono hsub
    _ ≤ volume (K ∩ Metric.closedBall x ε) +
        volume (sweep (frontier K ∩ Metric.closedBall x (ε + h)) v) := measure_union_le _ _
    _ ≤ volume (K ∩ Metric.closedBall x ε) + ENNReal.ofReal ‖v‖ *
        (cc d * μH[(d : ℝ)] (frontier K ∩ Metric.closedBall x (ε + h))) := by
        gcongr
        exact sweep_hausdorff hd _ hfin v
    _ ≤ _ := by gcongr

/-- The superlevel sets of the volume of `K` in balls are compact. -/
lemma level_compact {n : ℕ} {K : Set (E n)} (hK : IsCompact K) (ε : ℝ) {t : ℝ≥0∞}
    (ht : t ≠ 0) : IsCompact {x | t ≤ volume (K ∩ Metric.closedBall x ε)} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · rw [← closure_subset_iff_isClosed]
    intro x hx
    have h1 : ∀ k : ℕ, t ≤ volume (K ∩ Metric.closedBall x (ε + 1 / ((k : ℝ) + 1))) := by
      intro k
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx _ hk
      refine le_trans hy (measure_mono (inter_subset_inter_right _ ?_))
      apply Metric.closedBall_subset_closedBall'
      rw [dist_comm]
      linarith
    have hanti : Antitone fun k : ℕ => K ∩ Metric.closedBall x (ε + 1 / ((k : ℝ) + 1)) := by
      intro i j hij
      apply inter_subset_inter_right
      apply Metric.closedBall_subset_closedBall
      have : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
      linarith
    have hlim := tendsto_measure_iInter_atTop (μ := (volume : Measure (E n)))
      (fun k => (hK.measurableSet.inter Metric.isClosed_closedBall.measurableSet).nullMeasurableSet)
      hanti ⟨0, ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_left)⟩
    have hint : (⋂ k : ℕ, K ∩ Metric.closedBall x (ε + 1 / ((k : ℝ) + 1))) =
        K ∩ Metric.closedBall x ε := by
      ext y
      simp only [mem_iInter, mem_inter_iff, Metric.mem_closedBall]
      constructor
      · intro hy
        refine ⟨(hy 0).1, ?_⟩
        have hlim2 : Filter.Tendsto (fun k : ℕ => ε + 1 / ((k : ℝ) + 1)) Filter.atTop
            (nhds (ε + 0)) := tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at hlim2
        exact ge_of_tendsto' hlim2 fun k => (hy k).2
      · intro hy k
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact ⟨hy.1, hy.2.trans (by linarith)⟩
    rw [hint] at hlim
    exact ge_of_tendsto' hlim h1
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : E n)) (r := R + ε)).subset ?_
    intro x hx
    have hne : (K ∩ Metric.closedBall x ε).Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty] at hcon
      have hx' : t ≤ volume (K ∩ Metric.closedBall x ε) := hx
      rw [hcon, measure_empty] at hx'
      exact ht (le_antisymm hx' zero_le)
    obtain ⟨y, hy1, hy2⟩ := hne
    have h3 : dist y 0 ≤ R := hR hy1
    have h4 : dist y x ≤ ε := hy2
    change dist x 0 ≤ R + ε
    have := dist_triangle x y 0
    rw [dist_comm x y] at this
    linarith

/-- The main inequality, before the passage to the limit. -/
lemma main_ineq {d : ℕ} (hd : d ≠ 0) {K : Set (E (d + 1))} (hK : IsCompact K)
    (hM : μH[(d : ℝ)] (frontier K) ≠ ∞) {ε h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * h *
        (volume (Metric.closedBall (0 : E (d + 1)) 1)).toReal ^ (((d + 1 : ℕ) : ℝ)⁻¹) *
        (volume {x | Metric.closedBall x ε ⊆ K}).toReal ^
          ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ))) *
        volume (Metric.closedBall (0 : E (d + 1)) ε) ≤
      ENNReal.ofReal h * (cc d * (μH[(d : ℝ)] (frontier K) *
        volume (Metric.closedBall (0 : E (d + 1)) (ε + h)))) := by
  have hp : (0 : ℝ) < (((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    push_cast
    rw [add_sub_cancel_right]
    positivity
  rcases eq_or_ne (volume {x | Metric.closedBall x ε ⊆ K}) 0 with hzero | hne
  · rw [hzero, ENNReal.toReal_zero, Real.zero_rpow hp.ne', mul_zero, ENNReal.ofReal_zero, zero_mul]
    exact zero_le
  obtain ⟨p, hpe⟩ : ∃ p, p = (((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω, ω = (volume (Metric.closedBall (0 : E (d + 1)) 1)).toReal := ⟨_, rfl⟩
  rw [← hpe] at hp
  rw [← hpe, ← hω]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * h * ω ^ (((d + 1 : ℕ) : ℝ)⁻¹) *
        (volume {x | Metric.closedBall x ε ⊆ K}).toReal ^ p) := ⟨_, rfl⟩
  rw [← hQ]
  obtain ⟨β, hβ⟩ : ∃ β, β = volume (Metric.closedBall (0 : E (d + 1)) ε) := ⟨_, rfl⟩
  have hβt : β ≠ ∞ := hβ ▸ measure_closedBall_lt_top.ne
  rw [← hβ]
  -- the two functions
  obtain ⟨U, hU⟩ : ∃ U : E (d + 1) → ℝ≥0∞, U = fun x => volume (K ∩ Metric.closedBall x ε) :=
    ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : E (d + 1) → ℝ≥0∞, W = fun x =>
    μH[(d : ℝ)] (frontier K ∩ Metric.closedBall x (ε + h)) := ⟨_, rfl⟩
  have hfm : MeasurableSet (frontier K) := isClosed_frontier.measurableSet
  have hTU := tonelli volume hK.measurableSet ε
  have hTW : Measurable W ∧ ∫⁻ x, W x =
      μH[(d : ℝ)] (frontier K) * volume (Metric.closedBall (0 : E (d + 1)) (ε + h)) := by
    have : IsFiniteMeasure ((μH[(d : ℝ)] : Measure (E (d + 1))).restrict (frontier K)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hM.lt_top⟩
    have h1 := tonelli ((μH[(d : ℝ)] : Measure (E (d + 1))).restrict (frontier K))
      MeasurableSet.univ (ε + h)
    have h2 : (fun x => ((μH[(d : ℝ)] : Measure (E (d + 1))).restrict (frontier K))
        (univ ∩ Metric.closedBall x (ε + h))) = W := by
      funext x
      rw [univ_inter, Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, inter_comm, hW]
    rw [h2, Measure.restrict_apply_univ] at h1
    exact h1
  rw [← hU] at hTU
  obtain ⟨V, hV⟩ : ∃ V : E (d + 1) → ℝ≥0∞, V = fun x => U x + ENNReal.ofReal h * (cc d * W x) :=
    ⟨_, rfl⟩
  have hVm : Measurable V := by
    rw [hV]
    exact hTU.1.add ((hTW.1.const_mul _).const_mul _)
  have hUβ : ∀ x, U x ≤ β := by
    intro x
    rw [hU, hβ, ← Measure.addHaar_closedBall_center volume x ε]
    exact measure_mono inter_subset_right
  have hUt : ∀ x, U x ≠ ∞ := fun x => ne_top_of_le_ne_top hβt (hUβ x)
  have hWt : ∀ x, W x ≠ ∞ := fun x => by
    rw [hW]; exact ne_top_of_le_ne_top hM (measure_mono inter_subset_left)
  have hVt : ∀ x, V x ≠ ∞ := fun x => by
    rw [hV]
    exact ENNReal.add_ne_top.2 ⟨hUt x, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (cc_ne_top d) (hWt x))⟩
  have hUV : ∀ x, U x ≤ V x := fun x => by rw [hV]; exact le_self_add
  have hshift : ∀ x v : E (d + 1), ‖v‖ ≤ h → U (x + v) ≤ V x := by
    intro x v hv
    rw [hV, hU, hW]
    exact ball_shift hd hM x v hv
  -- superlevel sets
  have lev : ∀ (F : E (d + 1) → ℝ≥0∞) (_ : ∀ x, F x ≠ ∞) (t : ℝ),
      {x | t ≤ (F x).toReal} = {x | ENNReal.ofReal t ≤ F x} := by
    intro F hF t
    ext x
    exact (ENNReal.ofReal_le_iff_le_toReal (hF x)).symm
  have step : ∀ t : ℝ, 0 < t →
      volume {x | t ≤ (U x).toReal} + (Iic β.toReal).indicator (fun _ => Q) t ≤
        volume {x | t ≤ (V x).toReal} := by
    intro t ht
    rw [lev U hUt, lev V hVt]
    have ht' : ENNReal.ofReal t ≠ 0 := by simpa using ht
    have hc : IsCompact {x | ENNReal.ofReal t ≤ U x} := by
      rw [hU]; exact level_compact hK ε ht'
    by_cases hmem : t ≤ β.toReal
    · rw [indicator_of_mem (show t ∈ Iic β.toReal from hmem)]
      have hsub : {x | Metric.closedBall x ε ⊆ K} ⊆ {x | ENNReal.ofReal t ≤ U x} := by
        intro x hx
        have h1 : U x = β := by
          rw [hU, hβ, ← Measure.addHaar_closedBall_center volume x ε]
          exact congrArg volume (inter_eq_self_of_subset_right hx)
        change ENNReal.ofReal t ≤ U x
        rw [h1]
        exact (ENNReal.ofReal_le_iff_le_toReal hβt).2 hmem
      have hne' : volume {x | ENNReal.ofReal t ≤ U x} ≠ 0 := fun h0 =>
        hne (measure_mono_null hsub h0)
      have hbm := bm_ball (Nat.succ_ne_zero d) hc hne' hh
      rw [← hω, ← hpe] at hbm
      have hQle : Q ≤ ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * h * ω ^ (((d + 1 : ℕ) : ℝ)⁻¹) *
          (volume {x | ENNReal.ofReal t ≤ U x}).toReal ^ p) := by
        rw [hQ]
        apply ENNReal.ofReal_le_ofReal
        have hω0 : 0 ≤ ω := hω ▸ ENNReal.toReal_nonneg
        have h5 : (volume {x | Metric.closedBall x ε ⊆ K}).toReal ≤
            (volume {x | ENNReal.ofReal t ≤ U x}).toReal :=
          ENNReal.toReal_mono hc.measure_lt_top.ne (measure_mono hsub)
        have h6 := Real.rpow_le_rpow ENNReal.toReal_nonneg h5 hp.le
        have h7 : 0 ≤ ((d + 1 : ℕ) : ℝ) * h * ω ^ (((d + 1 : ℕ) : ℝ)⁻¹) := by positivity
        exact mul_le_mul_of_nonneg_left h6 h7
      have hsum : {x | ENNReal.ofReal t ≤ U x} + Metric.closedBall (0 : E (d + 1)) h ⊆
          {x | ENNReal.ofReal t ≤ V x} := by
        rintro _ ⟨x, hx, b, hb, rfl⟩
        have hb' : ‖-b‖ ≤ h := by rw [norm_neg]; exact mem_closedBall_zero_iff.1 hb
        have h8 := hshift (x + b) (-b) hb'
        rw [add_neg_cancel_right] at h8
        exact le_trans hx h8
      calc volume {x | ENNReal.ofReal t ≤ U x} + Q ≤ _ := by gcongr
        _ ≤ _ := hbm
        _ ≤ _ := measure_mono hsum
    · rw [indicator_of_notMem (show t ∉ Iic β.toReal from hmem), add_zero]
      exact measure_mono fun x hx => le_trans hx (hUV x)
  -- layer cake
  have lay : ∀ (F : E (d + 1) → ℝ≥0∞) (_ : Measurable F) (_ : ∀ x, F x ≠ ∞),
      ∫⁻ x, F x = ∫⁻ t in Ioi (0 : ℝ), volume {x | t ≤ (F x).toReal} := by
    intro F hFm hFt
    rw [← lintegral_eq_lintegral_meas_le volume
      (Filter.Eventually.of_forall fun x => ENNReal.toReal_nonneg) hFm.ennreal_toReal.aemeasurable]
    exact lintegral_congr fun x => (ENNReal.ofReal_toReal (hFt x)).symm
  have hmU : Measurable fun t : ℝ => volume {x | t ≤ (U x).toReal} :=
    Antitone.measurable fun s t hst => measure_mono fun x hx => le_trans hst hx
  have hint : ∫⁻ t in Ioi (0 : ℝ), (Iic β.toReal).indicator (fun _ => Q) t = Q * β := by
    rw [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      inter_comm, Ioi_inter_Iic, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hβt]
  have hA : (∫⁻ x, U x) + Q * β ≤ ∫⁻ x, V x := by
    rw [lay U hTU.1 hUt, lay V hVm hVt, ← hint, ← lintegral_add_left hmU]
    exact setLIntegral_mono' measurableSet_Ioi fun t ht => step t ht
  have hB : (∫⁻ x, V x) = (∫⁻ x, U x) + ENNReal.ofReal h * (cc d * (μH[(d : ℝ)] (frontier K) *
        volume (Metric.closedBall (0 : E (d + 1)) (ε + h)))) := by
    rw [hV, lintegral_add_left hTU.1, lintegral_const_mul _ (hTW.1.const_mul _),
      lintegral_const_mul _ hTW.1, hTW.2]
  have hUfin : (∫⁻ x, U x) ≠ ∞ := by
    rw [hTU.2]
    exact ENNReal.mul_ne_top hK.measure_lt_top.ne measure_closedBall_lt_top.ne
  rw [hB] at hA
  exact (ENNReal.add_le_add_iff_left hUfin).1 hA

/-- The inequality for the inner parallel sets of `K`, in real numbers. -/
lemma inner_ineq {d : ℕ} (hd : d ≠ 0) {K : Set (E (d + 1))} (hK : IsCompact K)
    (hM : μH[(d : ℝ)] (frontier K) ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ((d + 1 : ℕ) : ℝ) *
        (volume (Metric.closedBall (0 : E (d + 1)) 1)).toReal ^ (((d + 1 : ℕ) : ℝ)⁻¹) *
        (volume {x | Metric.closedBall x ε ⊆ K}).toReal ^
          ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)) ≤
      (cc d * μH[(d : ℝ)] (frontier K)).toReal := by
  obtain ⟨ω, hω⟩ : ∃ ω, ω = (volume (Metric.closedBall (0 : E (d + 1)) 1)).toReal := ⟨_, rfl⟩
  have hωt : volume (Metric.closedBall (0 : E (d + 1)) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  have hωe : volume (Metric.closedBall (0 : E (d + 1)) 1) = ENNReal.ofReal ω := by
    rw [hω, ENNReal.ofReal_toReal hωt]
  have hω0 : 0 < ω := hω ▸ ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume 0 one_pos).ne' hωt
  obtain ⟨C, hC⟩ : ∃ C, C = (cc d * μH[(d : ℝ)] (frontier K)).toReal := ⟨_, rfl⟩
  have hCt : cc d * μH[(d : ℝ)] (frontier K) ≠ ∞ := ENNReal.mul_ne_top (cc_ne_top d) hM
  have hCe : cc d * μH[(d : ℝ)] (frontier K) = ENNReal.ofReal C := by
    rw [hC, ENNReal.ofReal_toReal hCt]
  have hC0 : 0 ≤ C := hC ▸ ENNReal.toReal_nonneg
  obtain ⟨q, hq⟩ : ∃ q, q = (volume {x | Metric.closedBall x ε ⊆ K}).toReal ^
          ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ Real.rpow_nonneg ENNReal.toReal_nonneg _
  rw [← hω, ← hC, ← hq]
  have key : ∀ h : ℝ, 0 < h → ((d + 1 : ℕ) : ℝ) * ω ^ (((d + 1 : ℕ) : ℝ)⁻¹) * q * ε ^ (d + 1) ≤
      C * (ε + h) ^ (d + 1) := by
    intro h hh
    have h1 := main_ineq hd hK hM (ε := ε) hh
    rw [← hω, ← hq, Measure.addHaar_closedBall' _ _ hε.le,
      Measure.addHaar_closedBall' _ _ (add_pos hε hh).le, finrank_euclideanSpace_fin,
      ← mul_assoc (cc d), hCe, hωe, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_mul hh.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 : (h * ω) * (((d + 1 : ℕ) : ℝ) * ω ^ (((d + 1 : ℕ) : ℝ)⁻¹) * q * ε ^ (d + 1)) ≤
        (h * ω) * (C * (ε + h) ^ (d + 1)) := by
      calc (h * ω) * (((d + 1 : ℕ) : ℝ) * ω ^ (((d + 1 : ℕ) : ℝ)⁻¹) * q * ε ^ (d + 1))
          = ((d + 1 : ℕ) : ℝ) * h * ω ^ (((d + 1 : ℕ) : ℝ)⁻¹) * q * (ε ^ (d + 1) * ω) := by ring
        _ ≤ h * (C * ((ε + h) ^ (d + 1) * ω)) := h1
        _ = (h * ω) * (C * (ε + h) ^ (d + 1)) := by ring
    exact le_of_mul_le_mul_left h2 (mul_pos hh hω0)
  have hlim : Filter.Tendsto (fun h : ℝ => C * (ε + h) ^ (d + 1)) (nhdsWithin 0 (Ioi 0))
      (nhds (C * ε ^ (d + 1))) := by
    have hc : Continuous fun h : ℝ => C * (ε + h) ^ (d + 1) := by fun_prop
    have := hc.tendsto 0
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hfin : ((d + 1 : ℕ) : ℝ) * ω ^ (((d + 1 : ℕ) : ℝ)⁻¹) * q * ε ^ (d + 1) ≤ C * ε ^ (d + 1) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact key h hh
  exact le_of_mul_le_mul_right hfin (by positivity)

/-- The boundary has volume zero if its Hausdorff measure is finite. -/
lemma vol_frontier {d : ℕ} (hd : d ≠ 0) {S : Set (E (d + 1))} (hM : μH[(d : ℝ)] S ≠ ∞) :
    volume S = 0 := by
  have h1 := sweep_hausdorff hd S hM 0
  rw [norm_zero, ENNReal.ofReal_zero, zero_mul] at h1
  have h2 : S ⊆ sweep S 0 := fun x hx => ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hx⟩
  exact le_antisymm ((measure_mono h2).trans h1) zero_le

/-- The isoperimetric inequality for compact sets. -/
theorem isoperimetric {d : ℕ} (hd : d ≠ 0) {K : Set (E (d + 1))} (hK : IsCompact K) :
    ((d + 1 : ℕ) : ℝ≥0∞) * volume (Metric.closedBall (0 : E (d + 1)) 1) ^ (((d + 1 : ℕ) : ℝ)⁻¹) *
        volume K ^ ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)) ≤
      cc d * μH[(d : ℝ)] (frontier K) := by
  rcases eq_or_ne (μH[(d : ℝ)] (frontier K)) ∞ with hM | hM
  · rw [hM, ENNReal.mul_top (cc_ne_zero d)]
    exact le_top
  obtain ⟨p, hpe⟩ : ∃ p, p = (((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hp : 0 ≤ p := by
    rw [hpe]; push_cast; rw [add_sub_cancel_right]; positivity
  rw [← hpe]
  have hωt : volume (Metric.closedBall (0 : E (d + 1)) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  have hin : ∀ ε : ℝ, 0 < ε →
      ((d + 1 : ℕ) : ℝ≥0∞) * volume (Metric.closedBall (0 : E (d + 1)) 1) ^ (((d + 1 : ℕ) : ℝ)⁻¹) *
        volume {x | Metric.closedBall x ε ⊆ K} ^ p ≤ cc d * μH[(d : ℝ)] (frontier K) := by
    intro ε hε
    have hsub : {x | Metric.closedBall x ε ⊆ K} ⊆ K := fun x hx =>
      hx (Metric.mem_closedBall_self hε.le)
    have ht : volume {x | Metric.closedBall x ε ⊆ K} ≠ ∞ :=
      ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono hsub)
    have h1 := inner_ineq hd hK hM hε
    rw [← hpe] at h1
    have h2 := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top (cc_ne_top d) hM),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp, ENNReal.ofReal_toReal hωt,
      ENNReal.ofReal_toReal ht] at h2
    exact h2
  -- passage to the limit
  have hmono : Monotone fun k : ℕ => {x | Metric.closedBall x (1 / ((k : ℝ) + 1)) ⊆ K} := by
    intro i j hij x hx
    have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
    exact (Metric.closedBall_subset_closedBall hle).trans hx
  have hlim := tendsto_measure_iUnion_atTop (μ := (volume : Measure (E (d + 1)))) hmono
  have hunion : volume (⋃ k : ℕ, {x | Metric.closedBall x (1 / ((k : ℝ) + 1)) ⊆ K}) = volume K := by
    apply le_antisymm
    · apply measure_mono
      refine iUnion_subset fun k x hx => hx (Metric.mem_closedBall_self (by positivity))
    · have hK1 : K ⊆ interior K ∪ frontier K := by
        intro x hx
        by_cases hi : x ∈ interior K
        · exact Or.inl hi
        · exact Or.inr ⟨subset_closure hx, hi⟩
      have hint : interior K ⊆ ⋃ k : ℕ, {x | Metric.closedBall x (1 / ((k : ℝ) + 1)) ⊆ K} := by
        intro x hx
        obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
        refine mem_iUnion.2 ⟨k, ?_⟩
        exact (Metric.closedBall_subset_ball hk).trans (hb.trans interior_subset)
      calc volume K ≤ volume (interior K ∪ frontier K) := measure_mono hK1
        _ ≤ volume (interior K) + volume (frontier K) := measure_union_le _ _
        _ = volume (interior K) := by rw [vol_frontier hd hM, add_zero]
        _ ≤ _ := measure_mono hint
  rw [hunion] at hlim
  have hlim2 : Filter.Tendsto (fun k : ℕ => ((d + 1 : ℕ) : ℝ≥0∞) *
      volume (Metric.closedBall (0 : E (d + 1)) 1) ^ (((d + 1 : ℕ) : ℝ)⁻¹) *
        volume {x | Metric.closedBall x (1 / ((k : ℝ) + 1)) ⊆ K} ^ p) Filter.atTop
      (nhds (((d + 1 : ℕ) : ℝ≥0∞) *
        volume (Metric.closedBall (0 : E (d + 1)) 1) ^ (((d + 1 : ℕ) : ℝ)⁻¹) * volume K ^ p)) := by
    apply ENNReal.Tendsto.const_mul
    · exact ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp hlim
    · right
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hωt)
  exact le_of_tendsto' hlim2 fun k => hin _ (by positivity)

end IsoK

theorem OMA.solution : type_of% @OMA.S_mo_294882.main := by
  intro n hn K hK
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd : d ≠ 0 := by omega
  have h := IsoK.isoperimetric hd hK
  have e : ((d + 1 : ℕ) : ℝ) - 1 = d := by push_cast; ring
  rw [one_div, e]
  rw [e] at h
  exact h
