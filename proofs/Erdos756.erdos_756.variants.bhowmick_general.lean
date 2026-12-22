import FormalConjectures.ErdosProblems.«756»
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite

namespace OMA.E756
open Finset
open scoped Classical

noncomputable def uc (t : ℝ) : ℂ := circleMap 0 1 t
noncomputable def pv (k : ℕ) (i : Fin k) : ℂ := uc ((2 * (i.val : ℝ) + 1) * (Real.pi / k))
noncomputable def poly (k : ℕ) : Finset ℂ := univ.image (pv k)
noncomputable def chord (k j : ℕ) : ℝ := ‖uc (2 * (j : ℝ) * (Real.pi / k)) - 1‖
noncomputable def er (k : ℕ) : ℝ := Real.cos (Real.pi / k)
noncomputable def ph (k : ℕ) : ℝ := 2 * ((k / 2 : ℕ) : ℝ) * (Real.pi / k) - Real.pi
noncomputable def mv (c q z : ℂ) : ℂ := c + q * z
noncomputable def mpoly (k : ℕ) (c q : ℂ) : Finset ℂ := (poly k).image (mv c q)
noncomputable def cc (k : ℕ) : ℕ → ℂ | 0 => 0 | i + 1 => cc k i + ((2 * er k : ℝ) : ℂ) * uc (ph k) ^ i
noncomputable def cp (k i : ℕ) : Finset ℂ := mpoly k (cc k i) (uc (ph k) ^ i)
noncomputable def cu (k i : ℕ) : Finset ℂ := (range (i + 1)).biUnion (cp k)

lemma uc_norm (t : ℝ) : ‖uc t‖ = 1 := by simp [uc]
lemma uc_add (t u : ℝ) : uc (t + u) = uc t * uc u := by symm; simpa [uc] using circleMap_zero_mul 1 1 t u
lemma uc_sub (t : ℝ) : uc (t - 2 * Real.pi) = uc t := by simpa only [uc, sub_add_cancel] using (periodic_circleMap 0 1 (t - 2 * Real.pi)).symm
lemma uc_pow (t : ℝ) (i : ℕ) : uc t ^ i = uc ((i : ℝ) * t) := by simpa [uc, one_pow] using circleMap_zero_pow i 1 t

lemma pv_inj (k : ℕ) : Function.Injective (pv k) := fun i j heq => by
  have hk : 0 < (k : ℝ) := by exact_mod_cast (i.isLt.trans_le' (Nat.zero_le _))
  let t := Real.pi / (k : ℝ); have ht : 0 < t := div_pos Real.pi_pos hk
  have hπ : (k : ℝ) * t = Real.pi := by dsimp [t]; field_simp
  have hi : (i.val : ℝ) < k := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < k := by exact_mod_cast j.isLt
  have habs : |(2 * (i.val : ℝ) + 1) * t - (2 * (j.val : ℝ) + 1) * t| < 2 * Real.pi := by
    rw [abs_lt]
    constructor <;> nlinarith only [mul_lt_mul_of_pos_right hi ht, mul_lt_mul_of_pos_right hj ht,
      mul_nonneg (Nat.cast_nonneg i.val) ht.le, mul_nonneg (Nat.cast_nonneg j.val) ht.le, hπ]
  have harg := eq_of_circleMap_eq (R := 1) (by norm_num) habs heq
  exact Fin.ext (by exact_mod_cast mul_right_cancel₀ ht.ne' (by nlinarith only [harg] : (i.val : ℝ) * t = j.val * t))

lemma pv_shift (k : ℕ) (i j : Fin k) : pv k (i + j) = uc (2 * (j.val : ℝ) * (Real.pi / k)) * pv k i := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  let t := Real.pi / (k : ℝ); have hπ : (k : ℝ) * t = Real.pi := by dsimp [t]; field_simp
  change uc ((2 * ((i + j).val : ℝ) + 1) * t) = uc (2 * (j.val : ℝ) * t) * uc ((2 * (i.val : ℝ) + 1) * t)
  rw [← uc_add, Fin.val_add_eq_ite]; split
  · rename_i h; rw [Nat.cast_sub h, Nat.cast_add,
      show (2 * ((i.val : ℝ) + (j.val : ℝ) - k) + 1) * t = 2 * (j.val : ℝ) * t + (2 * (i.val : ℝ) + 1) * t - 2 * Real.pi by nlinarith only [hπ], uc_sub]
  · rw [Nat.cast_add]; congr 1; ring

lemma chord_sq (k j : ℕ) : chord k j ^ 2 = 2 - 2 * Real.cos (2 * (j : ℝ) * (Real.pi / k)) := by
  let t := 2 * (j : ℝ) * (Real.pi / k)
  have hn : Complex.normSq (uc t) = 1 := by rw [Complex.normSq_eq_norm_sq, uc_norm, one_pow]
  change ‖uc t - 1‖ ^ 2 = 2 - 2 * Real.cos t
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, uc, circleMap_zero_re] at hn ⊢
  nlinarith only [hn]

lemma chord_inj {k a b : ℕ} (hk : 0 < k) (ha : 2 * a < k) (hb : 2 * b < k) (heq : chord k a = chord k b) : a = b := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  let t := Real.pi / (k : ℝ); have ht : 0 < t := div_pos Real.pi_pos hkR
  have hπ : (k : ℝ) * t = Real.pi := by dsimp [t]; field_simp
  have ham : 2 * (a : ℝ) * t ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by rw [← hπ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha.le) ht.le⟩
  have hbm : 2 * (b : ℝ) * t ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by rw [← hπ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb.le) ht.le⟩
  have hsq := congrArg (· ^ 2) heq; rw [chord_sq, chord_sq] at hsq
  have harg := Real.strictAntiOn_cos.injOn ham hbm (by change 2 - 2 * Real.cos (2 * (a : ℝ) * t) = 2 - 2 * Real.cos (2 * (b : ℝ) * t) at hsq; linarith only [hsq])
  exact_mod_cast mul_right_cancel₀ ht.ne' (by nlinarith only [harg] : (a : ℝ) * t = b * t)

lemma mv_inj (c : ℂ) {q : ℂ} (hq : ‖q‖ = 1) : Function.Injective (mv c q) := fun _ _ he =>
  mul_left_cancel₀ (fun h => by simp [h] at hq) (add_left_cancel he)

lemma mpoly_card (k : ℕ) (c : ℂ) {q : ℂ} (hq : ‖q‖ = 1) : (mpoly k c q).card = k := by
  rw [mpoly, card_image_of_injective _ (mv_inj c hq), poly, card_image_of_injective _ (pv_inj k)]; simp

lemma mpoly_mult {k j : ℕ} (hj : 0 < j) (hj' : 2 * j < k) (c : ℂ) {q : ℂ} (hq : ‖q‖ = 1) :
    k ≤ distanceMultiplicity (mpoly k c q) (chord k j) := by
  have hk : 0 < k := by omega
  let _ : NeZero k := ⟨hk.ne'⟩; let J : Fin k := ⟨j, by omega⟩
  let v := mv c q ∘ pv k; have hv : Function.Injective v := (mv_inj c hq).comp (pv_inj k)
  have hd (i : Fin k) : dist (v i) (v (i + J)) = chord k j := by
    simp only [v, Function.comp_apply, dist_eq_norm, mv]
    rw [show c + q * pv k i - (c + q * pv k (i + J)) = q * (pv k i - pv k (i + J)) by ring, norm_mul, hq, one_mul,
      ← dist_eq_norm, dist_comm, dist_eq_norm, pv_shift, ← sub_one_mul, norm_mul, show ‖pv k i‖ = 1 from uc_norm _, mul_one]; rfl
  rw [mpoly, poly, image_image]
  let S := (univ : Finset (Fin k)).image fun i => (v i, v (i + J))
  let T := (univ : Finset (Fin k)).image fun i => (v (i + J), v i)
  let D := (univ.image v).offDiag.filter fun p => dist p.1 p.2 = chord k j
  have hj0 : J ≠ 0 := fun h => by have := congrArg Fin.val h; simp [J] at this; omega
  have htwo : J + J ≠ 0 := fun h => by
    have := congrArg Fin.val h; simp only [Fin.val_add, Fin.val_zero, J, Nat.mod_eq_of_lt (show j + j < k by omega)] at this; omega
  have hne (i : Fin k) : v i ≠ v (i + J) := fun h => hj0 (add_left_cancel (by simpa using (hv h).symm : i + J = i + 0))
  have hST : Disjoint S T := disjoint_left.2 fun _ h1 h2 => by
    obtain ⟨a, _, rfl⟩ := mem_image.1 h1; obtain ⟨b, _, heq⟩ := mem_image.1 h2
    exact htwo (add_left_cancel (by rw [← add_assoc, hv (congrArg Prod.fst heq), ← hv (congrArg Prod.snd heq), add_zero] : b + (J + J) = b + 0))
  have hSD : S ⊆ D := fun _ hp => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hp
    exact mem_filter.2 ⟨mem_offDiag.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _), hne i⟩, hd i⟩
  have hTD : T ⊆ D := fun _ hp => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hp
    exact mem_filter.2 ⟨mem_offDiag.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _), (hne i).symm⟩, (dist_comm ..).trans (hd i)⟩
  have hc := card_le_card (union_subset hSD hTD)
  rw [card_union_of_disjoint hST, card_image_of_injective _ (fun _ _ h => hv (congrArg Prod.fst h)),
    card_image_of_injective _ (fun _ _ h => hv (congrArg Prod.snd h))] at hc
  simp only [card_univ, Fintype.card_fin] at hc; change k ≤ D.card / 2; omega

lemma poly_refl_inter (k : ℕ) (hk : 2 ≤ k) (hs : 0 < er k) :
    (poly k ∩ (poly k).image fun z => ((2 * er k : ℝ) : ℂ) - z).card = 2 := by
  let i : Fin k := ⟨0, by omega⟩; let j : Fin k := ⟨k - 1, by omega⟩
  let x := pv k i; let y := pv k j; let t := Real.pi / (k : ℝ); let S : ℂ := ((2 * er k : ℝ) : ℂ)
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hπ : (k : ℝ) * t = Real.pi := by dsimp [t]; field_simp
  have hx : x = uc t := by simp [x, i, pv, t]
  have hy : y = uc (2 * Real.pi - t) := by
    change uc ((2 * ((k - 1 : ℕ) : ℝ) + 1) * t) = _; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; congr 1; nlinarith only [hπ]
  have hxRe : x.re = er k := by simp [hx, uc, circleMap_zero_re, t, er]
  have hyRe : y.re = er k := by simp [hy, uc, circleMap_zero_re, Real.cos_two_pi_sub, t, er]
  have hyIm : y.im = -x.im := by simp [hx, hy, uc, circleMap_zero_im, Real.sin_two_pi_sub]
  have hxy : x ≠ y := fun h => by have := congrArg Fin.val (pv_inj k h); dsimp [i, j] at this; omega
  have hxP : x ∈ poly k := mem_image_of_mem _ (mem_univ i)
  have hyP : y ∈ poly k := mem_image_of_mem _ (mem_univ j)
  have hflip : S - x = y := Complex.ext (by simp only [S, Complex.sub_re, Complex.ofReal_re, hxRe, hyRe]; ring) (by simp [S, hyIm])
  have hset : poly k ∩ (poly k).image (fun z => S - z) = {x, y} := by
    ext z; simp only [mem_inter, mem_image, mem_insert, mem_singleton]; constructor
    · rintro ⟨hz, w, hw, hwz⟩
      have hN {u : ℂ} (hu : u ∈ poly k) : Complex.normSq u = 1 := by
        obtain ⟨l, _, rfl⟩ := mem_image.1 hu; rw [Complex.normSq_eq_norm_sq, show ‖pv k l‖ = 1 from uc_norm _, one_pow]
      have hNz := hN hz; have hNw : Complex.normSq (S - z) = 1 := by rw [← show w = S - z by rw [← hwz]; ring]; exact hN hw
      have hNx := hN hxP
      simp only [Complex.normSq_apply] at hNz hNx
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, S, Complex.ofReal_re, Complex.ofReal_im, zero_sub] at hNw
      have hzRe : z.re = er k := sub_eq_zero.1 ((mul_eq_zero.1 (by nlinarith only [hNz, hNw] : er k * (z.re - er k) = 0)).resolve_left hs.ne')
      rw [hxRe] at hNx; rw [hzRe] at hNz
      rcases mul_eq_zero.1 (by nlinarith only [hNx, hNz] : (z.im - x.im) * (z.im + x.im) = 0) with h | h
      · exact Or.inl (Complex.ext (hzRe.trans hxRe.symm) (sub_eq_zero.1 h))
      · exact Or.inr (Complex.ext (hzRe.trans hyRe.symm) (by rw [hyIm]; linarith only [h]))
    · rintro (rfl | rfl)
      · exact ⟨hxP, y, hyP, by rw [← hflip]; ring⟩
      · exact ⟨hyP, x, hxP, hflip⟩
  change (poly k ∩ (poly k).image (fun z => S - z)).card = 2
  rw [hset, card_insert_of_notMem (by simpa using hxy), card_singleton]

lemma ph_rot (k : ℕ) (hk : 0 < k) : (poly k).image (fun z => uc (ph k) * z) = (poly k).image Neg.neg := by
  let j : Fin k := ⟨k / 2, by omega⟩; let a := 2 * ((k / 2 : ℕ) : ℝ) * (Real.pi / k)
  have hph : uc (ph k) = -(uc a) := by
    change uc (a - Real.pi) = _
    rw [show a - Real.pi = a + Real.pi - 2 * Real.pi by ring, uc_sub, uc_add, show uc Real.pi = -1 by simp [uc, circleMap_zero, Complex.exp_pi_mul_I]]; ring
  have hsh : (poly k).image (fun z => uc a * z) = poly k := eq_of_subset_of_card_le
    (fun z hz => by obtain ⟨_, hw, rfl⟩ := mem_image.1 hz; obtain ⟨i, _, rfl⟩ := mem_image.1 hw; exact mem_image.2 ⟨i + j, mem_univ _, pv_shift k i j⟩)
    (by rw [card_image_of_injective _ (mul_right_injective₀ fun h => by have := uc_norm a; simp [h] at this)])
  calc _ = (poly k).image (fun z => -(uc a * z)) := by simp [hph]
    _ = ((poly k).image (fun z => uc a * z)).image Neg.neg := by rw [image_image]; rfl
    _ = _ := by rw [hsh]

lemma uc_re_gt {t : ℝ} (ht : |t| ≤ Real.pi / 6) : 3 / 4 < (uc t).re := by
  have hcos : Real.cos (Real.pi / 6) ≤ Real.cos t := by
    simpa [Real.cos_abs] using Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ht
  have h3 : (3 / 2 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [uc, circleMap_zero_re]; linarith [Real.cos_pi_div_six]

lemma shift_re {k m : ℕ} (hk : 8 * (m + 1) ≤ k) {i : ℕ} (hi : i ≤ m) :
    1 < (((2 * er k : ℝ) : ℂ) * uc (ph k) ^ i).re := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let t := Real.pi / (k : ℝ); have ht : 0 < t := div_pos Real.pi_pos hkR
  have hπ : (k : ℝ) * t = Real.pi := by dsimp [t]; field_simp
  have hki : (i : ℝ) ≤ (k : ℝ) / 6 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).2 (by exact_mod_cast (show i * 6 ≤ k by omega))
  have hkt : t ≤ Real.pi / 6 := by
    have : (1 : ℝ) ≤ (k : ℝ) / 6 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).2 (by exact_mod_cast (show 1 * 6 ≤ k by omega))
    nlinarith only [mul_le_mul_of_nonneg_right this ht.le, hπ]
  have hph : |ph k| ≤ t := by
    have hlo : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show k ≤ 2 * (k / 2) + 1 by omega)
    have hhi : 2 * ((k / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show 2 * (k / 2) ≤ k by omega)
    change |2 * ((k / 2 : ℕ) : ℝ) * t - Real.pi| ≤ t; rw [abs_le]
    constructor <;> nlinarith only [hπ, mul_le_mul_of_nonneg_right hlo ht.le, mul_le_mul_of_nonneg_right hhi ht.le]
  have hposS : 3 / 4 < er k := by simpa only [uc, circleMap_zero_re, one_mul, er, t] using uc_re_gt (show |t| ≤ Real.pi / 6 by rwa [abs_of_pos ht])
  have hposR : 3 / 4 < (uc (ph k) ^ i).re := by
    rw [uc_pow]; refine uc_re_gt ?_; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
    exact (mul_le_mul_of_nonneg_left hph (Nat.cast_nonneg i)).trans ((mul_le_mul_of_nonneg_right hki ht.le).trans_eq (by nlinarith only [hπ]))
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; nlinarith

lemma mult_union {X : Type*} [MetricSpace X] (A B : Finset X) (d : ℝ) (t : ℕ)
    (hi : (A ∩ B).card = 1 ∨ (A ∩ B).card = 2) (hA : A.card + t ≤ distanceMultiplicity A d) (hB : B.card ≤ distanceMultiplicity B d) :
    (A ∪ B).card + t + 1 ≤ distanceMultiplicity (A ∪ B) d := by
  let ps (S : Finset X) := S.offDiag.filter fun p => dist p.1 p.2 = d
  have hsub : ps A ∪ ps B ⊆ ps (A ∪ B) := union_subset (filter_subset_filter _ (offDiag_mono subset_union_left)) (filter_subset_filter _ (offDiag_mono subset_union_right))
  have hint : ps A ∩ ps B ⊆ (A ∩ B).offDiag := fun p hp => by
    obtain ⟨ha, hb⟩ := mem_inter.1 hp; obtain ⟨ha1, ha2, hne⟩ := mem_offDiag.1 (mem_filter.1 ha).1; obtain ⟨hb1, hb2, _⟩ := mem_offDiag.1 (mem_filter.1 hb).1
    exact mem_offDiag.2 ⟨mem_inter.2 ⟨ha1, hb1⟩, mem_inter.2 ⟨ha2, hb2⟩, hne⟩
  have h1 := card_le_card hsub; have h2 := card_le_card hint; rw [offDiag_card] at h2
  have h3 := card_union_add_card_inter A B; have h4 := card_union_add_card_inter (ps A) (ps B)
  change A.card + t ≤ (ps A).card / 2 at hA; change B.card ≤ (ps B).card / 2 at hB; change (A ∪ B).card + t + 1 ≤ (ps (A ∪ B)).card / 2
  rcases hi with hi | hi <;> rw [hi] at h2 h3 <;> omega

lemma cu_card_mult {k m : ℕ} (hk : 8 * (m + 1) ≤ k) (i : ℕ) (hi : i ≤ m) :
    (cu k i).card = k + i * (k - 2) ∧ ∀ j, 0 < j → 2 * j < k → (cu k i).card + i ≤ distanceMultiplicity (cu k i) (chord k j) := by
  have hrot (l : ℕ) : ‖uc (ph k) ^ l‖ = 1 := by rw [norm_pow, uc_norm, one_pow]
  induction i with
  | zero =>
    have heq : cu k 0 = cp k 0 := by simp [cu]
    have hc : (cp k 0).card = k := mpoly_card k _ (hrot 0)
    exact ⟨by simp [heq, hc], fun j hj hj' => by rw [heq, hc, add_zero]; exact mpoly_mult hj hj' _ (hrot 0)⟩
  | succ i ih =>
    obtain ⟨hc, hrich⟩ := ih (by omega)
    have hover : (cu k i ∩ cp k (i + 1)).card = 2 := by
      have hdisj {a b : ℕ} (hab : a + 1 < b) (hb : b ≤ m) : Disjoint (cp k a) (cp k b) := by
        have hstep {l : ℕ} (hl : l ≤ m) : (cc k l).re + 1 < (cc k (l + 1)).re := by simp only [cc, Complex.add_re]; linarith only [shift_re hk hl]
        have hmon (j l : ℕ) (hjl : j ≤ l) (hl : l ≤ m) : (cc k j).re ≤ (cc k l).re := by
          induction l with
          | zero => simp [show j = 0 by omega]
          | succ l ihl =>
            by_cases h : j = l + 1
            · subst h; exact le_rfl
            · linarith only [ihl (by omega) (by omega), hstep (show l ≤ m by omega)]
        have hbd : (cc k a).re + 2 < (cc k b).re := by linarith only [hstep (show a ≤ m by omega), hstep (show a + 1 ≤ m by omega), hmon (a + 2) b (by omega) hb]
        refine disjoint_left.2 fun z hza hzb => ?_
        have hcl (l : ℕ) (hzl : z ∈ cp k l) : |z.re - (cc k l).re| ≤ 1 := by
          obtain ⟨w, hw, rfl⟩ := mem_image.1 hzl; obtain ⟨u, _, rfl⟩ := mem_image.1 hw
          have hh := Complex.abs_re_le_norm (mv (cc k l) (uc (ph k) ^ l) (pv k u) - cc k l)
          rw [mv, add_sub_cancel_left, norm_mul, hrot l, one_mul, show ‖pv k u‖ = 1 from uc_norm _] at hh
          simpa only [mv, Complex.add_re, add_sub_cancel_left] using hh
        linarith only [hbd, (abs_le.1 (hcl a hza)).2, (abs_le.1 (hcl b hzb)).1]
      have heq : cu k i ∩ cp k (i + 1) = cp k i ∩ cp k (i + 1) := by
        ext z; simp only [cu, mem_inter, mem_biUnion, mem_range]; constructor
        · rintro ⟨⟨j, hj, hz⟩, hn⟩
          by_cases hji : j = i
          · exact ⟨hji ▸ hz, hn⟩
          · exact (disjoint_left.1 (hdisj (by omega) hi) hz hn).elim
        · rintro ⟨hz, hn⟩; exact ⟨⟨i, by omega, hz⟩, hn⟩
      rw [heq]
      let c := cc k i; let l := uc (ph k); let q := l ^ i; let S : ℂ := ((2 * er k : ℝ) : ℂ)
      have hnext : cp k (i + 1) = ((poly k).image fun z => S - z).image (mv c q) := calc
        _ = ((poly k).image fun z => l * z).image fun z => mv c q (S + z) := by
          unfold cp mpoly; rw [image_image]; refine image_congr fun z _ => ?_; simp only [Function.comp_apply, mv, cc, pow_succ]; dsimp [c, q, l, S]; ring
        _ = ((poly k).image Neg.neg).image fun z => mv c q (S + z) := by rw [ph_rot k (by omega)]
        _ = _ := by rw [image_image, image_image]; exact image_congr fun z _ => by simp only [Function.comp_apply, sub_eq_add_neg]
      change ((poly k).image (mv c q) ∩ cp k (i + 1)).card = 2
      rw [hnext, ← image_inter _ _ (mv_inj c (hrot i)), card_image_of_injective _ (mv_inj c (hrot i))]
      exact poly_refl_inter k (by omega) (by have h := shift_re hk (Nat.zero_le m); simp only [pow_zero, mul_one, Complex.ofReal_re] at h; linarith)
    have hsucc : cu k (i + 1) = cu k i ∪ cp k (i + 1) := by rw [cu, range_add_one, biUnion_insert, union_comm]; rfl
    have hnc : (cp k (i + 1)).card = k := mpoly_card k _ (hrot (i + 1))
    have hsum := card_union_add_card_inter (cu k i) (cp k (i + 1)); rw [hover, hc, hnc, ← hsucc] at hsum
    exact ⟨by rw [Nat.succ_mul]; omega, fun j hj hj' => by
      rw [hsucc]; simpa only [Nat.add_assoc] using mult_union _ _ (chord k j) i (Or.inr hover) (hrich j hj hj') (by rw [hnc]; exact mpoly_mult hj hj' _ (hrot (i + 1)))⟩

lemma add_single (k : ℕ) (hk : 0 < k) (A : Finset ℂ) (a : ℂ) (ha : a ∈ A) (t r : ℕ)
    (hA : ∀ j, 0 < j → 2 * j < k → A.card + t ≤ distanceMultiplicity A (chord k j)) :
    ∃ B : Finset ℂ, a ∈ B ∧ B.card = A.card + r * (k - 1) ∧ ∀ j, 0 < j → 2 * j < k → B.card + t + r ≤ distanceMultiplicity B (chord k j) := by
  induction r with
  | zero => exact ⟨A, ha, by simp, fun j hj hj' => by simpa using hA j hj hj'⟩
  | succ r ih =>
    obtain ⟨B, haB, hBc, hB⟩ := ih
    let p := pv k ⟨0, hk⟩; have hp : p ∈ poly k := mem_image_of_mem _ (mem_univ _)
    have hInj : (Set.Ioo (0 : ℝ) (2 * Real.pi)).InjOn uc :=
      (injOn_circleMap_of_abs_sub_le' (c := 0) (R := 1) (by norm_num) (by simp)).mono Set.Ioo_subset_Ico_self
    obtain ⟨q, ⟨θ, _, rfl⟩, hqNot⟩ := ((Set.Ioo_infinite (by positivity : (0 : ℝ) < 2 * Real.pi)).image hInj).exists_notMem_finset
      ((B ×ˢ (poly k).erase p).image fun xy => (xy.1 - a) / (xy.2 - p))
    let c := a - uc θ * p; let P := mpoly k c (uc θ)
    have hBP : B ∩ P = {a} := by
      ext x; simp only [mem_inter, mem_singleton]; constructor
      · rintro ⟨hx, hxP⟩; obtain ⟨y, hy, hxy⟩ := mem_image.1 hxP
        by_cases h : y = p
        · rw [h, mv] at hxy; rw [← hxy]; dsimp [c]; ring
        · exact (hqNot (mem_image.2 ⟨(x, y), mem_product.2 ⟨hx, mem_erase.2 ⟨h, hy⟩⟩,
            ((eq_div_iff (sub_ne_zero.2 h)).2 (by rw [← hxy, mv]; dsimp [c]; ring)).symm⟩)).elim
      · rintro rfl; exact ⟨haB, mem_image.2 ⟨p, hp, by dsimp [mv, c]; ring⟩⟩
    have hPk : P.card = k := mpoly_card k c (uc_norm θ)
    have hBPc : (B ∩ P).card = 1 := by simp [hBP]
    have hsum := card_union_add_card_inter B P; rw [hBc, hPk, hBPc] at hsum
    exact ⟨B ∪ P, mem_union_left _ haB, by rw [Nat.succ_mul]; omega, fun j hj hj' => by
      simpa only [Nat.add_assoc] using mult_union B P (chord k j) (t + r) (Or.inl hBPc)
        (by simpa only [Nat.add_assoc] using hB j hj hj') (by rw [hPk]; exact mpoly_mult hj hj' c (uc_norm θ))⟩

end OMA.E756

open OMA.E756 Finset
open scoped Classical

theorem OMA.solution : type_of% @Erdos756.erdos_756.variants.bhowmick_general := fun m hm => by
  refine Filter.eventually_atTop.2 ⟨(8 * (m + 1)) * (m + 1) + 2, fun n hN => ?_⟩
  let k := (n - 2) / (m + 1); let r := (n - 2) % (m + 1); let e := m - r
  have hr : r < m + 1 := Nat.mod_lt _ (by omega); have her : e + r = m := by dsimp [e]; omega
  have hk : 8 * (m + 1) ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).2 (by omega)
  have hdiv : n = (m + 1) * k + 2 + r := by have := Nat.div_add_mod (n - 2) (m + 1); change (m + 1) * k + r = n - 2 at this; omega
  let A := cu (k + 2) e; have hE := cu_card_mult (m := m) (k := k + 2) (by omega) e (by omega)
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < A.card by change 0 < (cu (k + 2) e).card; rw [hE.1]; omega)
  obtain ⟨B, _, hBc, hBr⟩ := add_single (k + 2) (by omega) A a ha e r hE.2
  have hcard : B.card = n := by
    have hAc : A.card = k + 2 + e * k := by simpa using hE.1
    have : e * k + r * k = m * k := by rw [← add_mul, her]
    have : (m + 1) * k = m * k + k := by ring
    rw [hBc, hAc, show k + 2 - 1 = k + 1 by omega, mul_add, mul_one]; omega
  let E := Complex.orthonormalBasisOneI.repr; let P := B.map E.toEquiv.toEmbedding
  refine ⟨P, (card_map _).trans hcard, ?_⟩
  let J := Icc 1 ((k + 1) / 2)
  have hJ {j : ℕ} (hj : j ∈ J) : 0 < j ∧ 2 * j < k + 2 := by obtain ⟨h1, h2⟩ := mem_Icc.1 hj; omega
  have hnum : n / (2 * (m + 1)) ≤ (k + 1) / 2 := by
    rw [Nat.mul_comm 2 (m + 1), ← Nat.div_div_eq_div_mul]; apply Nat.div_le_div_right
    have hnlt : n < (k + 2) * (m + 1) := by rw [hdiv, Nat.mul_comm (k + 2) (m + 1), Nat.mul_add]; omega
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m + 1)).2 hnlt; omega
  have hinj : (J : Set ℕ).InjOn (chord (k + 2)) := fun _ hx _ hy h => chord_inj (by omega) (hJ hx).2 (hJ hy).2 h
  have hsub : J.image (chord (k + 2)) ⊆ Erdos756.richDistances P (n + m) := fun d hd => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hd; have hj' := hJ hj
    have hM : n + m ≤ distanceMultiplicity B (chord (k + 2) j) := by simpa only [hcard, Nat.add_assoc, her] using hBr j hj'.1 hj'.2
    have hT : distanceMultiplicity B (chord (k + 2) j) ≤ distanceMultiplicity P (chord (k + 2) j) :=
      Nat.div_le_div_right <| card_le_card_of_injOn (fun p : ℂ × ℂ => (E p.1, E p.2))
        (fun p hp => by
          obtain ⟨hp, hd⟩ := mem_filter.1 hp; obtain ⟨h1, h2, hne⟩ := mem_offDiag.1 hp
          exact mem_filter.2 ⟨mem_offDiag.2 ⟨mem_map_of_mem _ h1, mem_map_of_mem _ h2, E.injective.ne hne⟩, (E.isometry.dist_eq ..).trans hd⟩)
        (fun _ _ _ _ h => Prod.ext (E.injective (congrArg Prod.fst h)) (E.injective (congrArg Prod.snd h)))
    have hR := hM.trans hT
    have hmem : chord (k + 2) j ∈ distanceSet P := by
      unfold distanceMultiplicity at hR
      obtain ⟨p, hp⟩ := card_pos.1 (Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_div] at hR; omega)
      exact mem_image.2 ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
    exact mem_filter.2 ⟨hmem, hR⟩
  rw [← show J.card = (k + 1) / 2 by dsimp [J]; rw [Nat.card_Icc]; omega, ← card_image_of_injOn hinj] at hnum
  exact hnum.trans (card_le_card hsub)
