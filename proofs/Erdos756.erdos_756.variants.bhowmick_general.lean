import FormalConjectures.ErdosProblems.«756»
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite

/-!
Bhowmick's rich-distance bound, following the reflected and rotated pg
construction in Theorem 1.2 of [A problem of Erdős about rich distances](https://arxiv.org/abs/2407.01174).
-/

open Finset Real
open scoped Classical Real

noncomputable def uC (t : ℝ) : ℂ := circleMap 0 1 t

lemma ucN (t : ℝ) : ‖uC t‖ = 1 := by
  simp [uC]

lemma ucA (t u : ℝ) : uC (t + u) = uC t * uC u := by
  symm
  simpa [uC] using circleMap_zero_mul 1 1 t u

lemma ucSp (t : ℝ) :
    uC (t - 2 * π) = uC t := by
  simpa only [uC, sub_add_cancel] using (periodic_circleMap 0 1 (t - 2 * π)).symm

lemma ucR (t : ℝ) : (uC t).re = cos t := by
  simpa [uC] using circleMap_zero_re 1 t

lemma ucI (t : ℝ) : (uC t).im = sin t := by
  simpa [uC] using circleMap_zero_im 1 t

noncomputable def pV (k : ℕ) (i : Fin k) : ℂ :=
  uC ((2 * (i.val : ℝ) + 1) * (π / k))

lemma pvN (k : ℕ) (i : Fin k) : ‖pV k i‖ = 1 :=
  ucN _

lemma pvI (k : ℕ) : Function.Injective (pV k) := by
  intro i j heq
  have hk : 0 < (k : ℝ) := by exact_mod_cast (i.isLt.trans_le' (Nat.zero_le _))
  let t := π / (k : ℝ)
  have ht : 0 < t := div_pos pi_pos hk
  have hπ : (k : ℝ) * t = π := by dsimp [t]; field_simp
  have hi : (i.val : ℝ) < k := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < k := by exact_mod_cast j.isLt
  have habs : |(2 * (i.val : ℝ) + 1) * t - (2 * (j.val : ℝ) + 1) * t| < 2 * π := by
    rw [abs_lt]
    have h₁ := mul_lt_mul_of_pos_right hi ht
    have h₂ := mul_lt_mul_of_pos_right hj ht
    have h₃ : 0 ≤ (i.val : ℝ) * t := by positivity
    have h₄ : 0 ≤ (j.val : ℝ) * t := by positivity
    constructor <;> nlinarith only [h₁, h₂, h₃, h₄, hπ]
  have harg := eq_of_circleMap_eq (R := 1) (by norm_num) habs heq
  apply Fin.ext
  have hval : (i.val : ℝ) = j.val := by
    apply mul_right_cancel₀ ht.ne'
    nlinarith only [harg]
  exact_mod_cast hval

lemma pvS (k : ℕ) (i j : Fin k) :
    pV k (i + j) = uC (2 * (j.val : ℝ) * (π / k)) * pV k i := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  let t := π / (k : ℝ)
  have hπ : (k : ℝ) * t = π := by dsimp [t]; field_simp
  change uC ((2 * ((i + j).val : ℝ) + 1) * t) =
    uC (2 * (j.val : ℝ) * t) * uC ((2 * (i.val : ℝ) + 1) * t)
  rw [← ucA, Fin.val_add_eq_ite]
  split
  · rename_i h
    rw [Nat.cast_sub h, Nat.cast_add]
    rw [show (2 * ((i.val : ℝ) + (j.val : ℝ) - k) + 1) * t =
      2 * (j.val : ℝ) * t + (2 * (i.val : ℝ) + 1) * t - 2 * π by
        nlinarith only [hπ], ucSp]
  · rw [Nat.cast_add]
    congr 1
    ring

noncomputable def pg (k : ℕ) : Finset ℂ :=
  univ.image (pV k)

lemma cP (k : ℕ) : (pg k).card = k := by
  rw [pg, card_image_of_injective _ (pvI _)]
  simp

lemma nmp {k : ℕ} {z : ℂ} (h : z ∈ pg k) : ‖z‖ = 1 := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp h
  exact pvN _ _

noncomputable def cL (k j : ℕ) : ℝ :=
  ‖uC (2 * (j : ℝ) * (π / k)) - 1‖

lemma pce (k : ℕ) (i j : Fin k) :
    dist (pV k i) (pV k (i + j)) = cL k j.val := by
  rw [dist_comm, dist_eq_norm, cL, pvS, ← sub_one_mul, norm_mul,
    pvN, mul_one]

lemma sqCl (k j : ℕ) :
    cL k j ^ 2 = 2 - 2 * cos (2 * (j : ℝ) * (π / k)) := by
  let t := 2 * (j : ℝ) * (π / k)
  have hnorm : Complex.normSq (uC t) = 1 := by
    rw [Complex.normSq_eq_norm_sq, ucN, one_pow]
  change ‖uC t - 1‖ ^ 2 = 2 - 2 * cos t
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    ucR] at hnorm ⊢
  nlinarith only [hnorm]

lemma clI {k a b : ℕ} (hk : 0 < k) (ha : 2 * a < k) (hb : 2 * b < k)
    (heq : cL k a = cL k b) : a = b := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  let t := π / (k : ℝ)
  have ht : 0 < t := div_pos pi_pos hkR
  have hπ : (k : ℝ) * t = π := by dsimp [t]; field_simp
  have haR : 2 * (a : ℝ) < k := by exact_mod_cast ha
  have hbR : 2 * (b : ℝ) < k := by exact_mod_cast hb
  have hamem : 2 * (a : ℝ) * t ∈ Set.Icc 0 π :=
    ⟨by positivity, by rw [← hπ]; exact mul_le_mul_of_nonneg_right haR.le ht.le⟩
  have hbmem : 2 * (b : ℝ) * t ∈ Set.Icc 0 π :=
    ⟨by positivity, by rw [← hπ]; exact mul_le_mul_of_nonneg_right hbR.le ht.le⟩
  have hsq := congrArg (fun x : ℝ => x ^ 2) heq
  rw [sqCl, sqCl] at hsq
  have hcos : cos (2 * (a : ℝ) * t) = cos (2 * (b : ℝ) * t) := by
    change 2 - 2 * cos (2 * (a : ℝ) * t) = 2 - 2 * cos (2 * (b : ℝ) * t) at hsq
    linarith only [hsq]
  have harg := strictAntiOn_cos.injOn hamem hbmem hcos
  have hval : (a : ℝ) = b := by
    apply mul_right_cancel₀ ht.ne'
    linarith only [harg]
  exact_mod_cast hval

lemma ctco {k : ℕ} (hk : 0 < k)
    (v : Fin k → ℂ) (hv : Function.Injective v) (j : Fin k) (hj : 0 < j.val)
    (hj2 : 2 * j.val < k) (d : ℝ)
    (hd : ∀ i, dist (v i) (v (i + j)) = d) :
    k ≤ distanceMultiplicity (univ.image v) d := by
  let _ : NeZero k := ⟨hk.ne'⟩
  let S := (univ : Finset (Fin k)).image (fun i => (v i, v (i + j)))
  let T := (univ : Finset (Fin k)).image (fun i => (v (i + j), v i))
  let D := (univ.image v).offDiag.filter (fun p => dist p.1 p.2 = d)
  have hj0 : j ≠ 0 := by
    intro he
    have he' := congrArg Fin.val he
    simp only [Fin.val_zero] at he'
    omega
  have htwo : j + j ≠ 0 := by
    intro he
    have he' := congrArg Fin.val he
    simp only [Fin.val_add, Fin.val_zero, Nat.mod_eq_of_lt (show j.val + j.val < k by omega)] at he'
    omega
  have hne (i : Fin k) : v i ≠ v (i + j) := by
    intro he
    have he' : i + j = i + 0 := by simpa using (hv he).symm
    exact hj0 (add_left_cancel he')
  have hS : S.card = k := by
    dsimp only [S]
    rw [card_image_of_injective _ (fun _ _ h => hv (congrArg Prod.fst h))]
    simp
  have hT : T.card = k := by
    dsimp only [T]
    rw [card_image_of_injective _ (fun _ _ h => hv (congrArg Prod.snd h))]
    simp
  have hST : Disjoint S T := by
    refine disjoint_left.mpr fun p h₁ h₂ => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp h₁
    obtain ⟨b, _, heq⟩ := mem_image.mp h₂
    have hab : b + j = a := hv (congrArg Prod.fst heq)
    have hba : b = a + j := hv (congrArg Prod.snd heq)
    have he : b + (j + j) = b + 0 := by rw [← add_assoc, hab, ← hba, add_zero]
    exact htwo (add_left_cancel he)
  have hSD : S ⊆ D := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ (mem_univ _),
      mem_image_of_mem _ (mem_univ _), hne i⟩, hd i⟩
  have hTD : T ⊆ D := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ (mem_univ _),
      mem_image_of_mem _ (mem_univ _), (hne i).symm⟩, (dist_comm _ _).trans (hd i)⟩
  have hcard := card_le_card (union_subset hSD hTD)
  rw [card_union_of_disjoint hST, hS, hT] at hcard
  change k ≤ D.card / 2
  omega

noncomputable def eR (k : ℕ) : ℝ := cos (π / k)

lemma cpri (k : ℕ) (hk : 2 ≤ k) (hs : 0 < eR k) :
    ((pg k) ∩ (pg k).image (fun z => ((2 * eR k : ℝ) : ℂ) - z)).card = 2 := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨k - 1, by omega⟩
  let x := pV k i
  let y := pV k j
  let t := π / (k : ℝ)
  let S : ℂ := ((2 * eR k : ℝ) : ℂ)
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hπ : (k : ℝ) * t = π := by dsimp [t]; field_simp
  have hx : x = uC t := by simp [x, i, pV, t]
  have hy : y = uC (2 * π - t) := by
    change uC ((2 * ((k - 1 : ℕ) : ℝ) + 1) * t) = _
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    congr 1
    nlinarith only [hπ]
  have hxRe : x.re = eR k := by simp [hx, ucR, t, eR]
  have hyRe : y.re = eR k := by simp [hy, ucR, cos_two_pi_sub, t, eR]
  have hyIm : y.im = -x.im := by simp [hx, hy, ucI, sin_two_pi_sub]
  have hxy : x ≠ y := by
    intro h
    have he := congrArg Fin.val (pvI k h)
    dsimp [i, j] at he
    omega
  have hxP : x ∈ pg k := mem_image_of_mem _ (mem_univ i)
  have hyP : y ∈ pg k := mem_image_of_mem _ (mem_univ j)
  have hflip : S - x = y := by
    apply Complex.ext
    · simp only [S, Complex.sub_re, Complex.ofReal_re, hxRe, hyRe]
      ring
    · simp [S, hyIm]
  have hflip' : S - y = x := by rw [← hflip]; ring
  change ((pg k) ∩ (pg k).image (fun z => S - z)).card = 2
  have hset : (pg k) ∩ (pg k).image (fun z => S - z) = {x, y} := by
    ext z
    simp only [mem_inter, mem_image, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hz, w, hw, hwz⟩
      have hwEq : w = S - z := by rw [← hwz]; ring
      have hNz : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, nmp hz, one_pow]
      have hNw : Complex.normSq (S - z) = 1 := by
        rw [← hwEq, Complex.normSq_eq_norm_sq, nmp hw, one_pow]
      have hNx : Complex.normSq x = 1 := by rw [Complex.normSq_eq_norm_sq, nmp hxP, one_pow]
      simp only [Complex.normSq_apply] at hNz hNx
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, S, Complex.ofReal_re,
        Complex.ofReal_im, zero_sub] at hNw
      have hprod : eR k * (z.re - eR k) = 0 := by nlinarith only [hNz, hNw]
      have hzRe : z.re = eR k :=
        sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hs.ne')
      have hprod' : (z.im - x.im) * (z.im + x.im) = 0 := by
        rw [hxRe] at hNx
        rw [hzRe] at hNz
        nlinarith only [hNx, hNz]
      rcases mul_eq_zero.mp hprod' with h | h
      · exact Or.inl (Complex.ext (hzRe.trans hxRe.symm) (sub_eq_zero.mp h))
      · exact Or.inr (Complex.ext (hzRe.trans hyRe.symm) (by rw [hyIm]; linarith only [h]))
    · rintro (rfl | rfl)
      · exact ⟨hxP, y, hyP, hflip'⟩
      · exact ⟨hyP, x, hxP, hflip⟩
  rw [hset, card_insert_of_notMem (by simpa using hxy), card_singleton]

noncomputable def cPh (k : ℕ) : ℝ :=
  2 * ((k / 2 : ℕ) : ℝ) * (π / k) - π

lemma pal (k : ℕ) (hk : 0 < k) :
    |cPh k| ≤ π / k := by
  let t := π / (k : ℝ)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have ht : 0 < t := div_pos pi_pos hkR
  have hπ : (k : ℝ) * t = π := by dsimp [t]; field_simp
  have hlo : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show k ≤ 2 * (k / 2) + 1 by omega)
  have hhi : 2 * ((k / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show 2 * (k / 2) ≤ k by omega)
  change |2 * ((k / 2 : ℕ) : ℝ) * t - π| ≤ t
  rw [abs_le]
  constructor <;>
    nlinarith only [hπ, mul_le_mul_of_nonneg_right hlo ht.le, mul_le_mul_of_nonneg_right hhi ht.le]

lemma ucPi : uC π = -1 := by
  simp [uC, circleMap_zero, Complex.exp_pi_mul_I]

lemma prp (k : ℕ) (hk : 0 < k) :
    (pg k).image (fun z => uC (cPh k) * z) =
      (pg k).image Neg.neg := by
  let j : Fin k := ⟨k / 2, by omega⟩
  let a := 2 * ((k / 2 : ℕ) : ℝ) * (π / k)
  have hphase : uC (cPh k) = -(uC a) := by
    change uC (a - π) = _
    rw [show a - π = a + π - 2 * π by ring,
      ucSp, ucA, ucPi]
    ring
  have hshift : (pg k).image (fun z => uC a * z) = pg k := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      obtain ⟨i, _, rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨i + j, mem_univ _, pvS k i j⟩
    · have hne : uC a ≠ 0 := by
        intro h
        have hnorm := ucN a
        simp [h] at hnorm
      rw [card_image_of_injective _ (mul_right_injective₀ hne)]
  calc
    _ = (pg k).image (fun z => -(uC a * z)) := by simp [hphase]
    _ = ((pg k).image (fun z => uC a * z)).image Neg.neg := by rw [image_image]; rfl
    _ = _ := by rw [hshift]

lemma ucP (t : ℝ) (i : ℕ) :
    uC t ^ i = uC ((i : ℝ) * t) := by
  simpa [uC, one_pow] using circleMap_zero_pow i 1 t

lemma ucRg {t : ℝ} (ht : |t| ≤ π / 6) :
    3 / 4 < (uC t).re := by
  rw [ucR]
  have hcos : cos (π / 6) ≤ cos |t| :=
    cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ht
  rw [show cos |t| = cos t by
    by_cases h : 0 ≤ t
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), cos_neg]] at hcos
  have hstrict : 3 / 4 < cos (π / 6) := by
    rw [cos_pi_div_six]
    have h : (3 / 2 : ℝ) < sqrt 3 := (lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  exact hstrict.trans_le hcos

lemma lpsr {k m : ℕ} (hk : 8 * (m + 1) ≤ k) {i : ℕ} (hi : i ≤ m) :
    1 < (((2 * eR k : ℝ) : ℂ) * uC (cPh k) ^ i).re := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let t := π / (k : ℝ)
  have ht : 0 < t := div_pos pi_pos hkR
  have hπ : (k : ℝ) * t = π := by dsimp [t]; field_simp
  have hki : (i : ℝ) ≤ (k : ℝ) / 6 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
    exact_mod_cast (show i * 6 ≤ k by omega)
  have hkt : t ≤ π / 6 := by
    have hh : (1 : ℝ) ≤ (k : ℝ) / 6 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
      exact_mod_cast (show 1 * 6 ≤ k by omega)
    nlinarith only [mul_le_mul_of_nonneg_right hh ht.le, hπ]
  have hposS : 3 / 4 < eR k := by
    have h := ucRg (show |t| ≤ π / 6 by rwa [abs_of_pos ht])
    simpa only [ucR, eR, t] using h
  have hphase : |(i : ℝ) * cPh k| ≤ π / 6 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i : ℝ))]
    calc
      _ ≤ (i : ℝ) * t := mul_le_mul_of_nonneg_left
        (pal k (by omega)) (by positivity)
      _ ≤ (k : ℝ) / 6 * t := mul_le_mul_of_nonneg_right hki ht.le
      _ = _ := by nlinarith only [hπ]
  have hposRot : 3 / 4 < (uC (cPh k) ^ i).re := by
    rw [ucP]
    exact ucRg hphase
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    1 < 2 * (3 / 4 : ℝ) * (3 / 4 : ℝ) := by norm_num
    _ ≤ _ := by gcongr

lemma dmu {X : Type*} [MetricSpace X] [DecidableEq X]
    (A B : Finset X) (d : ℝ) (t : ℕ)
    (hi : (A ∩ B).card = 1 ∨ (A ∩ B).card = 2)
    (hA : A.card + t ≤ distanceMultiplicity A d)
    (hB : B.card ≤ distanceMultiplicity B d) :
    (A ∪ B).card + t + 1 ≤ distanceMultiplicity (A ∪ B) d := by
  classical
  let pairs (S : Finset X) := S.offDiag.filter fun p => dist p.1 p.2 = d
  have hsubset : pairs A ∪ pairs B ⊆ pairs (A ∪ B) := by
    apply union_subset
    · exact filter_subset_filter _ (offDiag_mono subset_union_left)
    · exact filter_subset_filter _ (offDiag_mono subset_union_right)
  have hinter : pairs A ∩ pairs B ⊆ (A ∩ B).offDiag := by
    intro p hp
    obtain ⟨ha, hb⟩ := mem_inter.mp hp
    obtain ⟨ha₁, ha₂, hne⟩ := mem_offDiag.mp (mem_filter.mp ha).1
    obtain ⟨hb₁, hb₂, _⟩ := mem_offDiag.mp (mem_filter.mp hb).1
    exact mem_offDiag.mpr
      ⟨mem_inter.mpr ⟨ha₁, hb₁⟩, mem_inter.mpr ⟨ha₂, hb₂⟩, hne⟩
  have hle := card_le_card hsubset
  have hleInter := card_le_card hinter
  rw [offDiag_card] at hleInter
  have hpoints := card_union_add_card_inter A B
  have hpairs := card_union_add_card_inter (pairs A) (pairs B)
  change A.card + t ≤ (pairs A).card / 2 at hA
  change B.card ≤ (pairs B).card / 2 at hB
  change (A ∪ B).card + t + 1 ≤ (pairs (A ∪ B)).card / 2
  rcases hi with hi | hi <;> rw [hi] at hleInter hpoints <;> omega

noncomputable def pM (c q z : ℂ) : ℂ := c + q * z

lemma pmI (c : ℂ) {q : ℂ} (hq : ‖q‖ = 1) :
    Function.Injective (pM c q) := by
  intro z w he
  have hne : q ≠ 0 := fun h => by simp [h] at hq
  exact mul_left_cancel₀ hne (add_left_cancel he)

lemma pmD (c : ℂ) {q : ℂ} (hq : ‖q‖ = 1) (x y : ℂ) :
    dist (pM c q x) (pM c q y) = dist x y := by
  simp only [dist_eq_norm]
  rw [show pM c q x - pM c q y = q * (x - y) by unfold pM; ring,
    norm_mul, hq, one_mul]

noncomputable def mP (k : ℕ) (c q : ℂ) : Finset ℂ :=
  (pg k).image (pM c q)

lemma cMp (k : ℕ) (c : ℂ) {q : ℂ} (hq : ‖q‖ = 1) :
    (mP k c q).card = k := by
  rw [mP, card_image_of_injective _ (pmI c hq), cP]

lemma nmmp {k : ℕ} {c q z : ℂ} (hq : ‖q‖ = 1)
    (hz : z ∈ mP k c q) : ‖z - c‖ = 1 := by
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
  rw [pM, add_sub_cancel_left, norm_mul, hq, one_mul, nmp hw]

lemma mpm {k j : ℕ} (hj : 0 < j) (hj' : 2 * j < k)
    (c : ℂ) {q : ℂ} (hq : ‖q‖ = 1) :
    k ≤ distanceMultiplicity (mP k c q) (cL k j) := by
  rw [mP, pg, image_image]
  let J : Fin k := ⟨j, by omega⟩
  refine ctco (by omega) _ ((pmI c hq).comp
    (pvI k)) J hj hj' _ ?_
  intro i
  change dist (pM c q (pV k i)) (pM c q (pV k (i + J))) = _
  rw [pmD c hq]
  exact pce k i J

noncomputable def cCt (k : ℕ) : ℕ → ℂ
  | 0 => 0
  | i + 1 => cCt k i + ((2 * eR k : ℝ) : ℂ) * uC (cPh k) ^ i

noncomputable def cPg (k i : ℕ) : Finset ℂ :=
  mP k (cCt k i) (uC (cPh k) ^ i)

lemma cur (k i : ℕ) : ‖uC (cPh k) ^ i‖ = 1 := by
  rw [norm_pow, ucN, one_pow]

lemma cco {k : ℕ} (hk : 2 ≤ k) (hs : 0 < eR k) (i : ℕ) :
    (cPg k i ∩ cPg k (i + 1)).card = 2 := by
  let c := cCt k i
  let l := uC (cPh k)
  let q := l ^ i
  let S : ℂ := ((2 * eR k : ℝ) : ℂ)
  have hnext : cPg k (i + 1) = ((pg k).image (fun z => S - z)).image (pM c q) := by
    calc
      _ = ((pg k).image (fun z => l * z)).image (fun z => pM c q (S + z)) := by
        unfold cPg mP
        rw [image_image]
        apply image_congr
        intro z _
        simp only [Function.comp_apply, pM, cCt, pow_succ]
        dsimp [c, q, l, S]
        ring
      _ = ((pg k).image Neg.neg).image (fun z => pM c q (S + z)) := by
        rw [prp k (by omega)]
      _ = _ := by
        rw [image_image, image_image]
        apply image_congr
        intro z _
        simp only [Function.comp_apply, sub_eq_add_neg]
  have hq : ‖q‖ = 1 := cur k i
  change ((pg k).image (pM c q) ∩ cPg k (i + 1)).card = 2
  rw [hnext, ← image_inter _ _ (pmI c hq),
    card_image_of_injective _ (pmI c hq)]
  exact cpri k hk hs

lemma ccg {k m : ℕ} (hk : 8 * (m + 1) ≤ k) {i : ℕ} (hi : i ≤ m) :
    (cCt k i).re + 1 < (cCt k (i + 1)).re := by
  simp only [cCt, Complex.add_re]
  linarith only [lpsr hk hi]

lemma cncd {k m a b : ℕ}
    (hk : 8 * (m + 1) ≤ k) (hab : a + 1 < b) (hb : b ≤ m) :
    Disjoint (cPg k a) (cPg k b) := by
  have hmon (j l : ℕ) (hjl : j ≤ l) (hl : l ≤ m) :
      (cCt k j).re ≤ (cCt k l).re := by
    induction l with
    | zero =>
      have he : j = 0 := by omega
      simp [he]
    | succ l ih =>
      by_cases he : j = l + 1
      · subst j
        exact le_rfl
      · have h₁ := ih (by omega) (by omega)
        have h₂ := ccg hk (show l ≤ m by omega)
        linarith only [h₁, h₂]
  have hbound : (cCt k a).re + 2 < (cCt k b).re := by
    have ha₀ := ccg hk (show a ≤ m by omega)
    have ha₁ := ccg hk (show a + 1 ≤ m by omega)
    have ha₂ := hmon (a + 2) b (by omega) hb
    linarith only [ha₀, ha₁, ha₂]
  refine disjoint_left.mpr fun z hza hzb => ?_
  have hclose (i : ℕ) (hzi : z ∈ cPg k i) :
      |z.re - (cCt k i).re| ≤ 1 := by
    have hh := Complex.abs_re_le_norm (z - cCt k i)
    rwa [nmmp (cur k i) hzi, Complex.sub_re] at hh
  have h₁ := (abs_le.mp (hclose a hza)).2
  have h₂ := (abs_le.mp (hclose b hzb)).1
  linarith only [hbound, h₁, h₂]

noncomputable def cU (k i : ℕ) : Finset ℂ :=
  (range (i + 1)).biUnion (cPg k)

lemma cuS (k i : ℕ) :
    cU k (i + 1) = cU k i ∪ cPg k (i + 1) := by
  rw [cU, range_add_one, biUnion_insert, union_comm]
  rfl

lemma cuO {k m i : ℕ} (hk : 8 * (m + 1) ≤ k) (hi : i + 1 ≤ m) :
    (cU k i ∩ cPg k (i + 1)).card = 2 := by
  have heq : cU k i ∩ cPg k (i + 1) =
      cPg k i ∩ cPg k (i + 1) := by
    ext z
    simp only [cU, mem_inter, mem_biUnion, mem_range]
    constructor
    · rintro ⟨⟨j, hj, hz⟩, hnext⟩
      by_cases hji : j = i
      · exact ⟨hji ▸ hz, hnext⟩
      · exact ((disjoint_left.mp (cncd hk (by omega) hi)) hz hnext).elim
    · rintro ⟨hz, hnext⟩
      exact ⟨⟨i, by omega, hz⟩, hnext⟩
  rw [heq]
  apply cco (by omega)
  have h := lpsr hk (Nat.zero_le m)
  simp only [pow_zero, mul_one, Complex.ofReal_re] at h
  linarith

lemma cucm {k m : ℕ} (hk : 8 * (m + 1) ≤ k) (i : ℕ)
    (hi : i ≤ m) :
    (cU k i).card = k + i * (k - 2) ∧
      ∀ j : ℕ, 0 < j → 2 * j < k →
        (cU k i).card + i ≤ distanceMultiplicity (cU k i) (cL k j) := by
  induction i with
  | zero =>
    have heq : cU k 0 = cPg k 0 := by simp [cU]
    have hcard : (cPg k 0).card = k :=
      cMp k _ (cur k 0)
    constructor
    · simp [heq, hcard]
    · intro j hj hj'
      rw [heq, hcard, add_zero]
      exact mpm hj hj' (cCt k 0) (cur k 0)
  | succ i ih =>
    obtain ⟨hcard, hrich⟩ := ih (by omega)
    have h := cuO hk hi
    have hnextCard : (cPg k (i + 1)).card = k :=
      cMp k _ (cur k (i + 1))
    have hsum := card_union_add_card_inter (cU k i) (cPg k (i + 1))
    rw [h, hcard, hnextCard, ← cuS] at hsum
    constructor
    · rw [Nat.succ_mul]
      omega
    · intro j hj hj'
      rw [cuS]
      have hstep := dmu _ _ (cL k j) i (Or.inr h)
        (hrich j hj hj') (by rw [hnextCard]; exact mpm hj hj' _ (cur k (i + 1)))
      simpa only [Nat.add_assoc] using hstep

lemma aav (k : ℕ) (hk : 0 < k) (A : Finset ℂ) (a : ℂ) (ha : a ∈ A) :
    ∃ B : Finset ℂ, B.card = k ∧ (A ∩ B).card = 1 ∧
      ∀ j : ℕ, 0 < j → 2 * j < k → k ≤ distanceMultiplicity B (cL k j) := by
  let i : Fin k := ⟨0, hk⟩
  let p := pV k i
  have hp : p ∈ pg k := mem_image_of_mem _ (mem_univ i)
  let forbidden := (A.product ((pg k).erase p)).image (fun xy => (xy.1 - a) / (xy.2 - p))
  have hInterval : (Set.Ioo (0 : ℝ) (2 * π)).Infinite := Set.Ioo_infinite (by positivity)
  have hInj : (Set.Ioo (0 : ℝ) (2 * π)).InjOn uC :=
    (injOn_circleMap_of_abs_sub_le' (c := 0) (R := 1) (by norm_num)
      (show 2 * π - 0 ≤ 2 * π by simp)).mono Set.Ioo_subset_Ico_self
  obtain ⟨q, hqImage, hqNot⟩ := (hInterval.image hInj).exists_notMem_finset forbidden
  obtain ⟨t, _, ht⟩ := hqImage
  have hqNorm : ‖q‖ = 1 := by rw [← ht]; exact ucN t
  let c := a - q * p
  let B := mP k c q
  have hinter : A ∩ B = {a} := by
    ext x
    simp only [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hx, hxB⟩
      obtain ⟨y, hy, hxy⟩ := mem_image.mp hxB
      by_cases h : y = p
      · rw [h, pM] at hxy
        rw [← hxy]
        dsimp [c]
        ring
      · have hturn : q = (x - a) / (y - p) := by
          apply (eq_div_iff (sub_ne_zero.mpr h)).mpr
          rw [← hxy, pM]
          dsimp [c]
          ring
        exact (hqNot (mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, mem_erase.mpr ⟨h, hy⟩⟩,
          hturn.symm⟩)).elim
    · rintro rfl
      refine ⟨ha, mem_image.mpr ⟨p, hp, ?_⟩⟩
      dsimp [pM, c]
      ring
  refine ⟨B, cMp k c hqNorm, by simp [hinter], ?_⟩
  intro j hj hj'
  exact mpm hj hj' c hqNorm

lemma asvp (k : ℕ) (hk : 0 < k) (A : Finset ℂ) (a : ℂ) (ha : a ∈ A)
    (t r : ℕ) (hA : ∀ j : ℕ, 0 < j → 2 * j < k →
      A.card + t ≤ distanceMultiplicity A (cL k j)) :
    ∃ B : Finset ℂ, a ∈ B ∧ B.card = A.card + r * (k - 1) ∧
      ∀ j : ℕ, 0 < j → 2 * j < k →
        B.card + t + r ≤ distanceMultiplicity B (cL k j) := by
  induction r with
  | zero => exact ⟨A, ha, by simp, fun j hj hj' => by simpa using hA j hj hj'⟩
  | succ r ih =>
    obtain ⟨B, haB, hBcard, hB⟩ := ih
    obtain ⟨P, hPk, hBP, hP⟩ := aav k hk B a haB
    refine ⟨B ∪ P, mem_union_left _ haB, ?_, ?_⟩
    · have hcard := card_union_add_card_inter B P
      rw [hBcard, hPk, hBP] at hcard
      rw [Nat.succ_mul]
      omega
    · intro j hj hj'
      have hstep := dmu B P (cL k j) (t + r) (Or.inl hBP)
        (by simpa only [Nat.add_assoc] using hB j hj hj') (by rw [hPk]; exact hP j hj hj')
      simpa only [Nat.add_assoc] using hstep

lemma ldmm {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (A : Finset X) (d : ℝ) (f : X ↪ Y) (hf : Isometry f) :
    distanceMultiplicity A d ≤ distanceMultiplicity (A.map f) d := by
  unfold distanceMultiplicity
  apply Nat.div_le_div_right
  apply card_le_card_of_injOn (fun p : X × X => (f p.1, f p.2))
  · intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    obtain ⟨h₁, h₂, hne⟩ := mem_offDiag.mp hp
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_map_of_mem _ h₁, mem_map_of_mem _ h₂,
      f.injective.ne hne⟩, (hf.dist_eq _ _).trans hd⟩
  · intro x _ y _ h
    exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))

lemma mdsp {X : Type*} [MetricSpace X] {A : Finset X} {d : ℝ}
    (h : 0 < distanceMultiplicity A d) : d ∈ distanceSet A := by
  unfold distanceMultiplicity at h
  obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero (by
    intro e
    rw [e, Nat.zero_div] at h
    omega))
  obtain ⟨hoff, hd⟩ := mem_filter.mp hp
  exact mem_image.mpr ⟨p, hoff, hd⟩

theorem OMA.solution : type_of% @Erdos756.erdos_756.variants.bhowmick_general := by
  intro m hm
  refine Filter.eventually_atTop.mpr ⟨(8 * (m + 1)) * (m + 1) + 2, ?_⟩
  intro n hN
  let k := (n - 2) / (m + 1)
  let r := (n - 2) % (m + 1)
  let e := m - r
  have hr : r < m + 1 := Nat.mod_lt _ (by omega)
  have her : e + r = m := by dsimp [e]; omega
  have hk : 8 * (m + 1) ≤ k := by
    rw [show k = (n - 2) / (m + 1) from rfl, Nat.le_div_iff_mul_le (by omega : 0 < m + 1)]
    omega
  have hdiv : n = (m + 1) * k + 2 + r := by
    have h := Nat.div_add_mod (n - 2) (m + 1)
    change (m + 1) * k + r = n - 2 at h
    omega
  let A := cU (k + 2) e
  have hEdge := cucm (m := m) (k := k + 2) (by omega) e (by omega)
  have hPosCard : 0 < A.card := by
    change 0 < (cU (k + 2) e).card
    rw [hEdge.1]
    omega
  obtain ⟨a, ha⟩ := card_pos.mp hPosCard
  obtain ⟨B, _, hBcard, hBrich⟩ :=
    asvp (k + 2) (by omega) A a ha e r hEdge.2
  have hcard : B.card = n := by
    have hAcard : A.card = k + 2 + e * k := by simpa using hEdge.1
    have hsum : e * k + r * k = m * k := by rw [← add_mul, her]
    have hmK : (m + 1) * k = m * k + k := by ring
    rw [hBcard, hAcard, show k + 2 - 1 = k + 1 by omega, mul_add, mul_one]
    omega
  let E := Complex.orthonormalBasisOneI.repr
  let P := B.map E.toEquiv.toEmbedding
  refine ⟨P, (card_map _).trans hcard, ?_⟩
  let J := Icc 1 ((k + 1) / 2)
  have hJ {j : ℕ} (hj : j ∈ J) : 0 < j ∧ 2 * j < k + 2 := by
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hj
    omega
  have hJcard : J.card = (k + 1) / 2 := by
    dsimp [J]
    rw [Nat.card_Icc]
    omega
  have hnum : n / (2 * (m + 1)) ≤ (k + 1) / 2 := by
    rw [Nat.mul_comm 2 (m + 1), ← Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_right
    have hnlt : n < (k + 2) * (m + 1) := by
      have ht : 2 + r < 2 * (m + 1) := by omega
      rw [hdiv, Nat.mul_comm (k + 2) (m + 1), Nat.mul_add]
      omega
    have hle := (Nat.div_lt_iff_lt_mul (by omega : 0 < m + 1)).mpr hnlt
    omega
  have hinj : (J : Set ℕ).InjOn (cL (k + 2)) := by
    intro x hx y hy heq
    exact clI (by omega) (hJ hx).2 (hJ hy).2 heq
  have hsubset : J.image (cL (k + 2)) ⊆ Erdos756.richDistances P (n + m) := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    have hj' := hJ hj
    have hMult : n + m ≤ distanceMultiplicity B (cL (k + 2) j) := by
      simpa only [hcard, Nat.add_assoc, her] using hBrich j hj'.1 hj'.2
    have hTransport := ldmm B (cL (k + 2) j)
      E.toEquiv.toEmbedding E.isometry
    have hRich : n + m ≤ distanceMultiplicity P (cL (k + 2) j) := hMult.trans hTransport
    exact mem_filter.mpr ⟨mdsp (by omega), hRich⟩
  rw [← hJcard] at hnum
  rw [← card_image_of_injOn hinj] at hnum
  exact hnum.trans (card_le_card hsubset)