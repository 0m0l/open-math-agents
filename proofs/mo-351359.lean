import OMAStatements.S_mo_351359
import Mathlib

/-!
Proof of mo-351359 (presidential election game: with one candidate every position is a Nash
equilibrium; with two candidates the only Nash equilibrium is both at the centre, in every
dimension).

Route for two candidates at `p` and `q`.
* `D p q x` is the squared distance from the voter `x` to `q` minus the squared distance to `p`.
  It is an affine function of `x`, and `D p q (-x) = 2 * (|q|^2 - |p|^2) - D p q x`.
* The vote weight of the candidate at `p` is `phi (D p q x)`, where `phi` is `1`, `1/2`, `0` for a
  positive, zero, negative argument (`weight_eq`). So the share of that candidate is `T p q / 2^m`
  with `T p q` the integral of `phi (D p q x)` over the compass.
* The compass and Lebesgue measure are invariant under `x ↦ -x` (`integral_compass_neg`).
  If `|p| = |q|` this gives `T p q = T q p`. If `|p| < |q|` it gives
  `T q p = ∫ phi (D p q x - 2 * (|q|^2 - |p|^2))`, and since `phi` is monotone and jumps from `0`
  to `1` on the open set where `0 < D p q x < 2 * (|q|^2 - |p|^2)`, which contains the centre and
  so has positive volume, `T q p < T p q` (`T_lt_of_nsq_lt`).
* Hence the candidate strictly nearer to the centre wins for sure, and candidates at the same
  distance win with probability one half each (`payoff_of_lt`, `payoff_of_eq`).
* Equilibria (`nash_two`). If both are at the centre, a deviation gives payoff `0` or `1/2`, not
  more than `1/2`. Otherwise the candidate not nearer to the centre is not at the centre and has
  payoff at most `1/2`; moving to the centre gives `1` if the other is not at the centre, and
  `1/2` instead of `0` if the other is.

With one candidate the payoff is always `1` (`payoff_one`).
-/

namespace OMA.P_mo_351359

open MeasureTheory OMA.S_mo_351359

variable {m : ℕ}

/-- Squared norm of a position. -/
def nsq (p : Fin m → ℝ) : ℝ := ∑ k, p k ^ 2

/-- Positive exactly when the voter `x` is strictly nearer to `p` than to `q`. -/
def D (p q x : Fin m → ℝ) : ℝ := sqDist x q - sqDist x p

/-- Vote weight of a candidate facing one opponent, as a function of `D`. -/
noncomputable def phi (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then 0 else 1 / 2

/-- Volume of the part of the compass nearer to `p` than to `q`, ties counting one half. -/
noncomputable def T (p q : Fin m → ℝ) : ℝ := ∫ x in compass m, phi (D p q x)

theorem nsq_nonneg (p : Fin m → ℝ) : 0 ≤ nsq p := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem nsq_zero : nsq (0 : Fin m → ℝ) = 0 := by simp [nsq]

theorem nsq_eq_zero {p : Fin m → ℝ} : nsq p = 0 ↔ p = 0 := by
  constructor
  · intro h
    unfold nsq at h
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _] at h
    ext k
    have hk := h k (Finset.mem_univ k)
    simpa using hk
  · intro h
    rw [h]
    exact nsq_zero

theorem D_eq (p q x : Fin m → ℝ) : D p q x = nsq q - nsq p - 2 * ∑ k, x k * (q k - p k) := by
  have h : ∀ k, (x k - q k) ^ 2 - (x k - p k) ^ 2 =
      q k ^ 2 - p k ^ 2 - 2 * (x k * (q k - p k)) := fun k => by ring
  simp only [D, sqDist, nsq, Finset.mul_sum, ← Finset.sum_sub_distrib, h]

theorem D_neg (p q x : Fin m → ℝ) : D p q (-x) = 2 * (nsq q - nsq p) - D p q x := by
  rw [D_eq, D_eq]
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

theorem D_swap (p q x : Fin m → ℝ) : D q p x = - D p q x := by
  unfold D
  ring

theorem D_zero (p q : Fin m → ℝ) : D p q 0 = nsq q - nsq p := by
  rw [D_eq]
  simp

theorem continuous_D (p q : Fin m → ℝ) : Continuous (D p q) := by
  show Continuous fun x : Fin m → ℝ => ∑ k, (x k - q k) ^ 2 - ∑ k, (x k - p k) ^ 2
  fun_prop

theorem phi_mono {s t : ℝ} (h : s ≤ t) : phi s ≤ phi t := by
  unfold phi
  split_ifs <;> linarith

theorem phi_nonneg (t : ℝ) : 0 ≤ phi t := by
  unfold phi
  split_ifs <;> norm_num

theorem phi_le_one (t : ℝ) : phi t ≤ 1 := by
  unfold phi
  split_ifs <;> norm_num

theorem phi_of_pos {t : ℝ} (h : 0 < t) : phi t = 1 := by
  unfold phi
  rw [if_pos h]

theorem phi_of_neg {t : ℝ} (h : t < 0) : phi t = 0 := by
  unfold phi
  rw [if_neg (not_lt.mpr h.le), if_pos h]

theorem phi_zero : phi 0 = 1 / 2 := by
  unfold phi
  rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]

theorem measurable_phi : Measurable phi := by
  unfold phi
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

theorem zero_mem_compass : (0 : Fin m → ℝ) ∈ compass m := by
  simp [compass, Set.mem_Icc, Pi.le_def]

theorem neg_mem_compass (x : Fin m → ℝ) : -x ∈ compass m ↔ x ∈ compass m := by
  simp only [compass, Set.mem_Icc, Pi.le_def, Pi.neg_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨fun k => by linarith [h1 k, h2 k], fun k => by linarith [h1 k, h2 k]⟩

theorem measurableSet_compass : MeasurableSet (compass m) := measurableSet_Icc

theorem volume_compass_lt_top : volume (compass m) < ⊤ := isCompact_Icc.measure_lt_top

/-- The compass and Lebesgue measure are symmetric about the centre. -/
theorem integral_compass_neg (h : (Fin m → ℝ) → ℝ) :
    ∫ x in compass m, h (-x) = ∫ x in compass m, h x := by
  have A : MeasurableEmbedding fun x : Fin m → ℝ => -x :=
    (Homeomorph.neg (Fin m → ℝ)).isClosedEmbedding.measurableEmbedding
  have e := MeasurableEmbedding.setIntegral_map (μ := volume) A h (compass m)
  rw [Measure.map_neg_eq_self (volume : Measure (Fin m → ℝ))] at e
  rw [e]
  have hpre : (fun x : Fin m → ℝ => -x) ⁻¹' compass m = compass m := by
    ext x
    exact neg_mem_compass x
  rw [hpre]

theorem integrableOn_phi (g : (Fin m → ℝ) → ℝ) (hg : Measurable g) :
    IntegrableOn (fun x => phi (g x)) (compass m) := by
  refine Measure.integrableOn_of_bounded (M := 1) volume_compass_lt_top.ne
    (measurable_phi.comp hg).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (phi_nonneg _)]
    exact phi_le_one _

/-- Two positions at the same distance from the centre split the compass evenly. -/
theorem T_eq_of_nsq_eq {p q : Fin m → ℝ} (h : nsq p = nsq q) : T p q = T q p := by
  unfold T
  rw [← integral_compass_neg (fun x => phi (D p q x))]
  refine setIntegral_congr_fun measurableSet_compass fun x _ => ?_
  show phi (D p q (-x)) = phi (D q p x)
  rw [D_neg, D_swap p q x, h]
  congr 1
  ring

/-- The position nearer to the centre gets strictly more of the compass. -/
theorem T_lt_of_nsq_lt {p q : Fin m → ℝ} (h : nsq p < nsq q) : T q p < T p q := by
  have hΔ : 0 < nsq q - nsq p := sub_pos.mpr h
  have e : T q p = ∫ x in compass m, phi (D p q x - 2 * (nsq q - nsq p)) := by
    unfold T
    rw [← integral_compass_neg (fun x => phi (D q p x))]
    refine setIntegral_congr_fun measurableSet_compass fun x _ => ?_
    show phi (D q p (-x)) = phi (D p q x - 2 * (nsq q - nsq p))
    rw [D_swap p q (-x), D_neg]
    congr 1
    ring
  have hmD : Measurable (D p q) := (continuous_D p q).measurable
  have i1 : IntegrableOn (fun x => phi (D p q x)) (compass m) := integrableOn_phi _ hmD
  have i2 : IntegrableOn (fun x => phi (D p q x - 2 * (nsq q - nsq p))) (compass m) :=
    integrableOn_phi _ (hmD.sub_const _)
  have hUopen : IsOpen ((Set.univ.pi fun _ : Fin m => Set.Ioo (-1 : ℝ) 1) ∩
      (D p q) ⁻¹' Set.Ioo 0 (2 * (nsq q - nsq p))) :=
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).inter
      (isOpen_Ioo.preimage (continuous_D p q))
  have h0U : (0 : Fin m → ℝ) ∈ (Set.univ.pi fun _ : Fin m => Set.Ioo (-1 : ℝ) 1) ∩
      (D p q) ⁻¹' Set.Ioo 0 (2 * (nsq q - nsq p)) := by
    refine ⟨fun k _ => by simp, ?_⟩
    rw [Set.mem_preimage, D_zero]
    exact ⟨hΔ, by linarith⟩
  have hUsub : (Set.univ.pi fun _ : Fin m => Set.Ioo (-1 : ℝ) 1) ∩
      (D p q) ⁻¹' Set.Ioo 0 (2 * (nsq q - nsq p)) ⊆ compass m := fun x hx =>
    ⟨fun k => (hx.1 k (Set.mem_univ k)).1.le, fun k => (hx.1 k (Set.mem_univ k)).2.le⟩
  have hUpos := hUopen.measure_pos volume ⟨0, h0U⟩
  have hUfin := ((measure_mono hUsub).trans_lt volume_compass_lt_top).ne
  have hg0 : ∀ x, 0 ≤ phi (D p q x) - phi (D p q x - 2 * (nsq q - nsq p)) := fun x =>
    sub_nonneg.mpr (phi_mono (by linarith))
  have hg1 : ∀ x ∈ (Set.univ.pi fun _ : Fin m => Set.Ioo (-1 : ℝ) 1) ∩
      (D p q) ⁻¹' Set.Ioo 0 (2 * (nsq q - nsq p)),
      phi (D p q x) - phi (D p q x - 2 * (nsq q - nsq p)) = 1 := fun x hx => by
    have hx2 : 0 < D p q x ∧ D p q x < 2 * (nsq q - nsq p) := hx.2
    rw [phi_of_pos hx2.1, phi_of_neg (by linarith [hx2.2]), sub_zero]
  rw [e]
  unfold T
  rw [← sub_pos, ← integral_sub i1 i2]
  calc (0 : ℝ) < (volume ((Set.univ.pi fun _ : Fin m => Set.Ioo (-1 : ℝ) 1) ∩
          (D p q) ⁻¹' Set.Ioo 0 (2 * (nsq q - nsq p)))).toReal :=
        ENNReal.toReal_pos hUpos.ne' hUfin
    _ = ∫ _ in (Set.univ.pi fun _ : Fin m => Set.Ioo (-1 : ℝ) 1) ∩
          (D p q) ⁻¹' Set.Ioo 0 (2 * (nsq q - nsq p)), (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
        rfl
    _ = ∫ x in (Set.univ.pi fun _ : Fin m => Set.Ioo (-1 : ℝ) 1) ∩
          (D p q) ⁻¹' Set.Ioo 0 (2 * (nsq q - nsq p)),
          phi (D p q x) - phi (D p q x - 2 * (nsq q - nsq p)) :=
        setIntegral_congr_fun hUopen.measurableSet fun x hx => (hg1 x hx).symm
    _ ≤ ∫ x in compass m, phi (D p q x) - phi (D p q x - 2 * (nsq q - nsq p)) :=
        setIntegral_mono_set (i1.sub i2) (Filter.Eventually.of_forall hg0)
          (LE.le.eventuallyLE hUsub)

theorem mem_pref {n : ℕ} (a : Fin n → Fin m → ℝ) (x : Fin m → ℝ) (i : Fin n) :
    i ∈ pref a x ↔ ∀ j, sqDist x (a i) ≤ sqDist x (a j) := by
  simp [pref]

theorem mem_winners {n : ℕ} (a : Fin n → Fin m → ℝ) (i : Fin n) :
    i ∈ winners a ↔ ∀ j, share a j ≤ share a i := by
  simp [winners]

theorem fin2_eq_or : ∀ i j : Fin 2, i ≠ j → ∀ l : Fin 2, l = i ∨ l = j := by decide

/-- With two candidates, the vote weight of candidate `i` at the voter `x`. -/
theorem weight_eq (a : Fin 2 → Fin m → ℝ) {i j : Fin 2} (hij : i ≠ j) (x : Fin m → ℝ) :
    (if i ∈ pref a x then 1 / ((pref a x).card : ℝ) else 0) = phi (D (a i) (a j) x) := by
  rcases lt_trichotomy (sqDist x (a i)) (sqDist x (a j)) with h | h | h
  · have hp : pref a x = {i} := by
      ext l
      rw [mem_pref, Finset.mem_singleton]
      constructor
      · intro hl
        rcases fin2_eq_or i j hij l with h1 | h1
        · exact h1
        · rw [h1] at hl
          exact absurd (hl i) (not_le.mpr h)
      · intro hl l'
        rw [hl]
        rcases fin2_eq_or i j hij l' with h1 | h1 <;> rw [h1]
        exact h.le
    rw [hp, phi_of_pos (show 0 < D (a i) (a j) x from sub_pos.mpr h)]
    simp
  · have hp : pref a x = Finset.univ := by
      ext l
      rw [mem_pref]
      simp only [Finset.mem_univ, iff_true]
      intro l'
      rcases fin2_eq_or i j hij l with h1 | h1 <;>
        rcases fin2_eq_or i j hij l' with h2 | h2 <;> rw [h1, h2] <;>
        first | exact h.le | exact h.ge
    have hD : D (a i) (a j) x = 0 := sub_eq_zero.mpr h.symm
    rw [hp, hD, phi_zero]
    simp
  · have hn : i ∉ pref a x := by
      rw [mem_pref]
      intro hl
      exact absurd (hl j) (not_le.mpr h)
    rw [if_neg hn, phi_of_neg (show D (a i) (a j) x < 0 from sub_neg.mpr h)]

theorem share_eq (a : Fin 2 → Fin m → ℝ) {i j : Fin 2} (hij : i ≠ j) :
    share a i = T (a i) (a j) / 2 ^ m := by
  unfold share T
  simp only [weight_eq a hij]
  exact integral_div _ _

theorem share_lt (a : Fin 2 → Fin m → ℝ) {i j : Fin 2} (hij : i ≠ j)
    (h : nsq (a i) < nsq (a j)) : share a j < share a i := by
  rw [share_eq a hij, share_eq a hij.symm]
  exact div_lt_div_of_pos_right (T_lt_of_nsq_lt h) (by positivity)

theorem share_eq_of_nsq_eq (a : Fin 2 → Fin m → ℝ) {i j : Fin 2} (hij : i ≠ j)
    (h : nsq (a i) = nsq (a j)) : share a i = share a j := by
  rw [share_eq a hij, share_eq a hij.symm, T_eq_of_nsq_eq h]

/-- With two candidates, the one strictly nearer to the centre wins for sure. -/
theorem payoff_of_lt (a : Fin 2 → Fin m → ℝ) {i j : Fin 2} (hij : i ≠ j)
    (h : nsq (a i) < nsq (a j)) : payoff a i = 1 ∧ payoff a j = 0 := by
  have hs := share_lt a hij h
  have hw : winners a = {i} := by
    ext l
    rw [mem_winners, Finset.mem_singleton]
    constructor
    · intro hl
      rcases fin2_eq_or i j hij l with h1 | h1
      · exact h1
      · rw [h1] at hl
        exact absurd (hl i) (not_le.mpr hs)
    · intro hl l'
      rw [hl]
      rcases fin2_eq_or i j hij l' with h1 | h1 <;> rw [h1]
      exact hs.le
  unfold payoff
  rw [hw]
  constructor
  · simp
  · rw [if_neg (by simpa using hij.symm)]

/-- With two candidates at the same distance from the centre, each wins with probability one
half. -/
theorem payoff_of_eq (a : Fin 2 → Fin m → ℝ) {i j : Fin 2} (hij : i ≠ j)
    (h : nsq (a i) = nsq (a j)) : payoff a i = 1 / 2 ∧ payoff a j = 1 / 2 := by
  have hs := share_eq_of_nsq_eq a hij h
  have hw : winners a = Finset.univ := by
    ext l
    rw [mem_winners]
    simp only [Finset.mem_univ, iff_true]
    intro l'
    rcases fin2_eq_or i j hij l with h1 | h1 <;>
      rcases fin2_eq_or i j hij l' with h2 | h2 <;> rw [h1, h2] <;>
      first | exact hs.le | exact hs.ge
  unfold payoff
  rw [hw]
  simp

theorem nash_two (a : Fin 2 → Fin m → ℝ) : IsNash a ↔ a 0 = 0 ∧ a 1 = 0 := by
  constructor
  · intro hN
    have key : ∀ i j : Fin 2, i ≠ j → nsq (a j) ≤ nsq (a i) → a i = 0 := by
      intro i j hij hle
      by_contra hne
      have hpos : 0 < nsq (a i) :=
        lt_of_le_of_ne (nsq_nonneg _) (fun h => hne (nsq_eq_zero.mp h.symm))
      have hdev := hN.2 i 0 zero_mem_compass
      have hi' : Function.update a i 0 i = 0 := Function.update_self i 0 a
      have hj' : Function.update a i 0 j = a j := Function.update_of_ne hij.symm 0 a
      rcases eq_or_lt_of_le (nsq_nonneg (a j)) with h0 | h0
      · have hold := (payoff_of_lt a hij.symm (by rw [← h0]; exact hpos)).2
        have hnew := (payoff_of_eq (Function.update a i 0) hij
          (by rw [hi', hj', nsq_zero, ← h0])).1
        rw [hnew, hold] at hdev
        norm_num at hdev
      · have hnew := (payoff_of_lt (Function.update a i 0) hij
          (by rw [hi', hj', nsq_zero]; exact h0)).1
        have hold : payoff a i ≤ 1 / 2 := by
          rcases eq_or_lt_of_le hle with he | hl
          · exact (payoff_of_eq a hij he.symm).1.le
          · rw [(payoff_of_lt a hij.symm hl).2]
            norm_num
        rw [hnew] at hdev
        linarith
    rcases le_total (nsq (a 0)) (nsq (a 1)) with h | h
    · have h1 := key 1 0 (by decide) h
      have h0 : a 0 = 0 := by
        apply nsq_eq_zero.mp
        have hnn := nsq_nonneg (a 0)
        rw [h1, nsq_zero] at h
        linarith
      exact ⟨h0, h1⟩
    · have h0 := key 0 1 (by decide) h
      have h1 : a 1 = 0 := by
        apply nsq_eq_zero.mp
        have hnn := nsq_nonneg (a 1)
        rw [h0, nsq_zero] at h
        linarith
      exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    have hall : ∀ l : Fin 2, a l = 0 := by
      intro l
      fin_cases l
      exacts [h0, h1]
    refine ⟨fun k => by rw [hall k]; exact zero_mem_compass, fun k b _ => ?_⟩
    obtain ⟨j, hj⟩ := exists_ne k
    have hold := (payoff_of_eq a (Ne.symm hj) (by rw [hall k, hall j])).1
    have hk' : Function.update a k b k = b := Function.update_self k b a
    have hj' : Function.update a k b j = 0 := by
      rw [Function.update_of_ne hj, hall j]
    rw [hold]
    rcases eq_or_lt_of_le (nsq_nonneg b) with hb | hb
    · exact (payoff_of_eq (Function.update a k b) (Ne.symm hj)
        (by rw [hk', hj', ← hb, nsq_zero])).1.le
    · rw [(payoff_of_lt (Function.update a k b) hj (by rw [hk', hj', nsq_zero]; exact hb)).2]
      norm_num

theorem payoff_one (a : Fin 1 → Fin m → ℝ) (k : Fin 1) : payoff a k = 1 := by
  have hw : winners a = Finset.univ := by
    ext l
    rw [mem_winners]
    simp only [Finset.mem_univ, iff_true]
    intro l'
    rw [Subsingleton.elim l' l]
  unfold payoff
  rw [hw, if_pos (Finset.mem_univ k)]
  simp

theorem nash_one (a : Fin 1 → Fin m → ℝ) : IsNash a ↔ ∀ k, a k ∈ compass m :=
  ⟨fun h => h.1, fun h => ⟨h, fun k b _ => by rw [payoff_one, payoff_one]⟩⟩

end OMA.P_mo_351359

theorem OMA.solution : type_of% @OMA.S_mo_351359.main :=
  ⟨fun _ a => OMA.P_mo_351359.nash_one a, fun _ a => OMA.P_mo_351359.nash_two a⟩
