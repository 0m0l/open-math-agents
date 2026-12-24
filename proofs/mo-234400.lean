import OMAStatements.S_mo_234400
import Mathlib
-- Credit: @pankajarm

open Filter
open scoped ENNReal

namespace D133W2
open OMA.S_mo_234400

section Gen
variable {G : Type*} [Group G]

lemma conv_assoc (a b c : G → ℝ≥0∞) :
    convolution a (convolution b c) = convolution (convolution a b) c := by
  funext y
  simp only [convolution]
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm (f := fun v x => a x * b (x⁻¹ * v) * c (v⁻¹ * y))]
  refine tsum_congr fun x => ?_
  conv_rhs => rw [← (Equiv.mulLeft x).tsum_eq]
  refine tsum_congr fun w => ?_
  simp [mul_assoc]

open Classical in
lemma idm_apply (y : G) : (identityMass y : ℝ≥0∞) = if y = 1 then 1 else 0 := by
  classical
  unfold identityMass; congr

lemma conv_id_right (a : G → ℝ≥0∞) : convolution a identityMass = a := by
  funext y
  simp only [convolution, idm_apply]
  rw [tsum_eq_single y]
  · simp
  · intro x hx
    have : x⁻¹ * y ≠ 1 := by
      intro h; apply hx; rw [inv_mul_eq_one] at h; exact h
    simp [this]

lemma conv_id_left (a : G → ℝ≥0∞) : convolution identityMass a = a := by
  funext y
  simp only [convolution, idm_apply]
  rw [tsum_eq_single 1]
  · simp
  · intro x hx; simp [hx]

lemma wm_succ' (μ : G → ℝ≥0∞) (n : ℕ) :
    walkMass μ (n + 1) = convolution (walkMass μ n) μ := by
  induction n with
  | zero =>
    show convolution μ identityMass = convolution identityMass μ
    rw [conv_id_right, conv_id_left]
  | succ n ih =>
    show convolution μ (walkMass μ (n + 1)) = convolution (convolution μ (walkMass μ n)) μ
    rw [ih, conv_assoc]


noncomputable def tp (H : Subgroup G) (μ : G → ℝ≥0∞) (n : ℕ) (x : G) : ℝ≥0∞ := by
  classical
  exact ∑' a : Fin (n + 1) → G,
    if (List.ofFn a).prod = x ∧
        (∀ j : ℕ, 0 < j → j < n + 1 → ((List.ofFn a).take j).prod ∉ H) then
      ∏ i : Fin (n + 1), μ (a i)
    else 0

lemma firstReturn_eq (H : Subgroup G) (μ : G → ℝ≥0∞) (y : H) :
    firstReturn H μ y = ∑' n, tp H μ n y := rfl

lemma tp_zero (H : Subgroup G) (μ : G → ℝ≥0∞) (x : G) : tp H μ 0 x = μ x := by
  classical
  unfold tp
  rw [← (Equiv.funUnique (Fin 1) G).symm.tsum_eq]
  rw [tsum_eq_single x]
  · simp
  · intro b hb
    simp [hb]

lemma cond_snoc (H : Subgroup G) (n : ℕ) (L : List G) (hL : L.length = n + 1) (c : G) :
    (∀ j : ℕ, 0 < j → j < n + 1 + 1 → ((L ++ [c]).take j).prod ∉ H) ↔
      ((∀ j : ℕ, 0 < j → j < n + 1 → (L.take j).prod ∉ H) ∧ L.prod ∉ H) := by
  constructor
  · intro h
    refine ⟨fun j hj hj' => ?_, ?_⟩
    · have := h j hj (by omega)
      rwa [List.take_append_of_le_length (by omega)] at this
    · have := h (n + 1) (by omega) (by omega)
      rwa [List.take_append_of_le_length (by omega), ← hL, List.take_length] at this
  · rintro ⟨h1, h2⟩ j hj hj'
    rw [List.take_append_of_le_length (by omega)]
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact h1 j hj h
    · have : j = L.length := by omega
      rw [this, List.take_length]; exact h2

open Classical in
lemma tp_succ (H : Subgroup G) (μ : G → ℝ≥0∞) (n : ℕ) (x : G) :
    tp H μ (n + 1) x = ∑' z, (if z ∈ H then 0 else tp H μ n z) * μ (z⁻¹ * x) := by
  classical
  unfold tp
  rw [← (Fin.snocEquiv (fun _ => G)).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  have key : ∀ b : Fin (n + 1) → G, ∀ c : G,
      List.ofFn ((Fin.snocEquiv (fun _ => G)) (c, b)) = List.ofFn b ++ [c] := by
    intro b c
    rw [List.ofFn_succ']
    simp [Fin.snocEquiv, List.concat_eq_append]
  have key2 : ∀ b : Fin (n + 1) → G, ∀ c : G,
      ∏ i : Fin (n + 1 + 1), μ ((Fin.snocEquiv (fun _ => G)) (c, b) i) =
        (∏ i : Fin (n + 1), μ (b i)) * μ c := by
    intro b c
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snocEquiv]
  simp_rw [key, key2]
  have hr : ∀ z : G, (if z ∈ H then 0 else
      ∑' (a : Fin (n + 1) → G),
            if (List.ofFn a).prod = z ∧ ∀ (j : ℕ), 0 < j → j < n + 1 → (List.take j (List.ofFn a)).prod ∉ H then
              ∏ i, μ (a i)
            else 0) * μ (z⁻¹ * x) = ∑' (a : Fin (n + 1) → G), (if z ∈ H then 0 else
            if (List.ofFn a).prod = z ∧ ∀ (j : ℕ), 0 < j → j < n + 1 → (List.take j (List.ofFn a)).prod ∉ H then
              ∏ i, μ (a i)
            else 0) * μ (z⁻¹ * x) := by
    intro z
    split_ifs
    · simp
    · rw [← ENNReal.tsum_mul_right]
  simp_rw [hr]
  conv_rhs => rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  have hlen : (List.ofFn b).length = n + 1 := by simp
  simp_rw [cond_snoc H n _ hlen]
  generalize List.ofFn b = L
  rw [tsum_eq_single (L.prod⁻¹ * x), tsum_eq_single L.prod]
  · by_cases h1 : L.prod ∈ H
    · simp [h1]
    · by_cases h2 : ∀ j : ℕ, 0 < j → j < n + 1 → (L.take j).prod ∉ H
      · simp [h1, h2]
      · simp [h1, h2]
  · intro z hz
    split_ifs with h h'
    · simp
    · exact absurd h'.1.symm hz
    · simp
  · intro c hc
    rw [if_neg]
    intro h'
    apply hc
    rw [← h'.1, List.prod_append]
    simp

open Classical in
lemma tsum_split_mem (H : Subgroup G) (f : G → ℝ≥0∞) :
    ∑' z, f z = (∑' h : H, f h) + ∑' z, (if z ∈ H then 0 else f z) := by
  rw [show (∑' h : H, f h) = ∑' z, (H : Set G).indicator f z from tsum_subtype (H : Set G) f,
    ← ENNReal.tsum_add]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ H <;> simp [Set.indicator_apply, hz]

lemma wm_shift (μ : G → ℝ≥0∞) (k : ℕ) (h x : G) :
    ∑' z, walkMass μ k (h⁻¹ * z) * μ (z⁻¹ * x) = walkMass μ (k + 1) (h⁻¹ * x) := by
  rw [wm_succ']
  simp only [convolution]
  rw [← (Equiv.mulLeft h).tsum_eq]
  refine tsum_congr fun w => ?_
  simp [mul_assoc]

lemma wm_one (μ : G → ℝ≥0∞) : walkMass μ 1 = μ := by
  rw [wm_succ']; exact conv_id_left μ

lemma first_entrance (H : Subgroup G) (μ : G → ℝ≥0∞) (n : ℕ) (x : G) :
    walkMass μ (n + 1) x = tp H μ n x +
      ∑ m ∈ Finset.range n, ∑' h : H, tp H μ m h * walkMass μ (n - m) ((h : G)⁻¹ * x) := by
  induction n generalizing x with
  | zero =>
    rw [wm_one, tp_zero]; simp
  | succ n ih =>
    rw [wm_succ']
    simp only [convolution]
    simp_rw [ih, add_mul]
    rw [ENNReal.tsum_add]
    have eA : ∑' z, tp H μ n z * μ (z⁻¹ * x) =
        (∑' h : H, tp H μ n h * walkMass μ (n + 1 - n) ((h : G)⁻¹ * x)) + tp H μ (n + 1) x := by
      rw [tsum_split_mem H, tp_succ]
      congr 1
      · refine tsum_congr fun h => ?_
        rw [show n + 1 - n = 1 by omega, wm_one]
      · refine tsum_congr fun z => ?_
        split_ifs <;> simp
    have eB : ∑' z, (∑ m ∈ Finset.range n, ∑' h : H,
          tp H μ m h * walkMass μ (n - m) ((h : G)⁻¹ * z)) * μ (z⁻¹ * x) =
        ∑ m ∈ Finset.range n, ∑' h : H,
          tp H μ m h * walkMass μ (n + 1 - m) ((h : G)⁻¹ * x) := by
      simp_rw [Finset.sum_mul]
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : n + 1 - m = n - m + 1 := by
        have := Finset.mem_range.mp hm; omega
      simp_rw [← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun h => ?_
      simp_rw [mul_assoc, ENNReal.tsum_mul_left, wm_shift, hm']
    rw [eA, eB, Finset.sum_range_succ]
    ring

lemma ennreal_cauchy (a b : ℕ → ℝ≥0∞) :
    (∑' m, a m) * (∑' n, b n) = ∑' n, ∑ m ∈ Finset.range (n + 1), a m * b (n - m) := by
  rw [← ENNReal.tsum_mul_right]
  have e1 : ∀ m, a m * ∑' n, b n = ∑' n, if m ≤ n then a m * b (n - m) else 0 := by
    intro m
    conv_rhs => rw [← Summable.sum_add_tsum_nat_add' (k := m) ENNReal.summable]
    rw [Finset.sum_eq_zero, zero_add, ← ENNReal.tsum_mul_left]
    · simp
    · intro i hi
      have := Finset.mem_range.mp hi
      rw [if_neg (by omega)]
  simp_rw [e1]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun n => ?_
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [if_pos (by have := Finset.mem_range.mp hm; omega)]
  · intro m hm
    rw [if_neg (by have := Finset.mem_range.not.mp hm; omega)]

noncomputable def W (H : Subgroup G) (μ : G → ℝ≥0∞) : ℕ → ℕ → G → ℝ≥0∞
  | 0, n, y => if n = 0 then identityMass y else 0
  | _ + 1, 0, _ => 0
  | k + 1, n + 1, y =>
    ∑ m ∈ Finset.range (n + 1), ∑' h : H, tp H μ m h * W H μ k (n - m) ((h : G)⁻¹ * y)

lemma sum_tp_idm (H : Subgroup G) (μ : G → ℝ≥0∞) (n : ℕ) (y : G) (hy : y ∈ H) :
    ∑' h : H, tp H μ n h * identityMass ((h : G)⁻¹ * y) = tp H μ n y := by
  rw [tsum_eq_single ⟨y, hy⟩]
  · simp [idm_apply]
  · intro h hh
    have : (h : G)⁻¹ * y ≠ 1 := by
      intro e; apply hh; rw [inv_mul_eq_one] at e; ext; exact e
    simp [idm_apply, this]

lemma wm_eq_W (H : Subgroup G) (μ : G → ℝ≥0∞) (n : ℕ) :
    ∀ y : G, y ∈ H → walkMass μ n y = ∑' k, W H μ k n y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy
  rw [tsum_eq_zero_add' ENNReal.summable]
  cases n with
  | zero =>
    simp [W]; rfl
  | succ n =>
    simp only [W, add_eq_zero, one_ne_zero, and_false, if_false, zero_add]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    have e : ∀ m ∈ Finset.range (n + 1), ∑' k, ∑' h : H,
        tp H μ m h * W H μ k (n - m) ((h : G)⁻¹ * y) =
        ∑' h : H, tp H μ m h * walkMass μ (n - m) ((h : G)⁻¹ * y) := by
      intro m hm
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun h => ?_
      rw [ENNReal.tsum_mul_left, ih (n - m) (by omega) _ (H.mul_mem (H.inv_mem h.2) hy)]
    rw [Finset.sum_congr rfl e, first_entrance H μ n y, Finset.sum_range_succ, Nat.sub_self]
    rw [show walkMass μ 0 = identityMass from rfl, sum_tp_idm H μ n y hy, add_comm]

lemma sumW (H : Subgroup G) (μ : G → ℝ≥0∞) (k : ℕ) (y : H) :
    ∑' n, W H μ k n y = walkMass (firstReturn H μ) k y := by
  induction k generalizing y with
  | zero =>
    rw [tsum_eq_single 0]
    · simp only [W, walkMass, idm_apply, if_true]
      by_cases hy : y = 1 <;> simp [hy]
    · intro n hn; simp [W, hn]
  | succ k ih =>
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [W, zero_add]
    have e : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), ∑' h : H,
        tp H μ m h * W H μ k (n - m) ((h : G)⁻¹ * y) =
        ∑' h : H, ∑ m ∈ Finset.range (n + 1), tp H μ m h * W H μ k (n - m) ((h : G)⁻¹ * y) :=
      fun n => (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
    simp_rw [e]
    rw [ENNReal.tsum_comm]
    show _ = ∑' h : H, firstReturn H μ h * walkMass (firstReturn H μ) k (h⁻¹ * y)
    refine tsum_congr fun h => ?_
    rw [firstReturn_eq, ← ih (h⁻¹ * y), ennreal_cauchy]
    simp

lemma scale (H : Subgroup G) (μ : G → ℝ≥0∞) (hR0 : returnMass H μ ≠ 0)
    (hRt : returnMass H μ ≠ ⊤) (k : ℕ) (y : H) :
    returnMass H μ ^ k * walkMass (conditionedStep H μ) k y = walkMass (firstReturn H μ) k y := by
  induction k generalizing y with
  | zero => simp [walkMass]
  | succ k ih =>
    show returnMass H μ ^ (k + 1) * (∑' h : H, conditionedStep H μ h *
        walkMass (conditionedStep H μ) k (h⁻¹ * y)) =
      ∑' h : H, firstReturn H μ h * walkMass (firstReturn H μ) k (h⁻¹ * y)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun h => ?_
    rw [← ih, conditionedStep, pow_succ, div_eq_mul_inv]
    calc returnMass H μ ^ k * returnMass H μ * (firstReturn H μ h * (returnMass H μ)⁻¹ *
          walkMass (conditionedStep H μ) k (h⁻¹ * y))
        = firstReturn H μ h * (returnMass H μ ^ k * walkMass (conditionedStep H μ) k (h⁻¹ * y)) *
          (returnMass H μ * (returnMass H μ)⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hR0 hRt, mul_one]

lemma tsum_translate (μ : G → ℝ≥0∞) (z : G) : ∑' x, μ (z⁻¹ * x) = ∑' x, μ x := by
  rw [← (Equiv.mulLeft z).tsum_eq]; simp

open Classical in
lemma mass_tp (H : Subgroup G) (μ : G → ℝ≥0∞) (hμ : ∑' y, μ y = 1) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), ∑' h : H, tp H μ m h +
      ∑' z, (if z ∈ H then 0 else tp H μ n z) = 1 := by
  have tot : ∀ n, ∑' x, tp H μ (n + 1) x = ∑' z, (if z ∈ H then 0 else tp H μ n z) := by
    intro n
    simp_rw [tp_succ]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, tsum_translate, hμ, mul_one]
  induction n with
  | zero =>
    rw [Finset.sum_range_one, ← tsum_split_mem]
    simp_rw [tp_zero]; exact hμ
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ← tsum_split_mem, tot, ih]

lemma R_le (H : Subgroup G) (μ : G → ℝ≥0∞) (hμ : ∑' y, μ y = 1) : returnMass H μ ≤ 1 := by
  unfold returnMass
  simp_rw [firstReturn_eq]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  calc ∑ m ∈ Finset.range n, ∑' h : H, tp H μ m h
      ≤ ∑ m ∈ Finset.range (n + 1), ∑' h : H, tp H μ m h :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_succ n))
    _ ≤ _ := le_self_add
    _ = 1 := mass_tp H μ hμ n

lemma R_pos (H : Subgroup G) (μ : G → ℝ≥0∞) (hμ : IsWalkLaw μ) : 0 < returnMass H μ := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, μ s ≠ 0 := by
    by_contra h
    push Not at h
    have := hμ.1
    simp [h] at this
  rw [pos_iff_ne_zero]
  by_cases hsH : s ∈ H
  · have : μ s ≤ returnMass H μ := calc
      μ s = tp H μ 0 s := (tp_zero H μ s).symm
      _ ≤ firstReturn H μ ⟨s, hsH⟩ := by
        rw [firstReturn_eq]; exact ENNReal.le_tsum (f := fun n => tp H μ n s) 0
      _ ≤ returnMass H μ := ENNReal.le_tsum (f := firstReturn H μ) ⟨s, hsH⟩
    intro h0; rw [h0] at this; exact hs (le_antisymm this bot_le)
  · have : μ s * μ s ≤ returnMass H μ := calc
      μ s * μ s = (if s ∈ H then 0 else tp H μ 0 s) * μ (s⁻¹ * ((1 : H) : G)) := by
        rw [if_neg hsH, tp_zero]; simp [hμ.2.2.1]
      _ ≤ tp H μ 1 ((1 : H) : G) := by
        rw [tp_succ]
        exact ENNReal.le_tsum (f := fun z => (if z ∈ H then 0 else tp H μ 0 z) *
          μ (z⁻¹ * ((1 : H) : G))) s
      _ ≤ firstReturn H μ 1 := by
        rw [firstReturn_eq]; exact ENNReal.le_tsum (f := fun n => tp H μ n ((1 : H) : G)) 1
      _ ≤ returnMass H μ := ENNReal.le_tsum (f := firstReturn H μ) 1
    intro h0; rw [h0] at this
    exact mul_ne_zero hs hs (le_antisymm this bot_le)

theorem part1 (H : Subgroup G) (μ : G → ℝ≥0∞) (hμ : IsWalkLaw μ) :
    0 < returnMass H μ ∧ returnMass H μ ≤ 1 ∧
      ∀ y : H,
        (∑' n : ℕ, walkMass μ n (y : G)) =
          ∑' n : ℕ, returnMass H μ ^ n * walkMass (conditionedStep H μ) n y := by
  have h0 := R_pos H μ hμ
  have h1 := R_le H μ hμ.1
  refine ⟨h0, h1, fun y => ?_⟩
  calc ∑' n, walkMass μ n (y : G) = ∑' n, ∑' k, W H μ k n y :=
        tsum_congr fun n => wm_eq_W H μ n y y.2
    _ = ∑' k, ∑' n, W H μ k n y := ENNReal.tsum_comm
    _ = ∑' k, walkMass (firstReturn H μ) k y := tsum_congr fun k => sumW H μ k y
    _ = _ := tsum_congr fun k =>
        (scale H μ h0.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top h1) k y).symm

lemma wm_mass (μ : G → ℝ≥0∞) (hμ : ∑' y, μ y = 1) (n : ℕ) : ∑' y, walkMass μ n y = 1 := by
  induction n with
  | zero =>
    show ∑' y, identityMass y = 1
    rw [tsum_eq_single 1]
    · simp [idm_apply]
    · intro y hy; simp [idm_apply, hy]
  | succ n ih =>
    show ∑' y, ∑' x, μ x * walkMass μ n (x⁻¹ * y) = 1
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, tsum_translate (walkMass μ n), ih, mul_one, hμ]

lemma wm_le_one (μ : G → ℝ≥0∞) (hμ : ∑' y, μ y = 1) (n : ℕ) (y : G) : walkMass μ n y ≤ 1 :=
  (ENNReal.le_tsum y).trans (wm_mass μ hμ n).le
end Gen

lemma norm_letter (x : Fin 2 × Bool) (w : FreeGroup (Fin 2)) :
    FreeGroup.norm (FreeGroup.mk [x] * w) =
      (match w.toWord with
        | [] => 1
        | hd :: tl => if x.1 = hd.1 ∧ x.2 = !hd.2 then tl.length else tl.length + 2) := by
  unfold FreeGroup.norm
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_mk, FreeGroup.reduce_singleton, List.singleton_append,
    FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  rcases w.toWord with _ | ⟨hd, tl⟩
  · rfl
  · simp only
    split_ifs <;> simp

noncomputable abbrev phi (w : FreeGroup (Fin 2)) : ℝ≥0∞ := 2⁻¹ ^ FreeGroup.norm w

lemma of_eq (i : Fin 2) : FreeGroup.of i = FreeGroup.mk [(i, true)] := rfl
lemma ofinv_eq (i : Fin 2) : (FreeGroup.of i)⁻¹ = FreeGroup.mk [(i, false)] := by
  rw [of_eq, FreeGroup.inv_mk]; rfl

lemma lyap (w : FreeGroup (Fin 2)) :
    phi w + phi (FreeGroup.of 0 * w) + phi ((FreeGroup.of 0)⁻¹ * w) + phi (FreeGroup.of 1 * w) +
      phi ((FreeGroup.of 1)⁻¹ * w) ≤ 9 * 2⁻¹ * phi w := by
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  simp only [phi]
  rw [ofinv_eq 0, ofinv_eq 1, of_eq 0, of_eq 1]
  simp only [norm_letter]
  unfold FreeGroup.norm
  rcases hw : w.toWord with _ | ⟨⟨i, b⟩, tl⟩
  · simp only [List.length_nil, pow_zero, pow_one]
    rw [show (1:ℝ≥0∞) + 2⁻¹ + 2⁻¹ + 2⁻¹ + 2⁻¹ = 1 + 2 * (2 * 2⁻¹) by ring, h2,
      show (9:ℝ≥0∞) * 2⁻¹ * 1 = 3 * (2 * 2⁻¹) + 3 * 2⁻¹ by ring, h2]
    norm_num
  · set u : ℝ≥0∞ := 2⁻¹ ^ (tl.length + 2)
    have e1 : (2⁻¹ : ℝ≥0∞) ^ (tl.length + 1) = 2 * u := by
      simp only [u, pow_succ]; rw [show ∀ a : ℝ≥0∞, 2 * (a * 2⁻¹ * 2⁻¹) = a * 2⁻¹ * (2 * 2⁻¹) by
        intro a; ring, h2, mul_one]
    have e0 : (2⁻¹ : ℝ≥0∞) ^ tl.length = 4 * u := by
      simp only [u, pow_succ]; rw [show ∀ a : ℝ≥0∞, 4 * (a * 2⁻¹ * 2⁻¹) = a * (2 * 2⁻¹) * (2 * 2⁻¹) by
        intro a; ring, h2, mul_one, mul_one]
    have e2 : (2⁻¹ : ℝ≥0∞) ^ (tl.length + 2) = u := rfl
    have e9 : (9 : ℝ≥0∞) * 2⁻¹ * (2 * u) = 9 * u := by
      rw [show (9 : ℝ≥0∞) * 2⁻¹ * (2 * u) = 9 * u * (2 * 2⁻¹) by ring, h2, mul_one]
    simp only [List.length_cons]
    fin_cases i <;> cases b <;> norm_num <;> rw [e0, e1, e2, e9] <;> exact le_of_eq (by ring)

open OMA.S_mo_234400

abbrev tt : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

abbrev lawSet : Finset ExampleGroup :=
  {(tt, 1), (tt, FreeGroup.of 0), (tt, (FreeGroup.of 0)⁻¹), (tt, FreeGroup.of 1),
    (tt, (FreeGroup.of 1)⁻¹)}

lemma law_eq (y : ExampleGroup) : exampleLaw y = if y ∈ lawSet then 1 / 5 else 0 := by
  classical
  unfold exampleLaw
  by_cases h : y ∈ lawSet
  · rw [if_pos h, if_pos]
    simp only [lawSet, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr ⟨0, Or.inl rfl⟩⟩
    · exact ⟨rfl, Or.inr ⟨0, Or.inr rfl⟩⟩
    · exact ⟨rfl, Or.inr ⟨1, Or.inl rfl⟩⟩
    · exact ⟨rfl, Or.inr ⟨1, Or.inr rfl⟩⟩
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩
    apply h
    obtain ⟨a, b⟩ := y
    simp only at h1 h2
    subst h1
    rcases h2 with rfl | ⟨i, rfl | rfl⟩
    · decide
    · fin_cases i <;> decide
    · fin_cases i <;> decide

lemma law_tsum (g : ExampleGroup → ℝ≥0∞) :
    ∑' x, exampleLaw x * g x = 1 / 5 * (g (tt, 1) + (g (tt, FreeGroup.of 0) +
      (g (tt, (FreeGroup.of 0)⁻¹) + (g (tt, FreeGroup.of 1) + g (tt, (FreeGroup.of 1)⁻¹))))) := by
  rw [tsum_eq_sum (s := lawSet)]
  · rw [Finset.sum_congr rfl (fun x hx => by rw [law_eq, if_pos hx]), ← Finset.mul_sum]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  · intro x hx; rw [law_eq, if_neg hx, zero_mul]

lemma lawSet_inv (y : ExampleGroup) (h : y ∈ lawSet) : y⁻¹ ∈ lawSet := by
  simp only [lawSet, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

lemma law_walk : IsWalkLaw exampleLaw := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := law_tsum (fun _ => 1)
    simp only [mul_one] at this
    rw [this, show (1 : ℝ≥0∞) + (1 + (1 + (1 + 1))) = 5 by norm_num, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · refine (lawSet.finite_toSet).subset fun x hx => ?_
    by_contra h
    exact hx (by rw [law_eq, if_neg (by simpa using h)])
  · intro y
    have : y⁻¹ ∈ lawSet ↔ y ∈ lawSet :=
      ⟨fun h => by simpa using lawSet_inv _ h, lawSet_inv y⟩
    rw [law_eq, law_eq]
    by_cases h : y ∈ lawSet
    · rw [if_pos h, if_pos (this.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (this.mp h'))]
  · set K := Subgroup.closure (Function.support exampleLaw)
    have mem : ∀ x ∈ lawSet, x ∈ K := fun x hx => Subgroup.subset_closure (by
      show exampleLaw x ≠ 0
      rw [law_eq, if_pos hx]; norm_num)
    have h1 : ∀ i, ((1 : Multiplicative (ZMod 2)), FreeGroup.of i) ∈ K := fun i => by
      have := K.mul_mem (K.inv_mem (mem (tt, 1) (by decide)))
        (mem (tt, FreeGroup.of i) (by fin_cases i <;> decide))
      convert this using 1
      rw [Prod.ext_iff]
      refine ⟨by simp, by simp⟩
    have hw : ∀ w : FreeGroup (Fin 2), ((1 : Multiplicative (ZMod 2)), w) ∈ K := by
      intro w
      induction w using FreeGroup.induction_on with
      | C1 => exact K.one_mem
      | of i => exact h1 i
      | inv_of i h =>
        have := K.inv_mem h
        simpa using this
      | mul x y hx hy =>
        have := K.mul_mem hx hy
        simpa using this
    have hz : ∀ z : Multiplicative (ZMod 2), (z, (1 : FreeGroup (Fin 2))) ∈ K := by
      intro z
      have : z = 1 ∨ z = tt := by revert z; decide
      rcases this with rfl | rfl
      · exact K.one_mem
      · exact mem _ (by decide)
    rw [eq_top_iff]
    rintro ⟨z, w⟩ -
    have := K.mul_mem (hz z) (hw w)
    simpa using this


noncomputable def Phi (n : ℕ) : ℝ≥0∞ := ∑' y : ExampleGroup, walkMass exampleLaw n y * phi y.2

lemma inner_bound (v : ExampleGroup) :
    ∑' x, exampleLaw x * phi (x * v).2 ≤ 1 / 5 * (9 * 2⁻¹) * phi v.2 := by
  rw [law_tsum (fun x => phi (x * v).2), mul_assoc]
  gcongr
  simp only [Prod.snd_mul, one_mul]
  have := lyap v.2
  simp only [add_assoc] at this
  exact this

lemma Phi_succ (n : ℕ) : Phi (n + 1) ≤ 1 / 5 * (9 * 2⁻¹) * Phi n := by
  unfold Phi
  show ∑' y, (∑' x, exampleLaw x * walkMass exampleLaw n (x⁻¹ * y)) * phi y.2 ≤ _
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  have e : ∀ x : ExampleGroup, ∑' y, exampleLaw x * walkMass exampleLaw n (x⁻¹ * y) * phi y.2 =
      ∑' v, walkMass exampleLaw n v * (exampleLaw x * phi (x * v).2) := by
    intro x
    rw [← (Equiv.mulLeft x).tsum_eq]
    refine tsum_congr fun v => ?_
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
    ring
  simp_rw [e]
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun v => ?_
  rw [ENNReal.tsum_mul_left]
  calc walkMass exampleLaw n v * ∑' x, exampleLaw x * phi (x * v).2
      ≤ walkMass exampleLaw n v * (1 / 5 * (9 * 2⁻¹) * phi v.2) := by
        gcongr; exact inner_bound v
    _ = _ := by ring

lemma Phi_le (n : ℕ) : Phi n ≤ (1 / 5 * (9 * 2⁻¹)) ^ n := by
  induction n with
  | zero =>
    unfold Phi
    show ∑' y : ExampleGroup, identityMass y * phi y.2 ≤ _
    rw [tsum_eq_single 1]
    · simp [idm_apply, phi, FreeGroup.norm_one]
    · intro y hy; simp [idm_apply, hy]
  | succ n ih =>
    calc Phi (n + 1) ≤ 1 / 5 * (9 * 2⁻¹) * Phi n := Phi_succ n
      _ ≤ 1 / 5 * (9 * 2⁻¹) * (1 / 5 * (9 * 2⁻¹)) ^ n := by gcongr
      _ = _ := by ring

lemma c_lt : (1 / 5 * (9 * 2⁻¹) : ℝ≥0∞) < 1 := by
  have h : (1 / 5 * (9 * 2⁻¹) : ℝ≥0∞) ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · norm_num
    · apply ENNReal.mul_ne_top <;> norm_num
  rw [← ENNReal.toReal_lt_toReal h ENNReal.one_ne_top]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_one,
    ENNReal.toReal_ofNat]
  norm_num

lemma transient : (∑' n : ℕ, walkMass exampleLaw n 1) ≠ ⊤ := by
  have hle : ∀ n, walkMass exampleLaw n 1 ≤ (1 / 5 * (9 * 2⁻¹)) ^ n := by
    intro n
    refine le_trans ?_ (Phi_le n)
    unfold Phi
    calc walkMass exampleLaw n 1 = walkMass exampleLaw n 1 * phi (1 : ExampleGroup).2 := by
          simp [phi, FreeGroup.norm_one]
      _ ≤ _ := ENNReal.le_tsum (f := fun y : ExampleGroup => walkMass exampleLaw n y * phi y.2) 1
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr c_lt).ne'


lemma tt_pow (n : ℕ) : tt ^ n = if n % 2 = 0 then 1 else tt := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [if_pos h, if_neg (by omega), one_mul]
    · rw [if_neg (by omega), if_pos (by omega)]; decide

lemma lawSet_fst (x : ExampleGroup) (hx : x ∈ lawSet) : x.1 = tt := by
  simp only [lawSet, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl

lemma wm_parity (n : ℕ) (y : ExampleGroup) (h : walkMass exampleLaw n y ≠ 0) : y.1 = tt ^ n := by
  induction n generalizing y with
  | zero =>
    change identityMass y ≠ 0 at h
    rw [idm_apply] at h
    by_cases hy : y = 1
    · rw [hy]; rfl
    · rw [if_neg hy] at h; exact absurd rfl h
  | succ n ih =>
    change ∑' x, exampleLaw x * walkMass exampleLaw n (x⁻¹ * y) ≠ 0 at h
    obtain ⟨x, hx⟩ : ∃ x, exampleLaw x * walkMass exampleLaw n (x⁻¹ * y) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (ENNReal.tsum_eq_zero.mpr hc)
    have h1 : exampleLaw x ≠ 0 := left_ne_zero_of_mul hx
    have h2 := ih _ (right_ne_zero_of_mul hx)
    have hxs : x ∈ lawSet := by
      by_contra hn; rw [law_eq, if_neg hn] at h1; exact h1 rfl
    have hx1 := lawSet_fst x hxs
    simp only [Prod.fst_mul, Prod.fst_inv, hx1] at h2
    rw [pow_succ', ← h2, mul_inv_cancel_left]

lemma wm_hold (n : ℕ) : (1 / 5 : ℝ≥0∞) ^ n ≤ walkMass exampleLaw n (tt ^ n, 1) := by
  induction n with
  | zero =>
    show (1 / 5 : ℝ≥0∞) ^ 0 ≤ identityMass _
    rw [idm_apply, if_pos (by rfl)]; simp
  | succ n ih =>
    show _ ≤ ∑' x, exampleLaw x * walkMass exampleLaw n (x⁻¹ * (tt ^ (n + 1), 1))
    refine le_trans ?_ (ENNReal.le_tsum ((tt, 1) : ExampleGroup))
    have e : ((tt, 1) : ExampleGroup)⁻¹ * (tt ^ (n + 1), 1) = (tt ^ n, 1) := by
      rw [Prod.ext_iff]
      refine ⟨?_, by simp⟩
      simp only [Prod.fst_mul, Prod.fst_inv]
      rw [pow_succ', inv_mul_cancel_left]
    rw [e, law_eq, if_pos (by decide), pow_succ']
    gcongr

lemma mem_ex (y : ExampleGroup) : y ∈ exampleSubgroup ↔ y.2 = 1 := by
  unfold exampleSubgroup; rw [MonoidHom.mem_ker]; rfl

noncomputable abbrev tau : exampleSubgroup := ⟨(tt, 1), (mem_ex _).mpr rfl⟩

lemma H_tsum (f : exampleSubgroup → ℝ≥0∞) : ∑' y, f y = f 1 + f tau := by
  have hne : (1 : exampleSubgroup) ≠ tau := by
    intro h
    have := congrArg (fun z : exampleSubgroup => (z : ExampleGroup).1) h
    simp at this
    exact absurd this (by decide)
  rw [tsum_eq_sum (s := {1, tau}), Finset.sum_pair hne]
  have key : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = tt := by decide
  intro y hy
  exfalso; apply hy
  obtain ⟨⟨a, b⟩, hab⟩ := y
  have hb : b = 1 := (mem_ex _).mp hab
  subst hb
  rcases key a with rfl | rfl
  · simp
  · simp

lemma ratio_part (n : ℕ) :
    0 < (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) ∧
      walkMass exampleLaw n 1 /
        (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) =
        (if n % 2 = 0 then 1 else 0) := by
  have hpos : (0 : ℝ≥0∞) < (1 / 5) ^ n := by
    exact ENNReal.pow_pos (by norm_num) n
  have hmem : ((tt ^ n, 1) : ExampleGroup) ∈ exampleSubgroup := (mem_ex _).mpr rfl
  refine ⟨?_, ?_⟩
  · calc (0 : ℝ≥0∞) < (1 / 5) ^ n := hpos
      _ ≤ walkMass exampleLaw n (tt ^ n, 1) := wm_hold n
      _ ≤ _ := ENNReal.le_tsum (f := fun y : exampleSubgroup => walkMass exampleLaw n (y : ExampleGroup))
          ⟨_, hmem⟩
  rw [H_tsum]
  simp only [OneMemClass.coe_one]
  have htt := tt_pow n
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_pos h] at htt ⊢
    have h0 : walkMass exampleLaw n ((tau : exampleSubgroup) : ExampleGroup) = 0 := by
      by_contra hc
      have := wm_parity n _ hc
      rw [htt] at this
      exact absurd this (by decide)
    rw [h0, add_zero]
    have h1 : walkMass exampleLaw n 1 ≠ 0 := by
      have := wm_hold n
      rw [htt] at this
      exact (lt_of_lt_of_le hpos this).ne'
    exact ENNReal.div_self h1 (ne_top_of_le_ne_top ENNReal.one_ne_top
      (wm_le_one _ law_walk.1 n 1))
  · rw [if_neg (by omega)] at htt ⊢
    have h0 : walkMass exampleLaw n 1 = 0 := by
      by_contra hc
      have := wm_parity n _ hc
      rw [htt] at this
      exact absurd this (by decide)
    rw [h0, ENNReal.zero_div]

lemma quot_infinite : Infinite (ExampleGroup ⧸ exampleSubgroup) := by
  have e := QuotientGroup.quotientKerEquivOfSurjective
    (MonoidHom.snd (Multiplicative (ZMod 2)) (FreeGroup (Fin 2))) Prod.snd_surjective
  have : Infinite (FreeGroup (Fin 2)) := by
    refine Infinite.of_injective (fun n : ℕ => FreeGroup.of (0 : Fin 2) ^ n) ?_
    intro a b hab
    have := congrArg FreeGroup.norm hab
    simpa [FreeGroup.norm_of_pow] using this
  exact Infinite.of_injective e.symm e.symm.injective


lemma fR_tau_ne : firstReturn exampleSubgroup exampleLaw tau ≠ 0 := by
  have : (1 / 5 : ℝ≥0∞) ≤ firstReturn exampleSubgroup exampleLaw tau := by
    rw [firstReturn_eq]
    refine le_trans ?_ (ENNReal.le_tsum 0)
    rw [tp_zero, law_eq, if_pos (by decide)]
  intro h; rw [h] at this; norm_num at this

lemma fR_one_ne : firstReturn exampleSubgroup exampleLaw 1 ≠ 0 := by
  have hs : ((tt, FreeGroup.of 0) : ExampleGroup) ∉ exampleSubgroup := by
    rw [mem_ex]; exact FreeGroup.of_ne_one 0
  have : (1 / 5 : ℝ≥0∞) * (1 / 5) ≤ firstReturn exampleSubgroup exampleLaw 1 := by
    rw [firstReturn_eq]
    refine le_trans ?_ (ENNReal.le_tsum 1)
    rw [tp_succ]
    refine le_trans ?_ (ENNReal.le_tsum ((tt, FreeGroup.of 0) : ExampleGroup))
    rw [if_neg hs, tp_zero]
    simp only [OneMemClass.coe_one, mul_one]
    rw [law_eq ((tt, FreeGroup.of 0) : ExampleGroup), law_eq ((tt, FreeGroup.of 0) : ExampleGroup)⁻¹,
      if_pos (by decide), if_pos (by decide)]
  intro h; rw [h] at this
  exact (mul_ne_zero (by norm_num) (by norm_num) : (1 / 5 : ℝ≥0∞) * (1 / 5) ≠ 0)
    (le_antisymm this bot_le)

lemma R_ne_top : returnMass exampleSubgroup exampleLaw ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (R_le _ _ law_walk.1)

lemma cond_sum : conditionedStep exampleSubgroup exampleLaw 1 +
    conditionedStep exampleSubgroup exampleLaw tau = 1 := by
  rw [← H_tsum]
  unfold conditionedStep
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel (R_pos _ _ law_walk).ne' R_ne_top

lemma cond_ne (y : exampleSubgroup) (h : firstReturn exampleSubgroup exampleLaw y ≠ 0) :
    conditionedStep exampleSubgroup exampleLaw y ≠ 0 :=
  (ENNReal.div_pos_iff.mpr ⟨h, R_ne_top⟩).ne'

lemma tau_inv : tau⁻¹ = tau := by
  apply Subtype.ext
  show ((tt, 1) : ExampleGroup)⁻¹ = (tt, 1)
  decide

lemma cwm_succ (n : ℕ) (y : exampleSubgroup) :
    walkMass (conditionedStep exampleSubgroup exampleLaw) (n + 1) y =
      conditionedStep exampleSubgroup exampleLaw 1 *
        walkMass (conditionedStep exampleSubgroup exampleLaw) n y +
      conditionedStep exampleSubgroup exampleLaw tau *
        walkMass (conditionedStep exampleSubgroup exampleLaw) n (tau * y) := by
  show ∑' x, _ = _
  rw [H_tsum, tau_inv, inv_one, one_mul]

lemma cond_limit : Tendsto (fun n : ℕ =>
    walkMass (conditionedStep exampleSubgroup exampleLaw) n 1) atTop (nhds (1 / 2 : ℝ≥0∞)) := by
  set q := conditionedStep exampleSubgroup exampleLaw
  have hab : q 1 + q tau = 1 := cond_sum
  have ha : q 1 ≠ 0 := cond_ne 1 fR_one_ne
  have hb : q tau ≠ 0 := cond_ne tau fR_tau_ne
  have ha' : q 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb' : q tau ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  have htt : tau * tau = 1 := by
    apply Subtype.ext
    show ((tt, 1) : ExampleGroup) * (tt, 1) = 1
    decide
  have hp : ∀ n, walkMass q (n + 1) 1 = q 1 * walkMass q n 1 + q tau * walkMass q n tau := by
    intro n; rw [cwm_succ, mul_one]
  have hr : ∀ n, walkMass q (n + 1) tau = q 1 * walkMass q n tau + q tau * walkMass q n 1 := by
    intro n; rw [cwm_succ, htt]
  have h0p : walkMass q 0 1 = 1 := by
    show identityMass _ = 1
    rw [idm_apply, if_pos rfl]
  have h0r : walkMass q 0 tau = 0 := by
    show identityMass _ = 0
    rw [idm_apply, if_neg]
    intro h
    have := congrArg (fun z : exampleSubgroup => (z : ExampleGroup).1) h
    simp at this
  have hsum : ∀ n, walkMass q n 1 + walkMass q n tau = 1 := by
    intro n
    induction n with
    | zero => rw [h0p, h0r, add_zero]
    | succ n ih =>
      rw [hp, hr]
      calc q 1 * walkMass q n 1 + q tau * walkMass q n tau +
            (q 1 * walkMass q n tau + q tau * walkMass q n 1)
          = (q 1 + q tau) * (walkMass q n 1 + walkMass q n tau) := by ring
        _ = 1 := by rw [hab, ih, one_mul]
  have hpt : ∀ n, walkMass q n 1 ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((hsum n) ▸ le_self_add)
  have hrt : ∀ n, walkMass q n tau ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((hsum n) ▸ le_add_self)
  set A := (q 1).toReal
  set B := (q tau).toReal
  have hAB : A + B = 1 := by
    rw [← ENNReal.toReal_add ha' hb', hab, ENNReal.toReal_one]
  have hA : 0 < A := ENNReal.toReal_pos ha ha'
  have hB : 0 < B := ENNReal.toReal_pos hb hb'
  have key : ∀ n, (walkMass q n 1).toReal = (1 + (A - B) ^ n) / 2 ∧
      (walkMass q n tau).toReal = (1 - (A - B) ^ n) / 2 := by
    intro n
    induction n with
    | zero => rw [h0p, h0r]; norm_num
    | succ n ih =>
      rw [hp, hr, ENNReal.toReal_add (ENNReal.mul_ne_top ha' (hpt n)) (ENNReal.mul_ne_top hb' (hrt n)),
        ENNReal.toReal_add (ENNReal.mul_ne_top ha' (hrt n)) (ENNReal.mul_ne_top hb' (hpt n)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ih.1, ih.2]
      constructor
      · rw [pow_succ]; linear_combination hAB / 2
      · rw [pow_succ]; linear_combination hAB / 2
  have hd : |A - B| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hfun : (fun n => walkMass q n 1) = fun n => ENNReal.ofReal ((1 + (A - B) ^ n) / 2) := by
    funext n
    rw [← (key n).1, ENNReal.ofReal_toReal (hpt n)]
  rw [hfun]
  have hlim : Tendsto (fun n : ℕ => (1 + (A - B) ^ n) / 2) atTop (nhds ((1 + 0) / 2)) :=
    (tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hd)).div_const 2
  have := ENNReal.tendsto_ofReal hlim
  rwa [add_zero, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at this

lemma cond_sum_top :
    (∑' n : ℕ, walkMass (conditionedStep exampleSubgroup exampleLaw) n 1) = ⊤ := by
  by_contra h
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h
  have := tendsto_nhds_unique cond_limit h0
  norm_num at this

end D133W2

theorem OMA.solution : type_of% @OMA.S_mo_234400.main := by
  refine ⟨?_, D133W2.law_walk, D133W2.quot_infinite, D133W2.transient, D133W2.cond_sum_top,
    D133W2.cond_limit, D133W2.ratio_part⟩
  intro G _ _ H μ hμ
  exact D133W2.part1 H μ hμ
