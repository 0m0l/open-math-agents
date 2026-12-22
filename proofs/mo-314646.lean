import OMAStatements.S_mo_314646
import Mathlib

-- Problem: mo-314646
-- Upstream: https://mathoverflow.net/questions/314646
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_314646
open OMA.S_mo_314646 Finset

noncomputable def D (j : ℕ) := ((2 : ℝ) ^ j) ^ 2

lemma step (j : ℕ) : D (j+1) = 4 * D j := by unfold D; rw [pow_succ]; ring

lemma dm : StrictMono D := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [step]
  have : 0 < D j := by unfold D; positivity
  linarith

lemma part (d : ℕ) : ∃ (a : (Fin d → ℝ) → ℝ), ∃ b, IsLittlewoodPaleyPartition a b := by
  let f := fun (j : ℕ) (x : Fin d → ℝ) => if xiNormSq x < D j then (1:ℝ) else 0
  refine ⟨f 0, fun j x => f j x - f (j-1) x, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; unfold f; split <;> norm_num
  · intro j x
    have := dm.monotone (Nat.sub_le j 1)
    dsimp only [f]
    split_ifs <;> constructor <;> linarith
  · intro x h
    simp [f, D, show ¬ xiNormSq x < 1 by linarith]
  · intro j x _ h
    change xiNormSq x < D (j-1) ∨ D (j+1) < xiNormSq x at h
    have := dm.monotone (Nat.sub_le j 1)
    have := dm (Nat.lt_succ_self j)
    dsimp only [f]
    rcases h with h | h <;> split_ifs <;> linarith
  · intro x n h
    have e : f 0 x + ∑ j ∈ Icc 1 n, (f j x - f (j-1) x) = f n x := by
      clear h
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_Icc_succ_top (by omega), ← add_assoc, ih, Nat.add_sub_cancel]
        ring
    exact e.trans (if_pos h)

lemma nn {d : ℕ} (x : Fin d → ℝ) : 0 ≤ xiNormSq x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma weights {d : ℕ} {s : ℝ} (hs : 0 < s)
    {a : (Fin d → ℝ) → ℝ} {b : ℕ → (Fin d → ℝ) → ℝ}
    (hp : IsLittlewoodPaleyPartition a b) (x : Fin d → ℝ) (n : ℕ)
    (hx : xiNormSq x < D n) :
    let W := a x ^ 2 + ∑ j ∈ Icc 1 n, (2:ℝ) ^ (2 * (j:ℝ) * s) * b j x ^ 2
    let B := (1 + 4 * Real.pi ^ 2 * xiNormSq x) ^ s
    B ≤ 3 * (1 + 16 * Real.pi ^ 2) ^ s * W ∧ W ≤ 4 ^ s * B := by
  intro W B
  obtain ⟨ha,hb,h0,hj,he⟩ := hp
  let p := fun j : ℕ => if j = 0 then a x else b j x
  let T := insert 0 (Icc 1 n)
  let U := T.filter fun j => p j ≠ 0
  have ht : 0 ∉ Icc 1 n := by simp
  have one : ∑ j ∈ U, p j = 1 := by
    unfold U T
    rw [sum_filter_of_ne (fun _ _ h => h), sum_insert ht]
    convert he x n hx using 1
    congr 1
    exact sum_congr rfl fun j h => if_neg (by have := (mem_Icc.mp h).1; omega)
  have ew : ∑ j ∈ U, D j ^ s * p j ^ 2 = W := by
    unfold U T
    rw [sum_filter_of_ne (by intro j _ h h0'; simp [h0'] at h), sum_insert ht]
    unfold W
    congr 1
    · simp [D,p]
    apply sum_congr rfl
    intro j h
    have hn : j ≠ 0 := by have := (mem_Icc.mp h).1; omega
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm 2 (j:ℝ),
      Real.rpow_natCast_mul (by norm_num), Real.rpow_two]
    simp [p,hn,D]
  have bounds (j : ℕ) (h : j ∈ U) :
      D j ≤ 4 * (1 + 4 * Real.pi ^ 2 * xiNormSq x) ∧ xiNormSq x ≤ D (j+1) ∧
      (1 ≤ j → D (j-1) ≤ xiNormSq x) := by
    have hn := (mem_filter.mp h).2
    have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hmul := mul_le_mul_of_nonneg_right hpi (nn x)
    by_cases hz : j = 0
    · subst j
      simp [p] at hn
      have hh := le_of_not_gt (mt (h0 x) hn)
      rw [step, show D 0 = 1 by norm_num [D]]
      exact ⟨by nlinarith [nn x], by linarith, by omega⟩
    simp [p,hz] at hn
    have h1 : 1 ≤ j := by omega
    have hl : D (j-1) ≤ xiNormSq x := le_of_not_gt fun h' => hn (hj j x h1 (.inl h'))
    have hu : xiNormSq x ≤ D (j+1) := le_of_not_gt fun h' => hn (hj j x h1 (.inr h'))
    have e := step (j-1)
    rw [Nat.sub_add_cancel h1] at e
    exact ⟨by nlinarith [nn x], hu, fun _ => hl⟩
  have card : (U.card : ℝ) ≤ 3 := by
    have hu : U.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at one
      norm_num at one
    let m := U.min' hu
    have sub : U ⊆ Icc m (m+2) := by
      intro j h
      refine mem_Icc.mpr ⟨min'_le _ _ h, ?_⟩
      by_contra! h'
      have hl := (bounds j h).2.2 (by omega)
      have hh := (bounds m (min'_mem _ _)).2.1
      exact (dm (show m+1 < j-1 by omega)).not_ge (hl.trans hh)
    have hc := card_le_card sub
    rw [Nat.card_Icc] at hc
    exact_mod_cast (show U.card ≤ 3 by omega)
  have hn := nn x
  have bp : 0 ≤ B := by unfold B; positivity
  let C := (1 + 16 * Real.pi ^ 2) ^ s
  constructor
  · have hsum : ∑ j ∈ U, B * (6 * p j - 1) ≤ ∑ j ∈ U, 9 * C * (D j ^ s * p j ^ 2) := by
      apply sum_le_sum
      intro j h
      have h1 : 1 ≤ D j := by simpa [D] using dm.monotone (Nat.zero_le j)
      have hi := (bounds j h).2.1
      rw [step] at hi
      have hB : B ≤ C * D j ^ s := by
        unfold B C
        rw [← Real.mul_rpow (by positivity) (by linarith : 0 ≤ D j)]
        apply Real.rpow_le_rpow (by positivity) _ hs.le
        nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg Real.pi)]
      nlinarith only [mul_nonneg bp (sq_nonneg (3*p j-1)),
        mul_le_mul_of_nonneg_right hB (sq_nonneg (p j))]
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, one, sum_const, nsmul_eq_mul,
      ← mul_sum, ew] at hsum
    change B ≤ 3 * C * W
    nlinarith [mul_le_mul_of_nonneg_left card bp]
  · rw [← ew]
    calc
      _ ≤ ∑ j ∈ U, (4 ^ s * B) * p j := by
        apply sum_le_sum
        intro j h
        have hp : 0 ≤ p j ∧ p j ≤ 1 := by unfold p; split; exact ha x; exact hb j x
        apply mul_le_mul _ (show p j ^ 2 ≤ p j by nlinarith [hp.1,hp.2]) (sq_nonneg _) (by positivity)
        unfold B
        rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
        exact Real.rpow_le_rpow (by unfold D; positivity) (bounds j h).1 hs.le
      _ = _ := by rw [← mul_sum, one, mul_one]


lemma deriv_bound (s r : ℝ) (hr : 0 < r) :
    ∃ z, HasDerivAt (reductionMultiplier s) z r ∧
      |r * z| ≤ |s| * reductionMultiplier s r := by
  let a := 4 * Real.pi ^ 2
  have ha : 0 < a := by unfold a; positivity
  have h := (((hasDerivAt_id' r).pow 2).const_mul a).inv (by dsimp; positivity)
  have he := (h.const_add 1).rpow_const (p := s/2) (Or.inl (by change 1 + (a * r ^ 2)⁻¹ ≠ 0; positivity))
  refine ⟨_, he, ?_⟩
  let t := 1 + (a * r ^ 2)⁻¹
  have ht : 0 < t := by unfold t; positivity
  change |r * (-(a * (↑(2:ℕ) * r ^ (2-1:ℕ) * 1)) / (a * r ^ 2) ^ 2 *
    (s / 2) * t ^ (s / 2 - 1))| ≤ |s| * t ^ (s / 2)
  rw [Real.rpow_sub_one ht.ne']
  have eq : r * (-(a * (↑(2:ℕ) * r ^ (2-1:ℕ) * 1)) / (a * r ^ 2) ^ 2 *
      (s / 2) * (t ^ (s / 2) / t)) = -s * t ^ (s / 2) / (1 + a * r ^ 2) := by
    generalize t ^ (s / 2) = u
    unfold t
    norm_num
    field_simp
    ring
  rw [eq, abs_div, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos ht _),
    abs_of_pos (by positivity : 0 < 1 + a * r ^ 2)]
  exact div_le_self (by positivity) (by nlinarith [mul_nonneg ha.le (sq_nonneg r)])

lemma sqpow {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : (a ^ (s/2)) ^ 2 = a ^ s := by
  rw [← Real.rpow_mul_natCast ha]
  norm_num


lemma norms {L H G s : ℝ} (l : 0 ≤ L) (h : 0 ≤ H) (g : 0 ≤ G)
    (lo : L + H ≤ 4 ^ s * G) (hi : G ≤ 3 * (1 + 16 * Real.pi ^ 2) ^ s * (L + H)) :
    (Real.sqrt 2 * (2:ℝ) ^ s)⁻¹ * (Real.sqrt L + Real.sqrt H) ≤ Real.sqrt G ∧
    Real.sqrt G ≤ Real.sqrt 3 * (1 + 16 * Real.pi ^ 2) ^ (s/2) * (Real.sqrt L + Real.sqrt H) := by
  constructor
  · rw [inv_mul_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt g, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have e : ((2:ℝ) ^ s) ^ 2 = 4 ^ s := by
      rw [← Real.rpow_mul_natCast (by norm_num), mul_comm, Real.rpow_natCast_mul (by norm_num)]
      norm_num
    rw [e]
    nlinarith [Real.sq_sqrt l, Real.sq_sqrt h, sq_nonneg (Real.sqrt L - Real.sqrt H)]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt g, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      sqpow (by positivity)]
    apply hi.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [Real.sq_sqrt l, Real.sq_sqrt h, Real.sqrt_nonneg L, Real.sqrt_nonneg H]

lemma mb {s u : ℝ} (hs : 0 < s) (hu : Real.pi ^ 2 ≤ u) :
    1 ≤ (1 + u⁻¹) ^ (s/2) ∧ (1 + u⁻¹) ^ (s/2) ≤ (1 + (Real.pi ^ 2)⁻¹) ^ (s/2) := by
  have hp : 0 < Real.pi ^ 2 := by positivity
  have := hp.trans_le hu
  exact ⟨Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity),
    Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)⟩


end OMA.Aux_mo_314646

open OMA.Aux_mo_314646 OMA.S_mo_314646 Finset

theorem OMA.solution : type_of% @OMA.S_mo_314646.main := by
  refine ⟨part, ?_, ?_, ?_, ?_⟩
  · intro d s hs a b hp x n hx
    obtain ⟨h,k⟩ := weights hs hp x n hx
    exact ⟨(inv_mul_le_iff₀ (by positivity)).mpr k, h⟩
  · intro d s hs x
    have hn := nn x
    let u := 4 * Real.pi ^ 2 * xiNormSq x
    have hu : 0 ≤ u := by unfold u; positivity
    unfold besselSymbol homogSymbol
    have h1 : 1 ≤ (1+u) ^ (s/2) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have h2 : u ^ (s/2) ≤ (1+u) ^ (s/2) :=
      Real.rpow_le_rpow hu (by linarith) (by positivity)
    refine ⟨by linarith only [h1,h2], ?_, ?_⟩
    · change (1+u) ^ (s/2) ≤ (2:ℝ) ^ (s/2) * (1 + u ^ (s/2))
      calc
        _ ≤ (2 * max 1 u) ^ (s/2) := Real.rpow_le_rpow (by positivity)
          (by linarith [le_max_left (1:ℝ) u, le_max_right (1:ℝ) u]) (by positivity)
        _ ≤ _ := by
          rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases le_total 1 u with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, Real.one_rpow]
            exact le_add_of_nonneg_right (by positivity)
    · intro hx
      have hpi : Real.pi ^ 2 ≤ u := by
        unfold u
        nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg Real.pi)]
      have up : 0 < u := lt_of_lt_of_le (by positivity) hpi
      obtain ⟨hl,hh⟩ := mb hs hpi
      have eq : (1+u) ^ (s/2) = (1+u⁻¹) ^ (s/2) * u ^ (s/2) := by
        rw [← Real.mul_rpow (by positivity) hu, add_mul, inv_mul_cancel₀ up.ne', one_mul, add_comm u]
      unfold reductionMultiplier
      rw [Real.sq_sqrt hn, neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      refine ⟨eq, ?_, hl, hh, ?_, ?_⟩
      · change u ^ (s/2) = ((1+u⁻¹) ^ (s/2))⁻¹ * (1+u) ^ (s/2)
        rw [eq, inv_mul_cancel_left₀ (by positivity)]
      · exact inv_anti₀ (by positivity) hh
      · exact inv_le_one_of_one_le₀ hl
  · intro s r hs hr
    have rp : 0 < r := by linarith
    have hpi : Real.pi ^ 2 ≤ 4 * Real.pi ^ 2 * r ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (show 1/4 ≤ r^2 by nlinarith) (sq_nonneg Real.pi)]
    obtain ⟨hl,hh⟩ := mb hs hpi
    obtain ⟨z,hz,h⟩ := deriv_bound s r rp
    obtain ⟨y,hy,k⟩ := deriv_bound (-s) r rp
    rw [abs_of_pos hs] at h
    unfold reductionMultiplier at k
    rw [abs_neg, abs_of_pos hs, neg_div, Real.rpow_neg (by positivity)] at k
    exact ⟨⟨z,hz,h.trans (mul_le_mul_of_nonneg_left hh hs.le)⟩,
      ⟨y,hy,k.trans (mul_le_of_le_one_right hs.le (inv_le_one_of_one_le₀ hl))⟩⟩
  · intro d s hs a b hp S w F n hw hx
    unfold lpLowL2Norm lpHighL2Norm besselL2Norm
    apply norms
    · exact sum_nonneg fun x h => mul_nonneg (hw x h) (sq_nonneg _)
    · exact sum_nonneg fun j _ => mul_nonneg (by positivity)
        (sum_nonneg fun x h => mul_nonneg (hw x h) (sq_nonneg _))
    · exact sum_nonneg fun x h => mul_nonneg (hw x h) (sq_nonneg _)
    all_goals
      simp only [mul_sum]
      rw [sum_comm (s := Icc 1 n), ← sum_add_distrib]
      try rw [mul_sum]
      apply sum_le_sum
      intro x h
      obtain ⟨hi,lo⟩ := weights hs hp x n (hx x h)
      have hn := nn x
      have hw' := mul_nonneg (hw x h) (sq_nonneg (F x))
      unfold besselSymbol
      rw [mul_pow ((1 + 4 * Real.pi ^ 2 * xiNormSq x) ^ (s / 2)) (F x),
        sqpow (by positivity)]
      have e : w x * (a x * F x) ^ 2 +
          ∑ j ∈ Icc 1 n, (2:ℝ) ^ (2 * (j:ℝ) * s) * (w x * (b j x * F x) ^ 2) =
          (a x ^ 2 + ∑ j ∈ Icc 1 n, (2:ℝ) ^ (2 * (j:ℝ) * s) * b j x ^ 2) *
            (w x * F x ^ 2) := by
        rw [add_mul, sum_mul]
        congr 1
        · ring
        apply sum_congr rfl
        intros
        ring
      rw [e]
    · exact (mul_le_mul_of_nonneg_right lo hw').trans (le_of_eq (by ring))
    · convert mul_le_mul_of_nonneg_right hi hw' using 1 <;> ring

