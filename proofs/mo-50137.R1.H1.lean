import OMAReductions.R_mo_50137_R1

/-!
# Proof of `H1` for `mo-50137.R1`: Complete Graphs `⊤` on `Fin n` (`2 ≤ n`)

Credit: @bigdegenenergy

We prove `OMA.R_mo_50137_R1.H1` with uniform constant `K = 11`:
1. On the complete graph `⊤ : SimpleGraph (Fin n)` (`2 ≤ n`), every vertex has degree `n - 1`
   and stationary probability `π_v = 1 / n`.
2. Tracking the number of distinct visited vertices gives a 1-step linear recurrence whose
   time-sums evaluate to `coverTimeFrom ⊤ v₀ = (n - 1) * H_{n-1}` for every `v₀`, hence
   `coverTime ⊤ = (n - 1) * H_{n-1}`.
3. For any vertex `v`, the 2-state exponential-moment Lyapunov functional `A t + c * B t`
   with `α = 1/4` and `c = 1 - 1 / (2(n - 1))` decays as `c^t`, yielding
   `P_t(visitCount w v < π_v C) ≤ 2 * exp(2 * H_{n-1}) * c^t`.
4. Union-bounding over `v : Fin n` using `n ≤ exp(H_{n-1})` and splitting the tail sum at
   `T = ⌈6 * C⌉₊` yields `expectedProportionalVisitTime ⊤ v₀ C ≤ 11 * C`.
-/

namespace OMA.P_mo_50137_R1_H1

open OMA.S_mo_50137

/-- The `m`-th harmonic number `H_m = ∑_{j=0}^{m-1} 1 / (j + 1)`. -/
noncomputable def harmonic (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ)⁻¹

private lemma harmonic_nonneg (m : ℕ) : 0 ≤ harmonic m := by
  unfold harmonic
  exact Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)

private lemma one_le_harmonic {m : ℕ} (hm : 1 ≤ m) : (1 : ℝ) ≤ harmonic m := by
  unfold harmonic
  have hmem : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun j : ℕ => ((j + 1 : ℕ) : ℝ)⁻¹)
    (fun j _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hmem
  simpa using hle

private lemma log_succ_le_harmonic (m : ℕ) : Real.log ((m + 1 : ℕ) : ℝ) ≤ harmonic m := by
  induction m with
  | zero =>
    simp [harmonic]
  | succ m ih =>
    unfold harmonic at ih ⊢
    rw [Finset.sum_range_succ]
    have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hdiv_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hpos2 hpos1
    have hlog_step : Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
        ((m + 1 : ℕ) : ℝ)⁻¹ := by
      have h1 := Real.log_le_sub_one_of_pos hdiv_pos
      have h2 : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        field_simp [hpos1.ne']
        ring
      linarith
    have hlog_diff : Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
        Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_div hpos2.ne' hpos1.ne'
    have hstep : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
        ((m + 1 : ℕ) : ℝ)⁻¹ := by
      linarith
    have hnat : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hnat]
    linarith

private lemma nat_le_exp_harmonic {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ≤ Real.exp (harmonic (n - 1)) := by
  have hlog : Real.log (n : ℝ) ≤ harmonic (n - 1) := by
    have h := log_succ_le_harmonic (n - 1)
    have hsub : n - 1 + 1 = n := by omega
    rwa [hsub] at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
    _ ≤ Real.exp (harmonic (n - 1)) := Real.exp_le_exp.mpr hlog

/-- Degree of every vertex in the complete graph `⊤` on `Fin n` is `n - 1`. -/
private lemma degree_top_fin {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj] (v : Fin n) :
    (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
    ext u
    simp [SimpleGraph.mem_neighborFinset, ne_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- Stationary distribution on `⊤ : SimpleGraph (Fin n)` (`2 ≤ n`) is uniform `1 / n`. -/
private lemma stationaryDist_top {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (hn : 2 ≤ n) (v : Fin n) :
    stationaryDist (⊤ : SimpleGraph (Fin n)) v = (n : ℝ)⁻¹ := by
  unfold stationaryDist
  simp only [degree_top_fin]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - 1 := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hd, hn0]

/-- Value of `walkProb` on `⊤ : SimpleGraph (Fin n)` for a valid walk. -/
private lemma walkProb_top_of_valid {n t : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    {v₀ : Fin n} {w : Fin (t + 1) → Fin n} (hw : IsValidWalk (⊤ : SimpleGraph (Fin n)) v₀ w) :
    walkProb (⊤ : SimpleGraph (Fin n)) v₀ w = (((n - 1 : ℕ) : ℝ)⁻¹) ^ t := by
  unfold walkProb
  rw [if_pos hw]
  simp [degree_top_fin]

/-- Value of `walkProb` on `⊤ : SimpleGraph (Fin n)` for an invalid walk. -/
private lemma walkProb_top_of_not_valid {n t : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    {v₀ : Fin n} {w : Fin (t + 1) → Fin n} (hw : ¬ IsValidWalk (⊤ : SimpleGraph (Fin n)) v₀ w) :
    walkProb (⊤ : SimpleGraph (Fin n)) v₀ w = 0 := by
  unfold walkProb
  rw [if_neg hw]

private lemma walkProb_top_nonneg {n t : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (v₀ : Fin n) (w : Fin (t + 1) → Fin n) :
    0 ≤ walkProb (⊤ : SimpleGraph (Fin n)) v₀ w := by
  by_cases hw : IsValidWalk (⊤ : SimpleGraph (Fin n)) v₀ w
  · rw [walkProb_top_of_valid hw]
    positivity
  · rw [walkProb_top_of_not_valid hw]

/-- Equivalence splitting a walk of length `t + 1` into its length-`t` prefix and final vertex. -/
private def walkStepEquiv (n t : ℕ) :
    (Fin (t + 1) → Fin n) × Fin n ≃ (Fin (t + 2) → Fin n) where
  toFun p := Fin.snoc p.1 p.2
  invFun w := (Fin.init w, w (Fin.last (t + 1)))
  left_inv p := by
    ext i
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  right_inv w := Fin.snoc_init_self w

private lemma isValidWalk_top_snoc {n t : ℕ} (v₀ : Fin n) (w : Fin (t + 1) → Fin n) (x : Fin n) :
    IsValidWalk (⊤ : SimpleGraph (Fin n)) v₀ (Fin.snoc w x) ↔
      IsValidWalk (⊤ : SimpleGraph (Fin n)) v₀ w ∧ w (Fin.last t) ≠ x := by
  unfold IsValidWalk
  simp only [SimpleGraph.top_adj]
  have h0 : (Fin.snoc w x : Fin (t + 2) → Fin n) 0 = w 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hw0, hadj⟩
    refine ⟨⟨by rwa [h0] at hw0, fun i => ?_⟩, ?_⟩
    · have hi := hadj i.castSucc
      rwa [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc] at hi
    · have hlast := hadj (Fin.last t)
      rwa [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] at hlast
  · rintro ⟨⟨hw0, hadj⟩, hne⟩
    refine ⟨by rwa [h0], fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact hne
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hadj j

private lemma walkProb_top_snoc {n t : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (v₀ : Fin n) (w : Fin (t + 1) → Fin n) (x : Fin n) :
    walkProb (⊤ : SimpleGraph (Fin n)) v₀ (Fin.snoc w x) =
      if w (Fin.last t) ≠ x then
        walkProb (⊤ : SimpleGraph (Fin n)) v₀ w * ((n - 1 : ℕ) : ℝ)⁻¹
      else 0 := by
  by_cases hw : IsValidWalk (⊤ : SimpleGraph (Fin n)) v₀ w
  · by_cases hx : w (Fin.last t) ≠ x
    · have hsnoc : IsValidWalk (⊤ : SimpleGraph (Fin n)) v₀ (Fin.snoc w x) :=
        (isValidWalk_top_snoc v₀ w x).mpr ⟨hw, hx⟩
      rw [walkProb_top_of_valid hsnoc, if_pos hx, walkProb_top_of_valid hw, pow_succ]
    · have hsnoc : ¬ IsValidWalk (⊤ : SimpleGraph (Fin n)) v₀ (Fin.snoc w x) := by
        rw [isValidWalk_top_snoc]
        exact fun h => hx h.2
      rw [walkProb_top_of_not_valid hsnoc, if_neg hx]
  · have hsnoc : ¬ IsValidWalk (⊤ : SimpleGraph (Fin n)) v₀ (Fin.snoc w x) := by
      rw [isValidWalk_top_snoc]
      exact fun h => hw h.1
    rw [walkProb_top_of_not_valid hsnoc, walkProb_top_of_not_valid hw]
    simp

private lemma image_snoc {n t : ℕ} (w : Fin (t + 1) → Fin n) (x : Fin n) :
    Finset.image (Fin.snoc w x) Finset.univ = insert x (Finset.image w Finset.univ) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · left
      simp [Fin.snoc_last]
    · right
      exact ⟨j, by simp [Fin.snoc_castSucc]⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last (t + 1), by simp [Fin.snoc_last]⟩
    · exact ⟨j.castSucc, by simp [Fin.snoc_castSucc]⟩

private lemma visitCount_snoc {n t : ℕ} (w : Fin (t + 1) → Fin n) (x v : Fin n) :
    visitCount (Fin.snoc w x) v = visitCount w v + if x = v then 1 else 0 := by
  unfold visitCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma walkProb_top_zero {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (v₀ : Fin n) (w : Fin 1 → Fin n) :
    walkProb (⊤ : SimpleGraph (Fin n)) v₀ w = if w = fun _ => v₀ then 1 else 0 := by
  have huniq : IsValidWalk (⊤ : SimpleGraph (Fin n)) v₀ w ↔ w = fun _ => v₀ := by
    constructor
    · intro hw
      funext i
      rw [Fin.eq_zero i]
      exact hw.1
    · rintro rfl
      exact ⟨rfl, fun i => Fin.elim0 i⟩
  by_cases h : w = fun _ => v₀
  · rw [if_pos h, walkProb_top_of_valid (huniq.mpr h), pow_zero]
  · rw [if_neg h, walkProb_top_of_not_valid (fun hw => h (huniq.mp hw))]

/-- Total probability of all walks of length `t` starting at `v₀` on `⊤` is `1`. -/
private lemma sum_walkProb_top {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (hn : 2 ≤ n) (v₀ : Fin n) (t : ℕ) :
    ∑ w : Fin (t + 1) → Fin n, walkProb (⊤ : SimpleGraph (Fin n)) v₀ w = 1 := by
  induction t with
  | zero =>
    simp [walkProb_top_zero]
  | succ t ih =>
    rw [← (walkStepEquiv n t).sum_comp]
    dsimp only [walkStepEquiv, Equiv.coe_fn_mk]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ w : Fin (t + 1) → Fin n,
        ∑ x : Fin n, walkProb (⊤ : SimpleGraph (Fin n)) v₀ (Fin.snoc w x) =
          walkProb (⊤ : SimpleGraph (Fin n)) v₀ w := by
      intro w
      simp only [walkProb_top_snoc]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun x : Fin n => w (Fin.last t) ≠ x) =
          Finset.univ.erase (w (Fin.last t)) := by
        ext x
        simp [ne_comm]
      rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
        have : 0 < n - 1 := by omega
        exact Nat.cast_ne_zero.mpr this.ne'
      field_simp [hd]
    simp_rw [hinner]
    exact ih

/-! ### Part 1: Exact cover time of `⊤ : SimpleGraph (Fin n)` -/

/-- Probability that a walk of length `t` starting from `v₀` visits exactly `k` distinct vertices. -/
private noncomputable def visitedCardProb (n : ℕ) [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (v₀ : Fin n) (t k : ℕ) : ℝ :=
  ∑ w : Fin (t + 1) → Fin n,
    if (Finset.image w Finset.univ).card = k then
      walkProb (⊤ : SimpleGraph (Fin n)) v₀ w
    else 0

private lemma visitedCardProb_nonneg {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (v₀ : Fin n) (t k : ℕ) :
    0 ≤ visitedCardProb n v₀ t k := by
  unfold visitedCardProb
  refine Finset.sum_nonneg fun w _ => ?_
  split_ifs
  · exact walkProb_top_nonneg v₀ w
  · exact le_rfl

private lemma visitedCardProb_zero_card {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (v₀ : Fin n) (t : ℕ) :
    visitedCardProb n v₀ t 0 = 0 := by
  unfold visitedCardProb
  refine Finset.sum_eq_zero fun w _ => ?_
  have hne : (Finset.image w Finset.univ).Nonempty :=
    ⟨w 0, Finset.mem_image_of_mem w (Finset.mem_univ 0)⟩
  have hpos : 0 < (Finset.image w Finset.univ).card := Finset.card_pos.mpr hne
  simp [hpos.ne']

private lemma visitedCardProb_time_zero {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (v₀ : Fin n) (k : ℕ) :
    visitedCardProb n v₀ 0 k = if k = 1 then 1 else 0 := by
  unfold visitedCardProb
  have hcard1 : ∀ w : Fin 1 → Fin n, (Finset.image w Finset.univ).card = 1 := by
    intro w
    have : Finset.image w Finset.univ = {w 0} := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        rw [Fin.eq_zero i]
      · rintro rfl
        exact ⟨0, rfl⟩
    rw [this, Finset.card_singleton]
  simp only [hcard1]
  by_cases hk : k = 1
  · subst hk
    simp [walkProb_top_zero]
  · have h1k : (1 : ℕ) ≠ k := fun h => hk h.symm
    simp [hk, h1k]

/-- One-step Markov recurrence for the number of visited vertices on `⊤`. -/
private lemma visitedCardProb_succ {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (v₀ : Fin n) (t k : ℕ) (hk : 1 ≤ k) :
    visitedCardProb n v₀ (t + 1) k =
      ((k - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)⁻¹ * visitedCardProb n v₀ t k +
      ((n - (k - 1) : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)⁻¹ * visitedCardProb n v₀ t (k - 1) := by
  unfold visitedCardProb
  rw [← (walkStepEquiv n t).sum_comp]
  dsimp only [walkStepEquiv, Equiv.coe_fn_mk]
  rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  set S : Finset (Fin n) := Finset.image w Finset.univ
  have hlast_mem : w (Fin.last t) ∈ S :=
    Finset.mem_image_of_mem w (Finset.mem_univ (Fin.last t))
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨w (Fin.last t), hlast_mem⟩
  have hstep : ∀ x : Fin n,
      (if (Finset.image (Fin.snoc w x) Finset.univ).card = k then
        walkProb (⊤ : SimpleGraph (Fin n)) v₀ (Fin.snoc w x) else 0) =
      if (insert x S).card = k ∧ w (Fin.last t) ≠ x then
        walkProb (⊤ : SimpleGraph (Fin n)) v₀ w * ((n - 1 : ℕ) : ℝ)⁻¹
      else 0 := by
    intro x
    have himg : Finset.image (Fin.snoc w x) Finset.univ = insert x S := image_snoc w x
    rw [himg, walkProb_top_snoc]
    by_cases h1 : (insert x S).card = k <;> by_cases h2 : w (Fin.last t) ≠ x
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
    · rw [if_neg h1, if_neg (fun h => h1 h.1)]
    · rw [if_neg h1, if_neg (fun h => h1 h.1)]
  change (∑ x : Fin n,
      if (Finset.image (Fin.snoc w x) Finset.univ).card = k then
        walkProb (⊤ : SimpleGraph (Fin n)) v₀ (Fin.snoc w x) else 0) = _
  simp_rw [hstep]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  set F := Finset.univ.filter fun x : Fin n => (insert x S).card = k ∧ w (Fin.last t) ≠ x
  by_cases hSk : S.card = k
  · have hSk1 : S.card ≠ k - 1 := by omega
    have hF : F = S.erase (w (Fin.last t)) := by
      ext x
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hcard, hne⟩
        refine ⟨hne.symm, ?_⟩
        by_contra hxS
        rw [Finset.card_insert_of_notMem hxS, hSk] at hcard
        omega
      · rintro ⟨hne, hxS⟩
        rw [Finset.insert_eq_of_mem hxS, hSk]
        exact ⟨rfl, hne.symm⟩
    rw [hF, Finset.card_erase_of_mem hlast_mem, hSk]
    have hk_ne : k ≠ k - 1 := by omega
    rw [if_pos rfl, if_neg hk_ne]
    ring
  · by_cases hSk1 : S.card = k - 1
    · have hF : F = Finset.univ \ S := by
        ext x
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        constructor
        · rintro ⟨hcard, _⟩
          intro hxS
          rw [Finset.insert_eq_of_mem hxS, hSk1] at hcard
          omega
        · intro hxS
          refine ⟨?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hxS, hSk1]
            omega
          · intro heq
            exact hxS (heq ▸ hlast_mem)
      rw [hF, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hSk1]
      have hk_ne : k - 1 ≠ k := by omega
      rw [if_neg hk_ne, if_pos rfl]
      ring
    · have hF : F = ∅ := by
        ext x
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hcard, _⟩
        by_cases hxS : x ∈ S
        · rw [Finset.insert_eq_of_mem hxS] at hcard
          exact hSk hcard
        · rw [Finset.card_insert_of_notMem hxS] at hcard
          exact hSk1 (by omega)
      rw [hF, Finset.card_empty]
      simp [hSk, hSk1]

/-- General linear 1-step recurrence solver for nonnegative series `p(t + 1) = r * p(t) + c * q(t)`. -/
private lemma summable_and_tsum_of_linear_rec {p q : ℕ → ℝ} {r c : ℝ}
    (hp_nn : ∀ t, 0 ≤ p t) (hq_nn : ∀ t, 0 ≤ q t)
    (hp0 : p 0 = 0)
    (_hr0 : 0 ≤ r) (hr1 : r < 1) (hc0 : 0 ≤ c)
    (hq_sum : Summable q)
    (hrec : ∀ t, p (t + 1) = r * p t + c * q t) :
    Summable p ∧ (∑' t, p t) = (c * ∑' t, q t) / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hbound : ∀ m : ℕ, ∑ t ∈ Finset.range m, p t ≤ (c * ∑' t, q t) / (1 - r) := by
    intro m
    have hstep : ∑ t ∈ Finset.range (m + 1), p t =
        r * (∑ t ∈ Finset.range m, p t) + c * (∑ t ∈ Finset.range m, q t) := by
      rw [Finset.sum_range_succ', hp0, add_zero]
      simp_rw [hrec]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hle1 : ∑ t ∈ Finset.range m, p t ≤ ∑ t ∈ Finset.range (m + 1), p t := by
      rw [Finset.sum_range_succ]
      linarith [hp_nn m]
    have hq_le : ∑ t ∈ Finset.range m, q t ≤ ∑' t, q t :=
      hq_sum.sum_le_tsum (Finset.range m) (fun t _ => hq_nn t)
    have hmul : (1 - r) * (∑ t ∈ Finset.range m, p t) ≤ c * ∑' t, q t := by
      have : ∑ t ∈ Finset.range m, p t ≤ r * (∑ t ∈ Finset.range m, p t) + c * ∑' t, q t := by
        nlinarith
      linarith
    exact (le_div_iff₀ h1r).mpr (by linarith)
  have hp_sum : Summable p := summable_of_sum_range_le hp_nn hbound
  refine ⟨hp_sum, ?_⟩
  have htsum_eq : ∑' t, p t = r * (∑' t, p t) + c * (∑' t, q t) := by
    calc ∑' t, p t
        = p 0 + ∑' t, p (t + 1) := hp_sum.tsum_eq_zero_add
      _ = 0 + ∑' t, (r * p t + c * q t) := by rw [hp0]; simp_rw [hrec]
      _ = r * (∑' t, p t) + c * (∑' t, q t) := by
          rw [zero_add, Summable.tsum_add (hp_sum.mul_left r) (hq_sum.mul_left c),
            tsum_mul_left, tsum_mul_left]
  exact eq_div_of_mul_eq h1r.ne' (by linarith)

/-- For every `1 ≤ k < n`, `∑' t, visitedCardProb n v₀ t k = (n - 1) / (n - k)`. -/
private lemma summable_and_tsum_visitedCardProb {n : ℕ}
    [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj] (hn : 2 ≤ n) (v₀ : Fin n) :
    ∀ k : ℕ, 1 ≤ k → k < n →
      Summable (fun t => visitedCardProb n v₀ t k) ∧
      (∑' t, visitedCardProb n v₀ t k) = ((n - 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hkn
    by_cases hk0 : k = 0
    · subst hk0
      have hval : ∀ t : ℕ, visitedCardProb n v₀ t 1 = if t = 0 then 1 else 0 := by
        intro t
        cases t with
        | zero => simp [visitedCardProb_time_zero]
        | succ t =>
          rw [visitedCardProb_succ v₀ t 1 le_rfl]
          simp [visitedCardProb_zero_card]
      simp_rw [hval]
      refine ⟨summable_of_ne_finset_zero (s := {0}) (fun t ht => by simp_all), ?_⟩
      rw [tsum_eq_single 0 (fun t ht => by simp [ht])]
      have hd : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
        have : 0 < n - 1 := by omega
        exact Nat.cast_ne_zero.mpr this.ne'
      simp [div_self hd]
    · have hk1 : 1 ≤ k := by omega
      have hkn' : k < n := by omega
      obtain ⟨hsum_prev, htsum_prev⟩ := ih hk1 hkn'
      set r : ℝ := (k : ℝ) * ((n - 1 : ℕ) : ℝ)⁻¹
      set c : ℝ := ((n - k : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)⁻¹
      have hd_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        have : 0 < n - 1 := by omega
        exact Nat.cast_pos.mpr this
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r < 1 := by
        have hlt : (k : ℝ) < ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show k < n - 1 by omega)
        calc r = (k : ℝ) / ((n - 1 : ℕ) : ℝ) := by rw [div_eq_mul_inv]
          _ < ((n - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := div_lt_div_of_pos_right hlt hd_pos
          _ = 1 := div_self hd_pos.ne'
      have hc0 : 0 ≤ c := by positivity
      have hp0 : visitedCardProb n v₀ 0 (k + 1) = 0 := by
        rw [visitedCardProb_time_zero]
        simp [hk0]
      have hrec : ∀ t, visitedCardProb n v₀ (t + 1) (k + 1) =
          r * visitedCardProb n v₀ t (k + 1) + c * visitedCardProb n v₀ t k := by
        intro t
        simpa [r, c] using visitedCardProb_succ v₀ t (k + 1) (by omega)
      obtain ⟨hsum_cur, htsum_cur⟩ := summable_and_tsum_of_linear_rec
        (fun t => visitedCardProb_nonneg v₀ t (k + 1))
        (fun t => visitedCardProb_nonneg v₀ t k)
        hp0 hr0 hr1 hc0 hsum_prev hrec
      refine ⟨hsum_cur, ?_⟩
      rw [htsum_cur, htsum_prev]
      have hnk_pos : ((n - k : ℕ) : ℝ) ≠ 0 := by
        have : 0 < n - k := by omega
        exact Nat.cast_ne_zero.mpr this.ne'
      have hnk1_pos : ((n - (k + 1) : ℕ) : ℝ) ≠ 0 := by
        have : 0 < n - (k + 1) := by omega
        exact Nat.cast_ne_zero.mpr this.ne'
      have hcast_k : ((n - 1 : ℕ) : ℝ) - (k : ℝ) = ((n - (k + 1) : ℕ) : ℝ) := by
        have h1 : k + 1 ≤ n := by omega
        have h2 : 1 ≤ n := by omega
        have h3 : (n - 1 : ℕ) - k = n - (k + 1) := by omega
        have h4 : k ≤ n - 1 := by omega
        rw [← h3, Nat.cast_sub h4]
      have h1r : 1 - r = ((n - (k + 1) : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
        simp only [r]
        field_simp [hd_pos.ne']
        linarith
      have hc_prod : c * (((n - 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) = 1 := by
        simp only [c]
        field_simp [hd_pos.ne', hnk_pos]
      rw [hc_prod, h1r, one_div, inv_div]

private lemma exists_visitCount_zero_iff {n t : ℕ} (w : Fin (t + 1) → Fin n) :
    (∃ v : Fin n, visitCount w v = 0) ↔ (Finset.image w Finset.univ).card < n := by
  have hzero : ∀ v : Fin n, visitCount w v = 0 ↔ v ∉ Finset.image w Finset.univ := by
    intro v
    unfold visitCount
    simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp_rw [hzero]
  constructor
  · rintro ⟨v, hv⟩
    have hlt : (Finset.image w Finset.univ).card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq => hv (heq ▸ Finset.mem_univ v))
    simpa [Fintype.card_fin] using hlt
  · intro hlt
    have hne : Finset.image w Finset.univ ≠ Finset.univ := by
      intro heq
      rw [heq, Finset.card_univ, Fintype.card_fin] at hlt
      exact lt_irrefl n hlt
    by_contra hall
    push Not at hall
    apply hne
    ext v
    simp [hall v]

/-- Exact formula for `coverTimeFrom ⊤ v₀`: it equals `(n - 1) * H_{n-1}` for every `v₀`. -/
private lemma coverTimeFrom_top {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (hn : 2 ≤ n) (v₀ : Fin n) :
    coverTimeFrom (⊤ : SimpleGraph (Fin n)) v₀ = ((n - 1 : ℕ) : ℝ) * harmonic (n - 1) := by
  unfold coverTimeFrom
  have hterm : ∀ t : ℕ,
      (∑ w : Fin (t + 1) → Fin n,
        if ∃ v : Fin n, visitCount w v = 0 then
          walkProb (⊤ : SimpleGraph (Fin n)) v₀ w
        else 0) =
      ∑ k ∈ Finset.Ico 1 n, visitedCardProb n v₀ t k := by
    intro t
    unfold visitedCardProb
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [exists_visitCount_zero_iff]
    have hpos : 1 ≤ (Finset.image w Finset.univ).card :=
      Finset.card_pos.mpr ⟨w 0, Finset.mem_image_of_mem w (Finset.mem_univ 0)⟩
    by_cases hlt : (Finset.image w Finset.univ).card < n
    · have hmem : (Finset.image w Finset.univ).card ∈ Finset.Ico 1 n :=
        Finset.mem_Ico.mpr ⟨hpos, hlt⟩
      simp [hlt, hmem]
    · have hnot : (Finset.image w Finset.univ).card ∉ Finset.Ico 1 n := by
        simp [hlt]
      simp [hlt, hnot]
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun k hk =>
    (summable_and_tsum_visitedCardProb hn v₀ k (Finset.mem_Ico.mp hk).1
      (Finset.mem_Ico.mp hk).2).1)]
  have hsum_eval : ∑ k ∈ Finset.Ico 1 n, (∑' t, visitedCardProb n v₀ t k) =
      ∑ k ∈ Finset.Ico 1 n, ((n - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(summable_and_tsum_visitedCardProb hn v₀ k (Finset.mem_Ico.mp hk).1
      (Finset.mem_Ico.mp hk).2).2, div_eq_mul_inv]
  rw [hsum_eval, ← Finset.mul_sum]
  congr 1
  unfold harmonic
  refine Finset.sum_nbij (fun k => n - 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range]
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
    dsimp only at hab
    omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    refine ⟨n - 1 - j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
    dsimp only
    omega
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have hsub : n - 1 - k + 1 = n - k := by omega
    rw [hsub]

/-- Exact formula for `coverTime (⊤ : SimpleGraph (Fin n))` for `2 ≤ n`. -/
private lemma coverTime_top {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (hn : 2 ≤ n) :
    coverTime (⊤ : SimpleGraph (Fin n)) = ((n - 1 : ℕ) : ℝ) * harmonic (n - 1) := by
  unfold coverTime
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  simp_rw [coverTimeFrom_top hn]
  exact ciSup_const

/-! ### Part 2: Two-state exponential-moment Lyapunov bound for a single vertex -/

/-- Exponential-moment contribution from walks currently at vertex `v`. -/
private noncomputable def expMomAt (n : ℕ) [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (v₀ v : Fin n) (t : ℕ) : ℝ :=
  ∑ w : Fin (t + 1) → Fin n,
    if w (Fin.last t) = v then
      walkProb (⊤ : SimpleGraph (Fin n)) v₀ w * ((1 / 4 : ℝ) ^ visitCount w v)
    else 0

/-- Exponential-moment contribution from walks currently away from vertex `v`. -/
private noncomputable def expMomAway (n : ℕ) [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (v₀ v : Fin n) (t : ℕ) : ℝ :=
  ∑ w : Fin (t + 1) → Fin n,
    if w (Fin.last t) ≠ v then
      walkProb (⊤ : SimpleGraph (Fin n)) v₀ w * ((1 / 4 : ℝ) ^ visitCount w v)
    else 0

private lemma expMomAt_nonneg {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (v₀ v : Fin n) (t : ℕ) :
    0 ≤ expMomAt n v₀ v t := by
  unfold expMomAt
  refine Finset.sum_nonneg fun w _ => ?_
  split_ifs
  · exact mul_nonneg (walkProb_top_nonneg v₀ w) (by positivity)
  · exact le_rfl

private lemma expMomAway_nonneg {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (v₀ v : Fin n) (t : ℕ) :
    0 ≤ expMomAway n v₀ v t := by
  unfold expMomAway
  refine Finset.sum_nonneg fun w _ => ?_
  split_ifs
  · exact mul_nonneg (walkProb_top_nonneg v₀ w) (by positivity)
  · exact le_rfl

private lemma expMomAt_add_expMomAway {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (v₀ v : Fin n) (t : ℕ) :
    expMomAt n v₀ v t + expMomAway n v₀ v t =
      ∑ w : Fin (t + 1) → Fin n,
        walkProb (⊤ : SimpleGraph (Fin n)) v₀ w * ((1 / 4 : ℝ) ^ visitCount w v) := by
  unfold expMomAt expMomAway
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : w (Fin.last t) = v <;> simp [h]

private lemma expMomAt_succ {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (v₀ v : Fin n) (t : ℕ) :
    expMomAt n v₀ v (t + 1) =
      (1 / 4 : ℝ) * ((n - 1 : ℕ) : ℝ)⁻¹ * expMomAway n v₀ v t := by
  unfold expMomAt expMomAway
  rw [← (walkStepEquiv n t).sum_comp]
  simp only [walkStepEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fin.snoc_last]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ v]
  simp only [Finset.mem_univ, ↓reduceIte, walkProb_top_snoc, visitCount_snoc]
  by_cases h : w (Fin.last t) ≠ v
  · rw [if_pos h, if_pos h, pow_succ]
    ring
  · rw [if_neg h, if_neg h]
    ring

private lemma expMomAway_succ {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (hn : 2 ≤ n) (v₀ v : Fin n) (t : ℕ) :
    expMomAway n v₀ v (t + 1) =
      expMomAt n v₀ v t +
      ((n - 2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)⁻¹ * expMomAway n v₀ v t := by
  unfold expMomAt expMomAway
  rw [← (walkStepEquiv n t).sum_comp]
  simp only [walkStepEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fin.snoc_last]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hstep : ∀ x : Fin n,
      (if x ≠ v then
        walkProb (⊤ : SimpleGraph (Fin n)) v₀ (Fin.snoc w x) *
          ((1 / 4 : ℝ) ^ visitCount (Fin.snoc w x) v)
      else 0) =
      if x ≠ v ∧ w (Fin.last t) ≠ x then
        walkProb (⊤ : SimpleGraph (Fin n)) v₀ w * ((n - 1 : ℕ) : ℝ)⁻¹ *
          ((1 / 4 : ℝ) ^ visitCount w v)
      else 0 := by
    intro x
    rw [walkProb_top_snoc, visitCount_snoc]
    by_cases h1 : x ≠ v <;> by_cases h2 : w (Fin.last t) ≠ x
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [hstep]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  set F := Finset.univ.filter fun x : Fin n => x ≠ v ∧ w (Fin.last t) ≠ x
  have hd : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - 1 := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  by_cases h : w (Fin.last t) = v
  · have hF : F = Finset.univ.erase v := by
      ext x
      simp [F, h, ne_comm]
    rw [hF, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
    field_simp [hd]
  · have hF : F = (Finset.univ.erase v).erase (w (Fin.last t)) := by
      ext x
      simp [F, ne_comm, and_comm]
    have hmem : w (Fin.last t) ∈ (Finset.univ : Finset (Fin n)).erase v :=
      Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
    rw [hF, Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub]
    simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, zero_add]
    ring

private lemma expMom_lyapunov_zero {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (hn : 2 ≤ n) (v₀ v : Fin n) :
    let c : ℝ := 1 - (2 * ((n - 1 : ℕ) : ℝ))⁻¹
    expMomAt n v₀ v 0 + c * expMomAway n v₀ v 0 ≤ 1 := by
  intro c
  have hd_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 0 < n - 1 := by omega
    exact Nat.cast_pos.mpr this
  have hc_le : c ≤ 1 := by
    simp only [c]
    have : 0 ≤ (2 * ((n - 1 : ℕ) : ℝ))⁻¹ := by positivity
    linarith
  have hc_nn : 0 ≤ c := by
    simp only [c]
    have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
    have h2 : (2 * ((n - 1 : ℕ) : ℝ))⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  have hA0_le : expMomAt n v₀ v 0 ≤ ∑ w : Fin 1 → Fin n,
      if w 0 = v then walkProb (⊤ : SimpleGraph (Fin n)) v₀ w else 0 := by
    unfold expMomAt
    refine Finset.sum_le_sum fun w _ => ?_
    have hlast : Fin.last 0 = 0 := rfl
    rw [hlast]
    split_ifs
    · have hpow : (1 / 4 : ℝ) ^ visitCount w v ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      exact mul_le_of_le_one_right (walkProb_top_nonneg v₀ w) hpow
    · exact le_rfl
  have hB0_le : expMomAway n v₀ v 0 ≤ ∑ w : Fin 1 → Fin n,
      if w 0 ≠ v then walkProb (⊤ : SimpleGraph (Fin n)) v₀ w else 0 := by
    unfold expMomAway
    refine Finset.sum_le_sum fun w _ => ?_
    have hlast : Fin.last 0 = 0 := rfl
    rw [hlast]
    split_ifs
    · have hpow : (1 / 4 : ℝ) ^ visitCount w v ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      exact mul_le_of_le_one_right (walkProb_top_nonneg v₀ w) hpow
    · exact le_rfl
  have hsum_le : expMomAt n v₀ v 0 + expMomAway n v₀ v 0 ≤ 1 := by
    calc expMomAt n v₀ v 0 + expMomAway n v₀ v 0
        ≤ (∑ w : Fin 1 → Fin n, if w 0 = v then walkProb (⊤ : SimpleGraph (Fin n)) v₀ w else 0) +
          (∑ w : Fin 1 → Fin n, if w 0 ≠ v then walkProb (⊤ : SimpleGraph (Fin n)) v₀ w else 0) :=
            add_le_add hA0_le hB0_le
      _ = ∑ w : Fin 1 → Fin n, walkProb (⊤ : SimpleGraph (Fin n)) v₀ w := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases h : w 0 = v <;> simp [h]
      _ = 1 := sum_walkProb_top hn v₀ 0
  have hB0_nn := expMomAway_nonneg v₀ v 0
  nlinarith

/-- Decay bound `A(t) + B(t) ≤ 2 * c^t` with `c = 1 - 1 / (2(n - 1))`. -/
private lemma expMom_decay_bound {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (hn : 2 ≤ n) (v₀ v : Fin n) (t : ℕ) :
    expMomAt n v₀ v t + expMomAway n v₀ v t ≤
      2 * (1 - (2 * ((n - 1 : ℕ) : ℝ))⁻¹) ^ t := by
  set p : ℝ := ((n - 1 : ℕ) : ℝ)⁻¹
  set c : ℝ := 1 - (2 * ((n - 1 : ℕ) : ℝ))⁻¹
  have hp_pos : 0 < p := by
    have : 0 < n - 1 := by omega
    exact inv_pos.mpr (Nat.cast_pos.mpr this)
  have hp_le1 : p ≤ 1 := by
    have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
    exact inv_le_one_of_one_le₀ h1
  have hc_eq : c = 1 - p / 2 := by
    simp only [c, p]
    ring
  have hc_ge_half : (1 / 2 : ℝ) ≤ c := by linarith
  have hnm2 : ((n - 2 : ℕ) : ℝ) * p = 1 - p := by
    have hd : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < n - 1 := by omega
      exact Nat.cast_ne_zero.mpr this.ne'
    have hcast : ((n - 2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - 1 := by
      have h1 : 1 ≤ n - 1 := by omega
      have h2 : n - 1 - 1 = n - 2 := by omega
      rw [← h2, Nat.cast_sub h1, Nat.cast_one]
    simp only [p]
    rw [hcast]
    field_simp [hd]
  have hlyap : ∀ s : ℕ, expMomAt n v₀ v s + c * expMomAway n v₀ v s ≤ c ^ s := by
    intro s
    induction s with
    | zero =>
      simpa [c] using expMom_lyapunov_zero hn v₀ v
    | succ s ih =>
      rw [expMomAt_succ, expMomAway_succ hn]
      have hB_nn := expMomAway_nonneg v₀ v s
      have hquad : (1 / 4 : ℝ) * p + c * (1 - p) ≤ c * c := by
        rw [hc_eq]
        nlinarith
      have hstep :
          (1 / 4 : ℝ) * p * expMomAway n v₀ v s +
            c * (expMomAt n v₀ v s + ((n - 2 : ℕ) : ℝ) * p * expMomAway n v₀ v s) ≤
          c * (expMomAt n v₀ v s + c * expMomAway n v₀ v s) := by
        rw [hnm2]
        nlinarith
      calc (1 / 4 : ℝ) * p * expMomAway n v₀ v s +
              c * (expMomAt n v₀ v s + ((n - 2 : ℕ) : ℝ) * p * expMomAway n v₀ v s)
          ≤ c * (expMomAt n v₀ v s + c * expMomAway n v₀ v s) := hstep
        _ ≤ c * c ^ s := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = c ^ (s + 1) := by rw [pow_succ']
  have hA_nn := expMomAt_nonneg v₀ v t
  have hB_nn := expMomAway_nonneg v₀ v t
  have hlt := hlyap t
  nlinarith

/-! ### Part 3: Markov inequality, union bound, and tail sum -/

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [hexp2]
    nlinarith
  calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
    _ = 2 := Real.log_exp 2

private lemma single_vertex_tail_bound {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (hn : 2 ≤ n) (v₀ v : Fin n) (t : ℕ) {θ H : ℝ} (hθ0 : 0 ≤ θ) (hθH : θ ≤ H) :
    (∑ w : Fin (t + 1) → Fin n,
      if (visitCount w v : ℝ) < θ then walkProb (⊤ : SimpleGraph (Fin n)) v₀ w else 0) ≤
    2 * Real.exp (2 * H) * (1 - (2 * ((n - 1 : ℕ) : ℝ))⁻¹) ^ t := by
  have hmarkov :
      (∑ w : Fin (t + 1) → Fin n,
        if (visitCount w v : ℝ) < θ then walkProb (⊤ : SimpleGraph (Fin n)) v₀ w else 0) ≤
      Real.exp (2 * H) * (expMomAt n v₀ v t + expMomAway n v₀ v t) := by
    rw [expMomAt_add_expMomAway, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hlt
    · have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      have hpow_eq : ((1 / 4 : ℝ) ^ visitCount w v) =
          Real.exp (-((visitCount w v : ℝ) * Real.log 4)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
      have hexp_le : (visitCount w v : ℝ) * Real.log 4 ≤ 2 * H := by
        have h1 : (visitCount w v : ℝ) * Real.log 4 ≤ θ * Real.log 4 :=
          mul_le_mul_of_nonneg_right hlt.le hlog4_pos.le
        have h2 : θ * Real.log 4 ≤ θ * 2 :=
          mul_le_mul_of_nonneg_left log_four_le_two hθ0
        linarith
      have hone_le : 1 ≤ Real.exp (2 * H) * ((1 / 4 : ℝ) ^ visitCount w v) := by
        rw [hpow_eq, ← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have hwp := walkProb_top_nonneg v₀ w
      calc walkProb (⊤ : SimpleGraph (Fin n)) v₀ w
          = walkProb (⊤ : SimpleGraph (Fin n)) v₀ w * 1 := (mul_one _).symm
        _ ≤ walkProb (⊤ : SimpleGraph (Fin n)) v₀ w *
              (Real.exp (2 * H) * ((1 / 4 : ℝ) ^ visitCount w v)) :=
            mul_le_mul_of_nonneg_left hone_le hwp
        _ = Real.exp (2 * H) *
              (walkProb (⊤ : SimpleGraph (Fin n)) v₀ w * ((1 / 4 : ℝ) ^ visitCount w v)) := by
            ring
    · exact mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg (walkProb_top_nonneg v₀ w) (by positivity))
  have hdec := expMom_decay_bound hn v₀ v t
  calc (∑ w : Fin (t + 1) → Fin n,
          if (visitCount w v : ℝ) < θ then walkProb (⊤ : SimpleGraph (Fin n)) v₀ w else 0)
      ≤ Real.exp (2 * H) * (expMomAt n v₀ v t + expMomAway n v₀ v t) := hmarkov
    _ ≤ Real.exp (2 * H) * (2 * (1 - (2 * ((n - 1 : ℕ) : ℝ))⁻¹) ^ t) :=
        mul_le_mul_of_nonneg_left hdec (Real.exp_nonneg _)
    _ = 2 * Real.exp (2 * H) * (1 - (2 * ((n - 1 : ℕ) : ℝ))⁻¹) ^ t := by ring

private lemma union_tail_bound {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (hn : 2 ≤ n) (v₀ : Fin n) (t : ℕ) :
    let C := coverTime (⊤ : SimpleGraph (Fin n))
    let H := harmonic (n - 1)
    let c : ℝ := 1 - (2 * ((n - 1 : ℕ) : ℝ))⁻¹
    (∑ w : Fin (t + 1) → Fin n,
      if ∃ v : Fin n, (visitCount w v : ℝ) < stationaryDist (⊤ : SimpleGraph (Fin n)) v * C then
        walkProb (⊤ : SimpleGraph (Fin n)) v₀ w
      else 0) ≤
    2 * Real.exp (3 * H) * c ^ t := by
  intro C H c
  have hC : C = ((n - 1 : ℕ) : ℝ) * H := coverTime_top hn
  have hH_nn : 0 ≤ H := harmonic_nonneg (n - 1)
  have hθ0 : 0 ≤ (n : ℝ)⁻¹ * C := by
    rw [hC]
    positivity
  have hθH : (n : ℝ)⁻¹ * C ≤ H := by
    rw [hC]
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - 1 ≤ n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hfrac : (n : ℝ)⁻¹ * ((n - 1 : ℕ) : ℝ) ≤ 1 := by
      rw [← div_eq_inv_mul]
      exact (div_le_one hn_pos).mpr hle
    calc (n : ℝ)⁻¹ * (((n - 1 : ℕ) : ℝ) * H)
        = ((n : ℝ)⁻¹ * ((n - 1 : ℕ) : ℝ)) * H := by ring
      _ ≤ 1 * H := mul_le_mul_of_nonneg_right hfrac hH_nn
      _ = H := one_mul H
  have hunion :
      (∑ w : Fin (t + 1) → Fin n,
        if ∃ v : Fin n, (visitCount w v : ℝ) < stationaryDist (⊤ : SimpleGraph (Fin n)) v * C then
          walkProb (⊤ : SimpleGraph (Fin n)) v₀ w
        else 0) ≤
      ∑ v : Fin n, ∑ w : Fin (t + 1) → Fin n,
        if (visitCount w v : ℝ) < (n : ℝ)⁻¹ * C then
          walkProb (⊤ : SimpleGraph (Fin n)) v₀ w
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hex
    · rcases hex with ⟨v, hv⟩
      rw [stationaryDist_top hn v] at hv
      have hle := Finset.single_le_sum
        (f := fun u : Fin n =>
          if (visitCount w u : ℝ) < (n : ℝ)⁻¹ * C then
            walkProb (⊤ : SimpleGraph (Fin n)) v₀ w
          else 0)
        (fun u _ => by
          split_ifs
          · exact walkProb_top_nonneg v₀ w
          · exact le_rfl)
        (Finset.mem_univ v)
      simpa [hv] using hle
    · refine Finset.sum_nonneg fun u _ => ?_
      split_ifs
      · exact walkProb_top_nonneg v₀ w
      · exact le_rfl
  have hsum_v :
      (∑ v : Fin n, ∑ w : Fin (t + 1) → Fin n,
        if (visitCount w v : ℝ) < (n : ℝ)⁻¹ * C then
          walkProb (⊤ : SimpleGraph (Fin n)) v₀ w
        else 0) ≤
      (n : ℝ) * (2 * Real.exp (2 * H) * c ^ t) := by
    calc (∑ v : Fin n, ∑ w : Fin (t + 1) → Fin n,
            if (visitCount w v : ℝ) < (n : ℝ)⁻¹ * C then
              walkProb (⊤ : SimpleGraph (Fin n)) v₀ w
            else 0)
        ≤ ∑ _v : Fin n, (2 * Real.exp (2 * H) * c ^ t) :=
          Finset.sum_le_sum fun v _ => single_vertex_tail_bound hn v₀ v t hθ0 hθH
      _ = (n : ℝ) * (2 * Real.exp (2 * H) * c ^ t) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc_nn : 0 ≤ c := by
    have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
    have h2 : (2 * ((n - 1 : ℕ) : ℝ))⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  have hn_exp : (n : ℝ) ≤ Real.exp H := nat_le_exp_harmonic hn
  calc (∑ w : Fin (t + 1) → Fin n,
          if ∃ v : Fin n, (visitCount w v : ℝ) < stationaryDist (⊤ : SimpleGraph (Fin n)) v * C then
            walkProb (⊤ : SimpleGraph (Fin n)) v₀ w
          else 0)
      ≤ (n : ℝ) * (2 * Real.exp (2 * H) * c ^ t) := hunion.trans hsum_v
    _ ≤ Real.exp H * (2 * Real.exp (2 * H) * c ^ t) :=
        mul_le_mul_of_nonneg_right hn_exp (by positivity)
    _ = 2 * (Real.exp H * Real.exp (2 * H)) * c ^ t := by ring
    _ = 2 * Real.exp (3 * H) * c ^ t := by
        rw [← Real.exp_add]
        have : H + 2 * H = 3 * H := by ring
        rw [this]

/-- Main bound for complete graphs `⊤` on `Fin n` (`2 ≤ n`) with `K = 11`. -/
private lemma expectedProportionalVisitTime_top_le {n : ℕ}
    [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj] (hn : 2 ≤ n) (v₀ : Fin n) :
    expectedProportionalVisitTime (⊤ : SimpleGraph (Fin n)) v₀
      (coverTime (⊤ : SimpleGraph (Fin n))) ≤
    11 * coverTime (⊤ : SimpleGraph (Fin n)) := by
  set C : ℝ := coverTime (⊤ : SimpleGraph (Fin n))
  set H : ℝ := harmonic (n - 1)
  set c : ℝ := 1 - (2 * ((n - 1 : ℕ) : ℝ))⁻¹
  set q : ℕ → ℝ := fun t =>
    ∑ w : Fin (t + 1) → Fin n,
      if ∃ v : Fin n, (visitCount w v : ℝ) < stationaryDist (⊤ : SimpleGraph (Fin n)) v * C then
        walkProb (⊤ : SimpleGraph (Fin n)) v₀ w
      else 0
  have hC : C = ((n - 1 : ℕ) : ℝ) * H := coverTime_top hn
  have hH1 : (1 : ℝ) ≤ H := one_le_harmonic (by omega)
  have hd_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 0 < n - 1 := by omega
    exact Nat.cast_pos.mpr this
  have hd_ge1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
  have hC_ge1 : (1 : ℝ) ≤ C := by
    rw [hC]
    nlinarith
  have hC_ge_d : ((n - 1 : ℕ) : ℝ) ≤ C := by
    rw [hC]
    nlinarith
  have hc_nn : 0 ≤ c := by
    have h2 : (2 * ((n - 1 : ℕ) : ℝ))⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  have hc_lt1 : c < 1 := by
    have hpos : 0 < (2 * ((n - 1 : ℕ) : ℝ))⁻¹ := by positivity
    linarith
  have hq_nn : ∀ t, 0 ≤ q t := by
    intro t
    refine Finset.sum_nonneg fun w _ => ?_
    split_ifs
    · exact walkProb_top_nonneg v₀ w
    · exact le_rfl
  have hq_le1 : ∀ t, q t ≤ 1 := by
    intro t
    calc q t ≤ ∑ w : Fin (t + 1) → Fin n, walkProb (⊤ : SimpleGraph (Fin n)) v₀ w := by
          refine Finset.sum_le_sum fun w _ => ?_
          split_ifs
          · exact le_rfl
          · exact walkProb_top_nonneg v₀ w
      _ = 1 := sum_walkProb_top hn v₀ t
  have hq_exp : ∀ t, q t ≤ 2 * Real.exp (3 * H) * c ^ t := fun t => union_tail_bound hn v₀ t
  have hgeom : Summable (fun t : ℕ => c ^ t) := summable_geometric_of_lt_one hc_nn hc_lt1
  have hq_sum : Summable q :=
    Summable.of_nonneg_of_le hq_nn hq_exp (hgeom.mul_left (2 * Real.exp (3 * H)))
  set T : ℕ := ⌈6 * C⌉₊
  have hsplit : ∑' t, q t = (∑ t ∈ Finset.range T, q t) + ∑' k, q (k + T) := by
    exact (hq_sum.sum_add_tsum_nat_add T).symm
  -- Bound head sum `∑_{t < T} q t ≤ 7 * C`
  have hhead : ∑ t ∈ Finset.range T, q t ≤ 7 * C := by
    have h1 : ∑ t ∈ Finset.range T, q t ≤ (T : ℝ) := by
      calc ∑ t ∈ Finset.range T, q t
          ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) := Finset.sum_le_sum fun t _ => hq_le1 t
        _ = (T : ℝ) := by simp
    have hT_lt : (T : ℝ) < 6 * C + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  -- Bound tail sum `∑' k, q (k + T) ≤ 4 * C`
  have hcT : Real.exp (3 * H) * c ^ T ≤ 1 := by
    have hc_le_exp : c ≤ Real.exp (-(2 * ((n - 1 : ℕ) : ℝ))⁻¹) := by
      have h1 := Real.add_one_le_exp (-(2 * ((n - 1 : ℕ) : ℝ))⁻¹)
      linarith
    have hcT_le : c ^ T ≤ Real.exp (-((T : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)))) := by
      calc c ^ T
          ≤ (Real.exp (-(2 * ((n - 1 : ℕ) : ℝ))⁻¹)) ^ T :=
            pow_le_pow_left₀ hc_nn hc_le_exp T
        _ = Real.exp ((T : ℝ) * (-(2 * ((n - 1 : ℕ) : ℝ))⁻¹)) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (-((T : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)))) := by
            congr 1
            ring
    have hT_ge : 6 * C ≤ (T : ℝ) := Nat.le_ceil (6 * C)
    have hratio : 3 * H ≤ (T : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      rw [hC] at hT_ge
      linarith
    calc Real.exp (3 * H) * c ^ T
        ≤ Real.exp (3 * H) * Real.exp (-((T : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left hcT_le (Real.exp_nonneg _)
      _ = Real.exp (3 * H - (T : ℝ) / (2 * ((n - 1 : ℕ) : ℝ))) := by
          rw [← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have htail_term : ∀ k : ℕ, q (k + T) ≤ 2 * c ^ k := by
    intro k
    calc q (k + T)
        ≤ 2 * Real.exp (3 * H) * c ^ (k + T) := hq_exp (k + T)
      _ = 2 * (Real.exp (3 * H) * c ^ T) * c ^ k := by
          rw [pow_add]
          ring
      _ ≤ 2 * 1 * c ^ k := by
          have hk_nn : 0 ≤ c ^ k := pow_nonneg hc_nn k
          nlinarith
      _ = 2 * c ^ k := by ring
  have hq_shift_sum : Summable (fun k => q (k + T)) :=
    (summable_nat_add_iff T).mpr hq_sum
  have htail : ∑' k, q (k + T) ≤ 4 * C := by
    calc ∑' k, q (k + T)
        ≤ ∑' k, 2 * c ^ k :=
          hq_shift_sum.tsum_le_tsum htail_term (hgeom.mul_left 2)
      _ = 2 * ∑' k, c ^ k := tsum_mul_left
      _ = 2 * (1 - c)⁻¹ := by rw [tsum_geometric_of_lt_one hc_nn hc_lt1]
      _ = 4 * ((n - 1 : ℕ) : ℝ) := by
          have h1c : 1 - c = (2 * ((n - 1 : ℕ) : ℝ))⁻¹ := by simp only [c]; ring
          rw [h1c, inv_inv]
          ring
      _ ≤ 4 * C := by linarith
  change ∑' t, q t ≤ 11 * C
  rw [hsplit]
  linarith

end OMA.P_mo_50137_R1_H1

theorem OMA.solution : OMA.R_mo_50137_R1.H1 := by
  refine ⟨11, by norm_num, ?_⟩
  intro n hn v₀
  exact OMA.P_mo_50137_R1_H1.expectedProportionalVisitTime_top_le hn v₀
