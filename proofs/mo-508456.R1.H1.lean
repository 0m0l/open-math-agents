import OMAReductions.R_mo_508456_R1

-- Step mo-508456.R1.H1: Khinchin's theorem (1924) in metric Diophantine approximation.

namespace OMA.P_mo_508456_R1_H1

open scoped BigOperators Topology Classical
open Filter MeasureTheory Set

/-! ### Part 1: Target set `W ψ` and truncation to `< 1 / 2` -/

def W (ψ : ℕ → ℝ) : Set ℝ :=
  {α : ℝ | ∀ start : ℕ, ∃ q : ℕ, start ≤ q ∧ ∃ p : ℤ, |(q : ℝ) * α - (p : ℝ)| < ψ q}

lemma measurableSet_W (ψ : ℕ → ℝ) : MeasurableSet (W ψ) := by
  have h : W ψ = ⋂ start : ℕ, ⋃ q : ℕ, ⋃ (_ : start ≤ q), ⋃ p : ℤ,
      {α : ℝ | |(q : ℝ) * α - (p : ℝ)| < ψ q} := by
    ext α; simp [W]
  rw [h]
  refine MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun q =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun p => ?_
  exact (isOpen_lt (continuous_abs.comp ((continuous_const.mul continuous_id).sub continuous_const))
    continuous_const).measurableSet

noncomputable def cap (ψ : ℕ → ℝ) (q : ℕ) : ℝ :=
  min (ψ q) (1 / (4 * ((q : ℝ) + 1)))

lemma cap_pos {ψ : ℕ → ℝ} (hpos : ∀ q, 0 < ψ q) (q : ℕ) : 0 < cap ψ q :=
  lt_min (hpos q) (by positivity)

lemma cap_antitone {ψ : ℕ → ℝ} (hanti : Antitone ψ) : Antitone (cap ψ) := by
  intro a b hab
  unfold cap
  refine min_le_min (hanti hab) ?_
  have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma cap_le (ψ : ℕ → ℝ) (q : ℕ) : cap ψ q ≤ ψ q := min_le_left _ _

lemma cap_lt_half (ψ : ℕ → ℝ) (q : ℕ) : cap ψ q < 1 / 2 := by
  have h1 : cap ψ q ≤ 1 / (4 * ((q : ℝ) + 1)) := min_le_right _ _
  have h2 : 1 / (4 * ((q : ℝ) + 1)) ≤ 1 / 4 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  linarith

lemma cap_not_summable {ψ : ℕ → ℝ} (hpos : ∀ q, 0 < ψ q) (hanti : Antitone ψ)
    (hdiv : ¬ Summable ψ) : ¬ Summable (cap ψ) := by
  intro hsum
  by_cases htail : ∃ Q : ℕ, ∀ q ≥ Q, ψ q ≤ 1 / (4 * ((q : ℝ) + 1))
  · obtain ⟨Q, hQ⟩ := htail
    have hshift : Summable (fun k : ℕ => ψ (k + Q)) := by
      refine (hsum.comp_injective (add_left_injective Q)).congr fun k => ?_
      simp only [Function.comp_apply, cap, min_eq_left (hQ (k + Q) (Nat.le_add_left Q k))]
    exact hdiv ((summable_nat_add_iff Q).mp hshift)
  · push Not at htail
    -- Tail of `cap ψ` must eventually be `< 1 / 16`
    have hts := hsum.tendsto_cofinite_zero
    have htail_small : ∃ Q : ℕ, 2 ≤ Q ∧
        ∀ N : ℕ, Q ≤ N → ∑ n ∈ Finset.Icc Q N, cap ψ n < 1 / 16 := by
      have hconv := hsum.hasSum.tendsto_sum_nat
      rw [Metric.tendsto_atTop] at hconv
      obtain ⟨Q₀, hQ₀⟩ := hconv (1 / 32) (by norm_num)
      refine ⟨max Q₀ 2, le_max_right _ _, fun N hN => ?_⟩
      have hQ0 : Q₀ ≤ max Q₀ 2 := le_max_left _ _
      have h1 := hQ₀ (max Q₀ 2) hQ0
      have h2 := hQ₀ (N + 1) (by omega)
      rw [Real.dist_eq] at h1 h2
      have hsub : ∑ n ∈ Finset.Icc (max Q₀ 2) N, cap ψ n =
          (∑ n ∈ Finset.range (N + 1), cap ψ n) - (∑ n ∈ Finset.range (max Q₀ 2), cap ψ n) := by
        have hdisj : Disjoint (Finset.range (max Q₀ 2)) (Finset.Icc (max Q₀ 2) N) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
        have hunion : Finset.range (max Q₀ 2) ∪ Finset.Icc (max Q₀ 2) N = Finset.range (N + 1) := by
          ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
        rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
      rw [hsub]
      linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]
    obtain ⟨Q, hQ2, hQ_lt⟩ := htail_small
    obtain ⟨q, hq_ge, hq_gt⟩ := htail (2 * Q)
    have hblock_sub : Finset.Icc (q / 2 + 1) q ⊆ Finset.Icc Q q := by
      intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
    have hterm_ge : ∀ n ∈ Finset.Icc (q / 2 + 1) q, 1 / (4 * ((q : ℝ) + 1)) ≤ cap ψ n := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      unfold cap
      refine le_min (hq_gt.le.trans (hanti hn.2)) ?_
      have hn_le : (n : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hn.2
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hsum_ge : 1 / 16 ≤ ∑ n ∈ Finset.Icc Q q, cap ψ n := by
      calc (1 / 16 : ℝ)
          ≤ ((Finset.Icc (q / 2 + 1) q).card : ℝ) * (1 / (4 * ((q : ℝ) + 1))) := by
            rw [Nat.card_Icc]
            have hcard : q / 2 ≤ q + 1 - (q / 2 + 1) := by omega
            have hcard_r : (q : ℝ) / 2 - 1 / 2 ≤ ((q + 1 - (q / 2 + 1) : ℕ) : ℝ) := by
              have : q ≤ 2 * (q + 1 - (q / 2 + 1)) := by omega
              have h' : (q : ℝ) ≤ 2 * ((q + 1 - (q / 2 + 1) : ℕ) : ℝ) := by exact_mod_cast this
              linarith
            have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 4 ≤ q)
            have hden : 0 < 4 * ((q : ℝ) + 1) := by positivity
            rw [mul_one_div, le_div_iff₀ hden]
            linarith
        _ = ∑ _n ∈ Finset.Icc (q / 2 + 1) q, (1 / (4 * ((q : ℝ) + 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.Icc (q / 2 + 1) q, cap ψ n := Finset.sum_le_sum hterm_ge
        _ ≤ ∑ n ∈ Finset.Icc Q q, cap ψ n :=
            Finset.sum_le_sum_of_subset_of_nonneg hblock_sub fun n _ _ => (cap_pos hpos n).le
    linarith [hQ_lt q (by omega)]

/-! ### Part 2: Totient lower bound and Abel summation -/

lemma sum_totient_div_ge (k : ℕ) :
    (k : ℝ) / 2 ≤ ∑ d ∈ Finset.Icc 1 k, (Nat.totient d : ℝ) / (d : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hnat : ∑ n ∈ Finset.Icc 1 k, n = ∑ d ∈ Finset.Icc 1 k, Nat.totient d * (k / d) := by
    have h1 : ∑ n ∈ Finset.Icc 1 k, n =
        ∑ n ∈ Finset.Icc 1 k, ∑ d ∈ Finset.Icc 1 k, if d ∣ n then Nat.totient d else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hdiv_eq : (Finset.Icc 1 k).filter (· ∣ n) = n.divisors := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hd1, _⟩, hdn⟩; exact ⟨hdn, by omega⟩
        · rintro ⟨hdn, hn0⟩
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
          exact ⟨⟨hd_pos, hd_le.trans hn.2⟩, hdn⟩
      rw [← Finset.sum_filter, hdiv_eq, Nat.sum_totient]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have hbij : ((Finset.Icc 1 k).filter (d ∣ ·)).card = (Finset.Icc 1 (k / d)).card := by
      refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        rw [Finset.mem_Icc]
        exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd.1, Nat.div_le_div_right hn.1.2⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        rw [Finset.mem_filter] at hn₁ hn₂
        have h1' := Nat.mul_div_cancel' hn₁.2
        have h2' := Nat.mul_div_cancel' hn₂.2
        rw [← h1', ← h2', heq]
      · intro m hm
        rw [Finset.mem_Icc] at hm
        refine ⟨d * m, ?_, Nat.mul_div_cancel_left m hd.1⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by nlinarith [hd.1, hm.1], ?_⟩, dvd_mul_right d m⟩
        exact (Nat.mul_le_mul_left d hm.2).trans (Nat.mul_div_le k d)
    rw [hbij, Nat.card_Icc]; exact Nat.add_sub_cancel (k / d) 1
  have hsum_id : k * (k + 1) ≤ 2 * ∑ n ∈ Finset.Icc 1 k, n := by
    have hrange : ∑ n ∈ Finset.range (k + 1), n = ∑ n ∈ Finset.Icc 1 k, n := by
      have : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [this, Finset.sum_insert (by simp), zero_add]
    rw [← hrange]
    have htri := Finset.sum_range_id_mul_two (k + 1)
    rw [Nat.add_sub_cancel] at htri
    have hcomm : (k + 1) * k = k * (k + 1) := mul_comm _ _
    linarith
  have hreal : (k : ℝ) * ((k : ℝ) + 1) / 2 ≤
      (k : ℝ) * ∑ d ∈ Finset.Icc 1 k, (Nat.totient d : ℝ) / (d : ℝ) := by
    have h1 : ((k * (k + 1) : ℕ) : ℝ) ≤ 2 * ((∑ d ∈ Finset.Icc 1 k, Nat.totient d * (k / d) : ℕ) : ℝ) := by
      rw [← hnat]; exact_mod_cast hsum_id
    have h2 : ((∑ d ∈ Finset.Icc 1 k, Nat.totient d * (k / d) : ℕ) : ℝ) ≤
        (k : ℝ) * ∑ d ∈ Finset.Icc 1 k, (Nat.totient d : ℝ) / (d : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      rw [Finset.mem_Icc] at hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.1
      have hdiv_le : ((k / d : ℕ) : ℝ) ≤ (k : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        exact_mod_cast Nat.div_mul_le_self k d
      calc ((Nat.totient d * (k / d) : ℕ) : ℝ)
          = (Nat.totient d : ℝ) * ((k / d : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (Nat.totient d : ℝ) * ((k : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
        _ = (k : ℝ) * ((Nat.totient d : ℝ) / (d : ℝ)) := by ring
    have h2' : 2 * ((∑ d ∈ Finset.Icc 1 k, Nat.totient d * (k / d) : ℕ) : ℝ) ≤
        2 * ((k : ℝ) * ∑ d ∈ Finset.Icc 1 k, (Nat.totient d : ℝ) / (d : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    push_cast at h1 h2'
    linarith
  have h3 : ((k : ℝ) + 1) / 2 ≤ ∑ d ∈ Finset.Icc 1 k, (Nat.totient d : ℝ) / (d : ℝ) := by
    nlinarith
  linarith

lemma abel_totient_lower {u : ℕ → ℝ} (hu_nonneg : ∀ n, 0 ≤ u n) (hu_anti : Antitone u) (N : ℕ) :
    (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc 1 N, u q ≤
      ∑ q ∈ Finset.Icc 1 N, ((Nat.totient q : ℝ) / (q : ℝ)) * u q := by
  let S : ℕ → ℝ := fun k => ∑ q ∈ Finset.Icc 1 k, ((Nat.totient q : ℝ) / (q : ℝ) - 1 / 2)
  have hS_nonneg : ∀ k : ℕ, 0 ≤ S k := by
    intro k
    dsimp only [S]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hk : (k + 1 - 1 : ℕ) = k := by omega
    rw [hk]
    linarith [sum_totient_div_ge k]
  have htel : ∀ n : ℕ,
      ∑ q ∈ Finset.Icc 1 n, ((Nat.totient q : ℝ) / (q : ℝ) - 1 / 2) * u q =
        S n * u n + ∑ k ∈ Finset.Icc 1 (n - 1), S k * (u k - u (k + 1)) := by
    intro n
    induction n with
    | zero => simp [S]
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [S]
      · have hIcc_succ : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
        have hS_step : S (m + 1) = S m + ((Nat.totient (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 / 2) := by
          dsimp only [S]; rw [hIcc_succ, Finset.sum_insert hnotmem]; ring
        have hIcc_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem_m : m ∉ Finset.Icc 1 (m - 1) := by
          rw [Finset.mem_Icc]; omega
        rw [hIcc_succ, Finset.sum_insert hnotmem, ih]
        simp only [Nat.add_sub_cancel]
        rw [hIcc_m, Finset.sum_insert hnotmem_m, hS_step]
        ring
  have hnonneg : 0 ≤ ∑ q ∈ Finset.Icc 1 N, ((Nat.totient q : ℝ) / (q : ℝ) - 1 / 2) * u q := by
    rw [htel N]
    refine add_nonneg (mul_nonneg (hS_nonneg N) (hu_nonneg N)) ?_
    refine Finset.sum_nonneg fun k _ => mul_nonneg (hS_nonneg k) ?_
    exact sub_nonneg.mpr (hu_anti (Nat.le_succ k))
  have hsplit : ∑ q ∈ Finset.Icc 1 N, ((Nat.totient q : ℝ) / (q : ℝ) - 1 / 2) * u q =
      (∑ q ∈ Finset.Icc 1 N, ((Nat.totient q : ℝ) / (q : ℝ)) * u q) -
      (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc 1 N, u q := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  linarith

lemma abel_totient_tail {w : ℕ → ℝ} (hw_nonneg : ∀ n, 0 ≤ w n) (hw_anti : Antitone w)
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    (1 / 2 : ℝ) * (∑ q ∈ Finset.Icc M N, w q) - (M : ℝ) * w M ≤
      ∑ q ∈ Finset.Icc M N, ((Nat.totient q : ℝ) / (q : ℝ)) * w q := by
  let u : ℕ → ℝ := fun q => if q < M then w M else w q
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n => by
    dsimp only [u]; split_ifs <;> exact hw_nonneg _
  have hu_anti : Antitone u := by
    intro a b hab
    by_cases ha : a < M <;> by_cases hb : b < M <;> simp only [u, ha, hb, ↓reduceIte]
    · exact le_rfl
    · exact hw_anti (by omega)
    · omega
    · exact hw_anti hab
  have hbase := abel_totient_lower hu_nonneg hu_anti N
  have hdisj : Disjoint (Finset.Icc 1 (M - 1)) (Finset.Icc M N) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2; omega
  have hunion : Finset.Icc 1 (M - 1) ∪ Finset.Icc M N = Finset.Icc 1 N := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj] at hbase
  have h1 : ∑ q ∈ Finset.Icc M N, u q = ∑ q ∈ Finset.Icc M N, w q :=
    Finset.sum_congr rfl fun q hq => by
      rw [Finset.mem_Icc] at hq; simp [u, not_lt.mpr hq.1]
  have h2 : ∑ q ∈ Finset.Icc M N, ((Nat.totient q : ℝ) / (q : ℝ)) * u q =
      ∑ q ∈ Finset.Icc M N, ((Nat.totient q : ℝ) / (q : ℝ)) * w q :=
    Finset.sum_congr rfl fun q hq => by
      rw [Finset.mem_Icc] at hq; simp [u, not_lt.mpr hq.1]
  have h3 : ∑ q ∈ Finset.Icc 1 (M - 1), ((Nat.totient q : ℝ) / (q : ℝ)) * u q ≤ (M : ℝ) * w M := by
    calc ∑ q ∈ Finset.Icc 1 (M - 1), ((Nat.totient q : ℝ) / (q : ℝ)) * u q
        ≤ ∑ _q ∈ Finset.Icc 1 (M - 1), w M := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [Finset.mem_Icc] at hq
          have hlt : q < M := by omega
          simp only [u, hlt, ↓reduceIte]
          have hle1 : (Nat.totient q : ℝ) / (q : ℝ) ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr hq.1)]
            exact_mod_cast Nat.totient_le q
          nlinarith [hw_nonneg M]
      _ = ((M - 1 : ℕ) : ℝ) * w M := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          congr 1
      _ ≤ (M : ℝ) * w M := by
          have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sub_le M 1)
          nlinarith [hw_nonneg M]
  have h4 : 0 ≤ ∑ q ∈ Finset.Icc 1 (M - 1), u q :=
    Finset.sum_nonneg fun q _ => hu_nonneg q
  rw [h1, h2] at hbase
  linarith

/-! ### Part 3: Coprime approximation sets `A' w q`, exact measure, and pairwise overlap -/

def coprimeSet (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)

lemma card_coprimeSet {q : ℕ} (hq : 2 ≤ q) : (coprimeSet q).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [coprimeSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨ha1, haq⟩, hcop⟩
    refine ⟨?_, hcop.symm⟩
    rcases eq_or_lt_of_le haq with rfl | hlt
    · exfalso; rw [Nat.coprime_self] at hcop; omega
    · exact hlt
  · rintro ⟨hlt, hcop⟩
    refine ⟨⟨?_, hlt.le⟩, hcop.symm⟩
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0; rw [Nat.coprime_zero_right] at hcop; omega

def A' (w : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  ⋃ a ∈ coprimeSet q, Ioo (((a : ℝ) - w q) / (q : ℝ)) (((a : ℝ) + w q) / (q : ℝ))

lemma measurableSet_A' (w : ℕ → ℝ) (q : ℕ) : MeasurableSet (A' w q) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioo

lemma A'_subset_Icc {w : ℕ → ℝ} (_hw_pos : ∀ q, 0 < w q) (hw_lt : ∀ q, w q < 1 / 2)
    {q : ℕ} (hq : 2 ≤ q) : A' w q ⊆ Icc (0 : ℝ) 1 := by
  intro α hα
  simp only [A', mem_iUnion, mem_Ioo] at hα
  obtain ⟨a, ha, hlo, hhi⟩ := hα
  simp only [coprimeSet, Finset.mem_filter, Finset.mem_Icc] at ha
  have ha_lt : a < q := by
    rcases eq_or_lt_of_le ha.1.2 with rfl | hlt
    · exfalso; rw [Nat.coprime_self] at ha; omega
    · exact hlt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1.1
  have haq : (a : ℝ) ≤ (q : ℝ) - 1 := by
    have : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast ha_lt
    linarith
  have hw := hw_lt q
  constructor
  · have : 0 < ((a : ℝ) - w q) / (q : ℝ) := div_pos (by linarith) hq_pos
    linarith
  · have : ((a : ℝ) + w q) / (q : ℝ) < 1 := by
      rw [div_lt_one hq_pos]; linarith
    linarith

lemma A'_subset_approx {w : ℕ → ℝ} {q : ℕ} (hq : 1 ≤ q) {α : ℝ} (hα : α ∈ A' w q) :
    ∃ p : ℤ, |(q : ℝ) * α - (p : ℝ)| < w q := by
  simp only [A', mem_iUnion, mem_Ioo] at hα
  obtain ⟨a, _, hlo, hhi⟩ := hα
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  refine ⟨(a : ℤ), ?_⟩
  rw [div_lt_iff₀ hq_pos] at hlo
  rw [lt_div_iff₀ hq_pos] at hhi
  rw [abs_lt]
  push_cast
  constructor <;> linarith

lemma volume_real_A' {w : ℕ → ℝ} (hw_pos : ∀ q, 0 < w q) (hw_lt : ∀ q, w q < 1 / 2)
    {q : ℕ} (hq : 2 ≤ q) :
    volume.real (A' w q) = 2 * ((Nat.totient q : ℝ) / (q : ℝ)) * w q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hpw : (coprimeSet q : Set ℕ).PairwiseDisjoint
      (fun a => Ioo (((a : ℝ) - w q) / (q : ℝ)) (((a : ℝ) + w q) / (q : ℝ))) := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have h1 : (a₁ : ℝ) - w q < (q : ℝ) * x ∧ (q : ℝ) * x < (a₁ : ℝ) + w q := by
      rw [mem_Ioo] at hx1
      exact ⟨by linarith [(div_lt_iff₀ hq_pos).mp hx1.1], by linarith [(lt_div_iff₀ hq_pos).mp hx1.2]⟩
    have h2 : (a₂ : ℝ) - w q < (q : ℝ) * x ∧ (q : ℝ) * x < (a₂ : ℝ) + w q := by
      rw [mem_Ioo] at hx2
      exact ⟨by linarith [(div_lt_iff₀ hq_pos).mp hx2.1], by linarith [(lt_div_iff₀ hq_pos).mp hx2.2]⟩
    have hw := hw_lt q
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (a₁ : ℝ) + 1 ≤ (a₂ : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (a₂ : ℝ) + 1 ≤ (a₁ : ℝ) := by exact_mod_cast hgt
      linarith
  have hvol : volume (A' w q) =
      ∑ a ∈ coprimeSet q, volume (Ioo (((a : ℝ) - w q) / (q : ℝ)) (((a : ℝ) + w q) / (q : ℝ))) :=
    MeasureTheory.measure_biUnion_finset hpw (fun _ _ => measurableSet_Ioo)
  have hterm : ∀ a ∈ coprimeSet q,
      volume (Ioo (((a : ℝ) - w q) / (q : ℝ)) (((a : ℝ) + w q) / (q : ℝ))) =
        ENNReal.ofReal (2 * w q / (q : ℝ)) := by
    intro a _
    rw [Real.volume_Ioo]
    congr 1; field_simp [hq_pos.ne']; ring
  rw [Measure.real, hvol, Finset.sum_congr rfl hterm, Finset.sum_const, card_coprimeSet hq,
    nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by have := hw_pos q; positivity)]
  ring

lemma volume_real_A'_inter_le {w : ℕ → ℝ} (hw_pos : ∀ q, 0 < w q) (hw_anti : Antitone w)
    {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    volume.real (A' w m ∩ A' w n) ≤ 8 * w m * w n := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let d : ℕ := Nat.gcd m n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n (by omega)
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  let m' : ℕ := m / d
  let n' : ℕ := n / d
  have hm'_mul : d * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hn'_mul : d * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m n)) hd_pos
  have hcop_mn' : Nat.Coprime m' n' := Nat.coprime_div_gcd_div_gcd hd_pos
  let K : ℕ := ⌊2 * (n : ℝ) * w m / (d : ℝ)⌋₊
  -- Good pairs `(a, b) ∈ coprimeSet m ×ˢ coprimeSet n` whose intervals can intersect
  let P : Finset (ℕ × ℕ) := (coprimeSet m ×ˢ coprimeSet n).filter fun ab =>
    |(n : ℝ) * (ab.1 : ℝ) - (m : ℝ) * (ab.2 : ℝ)| < 2 * (n : ℝ) * w m
  have hcov : A' w m ∩ A' w n ⊆ ⋃ ab ∈ P,
      Ioo (((ab.2 : ℝ) - w n) / (n : ℝ)) (((ab.2 : ℝ) + w n) / (n : ℝ)) := by
    intro α ⟨hαm, hαn⟩
    simp only [A', mem_iUnion, mem_Ioo] at hαm hαn
    obtain ⟨a, ha, ham1, ham2⟩ := hαm
    obtain ⟨b, hb, hbn1, hbn2⟩ := hαn
    have hma : |(m : ℝ) * α - (a : ℝ)| < w m := by
      rw [div_lt_iff₀ hm_pos] at ham1; rw [lt_div_iff₀ hm_pos] at ham2
      rw [abs_lt]; constructor <;> linarith
    have hnb : |(n : ℝ) * α - (b : ℝ)| < w n := by
      rw [div_lt_iff₀ hn_pos] at hbn1; rw [lt_div_iff₀ hn_pos] at hbn2
      rw [abs_lt]; constructor <;> linarith
    have hwn_le : w n ≤ w m := hw_anti hmn.le
    have hdiff : |(n : ℝ) * (a : ℝ) - (m : ℝ) * (b : ℝ)| < 2 * (n : ℝ) * w m := by
      have hid : (n : ℝ) * (a : ℝ) - (m : ℝ) * (b : ℝ) =
          (m : ℝ) * ((n : ℝ) * α - (b : ℝ)) - (n : ℝ) * ((m : ℝ) * α - (a : ℝ)) := by ring
      rw [hid]
      calc |(m : ℝ) * ((n : ℝ) * α - (b : ℝ)) - (n : ℝ) * ((m : ℝ) * α - (a : ℝ))|
          ≤ |(m : ℝ) * ((n : ℝ) * α - (b : ℝ))| + |(n : ℝ) * ((m : ℝ) * α - (a : ℝ))| := abs_sub _ _
        _ = (m : ℝ) * |(n : ℝ) * α - (b : ℝ)| + (n : ℝ) * |(m : ℝ) * α - (a : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_pos hm_pos, abs_of_pos hn_pos]
        _ < (m : ℝ) * w n + (n : ℝ) * w m :=
            add_lt_add (mul_lt_mul_of_pos_left hnb hm_pos) (mul_lt_mul_of_pos_left hma hn_pos)
        _ ≤ (n : ℝ) * w m + (n : ℝ) * w m := by
            have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn.le
            nlinarith [hw_pos m, hw_pos n]
        _ = 2 * (n : ℝ) * w m := by ring
    simp only [mem_iUnion, mem_Ioo]
    refine ⟨(a, b), ?_, hbn1, hbn2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hdiff⟩
  -- Bound `#P ≤ 2 * K * d` via injection `(a, b) ↦ ((n*a - m*b) / d, (a - 1) / m')`
  let Tset : Finset ℤ :=
    (Finset.Icc 1 K).image (fun k : ℕ => (k : ℤ)) ∪
    (Finset.Icc 1 K).image (fun k : ℕ => -(k : ℤ))
  have hTset_card : Tset.card ≤ 2 * K := by
    calc Tset.card ≤ ((Finset.Icc 1 K).image (fun k : ℕ => (k : ℤ))).card +
            ((Finset.Icc 1 K).image (fun k : ℕ => -(k : ℤ))).card := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 K).card + (Finset.Icc 1 K).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * K := by rw [Nat.card_Icc]; omega
  let Φ : ℕ × ℕ → ℤ × ℕ := fun ab =>
    (((n : ℤ) * (ab.1 : ℤ) - (m : ℤ) * (ab.2 : ℤ)) / (d : ℤ), (ab.1 - 1) / m')
  have hP_card : P.card ≤ 2 * K * d := by
    calc P.card ≤ (Tset ×ˢ Finset.range d).card := by
          refine Finset.card_le_card_of_injOn Φ ?_ ?_
          · intro ab hab
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab
            obtain ⟨⟨ha, hb⟩, hlt⟩ := hab
            simp only [coprimeSet, Finset.mem_filter, Finset.mem_Icc] at ha hb
            have hne_zero : (n : ℤ) * (ab.1 : ℤ) - (m : ℤ) * (ab.2 : ℤ) ≠ 0 := by
              intro h0
              have heq : n * ab.1 = m * ab.2 := by omega
              have hmdvd : m ∣ n := ha.2.symm.dvd_of_dvd_mul_right ⟨ab.2, heq⟩
              have hndvd : n ∣ m := hb.2.symm.dvd_of_dvd_mul_right ⟨ab.1, heq.symm⟩
              have hmn_eq : m = n := Nat.dvd_antisymm hmdvd hndvd
              omega
            have hd_dvd : (d : ℤ) ∣ (n : ℤ) * (ab.1 : ℤ) - (m : ℤ) * (ab.2 : ℤ) := by
              have h1 : (d : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m n)
              have h2 : (d : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m n)
              exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
            let t : ℤ := ((n : ℤ) * (ab.1 : ℤ) - (m : ℤ) * (ab.2 : ℤ)) / (d : ℤ)
            have ht_mul : (d : ℤ) * t = (n : ℤ) * (ab.1 : ℤ) - (m : ℤ) * (ab.2 : ℤ) :=
              Int.mul_ediv_cancel' hd_dvd
            have ht_ne : t ≠ 0 := by
              intro ht0; rw [ht0, mul_zero] at ht_mul; exact hne_zero ht_mul.symm
            have ht_abs_lt : (t.natAbs : ℝ) < 2 * (n : ℝ) * w m / (d : ℝ) := by
              rw [lt_div_iff₀ hd_pos_r]
              have hcast : ((d : ℤ) * t : ℤ) = (n : ℤ) * (ab.1 : ℤ) - (m : ℤ) * (ab.2 : ℤ) := ht_mul
              have hreal : (t.natAbs : ℝ) * (d : ℝ) = |(n : ℝ) * (ab.1 : ℝ) - (m : ℝ) * (ab.2 : ℝ)| := by
                have h1 : (|(d : ℝ) * (t : ℝ)| : ℝ) = |(n : ℝ) * (ab.1 : ℝ) - (m : ℝ) * (ab.2 : ℝ)| := by
                  have := congrArg (fun x : ℤ => |(x : ℝ)|) hcast
                  simpa using this
                rw [← h1, abs_mul, abs_of_pos hd_pos_r]
                have h2 : (|(t : ℝ)| : ℝ) = (t.natAbs : ℝ) := by
                  rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
                rw [h2, mul_comm]
              linarith
            have ht_le_K : t.natAbs ≤ K :=
              Nat.le_floor (by linarith)
            have ht_pos : 1 ≤ t.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ht_ne)
            have ht_mem : t ∈ Tset := by
              dsimp only [Tset]
              rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
              rcases Int.natAbs_eq t with hpos_t | hneg_t
              · left; exact ⟨t.natAbs, Finset.mem_Icc.mpr ⟨ht_pos, ht_le_K⟩, hpos_t.symm⟩
              · right; exact ⟨t.natAbs, Finset.mem_Icc.mpr ⟨ht_pos, ht_le_K⟩, by omega⟩
            have ha_lt_m : ab.1 < m := by
              rcases eq_or_lt_of_le ha.1.2 with heq | hlt'
              · exfalso; rw [heq, Nat.coprime_self] at ha; omega
              · exact hlt'
            have hq_lt_d : (ab.1 - 1) / m' < d := by
              rw [Nat.div_lt_iff_lt_mul hm'_pos]
              have : ab.1 - 1 < d * m' := by omega
              linarith
            exact Finset.mem_product.mpr ⟨ht_mem, Finset.mem_range.mpr hq_lt_d⟩
          · intro ab₁ hab₁ ab₂ hab₂ hΦ
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab₁ hab₂
            have ha₁ : 1 ≤ ab₁.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hab₁.1.1).1).1
            have ha₂ : 1 ≤ ab₂.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hab₂.1.1).1).1
            have h1 := congrArg Prod.fst hΦ
            have h2 := congrArg Prod.snd hΦ
            dsimp only [Φ] at h1 h2
            have hd_dvd₁ : (d : ℤ) ∣ (n : ℤ) * (ab₁.1 : ℤ) - (m : ℤ) * (ab₁.2 : ℤ) :=
              dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m n)) _)
                (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m n)) _)
            have hd_dvd₂ : (d : ℤ) ∣ (n : ℤ) * (ab₂.1 : ℤ) - (m : ℤ) * (ab₂.2 : ℤ) :=
              dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m n)) _)
                (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m n)) _)
            have hlin : (n : ℤ) * (ab₁.1 : ℤ) - (m : ℤ) * (ab₁.2 : ℤ) =
                (n : ℤ) * (ab₂.1 : ℤ) - (m : ℤ) * (ab₂.2 : ℤ) := by
              rw [← Int.mul_ediv_cancel' hd_dvd₁, ← Int.mul_ediv_cancel' hd_dvd₂, h1]
            have hlin' : (n' : ℤ) * ((ab₁.1 : ℤ) - (ab₂.1 : ℤ)) =
                (m' : ℤ) * ((ab₁.2 : ℤ) - (ab₂.2 : ℤ)) := by
              have hdm : (d : ℤ) * (m' : ℤ) = (m : ℤ) := by exact_mod_cast hm'_mul
              have hdn : (d : ℤ) * (n' : ℤ) = (n : ℤ) := by exact_mod_cast hn'_mul
              have hd_ne : (d : ℤ) ≠ 0 := by omega
              have hmul : (d : ℤ) * ((n' : ℤ) * ((ab₁.1 : ℤ) - (ab₂.1 : ℤ))) =
                  (d : ℤ) * ((m' : ℤ) * ((ab₁.2 : ℤ) - (ab₂.2 : ℤ))) := by
                rw [← mul_assoc, hdn, ← mul_assoc, hdm]; linarith
              exact mul_left_cancel₀ hd_ne hmul
            have hm'_dvd : (m' : ℤ) ∣ (ab₁.1 : ℤ) - (ab₂.1 : ℤ) := by
              have hcop_z : IsCoprime (m' : ℤ) (n' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_mn'
              exact hcop_z.dvd_of_dvd_mul_left ⟨(ab₁.2 : ℤ) - (ab₂.2 : ℤ), hlin'⟩
            have ha_eq : ab₁.1 = ab₂.1 := by
              obtain ⟨k, hk⟩ := hm'_dvd
              have hk' : ((ab₁.1 - 1 : ℕ) : ℤ) - ((ab₂.1 - 1 : ℕ) : ℤ) = (m' : ℤ) * k := by omega
              have hmod : (ab₁.1 - 1) % m' = (ab₂.1 - 1) % m' := by
                have hmod_z : (((ab₁.1 - 1 : ℕ) : ℤ) % (m' : ℤ)) = (((ab₂.1 - 1 : ℕ) : ℤ) % (m' : ℤ)) := by
                  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hk', Int.mul_emod_right]
                exact_mod_cast hmod_z
              have hsub_eq : ab₁.1 - 1 = ab₂.1 - 1 := by
                rw [← Nat.div_add_mod (ab₁.1 - 1) m', ← Nat.div_add_mod (ab₂.1 - 1) m', h2, hmod]
              omega
            have hb_eq : ab₁.2 = ab₂.2 := by
              rw [ha_eq] at hlin
              have hm_ne : (m : ℤ) ≠ 0 := by omega
              have : (ab₁.2 : ℤ) = (ab₂.2 : ℤ) := by nlinarith
              exact_mod_cast this
            exact Prod.ext ha_eq hb_eq
      _ = Tset.card * d := by rw [Finset.card_product, Finset.card_range]
      _ ≤ 2 * K * d := Nat.mul_le_mul_right d hTset_card
  have hvol_le : volume (A' w m ∩ A' w n) ≤
      (P.card : ENNReal) * ENNReal.ofReal (2 * w n / (n : ℝ)) := by
    calc volume (A' w m ∩ A' w n)
        ≤ volume (⋃ ab ∈ P, Ioo (((ab.2 : ℝ) - w n) / (n : ℝ)) (((ab.2 : ℝ) + w n) / (n : ℝ))) :=
          MeasureTheory.measure_mono hcov
      _ ≤ ∑ ab ∈ P, volume (Ioo (((ab.2 : ℝ) - w n) / (n : ℝ)) (((ab.2 : ℝ) + w n) / (n : ℝ))) :=
          MeasureTheory.measure_biUnion_finset_le P _
      _ = ∑ _ab ∈ P, ENNReal.ofReal (2 * w n / (n : ℝ)) := by
          refine Finset.sum_congr rfl fun ab _ => ?_
          rw [Real.volume_Ioo]; congr 1; field_simp [hn_pos.ne']; ring
      _ = (P.card : ENNReal) * ENNReal.ofReal (2 * w n / (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hfin : (P.card : ENNReal) * ENNReal.ofReal (2 * w n / (n : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hreal_le : volume.real (A' w m ∩ A' w n) ≤ (P.card : ℝ) * (2 * w n / (n : ℝ)) := by
    rw [Measure.real]
    have hwn := hw_pos n
    have := ENNReal.toReal_mono hfin hvol_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
  have hK_le : (K : ℝ) ≤ 2 * (n : ℝ) * w m / (d : ℝ) :=
    Nat.floor_le (by have := hw_pos m; positivity)
  have hP_le_r : (P.card : ℝ) ≤ 4 * (n : ℝ) * w m := by
    have h1 : (P.card : ℝ) ≤ 2 * (K : ℝ) * (d : ℝ) := by exact_mod_cast hP_card
    calc (P.card : ℝ) ≤ 2 * (K : ℝ) * (d : ℝ) := h1
      _ ≤ 2 * (2 * (n : ℝ) * w m / (d : ℝ)) * (d : ℝ) := by gcongr
      _ = 4 * (n : ℝ) * w m := by field_simp [hd_pos_r.ne']; ring
  calc volume.real (A' w m ∩ A' w n)
      ≤ (P.card : ℝ) * (2 * w n / (n : ℝ)) := hreal_le
    _ ≤ (4 * (n : ℝ) * w m) * (2 * w n / (n : ℝ)) := by
        have := hw_pos n
        exact mul_le_mul_of_nonneg_right hP_le_r (by positivity)
    _ = 8 * w m * w n := by field_simp [hn_pos.ne']; ring

/-! ### Part 4: Paley-Zygmund lower bound `volume (W w ∩ [0, 1]) ≥ 1 / 36` -/

lemma paley_zygmund_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (A : ι → Set ℝ)
    (hmeas : ∀ i ∈ s, MeasurableSet (A i)) (hsub : ∀ i ∈ s, A i ⊆ Icc (0 : ℝ) 1) :
    (∑ i ∈ s, volume.real (A i)) ^ 2 ≤
      volume.real (⋃ i ∈ s, A i) *
        (∑ i ∈ s, volume.real (A i) +
          ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then volume.real (A i ∩ A j) else 0) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  let E : Set ℝ := ⋃ i ∈ s, A i
  have hE_meas : MeasurableSet E := Finset.measurableSet_biUnion s hmeas
  have hE_sub : E ⊆ Icc (0 : ℝ) 1 := by
    intro x hx; simp only [E, mem_iUnion] at hx; obtain ⟨i, hi, hxi⟩ := hx; exact hsub i hi hxi
  let S : ℝ → ℝ := fun x => ∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ)) x
  let fE : ℝ → ℝ := E.indicator (fun _ => (1 : ℝ))
  have hvol_eq : ∀ B : Set ℝ, B ⊆ Icc (0 : ℝ) 1 → μ.real B = volume.real B := by
    intro B hB
    simp only [Measure.real, μ, Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_left.mpr hB]
  have hint_ind : ∀ B : Set ℝ, MeasurableSet B → B ⊆ Icc (0 : ℝ) 1 →
      Integrable (B.indicator (fun _ => (1 : ℝ))) μ ∧
      ∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂μ = volume.real B := by
    intro B hBm hBs
    refine ⟨(integrable_const (1 : ℝ)).indicator hBm, ?_⟩
    rw [MeasureTheory.integral_indicator_const _ hBm, smul_eq_mul, mul_one, hvol_eq B hBs]
  have hS_int : Integrable S μ :=
    integrable_finsetSum s fun i hi => (hint_ind (A i) (hmeas i hi) (hsub i hi)).1
  have hfE_int : Integrable fE μ := (hint_ind E hE_meas hE_sub).1
  have hS_eq : ∫ x, S x ∂μ = ∑ i ∈ s, volume.real (A i) := by
    rw [MeasureTheory.integral_finsetSum s fun i hi => (hint_ind (A i) (hmeas i hi) (hsub i hi)).1]
    exact Finset.sum_congr rfl fun i hi => (hint_ind (A i) (hmeas i hi) (hsub i hi)).2
  have hfE_eq : ∫ x, fE x ∂μ = volume.real E := (hint_ind E hE_meas hE_sub).2
  have hS2_eq_sum : ∀ x : ℝ, S x ^ 2 =
      ∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ)) x +
      ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then (A i ∩ A j).indicator (fun _ => (1 : ℝ)) x else 0 := by
    intro x
    have hind_mul : ∀ i j : ι,
        (A i).indicator (fun _ => (1 : ℝ)) x * (A j).indicator (fun _ => (1 : ℝ)) x =
        (A i ∩ A j).indicator (fun _ => (1 : ℝ)) x := by
      intro i j; by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [hi, hj]
    calc S x ^ 2 = S x * S x := sq _
      _ = ∑ i ∈ s, ∑ j ∈ s, (A i).indicator (fun _ => (1 : ℝ)) x * (A j).indicator (fun _ => (1 : ℝ)) x := by
          dsimp only [S]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).indicator (fun _ => (1 : ℝ)) x := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hind_mul i j
      _ = ∑ i ∈ s, ((A i).indicator (fun _ => (1 : ℝ)) x +
            ∑ j ∈ s, if i ≠ j then (A i ∩ A j).indicator (fun _ => (1 : ℝ)) x else 0) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Finset.add_sum_erase _ _ hi, Set.inter_self]
          congr 1
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j; simp [Finset.mem_erase, ne_comm, and_comm]
      _ = _ := Finset.sum_add_distrib
  have hS2_int : Integrable (fun x => S x ^ 2) μ := by
    simp_rw [hS2_eq_sum]
    refine hS_int.add (integrable_finsetSum s fun i hi => integrable_finsetSum s fun j hj => ?_)
    split_ifs
    · exact (hint_ind (A i ∩ A j) ((hmeas i hi).inter (hmeas j hj))
        (Set.inter_subset_left.trans (hsub i hi))).1
    · exact integrable_zero _ _ _
  have hS2_val : ∫ x, S x ^ 2 ∂μ =
      ∑ i ∈ s, volume.real (A i) +
      ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then volume.real (A i ∩ A j) else 0 := by
    simp_rw [hS2_eq_sum]
    have h2int : Integrable (fun x => ∑ i ∈ s, ∑ j ∈ s,
        if i ≠ j then (A i ∩ A j).indicator (fun _ => (1 : ℝ)) x else 0) μ :=
      integrable_finsetSum s fun i hi => integrable_finsetSum s fun j hj => by
        split_ifs
        · exact (hint_ind _ ((hmeas i hi).inter (hmeas j hj)) (Set.inter_subset_left.trans (hsub i hi))).1
        · exact integrable_zero _ _ _
    rw [MeasureTheory.integral_add hS_int h2int, hS_eq]
    congr 1
    rw [MeasureTheory.integral_finsetSum s fun i hi => integrable_finsetSum s fun j hj => by
      split_ifs
      · exact (hint_ind _ ((hmeas i hi).inter (hmeas j hj)) (Set.inter_subset_left.trans (hsub i hi))).1
      · exact integrable_zero _ _ _]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [MeasureTheory.integral_finsetSum s fun j hj => by
      split_ifs
      · exact (hint_ind _ ((hmeas i hi).inter (hmeas j hj)) (Set.inter_subset_left.trans (hsub i hi))).1
      · exact integrable_zero _ _ _]
    refine Finset.sum_congr rfl fun j hj => ?_
    split_ifs
    · exact (hint_ind _ ((hmeas i hi).inter (hmeas j hj)) (Set.inter_subset_left.trans (hsub i hi))).2
    · simp
  -- Cauchy-Schwarz: `0 ≤ ∫ (a * S - b * fE)^2` with `a = ∫ fE`, `b = ∫ S`
  have hSfE : ∀ x : ℝ, S x * fE x = S x := by
    intro x
    by_cases hx : x ∈ E
    · simp [fE, hx]
    · have hS0 : S x = 0 := by
        dsimp only [S]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hni : x ∉ A i := fun h => hx (by simp only [E, mem_iUnion]; exact ⟨i, hi, h⟩)
        simp [hni]
      simp [hS0]
  have hfE2 : ∀ x : ℝ, fE x ^ 2 = fE x := by
    intro x; by_cases hx : x ∈ E <;> simp [fE, hx]
  let a : ℝ := volume.real E
  let b : ℝ := ∑ i ∈ s, volume.real (A i)
  have hexpand : ∀ x : ℝ, (a * S x - b * fE x) ^ 2 =
      a ^ 2 * S x ^ 2 - (2 * a * b) * S x + b ^ 2 * fE x := by
    intro x
    calc (a * S x - b * fE x) ^ 2
        = a ^ 2 * S x ^ 2 - 2 * a * b * (S x * fE x) + b ^ 2 * fE x ^ 2 := by ring
      _ = a ^ 2 * S x ^ 2 - (2 * a * b) * S x + b ^ 2 * fE x := by rw [hSfE, hfE2]
  have hnonneg : 0 ≤ ∫ x, (a * S x - b * fE x) ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg fun x => sq_nonneg _
  have hint_expand : (∫ x, (a * S x - b * fE x) ^ 2 ∂μ) =
      a ^ 2 * (∫ x, S x ^ 2 ∂μ) - (2 * a * b) * (∫ x, S x ∂μ) + b ^ 2 * (∫ x, fE x ∂μ) := by
    simp_rw [hexpand]
    have h1 : Integrable (fun x => a ^ 2 * S x ^ 2 - (2 * a * b) * S x) μ :=
      (hS2_int.const_mul (a ^ 2)).sub (hS_int.const_mul (2 * a * b))
    rw [MeasureTheory.integral_add h1 (hfE_int.const_mul (b ^ 2)),
      MeasureTheory.integral_sub (hS2_int.const_mul (a ^ 2)) (hS_int.const_mul (2 * a * b)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [hint_expand, hS_eq, hfE_eq, hS2_val] at hnonneg
  rcases eq_or_lt_of_le (MeasureTheory.measureReal_nonneg (μ := volume) (s := E)) with ha0 | ha_pos
  · have hb0 : b = 0 := by
      have hle : b ≤ ∑ _i ∈ s, volume.real E :=
        Finset.sum_le_sum fun i hi => by
          refine MeasureTheory.measureReal_mono ?_ (ne_top_of_le_ne_top
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (MeasureTheory.measure_mono hE_sub))
          intro x hx; simp only [E, mem_iUnion]; exact ⟨i, hi, hx⟩
      have h0 : ∑ _i ∈ s, volume.real E = 0 := by simp [← ha0]
      have hbn : 0 ≤ b := Finset.sum_nonneg fun _ _ => MeasureTheory.measureReal_nonneg
      linarith
    have hnonneg_sum : 0 ≤ ∑ i ∈ s, volume.real (A i) +
        ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then volume.real (A i ∩ A j) else 0 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => MeasureTheory.measureReal_nonneg)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs <;> [exact MeasureTheory.measureReal_nonneg; exact le_rfl])
    change b ^ 2 ≤ volume.real E * _
    rw [hb0, sq, mul_zero]
    exact mul_nonneg MeasureTheory.measureReal_nonneg hnonneg_sum
  · nlinarith

/-- Core positive-measure theorem: for any positive, antitone, non-summable `ψ`,
`volume (W ψ ∩ [0, 1]) ≥ 1 / 36`. -/
lemma volume_W_inter_Icc_ge {ψ : ℕ → ℝ} (hpos : ∀ q, 0 < ψ q) (hanti : Antitone ψ)
    (hdiv : ¬ Summable ψ) :
    ENNReal.ofReal (1 / 36 : ℝ) ≤ volume (W ψ ∩ Icc (0 : ℝ) 1) := by
  let w : ℕ → ℝ := cap ψ
  have hw_pos : ∀ q, 0 < w q := cap_pos hpos
  have hw_nonneg : ∀ q, 0 ≤ w q := fun q => (hw_pos q).le
  have hw_anti : Antitone w := cap_antitone hanti
  have hw_lt : ∀ q, w q < 1 / 2 := cap_lt_half ψ
  have hw_div : ¬ Summable w := cap_not_summable hpos hanti hdiv
  -- Show for every `M ≥ 2`, `volume (⋃ q ≥ M, A' w q) ≥ 1 / 36`
  have htail_ge : ∀ M : ℕ, 2 ≤ M →
      ENNReal.ofReal (1 / 36 : ℝ) ≤ volume (⋃ (q : ℕ) (_ : M ≤ q), A' w q) := by
    intro M hM
    -- Show partial sums `∑_{q ∈ Icc M N} w q` grow arbitrarily large
    have hsum_unbdd : ∀ B : ℝ, ∃ N : ℕ, M ≤ N ∧ B ≤ ∑ q ∈ Finset.Icc M N, w q := by
      intro B
      by_contra hbdd
      push Not at hbdd
      have hsum_shift : Summable (fun k : ℕ => w (k + M)) := by
        refine summable_of_sum_range_le (c := max B 0) (fun k => hw_nonneg _) fun n => ?_
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · have heq : ∑ k ∈ Finset.range n, w (k + M) = ∑ q ∈ Finset.Icc M (n + M - 1), w q := by
            refine Finset.sum_bij (fun k _ => k + M) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
            · intro a _ b _ h; omega
            · intro q hq; rw [Finset.mem_Icc] at hq
              exact ⟨q - M, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
          rw [heq]
          exact (hbdd (n + M - 1) (by omega)).le.trans (le_max_left _ _)
      exact hw_div ((summable_nat_add_iff M).mp hsum_shift)
    -- Show `1 / 36 - ε ≤ volume.real (⋃ q ≥ M, A' w q)` for every `ε > 0`
    have hU_sub : (⋃ (q : ℕ) (_ : M ≤ q), A' w q) ⊆ Icc (0 : ℝ) 1 := by
      intro x hx; simp only [mem_iUnion] at hx; obtain ⟨q, hq, hxq⟩ := hx
      exact A'_subset_Icc hw_pos hw_lt (by omega) hxq
    have hU_fin : volume (⋃ (q : ℕ) (_ : M ≤ q), A' w q) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (MeasureTheory.measure_mono hU_sub)
    suffices hreal : (1 / 36 : ℝ) ≤ volume.real (⋃ (q : ℕ) (_ : M ≤ q), A' w q) by
      rw [← ENNReal.ofReal_toReal hU_fin]
      exact ENNReal.ofReal_le_ofReal hreal
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let B : ℝ := max (12 * (M : ℝ) * w M + 1) (1 / ε + 1)
    obtain ⟨N, hMN, hSN_ge⟩ := hsum_unbdd B
    let s : Finset ℕ := Finset.Icc M N
    let S : ℝ := ∑ q ∈ s, w q
    have hS_pos : 0 < S := by
      have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_right _ _)
      linarith
    have h1_le_S : 1 ≤ S := by
      have h1 : 1 ≤ B := le_trans (by linarith [div_pos zero_lt_one hε] : (1 : ℝ) ≤ 1 / ε + 1) (le_max_right _ _)
      linarith
    have hM_small : (M : ℝ) * w M ≤ S / 12 := by
      have h1 : 12 * (M : ℝ) * w M ≤ B := le_trans (by linarith) (le_max_left _ _)
      linarith
    have hinv_small : 1 / S ≤ ε := by
      have h1 : 1 / ε ≤ S := le_trans (le_trans (by linarith) (le_max_right _ _)) hSN_ge
      rw [div_le_iff₀ hS_pos]
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    -- Apply Paley-Zygmund to `s = Icc M N`
    have hpz := paley_zygmund_finset s (A' w)
      (fun q _ => measurableSet_A' w q)
      (fun q hq => A'_subset_Icc hw_pos hw_lt (by rw [Finset.mem_Icc] at hq; omega))
    -- Lower bound on numerator: `∑ μ_q ≥ (5/6) * S`
    have hsum_mu_ge : (5 / 6 : ℝ) * S ≤ ∑ q ∈ s, volume.real (A' w q) := by
      have hvol_eq : ∑ q ∈ s, volume.real (A' w q) =
          2 * ∑ q ∈ s, ((Nat.totient q : ℝ) / (q : ℝ)) * w q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [volume_real_A' hw_pos hw_lt (by rw [Finset.mem_Icc] at hq; omega)]; ring
      rw [hvol_eq]
      have habel := abel_totient_tail hw_nonneg hw_anti hM hMN
      linarith
    -- Upper bound on `∑ μ_q ≤ 2 * S`
    have hsum_mu_le : ∑ q ∈ s, volume.real (A' w q) ≤ 2 * S := by
      calc ∑ q ∈ s, volume.real (A' w q)
          = ∑ q ∈ s, 2 * ((Nat.totient q : ℝ) / (q : ℝ)) * w q :=
            Finset.sum_congr rfl fun q hq => volume_real_A' hw_pos hw_lt (by rw [Finset.mem_Icc] at hq; omega)
        _ ≤ ∑ q ∈ s, 2 * w q := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq1 : 0 < q := by rw [Finset.mem_Icc] at hq; omega
            have hle1 : (Nat.totient q : ℝ) / (q : ℝ) ≤ 1 := by
              rw [div_le_one (Nat.cast_pos.mpr hq1)]; exact_mod_cast Nat.totient_le q
            nlinarith [hw_pos q]
        _ = 2 * S := by rw [← Finset.mul_sum]
    -- Upper bound on pairwise sum `≤ 8 * S^2`
    have hpair_le : ∑ i ∈ s, ∑ j ∈ s, (if i ≠ j then volume.real (A' w i ∩ A' w j) else 0) ≤
        8 * S ^ 2 := by
      calc ∑ i ∈ s, ∑ j ∈ s, (if i ≠ j then volume.real (A' w i ∩ A' w j) else 0)
          ≤ ∑ i ∈ s, ∑ j ∈ s, 8 * w i * w j := by
            refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
            split_ifs with hij
            · rcases lt_or_gt_of_ne hij with hlt | hgt
              · exact volume_real_A'_inter_le hw_pos hw_anti (by rw [Finset.mem_Icc] at hi; omega) hlt
              · rw [Set.inter_comm]
                have := volume_real_A'_inter_le hw_pos hw_anti (by rw [Finset.mem_Icc] at hj; omega) hgt
                linarith
            · have h1 := hw_pos i; have h2 := hw_pos j; positivity
        _ = 8 * S ^ 2 := by
            calc ∑ i ∈ s, ∑ j ∈ s, 8 * w i * w j
                = ∑ i ∈ s, (8 * w i) * ∑ j ∈ s, w j :=
                  Finset.sum_congr rfl fun i _ => (Finset.mul_sum s _ _).symm
              _ = (∑ i ∈ s, 8 * w i) * ∑ j ∈ s, w j := (Finset.sum_mul s _ _).symm
              _ = 8 * (∑ i ∈ s, w i) * ∑ j ∈ s, w j := by rw [← Finset.mul_sum]
              _ = 8 * S ^ 2 := by ring
    have hE_le_U : volume.real (⋃ q ∈ s, A' w q) ≤ volume.real (⋃ (q : ℕ) (_ : M ≤ q), A' w q) := by
      refine MeasureTheory.measureReal_mono ?_ hU_fin
      intro x hx; simp only [mem_iUnion] at hx ⊢
      obtain ⟨q, hq, hxq⟩ := hx
      exact ⟨q, (Finset.mem_Icc.mp hq).1, hxq⟩
    have hdenom_pos : 0 < 2 * S + 8 * S ^ 2 := by positivity
    have hnum_ge : (25 / 36 : ℝ) * S ^ 2 ≤ (∑ q ∈ s, volume.real (A' w q)) ^ 2 := by
      nlinarith
    have hdenom_le : (∑ q ∈ s, volume.real (A' w q) +
        ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then volume.real (A' w i ∩ A' w j) else 0) ≤
        2 * S + 8 * S ^ 2 := by linarith
    have hprod : (25 / 36 : ℝ) * S ^ 2 ≤
        volume.real (⋃ (q : ℕ) (_ : M ≤ q), A' w q) * (2 * S + 8 * S ^ 2) := by
      calc (25 / 36 : ℝ) * S ^ 2
          ≤ (∑ q ∈ s, volume.real (A' w q)) ^ 2 := hnum_ge
        _ ≤ volume.real (⋃ q ∈ s, A' w q) *
            (∑ q ∈ s, volume.real (A' w q) +
              ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then volume.real (A' w i ∩ A' w j) else 0) := hpz
        _ ≤ volume.real (⋃ (q : ℕ) (_ : M ≤ q), A' w q) * (2 * S + 8 * S ^ 2) := by
            have hnonneg_sum : 0 ≤ ∑ q ∈ s, volume.real (A' w q) +
                ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then volume.real (A' w i ∩ A' w j) else 0 := by
              refine add_nonneg (Finset.sum_nonneg fun _ _ => MeasureTheory.measureReal_nonneg)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
                  split_ifs <;> [exact MeasureTheory.measureReal_nonneg; exact le_rfl])
            exact mul_le_mul hE_le_U hdenom_le hnonneg_sum MeasureTheory.measureReal_nonneg
    -- `(25/36) S^2 / (8 S^2 + 2 S) = (25/288) / (1 + 1/(4S)) ≥ 1/36` already for `S ≥ 1`!!
    -- Check: `1/36 * (8 S^2 + 2 S) = (8/36) S^2 + (2/36) S ≤ (10/36) S^2 < (25/36) S^2` for `S ≥ 1`!
    have hclean : (1 / 36 : ℝ) * (2 * S + 8 * S ^ 2) ≤ (25 / 36 : ℝ) * S ^ 2 := by
      nlinarith
    have hvol_ge : (1 / 36 : ℝ) ≤ volume.real (⋃ (q : ℕ) (_ : M ≤ q), A' w q) := by
      nlinarith
    linarith
  -- Intersect over `M ≥ 2` using continuity from above on `[0, 1]`
  let U : ℕ → Set ℝ := fun M => ⋃ (q : ℕ) (_ : M + 2 ≤ q), A' w q
  have hU_meas : ∀ M, MeasurableSet (U M) := fun M =>
    MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => measurableSet_A' w q
  have hU_anti : Antitone U := by
    intro a b hab x hx
    simp only [U, mem_iUnion] at hx ⊢
    obtain ⟨q, hq, hxq⟩ := hx
    exact ⟨q, by omega, hxq⟩
  have hU0_fin : volume (U 0) ≠ ⊤ := by
    have hsub : U 0 ⊆ Icc (0 : ℝ) 1 := by
      intro x hx; simp only [U, mem_iUnion] at hx; obtain ⟨q, hq, hxq⟩ := hx
      exact A'_subset_Icc hw_pos hw_lt (by omega) hxq
    exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (MeasureTheory.measure_mono hsub)
  have hInter_sub : (⋂ M : ℕ, U M) ⊆ W ψ ∩ Icc (0 : ℝ) 1 := by
    intro α hα
    simp only [mem_iInter, U, mem_iUnion] at hα
    constructor
    · intro start
      obtain ⟨q, hq, hxq⟩ := hα start
      obtain ⟨p, hp⟩ := A'_subset_approx (by omega) hxq
      exact ⟨q, by omega, p, lt_of_lt_of_le hp (cap_le ψ q)⟩
    · obtain ⟨q, hq, hxq⟩ := hα 0
      exact A'_subset_Icc hw_pos hw_lt (by omega) hxq
  have hInter_vol : volume (⋂ M : ℕ, U M) = ⨅ M : ℕ, volume (U M) :=
    hU_anti.measure_iInter (fun M => (hU_meas M).nullMeasurableSet) ⟨0, hU0_fin⟩
  calc ENNReal.ofReal (1 / 36 : ℝ)
      ≤ ⨅ M : ℕ, volume (U M) := le_iInf fun M => htail_ge (M + 2) (by omega)
    _ = volume (⋂ M : ℕ, U M) := hInter_vol.symm
    _ ≤ volume (W ψ ∩ Icc (0 : ℝ) 1) := MeasureTheory.measure_mono hInter_sub

/-! ### Part 5: Scaling by `1 / m` + Lebesgue density theorem → full measure -/

lemma volume_W_inter_grid_ge {ψ : ℕ → ℝ} (hpos : ∀ q, 0 < ψ q) (hanti : Antitone ψ)
    (hdiv : ¬ Summable ψ) (m : ℕ) (hm : 0 < m) (j : ℤ) :
    ENNReal.ofReal (1 / (36 * (m : ℝ))) ≤
      volume (W ψ ∩ Icc ((j : ℝ) / (m : ℝ)) (((j : ℝ) + 1) / (m : ℝ))) := by
  let ψm : ℕ → ℝ := fun q => ψ (m * q)
  have hψm_pos : ∀ q, 0 < ψm q := fun q => hpos (m * q)
  have hψm_anti : Antitone ψm := fun a b hab => hanti (Nat.mul_le_mul_left m hab)
  have hψm_div : ¬ Summable ψm :=
    OMA.R_mo_508456_R1.stride_diverges ψ (fun q => (hpos q).le) hanti hdiv m hm
  have hbase : ENNReal.ofReal (1 / 36 : ℝ) ≤ volume (W ψm ∩ Icc (0 : ℝ) 1) :=
    volume_W_inter_Icc_ge hψm_pos hψm_anti hψm_div
  -- Map `f : x ↦ (x + j) / m` sends `W ψm ∩ [0, 1]` into `W ψ ∩ [j/m, (j+1)/m]`
  let T : ℝ → ℝ := fun x => ((m : ℝ)⁻¹) * x + (j : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hT_sub : T '' (W ψm ∩ Icc (0 : ℝ) 1) ⊆
      W ψ ∩ Icc ((j : ℝ) / (m : ℝ)) (((j : ℝ) + 1) / (m : ℝ)) := by
    rintro _ ⟨x, ⟨hxW, hx0, hx1⟩, rfl⟩
    constructor
    · intro start
      obtain ⟨q, hq, p, hp⟩ := hxW start
      refine ⟨m * q, le_trans hq (Nat.le_mul_of_pos_left q hm), p + (q : ℤ) * j, ?_⟩
      have heq : ((m * q : ℕ) : ℝ) * T x - ((p + (q : ℤ) * j : ℤ) : ℝ) = (q : ℝ) * x - (p : ℝ) := by
        dsimp only [T]; push_cast; field_simp [hm_pos.ne']; ring
      rw [heq]
      exact hp
    · dsimp only [T]
      constructor
      · have : 0 ≤ (m : ℝ)⁻¹ * x := mul_nonneg (inv_nonneg.mpr hm_pos.le) hx0
        linarith
      · have : (m : ℝ)⁻¹ * x ≤ (m : ℝ)⁻¹ := by
          simpa using mul_le_mul_of_nonneg_left hx1 (inv_nonneg.mpr hm_pos.le)
        have h1 : (m : ℝ)⁻¹ + (j : ℝ) / (m : ℝ) = ((j : ℝ) + 1) / (m : ℝ) := by
          field_simp [hm_pos.ne']; ring
        linarith
  have hvol_T : volume (T '' (W ψm ∩ Icc (0 : ℝ) 1)) =
      ENNReal.ofReal |(m : ℝ)⁻¹| * volume (W ψm ∩ Icc (0 : ℝ) 1) := by
    have hcomp : T '' (W ψm ∩ Icc (0 : ℝ) 1) =
        (fun y => y + (j : ℝ) / (m : ℝ)) '' ((fun x => (m : ℝ)⁻¹ * x) '' (W ψm ∩ Icc (0 : ℝ) 1)) := by
      rw [← Set.image_comp]; rfl
    have hmul_eq : (fun x => (m : ℝ)⁻¹ * x) '' (W ψm ∩ Icc (0 : ℝ) 1) =
        (fun y => (m : ℝ) * y) ⁻¹' (W ψm ∩ Icc (0 : ℝ) 1) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [hm_pos.ne'] using hx
      · intro hy
        exact ⟨(m : ℝ) * y, hy, by field_simp [hm_pos.ne']⟩
    rw [hcomp, image_add_right, measure_preimage_add_right, hmul_eq,
      Real.volume_preimage_mul_left hm_pos.ne']
  calc ENNReal.ofReal (1 / (36 * (m : ℝ)))
      = ENNReal.ofReal |(m : ℝ)⁻¹| * ENNReal.ofReal (1 / 36 : ℝ) := by
        rw [abs_of_pos (inv_pos.mpr hm_pos), ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le)]
        congr 1; field_simp [hm_pos.ne']
    _ ≤ ENNReal.ofReal |(m : ℝ)⁻¹| * volume (W ψm ∩ Icc (0 : ℝ) 1) := by gcongr
    _ = volume (T '' (W ψm ∩ Icc (0 : ℝ) 1)) := hvol_T.symm
    _ ≤ volume (W ψ ∩ Icc ((j : ℝ) / (m : ℝ)) (((j : ℝ) + 1) / (m : ℝ))) :=
        MeasureTheory.measure_mono hT_sub

theorem main_H1 : OMA.R_mo_508456_R1.H1 := by
  intro ψ hpos hanti hdiv
  change ∀ᵐ α : ℝ ∂volume, α ∈ W ψ
  rw [MeasureTheory.ae_iff]
  change volume (W ψ)ᶜ = 0
  let B : Set ℝ := (W ψ)ᶜ
  have hB_meas : MeasurableSet B := (measurableSet_W ψ).compl
  have hdens := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := volume) B 1
  have hcontra : ∀ᵐ x ∂(volume.restrict B), False := by
    filter_upwards [hdens] with x hx
    let m : ℕ → ℕ := fun k => k + 1
    let j : ℕ → ℤ := fun k => ⌊(m k : ℝ) * x⌋
    let w : ℕ → ℝ := fun k => ((j k : ℝ) + 1 / 2) / (m k : ℝ)
    let δ : ℕ → ℝ := fun k => 1 / (2 * (m k : ℝ))
    have hball_eq : ∀ k : ℕ,
        Metric.closedBall (w k) (δ k) = Icc ((j k : ℝ) / (m k : ℝ)) (((j k : ℝ) + 1) / (m k : ℝ)) := by
      intro k
      rw [Real.closedBall_eq_Icc]
      have hm_pos : (0 : ℝ) < (m k : ℝ) := by positivity
      congr 1 <;> [dsimp only [w, δ]; dsimp only [w, δ]] <;> field_simp [hm_pos.ne'] <;> ring
    have hδ_tend : Tendsto δ atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using h1.const_mul (1 / 2 : ℝ)
        refine h2.congr fun k => ?_
        dsimp only [δ, m]; push_cast; field_simp
      · exact Eventually.of_forall fun k => by simp only [mem_Ioi, δ, m]; positivity
    have hx_mem : ∀ᶠ k in atTop, x ∈ Metric.closedBall (w k) (1 * δ k) := by
      refine Eventually.of_forall fun k => ?_
      rw [one_mul, hball_eq k, mem_Icc]
      have hm_pos : (0 : ℝ) < (m k : ℝ) := by positivity
      constructor
      · rw [div_le_iff₀ hm_pos, mul_comm]; exact Int.floor_le ((m k : ℝ) * x)
      · rw [le_div_iff₀ hm_pos, mul_comm]; exact (Int.lt_floor_add_one ((m k : ℝ) * x)).le
    have hlim := hx w δ hδ_tend hx_mem
    have hle_35_36 : ∀ k : ℕ,
        volume (B ∩ Metric.closedBall (w k) (δ k)) / volume (Metric.closedBall (w k) (δ k)) ≤
          ENNReal.ofReal (35 / 36 : ℝ) := by
      intro k
      rw [hball_eq k]
      let I := Icc ((j k : ℝ) / (m k : ℝ)) (((j k : ℝ) + 1) / (m k : ℝ))
      have hm_pos : (0 : ℝ) < (m k : ℝ) := by positivity
      have hI_vol : volume I = ENNReal.ofReal (1 / (m k : ℝ)) := by
        dsimp only [I]; rw [Real.volume_Icc]; congr 1; field_simp [hm_pos.ne']; ring
      have hI_split : volume (W ψ ∩ I) + volume (B ∩ I) = volume I := by
        have hdisj : Disjoint (W ψ ∩ I) (B ∩ I) := by
          rw [Set.disjoint_left]; intro y hy1 hy2; exact hy2.1 hy1.1
        have hunion : (W ψ ∩ I) ∪ (B ∩ I) = I := by
          ext y; simp only [mem_union, mem_inter_iff, B, mem_compl_iff]; tauto
        rw [← MeasureTheory.measure_union hdisj (hB_meas.inter measurableSet_Icc), hunion]
      have hW_ge := volume_W_inter_grid_ge hpos hanti hdiv (m k) (Nat.succ_pos k) (j k)
      have hB_le : volume (B ∩ I) ≤ ENNReal.ofReal (35 / (36 * (m k : ℝ))) := by
        have hsum_eq : ENNReal.ofReal (1 / (36 * (m k : ℝ))) +
            ENNReal.ofReal (35 / (36 * (m k : ℝ))) = volume I := by
          rw [hI_vol, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; field_simp [hm_pos.ne']; ring
        have h1 : ENNReal.ofReal (1 / (36 * (m k : ℝ))) + volume (B ∩ I) ≤
            ENNReal.ofReal (1 / (36 * (m k : ℝ))) + ENNReal.ofReal (35 / (36 * (m k : ℝ))) := by
          rw [hsum_eq, ← hI_split]
          exact add_le_add_left hW_ge _
        exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h1
      calc volume (B ∩ I) / volume I
          ≤ ENNReal.ofReal (35 / (36 * (m k : ℝ))) / ENNReal.ofReal (1 / (m k : ℝ)) := by
            rw [hI_vol]; exact ENNReal.div_le_div_right hB_le _
        _ = ENNReal.ofReal (35 / 36 : ℝ) := by
            rw [← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1; field_simp [hm_pos.ne']
    have hlim_le : (1 : ENNReal) ≤ ENNReal.ofReal (35 / 36 : ℝ) :=
      le_of_tendsto hlim (Eventually.of_forall hle_35_36)
    have hlt : ENNReal.ofReal (35 / 36 : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
    exact not_le_of_gt hlt hlim_le
  rw [MeasureTheory.ae_iff] at hcontra
  simpa [Measure.restrict_apply_univ] using hcontra

end OMA.P_mo_508456_R1_H1

theorem OMA.solution : OMA.R_mo_508456_R1.H1 :=
  OMA.P_mo_508456_R1_H1.main_H1
