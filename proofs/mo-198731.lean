import OMAStatements.S_mo_198731
import Mathlib

namespace OMA_H_S

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ)

lemma sum_le (hv : ∀ a b : K, v (a + b) ≤ max (v a) (v b)) {ι : Type*} (s : Finset ι) (t : ι → K) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i ∈ s, v (t i) ≤ c) : v (∑ i ∈ s, t i) ≤ c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hv _ _).trans (max_le (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma sum_lt (hv : ∀ a b : K, v (a + b) ≤ max (v a) (v b)) {ι : Type*} (s : Finset ι) (t : ι → K) (c : ℝ) (hc : 0 < c)
    (h : ∀ i ∈ s, v (t i) < c) : v (∑ i ∈ s, t i) < c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hv _ _).trans_lt (max_lt (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_198731.main := by
  intro K _ v hv r hr inTate gaussNorm
  have gnn : ∀ (f : PowerSeries K) n, 0 ≤ v (PowerSeries.coeff n f) * r ^ n :=
    fun f n => mul_nonneg (v.nonneg _) (pow_nonneg hr.le _)
  have ev : ∀ f : PowerSeries K, (∃ N, ∀ n ≥ N, PowerSeries.coeff n f = 0) → inTate f := by
    rintro f ⟨N, hN⟩
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    simp [hN n hn]
  have bdd : ∀ f, inTate f → BddAbove (Set.range fun n : ℕ => v (PowerSeries.coeff n f) * r ^ n) :=
    fun f hf => Filter.Tendsto.bddAbove_range hf
  have le_g : ∀ f, inTate f → ∀ n, v (PowerSeries.coeff n f) * r ^ n ≤ gaussNorm f :=
    fun f hf n => le_ciSup (bdd f hf) n
  have g_nn : ∀ f, inTate f → 0 ≤ gaussNorm f := fun f hf => (gnn f 0).trans (le_g f hf 0)
  have add_le : ∀ (f g : PowerSeries K) n, v (PowerSeries.coeff n (f + g)) * r ^ n ≤
      max (v (PowerSeries.coeff n f) * r ^ n) (v (PowerSeries.coeff n g) * r ^ n) := by
    intro f g n
    rw [← max_mul_of_nonneg _ _ (pow_nonneg hr.le n), map_add]
    exact mul_le_mul_of_nonneg_right (hv _ _) (pow_nonneg hr.le _)
  have tadd : ∀ f g, inTate f → inTate g → inTate (f + g) := by
    intro f g hf hg
    have := Filter.Tendsto.max hf hg
    rw [max_self] at this
    exact squeeze_zero (gnn _) (add_le f g) this
  have tneg : ∀ f, inTate f → inTate (-f) := by
    intro f hf
    refine Filter.Tendsto.congr (fun n => ?_) hf
    rw [map_neg, v.map_neg]
  have term : ∀ (f g : PowerSeries K) (n : ℕ) (p : ℕ × ℕ), p ∈ Finset.HasAntidiagonal.antidiagonal n →
      v (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) * r ^ n =
      (v (PowerSeries.coeff p.1 f) * r ^ p.1) * (v (PowerSeries.coeff p.2 g) * r ^ p.2) := by
    intro f g n p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [v.map_mul, ← hp, pow_add]; ring
  have mul_le : ∀ (f g : PowerSeries K) (n : ℕ) (c : ℝ), 0 ≤ c →
      (∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, (v (PowerSeries.coeff p.1 f) * r ^ p.1) * (v (PowerSeries.coeff p.2 g) * r ^ p.2) ≤ c) →
      v (PowerSeries.coeff n (f * g)) * r ^ n ≤ c := by
    intro f g n c hc h
    have hrn := pow_pos hr n
    rw [← le_div_iff₀ hrn, PowerSeries.coeff_mul]
    refine OMA_H_S.sum_le v hv _ _ _ (div_nonneg hc hrn.le) fun p hp => ?_
    rw [le_div_iff₀ hrn, term f g n p hp]
    exact h p hp
  have tmul : ∀ f g, inTate f → inTate g → inTate (f * g) := by
    intro f g hf hg
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    have A := g_nn f hf
    have B := g_nn g hg
    set M := gaussNorm f + gaussNorm g + 1 with hM
    have Mpos : 0 < M := by linarith
    have hδ : 0 < ε / 2 / M := by positivity
    obtain ⟨N1, h1⟩ := Metric.tendsto_atTop.1 hf _ hδ
    obtain ⟨N2, h2⟩ := Metric.tendsto_atTop.1 hg _ hδ
    refine ⟨N1 + N2, fun n hn => ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg (gnn _ _)]
    have e : ε / 2 / M * M = ε / 2 := div_mul_cancel₀ _ Mpos.ne'
    refine lt_of_le_of_lt (mul_le f g n (ε / 2) (by linarith) fun p hp => ?_) (by linarith)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases (show N1 ≤ p.1 ∨ N2 ≤ p.2 by omega) with h | h
    · have := h1 _ h
      rw [Real.dist_0_eq_abs, abs_of_nonneg (gnn _ _)] at this
      rw [← e]
      exact mul_le_mul this.le ((le_g g hg _).trans (by linarith)) (gnn _ _) hδ.le
    · have := h2 _ h
      rw [Real.dist_0_eq_abs, abs_of_nonneg (gnn _ _)] at this
      rw [← e, mul_comm (ε / 2 / M)]
      exact mul_le_mul ((le_g f hf _).trans (by linarith)) this.le (gnn _ _) Mpos.le
  have att : ∀ f, inTate f → ∃ n : ℕ, gaussNorm f = v (PowerSeries.coeff n f) * r ^ n := by
    intro f hf
    by_cases h : ∀ n, v (PowerSeries.coeff n f) * r ^ n = 0
    · exact ⟨0, by rw [h 0]; show (⨆ n : ℕ, v (PowerSeries.coeff n f) * r ^ n) = 0; simp only [h, ciSup_const]⟩
    · push Not at h
      obtain ⟨n0, hn0⟩ := h
      have pos := lt_of_le_of_ne (gnn f n0) hn0.symm
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hf _ pos
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range (N + n0 + 1))
        (fun n => v (PowerSeries.coeff n f) * r ^ n) ⟨0, by simp⟩
      refine ⟨m, le_antisymm (ciSup_le fun n => ?_) (le_g f hf m)⟩
      by_cases hn : n < N + n0 + 1
      · exact hmax n (Finset.mem_range.2 hn)
      · have := hN n (by omega)
        rw [Real.dist_0_eq_abs, abs_of_nonneg (gnn _ _)] at this
        exact this.le.trans (hmax n0 (Finset.mem_range.2 (by omega)))
  have zero_iff : ∀ f, inTate f → (gaussNorm f = 0 ↔ f = 0) := by
    intro f hf
    constructor
    · intro h
      ext n
      have h1 := le_g f hf n
      rw [h] at h1
      have h2 := le_antisymm h1 (gnn f n)
      rcases mul_eq_zero.1 h2 with h3 | h3
      · simpa using v.eq_zero.1 h3
      · exact absurd h3 (pow_ne_zero _ hr.ne')
    · rintro rfl
      show (⨆ n : ℕ, v (PowerSeries.coeff n (0 : PowerSeries K)) * r ^ n) = 0
      simp
  have t0 : inTate 0 := ev _ ⟨0, by simp⟩
  have tC : ∀ c : K, inTate (PowerSeries.C c) := fun c => ev _ ⟨1, fun n hn => by
    rw [PowerSeries.coeff_C, if_neg (by omega)]⟩
  refine ⟨t0, ev _ ⟨1, fun n hn => by rw [PowerSeries.coeff_one, if_neg (by omega)]⟩, tC,
    ev _ ⟨2, fun n hn => by rw [PowerSeries.coeff_X, if_neg (by omega)]⟩,
    fun f g hf hg => ⟨tadd f g hf hg, tneg f hf, tmul f g hf hg⟩,
    fun f hf => ⟨bdd f hf, att f hf, g_nn f hf, zero_iff f hf⟩, ?_, ?_, ?_⟩
  · intro f g hf hg
    refine ⟨ciSup_le fun n => (add_le f g n).trans (max_le_max (le_g f hf n) (le_g g hg n)), ?_⟩
    have A := g_nn f hf
    have B := g_nn g hg
    have upper : gaussNorm (f * g) ≤ gaussNorm f * gaussNorm g :=
      ciSup_le fun n => mul_le f g n _ (mul_nonneg A B) fun p _ =>
        mul_le_mul (le_g f hf _) (le_g g hg _) (gnn _ _) A
    refine le_antisymm upper ?_
    by_cases f0 : gaussNorm f = 0
    · rw [f0, zero_mul]; exact g_nn _ (tmul f g hf hg)
    by_cases g0 : gaussNorm g = 0
    · rw [g0, mul_zero]; exact g_nn _ (tmul f g hf hg)
    have Ap := lt_of_le_of_ne A (Ne.symm f0)
    have Bp := lt_of_le_of_ne B (Ne.symm g0)
    classical
    have ef := att f hf
    have eg := att g hg
    obtain ⟨i, hi, imin⟩ : ∃ i, gaussNorm f = v (PowerSeries.coeff i f) * r ^ i ∧
        ∀ k < i, v (PowerSeries.coeff k f) * r ^ k < gaussNorm f :=
      ⟨Nat.find ef, Nat.find_spec ef, fun k hk => lt_of_le_of_ne (le_g f hf k) (Ne.symm (Nat.find_min ef hk))⟩
    obtain ⟨j, hj, jmin⟩ : ∃ j, gaussNorm g = v (PowerSeries.coeff j g) * r ^ j ∧
        ∀ k < j, v (PowerSeries.coeff k g) * r ^ k < gaussNorm g :=
      ⟨Nat.find eg, Nat.find_spec eg, fun k hk => lt_of_le_of_ne (le_g g hg k) (Ne.symm (Nat.find_min eg hk))⟩
    refine le_trans ?_ (le_g _ (tmul f g hf hg) (i + j))
    have hrn := pow_pos hr (i + j)
    have mem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    set x := PowerSeries.coeff i f * PowerSeries.coeff j g with hx
    have vx : v x * r ^ (i + j) = gaussNorm f * gaussNorm g := by
      rw [hx, term f g (i + j) (i, j) mem, ← hi, ← hj]
    have vxp : 0 < v x := by
      have : 0 < v x * r ^ (i + j) := by rw [vx]; positivity
      exact pos_of_mul_pos_left this hrn.le
    set y := ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g with hy
    have ylt : v y < v x := by
      refine OMA_H_S.sum_lt v hv _ _ _ vxp fun p hp => ?_
      obtain ⟨ne, hp⟩ := Finset.mem_erase.1 hp
      refine lt_of_mul_lt_mul_right ?_ hrn.le
      rw [vx, term f g _ p hp]
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have : p.1 < i ∨ p.2 < j := by
        by_contra hc
        push Not at hc
        exact ne (Prod.ext (show p.1 = i by omega) (show p.2 = j by omega))
      rcases this with h | h
      · exact (mul_le_mul_of_nonneg_left (le_g g hg _) (gnn _ _)).trans_lt
          (mul_lt_mul_of_pos_right (imin _ h) Bp)
      · exact (mul_le_mul_of_nonneg_right (le_g f hf _) (gnn _ _)).trans_lt
          (mul_lt_mul_of_pos_left (jmin _ h) Ap)
    have key : PowerSeries.coeff (i + j) (f * g) = x + y := by
      rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ mem]
    have : v x ≤ v (x + y) := by
      have h1 := hv (x + y) (-y)
      rw [add_neg_cancel_right, v.map_neg] at h1
      rcases le_max_iff.1 h1 with h | h
      · exact h
      · exact absurd h (not_le.2 ylt)
    rw [← vx, key]
    exact mul_le_mul_of_nonneg_right this hrn.le
  · intro comp f hf cauchy
    have coeffle : ∀ k m n, v (PowerSeries.coeff n (f k) - PowerSeries.coeff n (f m)) * r ^ n ≤ gaussNorm (f k - f m) := by
      intro k m n
      have := le_g (f k - f m) (by rw [sub_eq_add_neg]; exact tadd _ _ (hf k) (tneg _ (hf m))) n
      rwa [map_sub] at this
    have lim : ∀ n, ∃ l : K, ∀ ε > 0, ∃ N, ∀ k ≥ N, v (PowerSeries.coeff n (f k) - l) < ε := by
      intro n
      refine comp (fun k => PowerSeries.coeff n (f k)) fun ε hε => ?_
      have hrn := pow_pos hr n
      obtain ⟨N, hN⟩ := cauchy (ε * r ^ n) (mul_pos hε hrn)
      exact ⟨N, fun k hk m hm => lt_of_mul_lt_mul_right ((coeffle k m n).trans_lt (hN k hk m hm)) hrn.le⟩
    choose a ha using lim
    set F := PowerSeries.mk a with hF
    have close : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ n, v (PowerSeries.coeff n (f k - F)) * r ^ n ≤ ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := cauchy ε hε
      refine ⟨N, fun k hk n => ?_⟩
      have hrn := pow_pos hr n
      rw [map_sub, hF, PowerSeries.coeff_mk, ← le_div_iff₀ hrn]
      obtain ⟨M, hM⟩ := ha n (ε / r ^ n) (div_pos hε hrn)
      have h1 := hM (max M N) (le_max_left _ _)
      have h2 : v (PowerSeries.coeff n (f k) - PowerSeries.coeff n (f (max M N))) ≤ ε / r ^ n := by
        rw [le_div_iff₀ hrn]
        exact (coeffle _ _ n).trans (hN k hk _ (le_max_right _ _)).le
      have := hv (PowerSeries.coeff n (f k) - PowerSeries.coeff n (f (max M N))) (PowerSeries.coeff n (f (max M N)) - a n)
      rw [sub_add_sub_cancel] at this
      exact this.trans (max_le h2 h1.le)
    have tF : inTate F := by
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := close (ε / 2) (by linarith)
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (hf N) ε hε
      refine ⟨M, fun n hn => ?_⟩
      have h1 := hM n hn
      rw [Real.dist_0_eq_abs, abs_of_nonneg (gnn _ _)] at h1 ⊢
      have e : F = f N + -(f N - F) := by ring
      have h2 := add_le (f N) (-(f N - F)) n
      rw [← e, map_neg, v.map_neg] at h2
      exact h2.trans_lt (max_lt h1 ((hN N le_rfl n).trans_lt (by linarith)))
    refine ⟨F, tF, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := close (ε / 2) (by linarith)
    exact ⟨N, fun k hk => (ciSup_le (hN k hk)).trans_lt (by linarith)⟩
  · intro triv
    have le1 : ∀ a : K, v a ≤ 1 := by
      intro a
      by_cases h : a = 0
      · simp [h]
      · exact (triv a h).le
    constructor
    · intro r1 f
      exact squeeze_zero (gnn f) (fun n => mul_le_of_le_one_left (pow_nonneg hr.le _) (le1 _))
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le r1)
    · intro r1 f
      constructor
      · intro hf
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hf 1 one_pos
        refine ⟨PowerSeries.trunc N f, ?_⟩
        ext n
        rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
        split_ifs with h
        · rfl
        · symm
          by_contra hc
          have := hN n (by omega)
          rw [Real.dist_0_eq_abs, abs_of_nonneg (gnn _ _), triv _ hc, one_mul] at this
          exact absurd this (not_lt.2 (one_le_pow₀ r1))
      · rintro ⟨p, rfl⟩
        exact ev _ ⟨p.natDegree + 1, fun n hn => by
          rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]⟩
