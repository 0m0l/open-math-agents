import OMAStatements.S_mo_293674
import Mathlib

/-!
Proof for MathOverflow 293674: `E_n / log n` has no positive limit.

* Union bound: the number of maps with some fiber of size at least `K` is at most
  `n * C(n, K) * n ^ (n - K)`, and the maximal fiber is at most `n`, so for `1 ≤ K ≤ n`,
  `E_n ≤ K + n ^ 2 / K!` (using `C(n, K) ≤ n ^ K / K!`).
* Along `n = k!` with `K = 2k` this gives `E_{k!} ≤ 2k + 1`, because `(k!) ^ 2 ≤ (2k)!`.
* From `k ^ k / k! ≤ e ^ k`, `log k! ≥ k log k - k`, so `E_{k!} / log k! ≤ 3 / (log k - 1) → 0`.
  A positive limit `L` would then have to satisfy `L ≤ 0`.
-/

namespace OMA.P293674
open OMA.S_mo_293674 Filter

lemma count_fiber (n K : ℕ) (j : Fin n) :
    (Finset.univ.filter (fun f : Fin n → Fin n => K ≤ fiberSize f j)).card ≤
      n.choose K * n ^ (n - K) := by
  classical
  have hsub : Finset.univ.filter (fun f : Fin n → Fin n => K ≤ fiberSize f j) ⊆
      ((Finset.univ : Finset (Fin n)).powersetCard K).biUnion
        (fun S => Fintype.piFinset (fun i => if i ∈ S then ({j} : Finset (Fin n)) else Finset.univ)) := by
    intro f hf
    have hf' : K ≤ fiberSize f j := (Finset.mem_filter.mp hf).2
    unfold fiberSize at hf'
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hf'
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Fintype.mem_piFinset]
    refine ⟨S, hcard, fun i => ?_⟩
    split_ifs with hi
    · have := hS hi
      simp only [Finset.mem_filter] at this
      simp [this.2]
    · simp
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard K,
      (Fintype.piFinset (fun i => if i ∈ S then ({j} : Finset (Fin n)) else Finset.univ)).card =
        n ^ (n - K) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Fintype.card_piFinset]
    have : ∀ i, (if i ∈ S then ({j} : Finset (Fin n)) else Finset.univ).card =
        if i ∈ S then 1 else n := by
      intro i; split_ifs <;> simp
    simp only [this]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have : Finset.univ.filter (fun i => i ∉ S) = Sᶜ := by ext i; simp
    rw [this, Finset.card_compl, Fintype.card_fin, hS.2]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard K, n ^ (n - K) := Finset.sum_congr rfl hterm
    _ = n.choose K * n ^ (n - K) := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma macc_le {n : ℕ} (f : Fin n → Fin n) : macc f ≤ n := by
  unfold macc
  apply Finset.sup_le
  intro j _
  unfold fiberSize
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma count_macc (n K : ℕ) (hK : 1 ≤ K) :
    (Finset.univ.filter (fun f : Fin n → Fin n => K ≤ macc f)).card ≤
      n * (n.choose K * n ^ (n - K)) := by
  classical
  have hsub : Finset.univ.filter (fun f : Fin n → Fin n => K ≤ macc f) ⊆
      (Finset.univ : Finset (Fin n)).biUnion
        (fun j => Finset.univ.filter (fun f : Fin n → Fin n => K ≤ fiberSize f j)) := by
    intro f hf
    have hf' : K ≤ macc f := (Finset.mem_filter.mp hf).2
    unfold macc at hf'
    rw [Finset.le_sup_iff (show (⊥ : ℕ) < K from by simp; omega)] at hf'
    obtain ⟨j, -, hj⟩ := hf'
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨j, hj⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ j : Fin n, n.choose K * n ^ (n - K) := Finset.sum_le_sum (fun j _ => count_fiber n K j)
    _ = n * (n.choose K * n ^ (n - K)) := by simp

lemma sum_macc (n K : ℕ) (hK : 1 ≤ K) :
    ∑ f : Fin n → Fin n, macc f ≤ K * n ^ n + n * (n * (n.choose K * n ^ (n - K))) := by
  classical
  have hpt : ∀ f : Fin n → Fin n, macc f ≤ K + (if K ≤ macc f then n else 0) := by
    intro f
    split_ifs with h
    · have := macc_le f; omega
    · omega
  calc ∑ f : Fin n → Fin n, macc f ≤ ∑ f : Fin n → Fin n, (K + (if K ≤ macc f then n else 0)) :=
        Finset.sum_le_sum (fun f _ => hpt f)
    _ = K * n ^ n + n * (Finset.univ.filter (fun f : Fin n → Fin n => K ≤ macc f)).card := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [Finset.sum_const, mul_comm]
    _ ≤ _ := by
        have := count_macc n K hK
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _

lemma expected_le (n K : ℕ) (hn : 1 ≤ n) (hK1 : 1 ≤ K) (hKn : K ≤ n) :
    expected n ≤ K + (n : ℝ) ^ 2 / K.factorial := by
  unfold expected
  have hnpos : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  rw [div_le_iff₀ hnpos]
  have hs : (∑ f : Fin n → Fin n, (macc f : ℝ)) ≤
      K * (n : ℝ) ^ n + n * (n * (n.choose K * (n : ℝ) ^ (n - K))) := by
    have := sum_macc n K hK1
    exact_mod_cast this
  have hc : (n.choose K : ℝ) ≤ (n : ℝ) ^ K / K.factorial := Nat.choose_le_pow_div K n
  have hsplit : (n : ℝ) ^ n = (n : ℝ) ^ K * (n : ℝ) ^ (n - K) := by
    rw [← pow_add, Nat.add_sub_cancel' hKn]
  have hfac : (0 : ℝ) < K.factorial := by positivity
  have h2 : (n : ℝ) * (n * (n.choose K * (n : ℝ) ^ (n - K))) ≤
      (n : ℝ) ^ 2 / K.factorial * (n : ℝ) ^ n := by
    rw [hsplit]
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hp : (0 : ℝ) ≤ (n : ℝ) ^ (n - K) := by positivity
    calc (n : ℝ) * (n * (n.choose K * (n : ℝ) ^ (n - K)))
        = (n : ℝ) ^ 2 * (n.choose K) * (n : ℝ) ^ (n - K) := by ring
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ K / K.factorial) * (n : ℝ) ^ (n - K) := by
          gcongr
      _ = (n : ℝ) ^ 2 / K.factorial * ((n : ℝ) ^ K * (n : ℝ) ^ (n - K)) := by ring
  nlinarith [hs, h2]

lemma two_le_fact (k : ℕ) (hk : 3 ≤ k) : 2 * k ≤ k.factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  rw [Nat.factorial_succ]
  have : 2 ≤ (m + 2).factorial := le_trans (by omega) (Nat.self_le_factorial (m + 2))
  nlinarith

lemma exp_fact (k : ℕ) (hk : 3 ≤ k) : expected k.factorial ≤ 2 * k + 1 := by
  have h := expected_le k.factorial (2 * k) (Nat.factorial_pos k) (by omega) (two_le_fact k hk)
  have hd : k.factorial * k.factorial ≤ (2 * k).factorial := by
    rw [two_mul]; exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add k k)
  have hd' : ((k.factorial : ℕ) : ℝ) ^ 2 ≤ ((2 * k).factorial : ℝ) := by
    rw [sq]; exact_mod_cast hd
  have hpos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  have : ((k.factorial : ℕ) : ℝ) ^ 2 / ((2 * k).factorial : ℝ) ≤ 1 := by
    rw [div_le_one hpos]; exact hd'
  push_cast at h this ⊢
  linarith

lemma log_fact (k : ℕ) : (k : ℝ) * Real.log k - k ≤ Real.log k.factorial := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (by positivity) k
  have hf : (0 : ℝ) < k.factorial := by positivity
  have hkk : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  have := Real.log_le_log (div_pos hkk hf) h
  rw [Real.log_div hkk.ne' hf.ne', Real.log_exp, Real.log_pow] at this
  linarith

theorem sol : ¬ ∃ L : ℝ, 0 < L ∧ Filter.Tendsto
    (fun n : ℕ ↦ expected n / Real.log n) Filter.atTop (nhds L) := by
  rintro ⟨L, hL, hT⟩
  have hfac : Tendsto (fun k : ℕ => k.factorial) atTop atTop :=
    tendsto_atTop_mono Nat.self_le_factorial tendsto_id
  have h1 := hT.comp hfac
  have hlog : Tendsto (fun k : ℕ => Real.log k - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hb : Tendsto (fun k : ℕ => 3 / (Real.log k - 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hev : ∀ᶠ k : ℕ in atTop, ((fun n : ℕ ↦ expected n / Real.log n) ∘ fun k => k.factorial) k ≤
      3 / (Real.log k - 1) := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    simp only [Function.comp_apply]
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hl1 : 1 < Real.log k := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have hkpos : (0 : ℝ) < k := by linarith
    have hlf := log_fact k
    have hlfpos : 0 < Real.log (k.factorial : ℝ) := by nlinarith
    have he := exp_fact k hk
    have hcast : ((k.factorial : ℕ) : ℝ) = (k.factorial : ℝ) := rfl
    rw [div_le_div_iff₀ hlfpos (by linarith)]
    have he0 : expected k.factorial ≤ 3 * k := by linarith
    have : 3 * (k : ℝ) * (Real.log k - 1) ≤ 3 * Real.log (k.factorial : ℝ) := by nlinarith
    rcases le_or_gt 0 (expected k.factorial) with h0 | h0
    · nlinarith
    · nlinarith
  have := le_of_tendsto_of_tendsto h1 hb hev
  linarith

end OMA.P293674

theorem OMA.solution : type_of% @OMA.S_mo_293674.main := OMA.P293674.sol
