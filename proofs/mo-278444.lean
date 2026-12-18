import OMAStatements.S_mo_278444
import Mathlib

/-! Proof. Lower bound: averaging the area over all sequences of a right vertices (with
repetition) and the power mean inequality give maxArea N ≥ a l (k/l)^a - l a^2 / (2 r) for every
graph; with a = ⌊l/(l-k)⌋ this is (1 - o(1)) l^2 / (e (l - k)). Upper bound: first moment over all
graphs; for each set A of a right vertices the factorial moment of the number X of common
neighbours and Markov give a bound on the number of graphs with a X > T = b l^2/(l-k), b > 1/e,
and a union bound over A shows that some graph has no such A. -/

namespace OMA.P_mo_278444

open Filter
open scoped Topology
open OMA.S_mo_278444

lemma b1_count {m r : ℕ} {s t : Fin m} (hst : s ≠ t) :
    (Finset.univ.filter (fun σ : Fin m → Fin r => σ s = σ t)).card ≤ r ^ (m - 1) := by
  classical
  rw [← Fintype.card_subtype]
  calc Fintype.card {σ : Fin m → Fin r // σ s = σ t}
      ≤ Fintype.card ({u : Fin m // u ≠ t} → Fin r) := by
        apply Fintype.card_le_of_injective (fun σ u => σ.1 u.1)
        intro σ τ h
        apply Subtype.ext
        funext u
        by_cases hu : u = t
        · rw [hu, ← σ.2, ← τ.2]
          exact congrFun h ⟨s, hst⟩
        · exact congrFun h ⟨u, hu⟩
    _ = r ^ (m - 1) := by simp [Fintype.card_subtype_compl]

/-- Averaging lower bound for a single graph. -/
theorem maxArea_lower {r l k : ℕ} (N : Fin r → Finset (Fin l)) (hN : ∀ i, (N i).card = k)
    (hr : 0 < r) (a : ℕ) :
    (a : ℝ) * l * ((k : ℝ) / l) ^ a - (l : ℝ) * a ^ 2 / (2 * r) ≤ maxArea N := by
  classical
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, M = maxArea N := ⟨_, rfl⟩
  rw [← hM]
  obtain ⟨D, hD⟩ : ∃ D : Fin l → Finset (Fin r),
    D = fun j => Finset.univ.filter (fun i => j ∈ N i) := ⟨_, rfl⟩
  obtain ⟨Cm, hCm⟩ : ∃ Cm : (Fin (n+1) → Fin r) → Finset (Fin l),
    Cm = fun σ => Finset.univ.filter (fun j => ∀ t, j ∈ N (σ t)) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : (Fin (n+1) → Fin r) → Fin (n+1) → ℕ,
    X = fun σ t => ((Finset.Iio t).filter (fun s => σ s = σ t)).card := ⟨_, rfl⟩
  have hper : ∀ σ, ((n+1 : ℕ) : ℝ) * (Cm σ).card - l * ∑ t, (X σ t : ℝ) ≤ M := by
    intro σ
    obtain ⟨S, hS⟩ : ∃ S : Finset (Fin r), S = Finset.univ.image σ := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T : Finset (Fin (n+1)),
      T = Finset.univ.filter (fun t : Fin (n+1) => ∀ s, s < t → σ s ≠ σ t) := ⟨_, rfl⟩
    have hTS : T.card ≤ S.card := by
      rw [hS, hT]
      apply Finset.card_le_card_of_injOn σ
      · intro t _; exact Finset.mem_image_of_mem σ (Finset.mem_univ t)
      · intro s hs t ht h
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h1
        · exact (Finset.mem_filter.1 ht).2 s h1 h
        · exact (Finset.mem_filter.1 hs).2 t h1 h.symm
    have hTc : n + 1 ≤ T.card + ∑ t, X σ t := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n+1))))
        (fun t : Fin (n+1) => ∀ s, s < t → σ s ≠ σ t)
      rw [Finset.card_univ, Fintype.card_fin, ← hT] at h1
      have h2 : (Finset.univ.filter (fun t : Fin (n+1) => ¬ ∀ s, s < t → σ s ≠ σ t)).card
          ≤ ∑ t, X σ t := by
        rw [Finset.card_eq_sum_ones]
        calc _ ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (n+1) => ¬ ∀ s, s < t → σ s ≠ σ t),
              X σ t := by
              apply Finset.sum_le_sum
              intro t ht
              obtain ⟨s, hs1, hs2⟩ : ∃ s, s < t ∧ σ s = σ t := by
                simpa using (Finset.mem_filter.1 ht).2
              rw [hX]
              exact Finset.card_pos.2 ⟨s, by simp [hs1, hs2]⟩
          _ ≤ ∑ t, X σ t := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    have hSC : S.card * (Cm σ).card ≤ M := by
      have : Finset.univ.filter (fun j : Fin l => ∀ i ∈ S, j ∈ N i) = Cm σ := by
        rw [hCm, hS]; ext j; simp
      rw [hM, ← this]
      exact Finset.le_sup (f := fun A : Finset (Fin r) =>
        A.card * (Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card)
        (Finset.mem_univ S)
    have hCl : (Cm σ).card ≤ l := by
      simpa using Finset.card_le_univ (Cm σ)
    have e1 : ((n+1 : ℕ) : ℝ) ≤ S.card + ∑ t, (X σ t : ℝ) := by
      have : n + 1 ≤ S.card + ∑ t, X σ t := by omega
      exact_mod_cast this
    have e2 : ((S.card * (Cm σ).card : ℕ) : ℝ) ≤ M := by exact_mod_cast hSC
    have e3 : ((Cm σ).card : ℝ) ≤ l := by exact_mod_cast hCl
    have e4 : (0 : ℝ) ≤ ∑ t, (X σ t : ℝ) := by positivity
    have e5 : (0 : ℝ) ≤ (Cm σ).card := by positivity
    push_cast at e2
    nlinarith [mul_le_mul_of_nonneg_right e1 e5, mul_le_mul_of_nonneg_left e3 e4]
  have hsumCm : ∑ σ : Fin (n+1) → Fin r, (Cm σ).card = ∑ j, (D j).card ^ (n+1) := by
    simp only [hCm, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.card_filter]
    have : Finset.univ.filter (fun σ : Fin (n+1) → Fin r => ∀ t, j ∈ N (σ t))
        = Fintype.piFinset (fun _ => D j) := by
      ext σ; simp [hD]
    rw [this, Fintype.card_piFinset]
    simp
  have hsumX : ∑ σ : Fin (n+1) → Fin r, ∑ t, X σ t ≤ ∑ t : Fin (n+1), (t : ℕ) * r ^ n := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro t _
    simp only [hX, Finset.card_filter]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ s ∈ Finset.Iio t, r ^ n := by
          apply Finset.sum_le_sum
          intro s hs
          rw [← Finset.card_filter]
          have hst : s ≠ t := ne_of_lt (Finset.mem_Iio.1 hs)
          simpa using b1_count (r := r) hst
      _ = (t : ℕ) * r ^ n := by simp
  have hdeg : ∑ j, (D j).card = r * k := by
    simp only [hD, Finset.card_filter]
    rw [Finset.sum_comm]
    simp [hN]
  have htri : (∑ t : Fin (n+1), (t : ℕ)) * 2 ≤ (n+1)^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) (n+1), Finset.sum_range_id_mul_two]
    simp; nlinarith
  have hpow : ((r * k : ℕ) : ℝ) ^ (n+1) / (l : ℝ) ^ n ≤ ∑ j, ((D j).card : ℝ) ^ (n+1) := by
    have := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset (Fin l)))
      (f := fun j => ((D j).card : ℝ)) (fun _ _ => by positivity) n
    simp only [Finset.card_univ, Fintype.card_fin] at this
    rw [← hdeg]; push_cast; exact this
  -- combine
  have hsum := Finset.sum_le_sum (fun σ (_ : σ ∈ (Finset.univ : Finset (Fin (n+1) → Fin r))) => hper σ)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hA : ((r * k : ℕ) : ℝ) ^ (n+1) / (l : ℝ) ^ n ≤ ∑ σ : Fin (n+1) → Fin r, ((Cm σ).card : ℝ) := by
    have : (∑ σ : Fin (n+1) → Fin r, ((Cm σ).card : ℝ)) = ∑ j, ((D j).card : ℝ) ^ (n+1) := by
      exact_mod_cast hsumCm
    rw [this]; exact hpow
  have hB : ∑ σ : Fin (n+1) → Fin r, ∑ t, (X σ t : ℝ) ≤ (r : ℝ) ^ n * (n+1)^2 / 2 := by
    have h1 : ((∑ σ : Fin (n+1) → Fin r, ∑ t, X σ t : ℕ) : ℝ) * 2 ≤ ((r ^ n * (n+1)^2 : ℕ) : ℝ) := by
      have : (∑ σ : Fin (n+1) → Fin r, ∑ t, X σ t) * 2 ≤ r ^ n * (n+1)^2 := by
        calc _ ≤ (∑ t : Fin (n+1), (t : ℕ) * r ^ n) * 2 := by omega
          _ = r ^ n * ((∑ t : Fin (n+1), (t : ℕ)) * 2) := by rw [← Finset.sum_mul]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ htri
      exact_mod_cast this
    push_cast at h1
    linarith
  have hrpos : (0 : ℝ) < (r : ℝ) ^ (n+1) := by positivity
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
  have hrpos' : (0 : ℝ) < r := by exact_mod_cast hr
  have key : (r : ℝ) ^ (n+1) * (((n+1 : ℕ) : ℝ) * l * ((k : ℝ) / l) ^ (n+1)
      - (l : ℝ) * ((n+1 : ℕ) : ℝ) ^ 2 / (2 * r))
      = ((n+1 : ℕ) : ℝ) * (((r * k : ℕ) : ℝ) ^ (n+1) / (l : ℝ) ^ n)
        - l * ((r : ℝ) ^ n * (n+1)^2 / 2) := by
    rw [div_pow, pow_succ (l : ℝ) n]
    push_cast
    field_simp
    ring
  have hfin : (r : ℝ) ^ (n+1) * (((n+1 : ℕ) : ℝ) * l * ((k : ℝ) / l) ^ (n+1)
      - (l : ℝ) * ((n+1 : ℕ) : ℝ) ^ 2 / (2 * r)) ≤ (r : ℝ) ^ (n+1) * M := by
    rw [key]
    have hn : (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by positivity
    have q1 := mul_le_mul_of_nonneg_left hA hn
    have q2 := mul_le_mul_of_nonneg_left hB hlpos.le
    push_cast at hsum q1 q2 ⊢
    linarith
  exact le_of_mul_le_mul_left hfin hrpos

/-- The same bound for the minimum over all graphs. -/
theorem minArea_lower (r l k : ℕ) (hr : 0 < r) (hkl : k ≤ l) (a : ℕ) :
    (a : ℝ) * l * ((k : ℝ) / l) ^ a - (l : ℝ) * a ^ 2 / (2 * r) ≤ minArea r l k := by
  classical
  have hne : {a | ∃ N : Fin r → Finset (Fin l), (∀ i, (N i).card = k) ∧ a = maxArea N}.Nonempty := by
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin l))) (n := k)
      (by simpa using hkl)
    exact ⟨_, fun _ => s, fun _ => hs, rfl⟩
  obtain ⟨N, hN, he⟩ := Nat.sInf_mem hne
  unfold minArea
  rw [he]
  exact maxArea_lower N hN hr a

/-- Pointwise lower bound used for the asymptotics. -/
theorem lower_pointwise (r l k : ℕ) (hr : 0 < r) (hk : 0 < k) (hkl : k < l) :
    ((k : ℝ) / l) * Real.exp (-((k : ℝ) / l)⁻¹) - 1 / 2 * ((l : ℝ) / ((r : ℝ) * ((l : ℝ) - k)))
      ≤ (minArea r l k : ℝ) * ((l : ℝ) - k) / (l : ℝ) ^ 2 := by
  have hl : (0 : ℝ) < l := by exact_mod_cast hk.trans hkl
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hd : (0 : ℝ) < (l : ℝ) - k := by
    have : (k : ℝ) < l := by exact_mod_cast hkl
    linarith
  set d : ℝ := (l : ℝ) - k with hd_def
  set a : ℕ := ⌊(l : ℝ) / d⌋₊ with ha_def
  have hm := minArea_lower r l k hr hkl.le a
  have ha1 : (a : ℝ) ≤ l / d := Nat.floor_le (by positivity)
  have ha2 : (l : ℝ) / d < a + 1 := Nat.lt_floor_add_one _
  have had : (a : ℝ) * d ≤ l := (le_div_iff₀ hd).1 ha1
  have had2 : (l : ℝ) < (a + 1) * d := (div_lt_iff₀ hd).1 ha2
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set t : ℝ := (k : ℝ) / l with ht_def
  have ht : 0 < t := by positivity
  -- a δ ≥ t
  have hA : t ≤ (a : ℝ) * d / l := by
    rw [ht_def]
    apply div_le_div_of_nonneg_right _ hl.le
    linarith
  -- t^a ≥ exp(-1/t)
  have hB : Real.exp (-t⁻¹) ≤ t ^ a := by
    have hlog := Real.one_sub_inv_le_log_of_pos ht
    have hti : t⁻¹ = (l : ℝ) / k := by rw [ht_def, inv_div]
    have h1 : -t⁻¹ ≤ (a : ℝ) * Real.log t := by
      have : -t⁻¹ ≤ (a : ℝ) * (1 - t⁻¹) := by
        rw [hti]
        have e : (a : ℝ) * (1 - (l : ℝ) / k) = -((a : ℝ) * d / k) := by
          rw [hd_def]; field_simp; ring
        rw [e, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right had hk'.le
      exact this.trans (mul_le_mul_of_nonneg_left hlog ha0)
    calc Real.exp (-t⁻¹) ≤ Real.exp ((a : ℝ) * Real.log t) := Real.exp_le_exp.2 h1
      _ = t ^ a := by
        rw [← Real.log_pow, Real.exp_log (pow_pos ht a)]
  have hmain : t * Real.exp (-t⁻¹) ≤ (a : ℝ) * d / l * t ^ a :=
    mul_le_mul hA hB (Real.exp_pos _).le (by positivity)
  have herr : (a : ℝ) ^ 2 * d / (2 * r * l) ≤ 1 / 2 * ((l : ℝ) / ((r : ℝ) * d)) := by
    rw [div_le_iff₀ (by positivity)]
    have e : 1 / 2 * ((l : ℝ) / ((r : ℝ) * d)) * (2 * r * l) = (l : ℝ) ^ 2 / d := by
      field_simp
    rw [e, le_div_iff₀ hd]
    have : 0 ≤ (a : ℝ) * d := by positivity
    nlinarith
  have heq : (a : ℝ) * d / l * t ^ a - (a : ℝ) ^ 2 * d / (2 * r * l)
      = ((a : ℝ) * l * t ^ a - (l : ℝ) * a ^ 2 / (2 * r)) * d / (l : ℝ) ^ 2 := by
    field_simp
  have hfin : ((a : ℝ) * l * t ^ a - (l : ℝ) * a ^ 2 / (2 * r)) * d / (l : ℝ) ^ 2
      ≤ (minArea r l k : ℝ) * d / (l : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hd.le) (by positivity)
  linarith

/-- Asymptotic lower bound. -/
theorem lower_eventually (R L K : ℕ → ℕ) (h0 : ∀ n, R n < K n ∧ K n < L n)
    (h1 : Tendsto (fun n => (K n : ℝ) / R n) atTop atTop)
    (h2 : Tendsto (fun n => (L n : ℝ) / ((R n : ℝ) * ((L n : ℝ) - K n))) atTop (𝓝 0))
    (h3 : Tendsto (fun n => (K n : ℝ) / L n) atTop (𝓝 1)) (b : ℝ) (hb : b < Real.exp (-1)) :
    ∀ᶠ n in atTop, b < (minArea (R n) (L n) (K n) : ℝ) * ((L n : ℝ) - K n) / (L n : ℝ)^2 := by
  have hcont : ContinuousAt (fun t : ℝ => t * Real.exp (-t⁻¹)) 1 :=
    continuousAt_id.mul ((continuousAt_id.inv₀ one_ne_zero).neg.rexp)
  have hg : Tendsto (fun n => ((K n : ℝ) / L n) * Real.exp (-((K n : ℝ) / L n)⁻¹)
      - 1 / 2 * ((L n : ℝ) / ((R n : ℝ) * ((L n : ℝ) - K n)))) atTop
      (𝓝 (1 * Real.exp (-(1 : ℝ)⁻¹) - 1 / 2 * 0)) :=
    (hcont.tendsto.comp h3).sub (h2.const_mul _)
  have hlim : (1 : ℝ) * Real.exp (-(1 : ℝ)⁻¹) - 1 / 2 * 0 = Real.exp (-1) := by simp
  rw [hlim] at hg
  have hR : ∀ᶠ n in atTop, 0 < R n := by
    filter_upwards [h1.eventually_gt_atTop 0] with n hn
    rcases Nat.eq_zero_or_pos (R n) with h | h
    · simp [h] at hn
    · exact h
  filter_upwards [(tendsto_order.1 hg).1 b hb, hR] with n hn hRn
  have hk : 0 < K n := (h0 n).1.trans_le' (Nat.zero_le _) |>.trans_le le_rfl
  exact hn.trans_le (lower_pointwise (R n) (L n) (K n) hRn hk (h0 n).2)

lemma u1_desc (k l s : ℕ) (hkl : k ≤ l) :
    k.descFactorial s * l ^ s ≤ l.descFactorial s * k ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h : (k - s) * l ≤ (l - s) * k := by
      rcases le_or_gt s k with hs | hs
      · have e1 : (k - s) * l = k * l - s * l := Nat.sub_mul _ _ _
        have e2 : (l - s) * k = l * k - s * k := Nat.sub_mul _ _ _
        rw [e1, e2, mul_comm l k]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left s hkl) _
      · simp [Nat.sub_eq_zero_of_le hs.le]
    calc (k - s) * k.descFactorial s * (l ^ s * l)
        = ((k - s) * l) * (k.descFactorial s * l ^ s) := by ring
      _ ≤ ((l - s) * k) * (l.descFactorial s * k ^ s) := Nat.mul_le_mul h ih
      _ = _ := by ring

lemma u1_choose (k l s : ℕ) (hkl : k ≤ l) :
    k.choose s * l ^ s ≤ l.choose s * k ^ s := by
  have h := u1_desc k l s hkl
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos s)
  calc _ = s.factorial * k.choose s * l ^ s := by ring
   _ ≤ _ := h
   _ = _ := by ring

lemma u1_contain (l k : ℕ) (S : Finset (Fin l)) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin l))).filter (fun U => S ⊆ U)).card
      ≤ (l - S.card).choose (k - S.card) := by
  classical
  have : (Finset.powersetCard (k - S.card) (Finset.univ \ S)).card
      = (l - S.card).choose (k - S.card) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
  rw [← this]
  apply Finset.card_le_card_of_injOn (fun U => U \ S)
  · intro U hU
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hU
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hU.2, hU.1.2]
  · intro U hU V hV h
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hU hV
    have h' : U \ S = V \ S := h
    rw [← Finset.sdiff_union_of_subset hU.2, ← Finset.sdiff_union_of_subset hV.2, h']

lemma u1_moment (r l k s : ℕ) (A : Finset (Fin r)) :
    ∑ N ∈ Fintype.piFinset (fun _ : Fin r => Finset.powersetCard k (Finset.univ : Finset (Fin l))),
      ((Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card).choose s
    ≤ l.choose s * ((l - s).choose (k - s)) ^ A.card * (l.choose k) ^ (r - A.card) := by
  classical
  set F := Fintype.piFinset (fun _ : Fin r => Finset.powersetCard k (Finset.univ : Finset (Fin l)))
  have h1 : ∀ N : Fin r → Finset (Fin l),
      ((Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card).choose s
      = ((Finset.powersetCard s (Finset.univ : Finset (Fin l))).filter
          (fun S => ∀ i ∈ A, S ⊆ N i)).card := by
    intro N
    rw [← Finset.card_powersetCard]
    congr 1
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun i hi j hj => (Finset.mem_filter.1 (h1 hj)).2 i hi⟩
    · rintro ⟨h2, h1⟩
      exact ⟨fun j hj => by simpa using fun i hi => h1 i hi hj, h2⟩
  simp_rw [h1, Finset.card_filter]
  rw [Finset.sum_comm]
  have h2 : ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin l)),
      ∑ N ∈ F, (if ∀ i ∈ A, S ⊆ N i then 1 else 0)
      ≤ ((l - s).choose (k - s)) ^ A.card * (l.choose k) ^ (r - A.card) := by
    intro S hS
    have hSc : S.card = s := (Finset.mem_powersetCard.1 hS).2
    rw [← Finset.card_filter]
    have e : F.filter (fun N => ∀ i ∈ A, S ⊆ N i) = Fintype.piFinset (fun i : Fin r =>
        if i ∈ A then (Finset.powersetCard k (Finset.univ : Finset (Fin l))).filter (fun U => S ⊆ U)
        else Finset.powersetCard k (Finset.univ : Finset (Fin l))) := by
      ext N
      simp only [F, Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h1, h2⟩ i
        split_ifs with hi
        · exact Finset.mem_filter.2 ⟨h1 i, h2 i hi⟩
        · exact h1 i
      · intro h
        refine ⟨fun i => ?_, fun i hi => ?_⟩
        · have := h i; split_ifs at this
          · exact (Finset.mem_filter.1 this).1
          · exact this
        · have := h i; rw [if_pos hi] at this; exact (Finset.mem_filter.1 this).2
    rw [e, Fintype.card_piFinset]
    simp only [apply_ite Finset.card]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have ea : (Finset.univ.filter (fun i : Fin r => i ∈ A)).card = A.card := by simp
    have eb : (Finset.univ.filter (fun i : Fin r => i ∉ A)).card = r - A.card := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), ea]; simp
    rw [ea, eb]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_left
    have := u1_contain l k S
    rw [hSc] at this
    exact this
  calc _ ≤ ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin l)),
        ((l - s).choose (k - s)) ^ A.card * (l.choose k) ^ (r - A.card) := Finset.sum_le_sum h2
    _ = _ := by simp [Finset.card_powersetCard, mul_assoc]

lemma u1_bad (r l k s : ℕ) (hkl : k ≤ l) (A : Finset (Fin r)) (hs : s ≤ k)
    (t : ℝ) (hst : (s : ℝ) < t) :
    (((Fintype.piFinset (fun _ : Fin r => Finset.powersetCard k (Finset.univ : Finset (Fin l)))).filter
      (fun N => t < (Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card)).card : ℝ)
    ≤ (l.choose k : ℝ) ^ r * (((l : ℝ) * ((k : ℝ) / l) ^ A.card) / (t - s)) ^ s := by
  classical
  set F := Fintype.piFinset (fun _ : Fin r => Finset.powersetCard k (Finset.univ : Finset (Fin l)))
  set c : ℝ := (l.choose k : ℝ) with hc_def
  have hsl : s ≤ l := hs.trans hkl
  have hc : 0 < c := by rw [hc_def]; exact_mod_cast Nat.choose_pos hkl
  have hq : (((l - s).choose (k - s) : ℕ) : ℝ) ≤ c * ((k : ℝ) / l) ^ s := by
    have hm := Nat.choose_mul (n := l) (k := k) (s := s) hs
    have hu := u1_choose k l s hkl
    have hp0 := Nat.choose_pos hsl
    have hn : (l - s).choose (k - s) * l ^ s ≤ l.choose k * k ^ s := by
      apply Nat.le_of_mul_le_mul_left _ hp0
      calc l.choose s * ((l - s).choose (k - s) * l ^ s)
          = (l.choose k * k.choose s) * l ^ s := by rw [hm]; ring
        _ = l.choose k * (k.choose s * l ^ s) := by ring
        _ ≤ l.choose k * (l.choose s * k ^ s) := Nat.mul_le_mul_left _ hu
        _ = _ := by ring
    rcases Nat.eq_zero_or_pos l with hl0 | hl0
    · subst hl0
      have : k = 0 := by omega
      have : s = 0 := by omega
      subst_vars; simp [hc_def]
    have hlpos : (0 : ℝ) < (l : ℝ) ^ s := by positivity
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ hlpos, hc_def]
    exact_mod_cast hn
  have hp : (l.choose s : ℝ) ≤ (l : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s l
  have haR : A.card ≤ r := by simpa using Finset.card_le_univ A
  have hmom : ((∑ N ∈ F, ((Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card).choose s
      : ℕ) : ℝ) ≤ c ^ r * ((l : ℝ) ^ s / s.factorial * (((k : ℝ) / l) ^ A.card) ^ s) := by
    have h := u1_moment r l k s A
    have h' : ((∑ N ∈ F, ((Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card).choose s
      : ℕ) : ℝ) ≤ (l.choose s : ℝ) * (((l - s).choose (k - s) : ℕ) : ℝ) ^ A.card * c ^ (r - A.card) := by
      rw [hc_def]; exact_mod_cast h
    refine h'.trans ?_
    have hq0 : (0 : ℝ) ≤ (((l - s).choose (k - s) : ℕ) : ℝ) := by positivity
    calc (l.choose s : ℝ) * (((l - s).choose (k - s) : ℕ) : ℝ) ^ A.card * c ^ (r - A.card)
        ≤ ((l : ℝ) ^ s / s.factorial) * (c * ((k : ℝ) / l) ^ s) ^ A.card * c ^ (r - A.card) := by
          gcongr
      _ = (c ^ A.card * c ^ (r - A.card)) * ((l : ℝ) ^ s / s.factorial * (((k : ℝ) / l) ^ s) ^ A.card) := by
          rw [mul_pow]; ring
      _ = _ := by rw [pow_mul_pow_sub c haR, ← pow_mul, ← pow_mul, mul_comm s]
  have hpt : ∀ N ∈ F.filter (fun N => t < (Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card),
      (t - s) ^ s ≤ (s.factorial : ℝ) *
        (((Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card).choose s : ℕ) := by
    intro N hN
    set x := (Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card
    have hx : t < x := (Finset.mem_filter.1 hN).2
    have hsx : s ≤ x := by
      have : (s : ℝ) < x := hst.trans hx
      exact_mod_cast this.le
    have h1 := Nat.pow_sub_le_descFactorial x s
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
    have h2 : (((x + 1 - s : ℕ) : ℝ)) ^ s ≤ ((s.factorial * x.choose s : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((x + 1 - s : ℕ) : ℝ) = x + 1 - s := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h3] at h2
    push_cast at h2
    refine le_trans ?_ h2
    apply pow_le_pow_left₀ (by linarith)
    linarith
  set B := F.filter (fun N => t < (Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card)
  have key : (B.card : ℝ) * (t - s) ^ s ≤ c ^ r * ((l : ℝ) ^ s * (((k : ℝ) / l) ^ A.card) ^ s) := by
    have e1 : (B.card : ℝ) * (t - s) ^ s = ∑ N ∈ B, (t - s) ^ s := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [e1]
    have hf : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
    calc ∑ N ∈ B, (t - s) ^ s
        ≤ ∑ N ∈ B, (s.factorial : ℝ) *
          (((Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card).choose s : ℕ) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ N ∈ F, (s.factorial : ℝ) *
          (((Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card).choose s : ℕ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = (s.factorial : ℝ) * ((∑ N ∈ F,
          ((Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card).choose s : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]; push_cast; rfl
      _ ≤ (s.factorial : ℝ) * (c ^ r * ((l : ℝ) ^ s / s.factorial * (((k : ℝ) / l) ^ A.card) ^ s)) :=
          mul_le_mul_of_nonneg_left hmom hf.le
      _ = _ := by field_simp
  have hts : (0 : ℝ) < (t - s) ^ s := pow_pos (by linarith) s
  rw [div_pow, mul_pow, ← mul_div_assoc, le_div_iff₀ hts]
  exact key

/-- First moment bound: if the expected number of bad pairs is below one, a good graph exists. -/
theorem upper_comb (r l k : ℕ) (hkl : k ≤ l) (hl : 0 < l) (T : ℝ) (hT : 0 < T) (s : ℕ → ℕ)
    (hs : ∀ a ∈ Finset.Icc 1 r, T < a * l → (s a : ℝ) < T / a ∧ s a ≤ k)
    (hsum : ∑ a ∈ (Finset.Icc 1 r).filter (fun a : ℕ => T < a * l),
      (r.choose a : ℝ) * ((l : ℝ) * ((k : ℝ) / l) ^ a / (T / a - s a)) ^ (s a) < 1) :
    (minArea r l k : ℝ) ≤ T := by
  classical
  set F := Fintype.piFinset (fun _ : Fin r => Finset.powersetCard k (Finset.univ : Finset (Fin l)))
  set c : ℝ := (l.choose k : ℝ) with hc_def
  have hc : 0 < c := by rw [hc_def]; exact_mod_cast Nat.choose_pos hkl
  set Bs := (Finset.univ : Finset (Finset (Fin r))).filter
    (fun A => 1 ≤ A.card ∧ T < A.card * l)
  set f : ℕ → ℝ := fun a => ((l : ℝ) * ((k : ℝ) / l) ^ a / (T / a - s a)) ^ (s a)
  set badN := F.filter (fun N => ∃ A ∈ Bs,
    T / A.card < (Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card)
  have hsub : badN ⊆ Bs.biUnion (fun A => F.filter (fun N =>
      T / A.card < (Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card)) := by
    intro N hN
    obtain ⟨hNF, A, hA, hX⟩ := Finset.mem_filter.1 hN
    exact Finset.mem_biUnion.2 ⟨A, hA, Finset.mem_filter.2 ⟨hNF, hX⟩⟩
  have hcard1 : (badN.card : ℝ) ≤ ∑ A ∈ Bs, c ^ r * f A.card := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : (badN.card : ℝ) ≤ ∑ A ∈ Bs, ((F.filter (fun N =>
        T / A.card < (Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card)).card : ℝ) := by
      exact_mod_cast h1
    refine h2.trans (Finset.sum_le_sum ?_)
    intro A hA
    obtain ⟨h1A, hTA⟩ := (Finset.mem_filter.1 hA).2
    have hAr : A.card ≤ r := by simpa using Finset.card_le_univ A
    obtain ⟨hsa, hsk⟩ := hs A.card (Finset.mem_Icc.2 ⟨h1A, hAr⟩) hTA
    exact u1_bad r l k (s A.card) hkl A hsk (T / A.card) hsa
  have hcard2 : ∑ A ∈ Bs, c ^ r * f A.card = c ^ r *
      ∑ a ∈ (Finset.Icc 1 r).filter (fun a : ℕ => T < a * l), (r.choose a : ℝ) * f a := by
    rw [← Finset.mul_sum, Finset.sum_filter]
    congr 1
    rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
      (fun a => if 1 ≤ a ∧ T < a * l then f a else 0)]
    simp only [Finset.card_univ, Fintype.card_fin, smul_ite, smul_zero, nsmul_eq_mul]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h1, h3⟩
  have hFc : (F.card : ℝ) = c ^ r := by
    rw [hc_def, Fintype.card_piFinset]; simp
  have hlt : badN.card < F.card := by
    have : (badN.card : ℝ) < F.card := by
      rw [hFc]
      calc (badN.card : ℝ) ≤ c ^ r * ∑ a ∈ (Finset.Icc 1 r).filter (fun a : ℕ => T < a * l),
            (r.choose a : ℝ) * f a := hcard1.trans hcard2.le
        _ < c ^ r * 1 := mul_lt_mul_of_pos_left hsum (pow_pos hc r)
        _ = c ^ r := mul_one _
    exact_mod_cast this
  obtain ⟨N, hNF, hNb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hN : ∀ i, (N i).card = k := by
    intro i
    have := (Fintype.mem_piFinset.1 hNF) i
    exact (Finset.mem_powersetCard.1 this).2
  have hgood : ∀ A ∈ Bs,
      ¬ T / A.card < (Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card := by
    intro A hA hX
    exact hNb (Finset.mem_filter.2 ⟨hNF, A, hA, hX⟩)
  have hmax : maxArea N ≤ ⌊T⌋₊ := by
    unfold maxArea
    apply Finset.sup_le
    intro A _
    apply Nat.le_floor
    push_cast
    set x := (Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i)).card
    have hxl : (x : ℝ) ≤ l := by
      have : x ≤ l := by
        have h := Finset.card_le_univ (Finset.univ.filter (fun j : Fin l => ∀ i ∈ A, j ∈ N i))
        simpa using h
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · rw [h0]; simp; exact hT.le
    by_cases hTl : T < A.card * l
    · have hA : A ∈ Bs := Finset.mem_filter.2 ⟨Finset.mem_univ _, h0, hTl⟩
      have h := not_lt.1 (hgood A hA)
      have hap : (0 : ℝ) < A.card := by exact_mod_cast h0
      rw [le_div_iff₀ hap] at h
      linarith
    · replace hTl := not_lt.1 hTl
      calc (A.card : ℝ) * x ≤ A.card * l := mul_le_mul_of_nonneg_left hxl (by positivity)
        _ ≤ T := hTl
  have hmin : minArea r l k ≤ maxArea N := Nat.sInf_le ⟨N, hN, rfl⟩
  calc (minArea r l k : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast hmin.trans hmax
    _ ≤ T := Nat.floor_le hT.le

/-- Base bound: the Markov base is at most exp(-eta beta). -/
theorem ua_base_le (l d a b η s q : ℝ) (hl : 0 < l) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hη1 : η < 1) (hbe : 1 ≤ Real.exp 1 * b * (1 - η) ^ 2)
    (hs : s ≤ η * (b * l ^ 2 / d / a)) (hq : q ≤ Real.exp (-(a * d / l))) :
    l * q / (b * l ^ 2 / d / a - s) ≤ Real.exp (-(η * (a * d / l))) := by
  obtain ⟨β, hβ⟩ : ∃ β, β = a * d / l := ⟨_, rfl⟩
  rw [← hβ] at hq ⊢
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hTa : b * l ^ 2 / d / a = b * l / β := by rw [hβ]; field_simp
  rw [hTa] at hs ⊢
  have h1η : 0 < 1 - η := by linarith
  have hTp : 0 < b * l / β := by positivity
  have hD : (1 - η) * (b * l / β) ≤ b * l / β - s := by nlinarith
  have hDp : 0 < (1 - η) * (b * l / β) := by positivity
  -- x e^{-x} e ≤ 1 with x = (1 - η) β
  have hx := Real.add_one_le_exp ((1 - η) * β - 1)
  rw [Real.exp_sub] at hx
  have he := Real.exp_pos 1
  have hx2 : (1 - η) * β * Real.exp 1 ≤ Real.exp ((1 - η) * β) := by
    rw [le_div_iff₀ he] at hx; linarith
  have hsplit : Real.exp (-β) = Real.exp (-(η * β)) * Real.exp (-((1 - η) * β)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hinv : Real.exp ((1 - η) * β) * Real.exp (-((1 - η) * β)) = 1 := by
    rw [← Real.exp_add]; simp
  have hE := Real.exp_pos (-(η * β))
  have hE2 := Real.exp_pos (-((1 - η) * β))
  have key : (1 - η) * β * Real.exp 1 * Real.exp (-β) ≤ Real.exp (-(η * β)) := by
    rw [hsplit]
    have := mul_le_mul_of_nonneg_right hx2 (mul_pos hE hE2).le
    calc _ = Real.exp (-(η * β)) * ((1 - η) * β * Real.exp 1 * Real.exp (-((1 - η) * β))) := by ring
      _ ≤ Real.exp (-(η * β)) * (Real.exp ((1 - η) * β) * Real.exp (-((1 - η) * β))) := by
          apply mul_le_mul_of_nonneg_left _ hE.le
          exact mul_le_mul_of_nonneg_right hx2 hE2.le
      _ = _ := by rw [hinv, mul_one]
  -- beta e^{-beta} ≤ (1-η) b exp(-ηβ)
  have key2 : β * Real.exp (-β) ≤ (1 - η) * b * Real.exp (-(η * β)) := by
    have hb2 : 1 ≤ Real.exp 1 * (1 - η) * ((1 - η) * b) := by nlinarith
    have hp : 0 ≤ β * Real.exp (-β) := by positivity
    calc β * Real.exp (-β) ≤ β * Real.exp (-β) * (Real.exp 1 * (1 - η) * ((1 - η) * b)) :=
          le_mul_of_one_le_right hp hb2
      _ = ((1 - η) * β * Real.exp 1 * Real.exp (-β)) * ((1 - η) * b) := by ring
      _ ≤ Real.exp (-(η * β)) * ((1 - η) * b) :=
          mul_le_mul_of_nonneg_right key (by positivity)
      _ = _ := by ring
  calc l * q / (b * l / β - s) ≤ l * Real.exp (-β) / ((1 - η) * (b * l / β)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hq hl.le) hDp hD
    _ = β * Real.exp (-β) / ((1 - η) * b) := by field_simp
    _ ≤ Real.exp (-(η * β)) := by
        rw [div_le_iff₀ (by positivity)]; linarith

/-- Pointwise version of the first moment condition. -/
theorem ua_pointwise (r l k : ℕ) (hkl : k < l) (b η : ℝ) (hb : 0 < b) (hη : 0 < η)
    (hη1 : η ≤ 1 / 4) (hbe : 1 ≤ Real.exp 1 * b * (1 - η) ^ 2) (hk4 : (l : ℝ) ≤ 4 * k)
    (hr : 3 * (r : ℝ) < η ^ 2 * b * l) :
    ∃ s : ℕ → ℕ,
      let T := b * (l : ℝ) ^ 2 / ((l : ℝ) - k)
      (∀ a ∈ Finset.Icc 1 r, T < a * l → (s a : ℝ) < T / a ∧ s a ≤ k) ∧
      ∑ a ∈ (Finset.Icc 1 r).filter (fun a : ℕ => T < a * l),
        (r.choose a : ℝ) * ((l : ℝ) * ((k : ℝ) / l) ^ a / (T / a - s a)) ^ (s a) < 1 := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (Nat.zero_le k).trans_lt hkl
  have hkl' : (k : ℝ) < l := by exact_mod_cast hkl
  have hd : (0 : ℝ) < (l : ℝ) - k := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨T, hT⟩ : ∃ T, T = b * (l : ℝ) ^ 2 / ((l : ℝ) - k) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  refine ⟨fun a => ⌊η * (T / a)⌋₊, ?_⟩
  dsimp only
  rw [← hT]
  -- per-term facts
  have hfacts : ∀ a ∈ Finset.Icc 1 r, T < a * l →
      ((⌊η * (T / a)⌋₊ : ℕ) : ℝ) < T / a ∧ ⌊η * (T / a)⌋₊ ≤ k ∧
      (r.choose a : ℝ) * ((l : ℝ) * ((k : ℝ) / l) ^ a / (T / a - ⌊η * (T / a)⌋₊)) ^ (⌊η * (T / a)⌋₊)
        ≤ Real.exp (2 * r - η ^ 2 * b * l) := by
    intro a ha hTa
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.1 ha
    have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have ha2' : (a : ℝ) ≤ r := by exact_mod_cast ha2
    have ha0 : (0 : ℝ) < a := by linarith
    have hTa0 : 0 < T / a := by positivity
    set s := ⌊η * (T / a)⌋₊ with hs_def
    have hs1 : (s : ℝ) ≤ η * (T / a) := Nat.floor_le (by positivity)
    have hs2 : η * (T / a) - 1 < s := Nat.sub_one_lt_floor _
    have hTal : T / a < l := by rw [div_lt_iff₀ ha0]; linarith
    clear_value s
    have hηT : η * (T / a) < T / a := mul_lt_of_lt_one_left hTa0 (by linarith)
    have hηl : η * (T / a) ≤ η * l := mul_le_mul_of_nonneg_left hTal.le hη.le
    have hηl2 : η * (l : ℝ) ≤ 1 / 4 * l := mul_le_mul_of_nonneg_right hη1 hl.le
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · have : (s : ℝ) ≤ k := by linarith
      exact_mod_cast this
    · -- choose bound
      have hc : (r.choose a : ℝ) ≤ Real.exp r := by
        have h2 : (r.choose a : ℝ) ≤ 2 ^ r := by exact_mod_cast Nat.choose_le_two_pow r a
        have h3 : (2 : ℝ) ^ r ≤ Real.exp 1 ^ r := by
          apply pow_le_pow_left₀ (by norm_num)
          linarith [Real.add_one_le_exp 1]
        rw [← Real.exp_nat_mul, mul_one] at h3
        linarith
      -- q^a bound
      have hq0 : (0 : ℝ) ≤ ((k : ℝ) / l) ^ a := by positivity
      have hq : ((k : ℝ) / l) ^ a ≤ Real.exp (-(a * ((l : ℝ) - k) / l)) := by
        have e1 : (k : ℝ) / l = 1 - ((l : ℝ) - k) / l := by field_simp; ring
        have h1 : (k : ℝ) / l ≤ Real.exp (-(((l : ℝ) - k) / l)) := by
          rw [e1]; exact Real.one_sub_le_exp_neg _
        calc ((k : ℝ) / l) ^ a ≤ Real.exp (-(((l : ℝ) - k) / l)) ^ a :=
              pow_le_pow_left₀ (by positivity) h1 a
          _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hTd : T / a = b * (l : ℝ) ^ 2 / ((l : ℝ) - k) / a := by rw [hT]
      have hbase := ua_base_le (l : ℝ) ((l : ℝ) - k) a b η s (((k : ℝ) / l) ^ a) hl hd ha0 hb
        (by linarith) hbe (by rw [← hTd]; exact hs1) hq
      rw [← hTd] at hbase
      obtain ⟨β, hβ⟩ : ∃ β, β = (a : ℝ) * ((l : ℝ) - k) / l := ⟨_, rfl⟩
      rw [← hβ] at hbase
      have hβ0 : 0 ≤ β := by rw [hβ]; positivity
      have hβr : β ≤ r := by
        have : β ≤ a := by
          rw [hβ, div_le_iff₀ hl]; nlinarith
        linarith
      have hβT : β * (T / a) = b * l := by rw [hβ, hT]; field_simp
      have hden : 0 < T / a - s := by linarith
      have hB0 : 0 ≤ (l : ℝ) * ((k : ℝ) / l) ^ a / (T / a - s) := by positivity
      have hpow : ((l : ℝ) * ((k : ℝ) / l) ^ a / (T / a - s)) ^ s ≤ Real.exp (r - η ^ 2 * b * l) := by
        calc _ ≤ Real.exp (-(η * β)) ^ s := pow_le_pow_left₀ hB0 hbase s
          _ = Real.exp (s * (-(η * β))) := (Real.exp_nat_mul _ _).symm
          _ ≤ _ := by
            apply Real.exp_le_exp.2
            have hηβ : 0 ≤ η * β := by positivity
            have h5 : η * β * (η * (T / a) - 1) ≤ η * β * s :=
              mul_le_mul_of_nonneg_left hs2.le hηβ
            have h6 : η * β * (η * (T / a) - 1) = η ^ 2 * (β * (T / a)) - η * β := by ring
            rw [h6, hβT] at h5
            have h7 : η * β ≤ β := mul_le_of_le_one_left hβ0 (by linarith)
            have h8 : (s : ℝ) * (-(η * β)) = -(η * β * s) := by ring
            rw [h8]
            linarith
      calc (r.choose a : ℝ) * _ ≤ Real.exp r * Real.exp (r - η ^ 2 * b * l) :=
            mul_le_mul hc hpow (by positivity) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨fun a ha hTa => ⟨(hfacts a ha hTa).1, (hfacts a ha hTa).2.1⟩, ?_⟩
  calc _ ≤ ∑ a ∈ (Finset.Icc 1 r).filter (fun a : ℕ => T < a * l),
        Real.exp (2 * r - η ^ 2 * b * l) := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
        exact (hfacts a ha1 ha2).2.2
    _ = ((Finset.Icc 1 r).filter (fun a : ℕ => T < a * l)).card *
        Real.exp (2 * r - η ^ 2 * b * l) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (r : ℝ) * Real.exp (2 * r - η ^ 2 * b * l) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have : ((Finset.Icc 1 r).filter (fun a : ℕ => T < a * l)).card ≤ r :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast this
    _ ≤ Real.exp r * Real.exp (2 * r - η ^ 2 * b * l) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (r : ℝ)]
    _ = Real.exp (3 * r - η ^ 2 * b * l) := by rw [← Real.exp_add]; congr 1; ring
    _ < 1 := Real.exp_lt_one_iff.2 (by linarith)

/-- The first moment condition holds eventually for T = b L^2/(L-K), b > e^-1. -/
theorem upper_asym (R L K : ℕ → ℕ) (h0 : ∀ n, R n < K n ∧ K n < L n)
    (h1 : Tendsto (fun n => (K n : ℝ) / R n) atTop atTop)
    (h2 : Tendsto (fun n => (L n : ℝ) / ((R n : ℝ) * ((L n : ℝ) - K n))) atTop (𝓝 0))
    (h3 : Tendsto (fun n => (K n : ℝ) / L n) atTop (𝓝 1)) (b : ℝ) (hb : Real.exp (-1) < b)
    (hb1 : b < 1) :
    ∀ᶠ n in atTop, ∃ s : ℕ → ℕ,
      let T := b * (L n : ℝ) ^ 2 / ((L n : ℝ) - K n)
      (∀ a ∈ Finset.Icc 1 (R n), T < a * L n → (s a : ℝ) < T / a ∧ s a ≤ K n) ∧
      ∑ a ∈ (Finset.Icc 1 (R n)).filter (fun a : ℕ => T < a * L n),
        ((R n).choose a : ℝ) * ((L n : ℝ) * ((K n : ℝ) / L n) ^ a / (T / a - s a)) ^ (s a) < 1 := by
  have hb0 : 0 < b := (Real.exp_pos _).trans hb
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp 1 * b := ⟨_, rfl⟩
  have hE1 : 1 < E := by
    have := mul_lt_mul_of_pos_left hb (Real.exp_pos 1)
    rw [← Real.exp_add] at this; simp at this; rw [hE]; exact this
  obtain ⟨η, hη⟩ : ∃ η, η = (1 - 1 / E) / 4 := ⟨_, rfl⟩
  have hE0 : 0 < E := by linarith
  have hη0 : 0 < η := by
    rw [hη]; have : 1 / E < 1 := by rw [div_lt_one hE0]; exact hE1
    linarith
  have hη1 : η ≤ 1 / 4 := by
    rw [hη]; have : 0 < 1 / E := by positivity
    linarith
  have hbe : 1 ≤ Real.exp 1 * b * (1 - η) ^ 2 := by
    rw [← hE]
    have e1 : E * (1 - 2 * η) = (E + 1) / 2 := by rw [hη]; field_simp; ring
    nlinarith [sq_nonneg η]
  have hM : 0 < 3 / (η ^ 2 * b) := by positivity
  filter_upwards [h1.eventually_gt_atTop (3 / (η ^ 2 * b)),
    (tendsto_order.1 h3).1 (1 / 4) (by norm_num)] with n hn1 hn3
  obtain ⟨hrk, hkl⟩ := h0 n
  have hl : (0 : ℝ) < L n := by exact_mod_cast (Nat.zero_le _).trans_lt hkl
  have hkl' : (K n : ℝ) ≤ L n := by exact_mod_cast hkl.le
  have hR : 0 < R n := by
    rcases Nat.eq_zero_or_pos (R n) with h | h
    · simp [h] at hn1; linarith
    · exact h
  have hR' : (0 : ℝ) < R n := by exact_mod_cast hR
  have hk4 : (L n : ℝ) ≤ 4 * K n := by
    rw [lt_div_iff₀ hl] at hn3; linarith
  have hr : 3 * (R n : ℝ) < η ^ 2 * b * L n := by
    have hp : 0 < η ^ 2 * b := by positivity
    rw [lt_div_iff₀ hR'] at hn1
    have h5 := mul_lt_mul_of_pos_left hn1 hp
    have e : η ^ 2 * b * (3 / (η ^ 2 * b) * R n) = 3 * R n := by field_simp
    rw [e] at h5
    nlinarith
  exact ua_pointwise (R n) (L n) (K n) hkl b η hb0 hη0 hη1 hbe hk4 hr

/-- Asymptotic upper bound. -/
theorem upper_eventually (R L K : ℕ → ℕ) (h0 : ∀ n, R n < K n ∧ K n < L n)
    (h1 : Tendsto (fun n => (K n : ℝ) / R n) atTop atTop)
    (h2 : Tendsto (fun n => (L n : ℝ) / ((R n : ℝ) * ((L n : ℝ) - K n))) atTop (𝓝 0))
    (h3 : Tendsto (fun n => (K n : ℝ) / L n) atTop (𝓝 1)) (b : ℝ) (hb : Real.exp (-1) < b) :
    ∀ᶠ n in atTop, (minArea (R n) (L n) (K n) : ℝ) * ((L n : ℝ) - K n) / (L n : ℝ)^2 < b := by
  have he1 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have hm : Real.exp (-1) < min b 1 := lt_min hb he1
  have hb'1 : Real.exp (-1) < (Real.exp (-1) + min b 1) / 2 := by linarith
  have hb'2 : (Real.exp (-1) + min b 1) / 2 < min b 1 := by linarith
  have hb'b : (Real.exp (-1) + min b 1) / 2 < b := hb'2.trans_le (min_le_left _ _)
  have hb'one : (Real.exp (-1) + min b 1) / 2 < 1 := hb'2.trans_le (min_le_right _ _)
  have hb'pos : 0 < (Real.exp (-1) + min b 1) / 2 := (Real.exp_pos _).trans hb'1
  filter_upwards [upper_asym R L K h0 h1 h2 h3 _ hb'1 hb'one] with n hn
  obtain ⟨s, hs⟩ := hn
  simp only at hs
  obtain ⟨hs1, hs2⟩ := hs
  set c : ℝ := (Real.exp (-1) + min b 1) / 2 with hc
  have hKL : (K n : ℝ) < L n := by exact_mod_cast (h0 n).2
  have hL0 : 0 < L n := (Nat.zero_le _).trans_lt (h0 n).2
  have hL : (0 : ℝ) < L n := by exact_mod_cast hL0
  have hd : (0 : ℝ) < (L n : ℝ) - K n := by linarith
  have hT : 0 < c * (L n : ℝ) ^ 2 / ((L n : ℝ) - K n) := by positivity
  have hmin := upper_comb (R n) (L n) (K n) (h0 n).2.le hL0 _ hT s hs1 hs2
  have hle : (minArea (R n) (L n) (K n) : ℝ) * ((L n : ℝ) - K n) / (L n : ℝ) ^ 2 ≤ c := by
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right hmin hd.le
    have e : c * (L n : ℝ) ^ 2 / ((L n : ℝ) - K n) * ((L n : ℝ) - K n) = c * (L n : ℝ) ^ 2 :=
      div_mul_cancel₀ _ hd.ne'
    linarith
  linarith

end OMA.P_mo_278444

open OMA.P_mo_278444 in
theorem OMA.solution : type_of% @OMA.S_mo_278444.main := by
  intro R L K h0 h1 h2 h3
  exact tendsto_order.2 ⟨fun b hb => lower_eventually R L K h0 h1 h2 h3 b hb,
    fun b hb => upper_eventually R L K h0 h1 h2 h3 b hb⟩
