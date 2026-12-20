import OMAReductions.R_mo_506044_R3

namespace MO506044Transfer
open Finset OMA.S_mo_506044

private theorem chooseReal (n : ℕ) : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    rw [Nat.choose_one_right] at h
    have hr : ((n : ℝ) + 1) * (n : ℝ) = ((n + 1).choose 2 : ℝ) * 2 := by
      exact_mod_cast h
    push_cast
    nlinarith

private theorem pairSum {v : ℕ} (W A : Finset (Fin v)) (α β : ℝ) :
    (∑ e ∈ W.powersetCard 2, twoClass A α β e) =
      α * (W.card.choose 2 : ℝ) + (1 - α) * ((W ∩ A).card.choose 2 : ℝ) +
        (β - α) * ((W \ A).card.choose 2 : ℝ) := by
  classical
  have sub : (W.powersetCard 2).filter (fun e => e ⊆ A) = (W ∩ A).powersetCard 2 := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_inter_iff]
    tauto
  have dis : (W.powersetCard 2).filter (fun e => Disjoint e A) = (W \ A).powersetCard 2 := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    tauto
  calc
    _ = ∑ e ∈ W.powersetCard 2,
        (α + (if e ⊆ A then 1 - α else 0) + (if Disjoint e A then β - α else 0)) := by
      apply sum_congr rfl
      intro e he
      by_cases hs : e ⊆ A
      · have hd : ¬ Disjoint e A := by
          intro hd
          have hempty := disjoint_self.mp (hd.mono_right hs)
          have hcard := (mem_powersetCard.mp he).2
          simp [hempty] at hcard
        simp [twoClass, hs, hd]
      · by_cases hd : Disjoint e A <;> simp [twoClass, hs, hd]
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sub, dis]
      simp only [sum_const, nsmul_eq_mul, card_powersetCard]
      ring

private theorem boundary {v k : ℕ} (hk : 2 ≤ k) (hv : k ≤ v) (hb : k = 2 ∨ v ≤ k + 2) :
    ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      moment k 4 (twoClass A α β) = (moment k 2 (twoClass A α β)) ^ 2 := by
  classical
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := k)
    (by simpa using hv)
  let α : ℝ := -((k : ℝ) - 2) / 2
  let β : ℝ := ((k : ℝ) - 2) * ((k : ℝ) - 1) / 2
  let C : ℝ := (k.choose 2 : ℝ)
  have hC : 0 < C := by
    change (0 : ℝ) < (k.choose 2 : ℝ)
    exact_mod_cast Nat.choose_pos hk
  have sumAt (W : Finset (Fin v)) (hW : W.card = k) :
      (∑ e ∈ W.powersetCard 2, twoClass A α β e) = if W = A then C else 0 := by
    let j := (W \ A).card
    have hjs : j ≤ k := (card_le_card sdiff_subset).trans_eq hW
    have hjc : (W ∩ A).card + j = k := (card_inter_add_card_sdiff W A).trans hW
    have hjv : j ≤ v - k := by
      have hd : W \ A ⊆ univ \ A := sdiff_subset_sdiff_left A (subset_univ W)
      simpa [j, card_sdiff_of_subset (subset_univ A), hA] using card_le_card hd
    have hj : j ≤ 2 := by rcases hb with rfl | h <;> omega
    have hz : j = 0 ↔ W = A := by
      constructor
      · intro h
        have hs : W ⊆ A := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
        exact eq_of_subset_of_card_le hs (by rw [hA, hW])
      · rintro rfl
        simp [j]
    rw [pairSum, hW]
    have hh : ((W ∩ A).card : ℝ) + (j : ℝ) = (k : ℝ) := by exact_mod_cast hjc
    have hi : ((W ∩ A).card : ℝ) = (k : ℝ) - (j : ℝ) := by linarith
    change α * (k.choose 2 : ℝ) + (1 - α) * ((W ∩ A).card.choose 2 : ℝ) +
        (β - α) * (j.choose 2 : ℝ) = _
    unfold C
    simp only [chooseReal, hi, ← hz, α, β]
    interval_cases j <;> norm_num <;> ring
  have hmoment (p : ℕ) (hp : p ≠ 0) : moment k p (twoClass A α β) = C ^ p := by
    unfold moment
    calc
      _ = ∑ W ∈ (univ : Finset (Fin v)).powersetCard k, (if W = A then C ^ p else 0) := by
        apply sum_congr rfl
        intro W hW
        rw [sumAt W (mem_powersetCard.mp hW).2]
        split_ifs <;> simp [hp]
      _ = _ := by simp [hA]
  refine ⟨A, α, β, ?_, ?_⟩
  · rw [hmoment 2 (by decide)]
    positivity
  · rw [hmoment 4 (by decide), hmoment 2 (by decide)]
    ring


private noncomputable def c2 (t : ℝ) : ℝ := t * (t - 1) / 2

private theorem score {v : ℕ} (W B : Finset (Fin v)) (γ δ : ℝ) :
    (∑ e ∈ W.powersetCard 2, twoClass B γ δ e) =
      γ * c2 W.card + (1 - γ) * c2 (W ∩ B).card + (δ - γ) * c2 (W \ B).card := by
  rw [pairSum]
  simp only [chooseReal, c2]

private theorem momentK {v k : ℕ} (p : ℕ) (B : Finset (Fin v)) (γ δ : ℝ) :
    moment k p (twoClass B γ δ) = ∑ W ∈ (univ : Finset (Fin v)).powersetCard k,
      (γ * c2 k + (1 - γ) * c2 (W ∩ B).card + (δ - γ) * c2 (W \ B).card) ^ p := by
  unfold moment
  apply sum_congr rfl
  intro W hW
  rw [score, (mem_powersetCard.mp hW).2]

private theorem momentCompl {v k : ℕ} (hv : k ≤ v) (p : ℕ) (w : Finset (Fin v) → ℝ) :
    moment (v - k) p w = ∑ W ∈ (univ : Finset (Fin v)).powersetCard k,
      (∑ e ∈ Wᶜ.powersetCard 2, w e) ^ p := by
  unfold moment
  apply Finset.sum_nbij' (fun s => sᶜ) (fun s => sᶜ)
  · intro s hs
    simp [Finset.card_compl, (Finset.mem_powersetCard.mp hs).2, Nat.sub_sub_self hv]
  · intro s hs
    simp [Finset.card_compl, (Finset.mem_powersetCard.mp hs).2]
  · simp
  · simp
  · intro s _
    simp only [compl_compl]

private theorem cards {v k : ℕ} (A W : Finset (Fin v)) (hW : W.card = k) :
    ((W \ A).card : ℝ) = k - (W ∩ A).card ∧
    ((Wᶜ ∩ A).card : ℝ) = A.card - (W ∩ A).card ∧
    ((Wᶜ \ A).card : ℝ) = ((v - k : ℕ) : ℝ) - A.card + (W ∩ A).card ∧
    Wᶜ.card = v - k := by
  have h1 := card_inter_add_card_sdiff W A
  have h2 := card_inter_add_card_sdiff A W
  have h3 := card_inter_add_card_sdiff Wᶜ A
  have hc : Wᶜ.card = v - k := by rw [card_compl, Fintype.card_fin, hW]
  have e1 : A ∩ W = W ∩ A := inter_comm A W
  have e2 : A \ W = Wᶜ ∩ A := by ext z; simp [and_comm]
  rw [e1, e2] at h2
  rw [hc] at h3
  have r1 : ((W ∩ A).card : ℝ) + (W \ A).card = k := by exact_mod_cast h1.trans hW
  have r2 : ((W ∩ A).card : ℝ) + (Wᶜ ∩ A).card = A.card := by exact_mod_cast h2
  have r3 : ((Wᶜ ∩ A).card : ℝ) + (Wᶜ \ A).card = ((v - k : ℕ) : ℝ) := by exact_mod_cast h3
  refine ⟨by linarith, by linarith, by linarith, hc⟩

private noncomputable def Qf (v k : ℕ) (a α β t : ℝ) : ℝ :=
  α * c2 ((v - k : ℕ) : ℝ) + (1 - α) * c2 (a - t) + (β - α) * c2 (((v - k : ℕ) : ℝ) - a + t)

private theorem momentL {v k : ℕ} (hv : k ≤ v) (p : ℕ) (A : Finset (Fin v)) (α β : ℝ) :
    moment (v - k) p (twoClass A α β) = ∑ W ∈ (univ : Finset (Fin v)).powersetCard k,
      (Qf v k A.card α β (W ∩ A).card) ^ p := by
  rw [momentCompl hv]
  apply sum_congr rfl
  intro W hW
  obtain ⟨-, h2, h3, h4⟩ := cards A W (mem_powersetCard.mp hW).2
  rw [score, h2, h3, h4]
  try rfl

private theorem decomp (v k : ℕ) (hk : 2 ≤ k) (a α β t : ℝ) :
    Qf v k a α β t = Qf v k a α β k / c2 k * c2 t + Qf v k a α β 0 / c2 k * c2 (k - t) +
      ((Qf v k a α β k + Qf v k a α β 0) / (2 * c2 k) - (1 + β - 2 * α) / 2) *
        (t * (k - t)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := by intro h; linarith
  simp only [Qf, c2]
  field_simp
  ring

private theorem c2k_ne {k : ℕ} (hk : 2 ≤ k) : c2 (k : ℝ) ≠ 0 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold c2
  have : 0 < (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    apply div_pos _ (by norm_num)
    apply mul_pos <;> linarith
  exact this.ne'

private theorem alg (lam q ρ k t : ℝ) (hl : lam ≠ 0) :
    lam * c2 t + q * c2 (k - t) + ρ * (t * (k - t)) =
      lam * (ρ / lam * c2 k + (1 - ρ / lam) * c2 t + (q / lam - ρ / lam) * c2 (k - t)) := by
  have e1 : lam * (ρ / lam) = ρ := by field_simp
  have e2 : lam * (q / lam) = q := by field_simp
  have : lam * (ρ / lam * c2 k + (1 - ρ / lam) * c2 t + (q / lam - ρ / lam) * c2 (k - t)) =
      (lam * (ρ / lam)) * c2 k + (lam - lam * (ρ / lam)) * c2 t +
        (lam * (q / lam) - lam * (ρ / lam)) * c2 (k - t) := by ring
  rw [this, e1, e2]
  simp only [c2]
  ring

private theorem alg2 (k x t : ℝ) (ht : t ≠ 0) (hK : c2 k ≠ 0) :
    x * (k - x) + t = t / c2 k * ((1 + c2 k / t) * c2 k + (1 - (1 + c2 k / t)) * c2 x +
      (1 - (1 + c2 k / t)) * c2 (k - x)) := by
  have e : t / c2 k * (c2 k / t) = 1 := by field_simp
  have e' : t / c2 k * c2 k = t := by field_simp
  have : t / c2 k * ((1 + c2 k / t) * c2 k + (1 - (1 + c2 k / t)) * c2 x +
      (1 - (1 + c2 k / t)) * c2 (k - x)) = t / c2 k * c2 k + (t / c2 k * (c2 k / t)) * c2 k -
        (t / c2 k * (c2 k / t)) * (c2 x + c2 (k - x)) := by ring
  rw [this, e, e']
  simp only [c2]
  ring

private theorem four_le {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ S, f i ^ 4 ≤ (∑ i ∈ S, f i ^ 2) ^ 2 := by
  rw [sq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have h1 : f i ^ 2 ≤ ∑ j ∈ S, f j ^ 2 :=
    Finset.single_le_sum (f := fun j => f j ^ 2) (fun j _ => sq_nonneg _) hi
  have h2 : 0 ≤ f i ^ 2 := sq_nonneg _
  calc f i ^ 4 = f i ^ 2 * f i ^ 2 := by ring
    _ ≤ f i ^ 2 * ∑ j ∈ S, f j ^ 2 := mul_le_mul_of_nonneg_left h1 h2

private theorem ratio_eq {ι : Type*} (S : Finset ι) (F G : ι → ℝ) (c : ℝ) (hc : c ≠ 0)
    (h : ∀ i ∈ S, F i = c * G i) (hF : 0 < ∑ i ∈ S, F i ^ 2) :
    0 < ∑ i ∈ S, G i ^ 2 ∧
    (∑ i ∈ S, F i ^ 4) / (∑ i ∈ S, F i ^ 2) ^ 2 =
      (∑ i ∈ S, G i ^ 4) / (∑ i ∈ S, G i ^ 2) ^ 2 := by
  have e : ∀ p : ℕ, ∑ i ∈ S, F i ^ p = c ^ p * ∑ i ∈ S, G i ^ p := by
    intro p
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [h i hi, mul_pow])
  rw [e 2] at hF
  have hS : 0 ≤ ∑ i ∈ S, G i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hG : 0 < ∑ i ∈ S, G i ^ 2 := by
    rcases hS.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hF; simp at hF
  refine ⟨hG, ?_⟩
  rw [e 4, e 2]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hc2 hG.ne')) (pow_ne_zero 2 hG.ne')]
  ring

private theorem perturb {ι : Type*} (S : Finset ι) (g : ι → ℝ) (hg : ∀ i ∈ S, 0 ≤ g i)
    (i0 j0 : ι) (hi0 : i0 ∈ S) (hj0 : j0 ∈ S) (hp0 : 0 < g i0) (hp1 : 0 < g j0)
    (hne : g i0 ≠ g j0) :
    ∃ t : ℝ, t ≠ 0 ∧ 0 < ∑ i ∈ S, (g i + t) ^ 2 ∧
      (∑ i ∈ S, g i ^ 4) / (∑ i ∈ S, g i ^ 2) ^ 2 ≤
        (∑ i ∈ S, (g i + t) ^ 4) / (∑ i ∈ S, (g i + t) ^ 2) ^ 2 := by
  obtain ⟨M1, hM1⟩ : ∃ M, M = ∑ i ∈ S, g i := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = ∑ i ∈ S, g i ^ 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = ∑ i ∈ S, g i ^ 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = ∑ i ∈ S, g i ^ 4 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (S.card : ℝ) := ⟨_, rfl⟩
  -- strict comparison of moments
  let T : ι → ι → ℝ := fun i j => g i * g j * (g i + g j) * (g i - g j) ^ 2
  have hT : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ T i j := by
    intro i hi j hj
    exact mul_nonneg (mul_nonneg (mul_nonneg (hg i hi) (hg j hj))
      (add_nonneg (hg i hi) (hg j hj))) (sq_nonneg _)
  have hT0 : 0 < T i0 j0 := by
    have hsq : 0 < (g i0 - g j0) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
    exact mul_pos (mul_pos (mul_pos hp0 hp1) (by linarith)) hsq
  have hsumT : 0 < ∑ i ∈ S, ∑ j ∈ S, T i j := by
    have a1 : T i0 j0 ≤ ∑ j ∈ S, T i0 j :=
      Finset.single_le_sum (f := fun j => T i0 j) (fun j hj => hT i0 hi0 j hj) hj0
    have a2 : ∑ j ∈ S, T i0 j ≤ ∑ i ∈ S, ∑ j ∈ S, T i j :=
      Finset.single_le_sum (f := fun i => ∑ j ∈ S, T i j)
        (fun i hi => Finset.sum_nonneg (fun j hj => hT i hi j hj)) hi0
    linarith
  have key : 2 * (M3 * M2 - M4 * M1) = -∑ i ∈ S, ∑ j ∈ S, T i j := by
    have e1 : M3 * M2 = ∑ i ∈ S, ∑ j ∈ S, g i ^ 3 * g j ^ 2 := by
      rw [hM3, hM2, Finset.sum_mul_sum]
    have e1' : M3 * M2 = ∑ i ∈ S, ∑ j ∈ S, g j ^ 3 * g i ^ 2 := by
      rw [hM3, hM2, mul_comm (∑ i ∈ S, g i ^ 3), Finset.sum_mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _))
    have e2 : M4 * M1 = ∑ i ∈ S, ∑ j ∈ S, g i ^ 4 * g j := by
      rw [hM4, hM1, Finset.sum_mul_sum]
    have e2' : M4 * M1 = ∑ i ∈ S, ∑ j ∈ S, g j ^ 4 * g i := by
      rw [hM4, hM1, mul_comm (∑ i ∈ S, g i ^ 4), Finset.sum_mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _))
    have ex : -∑ i ∈ S, ∑ j ∈ S, T i j = ∑ i ∈ S, ∑ j ∈ S,
        (g i ^ 3 * g j ^ 2 + g j ^ 3 * g i ^ 2 - g i ^ 4 * g j - g j ^ 4 * g i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [T]
      ring
    rw [ex]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← e1, ← e1', ← e2, ← e2']
    ring
  have hD : M3 * M2 - M4 * M1 < 0 := by linarith
  have hM2pos : 0 < M2 := by
    have : g i0 ^ 2 ≤ M2 := by
      rw [hM2]
      exact Finset.single_le_sum (f := fun j => g j ^ 2) (fun j _ => sq_nonneg _) hi0
    nlinarith
  -- expansions
  have e4 : ∀ t : ℝ, ∑ i ∈ S, (g i + t) ^ 4 =
      M4 + 4 * t * M3 + 6 * t ^ 2 * M2 + 4 * t ^ 3 * M1 + t ^ 4 * N := by
    intro t
    have : ∀ i ∈ S, (g i + t) ^ 4 =
        g i ^ 4 + (4 * t) * g i ^ 3 + (6 * t ^ 2) * g i ^ 2 + (4 * t ^ 3) * g i + t ^ 4 :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hM1, hM2, hM3, hM4, hN]
    ring
  have e2 : ∀ t : ℝ, ∑ i ∈ S, (g i + t) ^ 2 = M2 + 2 * t * M1 + t ^ 2 * N := by
    intro t
    have : ∀ i ∈ S, (g i + t) ^ 2 = g i ^ 2 + (2 * t) * g i + t ^ 2 := fun i _ => by ring
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hM1, hM2, hN]
    ring
  -- choose a small negative shift
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = M3 * M2 - M4 * M1 := ⟨_, rfl⟩
  rw [← hDdef] at hD
  obtain ⟨c2', hc2'⟩ : ∃ c : ℝ, c = 6 * M2 ^ 3 - M4 * (4 * M1 ^ 2 + 2 * M2 * N) := ⟨_, rfl⟩
  obtain ⟨c3', hc3'⟩ : ∃ c : ℝ, c = 4 * M1 * M2 ^ 2 - 4 * M4 * M1 * N := ⟨_, rfl⟩
  obtain ⟨c4', hc4'⟩ : ∃ c : ℝ, c = N * M2 ^ 2 - M4 * N ^ 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = |c2'| + |c3'| + |c4'| + 1 := ⟨_, rfl⟩
  have hEpos : 0 < E := by rw [hE]; positivity
  have hA : 0 < -2 * M2 * D := by nlinarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min 1 (-2 * M2 * D / E) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min one_pos (div_pos hA hEpos)
  have hε1 : ε ≤ 1 := by rw [hε]; exact min_le_left _ _
  have hεE : ε * E ≤ -2 * M2 * D := by
    have : ε ≤ -2 * M2 * D / E := by rw [hε]; exact min_le_right _ _
    rwa [le_div_iff₀ hEpos] at this
  have hP : M2 ^ 2 * (∑ i ∈ S, (g i + -ε) ^ 4) - M4 * (∑ i ∈ S, (g i + -ε) ^ 2) ^ 2 =
      -4 * M2 * D * ε + c2' * ε ^ 2 - c3' * ε ^ 3 + c4' * ε ^ 4 := by
    rw [e4, e2, hDdef, hc2', hc3', hc4']
    ring
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hε3' : 0 ≤ ε ^ 3 := pow_nonneg hε0.le 3
  have hε4' : 0 ≤ ε ^ 4 := pow_nonneg hε0.le 4
  have hε3 : ε ^ 3 ≤ ε ^ 2 := by
    have h1 : ε ^ 2 - ε ^ 3 = ε ^ 2 * (1 - ε) := by ring
    have h2 : 0 ≤ ε ^ 2 * (1 - ε) := mul_nonneg hε2 (by linarith)
    linarith
  have hε4 : ε ^ 4 ≤ ε ^ 2 := by
    have h1 : ε ^ 2 - ε ^ 4 = ε ^ 2 * ((1 - ε) * (1 + ε)) := by ring
    have h2 : 0 ≤ ε ^ 2 * ((1 - ε) * (1 + ε)) :=
      mul_nonneg hε2 (mul_nonneg (by linarith) (by linarith))
    linarith
  have a2 : -|c2'| * ε ^ 2 ≤ c2' * ε ^ 2 := by
    have h1 := neg_abs_le c2'
    have h2 : 0 ≤ (c2' + |c2'|) * ε ^ 2 := mul_nonneg (by linarith) hε2
    linarith
  have a3 : -|c3'| * ε ^ 2 ≤ -c3' * ε ^ 3 := by
    have h1 := le_abs_self c3'
    have h2 := abs_nonneg c3'
    have h3 : 0 ≤ (|c3'| - c3') * ε ^ 3 := mul_nonneg (by linarith) hε3'
    have h4 : 0 ≤ |c3'| * (ε ^ 2 - ε ^ 3) := mul_nonneg h2 (by linarith)
    linarith
  have a4 : -|c4'| * ε ^ 2 ≤ c4' * ε ^ 4 := by
    have h1 := neg_abs_le c4'
    have h2 := abs_nonneg c4'
    have h3 : 0 ≤ (c4' + |c4'|) * ε ^ 4 := mul_nonneg (by linarith) hε4'
    have h4 : 0 ≤ |c4'| * (ε ^ 2 - ε ^ 4) := mul_nonneg h2 (by linarith)
    linarith
  have hb1 : (|c2'| + |c3'| + |c4'|) * ε ^ 2 ≤ E * ε ^ 2 := by
    have : E * ε ^ 2 - (|c2'| + |c3'| + |c4'|) * ε ^ 2 = ε ^ 2 := by rw [hE]; ring
    linarith
  have hb2 : E * ε ^ 2 ≤ (-2 * M2 * D) * ε := by
    have h1 := mul_le_mul_of_nonneg_right hεE hε0.le
    have h2 : E * ε ^ 2 = ε * E * ε := by ring
    linarith
  have hpos : 0 < (-2 * M2 * D) * ε := mul_pos hA hε0
  have hPpos : 0 < M2 ^ 2 * (∑ i ∈ S, (g i + -ε) ^ 4) - M4 * (∑ i ∈ S, (g i + -ε) ^ 2) ^ 2 := by
    rw [hP]
    linarith
  have hS2 : 0 < ∑ i ∈ S, (g i + -ε) ^ 2 := by
    have hnn : 0 ≤ ∑ i ∈ S, (g i + -ε) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    rcases hnn.lt_or_eq with h | h
    · exact h
    · exfalso
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (g i + -ε))).mp h.symm
      have h4 : ∑ i ∈ S, (g i + -ε) ^ 4 = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have : (g i + -ε) ^ 4 = ((g i + -ε) ^ 2) ^ 2 := by ring
        rw [this, hz i hi]; ring
      rw [h4, ← h] at hPpos
      simp at hPpos
  refine ⟨-ε, neg_ne_zero.mpr hε0.ne', hS2, ?_⟩
  rw [← hM2, ← hM4, div_le_div_iff₀ (pow_pos hM2pos 2) (pow_pos hS2 2)]
  nlinarith

private theorem exists_slice {v : ℕ} (A : Finset (Fin v)) (k n : ℕ) (h1 : n ≤ A.card)
    (h2 : n ≤ k) (h3 : k - n ≤ v - A.card) :
    ∃ W ∈ (univ : Finset (Fin v)).powersetCard k, (W ∩ A).card = n := by
  have hc : Aᶜ.card = v - A.card := by rw [card_compl, Fintype.card_fin]
  obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq h1
  obtain ⟨R, hR, hRc⟩ := Finset.exists_subset_card_eq (s := Aᶜ) (n := k - n) (by rw [hc]; exact h3)
  have hd : Disjoint P R :=
    Finset.disjoint_left.mpr (fun z hzP hzR => (mem_compl.mp (hR hzR)) (hP hzP))
  refine ⟨P ∪ R, ?_, ?_⟩
  · rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    rw [card_union_of_disjoint hd, hPc, hRc]
    omega
  · have : (P ∪ R) ∩ A = P := by
      ext z
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hz⟩
        · exact h
        · exact absurd hz (mem_compl.mp (hR h))
      · intro h
        exact ⟨Or.inl h, hP h⟩
    rw [this, hPc]

theorem transfer : OMA.R_mo_506044_R3.H2 := by
  intro v k hl hlk hkv A α β hpos
  have hk : 2 ≤ k := by omega
  by_cases h2 : v - k = 2
  · obtain ⟨B, γ, δ, hB, hr⟩ := boundary hk hkv (Or.inr (by omega))
    refine ⟨B, γ, δ, hB, ?_⟩
    rw [hr, div_self (pow_pos hB 2).ne']
    exact (div_le_one (pow_pos hpos 2)).mpr (by unfold moment; exact four_le _ _)
  have hl3 : 3 ≤ v - k := by omega
  have hK : c2 (k : ℝ) ≠ 0 := c2k_ne hk
  set S := (univ : Finset (Fin v)).powersetCard k with hS
  have hF : 0 < ∑ W ∈ S, (Qf v k A.card α β (W ∩ A).card) ^ 2 := by
    have h := hpos
    rw [momentL hkv] at h
    exact h
  rw [momentL hkv 4, momentL hkv 2]
  have hdiff : ∀ W ∈ S, ((W \ A).card : ℝ) = k - (W ∩ A).card :=
    fun W hW => (cards A W (mem_powersetCard.mp hW).2).1
  have hAc1 : ∀ W : Finset (Fin v), W ∩ Aᶜ = W \ A := fun W => by ext z; simp
  have hAc2 : ∀ W : Finset (Fin v), W \ Aᶜ = W ∩ A := fun W => by ext z; simp
  set qk := Qf v k A.card α β k with hqk
  set q0 := Qf v k A.card α β 0 with hq0
  set ρ := (qk + q0) / (2 * c2 k) - (1 + β - 2 * α) / 2 with hρ
  have hid : ∀ t, Qf v k A.card α β t = qk / c2 k * c2 t + q0 / c2 k * c2 (k - t) +
      ρ * (t * (k - t)) := fun t => decomp v k hk A.card α β t
  by_cases hqk0 : qk ≠ 0
  · -- exact transfer with the same vertex class
    have hl : qk / c2 k ≠ 0 := div_ne_zero hqk0 hK
    refine ⟨A, ρ / (qk / c2 k), q0 / c2 k / (qk / c2 k), ?_⟩
    rw [momentK 4, momentK 2, ← hS]
    obtain ⟨hp, he⟩ := ratio_eq S (fun W => Qf v k A.card α β (W ∩ A).card)
      (fun W => ρ / (qk / c2 k) * c2 k + (1 - ρ / (qk / c2 k)) * c2 (W ∩ A).card +
        (q0 / c2 k / (qk / c2 k) - ρ / (qk / c2 k)) * c2 (W \ A).card)
      (qk / c2 k) hl (fun W hW => by
        try simp only
        rw [hid, hdiff W hW]
        exact alg _ _ _ _ _ hl) hF
    exact ⟨hp, he.le⟩
  push_neg at hqk0
  by_cases hq00 : q0 ≠ 0
  · -- exact transfer with the complementary vertex class
    have hl : q0 / c2 k ≠ 0 := div_ne_zero hq00 hK
    refine ⟨Aᶜ, ρ / (q0 / c2 k), qk / c2 k / (q0 / c2 k), ?_⟩
    rw [momentK 4, momentK 2, ← hS]
    simp only [hAc1, hAc2]
    obtain ⟨hp, he⟩ := ratio_eq S (fun W => Qf v k A.card α β (W ∩ A).card)
      (fun W => ρ / (q0 / c2 k) * c2 k + (1 - ρ / (q0 / c2 k)) * c2 (W \ A).card +
        (qk / c2 k / (q0 / c2 k) - ρ / (q0 / c2 k)) * c2 (W ∩ A).card)
      (q0 / c2 k) hl (fun W hW => by
        try simp only
        rw [hid, hdiff W hW]
        have := alg (q0 / c2 k) (qk / c2 k) ρ k (k - (W ∩ A).card) hl
        rw [sub_sub_cancel] at this
        rw [← this]
        ring) hF
    exact ⟨hp, he.le⟩
  push_neg at hq00
  -- degenerate case: the transferred score is a multiple of the crossing count
  set ρ0 := -(1 + β - 2 * α) / 2 with hρ0
  have hdeg : ∀ t, Qf v k A.card α β t = ρ0 * (t * (k - t)) := by
    intro t
    rw [hid, hqk0, hq00, hρ, hqk0, hq00, hρ0]
    ring
  have hρne : ρ0 ≠ 0 := by
    intro h0
    have : ∑ W ∈ S, (Qf v k A.card α β (W ∩ A).card) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro W _
      rw [hdeg, h0]; ring
    rw [this] at hF
    exact lt_irrefl _ hF
  by_cases ha1 : A.card ≤ 1
  · refine ⟨A, 1, 0, ?_⟩
    rw [momentK 4, momentK 2, ← hS]
    obtain ⟨hp, he⟩ := ratio_eq S (fun W => Qf v k A.card α β (W ∩ A).card)
      (fun W => 1 * c2 k + (1 - 1) * c2 (W ∩ A).card + (0 - 1) * c2 (W \ A).card)
      ρ0 hρne (fun W hW => by
        try simp only
        rw [hdeg, hdiff W hW]
        have hle : (W ∩ A).card ≤ 1 := (card_le_card inter_subset_right).trans ha1
        rcases (show (W ∩ A).card = 0 ∨ (W ∩ A).card = 1 by omega) with h | h <;>
          rw [h] <;> simp only [c2, Nat.cast_zero, Nat.cast_one] <;> ring) hF
    exact ⟨hp, he.le⟩
  push_neg at ha1
  by_cases ha2 : v - 1 ≤ A.card
  · refine ⟨Aᶜ, 1, 0, ?_⟩
    rw [momentK 4, momentK 2, ← hS]
    simp only [hAc1, hAc2]
    obtain ⟨hp, he⟩ := ratio_eq S (fun W => Qf v k A.card α β (W ∩ A).card)
      (fun W => 1 * c2 k + (1 - 1) * c2 (W \ A).card + (0 - 1) * c2 (W ∩ A).card)
      ρ0 hρne (fun W hW => by
        try simp only
        rw [hdeg]
        have hd := hdiff W hW
        have hx : ((W ∩ A).card : ℝ) = k - (W \ A).card := by linarith
        rw [hx]
        have hsub : W \ A ⊆ Aᶜ := fun z hz => mem_compl.mpr (mem_sdiff.mp hz).2
        have hle : (W \ A).card ≤ 1 := by
          have := card_le_card hsub
          rw [card_compl, Fintype.card_fin] at this
          omega
        rcases (show (W \ A).card = 0 ∨ (W \ A).card = 1 by omega) with h | h <;>
          rw [h] <;> simp only [c2, Nat.cast_zero, Nat.cast_one] <;> ring) hF
    exact ⟨hp, he.le⟩
  push_neg at ha2
  -- generic degenerate case: perturb the crossing count by a constant
  obtain ⟨n1, hn1, hn2, hn3, hn4, hn5⟩ : ∃ n1 : ℕ, 1 ≤ n1 ∧ n1 + 1 ≤ A.card ∧ n1 + 2 ≤ k ∧
      A.card ≤ n1 + (v - k) ∧ 2 * n1 + 1 ≠ k := by
    rcases Nat.lt_or_ge A.card (v - k + 2) with h | h
    · exact ⟨1, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hk' : 2 * (A.card - (v - k)) + 1 = k
      · exact ⟨A.card - (v - k) + 1, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨A.card - (v - k), by omega, by omega, by omega, by omega, hk'⟩
  obtain ⟨W1, hW1S, hW1⟩ := exists_slice A k n1 (by omega) (by omega) (by omega)
  obtain ⟨W2, hW2S, hW2⟩ := exists_slice A k (n1 + 1) (by omega) (by omega) (by omega)
  let g : Finset (Fin v) → ℝ := fun W => ((W ∩ A).card : ℝ) * (k - (W ∩ A).card)
  have hg : ∀ W ∈ S, 0 ≤ g W := by
    intro W hW
    have hc : (W ∩ A).card ≤ k :=
      (card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp hW).2
    have hc' : ((W ∩ A).card : ℝ) ≤ k := by exact_mod_cast hc
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hn1r : (1 : ℝ) ≤ n1 := by exact_mod_cast hn1
  have hn3r : (n1 : ℝ) + 2 ≤ k := by exact_mod_cast hn3
  have hg1 : g W1 = (n1 : ℝ) * (k - n1) := by simp only [g, hW1]
  have hg2 : g W2 = ((n1 : ℝ) + 1) * (k - (n1 + 1)) := by simp only [g, hW2, Nat.cast_add, Nat.cast_one]
  have hp1 : 0 < g W1 := by rw [hg1]; apply mul_pos <;> linarith
  have hp2 : 0 < g W2 := by rw [hg2]; apply mul_pos <;> linarith
  have hne : g W1 ≠ g W2 := by
    rw [hg1, hg2]
    intro heq
    have : ((2 * n1 + 1 : ℕ) : ℝ) = (k : ℝ) := by push_cast; linear_combination heq
    exact hn5 (by exact_mod_cast this)
  obtain ⟨t, ht, hS2, hle⟩ := perturb S g hg W1 W2 hW1S hW2S hp1 hp2 hne
  refine ⟨A, 1 + c2 k / t, 1, ?_⟩
  rw [momentK 4, momentK 2, ← hS]
  obtain ⟨hp, he⟩ := ratio_eq S (fun W => Qf v k A.card α β (W ∩ A).card) g ρ0 hρne
    (fun W _ => by simp only [g]; rw [hdeg]) hF
  obtain ⟨hp', he'⟩ := ratio_eq S (fun W => g W + t)
    (fun W => (1 + c2 k / t) * c2 k + (1 - (1 + c2 k / t)) * c2 (W ∩ A).card +
        (1 - (1 + c2 k / t)) * c2 (W \ A).card)
    (t / c2 k) (div_ne_zero ht hK) (fun W hW => by
      simp only [g]
      rw [hdiff W hW]
      exact alg2 _ _ _ ht hK) hS2
  refine ⟨hp', ?_⟩
  beta_reduce at he he'
  rw [he, ← he']
  exact hle

end MO506044Transfer

theorem OMA.solution : OMA.R_mo_506044_R3.H2 := MO506044Transfer.transfer
