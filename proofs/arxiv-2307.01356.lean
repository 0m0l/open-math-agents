import OMAStatements.S_arxiv_2307_01356
import Mathlib

open OMA.S_arxiv_2307_01356

noncomputable def WW (k : ℕ) (p : ℝ) (S : Finset (Fin k)) : ℝ := p ^ S.card * (1 - p) ^ (k - S.card)

lemma WW_nonneg {k : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : Finset (Fin k)) : 0 ≤ WW k p S := by
  unfold WW
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma sum_WW (k : ℕ) (p : ℝ) : ∑ S : Finset (Fin k), WW k p S = 1 := by
  have := Finset.sum_pow_mul_eq_add_pow p (1 - p) (Finset.univ : Finset (Fin k))
  simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, add_sub_cancel, one_pow] at this
  exact this

noncomputable def gg (k : ℕ) (p : ℝ) (a : Fin k) : ℝ :=
  ∑ S : Finset (Fin k), if a ∈ S then WW k p S / (S.card : ℝ) else 0

lemma gg_symm (k : ℕ) (p : ℝ) (a b : Fin k) : gg k p a = gg k p b := by
  unfold gg
  rw [← Equiv.sum_comp (Equiv.finsetCongr (Equiv.swap a b))
    (fun S : Finset (Fin k) => if b ∈ S then WW k p S / (S.card : ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro S _
  have hc : ((Equiv.finsetCongr (Equiv.swap a b)) S).card = S.card := by
    simp [Equiv.finsetCongr_apply]
  have hm : b ∈ (Equiv.finsetCongr (Equiv.swap a b)) S ↔ a ∈ S := by
    simp [Equiv.finsetCongr_apply]
  have hw : WW k p ((Equiv.finsetCongr (Equiv.swap a b)) S) = WW k p S := by
    unfold WW; rw [hc]
  simp only [hm, hc, hw]

lemma gg_val (k : ℕ) (p : ℝ) (a : Fin k) : gg k p a = (1 - (1 - p) ^ k) / k := by
  have hk : 0 < k := Fin.pos a
  have hterm : ∀ S : Finset (Fin k),
      ∑ a' : Fin k, (if a' ∈ S then WW k p S / (S.card : ℝ) else 0)
        = WW k p S - if S = ∅ then WW k p S else 0 := by
    intro S
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    by_cases h : S = ∅
    · subst h; simp
    · have : (S.card : ℝ) ≠ 0 := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
        positivity
      simp [h]; field_simp
  have hsum : ∑ a' : Fin k, gg k p a' = 1 - (1 - p) ^ k := by
    unfold gg
    rw [Finset.sum_comm]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, sum_WW, Finset.sum_ite_eq']
    simp [WW]
  have : ∑ a' : Fin k, gg k p a' = k * gg k p a := by
    rw [Finset.sum_congr rfl (fun a' _ => gg_symm k p a' a)]; simp
  have hk' : (k : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

lemma prod_form {n k : ℕ} (p : ℝ) (x : Fin n → Finset (Fin k)) :
    p ^ (∑ i, (x i).card) * (1 - p) ^ (n * k - ∑ i, (x i).card) = ∏ i, WW k p (x i) := by
  unfold WW
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  congr 2
  rw [Finset.sum_tsub_distrib]
  · simp
  · intro i _
    simpa using Finset.card_le_univ (x i)

theorem aux (k n : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (A : Finset (Fin n → Fin k)) :
    (A.card : ℝ) * ((1 - (1 - p) ^ k) / k) ^ n ≤ muP n k p (upClosure (embed A)) := by
  classical
  unfold muP
  simp_rw [prod_form]
  rw [upClosure, Finset.sum_filter]
  calc (A.card : ℝ) * ((1 - (1 - p) ^ k) / k) ^ n
      = ∑ x : Fin n → Finset (Fin k), ∑ z ∈ A,
          ∏ i, (if z i ∈ x i then WW k p (x i) / ((x i).card : ℝ) else 0) := by
        rw [Finset.sum_comm]
        have : ∀ z : Fin n → Fin k, ∑ x : Fin n → Finset (Fin k),
            ∏ i, (if z i ∈ x i then WW k p (x i) / ((x i).card : ℝ) else 0)
              = ((1 - (1 - p) ^ k) / k) ^ n := by
          intro z
          have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Finset (Fin k))))
            (fun i S => if z i ∈ S then WW k p S / (S.card : ℝ) else 0)
          rw [Fintype.piFinset_univ] at h
          rw [← h]
          have e : ∏ i : Fin n, ∑ S : Finset (Fin k),
              (if z i ∈ S then WW k p S / (S.card : ℝ) else 0) = ∏ i, gg k p (z i) := rfl
          rw [e, Finset.prod_congr rfl (fun i _ => gg_val k p (z i))]
          simp [div_pow]
        simp [Finset.sum_const, this]
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x _
        have hP : 0 ≤ ∏ i, WW k p (x i) := Finset.prod_nonneg (fun i _ => WW_nonneg hp.le hp1 _)
        set T := A.filter (fun z => ∀ i, z i ∈ x i) with hT
        have e1 : ∑ z ∈ A, ∏ i, (if z i ∈ x i then WW k p (x i) / ((x i).card : ℝ) else 0)
            = (T.card : ℝ) * ((∏ i, WW k p (x i)) / ∏ i, ((x i).card : ℝ)) := by
          simp_rw [Finset.prod_ite_zero]
          simp only [Finset.mem_univ, true_implies]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.prod_div_distrib]
        rw [e1]
        by_cases hex : ∃ y ∈ embed A, ∀ i, y i ⊆ x i
        · rw [if_pos hex]
          have hle : (T.card : ℝ) ≤ ∏ i, ((x i).card : ℝ) := by
            have : T ⊆ Fintype.piFinset (fun i => x i) := by
              intro z hz
              rw [Fintype.mem_piFinset]
              exact (Finset.mem_filter.mp hz).2
            have h2 := Finset.card_le_card this
            rw [Fintype.card_piFinset] at h2
            exact_mod_cast h2
          have hD : 0 ≤ ∏ i, ((x i).card : ℝ) := Finset.prod_nonneg (fun i _ => by positivity)
          have h3 := div_le_one_of_le₀ hle hD
          calc (T.card : ℝ) * ((∏ i, WW k p (x i)) / ∏ i, ((x i).card : ℝ))
              = (∏ i, WW k p (x i)) * ((T.card : ℝ) / ∏ i, ((x i).card : ℝ)) := by ring
            _ ≤ (∏ i, WW k p (x i)) * 1 := by gcongr
            _ = _ := mul_one _
        · rw [if_neg hex]
          have : T = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro z hz
            rw [hT, Finset.mem_filter] at hz
            apply hex
            refine ⟨fun i => {z i}, Finset.mem_image.mpr ⟨z, hz.1, rfl⟩, ?_⟩
            intro i
            simpa using hz.2 i
          rw [this]; simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_01356.main := by
  intro k n p hp hp1 A
  have h := aux k n p hp hp1 A
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : A = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro z _
        exact Fin.elim0 (z ⟨0, hn⟩)
      subst this
      simp [hn.ne']
    · have hc : 0 < 1 - (1 - p) ^ k := by
        have : (1 - p) ^ k < 1 := pow_lt_one₀ (by linarith) (by linarith) hk.ne'
        linarith
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
