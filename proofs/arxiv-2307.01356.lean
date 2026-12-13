import OMAStatements.S_arxiv_2307_01356
import Mathlib

namespace A2307P

open Finset

noncomputable def h (k : ℕ) (p : ℝ) (T : Finset (Fin k)) : ℝ := p ^ T.card * (1 - p) ^ (k - T.card)

noncomputable def g (k : ℕ) (p : ℝ) (a : Fin k) (T : Finset (Fin k)) : ℝ :=
  if a ∈ T then h k p T / T.card else 0

lemma h_nonneg {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : Finset (Fin k)) :
    0 ≤ h k p T :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

lemma g_nonneg {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : Fin k) (T : Finset (Fin k)) :
    0 ≤ g k p a T := by
  unfold g
  split_ifs
  · exact div_nonneg (h_nonneg hp0 hp1 T) (Nat.cast_nonneg _)
  · exact le_refl 0

lemma m_eq {n k : ℕ} (p : ℝ) (x : Fin n → Finset (Fin k)) :
    p ^ (∑ i, (x i).card) * (1 - p) ^ (n * k - ∑ i, (x i).card) = ∏ i, h k p (x i) := by
  unfold h
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  congr 2
  have hle : ∀ i, (x i).card ≤ k := fun i => (card_le_univ _).trans (by simp)
  have h1 : ∑ i, (k - (x i).card) + ∑ i, (x i).card = n * k := by
    rw [← sum_add_distrib]
    rw [Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hle i))]
    simp
  omega

lemma sum_g_eq {k : ℕ} (p : ℝ) (T : Finset (Fin k)) :
    ∑ a, g k p a T = if T = ∅ then 0 else h k p T := by
  simp only [g]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hT
  · simp [hT]
  · have hc : (T.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)).ne'
    field_simp

lemma sum_g_le {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : Finset (Fin k)) :
    ∑ a, g k p a T ≤ h k p T := by
  rw [sum_g_eq]
  split_ifs
  · exact h_nonneg hp0 hp1 T
  · exact le_refl _

lemma sum_h {k : ℕ} (p : ℝ) : ∑ T : Finset (Fin k), h k p T = 1 := by
  unfold h
  have := Finset.sum_pow_mul_eq_add_pow p (1 - p) (Finset.univ : Finset (Fin k))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
  rw [this]
  simp

lemma sum_S_total {k : ℕ} (p : ℝ) :
    ∑ b : Fin k, ∑ T, g k p b T = 1 - (1 - p) ^ k := by
  rw [Finset.sum_comm]
  simp_rw [sum_g_eq]
  have : ∀ T : Finset (Fin k), (if T = ∅ then 0 else h k p T) =
      h k p T - (if T = ∅ then h k p T else 0) := by
    intro T; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_sub_distrib, sum_h, Finset.sum_ite_eq']
  simp [h]

lemma S_sym {k : ℕ} (p : ℝ) (a b : Fin k) : ∑ T, g k p a T = ∑ T, g k p b T := by
  apply Fintype.sum_equiv (Equiv.finsetCongr (Equiv.swap a b))
  intro T
  simp only [g, h, Equiv.finsetCongr_apply, Finset.mem_map_equiv, Finset.card_map]
  have : (Equiv.swap a b).symm b = a := by simp
  rw [this]

lemma S_val {k : ℕ} (hk : 0 < k) (p : ℝ) (a : Fin k) :
    ∑ T, g k p a T = (1 - (1 - p) ^ k) / k := by
  rw [eq_div_iff (by exact_mod_cast hk.ne'), ← sum_S_total p]
  rw [Finset.sum_congr rfl (fun b _ => S_sym p b a)]
  simp [mul_comm]

lemma key {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (Fin n → Fin k)) :
    ∑ z ∈ A, ∏ i, ∑ T, g k p (z i) T ≤
      OMA.S_arxiv_2307_01356.muP n k p
        (OMA.S_arxiv_2307_01356.upClosure (OMA.S_arxiv_2307_01356.embed A)) := by
  set B := OMA.S_arxiv_2307_01356.upClosure (OMA.S_arxiv_2307_01356.embed A)
  have step1 : ∀ z : Fin n → Fin k, ∏ i, ∑ T, g k p (z i) T =
      ∑ x : Fin n → Finset (Fin k), ∏ i, g k p (z i) (x i) := by
    intro z
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp_rw [step1]
  rw [Finset.sum_comm]
  have hpt : ∀ x : Fin n → Finset (Fin k), ∑ z ∈ A, ∏ i, g k p (z i) (x i) ≤
      if x ∈ B then ∏ i, h k p (x i) else 0 := by
    intro x
    split_ifs with hx
    · calc ∑ z ∈ A, ∏ i, g k p (z i) (x i)
          ≤ ∑ z : Fin n → Fin k, ∏ i, g k p (z i) (x i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
              (fun z _ _ => Finset.prod_nonneg (fun i _ => g_nonneg hp0 hp1 _ _))
        _ = ∏ i, ∑ a, g k p a (x i) := by
            rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
        _ ≤ ∏ i, h k p (x i) :=
            Finset.prod_le_prod (fun i _ => Finset.sum_nonneg (fun a _ => g_nonneg hp0 hp1 _ _))
              (fun i _ => sum_g_le hp0 hp1 (x i))
    · apply le_of_eq
      apply Finset.sum_eq_zero
      intro z hz
      by_cases hall : ∀ i, z i ∈ x i
      · exfalso
        apply hx
        show x ∈ OMA.S_arxiv_2307_01356.upClosure (OMA.S_arxiv_2307_01356.embed A)
        unfold OMA.S_arxiv_2307_01356.upClosure
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => {z i}, ?_, fun i => ?_⟩
        · unfold OMA.S_arxiv_2307_01356.embed
          exact Finset.mem_image_of_mem _ hz
        · simpa using hall i
      · simp only [not_forall] at hall
        obtain ⟨i, hi⟩ := hall
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [g, hi]
  calc ∑ x : Fin n → Finset (Fin k), ∑ z ∈ A, ∏ i, g k p (z i) (x i)
      ≤ ∑ x : Fin n → Finset (Fin k), (if x ∈ B then ∏ i, h k p (x i) else 0) :=
        Finset.sum_le_sum (fun x _ => hpt x)
    _ = ∑ x ∈ B, ∏ i, h k p (x i) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = OMA.S_arxiv_2307_01356.muP n k p B := by
        unfold OMA.S_arxiv_2307_01356.muP
        exact Finset.sum_congr rfl (fun x _ => (m_eq p x).symm)

lemma muP_nonneg {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (B : Finset (Fin n → Finset (Fin k))) : 0 ≤ OMA.S_arxiv_2307_01356.muP n k p B := by
  unfold OMA.S_arxiv_2307_01356.muP
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _))

end A2307P

open A2307P in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_01356.main := by
  intro k n p hp0 hp1 A
  have hkey := key hp0.le hp1 A
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul,
        mul_one] at hkey
      simpa using hkey
    · simp [hn.ne']
  · have hS : ∀ z : Fin n → Fin k, ∏ i, ∑ T, g k p (z i) T = ((1 - (1 - p) ^ k) / k) ^ n := by
      intro z
      simp_rw [S_val hk p]
      simp [div_pow]
    simp_rw [hS] at hkey
    rw [Finset.sum_const, nsmul_eq_mul] at hkey
    have hq : 0 < 1 - (1 - p) ^ k := by
      have : (1 - p) ^ k < 1 := pow_lt_one₀ (by linarith) (by linarith) hk.ne'
      linarith
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_pow] at hkey
    have := mul_le_mul_of_nonneg_right hkey (le_of_lt (pow_pos hkpos n))
    rw [mul_assoc, div_mul_cancel₀ _ (pow_pos hkpos n).ne'] at this
    exact this
