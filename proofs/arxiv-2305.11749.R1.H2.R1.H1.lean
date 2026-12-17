import OMAReductions.R_arxiv_2305_11749_R1_H2_R1

-- Credit: @dynamicwebpaige
-- Elementary iterative independent-set-growth proof of the supersaturated
-- multipartite squared-degree Mantel theorem (H2.R1.H1).

namespace OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1

lemma card_fin_le_real {t : ℕ} (X : Finset (Fin t)) : (X.card : ℝ) ≤ (t : ℝ) := by
  have h : X.card ≤ Fintype.card (Fin t) := Finset.card_le_univ X
  simpa using (Nat.cast_le (α := ℝ)).mpr h

lemma mantel_poly_bound {a ε γ η₁ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 3 / 4)
    (hγ : γ = ε / 32) (hη₁ : η₁ = ε / 32) (ha_half : (1 : ℝ) / 2 ≤ a) (ha_le1 : a ≤ 1) :
    (a + γ) * (1 - a) ^ 2 + 2 * η₁ + (1 - a) * (a + ε / 4) ^ 2 ≤ (1 : ℝ) / 4 + ε / 2 := by
  have hsq1 : a * (1 - a) ≤ (1 : ℝ) / 4 := by nlinarith [sq_nonneg (a - (1 : ℝ) / 2)]
  have h1ma : (1 - a) ^ 2 ≤ (1 : ℝ) / 4 := by nlinarith
  have h1ma_le : 1 - a ≤ (1 : ℝ) / 2 := by linarith
  have h1ma_nn : 0 ≤ 1 - a := by linarith
  have hγ4 : γ * (1 - a) ^ 2 ≤ ε / 128 := by nlinarith
  have haε : (1 - a) * (a * (ε / 2)) ≤ ε / 8 := by nlinarith
  have hε2 : (1 - a) * (ε ^ 2 / 16) ≤ 3 * ε / 128 := by nlinarith
  have hexp : (a + γ) * (1 - a) ^ 2 + 2 * η₁ + (1 - a) * (a + ε / 4) ^ 2 =
      a * (1 - a) + γ * (1 - a) ^ 2 + 2 * η₁ +
      (1 - a) * (a * (ε / 2)) + (1 - a) * (ε ^ 2 / 16) := by ring
  linarith

def szRec (C : ℕ) : ℕ → ℕ
  | 0 => 2
  | d + 1 => C * szRec C d + 1

lemma szRec_ge_two {C : ℕ} (hC : 1 ≤ C) : ∀ d : ℕ, 2 ≤ szRec C d := by
  intro d
  induction d with
  | zero => simp [szRec]
  | succ d ih =>
    simp only [szRec]
    nlinarith

lemma sq_le_sq_add_two_mul {d c x t : ℝ} (hd0 : 0 ≤ d) (hdt : d ≤ t)
    (hc0 : 0 ≤ c) (hct : c ≤ t) (hx0 : 0 ≤ x) (h : d ≤ c + x) :
    d ^ 2 ≤ c ^ 2 + 2 * t * x := by
  by_cases hdc : d ≤ c
  · have hsq : d ^ 2 ≤ c ^ 2 := by nlinarith
    nlinarith
  · push Not at hdc
    nlinarith

lemma exists_max_bucket {α : Type*} [DecidableEq α] (I : Finset α) (K : ℕ) (hK : 0 < K)
    (f : α → ℕ) (hf : ∀ x ∈ I, f x < K) {m : ℕ} (hm : K * m ≤ I.card) :
    ∃ b < K, m ≤ (I.filter (fun x => f x = b)).card := by
  by_contra hnone
  push Not at hnone
  have hsum : I.card = ∑ b ∈ Finset.range K, (I.filter (fun x => f x = b)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range K) (g := f)]
    · apply Finset.sum_congr rfl
      intro b _
      rw [Finset.card_eq_sum_ones]
    · intro x hx
      exact Finset.mem_range.mpr (hf x hx)
  have hlt : ∑ b ∈ Finset.range K, (I.filter (fun x => f x = b)).card < ∑ _b ∈ Finset.range K, m := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hK.ne')
    intro b hb
    exact hnone b (Finset.mem_range.mp hb)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
  omega

lemma count_tris_eq_sum_pairs {t : ℕ} (E1 E2 E3 : Finset (Fin t × Fin t)) :
    (((Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
      (fun p : Fin t × Fin t × Fin t =>
        (p.1, p.2.1) ∈ E1 ∧ (p.1, p.2.2) ∈ E2 ∧ (p.2.1, p.2.2) ∈ E3)).card : ℕ) =
    ∑ w : Fin t,
      (E1.filter (fun p : Fin t × Fin t => (p.1, w) ∈ E2 ∧ (p.2, w) ∈ E3)).card := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (g := fun p : Fin t × Fin t × Fin t => p.2.2)]
  · apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.card_eq_sum_ones]
    apply Finset.card_bij (fun p _ => (p.1, p.2.1))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      rcases p with ⟨u, v, w'⟩
      dsimp only at hp ⊢
      rw [← hp.2]
      exact hp.1
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      rcases p₁ with ⟨u₁, v₁, w₁⟩
      rcases p₂ with ⟨u₂, v₂, w₂⟩
      dsimp only at hp₁ hp₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      rw [h1, h2, hp₁.2, hp₂.2]
    · intro p hp
      simp only [Finset.mem_filter] at hp
      refine ⟨(p.1, p.2, w), ?_, rfl⟩
      simp [hp.1, hp.2.1, hp.2.2]
  · intro _ _; exact Finset.mem_univ _

lemma sum_deg_in_subset_eq {t : ℕ} (E : Finset (Fin t × Fin t)) (A B : Finset (Fin t)) :
    ∑ w ∈ B, (A.filter (fun u : Fin t => (u, w) ∈ E)).card =
      (E.filter (fun p : Fin t × Fin t => p.1 ∈ A ∧ p.2 ∈ B)).card := by
  symm
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := B) (g := Prod.snd)]
  · apply Finset.sum_congr rfl
    intro w hw
    rw [← Finset.card_eq_sum_ones]
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1.2.1, hp.2 ▸ hp.1.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
    · intro u hu
      simp only [Finset.mem_filter] at hu
      refine ⟨(u, w), ?_, rfl⟩
      simp [hu.1, hu.2, hw]
  · intro p hp
    simp only [Finset.mem_filter] at hp
    exact hp.2.2

lemma deg_le_inter_add_compl {t : ℕ} (E : Finset (Fin t × Fin t)) (A : Finset (Fin t)) (w : Fin t) :
    (Finset.univ.filter (fun u : Fin t => (u, w) ∈ E)).card ≤
      (A.filter (fun u : Fin t => (u, w) ∈ E)).card + (t - A.card) := by
  have hsub : Finset.univ.filter (fun u : Fin t => (u, w) ∈ E) ⊆
      A.filter (fun u : Fin t => (u, w) ∈ E) ∪ (Finset.univ \ A) := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu ⊢
    by_cases hA : u ∈ A
    · exact Or.inl ⟨hA, hu⟩
    · exact Or.inr hA
  calc (Finset.univ.filter (fun u : Fin t => (u, w) ∈ E)).card
      ≤ (A.filter (fun u : Fin t => (u, w) ∈ E) ∪ (Finset.univ \ A)).card := Finset.card_le_card hsub
    _ ≤ (A.filter (fun u : Fin t => (u, w) ∈ E)).card + (Finset.univ \ A).card := Finset.card_union_le _ _
    _ = (A.filter (fun u : Fin t => (u, w) ∈ E)).card + (t - A.card) := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 800000 in
lemma mantel_step_bound {M t : ℕ} (ht : 0 < t)
    (G : Fin M → Fin M → Finset (Fin t × Fin t))
    {ε γ η₁ ζ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 3 / 4)
    (hγ : γ = ε / 32) (hη₁ : η₁ = ε / 32)
    (hζ : ζ = ε * η₁ / (16 * (M : ℝ) ^ 2))
    (hG : ∀ j k : Fin M, j < k →
      ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
        ∑ v : Fin t, (((Finset.univ.filter (fun u : Fin t => (u, v) ∈ G j k)).card : ℝ) ^ 2))
    (hnoTri : ∀ j k l : Fin M, j < k → k < l →
      (((Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
        (fun p : Fin t × Fin t × Fin t =>
          (p.1, p.2.1) ∈ G j k ∧ (p.1, p.2.2) ∈ G j l ∧ (p.2.1, p.2.2) ∈ G k l)).card : ℝ) <
      ζ * (t : ℝ) ^ 3)
    {I : Finset (Fin M)} {A : Fin M → Finset (Fin t)} {a : ℝ} {r : ℕ}
    (hI2 : 2 ≤ I.card)
    (ha_low : r = 0 → a = 0 ∧ ∀ j ∈ I, A j = ∅)
    (ha_pos : 1 ≤ r → (1 : ℝ) / 2 ≤ a)
    (hA_bounds : ∀ j ∈ I, a * (t : ℝ) ≤ ((A j).card : ℝ) ∧ ((A j).card : ℝ) ≤ (a + γ) * (t : ℝ))
    (hA_indep : ∀ j ∈ I, ∀ k ∈ I, j < k →
      (((G j k).filter (fun p : Fin t × Fin t => p.1 ∈ A j ∧ p.2 ∈ A k)).card : ℝ) ≤ η₁ * (t : ℝ) ^ 2) :
    let K : ℕ := Nat.ceil (1 / γ) + 1
    ∀ {m_next : ℕ}, 1 ≤ m_next →
      (K : ℝ) * (m_next : ℝ) ≤ (ε / 4) * ((I.card - 1 : ℕ) : ℝ) →
      ∃ (I' : Finset (Fin M)) (A' : Fin M → Finset (Fin t)) (a' : ℝ),
        m_next ≤ I'.card ∧
        (r = 0 → (1 : ℝ) / 2 ≤ a') ∧
        (1 ≤ r → a + ε / 8 ≤ a') ∧
        (∀ j ∈ I', a' * (t : ℝ) ≤ ((A' j).card : ℝ) ∧ ((A' j).card : ℝ) ≤ (a' + γ) * (t : ℝ)) ∧
        (∀ j ∈ I', ∀ k ∈ I', j < k →
          (((G j k).filter (fun p : Fin t × Fin t => p.1 ∈ A' j ∧ p.2 ∈ A' k)).card : ℝ) ≤ η₁ * (t : ℝ) ^ 2) := by
  intro K m_next hm_pos hsz
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hγ_pos : 0 < γ := by linarith
  have hη₁_pos : 0 < η₁ := by linarith
  have hM_pos : 0 < M := by
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, _⟩
    exact Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ x))
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  let l : Fin M := I.max' hI_ne
  have hl_mem : l ∈ I := Finset.max'_mem I hI_ne
  let I_prev : Finset (Fin M) := I.erase l
  have hI_prev_card : I_prev.card = I.card - 1 := Finset.card_erase_of_mem hl_mem
  have hI_prev_lt : ∀ j ∈ I_prev, j < l := by
    intro j hj
    have hj_mem : j ∈ I := Finset.mem_of_mem_erase hj
    have hj_ne : j ≠ l := Finset.ne_of_mem_erase hj
    exact lt_of_le_of_ne (Finset.le_max' I j hj_mem) hj_ne
  have ha_le1 : a ≤ 1 := by
    have h1 := (hA_bounds l hl_mem).1
    have h2 : ((A l).card : ℝ) ≤ (t : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ (A l))
    nlinarith
  let B_l : Finset (Fin t) := Finset.univ \ A l
  let θ : ℝ := if r = 0 then (1 : ℝ) / 2 + ε / 4 else a + ε / 4
  let deg : Fin M → Fin t → ℕ := fun j w =>
    (Finset.univ.filter (fun u : Fin t => (u, w) ∈ G j l)).card
  let S : Fin M → Finset (Fin t) := fun j =>
    B_l.filter (fun w : Fin t => θ * (t : ℝ) ≤ (deg j w : ℝ))
  have hS_large : ∀ j ∈ I_prev, (ε / 2) * (t : ℝ) ≤ ((S j).card : ℝ) := by
    intro j hj
    have hj_mem : j ∈ I := Finset.mem_of_mem_erase hj
    have hjl : j < l := hI_prev_lt j hj
    have hsq := hG j l hjl
    have hpart : ∑ v : Fin t, ((deg j v : ℝ) ^ 2) =
        ∑ v ∈ A l, ((deg j v : ℝ) ^ 2) + ∑ v ∈ B_l, ((deg j v : ℝ) ^ 2) := by
      have hunion : (Finset.univ : Finset (Fin t)) = A l ∪ B_l := by
        ext v; simp [B_l]
      have hdisj : Disjoint (A l) B_l := Finset.disjoint_sdiff
      conv_lhs => rw [hunion]
      exact Finset.sum_union hdisj
    have hBl_split : ∑ v ∈ B_l, ((deg j v : ℝ) ^ 2) ≤
        ((S j).card : ℝ) * (t : ℝ) ^ 2 + ((B_l \ S j).card : ℝ) * (θ * (t : ℝ)) ^ 2 := by
      have hunion : B_l = S j ∪ (B_l \ S j) := by
        ext v; simp only [S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]; tauto
      have hdisj : Disjoint (S j) (B_l \ S j) := Finset.disjoint_sdiff
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj]
      apply add_le_add
      · calc ∑ v ∈ S j, ((deg j v : ℝ) ^ 2)
            ≤ ∑ _v ∈ S j, (t : ℝ) ^ 2 := by
              apply Finset.sum_le_sum
              intro v _
              exact pow_le_pow_left₀ (Nat.cast_nonneg _) (card_fin_le_real _) 2
          _ = ((S j).card : ℝ) * (t : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      · calc ∑ v ∈ B_l \ S j, ((deg j v : ℝ) ^ 2)
            ≤ ∑ _v ∈ B_l \ S j, (θ * (t : ℝ)) ^ 2 := by
              apply Finset.sum_le_sum
              intro v hv
              simp only [S, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hv
              have hlt : (deg j v : ℝ) < θ * (t : ℝ) := hv.2 hv.1
              exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_of_lt hlt) 2
          _ = ((B_l \ S j).card : ℝ) * (θ * (t : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    by_cases hr0 : r = 0
    · obtain ⟨ha0, hAempty⟩ := ha_low hr0
      have hAl0 : A l = ∅ := hAempty l hl_mem
      have hsumA0 : ∑ v ∈ A l, ((deg j v : ℝ) ^ 2) = 0 := by rw [hAl0, Finset.sum_empty]
      have hBl_card : ((B_l \ S j).card : ℝ) ≤ (t : ℝ) := card_fin_le_real (B_l \ S j)
      have hθ0 : θ = (1 : ℝ) / 2 + ε / 4 := if_pos hr0
      rw [hθ0] at hBl_split
      have h1 : ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
          ((S j).card : ℝ) * (t : ℝ) ^ 2 + (t : ℝ) * (((1 : ℝ) / 2 + ε / 4) * (t : ℝ)) ^ 2 := by
        have hnonneg : 0 ≤ (((1 : ℝ) / 2 + ε / 4) * (t : ℝ)) ^ 2 := sq_nonneg _
        have hstep : ((B_l \ S j).card : ℝ) * (((1 : ℝ) / 2 + ε / 4) * (t : ℝ)) ^ 2 ≤
            (t : ℝ) * (((1 : ℝ) / 2 + ε / 4) * (t : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hBl_card hnonneg
        linarith
      have h2 : (ε / 2) * (t : ℝ) ^ 3 ≤ ((S j).card : ℝ) * (t : ℝ) ^ 2 := by
        have hpoly : ((1 : ℝ) / 2 + ε / 4) ^ 2 ≤ (1 : ℝ) / 4 + ε / 2 := by nlinarith
        have h3 : (t : ℝ) * (((1 : ℝ) / 2 + ε / 4) * (t : ℝ)) ^ 2 =
            ((1 : ℝ) / 2 + ε / 4) ^ 2 * (t : ℝ) ^ 3 := by ring
        have h4 : ((1 : ℝ) / 2 + ε / 4) ^ 2 * (t : ℝ) ^ 3 ≤ ((1 : ℝ) / 4 + ε / 2) * (t : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hpoly (pow_nonneg ht_pos.le 3)
        linarith
      have h2' : (ε / 2 * (t : ℝ)) * (t : ℝ) ^ 2 ≤ ((S j).card : ℝ) * (t : ℝ) ^ 2 := by
        linarith [show (ε / 2 * (t : ℝ)) * (t : ℝ) ^ 2 = (ε / 2) * (t : ℝ) ^ 3 by ring]
      exact le_of_mul_le_mul_right h2' (pow_pos ht_pos 2)
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have ha_half : (1 : ℝ) / 2 ≤ a := ha_pos hr1
      have hθ1 : θ = a + ε / 4 := if_neg hr0
      rw [hθ1] at hBl_split
      have hsumA : ∑ v ∈ A l, ((deg j v : ℝ) ^ 2) ≤
          ((a + γ) * (1 - a) ^ 2 + 2 * η₁) * (t : ℝ) ^ 3 := by
        have hpt : ∀ v ∈ A l, ((deg j v : ℝ) ^ 2) ≤
            ((1 - a) * (t : ℝ)) ^ 2 +
            2 * (t : ℝ) * (((A j).filter (fun u : Fin t => (u, v) ∈ G j l)).card : ℝ) := by
          intro v _
          have hdeg_le : (deg j v : ℝ) ≤ (t : ℝ) := card_fin_le_real _
          have hstep1 : deg j v ≤ ((A j).filter (fun u : Fin t => (u, v) ∈ G j l)).card + (t - (A j).card) :=
            deg_le_inter_add_compl (G j l) (A j) v
          have hAj_le_t : (A j).card ≤ t := by simpa using Finset.card_le_univ (A j)
          have hstep1r : (deg j v : ℝ) ≤
              (((A j).filter (fun u : Fin t => (u, v) ∈ G j l)).card : ℝ) + ((t : ℝ) - ((A j).card : ℝ)) := by
            have hcast : (deg j v : ℝ) ≤
                (((A j).filter (fun u : Fin t => (u, v) ∈ G j l)).card : ℝ) + ((t - (A j).card : ℕ) : ℝ) := by
              exact_mod_cast hstep1
            rw [Nat.cast_sub hAj_le_t] at hcast
            exact hcast
          have hAj_ge := (hA_bounds j hj_mem).1
          have h1ma_nn : 0 ≤ (1 - a) * (t : ℝ) := mul_nonneg (by linarith) ht_pos.le
          have h1ma_le : (1 - a) * (t : ℝ) ≤ (t : ℝ) := by nlinarith
          apply sq_le_sq_add_two_mul (Nat.cast_nonneg _) hdeg_le h1ma_nn h1ma_le (Nat.cast_nonneg _)
          linarith
        calc ∑ v ∈ A l, ((deg j v : ℝ) ^ 2)
            ≤ ∑ v ∈ A l, (((1 - a) * (t : ℝ)) ^ 2 +
                2 * (t : ℝ) * (((A j).filter (fun u : Fin t => (u, v) ∈ G j l)).card : ℝ)) :=
              Finset.sum_le_sum hpt
          _ = ((A l).card : ℝ) * ((1 - a) * (t : ℝ)) ^ 2 +
              2 * (t : ℝ) * (∑ v ∈ A l, (((A j).filter (fun u : Fin t => (u, v) ∈ G j l)).card : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          _ = ((A l).card : ℝ) * ((1 - a) * (t : ℝ)) ^ 2 +
              2 * (t : ℝ) * ((((G j l).filter (fun p => p.1 ∈ A j ∧ p.2 ∈ A l)).card : ℝ)) := by
              congr 2
              rw [← Nat.cast_sum, sum_deg_in_subset_eq]
          _ ≤ ((a + γ) * (t : ℝ)) * ((1 - a) * (t : ℝ)) ^ 2 + 2 * (t : ℝ) * (η₁ * (t : ℝ) ^ 2) := by
              have hAl_le := (hA_bounds l hl_mem).2
              have hind := hA_indep j hj_mem l hl_mem hjl
              apply add_le_add
              · exact mul_le_mul_of_nonneg_right hAl_le (sq_nonneg _)
              · exact mul_le_mul_of_nonneg_left hind (by positivity)
          _ = ((a + γ) * (1 - a) ^ 2 + 2 * η₁) * (t : ℝ) ^ 3 := by ring
      have hBl_card : ((B_l \ S j).card : ℝ) ≤ (1 - a) * (t : ℝ) := by
        have h1 : (B_l \ S j).card ≤ B_l.card := Finset.card_le_card Finset.sdiff_subset
        have hAl_le_t : (A l).card ≤ t := by simpa using Finset.card_le_univ (A l)
        have h2 : B_l.card = t - (A l).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have h3 : ((B_l \ S j).card : ℝ) ≤ (t : ℝ) - ((A l).card : ℝ) := by
          have hcast : ((B_l \ S j).card : ℝ) ≤ ((t - (A l).card : ℕ) : ℝ) := by
            exact_mod_cast (h1.trans_eq h2)
          rw [Nat.cast_sub hAl_le_t] at hcast
          exact hcast
        have hAl_ge := (hA_bounds l hl_mem).1
        linarith
      have h1 : ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
          ((a + γ) * (1 - a) ^ 2 + 2 * η₁ + (1 - a) * (a + ε / 4) ^ 2) * (t : ℝ) ^ 3 +
          ((S j).card : ℝ) * (t : ℝ) ^ 2 := by
        have hstep : ((B_l \ S j).card : ℝ) * ((a + ε / 4) * (t : ℝ)) ^ 2 ≤
            ((1 - a) * (t : ℝ)) * ((a + ε / 4) * (t : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hBl_card (sq_nonneg _)
        have halg : ((1 - a) * (t : ℝ)) * ((a + ε / 4) * (t : ℝ)) ^ 2 =
            (1 - a) * (a + ε / 4) ^ 2 * (t : ℝ) ^ 3 := by ring
        linarith
      have hpoly := mantel_poly_bound hε hε_le hγ hη₁ ha_half ha_le1
      have hpoly_mul : ((a + γ) * (1 - a) ^ 2 + 2 * η₁ + (1 - a) * (a + ε / 4) ^ 2) * (t : ℝ) ^ 3 ≤
          ((1 : ℝ) / 4 + ε / 2) * (t : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hpoly (pow_nonneg ht_pos.le 3)
      have h2' : (ε / 2 * (t : ℝ)) * (t : ℝ) ^ 2 ≤ ((S j).card : ℝ) * (t : ℝ) ^ 2 := by
        linarith [show (ε / 2 * (t : ℝ)) * (t : ℝ) ^ 2 = (ε / 2) * (t : ℝ) ^ 3 by ring]
      exact le_of_mul_le_mul_right h2' (pow_pos ht_pos 2)
  -- Now bound bad vertices w in Fin t where some pair j < k in I_prev has > η₁ * t^2 edges
  let BadPair : Fin M → Fin M → Finset (Fin t) := fun j k =>
    Finset.univ.filter (fun w : Fin t =>
      η₁ * (t : ℝ) ^ 2 < (((G j k).filter (fun p : Fin t × Fin t => (p.1, w) ∈ G j l ∧ (p.2, w) ∈ G k l)).card : ℝ))
  have hBadPair_card : ∀ j ∈ I_prev, ∀ k ∈ I_prev, j < k →
      ((BadPair j k).card : ℝ) ≤ (ζ / η₁) * (t : ℝ) := by
    intro j hj k hk hjk
    have htri := hnoTri j k l hjk (hI_prev_lt k hk)
    rw [count_tris_eq_sum_pairs] at htri
    have hsum : ((BadPair j k).card : ℝ) * (η₁ * (t : ℝ) ^ 2) ≤
        ∑ w : Fin t, (((G j k).filter (fun p : Fin t × Fin t => (p.1, w) ∈ G j l ∧ (p.2, w) ∈ G k l)).card : ℝ) := by
      calc ((BadPair j k).card : ℝ) * (η₁ * (t : ℝ) ^ 2)
          = ∑ _w ∈ BadPair j k, η₁ * (t : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ BadPair j k,
              (((G j k).filter (fun p : Fin t × Fin t => (p.1, w) ∈ G j l ∧ (p.2, w) ∈ G k l)).card : ℝ) := by
            apply Finset.sum_le_sum
            intro w hw
            simp only [BadPair, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            exact le_of_lt hw
        _ ≤ ∑ w : Fin t,
              (((G j k).filter (fun p : Fin t × Fin t => (p.1, w) ∈ G j l ∧ (p.2, w) ∈ G k l)).card : ℝ) := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro w
            exact Nat.cast_nonneg _
    rw [Nat.cast_sum] at htri
    have hlt : ((BadPair j k).card : ℝ) * (η₁ * (t : ℝ) ^ 2) ≤ ζ * (t : ℝ) ^ 3 := hsum.trans (le_of_lt htri)
    have hmul : ((BadPair j k).card : ℝ) * η₁ ≤ ζ * (t : ℝ) := by
      have h1 : (((BadPair j k).card : ℝ) * η₁) * (t : ℝ) ^ 2 ≤ (ζ * (t : ℝ)) * (t : ℝ) ^ 2 := by
        linarith [show (((BadPair j k).card : ℝ) * η₁) * (t : ℝ) ^ 2 = ((BadPair j k).card : ℝ) * (η₁ * (t : ℝ) ^ 2) by ring,
                  show (ζ * (t : ℝ)) * (t : ℝ) ^ 2 = ζ * (t : ℝ) ^ 3 by ring]
      exact le_of_mul_le_mul_right h1 (pow_pos ht_pos 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hη₁_pos]
    exact hmul
  let BadPairs := (I_prev ×ˢ I_prev).filter (fun p : Fin M × Fin M => p.1 < p.2)
  let BadAll : Finset (Fin t) := BadPairs.biUnion (fun p => BadPair p.1 p.2)
  have hBadAll_card : (BadAll.card : ℝ) ≤ (ε / 16) * (t : ℝ) := by
    have h1 : BadAll.card ≤ ∑ p ∈ BadPairs, (BadPair p.1 p.2).card := Finset.card_biUnion_le
    have h1r : (BadAll.card : ℝ) ≤ ∑ p ∈ BadPairs, ((BadPair p.1 p.2).card : ℝ) := by
      exact_mod_cast h1
    have h2 : ∑ p ∈ BadPairs, ((BadPair p.1 p.2).card : ℝ) ≤
        ∑ _p ∈ BadPairs, (ζ / η₁) * (t : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      simp only [BadPairs, Finset.mem_filter, Finset.mem_product] at hp
      exact hBadPair_card p.1 hp.1.1 p.2 hp.1.2 hp.2
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hBP_le : (BadPairs.card : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hsub : BadPairs ⊆ (Finset.univ : Finset (Fin M)) ×ˢ Finset.univ := by
        intro p _; simp
      have hc : BadPairs.card ≤ M * M := by
        calc BadPairs.card ≤ ((Finset.univ : Finset (Fin M)) ×ˢ Finset.univ).card := Finset.card_le_card hsub
          _ = M * M := by simp
      have hcr : (BadPairs.card : ℝ) ≤ (M : ℝ) * (M : ℝ) := by exact_mod_cast hc
      linarith [show (M : ℝ) ^ 2 = (M : ℝ) * (M : ℝ) by ring]
    have hζ_simp : (M : ℝ) ^ 2 * ((ζ / η₁) * (t : ℝ)) = (ε / 16) * (t : ℝ) := by
      rw [hζ]
      have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      have hηne : η₁ ≠ 0 := hη₁_pos.ne'
      field_simp [hMne, hηne]
    have hnn : 0 ≤ (ζ / η₁) * (t : ℝ) := by
      have hζ_pos : 0 < ζ := by
        rw [hζ]
        have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
        positivity
      positivity
    calc (BadAll.card : ℝ) ≤ (BadPairs.card : ℝ) * ((ζ / η₁) * (t : ℝ)) := h1r.trans h2
      _ ≤ (M : ℝ) ^ 2 * ((ζ / η₁) * (t : ℝ)) := mul_le_mul_of_nonneg_right hBP_le hnn
      _ = (ε / 16) * (t : ℝ) := hζ_simp
  -- Pick good w ∈ B_l \ BadAll with at least (ε / 4) * I_prev.card indices j ∈ I_prev having w ∈ S j
  let GoodW : Finset (Fin t) := B_l \ BadAll
  have hGood_sum : (ε / 4) * (I_prev.card : ℝ) * (t : ℝ) <
      ∑ w ∈ GoodW, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) := by
    have htot : ∑ w ∈ B_l, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) =
        ∑ j ∈ I_prev, ((S j).card : ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum]
      congr 1
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp only [S, Finset.mem_filter]
      tauto
    have htot_ge : (I_prev.card : ℝ) * ((ε / 2) * (t : ℝ)) ≤
        ∑ w ∈ B_l, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) := by
      rw [htot]
      calc (I_prev.card : ℝ) * ((ε / 2) * (t : ℝ))
          = ∑ _j ∈ I_prev, (ε / 2) * (t : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ I_prev, ((S j).card : ℝ) := Finset.sum_le_sum hS_large
    have hB_split : ∑ w ∈ B_l, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) =
        ∑ w ∈ GoodW, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) +
        ∑ w ∈ B_l ∩ BadAll, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) := by
      have hunion : B_l = GoodW ∪ (B_l ∩ BadAll) := by
        ext w; simp only [GoodW, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hdisj : Disjoint GoodW (B_l ∩ BadAll) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [GoodW, Finset.mem_sdiff, Finset.mem_inter] at hw1 hw2
        exact hw1.2 hw2.2
      conv_lhs => rw [hunion]
      exact Finset.sum_union hdisj
    have hbad_le : ∑ w ∈ B_l ∩ BadAll, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) ≤
        ((ε / 16) * (t : ℝ)) * (I_prev.card : ℝ) := by
      calc ∑ w ∈ B_l ∩ BadAll, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ)
          ≤ ∑ _w ∈ B_l ∩ BadAll, (I_prev.card : ℝ) := by
            apply Finset.sum_le_sum
            intro w _
            exact_mod_cast Finset.card_filter_le I_prev _
        _ = ((B_l ∩ BadAll).card : ℝ) * (I_prev.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (BadAll.card : ℝ) * (I_prev.card : ℝ) := by
            have hle : ((B_l ∩ BadAll).card : ℝ) ≤ (BadAll.card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
            exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
        _ ≤ ((ε / 16) * (t : ℝ)) * (I_prev.card : ℝ) :=
            mul_le_mul_of_nonneg_right hBadAll_card (Nat.cast_nonneg _)
    have hIp_pos : (0 : ℝ) < (I_prev.card : ℝ) := by
      exact_mod_cast (show 0 < I_prev.card by omega)
    have hgap : (0 : ℝ) < (3 * ε / 16) * (I_prev.card : ℝ) * (t : ℝ) :=
      mul_pos (mul_pos (by linarith) hIp_pos) ht_pos
    linarith [show (I_prev.card : ℝ) * ((ε / 2) * (t : ℝ)) - ((ε / 16) * (t : ℝ)) * (I_prev.card : ℝ) =
        (ε / 4) * (I_prev.card : ℝ) * (t : ℝ) + (3 * ε / 16) * (I_prev.card : ℝ) * (t : ℝ) by ring]
  have hex_w : ∃ w ∈ GoodW, (ε / 4) * (I_prev.card : ℝ) ≤ ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hsum_le : ∑ w ∈ GoodW, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) ≤
        (GoodW.card : ℝ) * ((ε / 4) * (I_prev.card : ℝ)) := by
      calc ∑ w ∈ GoodW, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ)
          ≤ ∑ _w ∈ GoodW, (ε / 4) * (I_prev.card : ℝ) :=
            Finset.sum_le_sum (fun w hw => le_of_lt (hnone w hw))
        _ = (GoodW.card : ℝ) * ((ε / 4) * (I_prev.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hGood_le : (GoodW.card : ℝ) ≤ (t : ℝ) := card_fin_le_real GoodW
    have hnn : 0 ≤ (ε / 4) * (I_prev.card : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hbound : (GoodW.card : ℝ) * ((ε / 4) * (I_prev.card : ℝ)) ≤ (t : ℝ) * ((ε / 4) * (I_prev.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hGood_le hnn
    linarith
  obtain ⟨w, hwGood, hwCard⟩ := hex_w
  let I_mid : Finset (Fin M) := I_prev.filter (fun j => w ∈ S j)
  let A' : Fin M → Finset (Fin t) := fun j => Finset.univ.filter (fun u : Fin t => (u, w) ∈ G j l)
  let bucket : Fin M → ℕ := fun j => Nat.floor (((A' j).card : ℝ) / (γ * (t : ℝ)))
  have hK_pos : 0 < K := Nat.succ_pos _
  have hbucket_lt : ∀ j ∈ I_mid, bucket j < K := by
    intro j _
    have hle1 : ((A' j).card : ℝ) / (γ * (t : ℝ)) ≤ 1 / γ := by
      have hcard : ((A' j).card : ℝ) ≤ (t : ℝ) := card_fin_le_real (A' j)
      rw [div_le_div_iff₀ (mul_pos hγ_pos ht_pos) hγ_pos]
      have hmul := mul_le_mul_of_nonneg_right hcard hγ_pos.le
      linarith [show 1 * (γ * (t : ℝ)) = (t : ℝ) * γ by ring]
    have hfloor_le : bucket j ≤ Nat.ceil (1 / γ) := by
      have h1 : (bucket j : ℝ) ≤ ((A' j).card : ℝ) / (γ * (t : ℝ)) :=
        Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (mul_pos hγ_pos ht_pos).le)
      have h2 : ((A' j).card : ℝ) / (γ * (t : ℝ)) ≤ (Nat.ceil (1 / γ) : ℝ) :=
        hle1.trans (Nat.le_ceil _)
      exact_mod_cast h1.trans h2
    omega
  have hKm_le : K * m_next ≤ I_mid.card := by
    have hreal : ((K * m_next : ℕ) : ℝ) ≤ (I_mid.card : ℝ) := by
      push_cast
      rw [hI_prev_card] at hwCard
      exact hsz.trans hwCard
    exact_mod_cast hreal
  obtain ⟨b, _, hbCard⟩ := exists_max_bucket I_mid K hK_pos bucket hbucket_lt hKm_le
  let I' : Finset (Fin M) := I_mid.filter (fun j => bucket j = b)
  let a' : ℝ := (b : ℝ) * γ
  have hA'_bounds : ∀ j ∈ I', a' * (t : ℝ) ≤ ((A' j).card : ℝ) ∧ ((A' j).card : ℝ) ≤ (a' + γ) * (t : ℝ) := by
    intro j hj
    simp only [I', Finset.mem_filter] at hj
    have hfloor : Nat.floor (((A' j).card : ℝ) / (γ * (t : ℝ))) = b := hj.2
    have hge : (b : ℝ) ≤ ((A' j).card : ℝ) / (γ * (t : ℝ)) := by
      rw [← hfloor]
      exact Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (mul_pos hγ_pos ht_pos).le)
    have hlt : ((A' j).card : ℝ) / (γ * (t : ℝ)) < (b : ℝ) + 1 := by
      rw [← hfloor]
      exact Nat.lt_floor_add_one _
    have h1 := (le_div_iff₀ (mul_pos hγ_pos ht_pos)).mp hge
    have h2 := (div_lt_iff₀ (mul_pos hγ_pos ht_pos)).mp hlt
    constructor
    · linarith [show a' * (t : ℝ) = (b : ℝ) * (γ * (t : ℝ)) by dsimp only [a']; ring]
    · linarith [show (a' + γ) * (t : ℝ) = ((b : ℝ) + 1) * (γ * (t : ℝ)) by dsimp only [a']; ring]
  have ha'_step : ∀ j ∈ I', θ - γ ≤ a' := by
    intro j hj
    have h1 := (hA'_bounds j hj).2
    simp only [I', I_mid, S, Finset.mem_filter] at hj
    have h2 : θ * (t : ℝ) ≤ ((A' j).card : ℝ) := hj.1.2.2
    have h3 : (θ - γ) * (t : ℝ) ≤ a' * (t : ℝ) := by linarith
    exact le_of_mul_le_mul_right h3 ht_pos
  have hA'_indep : ∀ j ∈ I', ∀ k ∈ I', j < k →
      (((G j k).filter (fun p : Fin t × Fin t => p.1 ∈ A' j ∧ p.2 ∈ A' k)).card : ℝ) ≤ η₁ * (t : ℝ) ^ 2 := by
    intro j hj k hk hjk
    simp only [I', I_mid, Finset.mem_filter] at hj hk
    have hwNotBad : w ∉ BadAll := (Finset.mem_sdiff.mp hwGood).2
    have hpair_mem : (j, k) ∈ BadPairs := by
      simp only [BadPairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hj.1.1, hk.1.1⟩, hjk⟩
    have hwNotBP : w ∉ BadPair j k := fun h => hwNotBad (Finset.mem_biUnion.mpr ⟨(j, k), hpair_mem, h⟩)
    simp only [BadPair, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hwNotBP
    refine le_trans ?_ hwNotBP
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp
    simp only [A', Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  have hI'_ne : I'.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hm_pos hbCard)
  rcases hI'_ne with ⟨j₀, hj₀⟩
  have hθγ := ha'_step j₀ hj₀
  refine ⟨I', A', a', hbCard, ?_, ?_, hA'_bounds, hA'_indep⟩
  · intro hr0
    have hθ0 : θ = (1 : ℝ) / 2 + ε / 4 := if_pos hr0
    linarith
  · intro hr1
    have hθ1 : θ = a + ε / 4 := if_neg (by omega)
    linarith

end OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2305_11749_R1_H2_R1.H1 := by
  intro ε hε
  by_cases hbig : (3 : ℝ) / 4 < ε
  · refine ⟨2, 1, by norm_num, fun t ht G hG => ?_⟩
    exfalso
    have h01 := hG 0 1 (by decide)
    have hle : ∑ v : Fin t, (((Finset.univ.filter (fun u : Fin t => (u, v) ∈ G 0 1)).card : ℝ) ^ 2) ≤
        (t : ℝ) ^ 3 := by
      calc ∑ v : Fin t, (((Finset.univ.filter (fun u : Fin t => (u, v) ∈ G 0 1)).card : ℝ) ^ 2)
          ≤ ∑ _v : Fin t, (t : ℝ) ^ 2 := by
            apply Finset.sum_le_sum
            intro v _
            have h1 : ((Finset.univ.filter (fun u : Fin t => (u, v) ∈ G 0 1)).card : ℝ) ≤ (t : ℝ) :=
              OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.card_fin_le_real _
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = (t : ℝ) * (t : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (t : ℝ) ^ 3 := by ring
    have ht3 : (0 : ℝ) < (t : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr ht) 3
    nlinarith
  · push Not at hbig
    let γ : ℝ := ε / 32
    let η₁ : ℝ := ε / 32
    let K : ℕ := Nat.ceil (1 / γ) + 1
    let C : ℕ := Nat.ceil (4 * (K : ℝ) / ε) + 1
    have hC1 : 1 ≤ C := Nat.succ_pos _
    let R : ℕ := Nat.ceil (8 / ε) + 2
    let M : ℕ := OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec C R
    have hM_ge2 : 2 ≤ M := OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec_ge_two hC1 R
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    let ζ : ℝ := ε * η₁ / (16 * (M : ℝ) ^ 2)
    have hζ_pos : 0 < ζ := by
      have hη₁_pos : 0 < η₁ := by dsimp only [η₁]; linarith
      positivity
    refine ⟨M, ζ, hζ_pos, fun t ht G hG => ?_⟩
    by_contra hnoTri
    push Not at hnoTri
    have hind : ∀ r ≤ R, ∃ (I : Finset (Fin M)) (A : Fin M → Finset (Fin t)) (a : ℝ),
        OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec C (R - r) ≤ I.card ∧
        (r = 0 → a = 0 ∧ ∀ j ∈ I, A j = ∅) ∧
        (1 ≤ r → (1 : ℝ) / 2 + ((r - 1 : ℕ) : ℝ) * (ε / 8) ≤ a) ∧
        (∀ j ∈ I, a * (t : ℝ) ≤ ((A j).card : ℝ) ∧ ((A j).card : ℝ) ≤ (a + γ) * (t : ℝ)) ∧
        (∀ j ∈ I, ∀ k ∈ I, j < k →
          (((G j k).filter (fun p : Fin t × Fin t => p.1 ∈ A j ∧ p.2 ∈ A k)).card : ℝ) ≤ η₁ * (t : ℝ) ^ 2) := by
      intro r
      induction r with
      | zero =>
        intro _
        refine ⟨Finset.univ, fun _ => ∅, 0, by simp [M], fun _ => ⟨rfl, fun _ _ => rfl⟩,
          fun h => by omega, ?_, ?_⟩
        · intro _ _
          simp only [Finset.card_empty, Nat.cast_zero, zero_mul, le_refl, zero_add, true_and]
          have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith
          exact mul_nonneg hγ_nn (Nat.cast_nonneg t)
        · intro j _ k _ _
          have hemp : (G j k).filter (fun p : Fin t × Fin t => p.1 ∈ (∅ : Finset (Fin t)) ∧ p.2 ∈ (∅ : Finset (Fin t))) = ∅ := by
            ext p; simp
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          have hη₁_nn : 0 ≤ η₁ := by dsimp only [η₁]; linarith
          exact mul_nonneg hη₁_nn (sq_nonneg _)
      | succ r ih =>
        intro hrR
        obtain ⟨I, A, a, hIcard, ha0, ha1, hAb, hAi⟩ := ih (Nat.le_of_succ_le hrR)
        have hsub : R - r = (R - (r + 1)) + 1 := by omega
        have hI2 : 2 ≤ I.card := le_trans (OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec_ge_two hC1 (R - r)) hIcard
        have hsz_step : OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec C (R - r) =
            C * OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec C (R - (r + 1)) + 1 := by
          rw [hsub]
          rfl
        have hKm : (K : ℝ) * ((OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec C (R - (r + 1)) : ℕ) : ℝ) ≤
            (ε / 4) * ((I.card - 1 : ℕ) : ℝ) := by
          have h1 : C * OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec C (R - (r + 1)) ≤ I.card - 1 := by omega
          have h1r : (C : ℝ) * ((OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec C (R - (r + 1)) : ℕ) : ℝ) ≤
              ((I.card - 1 : ℕ) : ℝ) := by
            exact_mod_cast h1
          have hCge : 4 * (K : ℝ) / ε ≤ (C : ℝ) := by
            have hceil : 4 * (K : ℝ) / ε ≤ (Nat.ceil (4 * (K : ℝ) / ε) : ℝ) := Nat.le_ceil _
            have hsucc : Nat.ceil (4 * (K : ℝ) / ε) ≤ C := Nat.le_succ _
            exact hceil.trans (Nat.cast_le.mpr hsucc)
          have hK_le : (K : ℝ) ≤ (ε / 4) * (C : ℝ) := by
            have hmul := (div_le_iff₀ hε).mp hCge
            linarith
          calc (K : ℝ) * ((OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec C (R - (r + 1)) : ℕ) : ℝ)
              ≤ ((ε / 4) * (C : ℝ)) * ((OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec C (R - (r + 1)) : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg _)
            _ = (ε / 4) * ((C : ℝ) * ((OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec C (R - (r + 1)) : ℕ) : ℝ)) := by ring
            _ ≤ (ε / 4) * ((I.card - 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left h1r (by linarith)
        have hha_pos : 1 ≤ r → (1 : ℝ) / 2 ≤ a := by
          intro hr1
          have h := ha1 hr1
          have hnn : 0 ≤ ((r - 1 : ℕ) : ℝ) * (ε / 8) := by positivity
          linarith
        have hm_next_pos : 1 ≤ OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec C (R - (r + 1)) := by
          have := OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec_ge_two hC1 (R - (r + 1))
          omega
        obtain ⟨I', A', a', hI'card, ha'0, ha'1, hA'b, hA'i⟩ :=
          OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.mantel_step_bound ht G hε hbig rfl rfl rfl
            hG hnoTri hI2 ha0 hha_pos hAb hAi hm_next_pos hKm
        refine ⟨I', A', a', hI'card, fun h => by omega, ?_, hA'b, hA'i⟩
        intro _
        by_cases hr0 : r = 0
        · subst hr0
          simpa using ha'0 rfl
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          have hprev := ha1 hr1
          have hstep := ha'1 hr1
          have hcast : ((r + 1 - 1 : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by
            have : r + 1 - 1 = (r - 1) + 1 := by omega
            rw [this, Nat.cast_add, Nat.cast_one]
          rw [hcast]
          linarith
    obtain ⟨I, A, a, hIcard, _, haR, hAb, _⟩ := hind R le_rfl
    have hIpos : 0 < I.card := by
      have h2 : 2 ≤ OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec C (R - R) :=
        OMA.Proof_arxiv_2305_11749_R1_H2_R1_H1.szRec_ge_two hC1 (R - R)
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hIpos
    have h1 := (hAb j hj).1
    have h2 : ((A j).card : ℝ) ≤ (t : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ (A j))
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have ha_le1 : a ≤ 1 := by nlinarith
    have ha_gt1 : 1 < a := by
      have hRge : 1 ≤ R := by dsimp only [R]; omega
      have h3 := haR hRge
      have hceil : (8 / ε : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by
        have hc : (8 / ε : ℝ) ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil _
        have hs : Nat.ceil (8 / ε) ≤ R - 1 := by dsimp only [R]; omega
        exact hc.trans (Nat.cast_le.mpr hs)
      have hmul : 1 ≤ ((R - 1 : ℕ) : ℝ) * (ε / 8) := by
        have h := (div_le_iff₀ hε).mp hceil
        linarith
      linarith
    linarith
