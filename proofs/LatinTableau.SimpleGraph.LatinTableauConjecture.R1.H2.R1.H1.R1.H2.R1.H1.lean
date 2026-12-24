import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1_H2_R1

/-!
# Simultaneous prefix-optimal schedule for 3-level lower-triangular matrices

Given a 3-element linearly ordered type `L` and positive weights `R, S : L → ℕ`, we construct a
schedule `M : L → Fin N → L → ℕ` on the lower-triangular support `j ≤ i` with block totals
`R i * S j`, per-step row bounds `≤ R i`, per-step column bounds `≤ S j`, and simultaneous prefix
optimality against every packing `P` with row sums `≤ R i * k` and column sums `≤ S j * k`.

By order isomorphism `L ≃o Fin 3` and transpose-reverse symmetry `(i, j) ↦ (2 - j, 2 - i)`, we
reduce to `L = Fin 3` with `R 0 + R 1 + R 2 ≤ S 0 + S 1 + S 2 =: N`. On the 10-cut concave
envelope `Phi k`, the increments `Delta t = Phi (t+1) - Phi t` are antitone with `Delta t ≥ R 2`.
Four direction-independent discrete intermediate-value allocations (`m11` two-pass, `m00`, `m20`
two-pass, `m22`) yield all six block schedules simultaneously hitting `Phi (min k N)` at every
prefix `k`.
-/

namespace LatinTableau3Schedule

open Finset

-- ============================================================================
-- Section 1: Discrete intermediate-value theorem and antitone Fin-sum lemmas
-- ============================================================================

private theorem exists_between_of_sum_le :
    ∀ {N : ℕ} (lo hi : Fin N → ℕ) (T : ℕ),
      (∀ t, lo t ≤ hi t) → (∑ t, lo t) ≤ T → T ≤ ∑ t, hi t →
      ∃ x : Fin N → ℕ, (∀ t, lo t ≤ x t ∧ x t ≤ hi t) ∧ ∑ t, x t = T
  | 0, _, _, T, _, hlo, hhi => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hlo hhi
    exact ⟨Fin.elim0, fun t => t.elim0, by simp; omega⟩
  | N + 1, lo, hi, T, hle, hlo, hhi => by
    rw [Fin.sum_univ_castSucc] at hlo hhi
    let loS := ∑ i : Fin N, lo i.castSucc
    let hiS := ∑ i : Fin N, hi i.castSucc
    let a := lo (Fin.last N)
    let b := hi (Fin.last N)
    have hab : a ≤ b := hle (Fin.last N)
    let y := min b (T - loS)
    have hlo_hi : loS ≤ hiS := Finset.sum_le_sum fun i _ => hle i.castSucc
    have hy_lo : a ≤ y := by dsimp only [y, a, b, loS, hiS] at *; omega
    have hy_hi : y ≤ b := by dsimp only [y, a, b, loS, hiS] at *; omega
    have hT'_lo : loS ≤ T - y := by dsimp only [y, a, b, loS, hiS] at *; omega
    have hT'_hi : T - y ≤ hiS := by dsimp only [y, a, b, loS, hiS] at *; omega
    obtain ⟨x', hx', hsum'⟩ :=
      exists_between_of_sum_le (fun i : Fin N => lo i.castSucc) (fun i : Fin N => hi i.castSucc)
        (T - y) (fun i => hle i.castSucc) hT'_lo hT'_hi
    refine ⟨Fin.snoc x' y, ?_, ?_⟩
    · intro t
      refine Fin.lastCases ?_ ?_ t
      · simp only [Fin.snoc_last]; exact ⟨hy_lo, hy_hi⟩
      · intro i; simp only [Fin.snoc_castSucc]; exact hx' i
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hsum']
      dsimp only [y, a, b, loS, hiS] at *; omega

private theorem exists_twopass {N : ℕ} (lo mid hi : Fin N → ℕ) (T : ℕ)
    (h1 : ∀ t, lo t ≤ mid t) (h2 : ∀ t, mid t ≤ hi t)
    (hlo : (∑ t, lo t) ≤ T) (hhi : T ≤ ∑ t, hi t) :
    ∃ x : Fin N → ℕ,
      (∀ t, lo t ≤ x t ∧ x t ≤ hi t) ∧ ∑ t, x t = T ∧
      ((∀ t, x t ≤ mid t) ∨ (∀ t, mid t ≤ x t)) := by
  by_cases h : T ≤ ∑ t, mid t
  · obtain ⟨x, hx, hs⟩ := exists_between_of_sum_le lo mid T h1 hlo h
    exact ⟨x, fun t => ⟨(hx t).1, (hx t).2.trans (h2 t)⟩, hs, Or.inl fun t => (hx t).2⟩
  · obtain ⟨x, hx, hs⟩ := exists_between_of_sum_le mid hi T h2 (by omega) hhi
    exact ⟨x, fun t => ⟨(h1 t).trans (hx t).1, (hx t).2⟩, hs, Or.inr fun t => (hx t).1⟩

private theorem sum_filter_lt_succ {N : ℕ} (f : Fin N → ℕ) {k : ℕ} (hk : k < N) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k + 1), f t) =
      (∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), f t) + f ⟨k, hk⟩ := by
  have hset : Finset.univ.filter (fun t : Fin N => t.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun t : Fin N => t.val < k)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert]
  · omega
  · simp

private theorem sum_filter_lt_add_ge {N : ℕ} (f : Fin N → ℕ) (k : ℕ) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), f t) +
      (∑ t ∈ Finset.univ.filter (fun t : Fin N => k ≤ t.val), f t) = ∑ t, f t := by
  have hdisj : Disjoint (Finset.univ.filter (fun t : Fin N => t.val < k))
      (Finset.univ.filter (fun t : Fin N => k ≤ t.val)) := by
    rw [Finset.disjoint_left]; intro t h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  rw [← Finset.sum_union hdisj]
  congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact Nat.lt_or_ge t.val k

private theorem card_filter_lt {N : ℕ} {k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter (fun t : Fin N => t.val < k)).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < N := by omega
    have hset : Finset.univ.filter (fun t : Fin N => t.val < k + 1) =
        insert ⟨k, hlt⟩ (Finset.univ.filter (fun t : Fin N => t.val < k)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hset, Finset.card_insert_of_notMem (by simp), ih (by omega)]

private theorem antitone_prefix_split {N : ℕ} (f : Fin N → ℕ)
    (hf : ∀ i j : Fin N, i ≤ j → f j ≤ f i) (L : ℕ) :
    ∃ k ≤ N,
      (∀ t : Fin N, t.val < k → L ≤ f t) ∧
      (∀ t : Fin N, k ≤ t.val → f t ≤ L) := by
  by_cases hall : ∀ t : Fin N, L ≤ f t
  · exact ⟨N, le_rfl, fun t _ => hall t, fun t ht => (Nat.not_le.mpr t.isLt ht).elim⟩
  · push Not at hall
    let S := Finset.univ.filter (fun t : Fin N => f t < L)
    have hS : S.Nonempty := by
      obtain ⟨t, ht⟩ := hall; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
    let m := S.min' hS
    have hm_mem : f m < L := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    refine ⟨m.val, le_of_lt m.isLt, ?_, ?_⟩
    · intro t ht
      by_contra hlt; push Not at hlt
      have hle : m ≤ t := Finset.min'_le S t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact Nat.not_lt.mpr hle ht
    · intro t ht
      exact le_of_lt (lt_of_le_of_lt (hf m t ht) hm_mem)

private theorem antitone_sum_sub_eq {N : ℕ} (f : Fin N → ℕ)
    (hf : ∀ i j : Fin N, i ≤ j → f j ≤ f i) (L : ℕ) :
    ∃ k ≤ N, (∑ t, (f t - L)) + k * L =
      ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), f t := by
  obtain ⟨k, hkN, hge, hle⟩ := antitone_prefix_split f hf L
  refine ⟨k, hkN, ?_⟩
  rw [← sum_filter_lt_add_ge (fun t => f t - L) k]
  have htail : (∑ t ∈ Finset.univ.filter (fun t : Fin N => k ≤ t.val), (f t - L)) = 0 :=
    Finset.sum_eq_zero fun t ht => Nat.sub_eq_zero_of_le (hle t (Finset.mem_filter.mp ht).2)
  rw [htail, add_zero]
  have hconst : k * L = ∑ _t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), L := by
    rw [Finset.sum_const, smul_eq_mul, card_filter_lt hkN]
  rw [hconst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => Nat.sub_add_cancel (hge t (Finset.mem_filter.mp ht).2)

private theorem antitone_sum_min_eq {N : ℕ} (f : Fin N → ℕ)
    (hf : ∀ i j : Fin N, i ≤ j → f j ≤ f i) (L : ℕ) :
    ∃ k ≤ N, ∑ t, min L (f t) =
      k * L + ∑ t ∈ Finset.univ.filter (fun t : Fin N => k ≤ t.val), f t := by
  obtain ⟨k, hkN, hge, hle⟩ := antitone_prefix_split f hf L
  refine ⟨k, hkN, ?_⟩
  rw [← sum_filter_lt_add_ge (fun t => min L (f t)) k]
  congr 1
  · calc (∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), min L (f t))
        = ∑ _t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), L :=
          Finset.sum_congr rfl fun t ht => min_eq_left (hge t (Finset.mem_filter.mp ht).2)
      _ = k * L := by rw [Finset.sum_const, smul_eq_mul, card_filter_lt hkN]
  · exact Finset.sum_congr rfl fun t ht => min_eq_right (hle t (Finset.mem_filter.mp ht).2)

private theorem antitone_sum_subset_le :
    ∀ {N : ℕ} (f : Fin N → ℕ), (∀ i j : Fin N, i ≤ j → f j ≤ f i) →
      ∀ E : Finset (Fin N),
        ∑ t ∈ E, f t ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < E.card), f t
  | 0, _, _, E => by
    have hE : E = ∅ := Finset.eq_empty_of_isEmpty E
    subst hE; simp
  | N + 1, f, hf, E => by
    let E0 : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.castSucc ∈ E)
    have hE0_sum : ∑ i ∈ E0, f i.castSucc = ∑ t ∈ E.erase (Fin.last N), f t := by
      refine Finset.sum_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, hi⟩
      · intro i₁ _ i₂ _ h; exact Fin.castSucc_injective N h
      · intro t ht
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ht
        refine ⟨t.castPred hne, ?_, Fin.castSucc_castPred t hne⟩
        simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_castPred]
        exact hmem
      · intro _ _; rfl
    have hE0_card : E0.card = (E.erase (Fin.last N)).card := by
      refine Finset.card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
      · intro i hi
        simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, hi⟩
      · intro i₁ _ i₂ _ h; exact Fin.castSucc_injective N h
      · intro t ht
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ht
        refine ⟨t.castPred hne, ?_, Fin.castSucc_castPred t hne⟩
        simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_castPred]
        exact hmem
    have hIH := antitone_sum_subset_le (fun i : Fin N => f i.castSucc)
      (fun i j hij => hf i.castSucc j.castSucc hij) E0
    have hcast_pref : ∀ k ≤ N,
        (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k), f i.castSucc) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin (N + 1) => t.val < k), f t := by
      intro k hk
      refine Finset.sum_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h; exact Fin.castSucc_injective N h
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have hlt : t.val < N := lt_of_lt_of_le ht hk
        exact ⟨⟨t.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, Fin.ext rfl⟩
      · intro _ _; rfl
    have hE0_leN : E0.card ≤ N := by
      calc E0.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ E0
        _ = N := Fintype.card_fin N
    by_cases hlast : Fin.last N ∈ E
    · have hcardE : E.card = E0.card + 1 := by
        rw [hE0_card, Finset.card_erase_add_one hlast]
      have hsumE : ∑ t ∈ E, f t = (∑ t ∈ E.erase (Fin.last N), f t) + f (Fin.last N) := by
        rw [← Finset.sum_erase_add _ _ hlast]
      rw [hsumE, ← hE0_sum, hcardE, sum_filter_lt_succ f (Nat.lt_succ_of_le hE0_leN),
        ← hcast_pref E0.card hE0_leN]
      have hflast : f (Fin.last N) ≤ f ⟨E0.card, Nat.lt_succ_of_le hE0_leN⟩ :=
        hf ⟨E0.card, Nat.lt_succ_of_le hE0_leN⟩ (Fin.last N) (by simp [Fin.le_iff_val_le_val, hE0_leN])
      omega
    · have hEr : E.erase (Fin.last N) = E := Finset.erase_eq_of_notMem hlast
      rw [hEr] at hE0_sum hE0_card
      rw [← hE0_sum, ← hE0_card, ← hcast_pref E0.card hE0_leN]
      exact hIH

private theorem antitone_sum_compl_ge {N : ℕ} (f : Fin N → ℕ)
    (hf : ∀ i j : Fin N, i ≤ j → f j ≤ f i) (E : Finset (Fin N)) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin N => E.card ≤ t.val), f t) ≤ ∑ t ∈ Eᶜ, f t := by
  have h1 := antitone_sum_subset_le f hf E
  have h2 := sum_filter_lt_add_ge f E.card
  have h3 : (∑ t ∈ E, f t) + (∑ t ∈ Eᶜ, f t) = ∑ t, f t := Finset.sum_add_sum_compl E f
  omega

-- ============================================================================
-- Section 2: The 10-cut concave envelope Phi(k) for R0+R1+R2 ≤ S0+S1+S2
-- ============================================================================

section Envelope

variable (R0 R1 R2 S0 S1 S2 : ℕ)

private def totalW : ℕ :=
  R0 * S0 + R1 * S0 + R1 * S1 + R2 * S0 + R2 * S1 + R2 * S2

private def cut0 (_k : ℕ) : ℕ := totalW R0 R1 R2 S0 S1 S2
private def cut1 (k : ℕ) : ℕ := k * (R0 + R1 + R2)
private def cut2 (k : ℕ) : ℕ := k * (S0 + S1 + S2)
private def cut3 (k : ℕ) : ℕ := R0 * S0 + k * (R1 + R2)
private def cut4 (k : ℕ) : ℕ := R0 * S0 + R1 * S0 + R1 * S1 + k * R2
private def cut5 (k : ℕ) : ℕ := R1 * S1 + R2 * S1 + R2 * S2 + k * S0
private def cut6 (k : ℕ) : ℕ := R2 * S2 + k * (S0 + S1)
private def cut7 (k : ℕ) : ℕ := R1 * S1 + k * (R2 + S0)
private def cut8 (k : ℕ) : ℕ := k * (R2 + S0 + S1)
private def cut9 (k : ℕ) : ℕ := k * (R1 + R2 + S0)

private def Phi (k : ℕ) : ℕ :=
  min (cut0 R0 R1 R2 S0 S1 S2 k)
  (min (cut1 R0 R1 R2 k)
  (min (cut2 S0 S1 S2 k)
  (min (cut3 R0 R1 R2 S0 k)
  (min (cut4 R0 R1 R2 S0 S1 k)
  (min (cut5 R1 R2 S0 S1 S2 k)
  (min (cut6 R2 S0 S1 S2 k)
  (min (cut7 R1 R2 S0 S1 k)
  (min (cut8 R2 S0 S1 k)
       (cut9 R1 R2 S0 k)))))))))

private theorem Phi_le_0 (k : ℕ) : Phi R0 R1 R2 S0 S1 S2 k ≤ totalW R0 R1 R2 S0 S1 S2 := by
  unfold Phi cut0; omega
private theorem Phi_le_1 (k : ℕ) : Phi R0 R1 R2 S0 S1 S2 k ≤ k * (R0 + R1 + R2) := by
  unfold Phi cut1; omega
private theorem Phi_le_2 (k : ℕ) : Phi R0 R1 R2 S0 S1 S2 k ≤ k * (S0 + S1 + S2) := by
  unfold Phi cut2; omega
private theorem Phi_le_3 (k : ℕ) : Phi R0 R1 R2 S0 S1 S2 k ≤ R0 * S0 + k * (R1 + R2) := by
  unfold Phi cut3; omega
private theorem Phi_le_4 (k : ℕ) :
    Phi R0 R1 R2 S0 S1 S2 k ≤ R0 * S0 + R1 * S0 + R1 * S1 + k * R2 := by
  unfold Phi cut4; omega
private theorem Phi_le_5 (k : ℕ) :
    Phi R0 R1 R2 S0 S1 S2 k ≤ R1 * S1 + R2 * S1 + R2 * S2 + k * S0 := by
  unfold Phi cut5; omega
private theorem Phi_le_6 (k : ℕ) : Phi R0 R1 R2 S0 S1 S2 k ≤ R2 * S2 + k * (S0 + S1) := by
  unfold Phi cut6; omega
private theorem Phi_le_7 (k : ℕ) : Phi R0 R1 R2 S0 S1 S2 k ≤ R1 * S1 + k * (R2 + S0) := by
  unfold Phi cut7; omega
private theorem Phi_le_8 (k : ℕ) : Phi R0 R1 R2 S0 S1 S2 k ≤ k * (R2 + S0 + S1) := by
  unfold Phi cut8; omega
private theorem Phi_le_9 (k : ℕ) : Phi R0 R1 R2 S0 S1 S2 k ≤ k * (R1 + R2 + S0) := by
  unfold Phi cut9; omega

private theorem le_Phi {x k : ℕ}
    (h0 : x ≤ cut0 R0 R1 R2 S0 S1 S2 k) (h1 : x ≤ cut1 R0 R1 R2 k)
    (h2 : x ≤ cut2 S0 S1 S2 k) (h3 : x ≤ cut3 R0 R1 R2 S0 k)
    (h4 : x ≤ cut4 R0 R1 R2 S0 S1 k) (h5 : x ≤ cut5 R1 R2 S0 S1 S2 k)
    (h6 : x ≤ cut6 R2 S0 S1 S2 k) (h7 : x ≤ cut7 R1 R2 S0 S1 k)
    (h8 : x ≤ cut8 R2 S0 S1 k) (h9 : x ≤ cut9 R1 R2 S0 k) :
    x ≤ Phi R0 R1 R2 S0 S1 S2 k :=
  le_min h0 (le_min h1 (le_min h2 (le_min h3 (le_min h4
    (le_min h5 (le_min h6 (le_min h7 (le_min h8 h9))))))))

private theorem Phi_zero : Phi R0 R1 R2 S0 S1 S2 0 = 0 := by
  have h := Phi_le_1 R0 R1 R2 S0 S1 S2 0; simp at h; exact h

private theorem Phi_mono {k1 k2 : ℕ} (hk : k1 ≤ k2) :
    Phi R0 R1 R2 S0 S1 S2 k1 ≤ Phi R0 R1 R2 S0 S1 S2 k2 := by
  refine le_Phi R0 R1 R2 S0 S1 S2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (Phi_le_0 R0 R1 R2 S0 S1 S2 k1)
  · exact (Phi_le_1 R0 R1 R2 S0 S1 S2 k1).trans (by unfold cut1; nlinarith only [hk])
  · exact (Phi_le_2 R0 R1 R2 S0 S1 S2 k1).trans (by unfold cut2; nlinarith only [hk])
  · exact (Phi_le_3 R0 R1 R2 S0 S1 S2 k1).trans (by unfold cut3; nlinarith only [hk])
  · exact (Phi_le_4 R0 R1 R2 S0 S1 S2 k1).trans (by unfold cut4; nlinarith only [hk])
  · exact (Phi_le_5 R0 R1 R2 S0 S1 S2 k1).trans (by unfold cut5; nlinarith only [hk])
  · exact (Phi_le_6 R0 R1 R2 S0 S1 S2 k1).trans (by unfold cut6; nlinarith only [hk])
  · exact (Phi_le_7 R0 R1 R2 S0 S1 S2 k1).trans (by unfold cut7; nlinarith only [hk])
  · exact (Phi_le_8 R0 R1 R2 S0 S1 S2 k1).trans (by unfold cut8; nlinarith only [hk])
  · exact (Phi_le_9 R0 R1 R2 S0 S1 S2 k1).trans (by unfold cut9; nlinarith only [hk])

private theorem Phi_eq_total_of_ge (hRS : R0 + R1 + R2 ≤ S0 + S1 + S2)
    {k : ℕ} (hk : S0 + S1 + S2 ≤ k) :
    Phi R0 R1 R2 S0 S1 S2 k = totalW R0 R1 R2 S0 S1 S2 := by
  apply le_antisymm (Phi_le_0 R0 R1 R2 S0 S1 S2 k)
  refine le_Phi R0 R1 R2 S0 S1 S2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, totalW]; nlinarith only [hRS, hk]

private theorem min_affine_concave {f g : ℕ → ℕ}
    (hf : ∀ t, f t + f (t + 2) ≤ 2 * f (t + 1))
    (hg : ∀ t, g t + g (t + 2) ≤ 2 * g (t + 1)) :
    ∀ t, min (f t) (g t) + min (f (t + 2)) (g (t + 2)) ≤ 2 * min (f (t + 1)) (g (t + 1)) := by
  intro t
  have h1 := hf t; have h2 := hg t
  omega

private theorem affine_concave (a b : ℕ) :
    ∀ t, (a + t * b) + (a + (t + 2) * b) ≤ 2 * (a + (t + 1) * b) := by
  intro t; nlinarith

private theorem Phi_concave (t : ℕ) :
    Phi R0 R1 R2 S0 S1 S2 t + Phi R0 R1 R2 S0 S1 S2 (t + 2) ≤
      2 * Phi R0 R1 R2 S0 S1 S2 (t + 1) := by
  unfold Phi
  have h0 : ∀ t, cut0 R0 R1 R2 S0 S1 S2 t + cut0 R0 R1 R2 S0 S1 S2 (t + 2) ≤
      2 * cut0 R0 R1 R2 S0 S1 S2 (t + 1) := fun _ => by unfold cut0; omega
  have h1 : ∀ t, cut1 R0 R1 R2 t + cut1 R0 R1 R2 (t + 2) ≤ 2 * cut1 R0 R1 R2 (t + 1) :=
    fun t => by unfold cut1; nlinarith
  have h2 : ∀ t, cut2 S0 S1 S2 t + cut2 S0 S1 S2 (t + 2) ≤ 2 * cut2 S0 S1 S2 (t + 1) :=
    fun t => by unfold cut2; nlinarith
  have h3 : ∀ t, cut3 R0 R1 R2 S0 t + cut3 R0 R1 R2 S0 (t + 2) ≤ 2 * cut3 R0 R1 R2 S0 (t + 1) :=
    affine_concave (R0 * S0) (R1 + R2)
  have h4 : ∀ t, cut4 R0 R1 R2 S0 S1 t + cut4 R0 R1 R2 S0 S1 (t + 2) ≤
      2 * cut4 R0 R1 R2 S0 S1 (t + 1) := affine_concave (R0 * S0 + R1 * S0 + R1 * S1) R2
  have h5 : ∀ t, cut5 R1 R2 S0 S1 S2 t + cut5 R1 R2 S0 S1 S2 (t + 2) ≤
      2 * cut5 R1 R2 S0 S1 S2 (t + 1) := affine_concave (R1 * S1 + R2 * S1 + R2 * S2) S0
  have h6 : ∀ t, cut6 R2 S0 S1 S2 t + cut6 R2 S0 S1 S2 (t + 2) ≤ 2 * cut6 R2 S0 S1 S2 (t + 1) :=
    affine_concave (R2 * S2) (S0 + S1)
  have h7 : ∀ t, cut7 R1 R2 S0 S1 t + cut7 R1 R2 S0 S1 (t + 2) ≤ 2 * cut7 R1 R2 S0 S1 (t + 1) :=
    affine_concave (R1 * S1) (R2 + S0)
  have h8 : ∀ t, cut8 R2 S0 S1 t + cut8 R2 S0 S1 (t + 2) ≤ 2 * cut8 R2 S0 S1 (t + 1) :=
    fun t => by unfold cut8; nlinarith
  have h9 : ∀ t, cut9 R1 R2 S0 t + cut9 R1 R2 S0 (t + 2) ≤ 2 * cut9 R1 R2 S0 (t + 1) :=
    fun t => by unfold cut9; nlinarith
  exact min_affine_concave h0 (min_affine_concave h1 (min_affine_concave h2
    (min_affine_concave h3 (min_affine_concave h4 (min_affine_concave h5
      (min_affine_concave h6 (min_affine_concave h7 (min_affine_concave h8 h9)))))))) t

private def Delta (t : ℕ) : ℕ :=
  Phi R0 R1 R2 S0 S1 S2 (t + 1) - Phi R0 R1 R2 S0 S1 S2 t

private theorem Delta_antitone {i j : ℕ} (hij : i ≤ j) :
    Delta R0 R1 R2 S0 S1 S2 j ≤ Delta R0 R1 R2 S0 S1 S2 i := by
  induction hij with
  | refl => exact le_rfl
  | step h ih =>
    rename_i k
    have hc := Phi_concave R0 R1 R2 S0 S1 S2 k
    have hm1 := Phi_mono R0 R1 R2 S0 S1 S2 (Nat.le_succ k)
    have hm2 := Phi_mono R0 R1 R2 S0 S1 S2 (Nat.le_succ (k + 1))
    unfold Delta at ih ⊢
    simp only [Nat.succ_eq_add_one] at hc hm1 hm2 ih ⊢
    have h2 : k + 1 + 1 = k + 2 := rfl
    rw [h2] at hm2 ⊢
    omega

private theorem Delta_ge_R2 (hRS : R0 + R1 + R2 ≤ S0 + S1 + S2)
    {t : ℕ} (ht : t < S0 + S1 + S2) :
    R2 ≤ Delta R0 R1 R2 S0 S1 S2 t := by
  set N := S0 + S1 + S2
  have hle : Delta R0 R1 R2 S0 S1 S2 (N - 1) ≤ Delta R0 R1 R2 S0 S1 S2 t :=
    Delta_antitone R0 R1 R2 S0 S1 S2 (by omega)
  have hN_pos : 1 ≤ N := by omega
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
  have hPhiN := Phi_eq_total_of_ge R0 R1 R2 S0 S1 S2 hRS (le_refl N)
  have hcut4 := Phi_le_4 R0 R1 R2 S0 S1 S2 (N - 1)
  have hNR2 : (N - 1) * R2 + R2 = N * R2 := by
    rw [← Nat.succ_mul]; congr 1
  have htot : totalW R0 R1 R2 S0 S1 S2 =
      R0 * S0 + R1 * S0 + R1 * S1 + (N - 1) * R2 + R2 := by
    unfold totalW; rw [add_assoc _ ((N - 1) * R2), hNR2]; dsimp only [N]; ring
  have hle' : totalW R0 R1 R2 S0 S1 S2 - Phi R0 R1 R2 S0 S1 S2 (N - 1) ≤
      Delta R0 R1 R2 S0 S1 S2 t := by
    have := hle; unfold Delta at this; rw [hN1, hPhiN] at this; exact this
  omega

private theorem Delta_le_slopes (t : ℕ) :
    Delta R0 R1 R2 S0 S1 S2 t ≤ R0 + R1 + R2 ∧
    Delta R0 R1 R2 S0 S1 S2 t ≤ S0 + S1 + S2 ∧
    Delta R0 R1 R2 S0 S1 S2 t ≤ R2 + S0 + S1 ∧
    Delta R0 R1 R2 S0 S1 S2 t ≤ R1 + R2 + S0 := by
  have h0 : Delta R0 R1 R2 S0 S1 S2 t ≤ Phi R0 R1 R2 S0 S1 S2 1 := by
    have h := Delta_antitone R0 R1 R2 S0 S1 S2 (Nat.zero_le t)
    have h1 : Delta R0 R1 R2 S0 S1 S2 0 = Phi R0 R1 R2 S0 S1 S2 1 := by
      unfold Delta; rw [Phi_zero]; simp
    omega
  have h1 := Phi_le_1 R0 R1 R2 S0 S1 S2 1
  have h2 := Phi_le_2 R0 R1 R2 S0 S1 S2 1
  have h8 := Phi_le_8 R0 R1 R2 S0 S1 S2 1
  have h9 := Phi_le_9 R0 R1 R2 S0 S1 S2 1
  simp only [one_mul] at h1 h2 h8 h9
  omega

private theorem sum_Delta_prefix {N : ℕ} {k : ℕ} (hk : k ≤ N) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), Delta R0 R1 R2 S0 S1 S2 t.val) =
      Phi R0 R1 R2 S0 S1 S2 k := by
  induction k with
  | zero => simp [Phi_zero]
  | succ k ih =>
    rw [sum_filter_lt_succ _ (by omega), ih (by omega)]
    have hm := Phi_mono R0 R1 R2 S0 S1 S2 (Nat.le_succ k)
    simp only [Delta, Nat.succ_eq_add_one] at hm ⊢
    omega

private theorem sum_g_prefix (hRS : R0 + R1 + R2 ≤ S0 + S1 + S2)
    {k : ℕ} (hk : k ≤ S0 + S1 + S2) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin (S0 + S1 + S2) => t.val < k),
      (Delta R0 R1 R2 S0 S1 S2 t.val - R2)) + k * R2 =
      Phi R0 R1 R2 S0 S1 S2 k := by
  have hconst : k * R2 =
      ∑ _t ∈ Finset.univ.filter (fun t : Fin (S0 + S1 + S2) => t.val < k), R2 := by
    rw [Finset.sum_const, smul_eq_mul, card_filter_lt hk]
  rw [hconst, ← Finset.sum_add_distrib, ← sum_Delta_prefix R0 R1 R2 S0 S1 S2 hk]
  refine Finset.sum_congr rfl fun t _ => Nat.sub_add_cancel (Delta_ge_R2 R0 R1 R2 S0 S1 S2 hRS t.isLt)

-- Key algebraic lemma for Step 4 (#7 Pass 1): c = max(a, R0+R1+R2, S0+S1)
private theorem key_cut_lemma7 (hRS : R0 + R1 + R2 ≤ S0 + S1 + S2)
    (_hR2S1 : R2 < S1) {a : ℕ} (ha_lo : S0 + S2 < a) (ha_hi : a ≤ S0 + S1 + S2) :
    Phi R0 R1 R2 S0 S1 S2 a + R1 * S1 + max a (max (R0 + R1 + R2) (S0 + S1)) * (R2 + S0) ≤
      Phi R0 R1 R2 S0 S1 S2 (max a (max (R0 + R1 + R2) (S0 + S1))) + a * (S0 + S1) + R2 * (S0 + S2) := by
  set c := max a (max (R0 + R1 + R2) (S0 + S1))
  have hca : a ≤ c := le_max_left _ _
  have hcR : R0 + R1 + R2 ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcS : S0 + S1 ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hcN : c ≤ S0 + S1 + S2 := max_le ha_hi (max_le hRS (by omega))
  have ha1 := Phi_le_1 R0 R1 R2 S0 S1 S2 a
  have ha3 := Phi_le_3 R0 R1 R2 S0 S1 S2 a
  have ha6 := Phi_le_6 R0 R1 R2 S0 S1 S2 a
  have hcut4_le_0 : cut4 R0 R1 R2 S0 S1 c ≤ totalW R0 R1 R2 S0 S1 S2 := by
    unfold cut4 totalW; nlinarith
  have hgoal_of_4 : Phi R0 R1 R2 S0 S1 S2 a + R1 * S1 + c * (R2 + S0) ≤
      cut4 R0 R1 R2 S0 S1 c + a * (S0 + S1) + R2 * (S0 + S2) := by
    unfold cut4
    have hcases : c = a ∨ c = R0 + R1 + R2 ∨ c = S0 + S1 := by
      dsimp only [c]; omega
    rcases hcases with h1 | h2 | h3
    · have ha4 := Phi_le_4 R0 R1 R2 S0 S1 S2 a
      rw [h1] at hcR ⊢
      nlinarith
    · rw [h2]; nlinarith
    · rw [h3] at hcR ⊢; nlinarith
  -- Prove the bound for Phi c directly via le_Phi on shifted target:
  have h10 : Phi R0 R1 R2 S0 S1 S2 a + R1 * S1 + c * (R2 + S0) -
      (a * (S0 + S1) + R2 * (S0 + S2)) ≤ Phi R0 R1 R2 S0 S1 S2 c := by
    refine le_Phi R0 R1 R2 S0 S1 S2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · unfold cut0; omega
    · unfold cut1
      have : Phi R0 R1 R2 S0 S1 S2 a + R1 * S1 + c * (R2 + S0) ≤
        c * (R0 + R1 + R2) + a * (S0 + S1) + R2 * (S0 + S2) := by
        nlinarith only [ha3, hca, hcR, hcS, hcN, hRS, _hR2S1, ha_lo, ha_hi]
      omega
    · unfold cut2
      have : Phi R0 R1 R2 S0 S1 S2 a + R1 * S1 + c * (R2 + S0) ≤
        c * (S0 + S1 + S2) + a * (S0 + S1) + R2 * (S0 + S2) := by
        nlinarith only [ha6, hca, hcR, hcS, hcN, hRS, _hR2S1, ha_lo, ha_hi]
      omega
    · unfold cut3
      have : Phi R0 R1 R2 S0 S1 S2 a + R1 * S1 + c * (R2 + S0) ≤
        R0 * S0 + c * (R1 + R2) + a * (S0 + S1) + R2 * (S0 + S2) := by
        nlinarith only [ha3, hca, hcR, hcS, hcN, hRS, _hR2S1, ha_lo, ha_hi]
      omega
    · omega
    · unfold cut5
      have : Phi R0 R1 R2 S0 S1 S2 a + R1 * S1 + c * (R2 + S0) ≤
        R1 * S1 + R2 * S1 + R2 * S2 + c * S0 + a * (S0 + S1) + R2 * (S0 + S2) := by
        nlinarith only [ha6, hca, hcR, hcS, hcN, hRS, _hR2S1, ha_lo, ha_hi]
      omega
    · unfold cut6
      have : Phi R0 R1 R2 S0 S1 S2 a + R1 * S1 + c * (R2 + S0) ≤
        R2 * S2 + c * (S0 + S1) + a * (S0 + S1) + R2 * (S0 + S2) := by
        nlinarith only [ha6, hca, hcR, hcS, hcN, hRS, _hR2S1, ha_lo, ha_hi]
      omega
    · unfold cut7
      have : Phi R0 R1 R2 S0 S1 S2 a + R1 * S1 + c * (R2 + S0) ≤
        R1 * S1 + c * (R2 + S0) + a * (S0 + S1) + R2 * (S0 + S2) := by
        nlinarith only [ha6]
      omega
    · unfold cut8
      have : Phi R0 R1 R2 S0 S1 S2 a + R1 * S1 + c * (R2 + S0) ≤
        c * (R2 + S0 + S1) + a * (S0 + S1) + R2 * (S0 + S2) := by
        nlinarith only [ha6, hcR]
      omega
    · unfold cut9
      have : Phi R0 R1 R2 S0 S1 S2 a + R1 * S1 + c * (R2 + S0) ≤
        c * (R1 + R2 + S0) + a * (S0 + S1) + R2 * (S0 + S2) := by
        nlinarith only [ha6, hcS]
      omega
  omega

-- ============================================================================
-- Section 3: Main schedule construction when R0 + R1 + R2 ≤ S0 + S1 + S2
-- ============================================================================

private theorem sum_g_total (hRS : R0 + R1 + R2 ≤ S0 + S1 + S2) :
    ∑ t : Fin (S0 + S1 + S2), (Delta R0 R1 R2 S0 S1 S2 t.val - R2) =
      R0 * S0 + R1 * S0 + R1 * S1 := by
  have h1 := sum_g_prefix R0 R1 R2 S0 S1 S2 hRS (le_refl (S0 + S1 + S2))
  have hfilt : Finset.univ.filter (fun t : Fin (S0 + S1 + S2) => t.val < S0 + S1 + S2) =
      Finset.univ := by
    ext t; simp
  rw [hfilt, Phi_eq_total_of_ge R0 R1 R2 S0 S1 S2 hRS le_rfl] at h1
  have hNR2 : (S0 + S1 + S2) * R2 = R2 * S0 + R2 * S1 + R2 * S2 := by ring
  have htw : totalW R0 R1 R2 S0 S1 S2 =
      R0 * S0 + R1 * S0 + R1 * S1 + (R2 * S0 + R2 * S1 + R2 * S2) := by
    simp only [totalW]; ring
  rw [hNR2, htw] at h1
  omega

-- Step 1: m11 via two-pass IVT
private theorem step1_m11 (hRS : R0 + R1 + R2 ≤ S0 + S1 + S2) :
    let N := S0 + S1 + S2
    let D : Fin N → ℕ := fun t => Delta R0 R1 R2 S0 S1 S2 t.val
    let g : Fin N → ℕ := fun t => D t - R2
    let lo11 : Fin N → ℕ := fun t => g t - S0
    let hi11 : Fin N → ℕ := fun t => min R1 (min S1 (g t))
    let mid11 : Fin N → ℕ := fun t => min (hi11 t) (D t - S0)
    ∃ m11 : Fin N → ℕ,
      (∀ t, lo11 t ≤ m11 t ∧ m11 t ≤ hi11 t) ∧
      (∑ t, m11 t = R1 * S1) ∧
      ((∀ t, m11 t ≤ mid11 t) ∨ (∀ t, mid11 t ≤ m11 t)) := by
  let N := S0 + S1 + S2
  let D : Fin N → ℕ := fun t => Delta R0 R1 R2 S0 S1 S2 t.val
  let g : Fin N → ℕ := fun t => D t - R2
  have hD_anti : ∀ i j : Fin N, i ≤ j → D j ≤ D i :=
    fun i j hij => Delta_antitone R0 R1 R2 S0 S1 S2 hij
  have hg_anti : ∀ i j : Fin N, i ≤ j → g j ≤ g i :=
    fun i j hij => Nat.sub_le_sub_right (hD_anti i j hij) R2
  have hD_ge : ∀ t : Fin N, R2 ≤ D t :=
    fun t => Delta_ge_R2 R0 R1 R2 S0 S1 S2 hRS t.isLt
  have hD_sl : ∀ t : Fin N, D t ≤ R0 + R1 + R2 ∧ D t ≤ N ∧ D t ≤ R2 + S0 + S1 ∧ D t ≤ R1 + R2 + S0 :=
    fun t => Delta_le_slopes R0 R1 R2 S0 S1 S2 t.val
  have hsum_g : ∑ t : Fin N, g t = R0 * S0 + R1 * S0 + R1 * S1 :=
    sum_g_total R0 R1 R2 S0 S1 S2 hRS
  have hsum_g_pref : ∀ k ≤ N,
      (∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), g t) + k * R2 =
        Phi R0 R1 R2 S0 S1 S2 k :=
    fun k hk => sum_g_prefix R0 R1 R2 S0 S1 S2 hRS hk
  let lo11 : Fin N → ℕ := fun t => g t - S0
  let hi11 : Fin N → ℕ := fun t => min R1 (min S1 (g t))
  let mid11 : Fin N → ℕ := fun t => min (hi11 t) (D t - S0)
  have h11_1 : ∀ t, lo11 t ≤ mid11 t := fun t => by
    have h1 := hD_ge t; have h2 := hD_sl t
    dsimp only [lo11, mid11, hi11, g]; omega
  have h11_2 : ∀ t, mid11 t ≤ hi11 t := fun t => min_le_left _ _
  have h11_lo : (∑ t, lo11 t) ≤ R1 * S1 := by
    obtain ⟨k, hkN, hsum⟩ := antitone_sum_sub_eq g hg_anti S0
    have hgp := hsum_g_pref k hkN
    have hc7 := Phi_le_7 R0 R1 R2 S0 S1 S2 k
    have : k * R2 + k * S0 = k * (R2 + S0) := by ring
    dsimp only [lo11]; omega
  have h11_hi : R1 * S1 ≤ ∑ t, hi11 t := by
    have hrew : (∑ t, hi11 t) = ∑ t, min (min R1 S1) (g t) :=
      Finset.sum_congr rfl fun t _ => by dsimp only [hi11]; omega
    rw [hrew]
    obtain ⟨k, hkN, hsum⟩ := antitone_sum_min_eq g hg_anti (min R1 S1)
    rw [hsum]
    have hgp := hsum_g_pref k hkN
    have hsplit := sum_filter_lt_add_ge g k
    have hc3 := Phi_le_3 R0 R1 R2 S0 S1 S2 k
    have hc4 := Phi_le_4 R0 R1 R2 S0 S1 S2 k
    have hc8 := Phi_le_8 R0 R1 R2 S0 S1 S2 k
    by_cases hR1S1 : R1 ≤ S1
    · rw [min_eq_left hR1S1]
      nlinarith only [hgp, hsplit, hsum_g, hc3]
    · rw [min_eq_right (le_of_not_ge hR1S1)]
      by_cases hkR : k ≤ R0 + R1
      · nlinarith only [hgp, hsplit, hsum_g, hc8, hkR]
      · nlinarith only [hgp, hsplit, hsum_g, hc4, hkR]
  exact exists_twopass lo11 mid11 hi11 (R1 * S1) h11_1 h11_2 h11_lo h11_hi

-- Step 2: m00 via single IVT
private theorem step2_m00 (hRS : R0 + R1 + R2 ≤ S0 + S1 + S2)
    (m11 : Fin (S0 + S1 + S2) → ℕ)
    (hm11_b : ∀ t, Delta R0 R1 R2 S0 S1 S2 t.val - R2 - S0 ≤ m11 t ∧
      m11 t ≤ min R1 (min S1 (Delta R0 R1 R2 S0 S1 S2 t.val - R2)))
    (hm11_sum : ∑ t, m11 t = R1 * S1) :
    let N := S0 + S1 + S2
    let g : Fin N → ℕ := fun t => Delta R0 R1 R2 S0 S1 S2 t.val - R2
    ∃ m00 : Fin N → ℕ,
      (∀ t, g t - R1 ≤ m00 t ∧ m00 t ≤ min R0 (g t - m11 t)) ∧
      (∑ t, m00 t = R0 * S0) := by
  let N := S0 + S1 + S2
  let D : Fin N → ℕ := fun t => Delta R0 R1 R2 S0 S1 S2 t.val
  let g : Fin N → ℕ := fun t => D t - R2
  have hD_anti : ∀ i j : Fin N, i ≤ j → D j ≤ D i :=
    fun i j hij => Delta_antitone R0 R1 R2 S0 S1 S2 hij
  have hg_anti : ∀ i j : Fin N, i ≤ j → g j ≤ g i :=
    fun i j hij => Nat.sub_le_sub_right (hD_anti i j hij) R2
  have hD_ge : ∀ t : Fin N, R2 ≤ D t :=
    fun t => Delta_ge_R2 R0 R1 R2 S0 S1 S2 hRS t.isLt
  have hD_sl : ∀ t : Fin N, D t ≤ R0 + R1 + R2 ∧ D t ≤ N ∧ D t ≤ R2 + S0 + S1 ∧ D t ≤ R1 + R2 + S0 :=
    fun t => Delta_le_slopes R0 R1 R2 S0 S1 S2 t.val
  have hg_le : ∀ t : Fin N, g t ≤ R0 + R1 ∧ g t ≤ S0 + S1 ∧ g t ≤ R1 + S0 := fun t => by
    have := hD_ge t; have := hD_sl t; dsimp only [g]; omega
  have hsum_g : ∑ t : Fin N, g t = R0 * S0 + R1 * S0 + R1 * S1 :=
    sum_g_total R0 R1 R2 S0 S1 S2 hRS
  have hsum_g_pref : ∀ k ≤ N,
      (∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), g t) + k * R2 =
        Phi R0 R1 R2 S0 S1 S2 k :=
    fun k hk => sum_g_prefix R0 R1 R2 S0 S1 S2 hRS hk
  let lo00 : Fin N → ℕ := fun t => g t - R1
  let hi00 : Fin N → ℕ := fun t => min R0 (g t - m11 t)
  have h00_lh : ∀ t, lo00 t ≤ hi00 t := fun t => by
    have := hg_le t; have := (hm11_b t).2; dsimp only [lo00, hi00, g, D] at *; omega
  have h00_lo : (∑ t, lo00 t) ≤ R0 * S0 := by
    obtain ⟨k, hkN, hsum⟩ := antitone_sum_sub_eq g hg_anti R1
    have hgp := hsum_g_pref k hkN
    have hc3 := Phi_le_3 R0 R1 R2 S0 S1 S2 k
    have : k * R2 + k * R1 = k * (R1 + R2) := by ring
    dsimp only [lo00]; omega
  have h00_hi : R0 * S0 ≤ ∑ t, hi00 t := by
    let d : Fin N → ℕ := fun t => g t - m11 t
    have hd_sum : ∑ t, d t = R0 * S0 + R1 * S0 := by
      have hadd : (∑ t, d t) + ∑ t, m11 t = ∑ t, g t := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ =>
          Nat.sub_add_cancel ((hm11_b t).2.trans ((min_le_right _ _).trans (min_le_right _ _)))
      omega
    have hd_le : ∀ t, d t ≤ R0 + R1 := fun t => by
      have := (hg_le t).1; dsimp only [d]; omega
    let E := Finset.univ.filter (fun t : Fin N => R0 ≤ d t)
    by_cases hE : S0 ≤ E.card
    · calc R0 * S0 ≤ E.card * R0 := by nlinarith
        _ = ∑ _t ∈ E, R0 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ t ∈ E, hi00 t := Finset.sum_le_sum fun t ht => by
            have := (Finset.mem_filter.mp ht).2; dsimp only [hi00, d] at *; omega
        _ ≤ ∑ t, hi00 t := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    · have hdiff : (∑ t, hi00 t) + ∑ t ∈ E, (d t - R0) = ∑ t, d t := by
        rw [← Finset.sum_add_sum_compl E hi00, add_assoc, add_comm (∑ t ∈ Eᶜ, hi00 t), ← add_assoc,
          ← Finset.sum_add_distrib, ← Finset.sum_add_sum_compl E d]
        congr 1
        · exact Finset.sum_congr rfl fun t ht => by
            have := (Finset.mem_filter.mp ht).2; dsimp only [hi00, d] at *; omega
        · exact Finset.sum_congr rfl fun t ht => by
            have : ¬ R0 ≤ d t := by simpa [E] using ht
            dsimp only [hi00, d] at *; omega
      have hsub : ∑ t ∈ E, (d t - R0) ≤ E.card * R1 := by
        calc ∑ t ∈ E, (d t - R0) ≤ ∑ _t ∈ E, R1 :=
              Finset.sum_le_sum fun t _ => by have := hd_le t; omega
          _ = E.card * R1 := by rw [Finset.sum_const, smul_eq_mul]
      nlinarith only [hE, hd_sum, hdiff, hsub]
  exact exists_between_of_sum_le lo00 hi00 (R0 * S0) h00_lh h00_lo h00_hi

-- Step 3: m20 via two-pass IVT
private theorem step3_m20 (hRS : R0 + R1 + R2 ≤ S0 + S1 + S2)
    (m11 : Fin (S0 + S1 + S2) → ℕ)
    (hm11_b : ∀ t, Delta R0 R1 R2 S0 S1 S2 t.val - R2 - S0 ≤ m11 t ∧
      m11 t ≤ min R1 (min S1 (Delta R0 R1 R2 S0 S1 S2 t.val - R2)))
    (hm11_sum : ∑ t, m11 t = R1 * S1)
    (hm11_pass :
      (∀ t, m11 t ≤ min (min R1 (min S1 (Delta R0 R1 R2 S0 S1 S2 t.val - R2)))
        (Delta R0 R1 R2 S0 S1 S2 t.val - S0)) ∨
      (∀ t, min (min R1 (min S1 (Delta R0 R1 R2 S0 S1 S2 t.val - R2)))
        (Delta R0 R1 R2 S0 S1 S2 t.val - S0) ≤ m11 t)) :
    let N := S0 + S1 + S2
    let g : Fin N → ℕ := fun t => Delta R0 R1 R2 S0 S1 S2 t.val - R2
    let lo20 : Fin N → ℕ := fun t => R2 + m11 t - (S1 + S2)
    let hi20 : Fin N → ℕ := fun t => min R2 (S0 + m11 t - g t)
    let mid20 : Fin N → ℕ := fun t => min (hi20 t) (R2 + m11 t - S1)
    ∃ m20 : Fin N → ℕ,
      (∀ t, lo20 t ≤ m20 t ∧ m20 t ≤ hi20 t) ∧
      (∑ t, m20 t = R2 * S0) ∧
      ((∀ t, m20 t ≤ mid20 t) ∨ (∀ t, mid20 t ≤ m20 t)) := by
  let N := S0 + S1 + S2
  let D : Fin N → ℕ := fun t => Delta R0 R1 R2 S0 S1 S2 t.val
  let g : Fin N → ℕ := fun t => D t - R2
  have hD_anti : ∀ i j : Fin N, i ≤ j → D j ≤ D i :=
    fun i j hij => Delta_antitone R0 R1 R2 S0 S1 S2 hij
  have hg_anti : ∀ i j : Fin N, i ≤ j → g j ≤ g i :=
    fun i j hij => Nat.sub_le_sub_right (hD_anti i j hij) R2
  have hD_ge : ∀ t : Fin N, R2 ≤ D t :=
    fun t => Delta_ge_R2 R0 R1 R2 S0 S1 S2 hRS t.isLt
  have hD_sl : ∀ t : Fin N, D t ≤ R0 + R1 + R2 ∧ D t ≤ N ∧ D t ≤ R2 + S0 + S1 ∧ D t ≤ R1 + R2 + S0 :=
    fun t => Delta_le_slopes R0 R1 R2 S0 S1 S2 t.val
  have hsum_g : ∑ t : Fin N, g t = R0 * S0 + R1 * S0 + R1 * S1 :=
    sum_g_total R0 R1 R2 S0 S1 S2 hRS
  have hsum_g_pref : ∀ k ≤ N,
      (∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), g t) + k * R2 =
        Phi R0 R1 R2 S0 S1 S2 k :=
    fun k hk => sum_g_prefix R0 R1 R2 S0 S1 S2 hRS hk
  let lo11 : Fin N → ℕ := fun t => g t - S0
  let lo20 : Fin N → ℕ := fun t => R2 + m11 t - (S1 + S2)
  let hi20 : Fin N → ℕ := fun t => min R2 (S0 + m11 t - g t)
  let mid20 : Fin N → ℕ := fun t => min (hi20 t) (R2 + m11 t - S1)
  have h20_1 : ∀ t, lo20 t ≤ mid20 t := fun t => by
    have h1 := (hm11_b t).1; have h2 := (hm11_b t).2; have h3 := hD_ge t; have h4 := hD_sl t
    dsimp only [lo20, mid20, hi20, g, D, N] at *; omega
  have h20_2 : ∀ t, mid20 t ≤ hi20 t := fun t => min_le_left _ _
  have h20_lo : (∑ t, lo20 t) ≤ R2 * S0 := by
    by_cases hR2 : S1 + S2 ≤ R2
    · have hrew : (∑ t, lo20 t) + N * (S1 + S2) = N * R2 + ∑ t, m11 t := by
        have hc1 : N * (S1 + S2) = ∑ _t : Fin N, (S1 + S2) := by simp
        have hc2 : N * R2 = ∑ _t : Fin N, R2 := by simp
        rw [hc1, hc2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by dsimp only [lo20]; omega
      rw [hm11_sum] at hrew
      dsimp only [N] at hrew ⊢
      nlinarith only [hRS, hrew]
    · let K5 := S1 + S2 - R2
      let E := Finset.univ.filter (fun t : Fin N => K5 < m11 t)
      have hsumE : (∑ t, lo20 t) + E.card * K5 = ∑ t ∈ E, m11 t := by
        rw [← Finset.sum_add_sum_compl E lo20]
        have hzero : ∑ t ∈ Eᶜ, lo20 t = 0 := Finset.sum_eq_zero fun t ht => by
          have : ¬ K5 < m11 t := by simpa [E] using ht
          dsimp only [lo20, K5]; omega
        rw [hzero, add_zero]
        have hc : E.card * K5 = ∑ _t ∈ E, K5 := by rw [Finset.sum_const, smul_eq_mul]
        rw [hc, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t ht => by
          have := (Finset.mem_filter.mp ht).2; dsimp only [lo20, K5]; omega
      set a := E.card
      have haN : a ≤ N := by
        calc a ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ E
          _ = N := Fintype.card_fin N
      have hK5 : a * K5 + a * R2 = a * (S1 + S2) := by
        rw [← Nat.mul_add]; congr 1; dsimp only [K5]; omega
      by_cases haS0 : a ≤ S0
      · have hleS1 : ∑ t ∈ E, m11 t ≤ a * S1 := by
          calc ∑ t ∈ E, m11 t ≤ ∑ _t ∈ E, S1 := Finset.sum_le_sum fun t _ =>
                (hm11_b t).2.trans (by omega)
            _ = a * S1 := by rw [Finset.sum_const, smul_eq_mul]
        nlinarith only [hsumE, hK5, haS0, hleS1]
      · have hcompl : (∑ t ∈ Finset.univ.filter (fun t : Fin N => a ≤ t.val), lo11 t) ≤
            ∑ t ∈ Eᶜ, m11 t := by
          calc (∑ t ∈ Finset.univ.filter (fun t : Fin N => a ≤ t.val), lo11 t)
              ≤ ∑ t ∈ Eᶜ, lo11 t :=
                antitone_sum_compl_ge lo11 (fun i j hij => Nat.sub_le_sub_right (hg_anti i j hij) S0) E
            _ ≤ ∑ t ∈ Eᶜ, m11 t := Finset.sum_le_sum fun t _ => (hm11_b t).1
        have htail_ge : (∑ t ∈ Finset.univ.filter (fun t : Fin N => a ≤ t.val), g t) ≤
            (∑ t ∈ Finset.univ.filter (fun t : Fin N => a ≤ t.val), lo11 t) + (N - a) * S0 := by
          have hc : (N - a) * S0 =
              ∑ _t ∈ Finset.univ.filter (fun t : Fin N => a ≤ t.val), S0 := by
            rw [Finset.sum_const, smul_eq_mul]
            congr 1
            have h1 := card_filter_lt haN
            have h2 := sum_filter_lt_add_ge (fun _ : Fin N => 1) a
            simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h2
            omega
          rw [hc, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun t _ => by dsimp only [lo11]; omega
        have hNa_mul : (N - a) * S0 + a * S0 = N * S0 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel haN]
        have hsplit := sum_filter_lt_add_ge g a
        have hgp := hsum_g_pref a haN
        have hEm : (∑ t ∈ E, m11 t) + ∑ t ∈ Eᶜ, m11 t = R1 * S1 := by
          rw [Finset.sum_add_sum_compl, hm11_sum]
        have hc1 := Phi_le_1 R0 R1 R2 S0 S1 S2 a
        dsimp only [N] at haN hNa_mul
        nlinarith only [hsumE, hK5, hcompl, htail_ge, hNa_mul, hsplit, hsum_g, hgp, hEm, hc1, hRS, haS0]
  have h20_hi : R2 * S0 ≤ ∑ t, hi20 t := by
    rcases hm11_pass with hpass1 | hpass2
    · obtain ⟨k, hkN, hge, hle⟩ := antitone_prefix_split D hD_anti S0
      have hm11_tail : ∑ t ∈ Finset.univ.filter (fun t : Fin N => k ≤ t.val), m11 t = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have h1 := hpass1 t; have h2 := hle t (Finset.mem_filter.mp ht).2
          dsimp only [D] at h2; omega
      have hm11_pref : ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), m11 t = R1 * S1 := by
        have hs := sum_filter_lt_add_ge m11 k
        rw [hm11_tail, add_zero, hm11_sum] at hs; exact hs
      have hhi_pref :
          (∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), hi20 t) +
            (∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), g t) =
          k * S0 + ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), m11 t := by
        have hc : k * S0 = ∑ _t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), S0 := by
          rw [Finset.sum_const, smul_eq_mul, card_filter_lt hkN]
        rw [hc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t ht => by
          have h1 := (hm11_b t).1; have h2 := hpass1 t; have h3 := hD_ge t
          have h4 := hge t (Finset.mem_filter.mp ht).2
          dsimp only [hi20, g, D] at *; omega
      have hhi_tail :
          (N - k) * R2 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin N => k ≤ t.val), hi20 t := by
        have hc : (N - k) * R2 = ∑ _t ∈ Finset.univ.filter (fun t : Fin N => k ≤ t.val), R2 := by
          rw [Finset.sum_const, smul_eq_mul]
          congr 1
          have h1 := card_filter_lt hkN
          have h2 := sum_filter_lt_add_ge (fun _ : Fin N => 1) k
          simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h2
          omega
        rw [hc]
        exact Finset.sum_le_sum fun t ht => by
          have h1 := hD_ge t; have h2 := hle t (Finset.mem_filter.mp ht).2
          dsimp only [hi20, g, D] at *; omega
      have hsplit := sum_filter_lt_add_ge hi20 k
      have hgp := hsum_g_pref k hkN
      have hNk_mul : (N - k) * R2 + k * R2 = N * R2 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hkN]
      have hc5 := Phi_le_5 R0 R1 R2 S0 S1 S2 k
      dsimp only [N] at hNk_mul
      nlinarith only [hsplit, hhi_pref, hm11_pref, hhi_tail, hgp, hNk_mul, hc5]
    · let f20 : Fin N → ℕ := fun t => min (min R2 S0) (S0 + min R1 S1 - g t)
      have hle_f20 : ∀ t, f20 t ≤ hi20 t := fun t => by
        have h1 := hpass2 t; have h2 := hD_ge t; have h3 := (hm11_b t).1
        dsimp only [f20, hi20, g, D] at *; omega
      obtain ⟨k, hkN, hge, hle⟩ := antitone_prefix_split g hg_anti (S0 + min R1 S1 - min R2 S0)
      have hf20_lb :
          k * (S0 + min R1 S1) + (N - k) * min R2 S0 ≤
            (∑ t, f20 t) + ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), g t := by
        rw [← sum_filter_lt_add_ge f20 k]
        have hpref : k * (S0 + min R1 S1) ≤
            (∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), f20 t) +
              ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), g t := by
          have hc : k * (S0 + min R1 S1) =
              ∑ _t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), (S0 + min R1 S1) := by
            rw [Finset.sum_const, smul_eq_mul, card_filter_lt hkN]
          rw [hc, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun t ht => by
            have := hge t (Finset.mem_filter.mp ht).2; dsimp only [f20]; omega
        have htail : (N - k) * min R2 S0 ≤
            ∑ t ∈ Finset.univ.filter (fun t : Fin N => k ≤ t.val), f20 t := by
          have hc : (N - k) * min R2 S0 =
              ∑ _t ∈ Finset.univ.filter (fun t : Fin N => k ≤ t.val), min R2 S0 := by
            rw [Finset.sum_const, smul_eq_mul]
            congr 1
            have h1 := card_filter_lt hkN
            have h2 := sum_filter_lt_add_ge (fun _ : Fin N => 1) k
            simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h2
            omega
          rw [hc]
          exact Finset.sum_le_sum fun t ht => by
            have := hle t (Finset.mem_filter.mp ht).2; dsimp only [f20]; omega
        omega
      have hsum_le : ∑ t, f20 t ≤ ∑ t, hi20 t := Finset.sum_le_sum fun t _ => hle_f20 t
      have hgp := hsum_g_pref k hkN
      have hc3 := Phi_le_3 R0 R1 R2 S0 S1 S2 k
      have hc4 := Phi_le_4 R0 R1 R2 S0 S1 S2 k
      have hc5 := Phi_le_5 R0 R1 R2 S0 S1 S2 k
      have hc6 := Phi_le_6 R0 R1 R2 S0 S1 S2 k
      have hc8 := Phi_le_8 R0 R1 R2 S0 S1 S2 k
      have hc9 := Phi_le_9 R0 R1 R2 S0 S1 S2 k
      have hNk_mul : (N - k) * min R2 S0 + k * min R2 S0 = N * min R2 S0 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hkN]
      by_cases h1 : R1 ≤ S1 <;> by_cases h2 : R2 ≤ S0
      · simp only [min_eq_left h1, min_eq_left h2] at hf20_lb hNk_mul
        by_cases hkS : k ≤ S1 + S2
        · dsimp only [N] at hNk_mul; nlinarith only [hf20_lb, hNk_mul, hsum_le, hgp, hc9, hkS]
        · dsimp only [N] at hNk_mul; nlinarith only [hf20_lb, hNk_mul, hsum_le, hgp, hc5, hkS, h1]
      · simp only [min_eq_left h1, min_eq_right (le_of_not_ge h2)] at hf20_lb hNk_mul
        dsimp only [N] at hNk_mul; nlinarith only [hf20_lb, hNk_mul, hsum_le, hgp, hc3, hRS]
      · simp only [min_eq_right (le_of_not_ge h1), min_eq_left h2] at hf20_lb hNk_mul
        dsimp only [N] at hNk_mul; nlinarith only [hf20_lb, hNk_mul, hsum_le, hgp, hc6]
      · simp only [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)] at hf20_lb hNk_mul
        by_cases hkR : k ≤ R1
        · dsimp only [N] at hNk_mul; nlinarith only [hf20_lb, hNk_mul, hsum_le, hgp, hc8, hkR, hRS]
        · dsimp only [N] at hNk_mul; nlinarith only [hf20_lb, hNk_mul, hsum_le, hgp, hc4, hkR, hRS]
  exact exists_twopass lo20 mid20 hi20 (R2 * S0) h20_1 h20_2 h20_lo h20_hi

-- Step 4: m22 via single IVT
private theorem step4_m22 (hRS : R0 + R1 + R2 ≤ S0 + S1 + S2)
    (m11 : Fin (S0 + S1 + S2) → ℕ)
    (hm11_b : ∀ t, Delta R0 R1 R2 S0 S1 S2 t.val - R2 - S0 ≤ m11 t ∧
      m11 t ≤ min R1 (min S1 (Delta R0 R1 R2 S0 S1 S2 t.val - R2)))
    (hm11_sum : ∑ t, m11 t = R1 * S1)
    (m20 : Fin (S0 + S1 + S2) → ℕ)
    (hm20_b : ∀ t, R2 + m11 t - (S1 + S2) ≤ m20 t ∧
      m20 t ≤ min R2 (S0 + m11 t - (Delta R0 R1 R2 S0 S1 S2 t.val - R2)))
    (hm20_sum : ∑ t, m20 t = R2 * S0)
    (hm20_pass :
      (∀ t, m20 t ≤ min (min R2 (S0 + m11 t - (Delta R0 R1 R2 S0 S1 S2 t.val - R2)))
        (R2 + m11 t - S1)) ∨
      (∀ t, min (min R2 (S0 + m11 t - (Delta R0 R1 R2 S0 S1 S2 t.val - R2)))
        (R2 + m11 t - S1) ≤ m20 t)) :
    let N := S0 + S1 + S2
    ∃ m22 : Fin N → ℕ,
      (∀ t, R2 - m20 t + m11 t - S1 ≤ m22 t ∧ m22 t ≤ min S2 (R2 - m20 t)) ∧
      (∑ t, m22 t = R2 * S2) := by
  let N := S0 + S1 + S2
  let D : Fin N → ℕ := fun t => Delta R0 R1 R2 S0 S1 S2 t.val
  let g : Fin N → ℕ := fun t => D t - R2
  have hD_anti : ∀ i j : Fin N, i ≤ j → D j ≤ D i :=
    fun i j hij => Delta_antitone R0 R1 R2 S0 S1 S2 hij
  have hg_anti : ∀ i j : Fin N, i ≤ j → g j ≤ g i :=
    fun i j hij => Nat.sub_le_sub_right (hD_anti i j hij) R2
  have hD_ge : ∀ t : Fin N, R2 ≤ D t :=
    fun t => Delta_ge_R2 R0 R1 R2 S0 S1 S2 hRS t.isLt
  have hsum_g_pref : ∀ k ≤ N,
      (∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), g t) + k * R2 =
        Phi R0 R1 R2 S0 S1 S2 k :=
    fun k hk => sum_g_prefix R0 R1 R2 S0 S1 S2 hRS hk
  let lo11 : Fin N → ℕ := fun t => g t - S0
  let lo22 : Fin N → ℕ := fun t => R2 - m20 t + m11 t - S1
  let hi22 : Fin N → ℕ := fun t => min S2 (R2 - m20 t)
  have h22_lh : ∀ t, lo22 t ≤ hi22 t := fun t => by
    have h1 := (hm20_b t).1; have h2 := (hm20_b t).2; have h3 := (hm11_b t).2
    dsimp only [lo22, hi22] at *; omega
  have h22_lo : (∑ t, lo22 t) ≤ R2 * S2 := by
    rcases hm20_pass with hpass1 | hpass2
    · have hrew : (∑ t, lo22 t) + ∑ t, m20 t = ∑ t, (R2 + m11 t - S1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by
          have h1 := hpass1 t; have h2 := (hm20_b t).2
          dsimp only [lo22] at *; omega
      rw [hm20_sum] at hrew
      by_cases hR2S1 : S1 ≤ R2
      · have htot : (∑ t, (R2 + m11 t - S1)) + N * S1 = N * R2 + ∑ t, m11 t := by
          have hc1 : N * S1 = ∑ _t : Fin N, S1 := by simp
          have hc2 : N * R2 = ∑ _t : Fin N, R2 := by simp
          rw [hc1, hc2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => by omega
        rw [hm11_sum] at htot
        dsimp only [N] at htot
        nlinarith only [hRS, htot, hrew]
      · let K7 := S1 - R2
        let E := Finset.univ.filter (fun t : Fin N => K7 < m11 t)
        have hsumE : (∑ t, (R2 + m11 t - S1)) + E.card * K7 = ∑ t ∈ E, m11 t := by
          rw [← Finset.sum_add_sum_compl E (fun t => R2 + m11 t - S1)]
          have hzero : ∑ t ∈ Eᶜ, (R2 + m11 t - S1) = 0 := Finset.sum_eq_zero fun t ht => by
            have : ¬ K7 < m11 t := by simpa [E] using ht
            dsimp only [K7] at this; omega
          rw [hzero, add_zero]
          have hc : E.card * K7 = ∑ _t ∈ E, K7 := by rw [Finset.sum_const, smul_eq_mul]
          rw [hc, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t ht => by
            have := (Finset.mem_filter.mp ht).2; dsimp only [K7]; omega
        set a := E.card
        have haN : a ≤ N := by
          calc a ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ E
            _ = N := Fintype.card_fin N
        have hK7 : a * K7 + a * R2 = a * S1 := by
          rw [← Nat.mul_add]; congr 1; dsimp only [K7]; omega
        by_cases haS : a ≤ S0 + S2
        · have hleS1 : ∑ t ∈ E, m11 t ≤ a * S1 := by
            calc ∑ t ∈ E, m11 t ≤ ∑ _t ∈ E, S1 := Finset.sum_le_sum fun t _ =>
                  (hm11_b t).2.trans (by omega)
              _ = a * S1 := by rw [Finset.sum_const, smul_eq_mul]
          nlinarith only [hsumE, hK7, haS, hleS1, hrew]
        · set c := max a (max (R0 + R1 + R2) (S0 + S1))
          have hca : a ≤ c := le_max_left _ _
          have hcN : c ≤ N := max_le haN (max_le hRS (by dsimp only [N]; omega))
          have hcompl : (∑ t ∈ Finset.univ.filter (fun t : Fin N => a ≤ t.val), lo11 t) ≤
              ∑ t ∈ Eᶜ, m11 t := by
            calc (∑ t ∈ Finset.univ.filter (fun t : Fin N => a ≤ t.val), lo11 t)
                ≤ ∑ t ∈ Eᶜ, lo11 t :=
                  antitone_sum_compl_ge lo11
                    (fun i j hij => Nat.sub_le_sub_right (hg_anti i j hij) S0) E
              _ ≤ ∑ t ∈ Eᶜ, m11 t := Finset.sum_le_sum fun t _ => (hm11_b t).1
          let I := Finset.univ.filter (fun t : Fin N => a ≤ t.val ∧ t.val < c)
          have hI_sub : I ⊆ Finset.univ.filter (fun t : Fin N => a ≤ t.val) :=
            fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
          have hI_le : ∑ t ∈ I, lo11 t ≤
              ∑ t ∈ Finset.univ.filter (fun t : Fin N => a ≤ t.val), lo11 t :=
            Finset.sum_le_sum_of_subset hI_sub
          have hI_part :
              (∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < a), g t) +
                (∑ t ∈ I, g t) =
              ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < c), g t := by
            have hdisj : Disjoint (Finset.univ.filter (fun t : Fin N => t.val < a)) I := by
              rw [Finset.disjoint_left]; intro t h1 h2
              simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
            rw [← Finset.sum_union hdisj]
            congr 1; ext t
            simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have hI_card : I.card = c - a := by
            have hdisj : Disjoint (Finset.univ.filter (fun t : Fin N => t.val < a)) I := by
              rw [Finset.disjoint_left]; intro t h1 h2
              simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
            have hun : (Finset.univ.filter (fun t : Fin N => t.val < a)) ∪ I =
                Finset.univ.filter (fun t : Fin N => t.val < c) := by
              ext t; simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have := Finset.card_union_of_disjoint hdisj
            rw [hun, card_filter_lt haN, card_filter_lt hcN] at this
            omega
          have hI_g : ∑ t ∈ I, g t ≤ (∑ t ∈ I, lo11 t) + (c - a) * S0 := by
            have hcS0 : (c - a) * S0 = ∑ _t ∈ I, S0 := by
              rw [Finset.sum_const, smul_eq_mul, hI_card]
            rw [hcS0, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun t _ => by dsimp only [lo11]; omega
          have hca_mul : (c - a) * S0 + a * S0 = c * S0 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hca]
          have hEm : (∑ t ∈ E, m11 t) + ∑ t ∈ Eᶜ, m11 t = R1 * S1 := by
            rw [Finset.sum_add_sum_compl, hm11_sum]
          have hgpa := hsum_g_pref a haN
          have hgpc := hsum_g_pref c hcN
          have hkey := key_cut_lemma7 R0 R1 R2 S0 S1 S2 hRS (by omega) (by omega) haN
          change Phi R0 R1 R2 S0 S1 S2 a + R1 * S1 + c * (R2 + S0) ≤
            Phi R0 R1 R2 S0 S1 S2 c + a * (S0 + S1) + R2 * (S0 + S2) at hkey
          nlinarith only [hsumE, hK7, hrew, hcompl, hI_le, hI_part, hI_g, hca_mul, hEm, hgpa, hgpc, hkey]
    · have hpw_aux : ∀ d m11v m20v : ℕ, R2 ≤ d → m11v ≤ S1 →
          min (min R2 (S0 + m11v - (d - R2))) (R2 + m11v - S1) ≤ m20v →
          m20v ≤ R2 →
          R2 - m20v + m11v - S1 ≤ d - (S0 + S1) := by
        intro d m11v m20v _ _ _ _; omega
      have hpw : ∀ t, lo22 t ≤ D t - (S0 + S1) := fun t =>
        hpw_aux (D t) (m11 t) (m20 t) (hD_ge t)
          ((hm11_b t).2.trans (by omega))
          (hpass2 t) ((hm20_b t).2.trans (min_le_left _ _))
      have hsum_le : (∑ t, lo22 t) ≤ ∑ t, (D t - (S0 + S1)) := Finset.sum_le_sum fun t _ => hpw t
      obtain ⟨k, hkN, hsum⟩ := antitone_sum_sub_eq D hD_anti (S0 + S1)
      have hDp := sum_Delta_prefix R0 R1 R2 S0 S1 S2 hkN
      have hc6 := Phi_le_6 R0 R1 R2 S0 S1 S2 k
      dsimp only [D] at hsum_le hsum
      omega
  have h22_hi : R2 * S2 ≤ ∑ t, hi22 t := by
    let d2 : Fin N → ℕ := fun t => R2 - m20 t
    have hd2_sum : ∑ t, d2 t = R2 * S1 + R2 * S2 := by
      have hadd : (∑ t, d2 t) + ∑ t, m20 t = N * R2 := by
        have hc : N * R2 = ∑ _t : Fin N, R2 := by simp
        rw [hc, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => Nat.sub_add_cancel ((hm20_b t).2.trans (min_le_left _ _))
      rw [hm20_sum] at hadd
      dsimp only [N] at hadd; nlinarith only [hadd]
    have hd2_le : ∀ t, d2 t ≤ S1 + S2 := fun t => by
      have h1 := (hm20_b t).1; have h2 := (hm20_b t).2
      dsimp only [d2] at *; omega
    let E := Finset.univ.filter (fun t : Fin N => S2 ≤ d2 t)
    by_cases hE : R2 ≤ E.card
    · calc R2 * S2 ≤ E.card * S2 := by nlinarith
        _ = ∑ _t ∈ E, S2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ t ∈ E, hi22 t := Finset.sum_le_sum fun t ht => by
            have := (Finset.mem_filter.mp ht).2; dsimp only [hi22, d2] at *; omega
        _ ≤ ∑ t, hi22 t := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    · have hdiff : (∑ t, hi22 t) + ∑ t ∈ E, (d2 t - S2) = ∑ t, d2 t := by
        rw [← Finset.sum_add_sum_compl E hi22, add_assoc, add_comm (∑ t ∈ Eᶜ, hi22 t), ← add_assoc,
          ← Finset.sum_add_distrib, ← Finset.sum_add_sum_compl E d2]
        congr 1
        · exact Finset.sum_congr rfl fun t ht => by
            have := (Finset.mem_filter.mp ht).2; dsimp only [hi22, d2] at *; omega
        · exact Finset.sum_congr rfl fun t ht => by
            have : ¬ S2 ≤ d2 t := by simpa [E] using ht
            dsimp only [hi22, d2] at *; omega
      have hsub : ∑ t ∈ E, (d2 t - S2) ≤ E.card * S1 := by
        calc ∑ t ∈ E, (d2 t - S2) ≤ ∑ _t ∈ E, S1 :=
              Finset.sum_le_sum fun t _ => by have := hd2_le t; omega
          _ = E.card * S1 := by rw [Finset.sum_const, smul_eq_mul]
      nlinarith only [hE, hd2_sum, hdiff, hsub]
  exact exists_between_of_sum_le lo22 hi22 (R2 * S2) h22_lh h22_lo h22_hi

private theorem exists_schedule_le (hRS : R0 + R1 + R2 ≤ S0 + S1 + S2) :
    ∃ (N : ℕ) (m00 m10 m11 m20 m21 m22 : Fin N → ℕ),
      (∑ t, m00 t = R0 * S0) ∧
      (∑ t, m10 t = R1 * S0) ∧
      (∑ t, m11 t = R1 * S1) ∧
      (∑ t, m20 t = R2 * S0) ∧
      (∑ t, m21 t = R2 * S1) ∧
      (∑ t, m22 t = R2 * S2) ∧
      (∀ t, m00 t ≤ R0) ∧
      (∀ t, m10 t + m11 t ≤ R1) ∧
      (∀ t, m20 t + m21 t + m22 t ≤ R2) ∧
      (∀ t, m00 t + m10 t + m20 t ≤ S0) ∧
      (∀ t, m11 t + m21 t ≤ S1) ∧
      (∀ t, m22 t ≤ S2) ∧
      ∀ k : ℕ,
        Phi R0 R1 R2 S0 S1 S2 k ≤
          ∑ t : Fin N, if t.val < k then
            m00 t + m10 t + m11 t + m20 t + m21 t + m22 t else 0 := by
  let N := S0 + S1 + S2
  let D : Fin N → ℕ := fun t => Delta R0 R1 R2 S0 S1 S2 t.val
  let g : Fin N → ℕ := fun t => D t - R2
  have hD_ge : ∀ t : Fin N, R2 ≤ D t :=
    fun t => Delta_ge_R2 R0 R1 R2 S0 S1 S2 hRS t.isLt
  have hPhiN : Phi R0 R1 R2 S0 S1 S2 N = totalW R0 R1 R2 S0 S1 S2 :=
    Phi_eq_total_of_ge R0 R1 R2 S0 S1 S2 hRS le_rfl
  have hsum_g : ∑ t : Fin N, g t = R0 * S0 + R1 * S0 + R1 * S1 :=
    sum_g_total R0 R1 R2 S0 S1 S2 hRS
  obtain ⟨m11, hm11_b, hm11_sum, hm11_pass⟩ := step1_m11 R0 R1 R2 S0 S1 S2 hRS
  obtain ⟨m00, hm00_b, hm00_sum⟩ := step2_m00 R0 R1 R2 S0 S1 S2 hRS m11 hm11_b hm11_sum
  obtain ⟨m20, hm20_b, hm20_sum, hm20_pass⟩ :=
    step3_m20 R0 R1 R2 S0 S1 S2 hRS m11 hm11_b hm11_sum hm11_pass
  obtain ⟨m22, hm22_b, hm22_sum⟩ :=
    step4_m22 R0 R1 R2 S0 S1 S2 hRS m11 hm11_b hm11_sum m20 hm20_b hm20_sum hm20_pass
  let m10 : Fin N → ℕ := fun t => g t - m11 t - m00 t
  let m21 : Fin N → ℕ := fun t => R2 - m20 t - m22 t
  refine ⟨N, m00, m10, m11, m20, m21, m22, hm00_sum, ?_, hm11_sum, hm20_sum, ?_, hm22_sum,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hadd : (∑ t, m10 t) + ∑ t, m11 t + ∑ t, m00 t = ∑ t, g t := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by
        have h1 := (hm11_b t).2; have h2 := (hm00_b t).2
        dsimp only [m10, g, D] at *; omega
    omega
  · have hadd : (∑ t, m21 t) + ∑ t, m20 t + ∑ t, m22 t = N * R2 := by
      have hc : N * R2 = ∑ _t : Fin N, R2 := by simp
      rw [hc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by
        have h1 := (hm20_b t).2; have h2 := (hm22_b t).2
        dsimp only [m21] at *; omega
    dsimp only [N] at hadd; nlinarith only [hadd, hm20_sum, hm22_sum]
  · intro t; exact (hm00_b t).2.trans (min_le_left _ _)
  · intro t
    have h1 := (hm00_b t).1; have h2 := (hm00_b t).2; have h3 := (hm11_b t).2
    dsimp only [m10, g, D] at *; omega
  · intro t
    have h1 := (hm20_b t).2; have h2 := (hm22_b t).2
    dsimp only [m21] at *; omega
  · intro t
    have h1 := (hm00_b t).2; have h1' := (hm11_b t).1; have h2 := (hm11_b t).2; have h3 := (hm20_b t).2
    dsimp only [m10, g, D] at *; omega
  · intro t
    have h1 := (hm20_b t).2; have h2 := (hm22_b t).1; have h3 := (hm22_b t).2
    dsimp only [m21] at *; omega
  · intro t; exact (hm22_b t).2.trans (min_le_left _ _)
  · intro k
    have hstep : ∀ t : Fin N, m00 t + m10 t + m11 t + m20 t + m21 t + m22 t = D t := fun t => by
      have h1 := (hm11_b t).2; have h2 := (hm00_b t).2; have h3 := (hm20_b t).2
      have h4 := (hm22_b t).2; have h5 := hD_ge t
      dsimp only [m10, m21, g, D] at *; omega
    simp_rw [hstep, ← Finset.sum_filter]
    by_cases hkN : k ≤ N
    · rw [sum_Delta_prefix R0 R1 R2 S0 S1 S2 hkN]
    · have hfilt : Finset.univ.filter (fun t : Fin N => t.val < k) =
          Finset.univ.filter (fun t : Fin N => t.val < N) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt, sum_Delta_prefix R0 R1 R2 S0 S1 S2 le_rfl, hPhiN]
      exact Phi_le_0 R0 R1 R2 S0 S1 S2 k

end Envelope

private theorem packing_le_Phi (R S : Fin 3 → ℕ) (P : Fin 3 → Fin 3 → ℕ) (k : ℕ)
    (hP : ∀ i j : Fin 3, P i j ≤ if j ≤ i then R i * S j else 0)
    (hR : ∀ i : Fin 3, ∑ j : Fin 3, P i j ≤ R i * k)
    (hS : ∀ j : Fin 3, ∑ i : Fin 3, P i j ≤ S j * k) :
    ∑ i : Fin 3, ∑ j : Fin 3, P i j ≤ Phi (R 0) (R 1) (R 2) (S 0) (S 1) (S 2) k := by
  have hp00 := hP 0 0; have hp01 := hP 0 1; have hp02 := hP 0 2
  have hp10 := hP 1 0; have hp11 := hP 1 1; have hp12 := hP 1 2
  have hp20 := hP 2 0; have hp21 := hP 2 1; have hp22 := hP 2 2
  have hr0 := hR 0; have hr1 := hR 1; have hr2 := hR 2
  have hs0 := hS 0; have hs1 := hS 1; have hs2 := hS 2
  simp only [Fin.sum_univ_three] at hr0 hr1 hr2 hs0 hs1 hs2 ⊢
  simp only [show (0 : Fin 3) ≤ 0 by decide,
    show ¬ (1 : Fin 3) ≤ 0 by decide, show ¬ (2 : Fin 3) ≤ 0 by decide,
    show (0 : Fin 3) ≤ 1 by decide, show (1 : Fin 3) ≤ 1 by decide,
    show ¬ (2 : Fin 3) ≤ 1 by decide, show (0 : Fin 3) ≤ 2 by decide,
    show (1 : Fin 3) ≤ 2 by decide, show (2 : Fin 3) ≤ 2 by decide,
    ↓reduceIte] at hp00 hp01 hp02 hp10 hp11 hp12 hp20 hp21 hp22
  refine le_Phi (R 0) (R 1) (R 2) (S 0) (S 1) (S 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, totalW, mul_add]
  all_goals try simp only [Nat.mul_comm k]
  all_goals omega

-- ============================================================================
-- Section 4: Assemble Fin 3 schedule (both orientations) & transport to L
-- ============================================================================

private theorem schedule_fin3_le (R S : Fin 3 → ℕ)
    (hRS : R 0 + R 1 + R 2 ≤ S 0 + S 1 + S 2) :
    ∃ (N : ℕ) (M : Fin 3 → Fin N → Fin 3 → ℕ),
      (∀ i j, ∑ t, M i t j = if j ≤ i then R i * S j else 0) ∧
      (∀ i t, ∑ j, M i t j ≤ R i) ∧
      (∀ j t, ∑ i, M i t j ≤ S j) ∧
      ∀ (k : ℕ) (P : Fin 3 → Fin 3 → ℕ),
        (∀ i j, P i j ≤ if j ≤ i then R i * S j else 0) →
        (∀ i, ∑ j, P i j ≤ R i * k) →
        (∀ j, ∑ i, P i j ≤ S j * k) →
        ∑ i, ∑ j, P i j ≤ ∑ t : Fin N, if t.val < k then ∑ i, ∑ j, M i t j else 0 := by
  obtain ⟨N, m00, m10, m11, m20, m21, m22,
    hs00, hs10, hs11, hs20, hs21, hs22,
    hr0, hr1, hr2, hc0, hc1, hc2, hpref⟩ :=
    exists_schedule_le (R 0) (R 1) (R 2) (S 0) (S 1) (S 2) hRS
  let M : Fin 3 → Fin N → Fin 3 → ℕ := fun i t j =>
    match i.val, j.val with
    | 0, 0 => m00 t
    | 1, 0 => m10 t
    | 1, 1 => m11 t
    | 2, 0 => m20 t
    | 2, 1 => m21 t
    | 2, 2 => m22 t
    | _, _ => 0
  refine ⟨N, M, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [M, hs00, hs10, hs11, hs20, hs21, hs22]
  · intro i t
    fin_cases i <;> simp [M, Fin.sum_univ_three, hr0 t, hr1 t, hr2 t]
  · intro j t
    fin_cases j <;> simp [M, Fin.sum_univ_three, hc0 t, hc1 t, hc2 t]
  · intro k P hP hR hS
    have hpack : ∑ i : Fin 3, ∑ j : Fin 3, P i j ≤ Phi (R 0) (R 1) (R 2) (S 0) (S 1) (S 2) k :=
      packing_le_Phi R S P k hP hR hS
    refine hpack.trans ((hpref k).trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · simp only [Fin.sum_univ_three, M, Fin.val_zero, Fin.val_one, Fin.val_two]; omega
    · rfl

private theorem schedule_fin3 (R S : Fin 3 → ℕ) :
    ∃ (N : ℕ) (M : Fin 3 → Fin N → Fin 3 → ℕ),
      (∀ i j, ∑ t, M i t j = if j ≤ i then R i * S j else 0) ∧
      (∀ i t, ∑ j, M i t j ≤ R i) ∧
      (∀ j t, ∑ i, M i t j ≤ S j) ∧
      ∀ (k : ℕ) (P : Fin 3 → Fin 3 → ℕ),
        (∀ i j, P i j ≤ if j ≤ i then R i * S j else 0) →
        (∀ i, ∑ j, P i j ≤ R i * k) →
        (∀ j, ∑ i, P i j ≤ S j * k) →
        ∑ i, ∑ j, P i j ≤ ∑ t : Fin N, if t.val < k then ∑ i, ∑ j, M i t j else 0 := by
  by_cases h : R 0 + R 1 + R 2 ≤ S 0 + S 1 + S 2
  · exact schedule_fin3_le R S h
  · let rev : Fin 3 ≃ Fin 3 := Fin.revPerm
    have hrev_le : ∀ i j : Fin 3, j ≤ i ↔ rev i ≤ rev j := fun i j => by
      fin_cases i <;> fin_cases j <;> decide
    let R' : Fin 3 → ℕ := fun i => S (rev i)
    let S' : Fin 3 → ℕ := fun j => R (rev j)
    have hRS' : R' 0 + R' 1 + R' 2 ≤ S' 0 + S' 1 + S' 2 := by
      dsimp only [R', S', rev]
      have h0 : Fin.revPerm (0 : Fin 3) = 2 := by decide
      have h1 : Fin.revPerm (1 : Fin 3) = 1 := by decide
      have h2 : Fin.revPerm (2 : Fin 3) = 0 := by decide
      rw [h0, h1, h2]; omega
    obtain ⟨N, M', htot', hR', hS', hopt'⟩ := schedule_fin3_le R' S' hRS'
    let M : Fin 3 → Fin N → Fin 3 → ℕ := fun i t j => M' (rev j) t (rev i)
    refine ⟨N, M, ?_, ?_, ?_, ?_⟩
    · intro i j
      dsimp only [M]
      rw [htot' (rev j) (rev i)]
      have hle : rev i ≤ rev j ↔ j ≤ i := (hrev_le i j).symm
      by_cases hji : j ≤ i
      · rw [if_pos (hle.mpr hji), if_pos hji]; simp [R', S', rev, mul_comm]
      · rw [if_neg (mt hle.mp hji), if_neg hji]
    · intro i t
      dsimp only [M]
      calc (∑ j : Fin 3, M' (rev j) t (rev i))
          = ∑ j : Fin 3, M' j t (rev i) := Equiv.sum_comp rev (fun j => M' j t (rev i))
        _ ≤ S' (rev i) := hS' (rev i) t
        _ = R i := by simp [S', rev]
    · intro j t
      dsimp only [M]
      calc (∑ i : Fin 3, M' (rev j) t (rev i))
          = ∑ i : Fin 3, M' (rev j) t i := Equiv.sum_comp rev (fun i => M' (rev j) t i)
        _ ≤ R' (rev j) := hR' (rev j) t
        _ = S j := by simp [R', rev]
    · intro k P hP hR hS
      let P' : Fin 3 → Fin 3 → ℕ := fun i j => P (rev j) (rev i)
      have hP' : ∀ i j, P' i j ≤ if j ≤ i then R' i * S' j else 0 := by
        intro i j
        have h1 := hP (rev j) (rev i)
        have h2 : rev i ≤ rev j ↔ j ≤ i := (hrev_le (rev j) (rev i)).trans (by simp [rev])
        dsimp only [P', R', S']
        simp only [h2] at h1
        simpa [mul_comm] using h1
      have hR'' : ∀ i, ∑ j, P' i j ≤ R' i * k := by
        intro i; dsimp only [P', R']
        rw [Equiv.sum_comp rev (fun j => P j (rev i))]
        exact hS (rev i)
      have hS'' : ∀ j, ∑ i, P' i j ≤ S' j * k := by
        intro j; dsimp only [P', S']
        rw [Equiv.sum_comp rev (fun i => P (rev j) i)]
        exact hR (rev j)
      have hopt := hopt' k P' hP' hR'' hS''
      have hPsum : ∑ i : Fin 3, ∑ j : Fin 3, P i j = ∑ i : Fin 3, ∑ j : Fin 3, P' i j := by
        calc ∑ i : Fin 3, ∑ j : Fin 3, P i j
            = ∑ j : Fin 3, ∑ i : Fin 3, P i j := Finset.sum_comm
          _ = ∑ j : Fin 3, ∑ i : Fin 3, P (rev i) j :=
              Finset.sum_congr rfl fun j _ => (Equiv.sum_comp rev (fun i => P i j)).symm
          _ = ∑ j : Fin 3, ∑ i : Fin 3, P (rev i) (rev j) :=
              (Equiv.sum_comp rev (fun j => ∑ i : Fin 3, P (rev i) j)).symm
      rw [hPsum]
      refine hopt.trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs
      · dsimp only [M]
        calc ∑ i : Fin 3, ∑ j : Fin 3, M' i t j
            = ∑ j : Fin 3, ∑ i : Fin 3, M' i t j := Finset.sum_comm
          _ = ∑ j : Fin 3, ∑ i : Fin 3, M' (rev i) t j :=
              Finset.sum_congr rfl fun j _ => (Equiv.sum_comp rev (fun i => M' i t j)).symm
          _ = ∑ j : Fin 3, ∑ i : Fin 3, M' (rev i) t (rev j) :=
              (Equiv.sum_comp rev (fun j => ∑ i : Fin 3, M' (rev i) t j)).symm
      · rfl

theorem h1_proof :
    OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro L _ _ hcard R S _ _ _ _
  let e : L ≃o Fin 3 := (Fintype.orderIsoFinOfCardEq L hcard).symm
  obtain ⟨N, M', htot', hR', hS', hopt'⟩ := schedule_fin3 (R ∘ e.symm) (S ∘ e.symm)
  let M : L → Fin N → L → ℕ := fun i t j => M' (e i) t (e j)
  refine ⟨N, M, ?_, ?_, ?_, ?_⟩
  · intro i j
    dsimp only [M]
    rw [htot' (e i) (e j)]
    simp [e.le_iff_le]
  · intro i t
    dsimp only [M]
    calc (∑ j : L, M' (e i) t (e j))
        = ∑ j : Fin 3, M' (e i) t j := Equiv.sum_comp e.toEquiv (fun j => M' (e i) t j)
      _ ≤ (R ∘ e.symm) (e i) := hR' (e i) t
      _ = R i := by simp
  · intro j t
    dsimp only [M]
    calc (∑ i : L, M' (e i) t (e j))
        = ∑ i : Fin 3, M' i t (e j) := Equiv.sum_comp e.toEquiv (fun i => M' i t (e j))
      _ ≤ (S ∘ e.symm) (e j) := hS' (e j) t
      _ = S j := by simp
  · intro k P hP hR hS
    let P' : Fin 3 → Fin 3 → ℕ := fun i j => P (e.symm i) (e.symm j)
    have hP' : ∀ i j, P' i j ≤ if j ≤ i then (R ∘ e.symm) i * (S ∘ e.symm) j else 0 := by
      intro i j; dsimp only [P', Function.comp_apply]
      have := hP (e.symm i) (e.symm j)
      simpa [e.symm.le_iff_le] using this
    have hR'' : ∀ i, ∑ j, P' i j ≤ (R ∘ e.symm) i * k := by
      intro i; dsimp only [P', Function.comp_apply]
      calc (∑ j : Fin 3, P (e.symm i) (e.symm j))
          = ∑ j : L, P (e.symm i) j := Equiv.sum_comp e.symm.toEquiv (fun j => P (e.symm i) j)
        _ ≤ R (e.symm i) * k := hR (e.symm i)
    have hS'' : ∀ j, ∑ i, P' i j ≤ (S ∘ e.symm) j * k := by
      intro j; dsimp only [P', Function.comp_apply]
      calc (∑ i : Fin 3, P (e.symm i) (e.symm j))
          = ∑ i : L, P i (e.symm j) := Equiv.sum_comp e.symm.toEquiv (fun i => P i (e.symm j))
        _ ≤ S (e.symm j) * k := hS (e.symm j)
    have hopt := hopt' k P' hP' hR'' hS''
    have hPsum : ∑ i : L, ∑ j : L, P i j = ∑ i : Fin 3, ∑ j : Fin 3, P' i j := by
      rw [← Equiv.sum_comp e.symm.toEquiv (fun i => ∑ j : L, P i j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Equiv.sum_comp e.symm.toEquiv (fun j => P (e.symm i) j)).symm
    rw [hPsum]
    refine hopt.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · dsimp only [M]
      rw [← Equiv.sum_comp e.toEquiv (fun i => ∑ j : Fin 3, M' i t j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Equiv.sum_comp e.toEquiv (fun j => M' (e i) t j)).symm
    · rfl

end LatinTableau3Schedule

theorem OMA.solution :
    OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1_H2_R1.H1 :=
  LatinTableau3Schedule.h1_proof
