import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R3
import Mathlib

-- Credit: @bigdegenenergy

open scoped Classical

namespace OMA.P_Green91_green_91_variants_all_friendly_R1_H1_R3_H2

private def seg (m len : ℕ) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun u : Fin (2 * m) => u.1 < len

private lemma card_seg {m len : ℕ} (hlen : len ≤ 2 * m) :
    (seg m len).card = len := by
  let emb : Fin len ↪ Fin (2 * m) :=
    ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hlen⟩,
     fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hmap : (Finset.univ : Finset (Fin len)).map emb = seg m len := by
    ext u
    simp only [seg, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      exact i.2
    · intro hu
      exact ⟨⟨u.1, hu⟩, Fin.ext rfl⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private def memBit {n : ℕ} (S : Finset (Fin n)) (x : Fin n) : Bool :=
  decide (x ∈ S)

private lemma memBit_spec {n : ℕ} (S : Finset (Fin n)) (b : Bool) (x : Fin n) :
    x ∈ (if b then S else Sᶜ) ↔ memBit S x = b := by
  cases b <;> simp [memBit]

private lemma exists_perm_finset_eq {n : ℕ} (A B : Finset (Fin n))
    (hcard : A.card = B.card) :
    ∃ e : Equiv.Perm (Fin n), ∀ v : Fin n, v ∈ A ↔ e v ∈ B := by
  have hcounts (b : Bool) :
      (if b then A else Aᶜ).card = (if b then B else Bᶜ).card := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_compl, Fintype.card_fin, hcard]
    · simp only [↓reduceIte, hcard]
  let f (b : Bool) : {v : Fin n // memBit A v = b} ≃ {v : Fin n // memBit B v = b} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_of_subtype _ (memBit_spec A b),
        Fintype.card_of_subtype _ (memBit_spec B b)]
      exact hcounts b)
  let e : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv f
  have heq (v : Fin n) : memBit B (e v) = memBit A v := Equiv.ofFiberEquiv_map f v
  refine ⟨e, fun v => ?_⟩
  have h := heq v
  simpa [memBit] using h.symm

private def graphPerm {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Equiv.Perm (SimpleGraph (Fin n)) where
  toFun K := K.comap e.symm
  invFun K := K.comap e
  left_inv K := by ext x y; simp
  right_inv K := by ext x y; simp

private lemma degree_graphPerm {n : ℕ} (e : Equiv.Perm (Fin n))
    (K : SimpleGraph (Fin n)) (v : Fin n) :
    (graphPerm e K).degree (e v) = K.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  apply Finset.card_bijective e e.bijective
  intro w
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  simp [graphPerm]

private lemma friendliness_compl {n : ℕ} (K : SimpleGraph (Fin n))
    (s : Finset (Fin n)) (v : Fin n) :
    Green91.friendliness K sᶜ v = Green91.friendliness K s v := by
  have hsame (w : Fin n) : ((w ∈ sᶜ ↔ v ∈ sᶜ) ↔ (w ∈ s ↔ v ∈ s)) := by
    simp only [Finset.mem_compl]
    tauto
  simp only [Green91.friendliness, hsame]

private lemma friendliness_graphPerm {n : ℕ} (e : Equiv.Perm (Fin n))
    (K : SimpleGraph (Fin n)) (A B : Finset (Fin n))
    (hAB : ∀ v : Fin n, v ∈ A ↔ e v ∈ B) (v : Fin n) :
    Green91.friendliness K A v = Green91.friendliness (graphPerm e K) B (e v) := by
  unfold Green91.friendliness
  congr 2
  all_goals
    apply Finset.card_bijective e e.bijective
    intro w
    simp [graphPerm, hAB]

private lemma friendliness_empty {n : ℕ} (K : SimpleGraph (Fin n)) (v : Fin n) :
    Green91.friendliness K ∅ v = (K.degree v : ℤ) := by
  unfold Green91.friendliness
  have hsame : (Finset.univ.filter fun w : Fin n =>
      K.Adj v w ∧ (w ∈ (∅ : Finset (Fin n)) ↔ v ∈ (∅ : Finset (Fin n)))).card =
      K.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  have hdiff : (Finset.univ.filter fun w : Fin n =>
      K.Adj v w ∧ ¬ (w ∈ (∅ : Finset (Fin n)) ↔ v ∈ (∅ : Finset (Fin n)))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _
    simp
  rw [hsame, hdiff]
  ring

private noncomputable def mCount (m : ℕ) (r : ℤ) : ℕ :=
  ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
    (fun K => ∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ))).card

private noncomputable def jCount (m : ℕ) (r : ℤ) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
    (fun K => (∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ)) ∧
      (∀ v : Fin (2 * m), r ≤ Green91.friendliness K
        (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - k)) v +
        if v.1 < 2 * (m - k) then
          2 * (k : ℤ) - (m : ℤ)
        else
          (m : ℤ) - 2 * (k : ℤ)))).card

private lemma jCount_top (m : ℕ) (r : ℤ) : jCount m r m = mCount m r := by
  unfold jCount mCount
  have hempty : (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - m)) = ∅ := by
    rw [Nat.sub_self, Nat.mul_zero]
    ext u
    simp
  apply congrArg Finset.card
  ext K
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro hdeg v
  rw [hempty, friendliness_empty]
  simp only [Nat.sub_self, Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte]
  have hv := hdeg v
  linarith

private lemma jCount_symm (m : ℕ) (r : ℤ) {k : ℕ} (hk : k ≤ m) :
    jCount m r k = jCount m r (m - k) := by
  let A : Finset (Fin (2 * m)) := (seg m (2 * (m - k)))ᶜ
  let B : Finset (Fin (2 * m)) := seg m (2 * (m - (m - k)))
  have hcardA : A.card = 2 * k := by
    dsimp [A]
    rw [Finset.card_compl, Fintype.card_fin, card_seg (by omega)]
    omega
  have hcardB : B.card = 2 * k := by
    dsimp [B]
    rw [card_seg (by omega)]
    omega
  obtain ⟨e, he⟩ := exists_perm_finset_eq A B (hcardA.trans hcardB.symm)
  have hlt_iff (v : Fin (2 * m)) :
      ¬ (v.1 < 2 * (m - k)) ↔ (e v).1 < 2 * (m - (m - k)) := by
    simpa [A, B, seg] using he v
  unfold jCount
  apply Finset.card_bijective (graphPerm e) (graphPerm e).bijective
  intro K
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hdeg_iff :
      (∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ)) ↔
        (∀ w : Fin (2 * m), (m : ℤ) + r ≤ ((graphPerm e K).degree w : ℤ)) := by
    constructor
    · intro h w
      obtain ⟨v, rfl⟩ := e.surjective w
      rw [degree_graphPerm]
      exact h v
    · intro h v
      have hv := h (e v)
      rwa [degree_graphPerm] at hv
  have hfr_iff :
      (∀ v : Fin (2 * m), r ≤ Green91.friendliness K (seg m (2 * (m - k))) v +
        if v.1 < 2 * (m - k) then 2 * (k : ℤ) - (m : ℤ) else (m : ℤ) - 2 * (k : ℤ)) ↔
      (∀ w : Fin (2 * m), r ≤ Green91.friendliness (graphPerm e K) (seg m (2 * (m - (m - k)))) w +
        if w.1 < 2 * (m - (m - k)) then
          2 * ((m - k : ℕ) : ℤ) - (m : ℤ)
        else
          (m : ℤ) - 2 * ((m - k : ℕ) : ℤ)) := by
    have hpoint (v : Fin (2 * m)) :
        Green91.friendliness K (seg m (2 * (m - k))) v +
          (if v.1 < 2 * (m - k) then 2 * (k : ℤ) - (m : ℤ) else (m : ℤ) - 2 * (k : ℤ)) =
        Green91.friendliness (graphPerm e K) (seg m (2 * (m - (m - k)))) (e v) +
          (if (e v).1 < 2 * (m - (m - k)) then
            2 * ((m - k : ℕ) : ℤ) - (m : ℤ)
          else
            (m : ℤ) - 2 * ((m - k : ℕ) : ℤ)) := by
      have hfr_eq : Green91.friendliness K (seg m (2 * (m - k))) v =
          Green91.friendliness (graphPerm e K) (seg m (2 * (m - (m - k)))) (e v) := by
        rw [← friendliness_compl K (seg m (2 * (m - k))) v]
        exact friendliness_graphPerm e K A B he v
      rw [hfr_eq, Nat.cast_sub hk]
      by_cases hv : v.1 < 2 * (m - k)
      · have hev : ¬ ((e v).1 < 2 * (m - (m - k))) := by
          intro hc
          exact ((hlt_iff v).mpr hc) hv
        simp only [hv, hev, ↓reduceIte]
        ring
      · have hev : (e v).1 < 2 * (m - (m - k)) := (hlt_iff v).mp hv
        simp only [hv, hev, ↓reduceIte]
        ring
    constructor
    · intro h w
      obtain ⟨v, rfl⟩ := e.surjective w
      rw [← hpoint v]
      exact h v
    · intro h v
      rw [hpoint v]
      exact h (e v)
  exact and_congr hdeg_iff hfr_iff

end OMA.P_Green91_green_91_variants_all_friendly_R1_H1_R3_H2

open OMA.P_Green91_green_91_variants_all_friendly_R1_H1_R3_H2

theorem OMA.solution : OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R3.H2 := by
  intro m r
  change (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * (jCount m r k : ℝ)) ≤
    2 * (mCount m r : ℝ) +
      2 * (∑ k ∈ Finset.Icc 1 (m / 2), (m.choose k : ℝ) ^ 2 * (jCount m r k : ℝ))
  let term : ℕ → ℝ := fun k => (m.choose k : ℝ) ^ 2 * (jCount m r k : ℝ)
  change (∑ k ∈ Finset.range (m + 1), term k) ≤
    2 * (mCount m r : ℝ) + 2 * (∑ k ∈ Finset.Icc 1 (m / 2), term k)
  have hterm_nonneg (k : ℕ) : 0 ≤ term k := by dsimp [term]; positivity
  have hterm_top : term m = (mCount m r : ℝ) := by
    dsimp [term]
    rw [Nat.choose_self, jCount_top]
    ring
  have hterm_symm {k : ℕ} (hk : k ≤ m) : term k = term (m - k) := by
    dsimp [term]
    rw [Nat.choose_symm hk, jCount_symm m r hk]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hIcc_empty : Finset.Icc 1 (0 / 2) = ∅ := by decide
    rw [Finset.sum_range_one, hIcc_empty, Finset.sum_empty, hterm_top]
    have hm_nn : (0 : ℝ) ≤ (mCount 0 r : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [Finset.sum_range_succ, hterm_top]
    have hrange_eq : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 (m - 1) := by simp
    rw [hrange_eq, Finset.sum_insert h0_not_mem]
    have hterm_zero : term 0 = (mCount m r : ℝ) := by
      rw [hterm_symm (Nat.zero_le m), Nat.sub_zero, hterm_top]
    rw [hterm_zero]
    have hsplit : Finset.Icc 1 (m - 1) =
        Finset.Icc 1 (m / 2) ∪ Finset.Icc (m / 2 + 1) (m - 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (m / 2)) (Finset.Icc (m / 2 + 1) (m - 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    let S₂ := Finset.Icc (m / 2 + 1) (m - 1)
    have hinj : Set.InjOn (fun k : ℕ => m - k) (S₂ : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h₁ : k₁ ∈ S₂ := hk₁
      have h₂ : k₂ ∈ S₂ := hk₂
      dsimp only at heq
      simp only [S₂, Finset.mem_Icc] at h₁ h₂
      omega
    have himg_eq : (∑ j ∈ S₂.image (fun k => m - k), term j) = ∑ k ∈ S₂, term k := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [S₂, Finset.mem_Icc] at hk
      exact (hterm_symm (by omega : k ≤ m)).symm
    have himg_sub : S₂.image (fun k => m - k) ⊆ Finset.Icc 1 (m / 2) := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      simp only [S₂, Finset.mem_Icc] at hk ⊢
      omega
    have hupper_le : (∑ k ∈ S₂, term k) ≤ ∑ j ∈ Finset.Icc 1 (m / 2), term j := by
      rw [← himg_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun j _ _ => hterm_nonneg j)
    linarith
