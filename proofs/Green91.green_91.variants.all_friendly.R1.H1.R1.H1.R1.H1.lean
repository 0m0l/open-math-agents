import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Classical

namespace OMA.P_Green91_green_91_variants_all_friendly_R1_H1_R1_H1_R1_H1

private def seidelSwitch {n : ℕ} (s : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u w := u ≠ w ∧ (G.Adj u w ↔ (u ∈ s ↔ w ∈ s))
  symm := ⟨by
    intro u w ⟨hne, hiff⟩
    refine ⟨hne.symm, ?_⟩
    rw [G.adj_comm]
    tauto⟩
  loopless := ⟨fun u => by simp⟩

@[simp]
private lemma seidelSwitch_adj {n : ℕ} (s : Finset (Fin n)) (G : SimpleGraph (Fin n))
    (u w : Fin n) :
    (seidelSwitch s G).Adj u w ↔ (u ≠ w ∧ (G.Adj u w ↔ (u ∈ s ↔ w ∈ s))) :=
  Iff.rfl

private lemma seidelSwitch_invol {n : ℕ} (s : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    seidelSwitch s (seidelSwitch s G) = G := by
  ext u w
  simp only [seidelSwitch_adj]
  by_cases hne : u = w
  · subst hne
    simp
  · by_cases hs : (u ∈ s ↔ w ∈ s) <;> by_cases hg : G.Adj u w <;> simp [hne, hs, hg]

private def seidelEquiv {n : ℕ} (s : Finset (Fin n)) :
    Equiv.Perm (SimpleGraph (Fin n)) where
  toFun := seidelSwitch s
  invFun := seidelSwitch s
  left_inv := seidelSwitch_invol s
  right_inv := seidelSwitch_invol s

private lemma card_opp_side {m : ℕ} (s : Finset (Fin (2 * m))) (hs : s.card = m)
    (v : Fin (2 * m)) :
    ((Finset.univ : Finset (Fin (2 * m))).filter fun w => ¬ (w ∈ s ↔ v ∈ s)).card = m := by
  by_cases hv : v ∈ s
  · have heq : ((Finset.univ : Finset (Fin (2 * m))).filter fun w => ¬ (w ∈ s ↔ v ∈ s)) = sᶜ := by
      ext w
      simp [hv]
    rw [heq, Finset.card_compl, Fintype.card_fin, hs]
    omega
  · have heq : ((Finset.univ : Finset (Fin (2 * m))).filter fun w => ¬ (w ∈ s ↔ v ∈ s)) = s := by
      ext w
      simp [hv]
    rw [heq, hs]

private lemma degree_eq_card_filter {n : ℕ} (K : SimpleGraph (Fin n)) (v : Fin n) :
    K.degree v = ((Finset.univ : Finset (Fin n)).filter fun w => K.Adj v w).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma friendliness_eq_seidel_degree_sub {m : ℕ} (s : Finset (Fin (2 * m)))
    (hs : s.card = m) (G : SimpleGraph (Fin (2 * m))) (v : Fin (2 * m)) :
    Green91.friendliness G s v = ((seidelSwitch s G).degree v : ℤ) - (m : ℤ) := by
  have hopp : (m : ℤ) =
      (((Finset.univ : Finset (Fin (2 * m))).filter fun w => ¬ (w ∈ s ↔ v ∈ s)).card : ℤ) := by
    exact_mod_cast (card_opp_side s hs v).symm
  rw [degree_eq_card_filter, hopp]
  unfold Green91.friendliness
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_sub_distrib, seidelSwitch_adj]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hvw : v = w
  · subst hvw
    simp
  · by_cases hg : G.Adj v w <;> by_cases hws : w ∈ s <;> by_cases hvs : v ∈ s <;>
      simp [hvw, hg, hws, hvs]

private def cutDiff {n : ℕ} (s t : Finset (Fin n)) : Finset (Fin n) :=
  (s \ t) ∪ (t \ s)

private lemma mem_cutDiff {n : ℕ} (s t : Finset (Fin n)) (x : Fin n) :
    x ∈ cutDiff s t ↔ ((x ∈ s ∧ x ∉ t) ∨ (x ∈ t ∧ x ∉ s)) := by
  simp [cutDiff]

private lemma venn_cards {m : ℕ} (s t : Finset (Fin (2 * m)))
    (hs : s.card = m) (ht : t.card = m) :
    (s \ t).card = m - (t ∩ s).card ∧
      (t \ s).card = m - (t ∩ s).card ∧
      (s ∪ t)ᶜ.card = (t ∩ s).card ∧
      (cutDiff s t).card = 2 * (m - (t ∩ s).card) := by
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 := Finset.card_sdiff_add_card_inter t s
  have h3 := Finset.card_union_add_card_inter s t
  rw [Finset.inter_comm s t] at h1 h3
  have hle : (t ∩ s).card ≤ m :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq hs
  have hst : (s \ t).card = m - (t ∩ s).card := by omega
  have hts : (t \ s).card = m - (t ∩ s).card := by omega
  have hcompl : (s ∪ t)ᶜ.card = (t ∩ s).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hdisj : Disjoint (s \ t) (t \ s) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hdiff : (cutDiff s t).card = 2 * (m - (t ∩ s).card) := by
    unfold cutDiff
    rw [Finset.card_union_of_disjoint hdisj, hst, hts]
    omega
  exact ⟨hst, hts, hcompl, hdiff⟩

private lemma friendliness_seidel_other_diff {m : ℕ} (s t : Finset (Fin (2 * m)))
    (G : SimpleGraph (Fin (2 * m))) (v : Fin (2 * m)) :
    Green91.friendliness G t v - Green91.friendliness (seidelSwitch s G) (cutDiff s t) v =
      (((Finset.univ : Finset (Fin (2 * m))).filter
          fun w => ¬ (w ∈ s ↔ v ∈ s) ∧ ¬ (w ∈ cutDiff s t ↔ v ∈ cutDiff s t)).card : ℤ) -
        (((Finset.univ : Finset (Fin (2 * m))).filter
          fun w => ¬ (w ∈ s ↔ v ∈ s) ∧ (w ∈ cutDiff s t ↔ v ∈ cutDiff s t)).card : ℤ) := by
  unfold Green91.friendliness
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_sub_distrib, seidelSwitch_adj]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hvw : v = w
  · subst hvw
    simp
  · simp only [mem_cutDiff]
    by_cases hg : G.Adj v w <;>
      by_cases hvs : v ∈ s <;> by_cases hws : w ∈ s <;>
      by_cases hvt : v ∈ t <;> by_cases hwt : w ∈ t <;>
      simp [hvw, hg, hvs, hws, hvt, hwt]

private lemma shift_eval {m : ℕ} (s t : Finset (Fin (2 * m)))
    (hs : s.card = m) (ht : t.card = m) (v : Fin (2 * m)) :
    (((Finset.univ : Finset (Fin (2 * m))).filter
        fun w => ¬ (w ∈ s ↔ v ∈ s) ∧ ¬ (w ∈ cutDiff s t ↔ v ∈ cutDiff s t)).card : ℤ) -
      (((Finset.univ : Finset (Fin (2 * m))).filter
        fun w => ¬ (w ∈ s ↔ v ∈ s) ∧ (w ∈ cutDiff s t ↔ v ∈ cutDiff s t)).card : ℤ) =
    if v ∈ cutDiff s t then
      2 * ((t ∩ s).card : ℤ) - (m : ℤ)
    else
      (m : ℤ) - 2 * ((t ∩ s).card : ℤ) := by
  obtain ⟨hst, hts, hcompl, _⟩ := venn_cards s t hs ht
  have hle : (t ∩ s).card ≤ m :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq hs
  by_cases hvs : v ∈ s <;> by_cases hvt : v ∈ t
  · have hvD : v ∉ cutDiff s t := by simp [mem_cutDiff, hvs, hvt]
    have hA : ((Finset.univ : Finset (Fin (2 * m))).filter
        fun w => ¬ (w ∈ s ↔ v ∈ s) ∧ ¬ (w ∈ cutDiff s t ↔ v ∈ cutDiff s t)) = t \ s := by
      ext w
      simp [hvD, hvs, mem_cutDiff]
      tauto
    have hB : ((Finset.univ : Finset (Fin (2 * m))).filter
        fun w => ¬ (w ∈ s ↔ v ∈ s) ∧ (w ∈ cutDiff s t ↔ v ∈ cutDiff s t)) = (s ∪ t)ᶜ := by
      ext w
      simp [hvD, hvs, mem_cutDiff]
      tauto
    rw [if_neg hvD, hA, hB, hts, hcompl, Nat.cast_sub hle]
    ring
  · have hvD : v ∈ cutDiff s t := by simp [mem_cutDiff, hvs, hvt]
    have hA : ((Finset.univ : Finset (Fin (2 * m))).filter
        fun w => ¬ (w ∈ s ↔ v ∈ s) ∧ ¬ (w ∈ cutDiff s t ↔ v ∈ cutDiff s t)) = (s ∪ t)ᶜ := by
      ext w
      simp [hvD, hvs, mem_cutDiff]
      tauto
    have hB : ((Finset.univ : Finset (Fin (2 * m))).filter
        fun w => ¬ (w ∈ s ↔ v ∈ s) ∧ (w ∈ cutDiff s t ↔ v ∈ cutDiff s t)) = t \ s := by
      ext w
      simp [hvD, hvs, mem_cutDiff]
      tauto
    rw [if_pos hvD, hA, hB, hcompl, hts, Nat.cast_sub hle]
    ring
  · have hvD : v ∈ cutDiff s t := by simp [mem_cutDiff, hvs, hvt]
    have hA : ((Finset.univ : Finset (Fin (2 * m))).filter
        fun w => ¬ (w ∈ s ↔ v ∈ s) ∧ ¬ (w ∈ cutDiff s t ↔ v ∈ cutDiff s t)) = t ∩ s := by
      ext w
      simp [hvD, hvs, mem_cutDiff]
      tauto
    have hB : ((Finset.univ : Finset (Fin (2 * m))).filter
        fun w => ¬ (w ∈ s ↔ v ∈ s) ∧ (w ∈ cutDiff s t ↔ v ∈ cutDiff s t)) = s \ t := by
      ext w
      simp [hvD, hvs, mem_cutDiff]
      tauto
    rw [if_pos hvD, hA, hB, hst, Nat.cast_sub hle]
    ring
  · have hvD : v ∉ cutDiff s t := by simp [mem_cutDiff, hvs, hvt]
    have hA : ((Finset.univ : Finset (Fin (2 * m))).filter
        fun w => ¬ (w ∈ s ↔ v ∈ s) ∧ ¬ (w ∈ cutDiff s t ↔ v ∈ cutDiff s t)) = s \ t := by
      ext w
      simp [hvD, hvs, mem_cutDiff]
      tauto
    have hB : ((Finset.univ : Finset (Fin (2 * m))).filter
        fun w => ¬ (w ∈ s ↔ v ∈ s) ∧ (w ∈ cutDiff s t ↔ v ∈ cutDiff s t)) = t ∩ s := by
      ext w
      simp [hvD, hvs, mem_cutDiff]
      tauto
    rw [if_neg hvD, hA, hB, hst, Nat.cast_sub hle]
    ring

private lemma friendliness_eq_seidel_cutDiff {m : ℕ} (s t : Finset (Fin (2 * m)))
    (hs : s.card = m) (ht : t.card = m) (G : SimpleGraph (Fin (2 * m))) (v : Fin (2 * m)) :
    Green91.friendliness G t v =
      Green91.friendliness (seidelSwitch s G) (cutDiff s t) v +
        if v ∈ cutDiff s t then
          2 * ((t ∩ s).card : ℤ) - (m : ℤ)
        else
          (m : ℤ) - 2 * ((t ∩ s).card : ℤ) := by
  have hdiff := friendliness_seidel_other_diff s t G v
  rw [shift_eval s t hs ht v] at hdiff
  linarith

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

end OMA.P_Green91_green_91_variants_all_friendly_R1_H1_R1_H1_R1_H1

open OMA.P_Green91_green_91_variants_all_friendly_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R1_H1_R1.H1 := by
  intro m r s t hs ht
  let k : ℕ := (t ∩ s).card
  have hk_le : k ≤ m :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq hs
  have hcard_D : (cutDiff s t).card = 2 * (m - k) := (venn_cards s t hs ht).2.2.2
  have hcard_seg : (seg m (2 * (m - k))).card = 2 * (m - k) := card_seg (by omega)
  obtain ⟨e, he⟩ := exists_perm_finset_eq (cutDiff s t) (seg m (2 * (m - k)))
    (hcard_D.trans hcard_seg.symm)
  let Φ : Equiv.Perm (SimpleGraph (Fin (2 * m))) := (seidelEquiv s).trans (graphPerm e)
  apply Finset.card_bijective Φ Φ.bijective
  intro G
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hΦ_apply : Φ G = graphPerm e (seidelSwitch s G) := rfl
  have hfirst_iff :
      (∀ v : Fin (2 * m), r ≤ Green91.friendliness G s v) ↔
        (∀ w : Fin (2 * m), (m : ℤ) + r ≤ ((Φ G).degree w : ℤ)) := by
    constructor
    · intro h w
      obtain ⟨v, rfl⟩ := e.surjective w
      rw [hΦ_apply, degree_graphPerm]
      have hv := h v
      rw [friendliness_eq_seidel_degree_sub s hs G v] at hv
      linarith
    · intro h v
      have hv := h (e v)
      rw [hΦ_apply, degree_graphPerm] at hv
      rw [friendliness_eq_seidel_degree_sub s hs G v]
      linarith
  have hsecond_iff :
      (∀ v : Fin (2 * m), r ≤ Green91.friendliness G t v) ↔
        (∀ w : Fin (2 * m), r ≤ Green91.friendliness (Φ G)
          (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - (t ∩ s).card)) w +
          if w.1 < 2 * (m - (t ∩ s).card) then
            2 * ((t ∩ s).card : ℤ) - (m : ℤ)
          else
            (m : ℤ) - 2 * ((t ∩ s).card : ℤ)) := by
    have hpoint (v : Fin (2 * m)) :
        Green91.friendliness G t v =
          Green91.friendliness (Φ G) (seg m (2 * (m - k))) (e v) +
            if (e v).1 < 2 * (m - k) then
              2 * (k : ℤ) - (m : ℤ)
            else
              (m : ℤ) - 2 * (k : ℤ) := by
      rw [friendliness_eq_seidel_cutDiff s t hs ht G v, hΦ_apply,
        ← friendliness_graphPerm e (seidelSwitch s G) (cutDiff s t) (seg m (2 * (m - k))) he v]
      have hiff_lt : v ∈ cutDiff s t ↔ (e v).1 < 2 * (m - k) := by
        simpa [seg] using he v
      by_cases hvD : v ∈ cutDiff s t
      · have hev : (e v).1 < 2 * (m - k) := hiff_lt.mp hvD
        simp [hvD, hev, k]
      · have hev : ¬ ((e v).1 < 2 * (m - k)) := fun hc => hvD (hiff_lt.mpr hc)
        simp [hvD, hev, k]
    constructor
    · intro h w
      obtain ⟨v, rfl⟩ := e.surjective w
      change r ≤ Green91.friendliness (Φ G) (seg m (2 * (m - k))) (e v) +
        if (e v).1 < 2 * (m - k) then 2 * (k : ℤ) - (m : ℤ) else (m : ℤ) - 2 * (k : ℤ)
      rw [← hpoint v]
      exact h v
    · intro h v
      rw [hpoint v]
      exact h (e v)
  exact and_congr hfirst_iff hsecond_iff
