import FormalConjectures.ErdosProblems.«1034»
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Filter Finset SimpleGraph
open scoped BigOperators

namespace N0

def L0 (b : ℕ) (i : Fin 7) : ℕ := if i = 6 then 682 * b else 1026 * b

abbrev L1 (b : ℕ) := Σ i : Fin 7, Fin (L0 b i)

abbrev L2 (b r : ℕ) := Fin (3162 * b) ⊕ (L1 b ⊕ Fin r)

def L3 (b r : ℕ) : SimpleGraph (L2 b r) where
  Adj u v := match u, v with
    | .inl _, .inr (.inl _) | .inr (.inl _), .inl _ => True
    | .inr (.inl u), .inr (.inl v) => u.1 = v.1 ∧ u ≠ v
    | _, _ => False
  symm := ⟨by rintro (u | u | u) (v | v | v) <;> simp [eq_comm]⟩
  loopless := ⟨by rintro (u | u | u) <;> simp⟩

private instance (b r : ℕ) : DecidableRel (L3 b r).Adj := by
  rintro (u | u | u) (v | v | v) <;> dsimp [L3] <;> infer_instance

lemma card_L2 (b r : ℕ) : Fintype.card (L2 b r) = 10000 * b + r := by
  simp only [L2, L1, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  norm_num [Fin.sum_univ_succ, L0, Fin.ext_iff]; omega

lemma edges_L3 (b r : ℕ) (hb : 1 ≤ b) :
    2 * ((L3 b r).edgeSet.ncard : ℝ) = 50024692 * (b : ℝ) ^ 2 - 6838 * (b : ℝ) := by
  have h := (L3 b r).sum_degrees_eq_twice_card_edges
  have hdeg (x : L2 b r) : (L3 b r).degree x = ∑ y : L2 b r, if (L3 b r).Adj x y then 1 else 0 := by
    rw [← card_neighborFinset_eq_degree, ← card_filter]
    congr 1; ext y; simp [mem_neighborFinset]
  simp only [hdeg] at h
  change (∑ x : Fin (3162 * b) ⊕ (L1 b ⊕ Fin r),
      ∑ y : Fin (3162 * b) ⊕ (L1 b ⊕ Fin r), if (L3 b r).Adj x y then 1 else 0) = _ at h
  simp only [Fintype.sum_sum_type, L3, ite_true, ite_false, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h
  have hdiag : ∀ u : L1 b, (∑ v : L1 b, if u.1 = v.1 ∧ u ≠ v then 1 else 0) = L0 b u.1 - 1 := by
    rintro ⟨i, a⟩
    rw [Fintype.sum_sigma, Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
    simp only [true_and, ← card_filter]
    have : univ.filter (fun x : Fin (L0 b i) => (⟨i, a⟩ : L1 b) ≠ ⟨i, x⟩) = univ.erase a := by
      ext x; simp [ne_comm]
    rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  simp only [hdiag, L1, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num [Fin.sum_univ_succ, L0, Fin.ext_iff] at h
  have h2 : 1 ≤ 1026 * b := by omega
  have h3 : 1 ≤ 682 * b := by omega
  have hr := congrArg ((↑) : ℕ → ℝ) h
  push_cast [Nat.cast_sub h2, Nat.cast_sub h3] at hr
  change _ = 2 * ((L3 b r).edgeFinset.card : ℝ) at hr
  rw [Set.ncard_eq_toFinset_card']
  change 2 * ((L3 b r).edgeFinset.card : ℝ) = _
  linarith only [hr]

lemma bound_Y {b r : ℕ} {T Y : Finset (L2 b r)}
    (hT : (L3 b r).IsNClique 3 T) (hY : Erdos1034.JoinedToTwo (L3 b r) T Y) :
    Y.card ≤ 4188 * b := by
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (by rw [hT.card_eq]; decide)
  have h4 := hT.isClique hu hv huv
  obtain ⟨t, ht⟩ : ∃ t : L1 b, Sum.inr (Sum.inl t) ∈ T := by
    rcases u with u | u | u <;> rcases v with v | v | v <;>
      first | exact ⟨u, hu⟩ | exact ⟨v, hv⟩ | exact False.elim h4
  let i := t.1
  let S : Finset (L2 b r) := univ.map ⟨.inl, Sum.inl_injective⟩ ∪
    univ.map ⟨fun x : Fin (L0 b i) => .inr (.inl ⟨i, x⟩), fun _ _ h => by simpa using h⟩
  have hadj {w : L1 b} (hw : w.1 = i) {y : L2 b r} (hy : (L3 b r).Adj y (.inr (.inl w))) : y ∈ S := by
    rcases y with y | ⟨j, x⟩ | y
    · exact mem_union_left _ (mem_map.2 ⟨y, mem_univ _, rfl⟩)
    · have hj : j = i := hy.1.trans hw; subst hj
      exact mem_union_right _ (mem_map.2 ⟨x, mem_univ _, rfl⟩)
    · exact False.elim hy
  have h6 : T ⊆ S := fun x hx => by
    by_cases he : x = .inr (.inl t)
    · subst x; exact mem_union_right _ (mem_map.2 ⟨t.2, mem_univ _, rfl⟩)
    · exact hadj rfl (hT.isClique hx ht he)
  have h7 : Y ⊆ S := fun y hy => by
    by_contra hnot
    obtain ⟨x, hx, z, hz, hxz, hyx, hyz⟩ := hY y hy
    have hcenter {w : L2 b r} (hw : w ∈ T) (hyw : (L3 b r).Adj y w) : ∃ a, w = .inl a := by
      rcases w with w | w | w
      · exact ⟨w, rfl⟩
      · have hwi : w.1 = i := by
          rcases mem_union.1 (h6 hw) with h | h
          · simp at h
          · obtain ⟨u, _, hu⟩ := mem_map.1 h
            exact (congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj hu))).symm
        exact False.elim (hnot (hadj hwi hyw))
      · rcases y with y | y | y <;> exact False.elim hyw
    obtain ⟨a, rfl⟩ := hcenter hx hyx; obtain ⟨c, rfl⟩ := hcenter hz hyz
    exact hT.isClique hx hz hxz
  have hScard : S.card ≤ 3162 * b + L0 b i :=
    (card_union_le _ _).trans (by simp [card_map, Fintype.card_fin])
  have : L0 b i ≤ 1026 * b := by unfold L0; split <;> omega
  exact (card_le_card h7).trans (by omega)

end N0

open N0 in
theorem OMA.solution : type_of% @Erdos1034.erdos_1034.variants.upper_bound := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (50000000 : ℕ)] with n hn
  let b := n / 10000; let r := n - 10000 * b
  have hb : 5000 ≤ b := by dsimp [b]; omega
  have hl : 10000 * b ≤ n := Nat.mul_div_le _ _
  have hu : n < 10000 * (b + 1) := Nat.lt_mul_div_succ _ (by decide)
  have hc : Fintype.card (L2 b r) = n := by rw [card_L2]; dsimp [r]; omega
  let e := Fintype.equivFinOfCardEq hc
  let G := (L3 b r).comap e.symm
  classical
  refine ⟨G, ?_, ?_⟩
  · have he : G.edgeSet.ncard = (L3 b r).edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
      exact (SimpleGraph.Iso.comap e.symm (L3 b r)).card_edgeFinset_eq
    rw [he]
    have h := edges_L3 b r (by omega)
    have hbR : (5000 : ℝ) ≤ b := by exact_mod_cast hb
    have hnR : (n : ℝ) < 10000 * ((b : ℝ) + 1) := by exact_mod_cast hu
    have hsq := mul_pos (sub_pos.2 hnR) (show (0 : ℝ) < 10000 * (b + 1) + n by positivity)
    have hp := mul_pos (show (0 : ℝ) < 24692 * b - 100006838 - 10000 by linarith) (show (0 : ℝ) < b by linarith)
    nlinarith only [h, hsq, hp, hbR]
  · intro T hT Y hY
    have ht : (L3 b r).IsNClique 3 (T.map e.symm.toEmbedding) :=
      ⟨fun x hx y hy hxy => by
        obtain ⟨u, hu, rfl⟩ := mem_map.1 hx; obtain ⟨v, hv, rfl⟩ := mem_map.1 hy
        exact hT.isClique hu hv fun huv => hxy (congrArg e.symm huv),
        (card_map _).trans hT.card_eq⟩
    have hy : Erdos1034.JoinedToTwo (L3 b r) (T.map e.symm.toEmbedding) (Y.map e.symm.toEmbedding) := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hy; obtain ⟨u, hu, w, hw, huw, hvu, hvw⟩ := hY v hv
      exact ⟨e.symm u, mem_map.2 ⟨u, hu, rfl⟩, e.symm w, mem_map.2 ⟨w, hw, rfl⟩,
        fun h => huw (e.symm.injective h), hvu, hvw⟩
    have hhR : (Y.card : ℝ) ≤ 4188 * b := by exact_mod_cast (card_map _).symm.trans_le (bound_Y ht hy)
    have hlR : (10000 : ℝ) * b ≤ n := by exact_mod_cast hl
    have hs : Real.sqrt (5 / 2) ≤ (15812 : ℝ) / 10000 := by rw [Real.sqrt_le_iff]; norm_num
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - Real.sqrt (5 / 2) + ε - 4188 / 10000) (Nat.cast_nonneg n)]
