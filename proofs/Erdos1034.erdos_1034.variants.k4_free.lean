import FormalConjectures.ErdosProblems.«1034»
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Filter Finset SimpleGraph
open scoped BigOperators

namespace OMA.E1034

private abbrev V (a m : ℕ) := Fin a ⊕ (Fin m ⊕ Fin m)
private def lt {a m : ℕ} (x : Fin m) : V a m := Sum.inr (Sum.inl x)
private def rt {a m : ℕ} (y : Fin m) : V a m := Sum.inr (Sum.inr y)

private def gr (a m d : ℕ) : SimpleGraph (V a m) where
  Adj u v := match u, v with
    | .inl _, .inr _ | .inr _, .inl _ => True
    | .inr (.inl x), .inr (.inr y) | .inr (.inr y), .inr (.inl x) => (y - x).1 < d
    | _, _ => False
  symm := ⟨by rintro (u | (u | u)) (v | (v | v)) <;> exact id⟩
  loopless := ⟨by rintro (u | (u | u)) <;> exact id⟩

private instance (a m d : ℕ) : DecidableRel (gr a m d).Adj := by
  rintro (u | (u | u)) (v | (v | v)) <;> dsimp [gr] <;> infer_instance

private def ctr (a m : ℕ) : Finset (V a m) := univ.map ⟨Sum.inl, Sum.inl_injective⟩
private def lch (a m d : ℕ) [NeZero m] (hd : d ≤ m) (y : Fin m) : Finset (V a m) :=
  univ.map ⟨fun j => lt (y - j.castLE hd), fun _ _ h => (Fin.castLEEmb hd).injective <| by
    simpa using congrArg (fun z : Fin m => y - z) (Sum.inl.inj (Sum.inr.inj h))⟩
private def rch (a m d : ℕ) [NeZero m] (hd : d ≤ m) (x : Fin m) : Finset (V a m) :=
  univ.map ⟨fun j : Fin d => rt (x + j.castLE hd), fun _ _ h => (Fin.castLEEmb hd).injective (add_left_cancel (Sum.inr.inj (Sum.inr.inj h)))⟩

private lemma mem_ctr {a m : ℕ} {v : V a m} : v ∈ ctr a m ↔ ∃ x : Fin a, v = Sum.inl x := by
  simp [ctr, eq_comm]

private lemma mem_lch {a m d : ℕ} [NeZero m] {hd : d ≤ m} {y : Fin m} {v : V a m} :
    v ∈ lch a m d hd y ↔ ∃ x : Fin m, v = lt x ∧ (y - x).1 < d :=
  ⟨fun hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hv; exact ⟨y - j.castLE hd, rfl, by simp⟩,
   fun ⟨x, hx, h⟩ => hx ▸ Finset.mem_map.2 ⟨⟨(y - x).1, h⟩, mem_univ _, by
     change lt (y - (⟨(y - x).1, h⟩ : Fin d).castLE hd) = lt x
     rw [show (⟨(y - x).1, h⟩ : Fin d).castLE hd = y - x from Fin.ext rfl, sub_sub_cancel]⟩⟩

private lemma mem_rch {a m d : ℕ} [NeZero m] {hd : d ≤ m} {x : Fin m} {v : V a m} :
    v ∈ rch a m d hd x ↔ ∃ y : Fin m, v = rt y ∧ (y - x).1 < d :=
  ⟨fun hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hv; exact ⟨x + j.castLE hd, rfl, by simp [add_comm x]⟩,
   fun ⟨y, hy, h⟩ => hy ▸ Finset.mem_map.2 ⟨⟨(y - x).1, h⟩, mem_univ _, by
     change rt (x + (⟨(y - x).1, h⟩ : Fin d).castLE hd) = rt y
     rw [show (⟨(y - x).1, h⟩ : Fin d).castLE hd = y - x from Fin.ext rfl, add_sub_cancel]⟩⟩

private lemma edge_card (a m d : ℕ) [NeZero m] (hd : d ≤ m) :
    (gr a m d).edgeSet.ncard = m * (2 * a + d) := by
  have hc (x : Fin a) : (gr a m d).degree (Sum.inl x) = m + m := by
    have h : (gr a m d).neighborFinset (Sum.inl x) = univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext v; rw [mem_neighborFinset, Finset.mem_map]
      rcases v with v | (v | v) <;> simp [gr]
    simp [degree, h]
  have hl (x : Fin m) : (gr a m d).degree (lt x) = a + d := by
    have h : (gr a m d).neighborFinset (lt x) = ctr a m ∪ rch a m d hd x := by
      ext v; rw [mem_neighborFinset, mem_union, mem_ctr, mem_rch]
      rcases v with v | (v | v) <;> simp [gr, lt, rt]
    have hd' : Disjoint (ctr a m) (rch a m d hd x) := disjoint_left.2 fun v h1 h2 => by
      obtain ⟨_, rfl⟩ := mem_ctr.1 h1; obtain ⟨_, h, _⟩ := mem_rch.1 h2; cases h
    rw [degree, h, card_union_of_disjoint hd']; simp [ctr, rch]
  have hr (y : Fin m) : (gr a m d).degree (rt y) = a + d := by
    have h : (gr a m d).neighborFinset (rt y) = ctr a m ∪ lch a m d hd y := by
      ext v; rw [mem_neighborFinset, mem_union, mem_ctr, mem_lch]
      rcases v with v | (v | v) <;> simp [gr, lt, rt]
    have hd' : Disjoint (ctr a m) (lch a m d hd y) := disjoint_left.2 fun v h1 h2 => by
      obtain ⟨_, rfl⟩ := mem_ctr.1 h1; obtain ⟨_, h, _⟩ := mem_lch.1 h2; cases h
    rw [degree, h, card_union_of_disjoint hd']; simp [ctr, lch]
  have h := (gr a m d).sum_degrees_eq_twice_card_edges
  simp only [V, Fintype.sum_sum_type] at h
  have hlt' (x : Fin m) : (gr a m d).degree (Sum.inr (Sum.inl x)) = a + d := hl x
  have hrt' (y : Fin m) : (gr a m d).degree (Sum.inr (Sum.inr y)) = a + d := hr y
  simp only [hc, hlt', hrt', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [Set.ncard_eq_toFinset_card']; change (gr a m d).edgeFinset.card = _
  have : a * (m + m) + (m * (a + d) + m * (a + d)) = 2 * (m * (2 * a + d)) := by ring
  change a * (m + m) + (m * (a + d) + m * (a + d)) = 2 * (gr a m d).edgeFinset.card at h
  rw [this] at h; omega

private def part {a m : ℕ} : V a m → Fin 3
  | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 2

private lemma part_inj {a m d k : ℕ} {T : Finset (V a m)} (hT : (gr a m d).IsNClique k T) :
    Set.InjOn part (T : Set (V a m)) := fun u hu v hv hp => by
  by_contra huv
  have h := hT.isClique hu hv huv
  rcases u with u | (u | u) <;> rcases v with v | (v | v) <;> first | exact False.elim h | (dsimp [part] at hp; exact absurd hp (by decide))

private lemma clique_free (a m d : ℕ) : (gr a m d).CliqueFree 4 := fun T hT => by
  have h : (T.image part).card ≤ 3 := by simpa using card_le_univ (T.image part)
  rw [card_image_of_injOn (part_inj hT), hT.card_eq] at h; omega

private lemma tri_bound {a m d : ℕ} [NeZero m] (hd : d ≤ m) {T Y : Finset (V a m)}
    (hT : (gr a m d).IsNClique 3 T) (hY : Erdos1034.JoinedToTwo (gr a m d) T Y) : Y.card ≤ a + 2 * d := by
  have heq : T.image part = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [card_image_of_injOn (part_inj hT), hT.card_eq])
  have hv (i : Fin 3) : ∃ v ∈ T, part v = i := mem_image.1 (heq.symm ▸ mem_univ i)
  obtain ⟨c, hc, hpc⟩ := hv 0; obtain ⟨x, hx, hpx⟩ := hv 1; obtain ⟨y, hy, hpy⟩ := hv 2
  rcases c with c | (c | c)
  · rcases x with x | (x | x)
    · exact False.elim ((by decide : (0 : Fin 3) ≠ 1) hpx)
    · rcases y with y | (y | y)
      · exact False.elim ((by decide : (0 : Fin 3) ≠ 2) hpy)
      · exact False.elim ((by decide : (1 : Fin 3) ≠ 2) hpy)
      · have hTeq : T = {Sum.inl c, lt x, rt y} := (eq_of_subset_of_card_le (fun v hv => by
            simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption) <| by
            rw [hT.card_eq, card_insert_of_notMem (by simp [lt, rt]), card_insert_of_notMem (by simp [lt, rt]), card_singleton]).symm
        subst hTeq
        have hsub : Y ⊆ ctr a m ∪ (lch a m d hd y ∪ rch a m d hd x) := fun v hv => by
          rcases v with v | (v | v)
          · exact mem_union_left _ (mem_ctr.2 ⟨v, rfl⟩)
          · refine mem_union_right _ (mem_union_left _ (mem_lch.2 ⟨v, rfl, ?_⟩))
            by_contra hbad; obtain ⟨u, hu, w, hw, huw, hvu, hvw⟩ := hY (lt v) hv
            simp only [mem_insert, mem_singleton] at hu hw
            have hone {z : V a m} (hz : z = Sum.inl c ∨ z = lt x ∨ z = rt y) (hvz : (gr a m d).Adj (lt v) z) : z = Sum.inl c := by
              rcases hz with rfl | rfl | rfl; exact rfl; exact False.elim hvz; exact False.elim (hbad hvz)
            exact huw ((hone hu hvu).trans (hone hw hvw).symm)
          · refine mem_union_right _ (mem_union_right _ (mem_rch.2 ⟨v, rfl, ?_⟩))
            by_contra hbad; obtain ⟨u, hu, w, hw, huw, hvu, hvw⟩ := hY (rt v) hv
            simp only [mem_insert, mem_singleton] at hu hw
            have hone {z : V a m} (hz : z = Sum.inl c ∨ z = lt x ∨ z = rt y) (hvz : (gr a m d).Adj (rt v) z) : z = Sum.inl c := by
              rcases hz with rfl | rfl | rfl; exact rfl; exact False.elim (hbad hvz); exact False.elim hvz
            exact huw ((hone hu hvu).trans (hone hw hvw).symm)
        exact (card_le_card hsub).trans <| ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)).trans_eq
          (by simp [ctr, lch, rch, two_mul])
    · exact False.elim ((by decide : (2 : Fin 3) ≠ 1) hpx)
  · exact False.elim ((by decide : (1 : Fin 3) ≠ 0) hpc)
  · exact False.elim ((by decide : (2 : Fin 3) ≠ 0) hpc)

private lemma feasible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ a m d : ℕ, 0 < m ∧ d ≤ m ∧ a + 2 * m = n ∧
      (n : ℝ) ^ 2 / 4 < (m : ℝ) * (2 * a + d) ∧ (a : ℝ) + 2 * d ≤ (2 * Real.sqrt 3 - 3 + ε) * n := by
  let s := Real.sqrt 3; let p := s / 6; let q := 7 * s / 6 - 2; let δ := min (ε / 4) (1 / 100)
  have hslo : (12 : ℝ) / 7 < s := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hshi : s ≤ 7 / 4 := by dsimp [s]; rw [Real.sqrt_le_iff]; norm_num
  have hsq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : (1 : ℝ) / 4 ≤ p := by dsimp [p]; linarith
  have hp0 : 0 < p := by linarith
  have hp2 : 2 * p ≤ 1 := by dsimp [p]; linarith
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδm : δ ≤ 1 / 100 := min_le_right _ _
  have hqp : q + δ ≤ p := by dsimp [p, q]; linarith
  have hcrit : p * (s / 2) = 1 / 4 := by dsimp [p]; nlinarith only [hsq]
  have hcoef : p + (s / 2 + δ) < 2 := by dsimp [p]; linarith
  obtain ⟨N, hN⟩ := exists_nat_ge ((8 : ℝ) / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h8 : (8 : ℝ) ≤ δ * n := by simpa [mul_comm] using (div_le_iff₀ hδ).1 (hN.trans (by exact_mod_cast hn))
  have h800 : (800 : ℝ) ≤ n := by linarith [mul_le_mul_of_nonneg_right hδm hn0]
  let m := ⌊p * n⌋₊; let d := ⌊(q + δ) * n⌋₊; let a := n - 2 * m
  have hmhi : (m : ℝ) ≤ p * n := Nat.floor_le (mul_nonneg hp0.le hn0)
  have hmlo : p * n - 1 < m := by linarith only [Nat.lt_floor_add_one (p * n)]
  have hdhi : (d : ℝ) ≤ (q + δ) * n := Nat.floor_le (mul_nonneg (add_nonneg hq0.le hδ.le) hn0)
  have hdlo : (q + δ) * n - 1 < d := by linarith only [Nat.lt_floor_add_one ((q + δ) * n)]
  have hmpos : 0 < m := by exact_mod_cast ((show (0 : ℝ) ≤ p * n - 1 by linarith [mul_le_mul_of_nonneg_right hp hn0]).trans_lt hmlo)
  have h2m : 2 * m ≤ n := by exact_mod_cast (show (2 : ℝ) * m ≤ n by linarith only [mul_le_mul_of_nonneg_right hp2 hn0, hmhi])
  have ha : (a : ℝ) = n - 2 * m := by dsimp [a]; rw [Nat.cast_sub h2m, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨a, m, d, hmpos, Nat.floor_mono (mul_le_mul_of_nonneg_right hqp hn0), by dsimp [a]; omega, ?_, ?_⟩
  · have hfac : (s / 2 + δ) * n - 1 ≤ 2 * (a : ℝ) + d := by
      rw [show (s / 2 + δ) * n - 1 = (2 - 4 * p + q + δ) * n - 1 by dsimp [p, q]; ring]; linarith only [ha, hmhi, hdlo]
    have hfac0 : 0 ≤ (s / 2 + δ) * n - 1 := by linarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ s / 2 + δ by linarith) hn0]
    have h2 : (2 : ℝ) ≤ p * (δ * n) := (by norm_num : (2 : ℝ) = 1 / 4 * 8).trans_le (mul_le_mul hp h8 (by norm_num) hp0.le)
    have hpos := mul_pos (show 0 < p * δ * n - (p + (s / 2 + δ)) by linarith only [h2, hcoef]) (by linarith : (0 : ℝ) < n)
    have hcr : p * (s / 2) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 / 4 := by rw [hcrit]; ring
    exact (show (n : ℝ) ^ 2 / 4 < (p * n - 1) * ((s / 2 + δ) * n - 1) by linarith only [hcr, hpos]).trans_le
      (mul_le_mul hmlo.le hfac hfac0 (Nat.cast_nonneg m))
  · have hsl : 4 * δ * n ≤ ε * n := mul_le_mul_of_nonneg_right (by linarith only [hδε]) hn0
    have h1 : (a : ℝ) + 2 * d ≤ (2 * s - 3 + 2 * δ) * n + 2 := by
      have : (n : ℝ) - 2 * (p * n - 1) + 2 * (q + δ) * n = (2 * s - 3 + 2 * δ) * n + 2 := by dsimp [p, q]; ring
      linarith only [ha, hmlo, hdhi, this]
    linarith only [h1, h8, hsl]

end OMA.E1034

open Filter Finset SimpleGraph OMA.E1034 in
theorem OMA.solution : type_of% @Erdos1034.erdos_1034.variants.k4_free := fun ε hε => by
  filter_upwards [feasible ε hε] with n ⟨a, m, d, hm, hd, hsum, he, hb⟩
  haveI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hc : Fintype.card (V a m) = n := by simp only [V, Fintype.card_sum, Fintype.card_fin]; omega
  let e := Fintype.equivFinOfCardEq hc; let G := (gr a m d).comap e.symm
  classical
  have mC {k : ℕ} {T : Finset (Fin n)} (hT : G.IsNClique k T) : (gr a m d).IsNClique k (T.map e.symm.toEmbedding) :=
    ⟨fun x hx y hy hxy => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
      exact hT.isClique hu hv fun huv => hxy (congrArg e.symm huv), (card_map _).trans hT.card_eq⟩
  refine ⟨G, fun T hT => clique_free a m d _ (mC hT), ?_, fun T hT Y hY => ?_⟩
  · have heq : G.edgeSet.ncard = (gr a m d).edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
      exact (SimpleGraph.Iso.comap e.symm (gr a m d)).card_edgeFinset_eq
    rw [heq, edge_card a m d hd]; push_cast; exact he
  · have hy : Erdos1034.JoinedToTwo (gr a m d) (T.map e.symm.toEmbedding) (Y.map e.symm.toEmbedding) := fun y hy => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy; obtain ⟨u, hu, w, hw, huw, hvu, hvw⟩ := hY v hv
      exact ⟨e.symm u, Finset.mem_map.2 ⟨u, hu, rfl⟩, e.symm w, Finset.mem_map.2 ⟨w, hw, rfl⟩, fun h => huw (e.symm.injective h), hvu, hvw⟩
    have hh := tri_bound hd (mC hT) hy; rw [card_map] at hh
    exact (show (Y.card : ℝ) ≤ a + 2 * d by exact_mod_cast hh).trans hb
