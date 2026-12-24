import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H1.R1.H3.R1`

Eliminates Case `d >= 8` (shortest cycle of length `>= 2m` has length `>= 2(m + 8)`) for all
`m >= 5` by greedily extracting at most 3 vertex-disjoint shortest cycles of length `> 2m`
and applying:
* `H1`: Bipartite Erdős-Gallai bound `g_EG` (Jackson 1985, Theorem 9) on the `C_{>= 2m}`-free
  leftover subgraph `R*`.
* `H2`: Elementary shortest-cycle chord and external-degree bounds (`d >= 8`).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H3_R1

open SimpleGraph
open scoped Classical

private lemma card_filter_partition {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (AC : Finset (Fin a)) (YC : Finset (Fin b)) :
    (Finset.univ.filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin a × Fin b =>
        p.1 ∈ AC ∧ p.2 ∈ YC ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b =>
        ((p.1 ∈ AC ∧ p.2 ∉ YC) ∨ (p.1 ∉ AC ∧ p.2 ∈ YC)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b =>
        p.1 ∉ AC ∧ p.2 ∉ YC ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
  let E := Finset.univ.filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E1 := Finset.univ.filter fun p : Fin a × Fin b =>
    p.1 ∈ AC ∧ p.2 ∈ YC ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E2 := Finset.univ.filter fun p : Fin a × Fin b =>
    ((p.1 ∈ AC ∧ p.2 ∉ YC) ∨ (p.1 ∉ AC ∧ p.2 ∈ YC)) ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E3 := Finset.univ.filter fun p : Fin a × Fin b =>
    p.1 ∉ AC ∧ p.2 ∉ YC ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  have h12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [E1, E2, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp2.1 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h hp1.2.1
    · exact h hp1.1
  have h12_3 : Disjoint (E1 ∪ E2) E3 := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    simp only [E1, E2, E3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp12 hp3
    rcases hp12 with h1 | h2
    · exact hp3.1 h1.1
    · rcases h2.1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hp3.1 h
      · exact hp3.2.1 h
  have hunion : E = (E1 ∪ E2) ∪ E3 := by
    ext p
    simp only [E, E1, E2, E3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : p.1 ∈ AC <;> by_cases h2 : p.2 ∈ YC <;> tauto
  change E.card = E1.card + E2.card + E3.card
  rw [hunion, Finset.card_union_of_disjoint h12_3, Finset.card_union_of_disjoint h12]

private lemma extract_compl {a b k : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (AC : Finset (Fin a)) (YC : Finset (Fin b))
    (hAC : AC.card = k) (hYC : YC.card = k) :
    k ≤ a ∧ k ≤ b ∧
    ∃ G' : SimpleGraph (Fin (a - k) ⊕ Fin (b - k)),
      (∀ u v, G'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      (G' ⊑ G) ∧
      (Finset.univ.filter fun p : Fin (a - k) × Fin (b - k) =>
        G'.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin a × Fin b =>
        p.1 ∉ AC ∧ p.2 ∉ YC ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
  have hka : k ≤ a := by
    calc k = AC.card := hAC.symm
      _ ≤ Fintype.card (Fin a) := Finset.card_le_univ AC
      _ = a := Fintype.card_fin a
  have hkb : k ≤ b := by
    calc k = YC.card := hYC.symm
      _ ≤ Fintype.card (Fin b) := Finset.card_le_univ YC
      _ = b := Fintype.card_fin b
  refine ⟨hka, hkb, ?_⟩
  have hAc : ACᶜ.card = a - k := by
    rw [Finset.card_compl, Fintype.card_fin, hAC]
  have hYc : YCᶜ.card = b - k := by
    rw [Finset.card_compl, Fintype.card_fin, hYC]
  let eA : Fin (a - k) ≃ {x : Fin a // x ∈ ACᶜ} := (ACᶜ.equivFinOfCardEq hAc).symm
  let eY : Fin (b - k) ≃ {y : Fin b // y ∈ YCᶜ} := (YCᶜ.equivFinOfCardEq hYc).symm
  let f : (Fin (a - k) ⊕ Fin (b - k)) ↪ (Fin a ⊕ Fin b) :=
    { toFun := fun
        | Sum.inl x => Sum.inl (eA x).1
        | Sum.inr y => Sum.inr (eY y).1
      inj' := fun u v huv => by
        cases u <;> cases v
        · injection huv with hxy
          exact congrArg Sum.inl (eA.injective (Subtype.ext hxy))
        · cases huv
        · cases huv
        · injection huv with hxy
          exact congrArg Sum.inr (eY.injective (Subtype.ext hxy)) }
  let G' : SimpleGraph (Fin (a - k) ⊕ Fin (b - k)) :=
    { Adj := fun u v => G.Adj (f u) (f v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  refine ⟨G', ?_, ⟨⟨⟨f, fun h => h⟩, f.injective⟩⟩, ?_⟩
  · intro u v huv
    have h := hbip (f u) (f v) huv
    cases u <;> cases v <;> exact h
  · refine Finset.card_bij (fun p _ => ((eA p.1).1, (eY p.2).1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨Finset.mem_compl.mp (eA p.1).2, Finset.mem_compl.mp (eY p.2).2, hp⟩
    · intro p₁ _ p₂ _ heq
      have h1 : (eA p₁.1).1 = (eA p₂.1).1 := congrArg Prod.fst heq
      have h2 : (eY p₁.2).1 = (eY p₂.2).1 := congrArg Prod.snd heq
      exact Prod.ext (eA.injective (Subtype.ext h1)) (eY.injective (Subtype.ext h2))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      let x' : Fin (a - k) := eA.symm ⟨q.1, Finset.mem_compl.mpr hq.1⟩
      let y' : Fin (b - k) := eY.symm ⟨q.2, Finset.mem_compl.mpr hq.2.1⟩
      refine ⟨(x', y'), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hx : (eA x').1 = q.1 := congrArg Subtype.val (eA.apply_symm_apply _)
        have hy : (eY y').1 = q.2 := congrArg Subtype.val (eY.apply_symm_apply _)
        show G.Adj (Sum.inl (eA x').1) (Sum.inr (eY y').1)
        rw [hx, hy]
        exact hq.2.2
      · exact Prod.ext (congrArg Subtype.val (eA.apply_symm_apply _))
          (congrArg Subtype.val (eY.apply_symm_apply _))

private lemma r1_poly_1a (m d : ℕ) (hm : 5 ≤ m) (hd : 8 ≤ d) (_hle : m + d ≤ 4 * m - 2)
    (h1 : 3 * m - 2 - d ≤ m - 1) :
    33 * (10 * (m + d)) + 15 * ((3 * m - 1 - d) + (3 * m - 2 - d)) * (2 * m + 16) +
      165 * ((3 * m - 1 - d) * (3 * m - 2 - d)) < 55 * ((4 * m - 1) * (4 * m - 2)) := by
  have hs1 : 1 ≤ 3 * m := by omega
  have hs2 : 2 ≤ 3 * m := by omega
  have hs3 : d ≤ 3 * m - 1 := by omega
  have hs4 : d ≤ 3 * m - 2 := by omega
  have hs5 : 1 ≤ 4 * m := by omega
  have hs6 : 2 ≤ 4 * m := by omega
  have hlo : 2 * m ≤ d + 1 := by omega
  have hhi : d + 2 ≤ 3 * m := by omega
  zify [hs1, hs2, hs3, hs4, hs5, hs6] at hm hd hlo hhi ⊢
  nlinarith

private lemma r1_poly_1b (m d : ℕ) (hm : 5 ≤ m) (hd : 8 ≤ d) (_hle : m + d ≤ 4 * m - 2)
    (hge : m ≤ 3 * m - 2 - d) (h2 : 3 * m - 2 - d ≤ 2 * m - 2) :
    33 * (10 * (m + d)) + 15 * ((3 * m - 1 - d) + (3 * m - 2 - d)) * (2 * m + 16) +
      165 * ((m - 1) * (3 * m - 1 - d) + (3 * m - 2 - d) - (m - 1)) <
      55 * ((4 * m - 1) * (4 * m - 2)) := by
  have hs1 : 1 ≤ 3 * m := by omega
  have hs2 : 2 ≤ 3 * m := by omega
  have hs3 : d ≤ 3 * m - 1 := by omega
  have hs4 : d ≤ 3 * m - 2 := by omega
  have hs5 : 1 ≤ 4 * m := by omega
  have hs6 : 2 ≤ 4 * m := by omega
  have hs7 : 1 ≤ m := by omega
  have hs8 : m - 1 ≤ (m - 1) * (3 * m - 1 - d) + (3 * m - 2 - d) := by omega
  have hd_lo : m ≤ d := by omega
  have hd_hi : d ≤ 2 * m - 2 := by omega
  zify [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8] at hd_lo hd_hi ⊢
  nlinarith

private lemma r1_poly_1c (m d : ℕ) (hm : 5 ≤ m) (hd : 8 ≤ d) (_hle : m + d ≤ 4 * m - 2)
    (hge : 2 * m - 1 ≤ 3 * m - 2 - d) :
    33 * (10 * (m + d)) + 15 * ((3 * m - 1 - d) + (3 * m - 2 - d)) * (2 * m + 16) +
      165 * ((m - 1) * ((3 * m - 1 - d) + (3 * m - 2 - d) - (2 * m - 3))) <
      55 * ((4 * m - 1) * (4 * m - 2)) := by
  have hs1 : 1 ≤ 3 * m := by omega
  have hs2 : 2 ≤ 3 * m := by omega
  have hs3 : d ≤ 3 * m - 1 := by omega
  have hs4 : d ≤ 3 * m - 2 := by omega
  have hs5 : 1 ≤ 4 * m := by omega
  have hs6 : 2 ≤ 4 * m := by omega
  have hs7 : 1 ≤ m := by omega
  have hs8 : 3 ≤ 2 * m := by omega
  have hs9 : 2 * m - 3 ≤ (3 * m - 1 - d) + (3 * m - 2 - d) := by omega
  have hd_hi : d ≤ m - 1 := by omega
  zify [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9] at hd_hi ⊢
  nlinarith

private lemma r1_poly_2a (m d : ℕ) (hm : 5 ≤ m) (hd : 8 ≤ d) (_hle : m + d ≤ 4 * m - 2)
    (h1 : 3 * m - 2 - d ≤ m - 1) :
    33 * (m * m + 8 * m) + 15 * ((3 * m - 1 - d) + (3 * m - 2 - d)) * (2 * m + 16) +
      165 * ((3 * m - 1 - d) * (3 * m - 2 - d)) < 55 * ((4 * m - 1) * (4 * m - 2)) := by
  have hs1 : 1 ≤ 3 * m := by omega
  have hs2 : 2 ≤ 3 * m := by omega
  have hs3 : d ≤ 3 * m - 1 := by omega
  have hs4 : d ≤ 3 * m - 2 := by omega
  have hs5 : 1 ≤ 4 * m := by omega
  have hs6 : 2 ≤ 4 * m := by omega
  have hlo : 2 * m ≤ d + 1 := by omega
  have hhi : d + 2 ≤ 3 * m := by omega
  zify [hs1, hs2, hs3, hs4, hs5, hs6] at hm hd hlo hhi ⊢
  nlinarith

private lemma r1_poly_2b (m d : ℕ) (hm : 5 ≤ m) (hd : 8 ≤ d) (_hle : m + d ≤ 4 * m - 2)
    (hge : m ≤ 3 * m - 2 - d) (h2 : 3 * m - 2 - d ≤ 2 * m - 2) :
    33 * (m * m + 8 * m) + 15 * ((3 * m - 1 - d) + (3 * m - 2 - d)) * (2 * m + 16) +
      165 * ((m - 1) * (3 * m - 1 - d) + (3 * m - 2 - d) - (m - 1)) <
      55 * ((4 * m - 1) * (4 * m - 2)) := by
  have hs1 : 1 ≤ 3 * m := by omega
  have hs2 : 2 ≤ 3 * m := by omega
  have hs3 : d ≤ 3 * m - 1 := by omega
  have hs4 : d ≤ 3 * m - 2 := by omega
  have hs5 : 1 ≤ 4 * m := by omega
  have hs6 : 2 ≤ 4 * m := by omega
  have hs7 : 1 ≤ m := by omega
  have hs8 : m - 1 ≤ (m - 1) * (3 * m - 1 - d) + (3 * m - 2 - d) := by omega
  have hd_lo : m ≤ d := by omega
  have hd_hi : d ≤ 2 * m - 2 := by omega
  zify [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8] at hd_lo hd_hi ⊢
  nlinarith

private lemma r1_poly_2c (m d : ℕ) (hm : 5 ≤ m) (hd : 8 ≤ d) (_hle : m + d ≤ 4 * m - 2)
    (hge : 2 * m - 1 ≤ 3 * m - 2 - d) :
    33 * (m * m + 8 * m) + 15 * ((3 * m - 1 - d) + (3 * m - 2 - d)) * (2 * m + 16) +
      165 * ((m - 1) * ((3 * m - 1 - d) + (3 * m - 2 - d) - (2 * m - 3))) <
      55 * ((4 * m - 1) * (4 * m - 2)) := by
  have hs1 : 1 ≤ 3 * m := by omega
  have hs2 : 2 ≤ 3 * m := by omega
  have hs3 : d ≤ 3 * m - 1 := by omega
  have hs4 : d ≤ 3 * m - 2 := by omega
  have hs5 : 1 ≤ 4 * m := by omega
  have hs6 : 2 ≤ 4 * m := by omega
  have hs7 : 1 ≤ m := by omega
  have hs8 : 3 ≤ 2 * m := by omega
  have hs9 : 2 * m - 3 ≤ (3 * m - 1 - d) + (3 * m - 2 - d) := by omega
  have hd_hi : d ≤ m - 1 := by omega
  zify [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9] at hd_hi ⊢
  nlinarith

private lemma r2_poly (m : ℕ) (hm9 : 9 ≤ m) :
    33 * (m * m + 20 * m) + 33 * (m * m + 20 * m) +
      15 * ((6 * m - 19) * (2 * m + 16)) + 15 * ((4 * m - 35) * (2 * m + 16)) +
      165 * ((m - 1) * (2 * m - 17) + (2 * m - 18)) <
      55 * ((4 * m - 1) * (4 * m - 2)) := by
  have h1 : 18 ≤ 2 * m := by omega
  have h1b : 17 ≤ 2 * m := by omega
  have h2 : 19 ≤ 6 * m := by omega
  have h3 : 35 ≤ 4 * m := by omega
  have h4 : 2 ≤ 4 * m := by omega
  have h5 : 1 ≤ 4 * m := by omega
  have h6 : 1 ≤ m := by omega
  zify [hm9, h1, h1b, h2, h3, h4, h5, h6]; nlinarith

private lemma r3_poly (m : ℕ) (hm26 : 26 ≤ m) :
    3 * (33 * (m * m + 8 * m)) +
      15 * ((6 * m - 19) * (2 * m + 16)) +
      15 * ((4 * m - 35) * (2 * m + 16)) +
      15 * ((2 * m - 51) * (2 * m + 16)) +
      165 * ((m - 25) * (m - 26)) < 55 * ((4 * m - 1) * (4 * m - 2)) := by
  have h1 : 51 ≤ 2 * m := by omega
  have h2 : 35 ≤ 4 * m := by omega
  have h3 : 19 ≤ 6 * m := by omega
  have h4 : 2 ≤ 4 * m := by omega
  have h5 : 1 ≤ 4 * m := by omega
  have h6 : 25 ≤ m := by omega
  zify [hm26, h1, h2, h3, h4, h5, h6]; nlinarith

private lemma gEG_bound_r1 (m d eC eX eR : ℕ) (hm : 5 ≤ m) (hd : 8 ≤ d)
    (hle : m + d ≤ 4 * m - 2)
    (heC : 5 * eC ≤ max (10 * (m + d)) (m * m + 8 * m))
    (heX : 11 * eX ≤ ((4 * m - 1 - (m + d)) + (4 * m - 2 - (m + d))) * (2 * m + 16))
    (heR : eR ≤
      if min (4 * m - 1 - (m + d)) (4 * m - 2 - (m + d)) ≤ m - 1 then
        (4 * m - 1 - (m + d)) * (4 * m - 2 - (m + d))
      else if min (4 * m - 1 - (m + d)) (4 * m - 2 - (m + d)) ≤ 2 * m - 2 then
        (m - 1) * max (4 * m - 1 - (m + d)) (4 * m - 2 - (m + d)) +
          min (4 * m - 1 - (m + d)) (4 * m - 2 - (m + d)) - (m - 1)
      else (m - 1) * ((4 * m - 1 - (m + d)) + (4 * m - 2 - (m + d)) - (2 * m - 3))) :
    3 * (eC + eX + eR) < (4 * m - 1) * (4 * m - 2) := by
  have ha : 4 * m - 1 - (m + d) = 3 * m - 1 - d := by omega
  have hb : 4 * m - 2 - (m + d) = 3 * m - 2 - d := by omega
  have hmin : min (4 * m - 1 - (m + d)) (4 * m - 2 - (m + d)) = 3 * m - 2 - d := by omega
  have hmax : max (4 * m - 1 - (m + d)) (4 * m - 2 - (m + d)) = 3 * m - 1 - d := by omega
  rw [ha, hb] at heX
  rw [hmin, hmax, ha, hb] at heR
  have hX' : 165 * eX ≤ 15 * ((3 * m - 1 - d) + (3 * m - 2 - d)) * (2 * m + 16) := by
    calc 165 * eX = 15 * (11 * eX) := by ring
      _ ≤ 15 * (((3 * m - 1 - d) + (3 * m - 2 - d)) * (2 * m + 16)) :=
          Nat.mul_le_mul_left 15 heX
      _ = _ := by ring
  suffices h55 : 165 * (eC + eX + eR) < 55 * ((4 * m - 1) * (4 * m - 2)) by linarith only [h55]
  rcases le_max_iff.mp heC with heC1 | heC2
  · have hC' : 165 * eC ≤ 33 * (10 * (m + d)) := by linarith only [heC1]
    split_ifs at heR with h1 h2
    · have hR' := Nat.mul_le_mul_left 165 heR
      have hpoly := r1_poly_1a m d hm hd hle h1
      linarith only [hC', hX', hR', hpoly]
    · have hR' := Nat.mul_le_mul_left 165 heR
      have hpoly := r1_poly_1b m d hm hd hle (by omega) h2
      linarith only [hC', hX', hR', hpoly]
    · have hR' := Nat.mul_le_mul_left 165 heR
      have hpoly := r1_poly_1c m d hm hd hle (by omega)
      linarith only [hC', hX', hR', hpoly]
  · have hC' : 165 * eC ≤ 33 * (m * m + 8 * m) := by linarith only [heC2]
    split_ifs at heR with h1 h2
    · have hR' := Nat.mul_le_mul_left 165 heR
      have hpoly := r1_poly_2a m d hm hd hle h1
      linarith only [hC', hX', hR', hpoly]
    · have hR' := Nat.mul_le_mul_left 165 heR
      have hpoly := r1_poly_2b m d hm hd hle (by omega) h2
      linarith only [hC', hX', hR', hpoly]
    · have hR' := Nat.mul_le_mul_left 165 heR
      have hpoly := r1_poly_2c m d hm hd hle (by omega)
      linarith only [hC', hX', hR', hpoly]

private lemma gEG_bound_r2 (m d1 d2 eC1 eX1 eC2 eX2 eR : ℕ)
    (hm : 5 ≤ m) (hd1 : 8 ≤ d1) (hd2 : d1 ≤ d2)
    (hle : (m + d1) + (m + d2) ≤ 4 * m - 2)
    (heC1 : 5 * eC1 ≤ max (10 * (m + d1)) (m * m + 8 * m))
    (heX1 : 11 * eX1 ≤ ((4 * m - 1 - (m + d1)) + (4 * m - 2 - (m + d1))) * (2 * m + 16))
    (heC2 : 5 * eC2 ≤ max (10 * (m + d2)) (m * m + 8 * m))
    (heX2 : 11 * eX2 ≤
      ((4 * m - 1 - (m + d1) - (m + d2)) + (4 * m - 2 - (m + d1) - (m + d2))) * (2 * m + 16))
    (heR : eR ≤
      if min (4 * m - 1 - (m + d1) - (m + d2)) (4 * m - 2 - (m + d1) - (m + d2)) ≤ m - 1 then
        (4 * m - 1 - (m + d1) - (m + d2)) * (4 * m - 2 - (m + d1) - (m + d2))
      else if min (4 * m - 1 - (m + d1) - (m + d2)) (4 * m - 2 - (m + d1) - (m + d2)) ≤ 2 * m - 2 then
        (m - 1) * max (4 * m - 1 - (m + d1) - (m + d2)) (4 * m - 2 - (m + d1) - (m + d2)) +
          min (4 * m - 1 - (m + d1) - (m + d2)) (4 * m - 2 - (m + d1) - (m + d2)) - (m - 1)
      else (m - 1) * ((4 * m - 1 - (m + d1) - (m + d2)) +
        (4 * m - 2 - (m + d1) - (m + d2)) - (2 * m - 3))) :
    3 * (eC1 + eX1 + (eC2 + eX2 + eR)) < (4 * m - 1) * (4 * m - 2) := by
  have hm9 : 9 ≤ m := by omega
  have h10_gen : ∀ x : ℕ, x ≤ 2 * m - 10 → 10 * (m + x) ≤ m * m + 20 * m := by
    intro x hx
    have h2 : 10 ≤ 2 * m := by omega
    zify [hm9, h2] at hx ⊢
    nlinarith only [hm9, hx]
  have hC1_ub : 5 * eC1 ≤ m * m + 20 * m := by
    have h10 := h10_gen d1 (by omega)
    rcases le_max_iff.mp heC1 with h | h <;> linarith only [h, h10]
  have hC2_ub : 5 * eC2 ≤ m * m + 20 * m := by
    have h10 := h10_gen d2 (by omega)
    rcases le_max_iff.mp heC2 with h | h <;> linarith only [h, h10]
  have hX1_ub : 11 * eX1 ≤ (6 * m - 19) * (2 * m + 16) :=
    heX1.trans (Nat.mul_le_mul_right _ (by omega))
  have hX2_ub : 11 * eX2 ≤ (4 * m - 35) * (2 * m + 16) :=
    heX2.trans (Nat.mul_le_mul_right _ (by omega))
  have hR_ub : eR ≤ (m - 1) * (2 * m - 17) + (2 * m - 18) := by
    set a2 := 4 * m - 1 - (m + d1) - (m + d2)
    set b2 := 4 * m - 2 - (m + d1) - (m + d2)
    have ha2 : a2 ≤ 2 * m - 17 := by omega
    have hb2 : b2 ≤ 2 * m - 18 := by omega
    have hba : b2 ≤ a2 := by omega
    have hmin : min a2 b2 = b2 := min_eq_right hba
    have hmax : max a2 b2 = a2 := max_eq_left hba
    rw [hmin, hmax] at heR
    split_ifs at heR with h1 h2
    · calc eR ≤ a2 * b2 := heR
        _ ≤ (2 * m - 17) * (m - 1) := Nat.mul_le_mul ha2 h1
        _ = (m - 1) * (2 * m - 17) := Nat.mul_comm _ _
        _ ≤ (m - 1) * (2 * m - 17) + (2 * m - 18) := Nat.le_add_right _ _
    · have hmul : (m - 1) * a2 ≤ (m - 1) * (2 * m - 17) := Nat.mul_le_mul_left _ ha2
      omega
    · omega
  have hpoly := r2_poly m hm9
  suffices h55 : 165 * (eC1 + eX1 + (eC2 + eX2 + eR)) < 55 * ((4 * m - 1) * (4 * m - 2)) by
    linarith only [h55]
  linarith only [hC1_ub, hC2_ub, hX1_ub, hX2_ub, hR_ub, hpoly]

private lemma gEG_bound_r3 (m d1 d2 d3 eC1 eX1 eC2 eX2 eC3 eX3 eR : ℕ)
    (hm : 5 ≤ m) (hd1 : 8 ≤ d1) (hd2 : d1 ≤ d2) (hd3 : d2 ≤ d3)
    (hle : (m + d1) + (m + d2) + (m + d3) ≤ 4 * m - 2)
    (heC1 : 5 * eC1 ≤ max (10 * (m + d1)) (m * m + 8 * m))
    (heX1 : 11 * eX1 ≤ ((4 * m - 1 - (m + d1)) + (4 * m - 2 - (m + d1))) * (2 * m + 16))
    (heC2 : 5 * eC2 ≤ max (10 * (m + d2)) (m * m + 8 * m))
    (heX2 : 11 * eX2 ≤
      ((4 * m - 1 - (m + d1) - (m + d2)) + (4 * m - 2 - (m + d1) - (m + d2))) * (2 * m + 16))
    (heC3 : 5 * eC3 ≤ max (10 * (m + d3)) (m * m + 8 * m))
    (heX3 : 11 * eX3 ≤
      ((4 * m - 1 - (m + d1) - (m + d2) - (m + d3)) +
        (4 * m - 2 - (m + d1) - (m + d2) - (m + d3))) * (2 * m + 16))
    (heR : eR ≤
      (4 * m - 1 - (m + d1) - (m + d2) - (m + d3)) *
      (4 * m - 2 - (m + d1) - (m + d2) - (m + d3))) :
    3 * (eC1 + eX1 + (eC2 + eX2 + (eC3 + eX3 + eR))) < (4 * m - 1) * (4 * m - 2) := by
  have hm26 : 26 ≤ m := by omega
  have h10_gen : ∀ x : ℕ, x ≤ m - 18 → 10 * (m + x) ≤ m * m + 8 * m := by
    intro x hx
    have h2 : 18 ≤ m := by omega
    zify [hm26, h2] at hx ⊢
    nlinarith only [hm26, hx]
  have hC1_ub : 5 * eC1 ≤ m * m + 8 * m := by
    have h10 := h10_gen d1 (by omega)
    rcases le_max_iff.mp heC1 with h | h <;> linarith only [h, h10]
  have hC2_ub : 5 * eC2 ≤ m * m + 8 * m := by
    have h10 := h10_gen d2 (by omega)
    rcases le_max_iff.mp heC2 with h | h <;> linarith only [h, h10]
  have hC3_ub : 5 * eC3 ≤ m * m + 8 * m := by
    have h10 := h10_gen d3 (by omega)
    rcases le_max_iff.mp heC3 with h | h <;> linarith only [h, h10]
  have hX1_ub : 11 * eX1 ≤ (6 * m - 19) * (2 * m + 16) :=
    heX1.trans (Nat.mul_le_mul_right _ (by omega))
  have hX2_ub : 11 * eX2 ≤ (4 * m - 35) * (2 * m + 16) :=
    heX2.trans (Nat.mul_le_mul_right _ (by omega))
  have hX3_ub : 11 * eX3 ≤ (2 * m - 51) * (2 * m + 16) :=
    heX3.trans (Nat.mul_le_mul_right _ (by omega))
  have hR_ub : eR ≤ (m - 25) * (m - 26) :=
    heR.trans (Nat.mul_le_mul (by omega) (by omega))
  have hpoly := r3_poly m hm26
  suffices h55 : 165 * (eC1 + eX1 + (eC2 + eX2 + (eC3 + eX3 + eR))) <
      55 * ((4 * m - 1) * (4 * m - 2)) by linarith only [h55]
  linarith only [hC1_ub, hC2_ub, hC3_ub, hX1_ub, hX2_ub, hX3_ub, hR_ub, hpoly]

/-- H1: Bipartite Erdős-Gallai bound `g_EG` (Jackson 1985, Theorem 9) for `C_{>= 2m}`-free
bipartite graphs on `Fin a ⊕ Fin b` (`m >= 5`). -/
def H1 : Prop :=
  ∀ m a b : ℕ, 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))

/-- H2: Shortest-cycle chord and external-degree bounds (`d >= 8`).
If a bipartite graph `G` on `Fin a ⊕ Fin b` (`m >= 5`) has no cycle of length `2k` for
`m <= k < m + d` (`d >= 8`) and contains `C_{2(m + d)}`, then `G` has vertex subsets
`AC : Finset (Fin a)` and `YC : Finset (Fin b)` of cardinality `m + d` satisfying the
floor-free chord and external-degree bounds. -/
def H2 : Prop :=
  ∀ m a b d : ℕ, 5 ≤ m → 8 ≤ d →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G)) →
      cycleGraph (2 * (m + d)) ⊑ G →
      ∃ (AC : Finset (Fin a)) (YC : Finset (Fin b)),
        AC.card = m + d ∧ YC.card = m + d ∧
        5 * (Finset.univ.filter fun p : Fin a × Fin b =>
          p.1 ∈ AC ∧ p.2 ∈ YC ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
          max (10 * (m + d)) (m * m + 8 * m) ∧
        11 * (Finset.univ.filter fun p : Fin a × Fin b =>
          ((p.1 ∈ AC ∧ p.2 ∉ YC) ∨ (p.1 ∉ AC ∧ p.2 ∈ YC)) ∧
            G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
          ((a - (m + d)) + (b - (m + d))) * (2 * m + 16)

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1.H3 := by
  intro hEG hCyc m hm B hB_bip hB_no2m hB_noMid hB_hasLong
  have hex1 : ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ B := by
    obtain ⟨k, hk8, hk⟩ := hB_hasLong
    exact ⟨k, by omega, hk⟩
  obtain ⟨k1, hk1_spec, hk1_min⟩ :
      ∃ k1 : ℕ, (m ≤ k1 ∧ cycleGraph (2 * k1) ⊑ B) ∧
        (∀ k : ℕ, m ≤ k → k < k1 → ¬ (cycleGraph (2 * k) ⊑ B)) :=
    ⟨Nat.find hex1, Nat.find_spec hex1,
      fun k hkm hlt hck => Nat.find_min hex1 hlt ⟨hkm, hck⟩⟩
  have hk1_ge8 : m + 8 ≤ k1 := by
    by_contra hlt
    by_cases hkeq : k1 = m
    · rw [hkeq] at hk1_spec
      exact hB_no2m hk1_spec.2
    · have hd1 : 1 ≤ k1 - m := by omega
      have hd7 : k1 - m ≤ 7 := by omega
      have heq : 2 * (m + (k1 - m)) = 2 * k1 := by omega
      rw [← heq] at hk1_spec
      exact hB_noMid (k1 - m) hd1 hd7 hk1_spec.2
  obtain ⟨d1, hd1_ge, hmd1⟩ : ∃ d1 : ℕ, 8 ≤ d1 ∧ m + d1 = k1 :=
    ⟨k1 - m, by omega, by omega⟩
  obtain ⟨AC1, YC1, hAC1, hYC1, heC1, heX1⟩ := hCyc m (4 * m - 1) (4 * m - 2) d1 hm hd1_ge B
    hB_bip (fun k hkm hlt => hk1_min k hkm (by omega)) (by rw [hmd1]; exact hk1_spec.2)
  obtain ⟨hka1, hkb1, R1, hR1_bip, hR1_sub, hR1_card⟩ :=
    extract_compl B hB_bip AC1 YC1 hAC1 hYC1
  have hpart1 := card_filter_partition B AC1 YC1
  rw [← hR1_card] at hpart1
  by_cases hex2 : ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ R1
  · obtain ⟨k2, hk2_spec, hk2_min⟩ :
        ∃ k2 : ℕ, (m ≤ k2 ∧ cycleGraph (2 * k2) ⊑ R1) ∧
          (∀ k : ℕ, m ≤ k → k < k2 → ¬ (cycleGraph (2 * k) ⊑ R1)) :=
      ⟨Nat.find hex2, Nat.find_spec hex2,
        fun k hkm hlt hck => Nat.find_min hex2 hlt ⟨hkm, hck⟩⟩
    have hk2_ge1 : k1 ≤ k2 := by
      by_contra hlt
      exact hk1_min k2 hk2_spec.1 (by omega) (hk2_spec.2.trans hR1_sub)
    obtain ⟨d2, hd2_ge1, hd2_ge8, hmd2⟩ : ∃ d2 : ℕ, d1 ≤ d2 ∧ 8 ≤ d2 ∧ m + d2 = k2 :=
      ⟨k2 - m, by omega, by omega, by omega⟩
    obtain ⟨AC2, YC2, hAC2, hYC2, heC2, heX2⟩ :=
      hCyc m (4 * m - 1 - (m + d1)) (4 * m - 2 - (m + d1)) d2 hm hd2_ge8 R1
        hR1_bip (fun k hkm hlt => hk2_min k hkm (by omega)) (by rw [hmd2]; exact hk2_spec.2)
    obtain ⟨hka2, hkb2, R2, hR2_bip, hR2_sub, hR2_card⟩ :=
      extract_compl R1 hR1_bip AC2 YC2 hAC2 hYC2
    have hpart2 := card_filter_partition R1 AC2 YC2
    rw [← hR2_card] at hpart2
    have hle2 : (m + d1) + (m + d2) ≤ 4 * m - 2 := by
      clear * - hkb1 hkb2; omega
    by_cases hex3 : ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ R2
    · obtain ⟨k3, hk3_spec, hk3_min⟩ :
          ∃ k3 : ℕ, (m ≤ k3 ∧ cycleGraph (2 * k3) ⊑ R2) ∧
            (∀ k : ℕ, m ≤ k → k < k3 → ¬ (cycleGraph (2 * k) ⊑ R2)) :=
        ⟨Nat.find hex3, Nat.find_spec hex3,
          fun k hkm hlt hck => Nat.find_min hex3 hlt ⟨hkm, hck⟩⟩
      have hk3_ge2 : k2 ≤ k3 := by
        by_contra hlt
        exact hk2_min k3 hk3_spec.1 (by omega) (hk3_spec.2.trans hR2_sub)
      obtain ⟨d3, hd3_ge2, hd3_ge8, hmd3⟩ : ∃ d3 : ℕ, d2 ≤ d3 ∧ 8 ≤ d3 ∧ m + d3 = k3 :=
        ⟨k3 - m, by omega, by omega, by omega⟩
      obtain ⟨AC3, YC3, hAC3, hYC3, heC3, heX3⟩ :=
        hCyc m (4 * m - 1 - (m + d1) - (m + d2)) (4 * m - 2 - (m + d1) - (m + d2)) d3 hm hd3_ge8 R2
          hR2_bip (fun k hkm hlt => hk3_min k hkm (by omega)) (by rw [hmd3]; exact hk3_spec.2)
      obtain ⟨hka3, hkb3, R3, _, _, hR3_card⟩ :=
        extract_compl R2 hR2_bip AC3 YC3 hAC3 hYC3
      have hpart3 := card_filter_partition R2 AC3 YC3
      rw [← hR3_card] at hpart3
      have hle3 : (m + d1) + (m + d2) + (m + d3) ≤ 4 * m - 2 := by
        clear * - hkb1 hkb2 hkb3; omega
      have heR3 : (Finset.univ.filter fun p :
          Fin (4 * m - 1 - (m + d1) - (m + d2) - (m + d3)) ×
          Fin (4 * m - 2 - (m + d1) - (m + d2) - (m + d3)) =>
          R3.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
          (4 * m - 1 - (m + d1) - (m + d2) - (m + d3)) *
          (4 * m - 2 - (m + d1) - (m + d2) - (m + d3)) := by
        calc _ ≤ (Finset.univ : Finset _).card := Finset.card_filter_le _ _
          _ = _ := by simp [Fintype.card_prod]
      rw [hpart1, hpart2, hpart3]
      exact gEG_bound_r3 m d1 d2 d3 _ _ _ _ _ _ _ hm hd1_ge hd2_ge1 hd3_ge2 hle3
        heC1 heX1 heC2 heX2 heC3 heX3 heR3
    · have hR2_free : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R2) :=
        fun k hkm hck => hex3 ⟨k, hkm, hck⟩
      have heR2 := hEG m (4 * m - 1 - (m + d1) - (m + d2)) (4 * m - 2 - (m + d1) - (m + d2))
        hm R2 hR2_bip hR2_free
      rw [hpart1, hpart2]
      exact gEG_bound_r2 m d1 d2 _ _ _ _ _ hm hd1_ge hd2_ge1 hle2
        heC1 heX1 heC2 heX2 heR2
  · have hR1_free : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R1) :=
      fun k hkm hck => hex2 ⟨k, hkm, hck⟩
    have heR1 := hEG m (4 * m - 1 - (m + d1)) (4 * m - 2 - (m + d1)) hm R1 hR1_bip hR1_free
    rw [hpart1]
    exact gEG_bound_r1 m d1 _ _ _ hm hd1_ge hkb1 heC1 heX1 heR1

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H3_R1
